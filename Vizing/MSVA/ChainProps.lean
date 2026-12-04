module

public import Vizing.MSVA.MSVASpec

/-!
# MSVA Chain Properties: Lemma 5.7 (`Chain1` & `Chain2`, multigraph form)

This file proves **Lemma 5.7 of [BernshteynD23]** (`arxiv.tex:2729-2762`, multigraph form):
for every step `0 ≤ j ≤ k` in `C + F_k + P_k`:
- **`Chain1`**: `deg(vEnd(F_j); φ, α_j β_j) = 1`,
- **`Chain2`**: every edge of `P_j.tail` is colored `α_j` or `β_j` under `φ`.

It also exports the helper `shift_maxPathChain_take_internal_color` used by Lemma 5.8.
-/

@[expose] public section

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Helper lemmas for path-shift degree preservation and internal edge colors -/

/-- At `v = vs[m - 1]`, shifting `P.take m` (`3 ≤ m < P.length`) only inserts `c_last ∈ {α, β}`
into `M(ψ, v)`. In particular, for any two colors `γ, δ ∉ {α, β}`, the `{γ, δ}`-bicolor degree
at `v` is unchanged! -/
private theorem bicolorDeg_shift_maxPathChain_take_end_v [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {ψ : E → Option ℕ} (hψ : G.IsPartialColoring κ ψ)
    {α β γ δ : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    (hγ : γ ∈ Finset.Icc 1 κ) (hδ : δ ∈ Finset.Icc 1 κ) (hγδ : γ ≠ δ)
    (hγα : γ ≠ α) (hγβ : γ ≠ β) (hδα : δ ≠ α) (hδβ : δ ≠ β)
    {e : E} (he : e ∈ G.edges) (hnone : ψ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ ψ x)
    (hβy : β ∈ G.miss κ ψ (G.otherEnd hx))
    {m : ℕ} (hm3 : 3 ≤ m) (hm_lt : m < (maxPathChain G κ ψ α β e hx).length) :
    let Q := G.maxAltPath κ ψ α β (G.otherEnd hx)
    let vs := walkVerts G (G.otherEnd hx) Q
    let v := vs[m - 1]'(by rw [walkVerts_length]; simp [Q, maxPathChain] at hm_lt ⊢; omega)
    let ψ' := shift ψ ((maxPathChain G κ ψ α β e hx).take m)
    bicolorDeg G ψ' γ δ v = bicolorDeg G ψ γ δ v := by
  intro Q vs v ψ'
  have hsh := isShiftable_maxPathChain_take hψ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  have hψ'_prop : G.IsPartialColoring κ ψ' := hsh.shift_proper
  obtain ⟨hw, hnodup, _⟩ := walkVerts_maxAltPath_spec hψ hα hβ (Or.inr hβy)
  have hlt1 : m - 1 < Q.length := by simp [Q, maxPathChain] at hm_lt ⊢; omega
  have hlt2 : m - 2 < Q.length := by omega
  have hvs_len : (walkVerts G (G.otherEnd hx) (G.maxAltPath κ ψ α β (G.otherEnd hx))).length =
      Q.length + 1 := walkVerts_length G _ Q
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax := G.maxAltPath_spec hψ hα hβ (Or.inr hβy)
  have halt : EdgeGraph.AltColors ψ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hdecomp := shift_maxPathChain_take_eq hψ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  have hmax1 := isMaxAltPathFrom_take_update_none hψ hβ hmax hβy hw
    (walkVerts_head? G _ Q) hnodup (by omega) hlt2
  have hQ_m2 := hw.2 (m - 2) hlt2
  have hv_mem : v ∈ G.ends Q[m - 2] := by
    rw [hQ_m2.2]
    have heq : vs[m - 2 + 1]'(by rw [walkVerts_length]; omega) = v := by congr 1; omega
    rw [heq]; exact Sym2.mem_mk_right _ _
  have hv_not_e : v ∉ G.ends e := by
    intro hmem
    rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff] at hmem
    rcases hmem with hvx | hvy
    · have he_prev := hw.2 (m - 2) hlt2
      have he_curr := hw.2 (m - 1) hlt1
      have hx_prev : x ∈ G.ends Q[m - 2] := by
        rw [he_prev.2]
        have heq : vs[m - 2 + 1]'(by rw [walkVerts_length]; omega) = v := by congr 1; omega
        rw [heq, hvx]; exact Sym2.mem_mk_right _ _
      have hx_curr : x ∈ G.ends Q[m - 1] := by
        rw [he_curr.2]
        exact Eq.mp (congrArg (· ∈ s(_, _)) hvx) (Sym2.mem_mk_left _ _)
      have hc_prev := halt (m - 2) hlt2
      have hc_curr := halt (m - 1) hlt1
      by_cases hp : (m - 1) % 2 = 0
      · simp only [hp, ↓reduceIte] at hc_curr
        exact (EdgeGraph.mem_miss.mp hαx).2 _ he_curr.1 hx_curr hc_curr
      · have hp' : (m - 2) % 2 = 0 := by omega
        simp only [hp', ↓reduceIte] at hc_prev
        exact (EdgeGraph.mem_miss.mp hαx).2 _ he_prev.1 hx_prev hc_prev
    · have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have h0 : vs[0]'(by rw [walkVerts_length]; omega) = G.otherEnd hx := by
        have hhd := walkVerts_head? G (G.otherEnd hx) Q
        have hne : vs ≠ [] := walkVerts_ne_nil _ _ _
        have hget0 : vs.head? = some (vs[0]'(List.length_pos_iff.mpr hne)) := by
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
        rw [hget0, Option.some.injEq] at hhd; exact hhd
      have hfin := hinj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hvy.trans h0.symm)
      have := congrArg Fin.val hfin; dsimp at this; omega
  have hvy : v ≠ G.otherEnd hx := fun h => hv_not_e (by rw [h]; exact G.otherEnd_mem hx)
  have hvu : v ≠ vs[m - 2]'(by rw [walkVerts_length]; omega) := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin := hinj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨m - 2, by omega⟩) heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  set c_last := if (m - 2) % 2 = 0 then α else β
  have hmiss_v : G.miss κ ψ' v = insert c_last (G.miss κ ψ v) := by
    dsimp only [ψ']
    rw [hdecomp, EdgeGraph.miss_update_of_not_mem hv_not_e,
      hmax1.miss_flipPath_of_ne hvy hvu,
      miss_update_none_of_mem hψ hQ_m2.1 (halt (m - 2) hlt2) hv_mem]
  have hγ_ne_cl : γ ≠ c_last := by dsimp only [c_last]; split_ifs <;> assumption
  have hδ_ne_cl : δ ≠ c_last := by dsimp only [c_last]; split_ifs <;> assumption
  have hγ_iff : γ ∈ G.miss κ ψ' v ↔ γ ∈ G.miss κ ψ v := by
    rw [hmiss_v, Finset.mem_insert]; simp [hγ_ne_cl]
  have hδ_iff : δ ∈ G.miss κ ψ' v ↔ δ ∈ G.miss κ ψ v := by
    rw [hmiss_v, Finset.mem_insert]; simp [hδ_ne_cl]
  simp only [bicolorDeg_eq_count_not_miss hψ'_prop hγ hδ hγδ,
    bicolorDeg_eq_count_not_miss hψ hγ hδ hγδ, hγ_iff, hδ_iff]

/-- Every internal edge `Q[t]` (`t < m - 2`) of `P.take m` (`3 ≤ m < P.length`) is colored
`α` or `β` under `shift ψ (P.take m)`, with exact alternating color opposite to its `ψ`-color. -/
theorem shift_maxPathChain_take_internal_color [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {ψ : E → Option ℕ} (hψ : G.IsPartialColoring κ ψ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : ψ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ ψ x)
    (hβy : β ∈ G.miss κ ψ (G.otherEnd hx))
    {m : ℕ} (hm3 : 3 ≤ m) (hm_lt : m < (maxPathChain G κ ψ α β e hx).length)
    {t : ℕ} (ht : t < m - 2) :
    let Q := G.maxAltPath κ ψ α β (G.otherEnd hx)
    shift ψ ((maxPathChain G κ ψ α β e hx).take m)
      (Q[t]'(by simp [Q, maxPathChain] at hm_lt ⊢; omega)) =
      some (if t % 2 = 0 then β else α) := by
  intro Q
  have hltQ : m - 2 < Q.length := by simp [Q, maxPathChain] at hm_lt ⊢; omega
  have htQ : t < Q.length := by omega
  have hmax := G.maxAltPath_spec hψ hα hβ (Or.inr hβy)
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have halt : EdgeGraph.AltColors ψ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hne_ab : α ≠ β := hmax.ne_colors_of_ne_nil hQne
  have hdecomp := shift_maxPathChain_take_eq hψ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  have hne_e : Q[t]'htQ ≠ e := by
    intro heq
    have hc := halt t htQ
    rw [heq, hnone] at hc; simp at hc
  have hne_m2 : Q[t]'htQ ≠ Q[m - 2]'hltQ := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hmax.1.1.nodup
    have hfin := hinj (a₁ := ⟨t, htQ⟩) (a₂ := ⟨m - 2, hltQ⟩) heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hmem_take : Q[t]'htQ ∈ Q.take (m - 2) := by
    have hget : (Q.take (m - 2))[t]'(by rw [List.length_take]; omega) = Q[t]'htQ := List.getElem_take
    rw [← hget]; exact List.getElem_mem _
  rw [hdecomp, Function.update_of_ne hne_e, flipPath_of_mem _ _ _ hmem_take,
    Function.update_of_ne hne_m2, halt t htQ]
  by_cases hp : t % 2 = 0
  · simp [hp, swapColor]
  · simp [hp, swapColor, hne_ab.symm]

/-! ### Single-step degree invariance helper for Lemma 5.7 -/

/-- Helper for `lemma_5_7`: across any earlier step `i < j`, shifting `F_i + P_i` preserves
`bicolorDeg` at `yj = vEnd(F_j)` for colors `(sr.alpha, sr.beta)`. -/
private theorem lemma_5_7_deg_step [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {steps' : List (StepRecord V E)}
    (hstep_inv : ∀ (r : ℕ) (hr : r < steps'.length),
      let sr := steps'[r]
      CandInv G κ φ e x ℓ (steps'.take r) sr.fan sr.pivot sr.fullPath sr.alpha sr.beta ∧
        sr.fullPath.length = 2 * ℓ ∧ ℓ ≤ sr.truncLen ∧ sr.truncLen < 2 * ℓ ∧
        sr.path = sr.fullPath.take sr.truncLen)
    (hsteps'_neF : ∀ r ∈ steps', r.fan ≠ [])
    (hsteps'_neP : ∀ r ∈ steps', r.path ≠ [])
    (hsteps'_linkFP : ∀ r (hr : r ∈ steps'),
      chainEnd r.fan (hsteps'_neF r hr) = chainStart r.path (hsteps'_neP r hr))
    (hsteps'_linkF : ∀ (r : ℕ) (hr : r < steps'.length),
      chainStart steps'[r].fan (hsteps'_neF _ (List.getElem_mem hr)) =
        if r = 0 then e
        else chainEnd steps'[r - 1].path (hsteps'_neP _ (List.getElem_mem (by omega))))
    {j i : ℕ} (hj : j < steps'.length) (hi : i < j)
    (hFj : IsFan G steps'[j].pivot steps'[j].fan)
    (hαjIcc : steps'[j].alpha ∈ Finset.Icc 1 κ) (hβjIcc : steps'[j].beta ∈ Finset.Icc 1 κ)
    (hαj_ne_βj : steps'[j].alpha ≠ steps'[j].beta)
    (hchain1_disj : ∀ (h : steps'.take j ≠ []),
      fanVEnd G steps'[j].pivot steps'[j].fan hFj =
        G.otherEnd (hFj.2 _ (chainStart_mem hFj.1.nonempty)) →
      steps'[j].alpha ≠ ((steps'.take j).getLast h).alpha ∧
      steps'[j].alpha ≠ ((steps'.take j).getLast h).beta ∧
      steps'[j].beta ≠ ((steps'.take j).getLast h).alpha ∧
      steps'[j].beta ≠ ((steps'.take j).getLast h).beta) :
    let yj := fanVEnd G steps'[j].pivot steps'[j].fan hFj
    bicolorDeg G (shift φ (chainOfSteps e (steps'.take (i + 1)))) steps'[j].alpha steps'[j].beta yj =
    bicolorDeg G (shift φ (chainOfSteps e (steps'.take i))) steps'[j].alpha steps'[j].beta yj := by
  intro yj
  have hi_lt : i < steps'.length := by omega
  have hcj := (hstep_inv j hj).1
  obtain ⟨hci, hflen_i, htr1_i, htr2_i, hpeq_i⟩ := hstep_inv i hi_lt
  set sr := steps'[j]
  set sri := steps'[i]
  have hFi : IsFan G sri.pivot sri.fan := hci.hF
  set Ci := chainOfSteps e (steps'.take i)
  set ψi := shift φ Ci
  have htake_succ : steps'.take (i + 1) = steps'.take i ++ [sri] :=
    List.take_succ_eq_append_getElem hi_lt
  have hCi1_eq : chainOfSteps e (steps'.take (i + 1)) =
      chainSum Ci (chainSum sri.fan sri.path) := by
    rw [htake_succ, chainOfSteps_append_singleton, chainSum_assoc hFi.1.nonempty]
  have hvizi := hci.hInv3.resolve_left (by
    rintro ⟨_, hP1⟩; have := congrArg List.length hP1; simp at this; omega)
  obtain ⟨hαi_piv, _, hVizi, _, _⟩ := hvizi
  obtain ⟨_, _, hαFi, hβFi, mi, _, hmi_le, hPi_full_eq⟩ := hVizi
  have hmi_eq : mi = 2 * ℓ := by
    have := congrArg List.length hPi_full_eq
    rw [List.length_take, Nat.min_eq_left hmi_le] at this; omega
  have hψi_prop : G.IsPartialColoring κ ψi := hci.hshC.shift_proper
  have hψFi_prop : G.IsPartialColoring κ (shift ψi sri.fan) := hci.hshF.shift_proper
  have hαiIcc : sri.alpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαi_piv).1
  have hβiIcc : sri.beta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβFi).1
  have hend_i_mem : chainEnd sri.fan hFi.1.nonempty ∈ G.edges :=
    hFi.1.edges_mem _ (chainEnd_mem hFi.1.nonempty)
  have hend_i_none : shift ψi sri.fan (chainEnd sri.fan hFi.1.nonempty) = none :=
    shift_chainEnd hFi.1.nodup hFi.1.nonempty
  have hfullPi_ge_raw : 2 * ℓ ≤ (maxPathChain G κ (shift ψi sri.fan) sri.alpha sri.beta
      (chainEnd sri.fan hFi.1.nonempty) (hFi.2 _ (chainEnd_mem hFi.1.nonempty))).length :=
    hmi_eq ▸ hmi_le
  let fullPi := maxPathChain G κ (shift ψi sri.fan) sri.alpha sri.beta
    (chainEnd sri.fan hFi.1.nonempty) (hFi.2 _ (chainEnd_mem hFi.1.nonempty))
  have hfullPi_ge : 2 * ℓ ≤ fullPi.length := hfullPi_ge_raw
  have htr_le : sri.truncLen ≤ fullPi.length := le_trans (le_of_lt htr2_i) hfullPi_ge
  have htr_lt : sri.truncLen < fullPi.length := lt_of_lt_of_le htr2_i hfullPi_ge
  have hPi_take : sri.path = fullPi.take sri.truncLen := by
    rw [hpeq_i, hPi_full_eq, List.take_take, Nat.min_eq_left (by omega)]
  -- Step 1: `shift φ (chainOfSteps e (steps'.take (i + 1))) = shift (shift ψi sri.fan) (fullPi.take sri.truncLen)`.
  have hψi1_eq : shift φ (chainOfSteps e (steps'.take (i + 1))) =
      shift (shift ψi sri.fan) (fullPi.take sri.truncLen) := by
    have hcomb_i := vizing_chainSum_shiftable hFi hci.hshF hci.hFcol hαi_piv hβFi
      (m := sri.truncLen) (by omega) htr_le (Or.inl htr_lt)
    change IsShiftable G κ ψi (chainSum sri.fan (fullPi.take sri.truncLen)) ∧ _ at hcomb_i
    have hseg_disj : ∀ e' ∈ Ci, e' ∈ chainSum sri.fan sri.path →
        e' = chainEnd Ci (chainOfSteps_ne_nil e (steps'.take i)) := by
      refine disj_chainOfSteps_of_nonint
        (fun r hr => by
          have hr' : r < i := by rw [List.length_take] at hr; omega
          simpa [List.getElem_take] using (hstep_inv r (by omega)).1.hF)
        (fun r hr => hsteps'_neP r (List.mem_of_mem_take hr))
        (fun r hr => hsteps'_linkFP r (List.mem_of_mem_take hr))
        (fun r hr => by
          have hr' : r < i := by rw [List.length_take] at hr; omega
          have h := hsteps'_linkF r (by omega)
          simp only [List.getElem_take] at h ⊢
          split_ifs at h ⊢ <;> exact h) ?_ ?_
      · intro r hr
        have hr' : r < i := by rw [List.length_take] at hr; omega
        have hni := (hci.hnonint r i (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hr').1
        have hget_r : (stepPairs (steps'.take i) ++ [(sri.fan, sri.fullPath)])[r]'(by simp [stepPairs]; omega) =
            ((steps'.take i)[r].fan, (steps'.take i)[r].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_i : (stepPairs (steps'.take i) ++ [(sri.fan, sri.fullPath)])[i]'(by simp [stepPairs]; omega) =
            (sri.fan, sri.fullPath) := by
          rw [List.getElem_append_right (by simp [stepPairs])]
          simp [stepPairs, Nat.min_eq_left (le_of_lt hi_lt)]
        rw [hget_r, hget_i] at hni
        refine Finset.disjoint_of_subset_right ?_ hni
        intro v hv
        obtain ⟨e', he', hve'⟩ := mem_chainVerts.mp hv
        refine mem_chainVerts.mpr ⟨e', ?_, hve'⟩
        rw [mem_chainSum_iff] at he' ⊢
        rcases he' with h1 | h2
        · exact Or.inl h1
        · rw [hpeq_i] at h2
          exact Or.inr ((List.take_sublist sri.truncLen sri.fullPath).tail.subset h2)
      · intro r hr
        have hr' : r < i := by rw [List.length_take] at hr; omega
        have hni := (hci.hnonint r i (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hr').2
        have hget_r : (stepPairs (steps'.take i) ++ [(sri.fan, sri.fullPath)])[r]'(by simp [stepPairs]; omega) =
            ((steps'.take i)[r].fan, (steps'.take i)[r].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_i : (stepPairs (steps'.take i) ++ [(sri.fan, sri.fullPath)])[i]'(by simp [stepPairs]; omega) =
            (sri.fan, sri.fullPath) := by
          rw [List.getElem_append_right (by simp [stepPairs])]
          simp [stepPairs, Nat.min_eq_left (le_of_lt hi_lt)]
        rw [hget_r, hget_i] at hni
        refine Finset.disjoint_of_subset_right ?_ hni
        intro e' he'
        rw [chainEdges, List.mem_toFinset, mem_chainSum_iff] at he' ⊢
        rcases he' with h1 | h2
        · exact Or.inl h1
        · rw [hpeq_i] at h2
          exact Or.inr ((List.take_sublist sri.truncLen sri.fullPath).tail.subset h2)
    have hlink_Ci : chainEnd Ci (chainOfSteps_ne_nil e (steps'.take i)) =
        chainStart (chainSum sri.fan sri.path) (chainSum_ne_nil hFi.1.nonempty) := by
      rw [chainStart_chainSum hFi.1.nonempty, hci.hstart]
    have hPi_ne : sri.path ≠ [] := hsteps'_neP _ (List.getElem_mem hi_lt)
    have hPsh_i := isShiftable_maxPathChain_take hψFi_prop hαiIcc hβiIcc hend_i_mem hend_i_none
      (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi (by omega) htr_le
    have hlink_fp : chainEnd sri.fan hFi.1.nonempty =
        chainStart (fullPi.take sri.truncLen) (hPi_take ▸ hPi_ne) := by
      rw [chainStart_eq_getElem_zero]; simp [fullPi, maxPathChain]
    rw [hCi1_eq, ← shift_chainSum hci.hshC.1.nodup (hPi_take.symm ▸ hcomb_i.1.1.nodup)
      (chainOfSteps_ne_nil e (steps'.take i)) (chainSum_ne_nil hFi.1.nonempty) hlink_Ci hseg_disj]
    rw [hPi_take]
    exact (shift_chainSum hFi.1.nodup hPsh_i.1.nodup hFi.1.nonempty (hPi_take ▸ hPi_ne)
      hlink_fp hcomb_i.2.2).symm
  -- Helper: `yj ∉ chainVerts G steps'[r].fan` for any `r < j` (by `hcj.hnonint`).
  have hyj_not_fan : ∀ r (hr : r < j), yj ∉ chainVerts G steps'[r].fan := by
    intro r hr
    have hni := (hcj.hnonint r j (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hr).1
    have hget_r : (stepPairs (steps'.take j) ++ [(sr.fan, sr.fullPath)])[r]'(by simp [stepPairs]; omega) =
        (steps'[r].fan, steps'[r].path) := by
      rw [List.getElem_append_left (by simp [stepPairs]; omega)]
      simp [stepPairs, List.getElem_take]
    have hget_j : (stepPairs (steps'.take j) ++ [(sr.fan, sr.fullPath)])[j]'(by simp [stepPairs]; omega) =
        (sr.fan, sr.fullPath) := by
      rw [List.getElem_append_right (by simp [stepPairs])]
      simp [stepPairs, Nat.min_eq_left (le_of_lt hj)]
    rw [hget_r, hget_j] at hni
    have hyj_mem : yj ∈ chainVerts G (chainSum sr.fan sr.fullPath) := by
      rw [chainVerts_chainSum hFj.1.nonempty hcj.hPne hcj.hPstart.symm]
      exact Finset.mem_union_left _ (mem_chainVerts.mpr ⟨chainEnd sr.fan hFj.1.nonempty,
        chainEnd_mem hFj.1.nonempty, G.otherEnd_mem _⟩)
    exact fun hm => Finset.disjoint_left.mp hni hm hyj_mem
  have hyj_not_Fi : yj ∉ chainVerts G sri.fan := hyj_not_fan i hi
  have hdeg_Fi : bicolorDeg G (shift ψi sri.fan) sr.alpha sr.beta yj =
      bicolorDeg G ψi sr.alpha sr.beta yj := by
    rw [bicolorDeg_eq_count_not_miss hψFi_prop hαjIcc hβjIcc hαj_ne_βj,
      bicolorDeg_eq_count_not_miss hψi_prop hαjIcc hβjIcc hαj_ne_βj,
      miss_shift_of_not_mem hyj_not_Fi]
  rw [hψi1_eq, ← hdeg_Fi]
  -- Identify `ui` and `vi` as the endpoints of `Start(F_{i+1})`.
  set yi := fanVEnd G sri.pivot sri.fan hFi
  set Qi := G.maxAltPath κ (shift ψi sri.fan) sri.alpha sri.beta yi
  set vsi := walkVerts G yi Qi
  obtain ⟨hwi, hnodi, _⟩ := walkVerts_maxAltPath_spec hψFi_prop hαiIcc hβiIcc (Or.inr hβFi)
  have hQi_len : 2 * ℓ - 1 ≤ Qi.length := by
    have : fullPi.length = Qi.length + 1 := rfl; omega
  set ui := vsi[sri.truncLen - 2]'(by rw [walkVerts_length]; omega)
  set vi := vsi[sri.truncLen - 1]'(by rw [walkVerts_length]; omega)
  have hnext_inv := (hstep_inv (i + 1) (by omega)).1
  have hFi1 : IsFan G steps'[i + 1].pivot steps'[i + 1].fan := hnext_inv.hF
  have hui_eq : steps'[i + 1].pivot = ui := by
    have hpiv := hnext_inv.hpivot
    have hne_ti : steps'.take (i + 1) ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at this; omega
    simp only [hne_ti, ↓reduceDIte] at hpiv
    have hgl : (steps'.take (i + 1)).getLast hne_ti = sri := by
      rw [List.getLast_eq_getElem]
      have hlen : (steps'.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      simp only [hlen, Nat.add_sub_cancel, List.getElem_take, sri]
    obtain ⟨hFlast, hpiv_eq⟩ := hpiv
    simp only [hgl] at hpiv_eq
    rw [hpiv_eq]
    have hPit : sri.path.tail = Qi.take (sri.truncLen - 1) := by
      rw [hPi_take]; cases h : sri.truncLen with | zero => omega | succ n => rfl
    rw [hPit, walkVerts_take, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
    simp only [Option.getD_some, List.getElem_take]
    rfl
  have hstep_ui := hwi.2 (sri.truncLen - 2) (by change sri.truncLen - 2 < Qi.length; omega)
  have hstart_i1 : chainStart steps'[i + 1].fan hFi1.1.nonempty = Qi[sri.truncLen - 2]'(by omega) := by
    have h1 := hsteps'_linkF (i + 1) (by omega)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
    rw [h1, chainEnd_eq_getElem_last (hsteps'_neP _ (List.getElem_mem hi_lt))]
    have hlen_pi : sri.path.length = sri.truncLen := by
      rw [hPi_take, List.length_take, Nat.min_eq_left htr_le]
    have hget : sri.path[sri.path.length - 1]'(by omega) =
        fullPi[(sri.truncLen - 2) + 1]'(by omega) := by
      have h2 : sri.path[sri.path.length - 1]'(by omega) =
          fullPi[sri.path.length - 1]'(by omega) := by simp only [hPi_take, List.getElem_take]
      rw [h2]; congr 1; omega
    rw [hget]; rfl
  have hvi_eq : G.otherEnd (hFi1.2 _ (chainStart_mem hFi1.1.nonempty)) = vi := by
    have hs : s(ui, G.otherEnd (hFi1.2 _ (chainStart_mem hFi1.1.nonempty))) =
        G.ends (Qi[sri.truncLen - 2]'(by omega)) :=
      (congrArg (s(·, G.otherEnd (hFi1.2 _ (chainStart_mem hFi1.1.nonempty)))) hui_eq).symm.trans
        ((G.otherEnd_spec _).trans (congrArg G.ends hstart_i1))
    rw [hstep_ui.2, Sym2.eq_iff] at hs
    have hstep_eq : vsi[sri.truncLen - 2 + 1]'(by rw [walkVerts_length]; omega) = vi := by
      congr 1; omega
    rw [hstep_eq] at hs
    rcases hs with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · have hdiag : (G.ends (Qi[sri.truncLen - 2]'(by omega))).IsDiag := by
        rw [hstep_ui.2, hstep_eq, ← h1]
        change s(ui, ui).IsDiag; simp
      exact (G.loopless _ hstep_ui.1 hdiag).elim
  have hyj_ne_piv : yj ≠ sri.pivot := fun heq =>
    hyj_not_Fi (heq ▸ mem_chainVerts.mpr ⟨chainStart sri.fan hFi.1.nonempty,
      chainStart_mem hFi.1.nonempty, hFi.2 _ (chainStart_mem _)⟩)
  have hyj_ne_yi : yj ≠ yi := fun heq =>
    hyj_not_Fi (heq ▸ mem_chainVerts.mpr ⟨chainEnd sri.fan hFi.1.nonempty,
      chainEnd_mem hFi.1.nonempty, G.otherEnd_mem _⟩)
  have hyj_ne_ui : yj ≠ ui := by
    by_cases hij1 : i + 1 < j
    · intro heq
      exact hyj_not_fan (i + 1) hij1 (by
        rw [heq, ← hui_eq]
        exact mem_chainVerts.mpr ⟨chainStart steps'[i + 1].fan hFi1.1.nonempty,
          chainStart_mem hFi1.1.nonempty, hFi1.2 _ (chainStart_mem _)⟩)
    · have hij_eq : i + 1 = j := by omega
      subst hij_eq
      rw [← hui_eq]
      exact fanVEnd_ne_pivot hFj
  by_cases hyj_vi : yj = vi
  · have hij_eq : i + 1 = j := by
      by_contra hne_j
      exact hyj_not_fan (i + 1) (by omega) (by
        rw [hyj_vi, ← hvi_eq]
        exact mem_chainVerts.mpr ⟨chainStart steps'[i + 1].fan hFi1.1.nonempty,
          chainStart_mem hFi1.1.nonempty, G.otherEnd_mem _⟩)
    have hne_tj : steps'.take j ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at this; omega
    have hgl_tj : (steps'.take j).getLast hne_tj = sri := by
      rw [List.getLast_eq_getElem]
      have hlen : (steps'.take j).length = j := by rw [List.length_take]; omega
      have hidx : j - 1 = i := by omega
      simp only [hlen, hidx, List.getElem_take, sri]
    have hyj_vstart : yj = G.otherEnd (hFj.2 _ (chainStart_mem hFj.1.nonempty)) := by
      subst hij_eq
      exact hyj_vi.trans hvi_eq.symm
    have ⟨hγα, hγβ, hδα, hδβ⟩ := hchain1_disj hne_tj hyj_vstart
    rw [hgl_tj] at hγα hγβ hδα hδβ
    rw [hyj_vi]
    exact bicolorDeg_shift_maxPathChain_take_end_v hψFi_prop hαiIcc hβiIcc hαjIcc hβjIcc
      hαj_ne_βj hγα hγβ hδα hδβ hend_i_mem hend_i_none
      (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi (by omega) htr_lt
  · have hmiss_eq := miss_shift_maxPathChain_take_of_ne hψFi_prop hαiIcc hβiIcc
      hend_i_mem hend_i_none (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi
      (m := sri.truncLen) (by omega) htr_le hwi (walkVerts_head? G yi Qi) hnodi
      hyj_ne_piv hyj_ne_yi hyj_ne_ui hyj_vi
    have hsh_i := isShiftable_maxPathChain_take hψFi_prop hαiIcc hβiIcc hend_i_mem hend_i_none
      (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi (by omega) htr_le
    rw [bicolorDeg_eq_count_not_miss hsh_i.shift_proper hαjIcc hβjIcc hαj_ne_βj,
      bicolorDeg_eq_count_not_miss hψFi_prop hαjIcc hβjIcc hαj_ne_βj, hmiss_eq]

/-! ### Lemma 5.7 (`Chain1` & `Chain2`) -/

/-- **Lemma 5.7 of [BernshteynD23]** (`arxiv.tex:2729-2762`, multigraph form):
let `C = F_0 + P_0 + ⋯ + F_{k-1} + P_{k-1}` be the chain at the start of an iteration of the
`while` loop (`MSVAInv`), and let `F_k + P_k` (`P_k = P | ℓ'`, `3 ≤ ℓ ≤ ℓ' < 2ℓ`) be the chain
formed at line 9 (`steps' = st.steps ++ [recK]`). Then for every `0 ≤ j ≤ k`:
1. (**`Chain1`**) `deg(vEnd(F_j); φ, α_j β_j) = 1`.
2. (**`Chain2`**) Every edge of `P_j.tail` (all edges of `P_j` except `Start(P_j)`) is colored
   `α_j` or `β_j` under `φ`.

Departure from [BernshteynD23] and [Dhawan24]:
The proof of Lemma 5.7 in [BernshteynD23] (`arxiv.tex:2751-2755`) asserts that for `j = i + 1`,
`vEnd(F_j) ∉ Start(F_j)` "by construction", so `M(ψ_i, vEnd(F_j)) = M(ψ_{i+1}, vEnd(F_j))`.
This fails both for length-1 fans (`F_j = (xy)` from the `else` branch of `NextChain`) and in
multigraphs when `End(F_j)` is parallel to `Start(F_j)`. The statement itself remains true:
by `lemma_A_2` / `lemma_5_3` (recorded in `CandInv.hInv3`), whenever `vEnd(F_j) = vStart(F_j)`,
`{α_j, β_j} ∩ {α_{j-1}, β_{j-1}} = ∅`, so gaining `β_{j-1}` at `vEnd(F_j)` leaves
`deg(vEnd(F_j); ·, α_j β_j)` unchanged (`bicolorDeg_shift_maxPathChain_take_end_v`). See
`corrections/cited.md`, "[BernshteynD23], Lemma 5.7". -/
theorem lemma_5_7 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ}
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hge : ¬ st.candP.length < 2 * ℓ) :
    let recK : StepRecord V E :=
      ⟨st.candF, st.candPivot, st.candP.take ℓ', st.candP, ℓ', st.candAlpha, st.candBeta⟩
    let steps' := st.steps ++ [recK]
    ∀ (j : ℕ) (hj : j < steps'.length),
      ∃ hFj : IsFan G steps'[j].pivot steps'[j].fan,
        bicolorDeg G φ steps'[j].alpha steps'[j].beta
          (fanVEnd G steps'[j].pivot steps'[j].fan hFj) = 1 ∧
        ∀ e' ∈ steps'[j].path.tail,
          φ e' = some steps'[j].alpha ∨ φ e' = some steps'[j].beta := by
  intro recK steps' j hj
  set k := st.steps.length
  have hsteps'_len : steps'.length = k + 1 := by simp [steps', k]
  have hc_k := hinv.hcand
  have hPlen_k : st.candP.length = 2 * ℓ := le_antisymm hc_k.hPlen (Nat.not_lt.mp hge)
  have hstep_inv : ∀ (r : ℕ) (hr : r < steps'.length),
      let sr := steps'[r]
      CandInv G κ φ e x ℓ (steps'.take r) sr.fan sr.pivot sr.fullPath sr.alpha sr.beta ∧
        sr.fullPath.length = 2 * ℓ ∧ ℓ ≤ sr.truncLen ∧ sr.truncLen < 2 * ℓ ∧
        sr.path = sr.fullPath.take sr.truncLen := by
    intro r hr
    by_cases hrk : r < k
    · have hget : steps'[r] = st.steps[r] := List.getElem_append_left hrk
      have htake : steps'.take r = st.steps.take r := List.take_append_of_le_length (by omega)
      simpa [hget, htake] using hinv.hsteps r hrk
    · have hr_eq : r = k := by omega
      subst hr_eq
      have hget : steps'[k]'(by omega) = recK := by simp [steps', k]
      have htake : steps'.take k = st.steps := by simp [steps', k]
      dsimp only
      rw [hget, htake]
      exact ⟨hc_k, hPlen_k, hℓ'1, hℓ'2, rfl⟩
  have hsteps'_fan : ∀ r (hr : r < steps'.length), IsFan G steps'[r].pivot steps'[r].fan :=
    fun r hr => (hstep_inv r hr).1.hF
  have hsteps'_neF : ∀ r ∈ steps', r.fan ≠ [] := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hsteps'_fan i hi).1.nonempty
  have hsteps'_neP : ∀ r ∈ steps', r.path ≠ [] := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨_, hflen, htr1, htr2, hpeq⟩ := hstep_inv i hi
    intro hnil; have := congrArg List.length hnil
    rw [hpeq, List.length_take, List.length_nil] at this; omega
  have hsteps'_linkFP : ∀ r (hr : r ∈ steps'),
      chainEnd r.fan (hsteps'_neF r hr) = chainStart r.path (hsteps'_neP r hr) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hc, hflen, htr1, htr2, hpeq⟩ := hstep_inv i hi
    have hne := hsteps'_neP _ (List.getElem_mem hi)
    rw [chainStart_eq_getElem_zero hne]
    have h0 : steps'[i].path[0]'(List.length_pos_iff.mpr hne) =
        steps'[i].fullPath[0]'(List.length_pos_iff.mpr hc.hPne) := by
      simp only [hpeq, List.getElem_take]
    rw [h0, ← chainStart_eq_getElem_zero hc.hPne, hc.hPstart]
  have hsteps'_linkF : ∀ (i : ℕ) (hi : i < steps'.length),
      chainStart steps'[i].fan (hsteps'_neF _ (List.getElem_mem hi)) =
        if i = 0 then e
        else chainEnd steps'[i - 1].path (hsteps'_neP _ (List.getElem_mem (by omega))) := by
    intro i hi
    by_cases hik : i < k
    · have h1 : steps'[i] = st.steps[i] := List.getElem_append_left hik
      have hstep_i := hinv.step_linkF i hik
      simp only [h1]
      by_cases hi0 : i = 0
      · simpa [hi0] using hstep_i
      · have h2 : steps'[i - 1]'(by omega) = st.steps[i - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simpa [hi0, h2] using hstep_i
    · have hik_eq : i = k := by omega
      subst hik_eq
      have h1 : steps'[k]'(by omega) = recK := by simp [steps', k]
      simp only [h1, recK]
      rw [hc_k.hstart, chainEnd_chainOfSteps e st.steps hinv.step_fan_ne_nil
        hinv.step_path_ne_nil hinv.step_linkFP hinv.step_linkF]
      by_cases hk0 : k = 0
      · have hnil : st.steps = [] := List.eq_nil_of_length_eq_zero hk0
        simp [hk0, hnil]
      · have hne : st.steps ≠ [] := fun h => hk0 (by simp [k, h])
        simp only [hne, ↓reduceDIte, hk0, ↓reduceIte]
        have h2 : steps'[k - 1]'(by omega) = st.steps.getLast hne := by
          rw [List.getLast_eq_getElem]; exact List.getElem_append_left (by omega)
        simp only [h2]
  obtain ⟨hcj, hflen_j, htr1_j, htr2_j, hpeq_j⟩ := hstep_inv j hj
  set sr := steps'[j]
  have hFj : IsFan G sr.pivot sr.fan := hcj.hF
  set Cj := chainOfSteps e (steps'.take j)
  set ψj := shift φ Cj
  have hviz_j := hcj.hInv3.resolve_left (by
    rintro ⟨_, hP1⟩; have := congrArg List.length hP1; simp at this; omega)
  obtain ⟨hαj_piv, hβj_piv, hVizj, hchain1_disj, _⟩ := hviz_j
  obtain ⟨_, hhopj, hαFj, hβFj, mj, _, hmj_le, hPj_full_eq⟩ := hVizj
  have hmj_eq : mj = 2 * ℓ := by
    have := congrArg List.length hPj_full_eq
    rw [List.length_take, Nat.min_eq_left hmj_le] at this; omega
  have hαjIcc : sr.alpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαj_piv).1
  have hβjIcc : sr.beta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβFj).1
  have hαj_ne_βj : sr.alpha ≠ sr.beta := fun heq => hβj_piv (heq ▸ hαj_piv)
  set yj := fanVEnd G sr.pivot sr.fan hFj
  set Qj := G.maxAltPath κ (shift ψj sr.fan) sr.alpha sr.beta yj
  have hfullPj_ge : 2 * ℓ ≤ (maxPathChain G κ (shift ψj sr.fan) sr.alpha sr.beta
      (chainEnd sr.fan hFj.1.nonempty) (hFj.2 _ (chainEnd_mem hFj.1.nonempty))).length :=
    hmj_eq ▸ hmj_le
  have hQj_len : 2 * ℓ - 1 ≤ Qj.length := by
    have h1 : (maxPathChain G κ (shift ψj sr.fan) sr.alpha sr.beta
        (chainEnd sr.fan hFj.1.nonempty) (hFj.2 _ (chainEnd_mem hFj.1.nonempty))).length =
        Qj.length + 1 := rfl
    omega
  -- Part A: `Chain1` under `ψj`: `bicolorDeg G ψj sr.alpha sr.beta yj = 1`.
  have hdeg_ψj : bicolorDeg G ψj sr.alpha sr.beta yj = 1 := by
    have hlt2 : bicolorDeg G ψj sr.alpha sr.beta yj < 2 := hhopj.2.2.2.2.2
    have hQj_ne : Qj ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmaxj := G.maxAltPath_spec hcj.hshF.shift_proper hαjIcc hβjIcc (Or.inr hβFj)
    have haltj : EdgeGraph.AltColors (shift ψj sr.fan) sr.alpha sr.beta Qj :=
      (hmaxj.symm.first_altColors_of_miss hβFj hQj_ne).1
    have hcol0 : shift ψj sr.fan (Qj[0]'(by omega)) = some sr.alpha := by
      simpa using haltj 0 (by omega)
    have hnotF0 : Qj[0]'(by omega) ∉ sr.fan := by
      intro hmem
      have hpiv_mem : sr.pivot ∈ G.ends (Qj[0]'(by omega)) := hFj.2 _ hmem
      have hα_miss : sr.alpha ∈ G.miss κ (shift ψj sr.fan) sr.pivot := by
        rwa [miss_shift_fan_pivot hFj hcj.hshF]
      exact (EdgeGraph.mem_miss.mp hα_miss).2 _ (hFj.1.edges_mem _ hmem) hpiv_mem hcol0
    have hψj_col0 : ψj (Qj[0]'(by omega)) = some sr.alpha := by
      rwa [shift_of_not_mem hnotF0] at hcol0
    obtain ⟨hwj, _, _⟩ := walkVerts_maxAltPath_spec hcj.hshF.shift_proper hαjIcc hβjIcc (Or.inr hβFj)
    have hstep0 := hwj.2 0 (by change 0 < Qj.length; omega)
    have hyj_mem0 : yj ∈ G.ends (Qj[0]'(by omega)) := by
      rw [hstep0.2]
      have h0 : (walkVerts G yj Qj)[0]'(by rw [walkVerts_length]; omega) = yj := by
        have hhd := walkVerts_head? G yj Qj
        have hne := walkVerts_ne_nil G yj Qj
        have hget0 : (walkVerts G yj Qj).head? =
            some ((walkVerts G yj Qj)[0]'(List.length_pos_iff.mpr hne)) := by
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
        rw [hget0, Option.some.injEq] at hhd; exact hhd
      rw [h0]; exact Sym2.mem_mk_left _ _
    have hge1 : 1 ≤ bicolorDeg G ψj sr.alpha sr.beta yj := by
      refine Finset.card_pos.mpr ⟨Qj[0]'(by omega), ?_⟩
      simp only [bicolorIncident, Finset.mem_filter]
      exact ⟨EdgeGraph.mem_incident.mpr ⟨hstep0.1, hyj_mem0⟩, Or.inl hψj_col0⟩
    omega
  -- Part B: Telescope `lemma_5_7_deg_step` from `0` to `j`!
  have hdeg_tele : ∀ r (hr : r ≤ j),
      bicolorDeg G (shift φ (chainOfSteps e (steps'.take r))) sr.alpha sr.beta yj =
      bicolorDeg G φ sr.alpha sr.beta yj := by
    intro r hr
    induction r with
    | zero =>
      have hshift_e : shift φ [e] = φ := by
        funext e'
        have hstart_none : φ e = none := by
          have hc0 := (hstep_inv 0 (by omega)).1.hshC
          have h0 : chainOfSteps e (steps'.take 0) = [e] := rfl
          rw [h0] at hc0
          exact hc0.2.1
        by_cases h : e' = e
        · subst h; simp [shift, hstart_none]
        · simp [shift, Function.update_of_ne h]
      simp [chainOfSteps, hshift_e]
    | succ r ih =>
      rw [lemma_5_7_deg_step hℓ hstep_inv hsteps'_neF hsteps'_neP hsteps'_linkFP hsteps'_linkF
        hj (by omega) hFj hαjIcc hβjIcc hαj_ne_βj hchain1_disj, ih (by omega)]
  have hChain1 : bicolorDeg G φ sr.alpha sr.beta yj = 1 :=
    (hdeg_tele j (le_refl j)).symm.trans hdeg_ψj
  -- Part C: `Chain2`: every `e' ∈ sr.path.tail` has `φ e' = some sr.alpha ∨ φ e' = some sr.beta`.
  have hChain2 : ∀ e' ∈ sr.path.tail, φ e' = some sr.alpha ∨ φ e' = some sr.beta := by
    intro e' he'
    have hPj_take : sr.path = (maxPathChain G κ (shift ψj sr.fan) sr.alpha sr.beta
        (chainEnd sr.fan hFj.1.nonempty) (hFj.2 _ (chainEnd_mem hFj.1.nonempty))).take sr.truncLen := by
      rw [hpeq_j, hPj_full_eq, List.take_take, Nat.min_eq_left (by omega)]
    have hPj_tail : sr.path.tail = Qj.take (sr.truncLen - 1) := by
      rw [hPj_take]; cases h : sr.truncLen with | zero => omega | succ n => rfl
    have he'_Qj : e' ∈ Qj := List.mem_of_mem_take (hPj_tail ▸ he')
    have hmaxj := G.maxAltPath_spec hcj.hshF.shift_proper hαjIcc hβjIcc (Or.inr hβFj)
    have hcol_ψj' : shift ψj sr.fan e' = some sr.alpha ∨ shift ψj sr.fan e' = some sr.beta := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he'_Qj
      rcases hmaxj.1.2 with ha | hb
      · have := ha idx hidx; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
      · have := hb idx hidx; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
    have hnot_Fj : e' ∉ sr.fan := by
      have hav := vizing_tail_avoids_pivot hFj hcj.hshF hαj_piv hβFj (m := sr.truncLen)
        (by omega) (le_trans (le_of_lt htr2_j) hfullPj_ge) (Or.inl (lt_of_lt_of_le htr2_j hfullPj_ge))
      exact (hav e' (by rw [← hPj_take]; exact he')).2
    have hcol_ψj : ψj e' = some sr.alpha ∨ ψj e' = some sr.beta := by
      rwa [shift_of_not_mem hnot_Fj] at hcol_ψj'
    have hnot_Cj : e' ∉ Cj := by
      intro hmem_Cj
      have hdisj := disj_chainOfSteps_of_nonint (e0 := e) (steps := steps'.take j)
        (fun r hr => by
          have hr' : r < j := by rw [List.length_take] at hr; omega
          simpa [List.getElem_take] using hsteps'_fan r (by omega))
        (fun r hr => hsteps'_neP r (List.mem_of_mem_take hr))
        (fun r hr => hsteps'_linkFP r (List.mem_of_mem_take hr))
        (fun r hr => by
          have hr' : r < j := by rw [List.length_take] at hr; omega
          have h := hsteps'_linkF r (by omega)
          simp only [List.getElem_take] at h ⊢
          split_ifs at h ⊢ <;> exact h)
        (fun r hr => by
          have hr' : r < j := by rw [List.length_take] at hr; omega
          have hni := (hcj.hnonint r j (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hr').1
          have hget_r : (stepPairs (steps'.take j) ++ [(sr.fan, sr.fullPath)])[r]'(by simp [stepPairs]; omega) =
              ((steps'.take j)[r].fan, (steps'.take j)[r].path) := by
            rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
          have hget_j : (stepPairs (steps'.take j) ++ [(sr.fan, sr.fullPath)])[j]'(by simp [stepPairs]; omega) =
              (sr.fan, sr.fullPath) := by
            rw [List.getElem_append_right (by simp [stepPairs])]
            simp [stepPairs, Nat.min_eq_left (le_of_lt hj)]
          rwa [hget_r, hget_j] at hni)
        (fun r hr => by
          have hr' : r < j := by rw [List.length_take] at hr; omega
          have hni := (hcj.hnonint r j (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hr').2
          have hget_r : (stepPairs (steps'.take j) ++ [(sr.fan, sr.fullPath)])[r]'(by simp [stepPairs]; omega) =
              ((steps'.take j)[r].fan, (steps'.take j)[r].path) := by
            rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
          have hget_j : (stepPairs (steps'.take j) ++ [(sr.fan, sr.fullPath)])[j]'(by simp [stepPairs]; omega) =
              (sr.fan, sr.fullPath) := by
            rw [List.getElem_append_right (by simp [stepPairs])]
            simp [stepPairs, Nat.min_eq_left (le_of_lt hj)]
          rwa [hget_r, hget_j] at hni)
      have he'_in_cand : e' ∈ chainSum sr.fan sr.fullPath :=
        mem_chainSum_iff.mpr (Or.inr ((List.take_sublist sr.truncLen sr.fullPath).tail.subset (hpeq_j ▸ he')))
      have heq_end := hdisj e' hmem_Cj he'_in_cand
      rw [← hcj.hstart] at heq_end
      exact hnot_Fj (heq_end ▸ chainStart_mem hFj.1.nonempty)
    rwa [show ψj e' = φ e' from shift_of_not_mem hnot_Cj] at hcol_ψj
  exact ⟨hFj, hChain1, hChain2⟩

end Vizing.MSVA
