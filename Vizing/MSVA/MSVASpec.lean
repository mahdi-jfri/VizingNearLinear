module

public import Vizing.MSVA.MSVAInv

/-!
# MSVA Invariant Preservation (Lemma 5.6 of [BernshteynD23], multigraph form)

This file proves **Lemma 5.6 of [BernshteynD23]** (`arxiv.tex:2694-2723`, multigraph form):
- `lemma_5_6_init`: `msvaInit` satisfies `MSVAInv` (`Inv1`–`Inv3`, exact `psi`/`visV`/`visE`).
- `lemma_5_6_step`: every `msvaStep` that returns `.cont st' delta hit` (whether a forward
  append or a rollback to step `j ≤ k`) preserves `MSVAInv`.
- `lemma_5_6_loop` and `lemma_5_6_run`: over any sequence of valid truncation lengths
  `ℓ' ∈ [ℓ, 2ℓ - 1]` (`ℓ ≥ 3`), `msvaLoop` / `msvaRun` never fails, preserves `MSVAInv` while
  running, and when it returns `.done C deltas steps`, `C` is a `φ`-happy chain starting at `e`
  with all tail edges colored under `φ`.
-/

@[expose] public section

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Helper lemmas for chain disjointness, shiftability, and rollback -/

/-- If `steps` satisfies the linking and fan conditions and `D` is vertex-disjoint from every
`F_i` and edge-disjoint from every `EInt(P_i)` (`i < steps.length`), then `chainOfSteps e steps`
and `D` can share only `chainEnd (chainOfSteps e steps)`. -/
theorem disj_chainOfSteps_of_nonint [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {e0 : E} {steps : List (StepRecord V E)}
    (hFan : ∀ i (hi : i < steps.length), IsFan G steps[i].pivot steps[i].fan)
    (hneP : ∀ r ∈ steps, r.path ≠ [])
    (hlinkFP : ∀ r (hr : r ∈ steps),
      chainEnd r.fan (by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        exact (hFan i hi).1.nonempty) = chainStart r.path (hneP r hr))
    (hlinkF : ∀ (i : ℕ) (hi : i < steps.length),
      chainStart steps[i].fan (hFan i hi).1.nonempty =
        if i = 0 then e0
        else chainEnd steps[i - 1].path (hneP _ (List.getElem_mem (by omega))))
    {D : List E}
    (hdisjV : ∀ i (hi : i < steps.length), Disjoint (chainVerts G steps[i].fan) (chainVerts G D))
    (hdisjE : ∀ i (hi : i < steps.length), Disjoint (internalEdges steps[i].path) (chainEdges D)) :
    ∀ e' ∈ chainOfSteps e0 steps, e' ∈ D →
      e' = chainEnd (chainOfSteps e0 steps) (chainOfSteps_ne_nil e0 steps) := by
  have hneF : ∀ r ∈ steps, r.fan ≠ [] := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hFan i hi).1.nonempty
  intro e' heC heD
  rcases mem_chainOfSteps_cases e0 steps hneF hneP hlinkF heC with heEnd | ⟨i, hi, hF | hP⟩
  · rw [chainEnd_chainOfSteps e0 steps hneF hneP hlinkFP hlinkF]
    exact heEnd
  · exfalso
    have hpiv : steps[i].pivot ∈ G.ends e' := (hFan i hi).2 e' hF
    have hv1 : steps[i].pivot ∈ chainVerts G steps[i].fan :=
      mem_chainVerts.mpr ⟨e', hF, hpiv⟩
    have hv2 : steps[i].pivot ∈ chainVerts G D :=
      mem_chainVerts.mpr ⟨e', heD, hpiv⟩
    exact Finset.disjoint_left.mp (hdisjV i hi) hv1 hv2
  · exfalso
    exact Finset.disjoint_left.mp (hdisjE i hi) hP (by simp [chainEdges, heD])

/-- If `C` is `φ`-shiftable with colored tail, `D` is `(Shift(φ, C))`-shiftable with colored
tail, `End(C) = Start(D)`, and `C ∩ D ⊆ {End(C)}`, then `(C + D).tail` is colored under `φ`. -/
theorem tail_colored_chainSum [DecidableEq E] {φ : E → Option ℕ} {C D : List E}
    (hCne : C ≠ []) (hDne : D ≠ [])
    (hCcol : ∀ e' ∈ C.tail, φ e' ≠ none)
    (hDcol : ∀ e' ∈ D.tail, shift φ C e' ≠ none)
    (hlink : chainEnd C hCne = chainStart D hDne)
    (hDnodup : D.Nodup)
    (hdisj : ∀ e' ∈ C, e' ∈ D → e' = chainEnd C hCne) :
    ∀ e' ∈ (chainSum C D).tail, φ e' ≠ none := by
  intro e' he'
  have htail : (chainSum C D).tail = C.tail ++ D.tail := by
    cases C with
    | nil => exact absurd rfl hCne
    | cons a t => simp [chainSum]
  rw [htail, List.mem_append] at he'
  rcases he' with h1 | h2
  · exact hCcol e' h1
  · have hnotC : e' ∉ C := by
      intro hmem
      have hEq := hdisj e' hmem (List.mem_of_mem_tail h2)
      cases D with
      | nil => exact absurd rfl hDne
      | cons a t =>
        have ha : a = e' := by simpa [chainStart] using hlink.symm.trans hEq.symm
        rw [← ha] at h2
        exact (List.nodup_cons.mp hDnodup).1 h2
    have := hDcol e' h2
    rwa [shift_of_not_mem hnotC] at this

/-- Extracting `WalkVertices` for `P.tail` when `P = [e₀]` or `P` is a prefix of `maxPathChain`. -/
theorem walkVerts_of_candP [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {ψ : E → Option ℕ}
    {u : V} {F P : List E} (hF : IsFan G u F) (hshF : IsShiftable G κ ψ F)
    (hcase : P = [chainEnd F hF.1.nonempty] ∨
      ∃ α β, α ∈ G.miss κ ψ u ∧ IsVizingChain G κ ψ α β u F P) :
    G.WalkVertices P.tail (walkVerts G (fanVEnd G u F hF) P.tail) ∧
      (∀ e' ∈ P.tail, e' ∈ G.edges) := by
  rcases hcase with hP1 | ⟨α, β, hαu, hViz⟩
  · subst hP1
    exact ⟨by simp [walkVerts]; exact EdgeGraph.WalkVertices.nil _, by simp⟩
  · obtain ⟨_, _, _, hβF, m, hm1, hm_le, hPeq⟩ := hViz
    have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαu).1
    have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
    have hψF : G.IsPartialColoring κ (shift ψ F) := hshF.shift_proper
    obtain ⟨hw, _, _⟩ := walkVerts_maxAltPath_spec hψF hαIcc hβIcc (Or.inr hβF)
    set Q := G.maxAltPath κ (shift ψ F) α β (fanVEnd G u F hF)
    have hPt : P.tail = Q.take (m - 1) := by
      rw [hPeq]; cases m with | zero => omega | succ k => rfl
    have hm1_le : m - 1 ≤ Q.length := by
      have : (maxPathChain G κ (shift ψ F) α β (chainEnd F hF.1.nonempty)
          (hF.2 _ (chainEnd_mem hF.1.nonempty))).length = Q.length + 1 := rfl
      omega
    rw [hPt, walkVerts_take]
    refine ⟨hw.take (m - 1) hm1_le, fun e' he' => ?_⟩
    exact (G.maxAltPath_spec hψF hαIcc hβIcc (Or.inr hβF)).1.1.edges_mem
      (List.mem_of_mem_take he')

/-- Shifting by `(tailChain (steps'.drop j)).reverse` restores `shift φ (chainOfSteps e (steps'.take j))`. -/
theorem shift_rollback_eq [DecidableEq E] {φ : E → Option ℕ} {e0 : E}
    {steps' : List (StepRecord V E)} {j : ℕ} (hj : j < steps'.length)
    (hneF : ∀ r ∈ steps', r.fan ≠ [])
    (hneP : ∀ r ∈ steps', r.path ≠ [])
    (hlinkFP : ∀ r (hr : r ∈ steps'), chainEnd r.fan (hneF r hr) = chainStart r.path (hneP r hr))
    (hlinkF : ∀ (i : ℕ) (hi : i < steps'.length),
      chainStart steps'[i].fan (hneF _ (List.getElem_mem hi)) =
        if i = 0 then e0
        else chainEnd steps'[i - 1].path (hneP _ (List.getElem_mem (by omega))))
    (hnodup : (chainOfSteps e0 steps').Nodup) :
    shift (shift φ (chainOfSteps e0 steps')) (tailChain (steps'.drop j)).reverse =
      shift φ (chainOfSteps e0 (steps'.take j)) := by
  set pre := steps'.take j
  set suf := steps'.drop j
  have hsplit_list : pre ++ suf = steps' := List.take_append_drop j steps'
  have hsuf_ne : suf ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    simp [suf] at this; omega
  have hsuf_F : ∀ r ∈ suf, r.fan ≠ [] := fun r hr => hneF r (List.mem_of_mem_drop hr)
  have hC_split : chainOfSteps e0 steps' = chainSum (chainOfSteps e0 pre) (tailChain suf) := by
    rw [← hsplit_list]
    exact chainOfSteps_split e0 pre suf hsuf_ne hsuf_F
  set Cj := chainOfSteps e0 pre
  set T := tailChain suf
  have hCj_ne : Cj ≠ [] := chainOfSteps_ne_nil e0 pre
  have hT_ne : T ≠ [] := tailChain_ne_nil hsuf_ne hsuf_F
  have hpre_F : ∀ r ∈ pre, r.fan ≠ [] := fun r hr => hneF r (List.mem_of_mem_take hr)
  have hpre_P : ∀ r ∈ pre, r.path ≠ [] := fun r hr => hneP r (List.mem_of_mem_take hr)
  have hpre_FP : ∀ r (hr : r ∈ pre), chainEnd r.fan (hpre_F r hr) = chainStart r.path (hpre_P r hr) :=
    fun r hr => hlinkFP r (List.mem_of_mem_take hr)
  have hpre_link : ∀ (i : ℕ) (hi : i < pre.length),
      chainStart pre[i].fan (hpre_F _ (List.getElem_mem hi)) =
        if i = 0 then e0
        else chainEnd pre[i - 1].path (hpre_P _ (List.getElem_mem (by omega))) := by
    intro i hi
    have hilt : i < steps'.length := by simp [pre] at hi; omega
    have h := hlinkF i hilt
    simp only [pre, List.getElem_take] at h ⊢
    split_ifs at h ⊢ <;> exact h
  have hlink_j : chainEnd Cj hCj_ne = chainStart T hT_ne := by
    rw [chainEnd_chainOfSteps e0 pre hpre_F hpre_P hpre_FP hpre_link]
    have hsuf_cons : ∃ rs, suf = steps'[j] :: rs :=
      ⟨steps'.drop (j + 1), List.drop_eq_getElem_cons hj⟩
    obtain ⟨rs, hrs⟩ := hsuf_cons
    have hTstart : chainStart T hT_ne = chainStart steps'[j].fan (hneF _ (List.getElem_mem hj)) := by
      have := chainStart_tailChain (r := steps'[j]) (rs := rs) (hneF _ (List.getElem_mem hj))
      simpa [T, hrs] using this
    rw [hTstart, hlinkF j hj]
    by_cases hj0 : j = 0
    · subst hj0; simp [pre]
    · have hpre_ne : pre ≠ [] := by
        intro hnil
        have hlen : pre.length = j := by simp [pre]; omega
        rw [hnil] at hlen; simp at hlen; omega
      simp only [hpre_ne, ↓reduceDIte, hj0, ↓reduceIte]
      have hgl : pre.getLast hpre_ne = steps'[j - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have hlen : pre.length = j := by simp [pre]; omega
        simp only [pre, hlen, List.getElem_take]
      simp only [hgl]
  rw [hC_split] at hnodup ⊢
  have hnd_app := List.nodup_append.mp hnodup
  have hCj_nd : Cj.Nodup := hnd_app.1
  have hTtail_nd : T.tail.Nodup := hnd_app.2.1
  have hTtail_disj : ∀ e' ∈ Cj, e' ∉ T.tail := fun e' he1 he2 => hnd_app.2.2 e' he1 e' he2 rfl
  have hT_nd : T.Nodup := by
    cases hT : T with
    | nil => exact absurd hT hT_ne
    | cons a t =>
      rw [List.nodup_cons]
      refine ⟨?_, by simpa [hT] using hTtail_nd⟩
      have ha_eq : a = chainEnd Cj hCj_ne := by
        have := hlink_j.symm; simpa [chainStart, hT] using this
      rw [ha_eq]
      exact fun hm => hTtail_disj (chainEnd Cj hCj_ne) (chainEnd_mem hCj_ne) (by simpa [hT] using hm)
  have hdisj : ∀ e' ∈ Cj, e' ∈ T → e' = chainEnd Cj hCj_ne := by
    intro e' he1 he2
    cases hT : T with
    | nil => exact absurd hT hT_ne
    | cons a t =>
      rw [hT, List.mem_cons] at he2
      rcases he2 with rfl | ht
      · simpa [chainStart, hT] using hlink_j.symm
      · exact absurd (by simpa [hT] using ht) (hTtail_disj e' he1)
  rw [← shift_chainSum hCj_nd hT_nd hCj_ne hT_ne hlink_j hdisj]
  have hstart_none : shift φ Cj (chainStart T hT_ne) = none := by
    rw [← hlink_j]
    exact shift_chainEnd hCj_nd hCj_ne
  exact shift_reverse_shift hT_nd hT_ne hstart_none

/-- In Case 2 of `lemma_5_3` (`{γ, δ} = {α_next, β_next}`), whenever `e_pen ∈ G.edges` is
incident to `u`, colored `β` under `ψ`, avoids `F`, and avoids `P.tail` (from `scanIntersection = none`),
if `fullP.length ≤ 2ℓ` then `maxAltPathEnd ≠ u` (same argument as Lemma 5.5, extended to
`fullP.length = 2ℓ` as well!). -/
private theorem nextChain_case2_ne_pivot [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {ψ : E → Option ℕ} {u : V} {F P : List E} {α β ℓ : ℕ}
    (hF : IsFan G u F) (hshF : IsShiftable G κ ψ F)
    (hαu : α ∈ G.miss κ ψ u)
    (hno_αβ : ∀ e' ∈ F, ψ e' ≠ some α ∧ ψ e' ≠ some β)
    (hViz : IsVizingChain G κ ψ α β u F P)
    (hPeq : P = (maxPathChain G κ (shift ψ F) α β (chainEnd F hF.1.nonempty)
      (hF.2 _ (chainEnd_mem hF.1.nonempty))).take (2 * ℓ))
    {e_pen : E} (hpen_edge : e_pen ∈ G.edges) (hpen_u : u ∈ G.ends e_pen)
    (hpen_col : ψ e_pen = some β) (hpen_not_Ptail : e_pen ∉ P.tail)
    (hle : (maxPathChain G κ (shift ψ F) α β (chainEnd F hF.1.nonempty)
      (hF.2 _ (chainEnd_mem hF.1.nonempty))).length ≤ 2 * ℓ) :
    G.maxAltPathEnd κ (shift ψ F) α β (fanVEnd G u F hF) ≠ u := by
  obtain ⟨_, _, _, hβF, _, _, _, _⟩ := hViz
  let ψ' := shift ψ F
  let y := fanVEnd G u F hF
  let fullP := maxPathChain G κ ψ' α β (chainEnd F hF.1.nonempty)
    (hF.2 _ (chainEnd_mem hF.1.nonempty))
  let Q := G.maxAltPath κ ψ' α β y
  have hψ'_prop : G.IsPartialColoring κ ψ' := hshF.shift_proper
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαu).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
  have hPfull : P = fullP := by rw [hPeq, List.take_of_length_le hle]
  have hPtail : P.tail = Q := by rw [hPfull]; rfl
  obtain ⟨hw, _, hlast⟩ := walkVerts_maxAltPath_spec hψ'_prop hαIcc hβIcc (Or.inr hβF)
  intro heq_u
  by_cases hQnil : Q = []
  · have hend_y : G.maxAltPathEnd κ ψ' α β y = y := by
      have h1 : (walkVerts G y Q).getLast (walkVerts_ne_nil G y Q) = y := by
        simp [hQnil, walkVerts]
      exact hlast.symm.trans h1
    exact fanVEnd_ne_pivot hF (hend_y.symm.trans heq_u)
  · let e_last := Q.getLast hQnil
    have helast_mem : e_last ∈ Q := List.getLast_mem hQnil
    have hmax := G.maxAltPath_spec hψ'_prop hαIcc hβIcc (Or.inr hβF)
    have hu_elast : u ∈ G.ends e_last := by
      have hpos : 0 < Q.length := List.length_pos_iff.mpr hQnil
      have hstep := hw.2 (Q.length - 1) (by change Q.length - 1 < Q.length; omega)
      have hgl : e_last = Q[Q.length - 1]'(by omega) := List.getLast_eq_getElem hQnil
      rw [hgl, hstep.2]
      have hidx : Q.length - 1 + 1 = (walkVerts G y Q).length - 1 := by
        rw [walkVerts_length]; omega
      have hlast_eq : (walkVerts G y Q)[Q.length - 1 + 1]'(by rw [walkVerts_length]; omega) = u := by
        have h1 : (walkVerts G y Q)[Q.length - 1 + 1]'(by rw [walkVerts_length]; omega) =
            (walkVerts G y Q)[(walkVerts G y Q).length - 1]'(by rw [walkVerts_length]; omega) := by
          congr 1
        rw [h1, ← List.getLast_eq_getElem (walkVerts_ne_nil G y Q), hlast, heq_u]
      rw [hlast_eq]; exact Sym2.mem_mk_right _ _
    have hα_u_ψ' : α ∈ G.miss κ ψ' u := by rwa [miss_shift_fan_pivot hF hshF]
    have hψ'_elast : ψ' e_last = some β := by
      have hcol : ψ' e_last = some α ∨ ψ' e_last = some β := by
        obtain ⟨i, hi, heq_i⟩ := List.getElem_of_mem helast_mem
        rw [← heq_i]
        rcases hmax.1.2 with ha | hb
        · have := ha i hi; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
        · have := hb i hi; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
      rcases hcol with hαc | hβc
      · exact absurd hαc ((EdgeGraph.mem_miss.mp hα_u_ψ').2 _ (hmax.1.1.edges_mem helast_mem) hu_elast)
      · exact hβc
    have hpen_not_F : e_pen ∉ F := fun hm => (hno_αβ e_pen hm).2 hpen_col
    have hψ'_pen : ψ' e_pen = some β := by
      dsimp only [ψ']; rw [shift_of_not_mem hpen_not_F]; exact hpen_col
    have heq_e : e_last = e_pen := by
      by_contra hne
      exact hψ'_prop.2 e_last (hmax.1.1.edges_mem helast_mem) e_pen hpen_edge hne
        ⟨u, hu_elast, hpen_u⟩ β hψ'_elast hψ'_pen
    exact hpen_not_Ptail (heq_e ▸ hPtail.symm ▸ helast_mem)

/-- In Case 2 of `lemma_5_3`, given `nextChain_case2_ne_pivot`, we get `IsShiftable`, colored tail,
and the `hInv3` disjunction for `F + P`. -/
private theorem nextChain_case2_inv3 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {ψ : E → Option ℕ} {u : V} {F P : List E} {α β ℓ : ℕ}
    (hF : IsFan G u F) (hshF : IsShiftable G κ ψ F) (hFcol : ∀ e' ∈ F.tail, ψ e' ≠ none)
    (hαu : α ∈ G.miss κ ψ u) (hViz : IsVizingChain G κ ψ α β u F P)
    (hPeq : P = (maxPathChain G κ (shift ψ F) α β (chainEnd F hF.1.nonempty)
      (hF.2 _ (chainEnd_mem hF.1.nonempty))).take (2 * ℓ))
    (hℓ : 1 ≤ ℓ)
    (hne_piv : (maxPathChain G κ (shift ψ F) α β (chainEnd F hF.1.nonempty)
      (hF.2 _ (chainEnd_mem hF.1.nonempty))).length ≤ 2 * ℓ →
      G.maxAltPathEnd κ (shift ψ F) α β (fanVEnd G u F hF) ≠ u) :
    IsShiftable G κ ψ (chainSum F P) ∧
      (∀ e' ∈ (chainSum F P).tail, ψ e' ≠ none) ∧
      (P.length = 2 * ℓ ∨
       (IsSuccessfulFan G κ ψ α β u F ∧
        P = maxPathChain G κ (shift ψ F) α β (chainEnd F hF.1.nonempty)
          (hF.2 _ (chainEnd_mem hF.1.nonempty)) ∧
        IsHappyChain G κ ψ (chainSum F P))) := by
  obtain ⟨_, hhopF, hαF, hβF, _, _, _, _⟩ := hViz
  let ψ' := shift ψ F
  let y := fanVEnd G u F hF
  let fullP := maxPathChain G κ ψ' α β (chainEnd F hF.1.nonempty)
    (hF.2 _ (chainEnd_mem hF.1.nonempty))
  have hψ'_prop : G.IsPartialColoring κ ψ' := hshF.shift_proper
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαu).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
  by_cases hgt : 2 * ℓ < fullP.length
  · have hcomb := vizing_chainSum_shiftable hF hshF hFcol hαu hβF (m := 2 * ℓ)
      (by omega) (le_of_lt hgt) (Or.inl hgt)
    have hPlen : P.length = 2 * ℓ := by
      have := congrArg List.length hPeq
      rw [this, List.length_take, Nat.min_eq_left (le_of_lt hgt)]
    exact ⟨hPeq.symm ▸ hcomb.1, hPeq.symm ▸ hcomb.2.1, Or.inl hPlen⟩
  · have hle : fullP.length ≤ 2 * ℓ := Nat.not_lt.mp hgt
    have hne_u : G.maxAltPathEnd κ ψ' α β y ≠ u := hne_piv hle
    have hPfull : P = fullP := by rw [hPeq, List.take_of_length_le hle]
    have hsucc : IsSuccessfulFan G κ ψ α β u F := by
      refine ⟨hhopF, fun hrel => hne_u ?_⟩
      exact ((bicolorRelated_iff_eq_maxAltPathEnd hψ'_prop hαIcc hβIcc
        (fanVEnd_ne_pivot hF) (Or.inr hβF) (Or.inl hαF)).mp hrel.symm).symm
    have hcomb := vizing_chainSum_shiftable hF hshF hFcol hαu hβF (m := fullP.length)
      (by simp [fullP, maxPathChain]) (le_refl _) (Or.inr hne_u)
    rw [List.take_length] at hcomb
    rw [hPfull]
    refine ⟨hcomb.1, hcomb.2.1, ?_⟩
    by_cases heq2 : fullP.length = 2 * ℓ
    · exact Or.inl heq2
    · exact Or.inr ⟨hsucc, rfl, vizing_chainSum_happy hF hshF hFcol hαu hβF hsucc⟩

/-! ### Lemma 5.6: Base case (`msvaInit`) -/

/-- **Lemma 5.6 of [BernshteynD23] (base case, multigraph form)**:
the initial state `msvaInit G κ φ e x hx ℓ` satisfies `MSVAInv` (including `Inv1`–`Inv3`). -/
theorem lemma_5_6_init [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    MSVAInv G κ φ e x ℓ (msvaInit G κ φ e x hx ℓ) := by
  have hspec52 := lemma_5_2 hφ hκ hμ he hnone hx hℓ
  unfold msvaInit
  set out := firstChain G κ φ e hx ℓ
  obtain ⟨hF, hstart, hshF, hFcol, hPne, hPstart, hPlen, _, hshFP, hFPcol, hhappy_lt, hcases⟩ :=
    hspec52
  have hshift_e : shift φ [e] = φ := by
    funext e'
    by_cases h : e' = e
    · subst h; simp [shift, hnone]
    · simp [shift, Function.update_of_ne h]
  have hsum_e : chainSum [e] (chainSum out.fan out.path) = chainSum out.fan out.path := by
    have hstart_sum : chainStart (chainSum out.fan out.path) (chainSum_ne_nil hF.1.nonempty) = e := by
      rw [chainStart_chainSum hF.1.nonempty, hstart]
    rw [← hstart_sum]
    exact chainSum_singleton_left (chainSum_ne_nil hF.1.nonempty)
  refine ⟨rfl, fun r hr => by simp at hr, ?_, by simp [chainOfSteps, hshift_e],
    fun v r => by simp, fun e' r => by simp⟩
  refine
    { hshC := by simpa [chainOfSteps] using IsShiftable.singleton hφ he hnone
      hF := hF
      hstart := by simpa [chainOfSteps, chainEnd] using hstart
      hpivot := by simp
      hshF := by simpa [chainOfSteps, hshift_e] using hshF
      hFcol := by simpa [chainOfSteps, hshift_e] using hFcol
      hPne := hPne
      hPstart := hPstart
      hPlen := hPlen
      hshFP := by simpa [chainOfSteps, hshift_e] using hshFP
      hFPcol := by simpa [chainOfSteps, hshift_e] using hFPcol
      hnonint := fun i j hi hj hij => by simp [stepPairs] at hi hj; omega
      hshAll := by simpa [chainOfSteps, hsum_e] using hshFP
      hAllCol := by simpa [chainOfSteps, hsum_e] using hFPcol
      hInv3 := ?_ }
  simp only [chainOfSteps, List.foldl_nil, hshift_e]
  rcases hcases with ⟨hhappy, hP1⟩ | ⟨hαx, hβx, hViz, hlen_or⟩
  · exact Or.inl ⟨hhappy, hP1⟩
  · refine Or.inr ⟨hαx, hβx, hViz, fun h => absurd rfl h, ?_⟩
    by_cases hlt : out.path.length < 2 * ℓ
    · rcases hlen_or with hlen2 | ⟨hsucc, hPfull⟩
      · omega
      · exact Or.inr ⟨hsucc, hPfull, hhappy_lt hlt⟩
    · exact Or.inl (by omega)

/-! ### Lemma 5.6: Inductive step (`msvaStep`) -/

/-- **Lemma 5.6 of [BernshteynD23] (inductive step, multigraph form)**:
for `ℓ ≥ 3` and `ℓ ≤ ℓ' < 2ℓ`, whenever `msvaStep` continues with `st'`, `st'` satisfies
`MSVAInv` (covering both rollback and forward append). -/
theorem lemma_5_6_step [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st st' : MSVAState V E} {delta : ℤ}
    {hit : Option (Intersection V E)}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hstep : msvaStep G κ ℓ st ℓ' = .cont st' delta hit) :
    MSVAInv G κ φ e x ℓ st' := by
  unfold msvaStep at hstep
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep; simp at hstep
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hstep
    dsimp only at hstep
    obtain ⟨hu, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, hα_not_v, hβ_not_u,
        hsh_segK, hcol_segK, e_pen, hpen_int, hpen_edge, hpen_u, hpen_col⟩ :=
      lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hlt
    rw [dite_eq_left_of_eq_true (eq_true hu)] at hstep
    set k := st.steps.length
    set Pk := st.candP.take ℓ'
    set β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    set α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    set segK := chainSum st.candF Pk
    set ψ_next := shift st.psi segK
    set fanVertsK := st.candPivot :: fanLeaves G st.candPivot st.candF
    set visV_next := markVerts st.visV fanVertsK (some k)
    set visE_next := markEdges st.visE Pk.tail.dropLast (some k)
    set yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    set vsK := walkVerts G yK Pk.tail
    set u := vsK.getD (ℓ' - 2) st.candPivot
    set uv := Pk.getLastD st.startEdge
    set recK : StepRecord V E :=
      ⟨st.candF, st.candPivot, Pk, st.candP, ℓ', st.candAlpha, st.candBeta⟩
    set steps' := st.steps ++ [recK]
    set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
    -- Shared properties of `steps'`, `chainOfSteps e steps'`, `visV_next`, `visE_next`.
    have hc := hinv.hcand
    have hFk := hc.hF
    have hPlen_eq : st.candP.length = 2 * ℓ := le_antisymm hc.hPlen (Nat.not_lt.mp hlt)
    have hPk_len : Pk.length = ℓ' := by
      simp [Pk, List.length_take, hPlen_eq, Nat.min_eq_left (le_of_lt hℓ'2)]
    have hPk_ne : Pk ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hPk_start : chainStart Pk hPk_ne = chainEnd st.candF hFk.1.nonempty := by
      rw [chainStart_eq_getElem_zero hPk_ne]
      have h0 : Pk[0]'(by omega) = st.candP[0]'(List.length_pos_iff.mpr hc.hPne) :=
        List.getElem_take
      rw [h0, ← chainStart_eq_getElem_zero hc.hPne, hc.hPstart]
    have hsegK_start : chainStart segK (chainSum_ne_nil hFk.1.nonempty) =
        chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) := by
      rw [chainStart_chainSum hFk.1.nonempty, hc.hstart]
    have hsegK_sub : ∀ e' ∈ segK, e' ∈ chainSum st.candF st.candP := by
      intro e' he'
      rw [mem_chainSum_iff] at he' ⊢
      rcases he' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ((List.take_sublist ℓ' st.candP).tail.subset h2)
    have hsteps'_len : steps'.length = k + 1 := by simp [steps', k]
    have hsteps'_fan : ∀ i (hi : i < steps'.length), IsFan G steps'[i].pivot steps'[i].fan := by
      intro i hi
      by_cases hik : i < k
      · rw [show steps'[i] = st.steps[i] from List.getElem_append_left hik]
        exact (hinv.hsteps i hik).1.hF
      · have hik_eq : i = k := by omega
        subst hik_eq
        simpa [steps', k, recK] using hFk
    have hsteps'_neF : ∀ r ∈ steps', r.fan ≠ [] := fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact (hsteps'_fan i hi).1.nonempty
    have hsteps'_neP : ∀ r ∈ steps', r.path ≠ [] := fun r hr => by
      rcases List.mem_append.mp hr with h1 | h2
      · exact hinv.step_path_ne_nil r h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hPk_ne
    have hsteps'_linkFP : ∀ r (hr : r ∈ steps'),
        chainEnd r.fan (hsteps'_neF r hr) = chainStart r.path (hsteps'_neP r hr) := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hinv.step_linkFP r h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hPk_start.symm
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
        rw [hc.hstart, chainEnd_chainOfSteps e st.steps hinv.step_fan_ne_nil
          hinv.step_path_ne_nil hinv.step_linkFP hinv.step_linkF]
        by_cases hk0 : k = 0
        · have hnil : st.steps = [] := List.eq_nil_of_length_eq_zero hk0
          simp [hk0, hnil]
        · have hne : st.steps ≠ [] := fun h => hk0 (by simp [k, h])
          simp only [hne, ↓reduceDIte, hk0, ↓reduceIte]
          have h2 : steps'[k - 1]'(by omega) = st.steps.getLast hne := by
            rw [List.getLast_eq_getElem]
            exact List.getElem_append_left (by omega)
          simp only [h2]
    -- Disjointness between `C` and `segK`, giving `IsShiftable G κ φ (chainOfSteps e steps')`
    -- and `ψ_next = shift φ (chainOfSteps e steps')`.
    have hC_disj_segK : ∀ e' ∈ chainOfSteps e st.steps, e' ∈ segK →
        e' = chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) := by
      refine disj_chainOfSteps_of_nonint
        (fun i hi => (hinv.hsteps i hi).1.hF)
        hinv.step_path_ne_nil
        (fun r hr => hinv.step_linkFP r hr)
        hinv.step_linkF ?_ ?_
      · intro i hi
        have hni := (hc.hnonint i k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hi).1
        have hget_i : (stepPairs st.steps ++ [(st.candF, st.candP)])[i]'(by simp [stepPairs]; omega) =
            (st.steps[i].fan, st.steps[i].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
            (st.candF, st.candP) := by simp [stepPairs, k]
        rw [hget_i, hget_k] at hni
        refine Finset.disjoint_of_subset_right ?_ hni
        intro v hv
        obtain ⟨e', he', hve'⟩ := mem_chainVerts.mp hv
        exact mem_chainVerts.mpr ⟨e', hsegK_sub e' he', hve'⟩
      · intro i hi
        have hni := (hc.hnonint i k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hi).2
        have hget_i : (stepPairs st.steps ++ [(st.candF, st.candP)])[i]'(by simp [stepPairs]; omega) =
            (st.steps[i].fan, st.steps[i].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
            (st.candF, st.candP) := by simp [stepPairs, k]
        rw [hget_i, hget_k] at hni
        refine Finset.disjoint_of_subset_right ?_ hni
        intro e' he'
        exact List.mem_toFinset.mpr (hsegK_sub e' (List.mem_toFinset.mp he'))
    have hC'_eq : chainOfSteps e steps' = chainSum (chainOfSteps e st.steps) segK := by
      simp only [steps', chainOfSteps_append_singleton, recK, segK]
      exact chainSum_assoc hFk.1.nonempty
    have hsh_C' : IsShiftable G κ φ (chainOfSteps e steps') := by
      rw [hC'_eq]
      exact hc.hshC.sum (hinv.hpsi ▸ hsh_segK) hsegK_start.symm hC_disj_segK
    have hpsi_next_eq : ψ_next = shift φ (chainOfSteps e steps') := by
      rw [hC'_eq]
      dsimp only [ψ_next]
      rw [hinv.hpsi]
      exact shift_chainSum hc.hshC.1.nodup hsh_segK.1.nodup
        (chainOfSteps_ne_nil e st.steps) (chainSum_ne_nil hFk.1.nonempty)
        hsegK_start.symm hC_disj_segK
    have hC_col : ∀ e' ∈ (chainOfSteps e st.steps).tail, φ e' ≠ none := by
      intro e' he'
      have hsub : (chainOfSteps e st.steps).tail.Sublist
          (chainSum (chainOfSteps e st.steps) (chainSum st.candF st.candP)).tail := by
        cases hC : chainOfSteps e st.steps with
        | nil => exact absurd hC (chainOfSteps_ne_nil e st.steps)
        | cons a t => simp [chainSum]
      exact hc.hAllCol e' (hsub.subset he')
    have hC'_col : ∀ e' ∈ (chainOfSteps e steps').tail, φ e' ≠ none := by
      rw [hC'_eq]
      exact tail_colored_chainSum (chainOfSteps_ne_nil e st.steps) (chainSum_ne_nil hFk.1.nonempty)
        hC_col (hinv.hpsi ▸ hcol_segK) hsegK_start.symm hsh_segK.1.nodup hC_disj_segK
    -- Exact specs of `visV_next` and `visE_next` for `steps'`.
    have hvisV_next : ∀ v r, visV_next v = some r ↔
        ∃ hr : r < steps'.length, v ∈ chainVerts G steps'[r].fan := by
      intro v r
      rw [show visV_next = markVerts st.visV fanVertsK (some k) from rfl, markVerts_apply]
      have hmemF : v ∈ fanVertsK ↔ v ∈ chainVerts G st.candF := mem_fanLeaves_iff hFk v
      by_cases hv : v ∈ chainVerts G st.candF
      · rw [ite_eq_left_iff.mpr fun h => absurd (hmemF.mpr hv) h, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨by omega, by simpa [steps', k, recK] using hv⟩
        · rintro ⟨hr, hv'⟩
          by_cases hrk : r < k
          · exfalso
            have hni := (hc.hnonint r k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hrk).1
            have hget_r : (stepPairs st.steps ++ [(st.candF, st.candP)])[r]'(by simp [stepPairs]; omega) =
                (st.steps[r].fan, st.steps[r].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
                (st.candF, st.candP) := by simp [stepPairs, k]
            rw [hget_r, hget_k] at hni
            have hv_r : v ∈ chainVerts G st.steps[r].fan := by
              rwa [List.getElem_append_left hrk] at hv'
            have hv_k : v ∈ chainVerts G (chainSum st.candF st.candP) := by
              rw [chainVerts_chainSum hFk.1.nonempty hc.hPne hc.hPstart.symm]
              exact Finset.mem_union_left _ hv
            exact Finset.disjoint_left.mp hni hv_r hv_k
          · omega
      · rw [ite_eq_right_iff.mpr fun h => absurd (hmemF.mp h) hv, hinv.hvisV]
        constructor
        · rintro ⟨hr, hv'⟩
          refine ⟨by omega, ?_⟩
          rwa [List.getElem_append_left hr]
        · rintro ⟨hr, hv'⟩
          by_cases hrk : r < k
          · refine ⟨hrk, ?_⟩
            rwa [List.getElem_append_left hrk] at hv'
          · have hr_eq : r = k := by omega
            subst hr_eq
            exact absurd (by simpa [steps', k, recK] using hv') hv
    have hvisE_next : ∀ e' r, visE_next e' = some r ↔
        ∃ hr : r < steps'.length, e' ∈ internalEdges steps'[r].path := by
      intro e' r
      rw [show visE_next = markEdges st.visE Pk.tail.dropLast (some k) from rfl, markEdges_apply]
      have hmemP : e' ∈ Pk.tail.dropLast ↔ e' ∈ internalEdges Pk := by simp [internalEdges]
      by_cases he' : e' ∈ internalEdges Pk
      · rw [ite_eq_left_iff.mpr fun h => absurd (hmemP.mpr he') h, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨by omega, by simpa [steps', k, recK] using he'⟩
        · rintro ⟨hr, he''⟩
          by_cases hrk : r < k
          · exfalso
            have hni := (hc.hnonint r k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hrk).2
            have hget_r : (stepPairs st.steps ++ [(st.candF, st.candP)])[r]'(by simp [stepPairs]; omega) =
                (st.steps[r].fan, st.steps[r].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
                (st.candF, st.candP) := by simp [stepPairs, k]
            rw [hget_r, hget_k] at hni
            have he_r : e' ∈ internalEdges st.steps[r].path := by
              rwa [List.getElem_append_left hrk] at he''
            have he_k : e' ∈ chainEdges (chainSum st.candF st.candP) := by
              have h1 : e' ∈ Pk.tail := List.mem_of_mem_dropLast (List.mem_toFinset.mp he')
              have h2 : e' ∈ segK := mem_chainSum_iff.mpr (Or.inr h1)
              exact List.mem_toFinset.mpr (hsegK_sub e' h2)
            exact Finset.disjoint_left.mp hni he_r he_k
          · omega
      · rw [ite_eq_right_iff.mpr fun h => absurd (hmemP.mp h) he', hinv.hvisE]
        constructor
        · rintro ⟨hr, he''⟩
          refine ⟨by omega, ?_⟩
          rwa [List.getElem_append_left hr]
        · rintro ⟨hr, he''⟩
          by_cases hrk : r < k
          · refine ⟨hrk, ?_⟩
            rwa [List.getElem_append_left hrk] at he''
          · have hr_eq : r = k := by omega
            subst hr_eq
            exact absurd (by simpa [steps', k, recK] using he'') he'
    -- `hsteps'` for all `r < steps'.length`.
    have hsteps'_inv : ∀ (r : ℕ) (hr : r < steps'.length),
        let sr := steps'[r]
        CandInv G κ φ e x ℓ (steps'.take r) sr.fan sr.pivot sr.fullPath sr.alpha sr.beta ∧
          sr.fullPath.length = 2 * ℓ ∧ ℓ ≤ sr.truncLen ∧ sr.truncLen < 2 * ℓ ∧
          sr.path = sr.fullPath.take sr.truncLen := by
      intro r hr
      by_cases hrk : r < k
      · have hget : steps'[r] = st.steps[r] := List.getElem_append_left hrk
        have htake : steps'.take r = st.steps.take r := by
          rw [List.take_append_of_le_length (by omega)]
        simpa [hget, htake] using hinv.hsteps r hrk
      · have hr_eq : r = k := by omega
        subst hr_eq
        have hget : steps'[k]'(by omega) = recK := by simp [steps', k]
        have htake : steps'.take k = st.steps := by
          simp [steps', k]
        simp only [hget, htake, recK]
        exact ⟨hc, hPlen_eq, hℓ'1, hℓ'2, rfl⟩
    -- Now split on `scanIntersection`!
    cases hscan : scanIntersection G visV_next visE_next u out.fan out.path with
    | some h =>
      rw [hscan] at hstep
      dsimp only at hstep
      set j := h.stepIdx
      have hj_lt : j < steps'.length := by
        unfold scanIntersection at hscan
        cases h1 : scanFanVerts (E := E) visV_next (u :: fanLeaves G u out.fan) with
        | some hit1 =>
          rw [h1] at hscan; cases hscan
          obtain ⟨j', v, rfl, _, hv⟩ := scanFanVerts_eq_some h1
          exact ((hvisV_next v j').mp hv).1
        | none =>
          rw [h1] at hscan
          cases h2 : scanFanEdges (V := V) visE_next out.fan with
          | some hit2 =>
            rw [h2] at hscan; cases hscan
            obtain ⟨j', e', rfl, _, he'⟩ := scanFanEdges_eq_some h2
            exact ((hvisE_next e' j').mp he').1
          | none =>
            rw [h2] at hscan
            rcases scanPathTail_eq_some hscan with
                ⟨j', e', _, _, rfl, _, he', _, _⟩ | ⟨j', w, _, _, rfl, _, hw, _, _⟩
            · exact ((hvisE_next e' j').mp he').1
            · exact ((hvisV_next w j').mp hw).1
      rw [dite_eq_left_of_eq_true (eq_true hj_lt)] at hstep
      injection hstep with hst'_eq _ _
      subst hst'_eq
      -- Verify `MSVAInv` for the rolled-back state!
      refine ⟨hinv.hstartEdge, ?_, (hsteps'_inv j hj_lt).1, ?_, ?_, ?_⟩
      · intro r hr
        have hr_lt : r < j := by rw [List.length_take] at hr; omega
        have hget : (steps'.take j)[r] = steps'[r]'(by omega) := List.getElem_take
        have htake : (steps'.take j).take r = steps'.take r := by
          rw [List.take_take, Nat.min_eq_left (le_of_lt hr_lt)]
        simpa [hget, htake] using hsteps'_inv r (by omega)
      · dsimp only
        rw [hpsi_next_eq]
        exact shift_rollback_eq hj_lt hsteps'_neF hsteps'_neP hsteps'_linkFP hsteps'_linkF
          hsh_C'.1.nodup
      · -- `visV_rb`
        intro v r
        dsimp only
        rw [foldl_markVerts_none]
        by_cases hdrop : ∃ s ∈ steps'.drop j, v ∈ s.pivot :: fanLeaves G s.pivot s.fan
        · rw [ite_eq_left_iff.mpr fun hn => absurd hdrop hn]
          simp only [reduceCtorEq, false_iff, not_exists]
          intro hr hv_r
          have hr_lt : r < j := by rw [List.length_take] at hr; omega
          obtain ⟨s, hs_drop, hv_s⟩ := hdrop
          obtain ⟨t, ht, hs_eq⟩ := List.getElem_of_mem hs_drop
          have ht_lt : j + t < steps'.length := by rw [List.length_drop] at ht; omega
          have hget_drop : (steps'.drop j)[t] = steps'[j + t] := List.getElem_drop
          rw [hget_drop] at hs_eq
          subst hs_eq
          have hv_s' : v ∈ chainVerts G steps'[j + t].fan :=
            (mem_fanLeaves_iff (hsteps'_fan (j + t) ht_lt) v).mp hv_s
          have hv_r' : v ∈ chainVerts G steps'[r].fan := by
            rwa [List.getElem_take] at hv_r
          have h1 := (hvisV_next v r).mpr ⟨by omega, hv_r'⟩
          have h2 := (hvisV_next v (j + t)).mpr ⟨ht_lt, hv_s'⟩
          rw [h1, Option.some.injEq] at h2; omega
        · rw [ite_eq_right_iff.mpr fun hy => absurd hy hdrop, hvisV_next]
          constructor
          · rintro ⟨hr, hv_r⟩
            by_cases hrj : r < j
            · exact ⟨by rw [List.length_take]; omega, by simpa [List.getElem_take] using hv_r⟩
            · exfalso
              apply hdrop
              have hmem_drop : steps'[r] ∈ steps'.drop j := by
                have hget : (steps'.drop j)[r - j]'(by rw [List.length_drop]; omega) =
                    steps'[j + (r - j)]'(by omega) := List.getElem_drop
                have hidx : j + (r - j) = r := by omega
                simp only [hidx] at hget
                rw [← hget]; exact List.getElem_mem _
              exact ⟨steps'[r], hmem_drop, (mem_fanLeaves_iff (hsteps'_fan r hr) v).mpr hv_r⟩
          · rintro ⟨hr, hv_r⟩
            have hr_lt : r < j := by rw [List.length_take] at hr; omega
            exact ⟨by omega, by rwa [List.getElem_take] at hv_r⟩
      · -- `visE_rb`
        intro e' r
        dsimp only
        rw [foldl_markEdges_none]
        by_cases hdrop : ∃ s ∈ steps'.drop j, e' ∈ internalEdges s.path
        · rw [ite_eq_left_iff.mpr fun hn => absurd hdrop hn]
          simp only [reduceCtorEq, false_iff, not_exists]
          intro hr he_r
          have hr_lt : r < j := by rw [List.length_take] at hr; omega
          obtain ⟨s, hs_drop, he_s⟩ := hdrop
          obtain ⟨t, ht, hs_eq⟩ := List.getElem_of_mem hs_drop
          have ht_lt : j + t < steps'.length := by rw [List.length_drop] at ht; omega
          have hget_drop : (steps'.drop j)[t] = steps'[j + t] := List.getElem_drop
          rw [hget_drop] at hs_eq
          subst hs_eq
          have he_r' : e' ∈ internalEdges steps'[r].path := by rwa [List.getElem_take] at he_r
          have h1 := (hvisE_next e' r).mpr ⟨by omega, he_r'⟩
          have h2 := (hvisE_next e' (j + t)).mpr ⟨ht_lt, he_s⟩
          rw [h1, Option.some.injEq] at h2; omega
        · rw [ite_eq_right_iff.mpr fun hy => absurd hy hdrop, hvisE_next]
          constructor
          · rintro ⟨hr, he_r⟩
            by_cases hrj : r < j
            · exact ⟨by rw [List.length_take]; omega, by simpa [List.getElem_take] using he_r⟩
            · exfalso
              apply hdrop
              have hmem_drop : steps'[r] ∈ steps'.drop j := by
                have hget : (steps'.drop j)[r - j]'(by rw [List.length_drop]; omega) =
                    steps'[j + (r - j)]'(by omega) := List.getElem_drop
                have hidx : j + (r - j) = r := by omega
                simp only [hidx] at hget
                rw [← hget]; exact List.getElem_mem _
              exact ⟨steps'[r], hmem_drop, he_r⟩
          · rintro ⟨hr, he_r⟩
            have hr_lt : r < j := by rw [List.length_take] at hr; omega
            exact ⟨by omega, by rwa [List.getElem_take] at he_r⟩
    | none =>
      rw [hscan] at hstep
      dsimp only at hstep
      set yTilde := (fanLeaves G u out.fan).getLastD u
      set vEndP := (walkVerts G yTilde out.path.tail).getLastD yTilde
      by_cases hcond : 2 ≤ out.path.length ∧ out.path.length < 2 * ℓ ∧ vEndP = u
      · rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn] at hstep; simp at hstep
      · rw [ite_eq_right_iff.mpr fun hy => absurd hy hcond] at hstep
        injection hstep with hst'_eq _ _
        subst hst'_eq
        -- Verify `MSVAInv` for the forward-append state!
        have hspec53 :=
          lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
        have hout_eq : nextChain G κ ψ_next uv hu ℓ α_next β_next = out := rfl
        rw [hout_eq] at hspec53
        obtain ⟨hFt, hstart_t, hshF_t, hFcol_t, hno_αβ, hPne_t, hPstart_t, hPlen_t, _, hcases⟩ :=
          hspec53
        -- Build `hshFP_t`, `hFPcol_t`, `hwalk_t`, and `hInv3_t` across the 3 cases of `lemma_5_3`.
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
        have hpen_not_Ptail : e_pen ∉ out.path.tail := fun hm => by
          have h1 := hscan_E e_pen hm
          have h2 := (hvisE_next e_pen k).mpr ⟨by omega, by simpa [steps', k, recK] using hpen_int⟩
          rw [h1] at h2; simp at h2
        have hcore :
            IsShiftable G κ ψ_next (chainSum out.fan out.path) ∧
            (∀ e' ∈ (chainSum out.fan out.path).tail, ψ_next e' ≠ none) ∧
            (out.path = [chainEnd out.fan hFt.1.nonempty] ∨
              ∃ α β, α ∈ G.miss κ ψ_next u ∧ IsVizingChain G κ ψ_next α β u out.fan out.path) ∧
            ((IsHappyChain G κ ψ_next out.fan ∧ out.path = [chainEnd out.fan hFt.1.nonempty]) ∨
             (out.alpha ∈ G.miss κ ψ_next u ∧ out.beta ∉ G.miss κ ψ_next u ∧
              IsVizingChain G κ ψ_next out.alpha out.beta u out.fan out.path ∧
              (∀ (h : steps' ≠ []),
                fanVEnd G u out.fan hFt =
                  G.otherEnd (hFt.2 _ (chainStart_mem hFt.1.nonempty)) →
                out.alpha ≠ (steps'.getLast h).alpha ∧ out.alpha ≠ (steps'.getLast h).beta ∧
                out.beta ≠ (steps'.getLast h).alpha ∧ out.beta ≠ (steps'.getLast h).beta) ∧
              (out.path.length = 2 * ℓ ∨
               (IsSuccessfulFan G κ ψ_next out.alpha out.beta u out.fan ∧
                out.path = maxPathChain G κ (shift ψ_next out.fan) out.alpha out.beta
                  (chainEnd out.fan hFt.1.nonempty) (hFt.2 _ (chainEnd_mem hFt.1.nonempty)) ∧
                IsHappyChain G κ ψ_next (chainSum out.fan out.path))))) := by
          rcases hcases with ⟨hhappy, hP1⟩ | ⟨hαeq, hβeq, hne_y, hViz, hPeq⟩ |
              ⟨hγu, hδu, hγα, hγβ, hδα, hδβ, hViz, hshFP, hFPcol, hlen_or⟩
          · exact ⟨by simpa [hP1, chainSum] using hshF_t,
              by simpa [hP1, chainSum] using hFcol_t,
              Or.inl hP1, Or.inl ⟨hhappy, hP1⟩⟩
          · have hne_piv := nextChain_case2_ne_pivot hFt hshF_t hα_u hno_αβ
              hViz hPeq hpen_edge hpen_u hpen_col hpen_not_Ptail
            obtain ⟨hshFP, hFPcol, hlen_or⟩ := nextChain_case2_inv3 hFt hshF_t hFcol_t hα_u
              hViz hPeq (by omega) hne_piv
            refine ⟨hshFP, hFPcol, Or.inr ⟨α_next, β_next, hα_u, hViz⟩,
              Or.inr ⟨hαeq.symm ▸ hα_u, hβeq.symm ▸ hβ_not_u, hαeq.symm ▸ hβeq.symm ▸ hViz, ?_, ?_⟩⟩
            · intro hne_s heq_end
              exfalso
              have heq_other : G.otherEnd (hFt.2 _ (chainStart_mem hFt.1.nonempty)) =
                  G.otherEnd hu := by
                have h1 : s(u, G.otherEnd (hFt.2 _ (chainStart_mem hFt.1.nonempty))) = G.ends uv :=
                  (G.otherEnd_spec _).trans (congrArg G.ends hstart_t)
                have h2 : s(u, G.otherEnd hu) = G.ends uv := G.otherEnd_spec hu
                have h3 := h1.trans h2.symm
                rw [Sym2.eq_iff] at h3
                rcases h3 with ⟨_, h⟩ | ⟨h', _⟩
                · exact h
                · exact (G.loopless _ huv_mem (by rw [← h2, ← h']; simp)).elim
              exact hne_y (heq_end.trans heq_other)
            · simpa [hαeq, hβeq] using hlen_or
          · refine ⟨hshFP, hFPcol, Or.inr ⟨out.alpha, out.beta, hγu, hViz⟩,
              Or.inr ⟨hγu, hδu, hViz, ?_, hlen_or⟩⟩
            intro hne_s _
            have hgl : steps'.getLast hne_s = recK := List.getLast_append_singleton st.steps
            rw [hgl]
            dsimp only [recK, α_next, β_next] at hγα hγβ hδα hδβ ⊢
            split_ifs at hγα hγβ hδα hδβ
            · exact ⟨hγβ, hγα, hδβ, hδα⟩
            · exact ⟨hγα, hγβ, hδα, hδβ⟩
        obtain ⟨hshFP_t, hFPcol_t, hwalk_case, hInv3_t⟩ := hcore
        obtain ⟨hwalk_t, hedges_t⟩ := walkVerts_of_candP hFt hshF_t hwalk_case
        obtain ⟨hscanV, hscanE⟩ := scanIntersection_eq_none_spec hFt hwalk_t hedges_t hscan
        -- Non-intersecting for `stepPairs steps' ++ [(out.fan, out.path)]`.
        have hdisjV_t : ∀ i (hi : i < steps'.length),
            Disjoint (chainVerts G steps'[i].fan) (chainVerts G (chainSum out.fan out.path)) := by
          intro i hi
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 := (hvisV_next v i).mpr ⟨hi, hv1⟩
          have h2 := hscanV v hv2
          rw [h1] at h2; simp at h2
        have hdisjE_t : ∀ i (hi : i < steps'.length),
            Disjoint (internalEdges steps'[i].path) (chainEdges (chainSum out.fan out.path)) := by
          intro i hi
          rw [Finset.disjoint_left]
          intro e' he1 he2
          have h1 := (hvisE_next e' i).mpr ⟨hi, he1⟩
          have h2 := hscanE e' he2
          rw [h1] at h2; simp at h2
        have hnonint_steps' : IsNonIntersecting G (stepPairs steps') := by
          intro i j hi hj hij
          have hi' : i < k + 1 := by simp [stepPairs, steps'] at hi; omega
          have hj' : j < k + 1 := by simp [stepPairs, steps'] at hj; omega
          have hget_i : (stepPairs steps')[i] = (st.steps[i].fan, st.steps[i].path) := by
            simp only [stepPairs, List.getElem_map]
            rw [List.getElem_append_left (by omega)]
          rw [hget_i]
          by_cases hjk : j < k
          · have hget_j : (stepPairs steps')[j] = (st.steps[j].fan, st.steps[j].path) := by
              simp only [stepPairs, List.getElem_map]
              rw [List.getElem_append_left hjk]
            rw [hget_j]
            have hni := hc.hnonint i j (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hij
            have hi_old : (stepPairs st.steps ++ [(st.candF, st.candP)])[i]'(by simp [stepPairs]; omega) =
                (st.steps[i].fan, st.steps[i].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            have hj_old : (stepPairs st.steps ++ [(st.candF, st.candP)])[j]'(by simp [stepPairs]; omega) =
                (st.steps[j].fan, st.steps[j].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            simpa [hi_old, hj_old] using hni
          · have hj_eq : j = k := by omega
            subst hj_eq
            have hget_k : (stepPairs steps')[k] = (st.candF, Pk) := by
              simp [stepPairs, steps', k, recK]
            rw [hget_k]
            have hni := hc.hnonint i k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hij
            have hi_old : (stepPairs st.steps ++ [(st.candF, st.candP)])[i]'(by simp [stepPairs]; omega) =
                (st.steps[i].fan, st.steps[i].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            have hk_old : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
                (st.candF, st.candP) := by simp [stepPairs, k]
            rw [hi_old, hk_old] at hni
            refine ⟨Finset.disjoint_of_subset_right ?_ hni.1,
              Finset.disjoint_of_subset_right ?_ hni.2⟩
            · intro v hv
              obtain ⟨e', he', hve'⟩ := mem_chainVerts.mp hv
              exact mem_chainVerts.mpr ⟨e', hsegK_sub e' he', hve'⟩
            · intro e' he'
              exact List.mem_toFinset.mpr (hsegK_sub e' (List.mem_toFinset.mp he'))
        have hnonint_next : IsNonIntersecting G (stepPairs steps' ++ [(out.fan, out.path)]) := by
          intro i j hi hj hij
          have hlen_p : (stepPairs steps').length = steps'.length := List.length_map _
          have hj_lt : j < steps'.length + 1 := by simp [hlen_p] at hj; omega
          have hi_lt : i < steps'.length := by omega
          have hget_i : (stepPairs steps' ++ [(out.fan, out.path)])[i] =
              (steps'[i].fan, steps'[i].path) := by
            rw [List.getElem_append_left (by omega)]; simp [stepPairs]
          rw [hget_i]
          by_cases hjl : j < steps'.length
          · have hget_j : (stepPairs steps' ++ [(out.fan, out.path)])[j] =
                (steps'[j].fan, steps'[j].path) := by
              rw [List.getElem_append_left (by omega)]; simp [stepPairs]
            rw [hget_j]
            simpa [stepPairs] using hnonint_steps' i j (by omega) (by omega) hij
          · have hj_eq : j = steps'.length := by omega
            subst hj_eq
            have hget_last : (stepPairs steps' ++ [(out.fan, out.path)])[steps'.length] =
                (out.fan, out.path) := by
              rw [List.getElem_append_right (by omega)]
              simp [hlen_p]
            rw [hget_last]
            exact ⟨hdisjV_t i hi_lt, hdisjE_t i hi_lt⟩
        have huv_eq_end : uv = chainEnd (chainOfSteps e steps') (chainOfSteps_ne_nil e steps') := by
          rw [chainEnd_chainOfSteps e steps' hsteps'_neF hsteps'_neP hsteps'_linkFP hsteps'_linkF]
          have hne_s : steps' ≠ [] := by simp [steps']
          simp only [hne_s, ↓reduceDIte, steps', List.getLast_append_singleton, recK]
          dsimp only [uv]
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPk_ne]; rfl
        have hC'_disj_out : ∀ e' ∈ chainOfSteps e steps', e' ∈ chainSum out.fan out.path →
            e' = chainEnd (chainOfSteps e steps') (chainOfSteps_ne_nil e steps') :=
          disj_chainOfSteps_of_nonint hsteps'_fan hsteps'_neP hsteps'_linkFP hsteps'_linkF
            hdisjV_t hdisjE_t
        have hlink_C'_out : chainEnd (chainOfSteps e steps') (chainOfSteps_ne_nil e steps') =
            chainStart (chainSum out.fan out.path) (chainSum_ne_nil hFt.1.nonempty) := by
          rw [chainStart_chainSum hFt.1.nonempty, hstart_t, huv_eq_end]
        have hshAll_t : IsShiftable G κ φ (chainSum (chainOfSteps e steps') (chainSum out.fan out.path)) :=
          hsh_C'.sum (hpsi_next_eq ▸ hshFP_t) hlink_C'_out hC'_disj_out
        have hAllCol_t : ∀ e' ∈ (chainSum (chainOfSteps e steps') (chainSum out.fan out.path)).tail,
            φ e' ≠ none :=
          tail_colored_chainSum (chainOfSteps_ne_nil e steps') (chainSum_ne_nil hFt.1.nonempty)
            hC'_col (hpsi_next_eq ▸ hFPcol_t) hlink_C'_out hshFP_t.1.nodup hC'_disj_out
        refine ⟨hinv.hstartEdge, hsteps'_inv, ?_, hpsi_next_eq, hvisV_next, hvisE_next⟩
        refine
          { hshC := hsh_C'
            hF := hFt
            hstart := hstart_t.trans huv_eq_end
            hpivot := ?_
            hshF := hpsi_next_eq ▸ hshF_t
            hFcol := hpsi_next_eq ▸ hFcol_t
            hPne := hPne_t
            hPstart := hPstart_t
            hPlen := hPlen_t
            hshFP := hpsi_next_eq ▸ hshFP_t
            hFPcol := hpsi_next_eq ▸ hFPcol_t
            hnonint := hnonint_next
            hshAll := hshAll_t
            hAllCol := hAllCol_t
            hInv3 := hpsi_next_eq ▸ hInv3_t }
        have hne_s : steps' ≠ [] := by simp [steps']
        simp only [hne_s, ↓reduceDIte, steps', List.getLast_append_singleton, recK]
        refine ⟨hFk, ?_⟩
        rw [fanLeaves_getLastD_eq_fanVEnd hFk]

/-! ### Termination (happy chain) and full `msvaLoop` / `msvaRun` correctness -/

/-- When `msvaStep` terminates with `.done C steps`, `C` is a `φ`-happy chain starting at `e`
with all tail edges colored under `φ`. -/
theorem msvaStep_done_happy [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    {C : List E} {steps : ℕ}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hdone : msvaStep G κ ℓ st ℓ' = .done C steps) :
    IsHappyChain G κ φ C ∧
      ∃ hne : C ≠ [], chainStart C hne = e ∧ ∀ e' ∈ C.tail, φ e' ≠ none := by
  unfold msvaStep at hdone
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hdone
    injection hdone with hC_eq _
    subst hC_eq
    have hc := hinv.hcand
    have hFk := hc.hF
    have hst_e : st.startEdge = e := hinv.hstartEdge
    have hC_assoc : chainSum (chainSum (chainOfSteps st.startEdge st.steps) st.candF) st.candP =
        chainSum (chainOfSteps e st.steps) (chainSum st.candF st.candP) := by
      rw [hst_e, chainSum_assoc hFk.1.nonempty]
    rw [hC_assoc]
    have hhappy_cand : IsHappyChain G κ (shift φ (chainOfSteps e st.steps))
        (chainSum st.candF st.candP) := by
      rcases hc.hInv3 with ⟨hhappy, hP1⟩ | ⟨_, _, _, _, hlen_or⟩
      · simpa [hP1, chainSum] using hhappy
      · exact (hlen_or.resolve_left (by omega)).2.2
    have hC_disj_cand : ∀ e' ∈ chainOfSteps e st.steps, e' ∈ chainSum st.candF st.candP →
        e' = chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) := by
      refine disj_chainOfSteps_of_nonint
        (fun i hi => (hinv.hsteps i hi).1.hF)
        hinv.step_path_ne_nil
        (fun r hr => hinv.step_linkFP r hr)
        hinv.step_linkF ?_ ?_
      · intro i hi
        have hni := (hc.hnonint i st.steps.length (by simp [stepPairs]; omega)
          (by simp [stepPairs]) hi).1
        have hget_i : (stepPairs st.steps ++ [(st.candF, st.candP)])[i]'(by simp [stepPairs]; omega) =
            (st.steps[i].fan, st.steps[i].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[st.steps.length]'(by simp [stepPairs]) =
            (st.candF, st.candP) := by simp [stepPairs]
        rwa [hget_i, hget_k] at hni
      · intro i hi
        have hni := (hc.hnonint i st.steps.length (by simp [stepPairs]; omega)
          (by simp [stepPairs]) hi).2
        have hget_i : (stepPairs st.steps ++ [(st.candF, st.candP)])[i]'(by simp [stepPairs]; omega) =
            (st.steps[i].fan, st.steps[i].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[st.steps.length]'(by simp [stepPairs]) =
            (st.candF, st.candP) := by simp [stepPairs]
        rwa [hget_i, hget_k] at hni
    have hlink : chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) =
        chainStart (chainSum st.candF st.candP) (chainSum_ne_nil hFk.1.nonempty) := by
      rw [chainStart_chainSum hFk.1.nonempty, hc.hstart]
    have hhappy_all := IsHappyChain.of_sum hc.hshC hhappy_cand hlink hC_disj_cand
    refine ⟨hhappy_all, hhappy_all.1.1.nonempty, ?_, hc.hAllCol⟩
    rw [chainStart_chainSum (chainOfSteps_ne_nil e st.steps), chainStart_chainOfSteps]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hdone
    dsimp only at hdone
    by_cases hu : ((walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
        G.ends ((st.candP.take ℓ').getLastD st.startEdge)
    · rw [dite_eq_left_of_eq_true (eq_true hu)] at hdone
      cases hscan : scanIntersection G _ _ _ _ _ with
      | some hit =>
        rw [hscan] at hdone; dsimp only at hdone
        split_ifs at hdone
      | none =>
        rw [hscan] at hdone; dsimp only at hdone
        split_ifs at hdone
    · rw [dite_eq_right_of_eq_false (eq_false hu)] at hdone; simp at hdone

/-- Full invariant and non-failure theorem for `msvaLoop` over any list `ls` of valid truncation
lengths `ℓ' ∈ [ℓ, 2ℓ - 1]` (`ℓ ≥ 3`). -/
theorem lemma_5_6_loop [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {st : MSVAState V E} (hinv : MSVAInv G κ φ e x ℓ st)
    {ls : List ℕ} (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ) (acc : List ℤ) :
    match msvaLoop G κ ℓ st ls acc with
    | .done C _ _ =>
        IsHappyChain G κ φ C ∧ ∃ hne : C ≠ [], chainStart C hne = e ∧ ∀ e' ∈ C.tail, φ e' ≠ none
    | .running st' _ => MSVAInv G κ φ e x ℓ st'
    | .fail _ _ => False := by
  induction ls generalizing st acc with
  | nil => simpa [msvaLoop] using hinv
  | cons ℓ' rest ih =>
    simp only [msvaLoop]
    have ⟨hℓ'1, hℓ'2⟩ := hls ℓ' List.mem_cons_self
    cases hst : msvaStep G κ ℓ st ℓ' with
    | done C steps => exact msvaStep_done_happy hinv hst
    | cont st' d hit =>
      have hinv' := lemma_5_6_step hκ hμ hinv hℓ hℓ'1 hℓ'2 hst
      exact ih hinv' (fun a ha => hls a (List.mem_cons_of_mem _ ha)) (d :: acc)
    | fail steps => exact lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2 steps hst

/-- **Lemma 5.6 of [BernshteynD23] (end-to-end for `msvaRun`, multigraph form)**:
for `ℓ ≥ 3` and any list `ls` of truncation lengths in `[ℓ, 2ℓ - 1]`, `msvaRun` never fails,
preserves `MSVAInv` while running, and returns a `φ`-happy chain starting at `e` with all tail
edges colored under `φ` upon termination. -/
theorem lemma_5_6_run [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ls : List ℕ} (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ) :
    match msvaRun G κ φ e x hx ℓ ls with
    | .done C _ _ =>
        IsHappyChain G κ φ C ∧ ∃ hne : C ≠ [], chainStart C hne = e ∧ ∀ e' ∈ C.tail, φ e' ≠ none
    | .running st' _ => MSVAInv G κ φ e x ℓ st'
    | .fail _ _ => False :=
  lemma_5_6_loop hκ hμ hℓ (lemma_5_6_init hφ hκ hμ he hnone hx (by omega)) hls []

end Vizing.MSVA
