module

public import Vizing.MSVA.ChainProps

/-!
# MSVA Lemma 5.8 (`0`-Backward Step), Step-Count Bounds, and Output Theorems

This file proves:
- `lemma_5_8` (**Lemma 5.8 of [BernshteynD23]**, `arxiv.tex:2803-2845`, multigraph form):
  if `msvaStep` takes a `0`-backward step (`hit.stepIdx = st.steps.length`), then under the
  canonical scan order the first intersection occurs at a vertex in `V(F_k)` (never an edge).
- `msvaInit_stepCount_le`: explicit elementary step-count bound for `msvaInit` (`O(Δ + ℓ)`).
- `msva_extend_coloring` and `msva_extend_coloring_simple`: shifting and augmenting the chain
  returned by `msvaRun` produces a proper partial `κ`-coloring extending `φ` to `e` (`uncolored`
  shrinks by `{e}`, colors outside `C` unchanged), for both loopless multigraphs (`κ = Δ + μ`,
  Proposition C.5) and simple graphs (`κ = Δ + 1`, Proposition C.3).
-/

@[expose] public section

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Lemma 5.8 (`0`-backward step) -/

/-- **Lemma 5.8 of [BernshteynD23]** (`arxiv.tex:2803-2845`, multigraph form):
if `msvaStep` rolls back with `hit.stepIdx = st.steps.length` (a `0`-backward step, `delta = 0`),
then under the canonical scan order the first intersection `hit` occurs at a **vertex** in
`V(F_k) = chainVerts G st.candF` (never a `.fanEdge` or `.pathEdge`). -/
theorem lemma_5_8 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st st' : MSVAState V E} {delta : ℤ}
    {hit : Intersection V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hstep : msvaStep G κ ℓ st ℓ' = .cont st' delta (some hit))
    (hzero : hit.stepIdx = st.steps.length) :
    (∃ v, hit = .fanVertex st.steps.length v ∧ v ∈ chainVerts G st.candF) ∨
    (∃ v pos, hit = .pathVertex st.steps.length v pos ∧ v ∈ chainVerts G st.candF) := by
  unfold msvaStep at hstep
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep; simp at hstep
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hstep
    dsimp only at hstep
    obtain ⟨hu, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, hα_not_v, hβ_not_u, _, _, _, _, _, _, _⟩ :=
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
    set u := vsK.getD (ℓ' - 2) st.candPivot
    set uv := Pk.getLastD st.startEdge
    set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
    cases hscan : scanIntersection G visV_next visE_next u out.fan out.path with
    | none =>
      rw [hscan] at hstep; dsimp only at hstep
      split_ifs at hstep
      simp at hstep
    | some h =>
      rw [hscan] at hstep; dsimp only at hstep
      have hh_eq : h = hit := by
        split_ifs at hstep with hj
        · injection hstep with _ _ hhit; exact Option.some.inj hhit
      subst hh_eq
      have hc := hinv.hcand
      have hFk := hc.hF
      have hvisV_k : ∀ v, visV_next v = some k → v ∈ chainVerts G st.candF := by
        intro v hv
        rw [show visV_next = markVerts st.visV fanVertsK (some k) from rfl, markVerts_apply] at hv
        by_cases hm : v ∈ fanVertsK
        · exact (mem_fanLeaves_iff hFk v).mp hm
        · rw [ite_eq_right_iff.mpr fun h => absurd h hm] at hv
          obtain ⟨hr, _⟩ := (hinv.hvisV v k).mp hv; omega
      have hvisE_k : ∀ e', visE_next e' = some k → e' ∈ internalEdges Pk := by
        intro e' he'
        rw [show visE_next = markEdges st.visE Pk.tail.dropLast (some k) from rfl, markEdges_apply] at he'
        by_cases hm : e' ∈ Pk.tail.dropLast
        · exact List.mem_toFinset.mpr hm
        · rw [ite_eq_right_iff.mpr fun h => absurd h hm] at he'
          obtain ⟨hr, _⟩ := (hinv.hvisE e' k).mp he'; omega
      have hPlen_k : st.candP.length = 2 * ℓ := le_antisymm hc.hPlen (Nat.not_lt.mp hlt)
      have hviz_k := hc.hInv3.resolve_left (by
        rintro ⟨_, hP1⟩; have := congrArg List.length hP1; simp at this; omega)
      obtain ⟨hαψk, _, hVizk, _, _⟩ := hviz_k
      obtain ⟨_, _, hαFk, hβFk, mk, _, hmk_le, hPkeq⟩ := hVizk
      have hmk_eq : mk = 2 * ℓ := by
        have := congrArg List.length hPkeq
        rw [List.length_take, Nat.min_eq_left hmk_le] at this; omega
      set ψk := shift φ (chainOfSteps e st.steps)
      have hψFk_prop : G.IsPartialColoring κ (shift ψk st.candF) := hc.hshF.shift_proper
      have hαkIcc : st.candAlpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαψk).1
      have hβkIcc : st.candBeta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβFk).1
      have hendk_mem : chainEnd st.candF hFk.1.nonempty ∈ G.edges :=
        hFk.1.edges_mem _ (chainEnd_mem hFk.1.nonempty)
      have hendk_none : shift ψk st.candF (chainEnd st.candF hFk.1.nonempty) = none :=
        shift_chainEnd hFk.1.nodup hFk.1.nonempty
      have hfullPk_ge_raw : 2 * ℓ ≤ (maxPathChain G κ (shift ψk st.candF) st.candAlpha st.candBeta
          (chainEnd st.candF hFk.1.nonempty) (hFk.2 _ (chainEnd_mem hFk.1.nonempty))).length :=
        hmk_eq ▸ hmk_le
      let fullPk := maxPathChain G κ (shift ψk st.candF) st.candAlpha st.candBeta
        (chainEnd st.candF hFk.1.nonempty) (hFk.2 _ (chainEnd_mem hFk.1.nonempty))
      have hfullPk_ge : 2 * ℓ ≤ fullPk.length := hfullPk_ge_raw
      have hℓ'_le : ℓ' ≤ fullPk.length := le_trans (le_of_lt hℓ'2) hfullPk_ge
      have hℓ'_lt : ℓ' < fullPk.length := lt_of_lt_of_le hℓ'2 hfullPk_ge
      have hPk_eq : Pk = fullPk.take ℓ' := by
        dsimp only [Pk, fullPk]; rw [hPkeq, List.take_take, Nat.min_eq_left (by omega)]
      set yk := fanVEnd G st.candPivot st.candF hFk
      set Qk := G.maxAltPath κ (shift ψk st.candF) st.candAlpha st.candBeta yk
      set vsk := walkVerts G yk Qk
      have hQk_len : 2 * ℓ - 1 ≤ Qk.length := by
        have : fullPk.length = Qk.length + 1 := rfl; omega
      obtain ⟨hwk, _, _⟩ := walkVerts_maxAltPath_spec hψFk_prop hαkIcc hβkIcc (Or.inr hβFk)
      have hψ_next_eq : ψ_next = shift (shift ψk st.candF) (fullPk.take ℓ') := by
        dsimp only [ψ_next]; rw [hinv.hpsi, hPk_eq]
        have hPk_ne : fullPk.take ℓ' ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [List.length_take, Nat.min_eq_left hℓ'_le] at this; simp at this; omega
        have hPsh := isShiftable_maxPathChain_take hψFk_prop hαkIcc hβkIcc hendk_mem hendk_none
          (hFk.2 _ (chainEnd_mem hFk.1.nonempty)) hαFk hβFk (by omega) hℓ'_le
        have hcomb := vizing_chainSum_shiftable hFk hc.hshF hc.hFcol hαψk hβFk (m := ℓ')
          (by omega) hℓ'_le (Or.inl hℓ'_lt)
        exact (shift_chainSum hFk.1.nodup hPsh.1.nodup hFk.1.nonempty hPk_ne
          (by rw [chainStart_eq_getElem_zero]; simp [maxPathChain]) hcomb.2.2).symm
      have hPk_int_eq : Pk.tail.dropLast = Qk.take (ℓ' - 2) := by
        have htail : Pk.tail = Qk.take (ℓ' - 1) := by
          rw [hPk_eq]; cases ℓ' with | zero => omega | succ n => rfl
        rw [htail, List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
        congr 1; omega
      have hcol_Qk : ∀ t (ht : t < ℓ' - 2),
          ψ_next (Qk[t]'(by omega)) = some (if t % 2 = 0 then st.candBeta else st.candAlpha) := by
        intro t ht
        rw [hψ_next_eq]
        exact shift_maxPathChain_take_internal_color hψFk_prop hαkIcc hβkIcc hendk_mem hendk_none
          (hFk.2 _ (chainEnd_mem hFk.1.nonempty)) hαFk hβFk (by omega) hℓ'_lt ht
      have hcol_Qk_ab : ∀ t (ht : t < ℓ' - 2),
          ψ_next (Qk[t]'(by omega)) = some α_next ∨ ψ_next (Qk[t]'(by omega)) = some β_next := by
        intro t ht
        rw [hcol_Qk t ht]
        dsimp only [α_next, β_next]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl]
      have hspec53 :=
        lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
      have hout_eq : nextChain G κ ψ_next uv hu ℓ α_next β_next = out := rfl
      rw [hout_eq] at hspec53
      obtain ⟨hFt, _, hshF_t, _, hno_αβ, _, _, _, _, hcases⟩ := hspec53
      unfold scanIntersection at hscan
      cases h1 : scanFanVerts (E := E) visV_next (u :: fanLeaves G u out.fan) with
      | some hit1 =>
        rw [h1] at hscan; cases hscan
        obtain ⟨j', v, rfl, _, hv⟩ := scanFanVerts_eq_some h1
        have hj' : j' = k := hzero
        subst hj'
        exact Or.inl ⟨v, rfl, hvisV_k v hv⟩
      | none =>
        rw [h1] at hscan
        have hFV_none : ∀ v ∈ chainVerts G out.fan, visV_next v = none := fun v hm =>
          (scanFanVerts_eq_none_iff visV_next _).mp h1 v ((mem_fanLeaves_iff hFt v).mpr hm)
        cases h2 : scanFanEdges (V := V) visE_next out.fan with
        | some hit2 =>
          rw [h2] at hscan; cases hscan
          obtain ⟨j', e', rfl, he'F, he'vis⟩ := scanFanEdges_eq_some h2
          have hj' : j' = k := hzero
          subst hj'
          have he'int : e' ∈ Qk.take (ℓ' - 2) := by
            rw [← hPk_int_eq]; exact List.mem_toFinset.mp (hvisE_k e' he'vis)
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he'int
          have ht' : t < ℓ' - 2 := by rw [List.length_take] at ht; omega
          have hget : (Qk.take (ℓ' - 2))[t] = Qk[t]'(by omega) := List.getElem_take
          rw [hget] at he'F
          rcases hcol_Qk_ab t ht' with hαc | hβc
          · exact ((hno_αβ _ he'F).1 hαc).elim
          · exact ((hno_αβ _ he'F).2 hβc).elim
        | none =>
          rw [h2] at hscan
          have hFE_none : ∀ f ∈ out.fan, visE_next f = none := (scanFanEdges_eq_none_iff visE_next _).mp h2
          rw [fanLeaves_getLastD_eq_fanVEnd hFt] at hscan
          rcases scanPathTail_eq_some hscan with
              ⟨j', e', pos, hpos, rfl, he'eq, he'vis, hprevE, hprevV⟩ |
              ⟨j', w, pos, hpos, rfl, _, hwvis, _, _⟩
          · exfalso
            have hj' : j' = k := hzero
            subst hj'
            have he'int : e' ∈ Qk.take (ℓ' - 2) := by
              rw [← hPk_int_eq]; exact List.mem_toFinset.mp (hvisE_k e' he'vis)
            obtain ⟨t, ht, ht_eq⟩ := List.getElem_of_mem he'int
            have ht' : t < ℓ' - 2 := by rw [List.length_take] at ht; omega
            have hget_t : (Qk.take (ℓ' - 2))[t] = Qk[t]'(by omega) := List.getElem_take
            rw [hget_t] at ht_eq
            let ψ' := shift ψ_next out.fan
            have hψ'_prop : G.IsPartialColoring κ ψ' := hshF_t.shift_proper
            have hQk_not_F : ∀ s (hs : s < ℓ' - 2), Qk[s]'(by omega) ∉ out.fan := by
              intro s hs hm
              have h1 := hFE_none _ hm
              have hmem : Qk[s]'(by omega) ∈ Pk.tail.dropLast := by
                rw [hPk_int_eq]
                have hgs : (Qk.take (ℓ' - 2))[s]'(by rw [List.length_take]; omega) = Qk[s]'(by omega) :=
                  List.getElem_take
                rw [← hgs]; exact List.getElem_mem _
              have h2 : visE_next (Qk[s]'(by omega)) = some k := by
                rw [show visE_next = markEdges st.visE Pk.tail.dropLast (some k) from rfl,
                  markEdges_apply, ite_eq_left_iff.mpr fun h => absurd hmem h]
              rw [h1] at h2; simp at h2
            have hψ'_Qk : ∀ s (hs : s < ℓ' - 2),
                ψ' (Qk[s]'(by omega)) = some (if s % 2 = 0 then st.candBeta else st.candAlpha) := by
              intro s hs
              dsimp only [ψ']
              rw [shift_of_not_mem (hQk_not_F s hs)]
              exact hcol_Qk s hs
            have hcase2 : out.alpha = α_next ∧ out.beta = β_next ∧
                IsVizingChain G κ ψ_next α_next β_next u out.fan out.path := by
              rcases hcases with ⟨_, hP1⟩ | ⟨hαeq, hβeq, _, hViz, _⟩ |
                  ⟨hγu, _, hγα, hγβ, hδα, hδβ, hViz3, _, _, _⟩
              · rw [hP1] at hpos; simp at hpos
              · exact ⟨hαeq, hβeq, hViz⟩
              · exfalso
                obtain ⟨_, _, _, hδF_t, mt, _, _, hPt_eq⟩ := hViz3
                have hγIcc : out.alpha ∈ Finset.Icc 1 κ :=
                  Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hγu).1
                have hδIcc : out.beta ∈ Finset.Icc 1 κ :=
                  Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hδF_t).1
                have hmaxt := G.maxAltPath_spec hψ'_prop hγIcc hδIcc (Or.inr hδF_t)
                have hmem_Qt : e' ∈ G.maxAltPath κ ψ' out.alpha out.beta (fanVEnd G u out.fan hFt) := by
                  have htail : out.path.tail = (G.maxAltPath κ ψ' out.alpha out.beta
                      (fanVEnd G u out.fan hFt)).take (mt - 1) := by
                    rw [hPt_eq]; cases mt with | zero => simp [hPt_eq] at hpos | succ n => rfl
                  have hm1 : e' ∈ out.path.tail := he'eq ▸ List.getElem_mem hpos
                  exact List.mem_of_mem_take (htail ▸ hm1)
                have hcol_γδ : ψ' e' = some out.alpha ∨ ψ' e' = some out.beta := by
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem_Qt
                  rcases hmaxt.1.2 with ha | hb
                  · have := ha idx hidx; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
                  · have := hb idx hidx; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
                have hcol_ab : ψ' e' = some α_next ∨ ψ' e' = some β_next := by
                  dsimp only [ψ']
                  rw [← ht_eq, shift_of_not_mem (hQk_not_F t ht')]
                  exact hcol_Qk_ab t ht'
                rcases hcol_γδ with h1 | h1 <;> rcases hcol_ab with h2 | h2 <;>
                  rw [h1, Option.some.injEq] at h2
                · exact hγα h2
                · exact hγβ h2
                · exact hδα h2
                · exact hδβ h2
            obtain ⟨_, _, hViz2⟩ := hcase2
            obtain ⟨_, _, hαF_t, hβF_t, mt, hmt1, hmt_le, hPt_eq⟩ := hViz2
            let yT := fanVEnd G u out.fan hFt
            let Qt := G.maxAltPath κ ψ' α_next β_next yT
            have hαIcc : α_next ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hα_u).1
            have hβIcc : β_next ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβ_v).1
            obtain ⟨hwt, _, _⟩ := walkVerts_maxAltPath_spec hψ'_prop hαIcc hβIcc (Or.inr hβF_t)
            have hmaxt := G.maxAltPath_spec hψ'_prop hαIcc hβIcc (Or.inr hβF_t)
            have hPt_tail : out.path.tail = Qt.take (mt - 1) := by
              rw [hPt_eq]; cases mt with | zero => omega | succ n => rfl
            have hmt_leQ : mt - 1 ≤ Qt.length := by
              have h1 : mt ≤ (maxPathChain G κ ψ' α_next β_next (chainEnd out.fan hFt.1.nonempty)
                  (hFt.2 _ (chainEnd_mem hFt.1.nonempty))).length := hmt_le
              have h2 : (maxPathChain G κ ψ' α_next β_next (chainEnd out.fan hFt.1.nonempty)
                  (hFt.2 _ (chainEnd_mem hFt.1.nonempty))).length = Qt.length + 1 := rfl
              omega
            have hwalk_Pt : G.WalkVertices out.path.tail (walkVerts G yT out.path.tail) := by
              rw [hPt_tail, walkVerts_take]
              exact hwt.take (mt - 1) hmt_leQ
            have hpos_Qt : pos < Qt.length := by
              rw [hPt_tail, List.length_take] at hpos; omega
            set v_pos := (walkVerts G yT out.path.tail)[pos]'(by rw [walkVerts_length]; omega)
            have hvpos_none : visV_next v_pos = none := by
              cases pos with
              | zero =>
                have h0 : v_pos = yT := by
                  have hhd := walkVerts_head? G yT out.path.tail
                  have hne := walkVerts_ne_nil G yT out.path.tail
                  have hget0 : (walkVerts G yT out.path.tail).head? =
                      some ((walkVerts G yT out.path.tail)[0]'(List.length_pos_iff.mpr hne)) := by
                    rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                  rw [hget0, Option.some.injEq] at hhd; exact hhd
                rw [h0]
                exact hFV_none yT (mem_chainVerts.mpr ⟨chainEnd out.fan hFt.1.nonempty,
                  chainEnd_mem hFt.1.nonempty, G.otherEnd_mem _⟩)
              | succ p => exact hprevV p (by omega)
            have hvpos_mem_e' : v_pos ∈ G.ends e' := by
              have hst := hwalk_Pt.2 pos hpos
              rw [← he'eq, hst.2]; exact Sym2.mem_mk_left _ _
            have hstep_t := hwk.2 t (by change t < Qk.length; omega)
            rw [← ht_eq, hstep_t.2, Sym2.mem_iff] at hvpos_mem_e'
            have hex_m : ∃ m, ∃ hm : m ≤ ℓ' - 2,
                v_pos = vsk[m]'(by rw [walkVerts_length]; omega) := by
              rcases hvpos_mem_e' with h1 | h2
              · exact ⟨t, by omega, h1⟩
              · exact ⟨t + 1, by omega, h2⟩
            obtain ⟨m, hm_le, hvpos_eq⟩ := hex_m
            by_cases hm0 : m = 0
            · subst hm0
              have h0 : vsk[0]'(by rw [walkVerts_length]; omega) = yk := by
                have hhd := walkVerts_head? G yk Qk
                have hne := walkVerts_ne_nil G yk Qk
                have hget0 : vsk.head? = some (vsk[0]'(List.length_pos_iff.mpr hne)) := by
                  rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                rw [hget0, Option.some.injEq] at hhd; exact hhd
              have hv_in : v_pos ∈ fanVertsK :=
                (mem_fanLeaves_iff hFk v_pos).mpr (by
                  rw [hvpos_eq, h0]
                  exact mem_chainVerts.mpr ⟨chainEnd st.candF hFk.1.nonempty,
                    chainEnd_mem hFk.1.nonempty, G.otherEnd_mem _⟩)
              have hsome : visV_next v_pos = some k := by
                rw [show visV_next = markVerts st.visV fanVertsK (some k) from rfl,
                  markVerts_apply, ite_eq_left_iff.mpr fun h => absurd hv_in h]
              rw [hsome] at hvpos_none; simp at hvpos_none
            · by_cases hm_top : m = ℓ' - 2
              · subst hm_top
                have hu_eq : u = vsk[ℓ' - 2]'(by rw [walkVerts_length]; omega) := by
                  dsimp only [u, vsK, yK]
                  rw [fanLeaves_getLastD_eq_fanVEnd hFk]
                  have hPkt : Pk.tail = Qk.take (ℓ' - 1) := by
                    rw [hPk_eq]; cases ℓ' with | zero => omega | succ n => rfl
                  rw [hPkt, walkVerts_take, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
                  simp [List.getElem_take]
                  rfl
                have hvpos_u : v_pos = u := hvpos_eq.trans hu_eq.symm
                cases pos with
                | zero =>
                  have h0 : v_pos = yT := by
                    have hhd := walkVerts_head? G yT out.path.tail
                    have hne := walkVerts_ne_nil G yT out.path.tail
                    have hget0 : (walkVerts G yT out.path.tail).head? =
                        some ((walkVerts G yT out.path.tail)[0]'(List.length_pos_iff.mpr hne)) := by
                      rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                    rw [hget0, Option.some.injEq] at hhd; exact hhd
                  exact fanVEnd_ne_pivot hFt (h0.symm.trans hvpos_u)
                | succ p =>
                  set f1 := out.path.tail[p]'(by omega)
                  set f2 := out.path.tail[p + 1]'hpos
                  have hf1_eq : f1 = Qt[p]'(by omega) := by
                    simp only [f1, hPt_tail, List.getElem_take]
                  have hf2_eq : f2 = Qt[p + 1]'hpos_Qt := by
                    simp only [f2, hPt_tail, List.getElem_take]
                  have hf1_ne_f2 : f1 ≠ f2 := by
                    rw [hf1_eq, hf2_eq]
                    intro heq
                    have hinj := List.nodup_iff_injective_getElem.mp hmaxt.1.1.nodup
                    have hfin := hinj (a₁ := ⟨p, by change p < Qt.length; omega⟩)
                      (a₂ := ⟨p + 1, by change p + 1 < Qt.length; omega⟩) heq
                    have := congrArg Fin.val hfin; dsimp at this; omega
                  have hst1 := hwalk_Pt.2 p (by omega)
                  have hst2 := hwalk_Pt.2 (p + 1) hpos
                  have hu_f1 : u ∈ G.ends f1 := by
                    rw [← hvpos_u, hst1.2]; exact Sym2.mem_mk_right _ _
                  have hu_f2 : u ∈ G.ends f2 := by
                    rw [← hvpos_u, hst2.2]; exact Sym2.mem_mk_left _ _
                  have hcol_Qt : ∀ r (hr : r < Qt.length),
                      ψ' Qt[r] = some α_next ∨ ψ' Qt[r] = some β_next := by
                    intro r hr
                    rcases hmaxt.1.2 with ha | hb
                    · have := ha r hr; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
                    · have := hb r hr; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
                  have hα_miss : α_next ∈ G.miss κ ψ' u := by rwa [miss_shift_fan_pivot hFt hshF_t]
                  have hf1_β : ψ' f1 = some β_next := by
                    rcases hf1_eq ▸ hcol_Qt p (by omega) with hαc | hβc
                    · exact absurd hαc ((EdgeGraph.mem_miss.mp hα_miss).2 _ hst1.1 hu_f1)
                    · exact hβc
                  have hf2_β : ψ' f2 = some β_next := by
                    rcases hf2_eq ▸ hcol_Qt (p + 1) hpos_Qt with hαc | hβc
                    · exact absurd hαc ((EdgeGraph.mem_miss.mp hα_miss).2 _ hst2.1 hu_f2)
                    · exact hβc
                  exact hψ'_prop.2 f1 hst1.1 f2 hst2.1 hf1_ne_f2 ⟨u, hu_f1, hu_f2⟩ β_next hf1_β hf2_β
              · have hm1 : 1 ≤ m := by omega
                have hm3 : m < ℓ' - 2 := by omega
                set g1 := Qk[m - 1]'(by omega)
                set g2 := Qk[m]'(by omega)
                have hst_g1 := hwk.2 (m - 1) (by change m - 1 < Qk.length; omega)
                have hst_g2 := hwk.2 m (by change m < Qk.length; omega)
                have hv_g1 : v_pos ∈ G.ends g1 := by
                  rw [hst_g1.2, hvpos_eq]
                  have heq : vsk[m - 1 + 1]'(by rw [walkVerts_length]; omega) =
                      vsk[m]'(by rw [walkVerts_length]; omega) := by congr 1; omega
                  rw [heq]; exact Sym2.mem_mk_right _ _
                have hv_g2 : v_pos ∈ G.ends g2 := by
                  rw [hst_g2.2, hvpos_eq]; exact Sym2.mem_mk_left _ _
                have hcol_g1 := hψ'_Qk (m - 1) (by omega)
                have hcol_g2 := hψ'_Qk m hm3
                have hhas_αβ : (∃ g ∈ ({g1, g2} : Finset E), g ∈ G.edges ∧ v_pos ∈ G.ends g ∧ ψ' g = some α_next) ∧
                    (∃ g ∈ ({g1, g2} : Finset E), g ∈ G.edges ∧ v_pos ∈ G.ends g ∧ ψ' g = some β_next) := by
                  by_cases hp : m % 2 = 0
                  · have hp1 : (m - 1) % 2 = 1 := by omega
                    simp only [hp, hp1, ↓reduceIte] at hcol_g1 hcol_g2
                    dsimp only [α_next, β_next]
                    split_ifs
                    · exact ⟨⟨g2, by simp, hst_g2.1, hv_g2, hcol_g2⟩, ⟨g1, by simp, hst_g1.1, hv_g1, hcol_g1⟩⟩
                    · exact ⟨⟨g1, by simp, hst_g1.1, hv_g1, hcol_g1⟩, ⟨g2, by simp, hst_g2.1, hv_g2, hcol_g2⟩⟩
                  · have hp1 : (m - 1) % 2 = 0 := by omega
                    simp only [hp, hp1, ↓reduceIte] at hcol_g1 hcol_g2
                    dsimp only [α_next, β_next]
                    split_ifs
                    · exact ⟨⟨g1, by simp, hst_g1.1, hv_g1, hcol_g1⟩, ⟨g2, by simp, hst_g2.1, hv_g2, hcol_g2⟩⟩
                    · exact ⟨⟨g2, by simp, hst_g2.1, hv_g2, hcol_g2⟩, ⟨g1, by simp, hst_g1.1, hv_g1, hcol_g1⟩⟩
                cases pos with
                | zero =>
                  have h0 : v_pos = yT := by
                    have hhd := walkVerts_head? G yT out.path.tail
                    have hne := walkVerts_ne_nil G yT out.path.tail
                    have hget0 : (walkVerts G yT out.path.tail).head? =
                        some ((walkVerts G yT out.path.tail)[0]'(List.length_pos_iff.mpr hne)) := by
                      rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                    rw [hget0, Option.some.injEq] at hhd; exact hhd
                  obtain ⟨g, _, hg_edge, hv_g, hg_β⟩ := hhas_αβ.2
                  have hyT_g : yT ∈ G.ends g := h0 ▸ hv_g
                  exact (EdgeGraph.mem_miss.mp hβF_t).2 g hg_edge hyT_g hg_β
                | succ p =>
                  set f1 := out.path.tail[p]'(by omega)
                  have hf1_eq : f1 = Qt[p]'(by omega) := by
                    simp only [f1, hPt_tail, List.getElem_take]
                  have hst1 := hwalk_Pt.2 p (by omega)
                  have hv_f1 : v_pos ∈ G.ends f1 := by rw [hst1.2]; exact Sym2.mem_mk_right _ _
                  have hcol_f1 : ψ' f1 = some α_next ∨ ψ' f1 = some β_next := by
                    rw [hf1_eq]
                    rcases hmaxt.1.2 with ha | hb
                    · have := ha p (by change p < Qt.length; omega)
                      split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
                    · have := hb p (by change p < Qt.length; omega)
                      split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
                  have hf1_in_pair : f1 = g1 ∨ f1 = g2 := by
                    rcases hcol_f1 with hαc | hβc
                    · obtain ⟨g, hg_mem, hg_edge, hv_g, hg_col⟩ := hhas_αβ.1
                      have heq : f1 = g := by
                        by_contra hne
                        exact hψ'_prop.2 f1 hst1.1 g hg_edge hne ⟨v_pos, hv_f1, hv_g⟩ α_next hαc hg_col
                      rw [heq]; simpa using hg_mem
                    · obtain ⟨g, hg_mem, hg_edge, hv_g, hg_col⟩ := hhas_αβ.2
                      have heq : f1 = g := by
                        by_contra hne
                        exact hψ'_prop.2 f1 hst1.1 g hg_edge hne ⟨v_pos, hv_f1, hv_g⟩ β_next hβc hg_col
                      rw [heq]; simpa using hg_mem
                  have hf1_mem_int : f1 ∈ Pk.tail.dropLast := by
                    rw [hPk_int_eq]
                    rcases hf1_in_pair with heq1 | heq2
                    · rw [heq1]
                      have hg : (Qk.take (ℓ' - 2))[m - 1]'(by rw [List.length_take]; omega) = g1 :=
                        List.getElem_take
                      rw [← hg]; exact List.getElem_mem _
                    · rw [heq2]
                      have hg : (Qk.take (ℓ' - 2))[m]'(by rw [List.length_take]; omega) = g2 :=
                        List.getElem_take
                      rw [← hg]; exact List.getElem_mem _
                  have hsome : visE_next f1 = some k := by
                    rw [show visE_next = markEdges st.visE Pk.tail.dropLast (some k) from rfl,
                      markEdges_apply, ite_eq_left_iff.mpr fun h => absurd hf1_mem_int h]
                  have hnone_f1 : visE_next f1 = none := hprevE p (by omega)
                  rw [hsome] at hnone_f1; simp at hnone_f1
          · have hj' : j' = k := hzero
            subst hj'
            exact Or.inr ⟨w, 0 + pos, rfl, hvisV_k w hwvis⟩

/-! ### Step-count bounds for `msvaInit` and `msvaStep` -/

/-- Elementary step-count bound for `msvaInit` (`O(Δ + ℓ)`). -/
theorem msvaInit_stepCount_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (msvaInit G κ φ e x hx ℓ).stepCount ≤ G.deg x + 4 * ℓ + 2 := by
  have h52 := lemma_5_2 hφ hκ hμ he hnone hx hℓ
  obtain ⟨_, _, _, _, _, _, _, hsteps, _, _, _, _⟩ := h52
  dsimp only [msvaInit]
  omega

/-- Every fan around `x` has length at most `G.deg x`. -/
theorem IsFan.length_le_deg [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {x : V}
    {F : List E} (hF : IsFan G x F) : F.length ≤ G.deg x := by
  have hcard : F.toFinset.card = F.length := List.toFinset_card_of_nodup hF.1.nodup
  rw [← hcard, EdgeGraph.deg]
  refine Finset.card_le_card fun e' he' => ?_
  have hm := List.mem_toFinset.mp he'
  exact EdgeGraph.mem_incident.mpr ⟨hF.1.edges_mem _ hm, hF.2 _ hm⟩

private theorem tailChain_length_le (segs : List (StepRecord V E)) :
    (tailChain segs).length ≤ segs.foldl (fun acc r => acc + r.fan.length + r.path.length) 0 := by
  cases segs with
  | nil => simp [tailChain]
  | cons r rs =>
    have hfold : ∀ (acc : List E) (n : ℕ) (xs : List (StepRecord V E)),
        acc.length ≤ n →
        (xs.foldl (fun a s => chainSum (chainSum a s.fan) s.path) acc).length ≤
          xs.foldl (fun k s => k + s.fan.length + s.path.length) n := by
      intro acc n xs hle
      induction xs generalizing acc n with
      | nil => exact hle
      | cons s xs' ih =>
        simp only [List.foldl_cons]
        apply ih
        simp only [chainSum, List.length_append, List.length_tail]
        omega
    simp only [tailChain, List.foldl_cons]
    apply hfold
    simp only [chainSum, List.length_append, List.length_tail]
    omega

private theorem foldl_seg_sum_le {Δ ℓ : ℕ} (segs : List (StepRecord V E))
    (hb : ∀ r ∈ segs, r.fan.length ≤ Δ ∧ r.path.length ≤ 2 * ℓ) :
    segs.foldl (fun acc r => acc + r.fan.length + r.path.length) 0 ≤ segs.length * (Δ + 2 * ℓ) := by
  have hgen : ∀ (n : ℕ),
      segs.foldl (fun acc r => acc + r.fan.length + r.path.length) n ≤
        n + segs.length * (Δ + 2 * ℓ) := by
    induction segs with
    | nil => intro n; simp
    | cons r rs ih =>
      intro n
      simp only [List.foldl_cons, List.length_cons]
      have ⟨h1, h2⟩ := hb r List.mem_cons_self
      have h3 := ih (fun s hs => hb s (List.mem_cons_of_mem _ hs)) (n + r.fan.length + r.path.length)
      have hmul : (rs.length + 1) * (Δ + 2 * ℓ) = rs.length * (Δ + 2 * ℓ) + (Δ + 2 * ℓ) := by
        rw [Nat.add_mul, one_mul]
      omega
  simpa using hgen 0

/-- Elementary step-count bound for `msvaStep` (`O((1 + max(0, -delta)) * (Δ + ℓ))`):
if `∀ z, G.deg z ≤ Δ`, then on a forward step (`delta = 1`),
`st'.stepCount ≤ st.stepCount + 3 * Δ + 8 * ℓ + 3`;
and on a rollback step (`delta = j - k ≤ 0`, undoing `k - j + 1` steps),
`st'.stepCount ≤ st.stepCount + 3 * Δ + 8 * ℓ + 4 + 2 * (k - j + 1) * (Δ + 2 * ℓ)`. -/
theorem msvaStep_stepCount_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st st' : MSVAState V E} {delta : ℤ}
    {hit : Option (Intersection V E)}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hstep : msvaStep G κ ℓ st ℓ' = .cont st' delta hit) :
    st'.stepCount ≤ st.stepCount + 3 * Δ + 8 * ℓ + 4 +
      2 * (st.steps.length + 1 - st'.steps.length) * (Δ + 2 * ℓ) := by
  unfold msvaStep at hstep
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep; simp at hstep
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hstep
    dsimp only at hstep
    obtain ⟨hu, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, _, hβ_not_u, _, _, _, _, _, _, _⟩ :=
      lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hlt
    rw [dite_eq_left_of_eq_true (eq_true hu)] at hstep
    set Pk := st.candP.take ℓ'
    set β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    set α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    set ψ_next := shift st.psi (chainSum st.candF Pk)
    set yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    set vsK := walkVerts G yK Pk.tail
    set u := vsK.getD (ℓ' - 2) st.candPivot
    set uv := Pk.getLastD st.startEdge
    set recK : StepRecord V E :=
      ⟨st.candF, st.candPivot, Pk, st.candP, ℓ', st.candAlpha, st.candBeta⟩
    set steps' := st.steps ++ [recK]
    set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
    have hspec53 :=
      lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
    have hout_eq : nextChain G κ ψ_next uv hu ℓ α_next β_next = out := rfl
    rw [hout_eq] at hspec53
    obtain ⟨hFt, _, _, _, _, _, _, hPlen_t, hsteps_t, _⟩ := hspec53
    have hFk_le : st.candF.length ≤ Δ := le_trans hinv.hcand.hF.length_le_deg (hΔ _)
    have hFt_le : out.fan.length ≤ Δ := le_trans hFt.length_le_deg (hΔ _)
    have hPk_le : (st.candP.take ℓ').length ≤ 2 * ℓ :=
      le_trans (List.length_take_le ℓ' st.candP) (le_of_lt hℓ'2)
    have hdu : G.deg u ≤ Δ := hΔ u
    cases hscan : scanIntersection G _ _ u out.fan out.path with
    | some h =>
      rw [hscan] at hstep; dsimp only at hstep
      split_ifs at hstep with hj
      injection hstep with hst'_eq _ _
      subst hst'_eq
      dsimp only
      have hrb_le := tailChain_length_le (steps'.drop h.stepIdx)
      have hseg_b : ∀ r ∈ steps'.drop h.stepIdx, r.fan.length ≤ Δ ∧ r.path.length ≤ 2 * ℓ := by
        intro r hr
        have hmem := List.mem_of_mem_drop hr
        rcases List.mem_append.mp hmem with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
          obtain ⟨hci, hflen, _, htr2, hpeq⟩ := hinv.hsteps i hi
          refine ⟨le_trans hci.hF.length_le_deg (hΔ _), ?_⟩
          rw [hpeq, List.length_take]; omega
        · simp only [List.mem_singleton] at h2; subst h2
          exact ⟨hFk_le, hPk_le⟩
      have hsum_le := foldl_seg_sum_le (steps'.drop h.stepIdx) hseg_b
      have hlen_drop : (steps'.drop h.stepIdx).length = st.steps.length + 1 - (steps'.take h.stepIdx).length := by
        simp [steps', List.length_drop, List.length_take]; omega
      rw [hlen_drop] at hsum_le
      have h2mul : 2 * (st.steps.length + 1 - (steps'.take h.stepIdx).length) * (Δ + 2 * ℓ) =
          2 * ((st.steps.length + 1 - (steps'.take h.stepIdx).length) * (Δ + 2 * ℓ)) :=
        Nat.mul_assoc 2 _ _
      omega
    | none =>
      rw [hscan] at hstep; dsimp only at hstep
      split_ifs at hstep
      injection hstep with hst'_eq _ _
      subst hst'_eq
      dsimp only
      omega

/-! ### Output theorems (Item 4: multigraph `Δ + μ` and simple-graph `Δ + 1`) -/

/-- **Output theorem for MSVA (loopless multigraph form, `κ = Δ + μ`)**:
whenever `msvaRun G κ φ e x hx ℓ ls` terminates with `.done C deltas steps` (`ℓ ≥ 3`,
`∀ ℓ' ∈ ls, ℓ ≤ ℓ' < 2ℓ`), `C` is a `φ`-happy chain starting at `e`, and shifting along `C` and
augmenting with `happyColor G κ φ C _` yields a proper partial `κ`-edge coloring `φ'` such that:
1. `G.ExtendsToEdge κ φ φ' e` (every previously colored edge stays colored, and `e` becomes colored),
2. `G.uncolored φ' = (G.uncolored φ).erase e` and `(G.uncolored φ').card + 1 = (G.uncolored φ).card`,
3. `∀ e' ∉ C, φ' e' = φ e'` (identical colors outside `C`).

This is the exact single-iteration specification used by Lemma C.4 (via Proposition C.5). -/
theorem msva_extend_coloring [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ls : List ℕ} (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ)
    {C : List E} {deltas : List ℤ} {steps : ℕ}
    (hdone : msvaRun G κ φ e x hx ℓ ls = .done C deltas steps) :
    ∃ hhappy : IsHappyChain G κ φ C,
      let φ' := aug φ C hhappy.1.1.nonempty (happyColor G κ φ C hhappy)
      chainStart C hhappy.1.1.nonempty = e ∧
      G.IsPartialColoring κ φ' ∧
      G.ExtendsToEdge κ φ φ' e ∧
      G.uncolored φ' = (G.uncolored φ).erase e ∧
      (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
      ∀ e' ∉ C, φ' e' = φ e' := by
  have hrun := lemma_5_6_run hφ hκ hμ he hnone hx hℓ hls
  rw [hdone] at hrun
  obtain ⟨hhappy, hne, hstart, htail_col⟩ := hrun
  have hcol_miss : ∀ w ∈ G.ends (chainEnd C hhappy.1.1.nonempty),
      happyColor G κ φ C hhappy ∈ G.miss κ (shift φ C) w :=
    fun _ hw => happyColor_mem_miss hhappy hw
  refine ⟨hhappy, hstart, hhappy.aug_isPartialColoring hcol_miss, ?_, ?_, ?_, ?_⟩
  · rw [← hstart]; exact hhappy.aug_extendsToEdge htail_col hcol_miss
  · rw [← hstart]; exact hhappy.uncolored_aug htail_col (happyColor G κ φ C hhappy)
  · have hunc : G.uncolored (aug φ C hhappy.1.1.nonempty (happyColor G κ φ C hhappy)) =
        (G.uncolored φ).erase e := by
      rw [← hstart]; exact hhappy.uncolored_aug htail_col (happyColor G κ φ C hhappy)
    rw [hunc]
    exact Finset.card_erase_add_one (EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩)
  · intro e' he'
    exact aug_of_not_mem hhappy.1.1.nonempty (happyColor G κ φ C hhappy) he'

/-- **Output theorem for MSVA (simple-graph specialization, `μ = 1`, `κ = Δ + 1`)**:
specialization of `msva_extend_coloring` to simple graphs, giving the single-iteration
specification used by Lemma C.4 (via Proposition C.3). -/
theorem msva_extend_coloring_simple [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    (hsimp : G.IsSimple) {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + 1 ≤ κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ls : List ℕ} (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ)
    {C : List E} {deltas : List ℤ} {steps : ℕ}
    (hdone : msvaRun G κ φ e x hx ℓ ls = .done C deltas steps) :
    ∃ hhappy : IsHappyChain G κ φ C,
      let φ' := aug φ C hhappy.1.1.nonempty (happyColor G κ φ C hhappy)
      chainStart C hhappy.1.1.nonempty = e ∧
      G.IsPartialColoring κ φ' ∧
      G.ExtendsToEdge κ φ φ' e ∧
      G.uncolored φ' = (G.uncolored φ).erase e ∧
      (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
      ∀ e' ∉ C, φ' e' = φ e' := by
  have hμ : ∀ u v, G.mult u v ≤ 1 := by
    intro u v
    rw [EdgeGraph.mult, Finset.card_le_one]
    intro e1 he1 e2 he2
    rw [Finset.mem_filter] at he1 he2
    exact hsimp e1 he1.1 e2 he2.1 (he1.2.trans he2.2.symm)
  exact msva_extend_coloring hφ hκ hμ he hnone hx hℓ hls hdone

end Vizing.MSVA
