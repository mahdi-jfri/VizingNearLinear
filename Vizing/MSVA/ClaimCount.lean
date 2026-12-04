module

public import Vizing.MSVA.CountHelpers
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Candidate Sets, the Claim of Lemma 6.3, and Bicolor-Degree Telescoping

This file defines the finite candidate sets used in the proof of **Lemma 6.3 of
[BernshteynD23]** (`arxiv.tex:3057-3126`) in the loopless multigraph form of **[Dhawan24]**
(Claim 4.8.1 and Appendix A), proves their cardinality bounds, proves the Claim
(`claim_prev_mem_candidates`), and proves the bicolor-degree telescoping lemma
(`bicolorDeg_tele_steps'`) needed by Subcase 2b.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Candidate sets and their cardinality bounds -/

/-- Helper for `claimCandidates`: given `y_k = vEnd(F_k)` and `ℓ_rec`, enumerate all candidate
`(f', u', ℓ_rec)` triples by picking `e_end ∈ G.incident y_k` (fixing `v' = Pivot(F_k)`) and
`f' ∈ G.incident v'` (fixing `u' = vStart(F_k)`). -/
def claimTailCandidates [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (y : V) (ℓ_rec : ℕ) : Finset (E × V × ℕ) :=
  (G.incident y).biUnion fun e_end =>
    let v' := if h : y ∈ G.ends e_end then G.otherEnd h else y
    (G.incident v').image fun f' =>
      let u' := if h : v' ∈ G.ends f' then G.otherEnd h else v'
      (f', u', ℓ_rec)

theorem card_claimTailCandidates_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) (y : V) (ℓ_rec : ℕ) :
    (claimTailCandidates G y ℓ_rec).card ≤ Δ * Δ := by
  unfold claimTailCandidates
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum fun e_end _ => le_trans Finset.card_image_le (hΔ _)) ?_
  simp only [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right Δ (hΔ y)

/-- Explicit candidate set for `(f', u', ℓ_t)` given `v_k = vEnd(P_k) = vStart(F̃)`
(the Claim in Lemma 6.3 of [BernshteynD23], multigraph edge-picking form of [Dhawan24, Claim 4.8.1]). -/
noncomputable def claimCandidates [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (v_k : V) : Finset (E × V × ℕ) :=
  (G.incident v_k).biUnion fun uv_k =>
    (Finset.Icc 1 κ).biUnion fun c₂ =>
      let u_k := if h : v_k ∈ G.ends uv_k then G.otherEnd h else v_k
      let c₁ := (φ uv_k).getD 0
      let res := traceAltStep G φ c₂ c₁ G.edges.card u_k 1
      claimTailCandidates G res.1 (res.2 + 1)

theorem card_claimCandidates_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ Δ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) (φ : E → Option ℕ) (v_k : V) :
    (claimCandidates G κ φ v_k).card ≤ Δ ^ 3 * κ := by
  unfold claimCandidates
  have h2 : ∀ uv_k ∈ G.incident v_k,
      ((Finset.Icc 1 κ).biUnion fun c₂ =>
        let u_k := if h : v_k ∈ G.ends uv_k then G.otherEnd h else v_k
        let c₁ := (φ uv_k).getD 0
        let res := traceAltStep G φ c₂ c₁ G.edges.card u_k 1
        claimTailCandidates G res.1 (res.2 + 1)).card ≤ κ * (Δ * Δ) := by
    intro uv_k _
    calc _ ≤ ∑ _c₂ ∈ Finset.Icc 1 κ, (Δ * Δ) :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun c₂ _ => card_claimTailCandidates_le hΔ _ _)
      _ = (Finset.Icc 1 κ).card * (Δ * Δ) := by simp
      _ = κ * (Δ * Δ) := by simp [Nat.card_Icc]
  calc _ ≤ ∑ _uv_k ∈ G.incident v_k, (κ * (Δ * Δ)) :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum h2)
    _ = G.deg v_k * (κ * (Δ * Δ)) := by simp [EdgeGraph.deg]
    _ ≤ Δ * (κ * (Δ * Δ)) := Nat.mul_le_mul_right _ (hΔ v_k)
    _ = Δ ^ 3 * κ := by ring

/-- First `2 ℓ` vertices along the maximal `{γ, δ}`-alternating path from `y` under `φ`. -/
noncomputable def pathVertsFrom [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ) (y : V) (γ δ : ℕ) : Finset V :=
  ((walkVerts G y (G.maxAltPath κ φ γ δ y)).take (2 * ℓ)).toFinset

theorem card_pathVertsFrom_le [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ) (y : V) (γ δ : ℕ) :
    (pathVertsFrom G κ φ ℓ y γ δ).card ≤ 2 * ℓ :=
  le_trans (List.toFinset_card_le _) (List.length_take_le (2 * ℓ) _)

/-- Vertices reachable in two steps from a `{ζ, η}`-endpoint of `w` over all color pairs `(ζ, η)`. -/
noncomputable def subcase2bFromVert [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (w : V) : Finset V :=
  (Finset.Icc 1 κ ×ˢ Finset.Icc 1 κ).biUnion fun c =>
    (bicolorEndpoints G φ c.1 c.2 w).biUnion (twoStepVerts G)

theorem card_subcase2bFromVert_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ Δ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) (φ : E → Option ℕ) (w : V) :
    (subcase2bFromVert G κ φ w).card ≤ 2 * κ ^ 2 * Δ ^ 2 := by
  unfold subcase2bFromVert
  have hinner : ∀ c : ℕ × ℕ,
      ((bicolorEndpoints G φ c.1 c.2 w).biUnion (twoStepVerts G)).card ≤ 2 * Δ ^ 2 := by
    intro c
    calc _ ≤ ∑ _y ∈ bicolorEndpoints G φ c.1 c.2 w, Δ ^ 2 :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun y _ => card_twoStepVerts_le hΔ y)
      _ = (bicolorEndpoints G φ c.1 c.2 w).card * Δ ^ 2 := by simp
      _ ≤ 2 * Δ ^ 2 := Nat.mul_le_mul_right _ (card_bicolorEndpoints_le_two G φ c.1 c.2 w)
  calc _ ≤ ∑ _c ∈ Finset.Icc 1 κ ×ˢ Finset.Icc 1 κ, (2 * Δ ^ 2) :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c _ => hinner c)
    _ = (Finset.Icc 1 κ ×ˢ Finset.Icc 1 κ).card * (2 * Δ ^ 2) := by simp
    _ = (κ * κ) * (2 * Δ ^ 2) := by simp [Finset.card_product, Nat.card_Icc]
    _ = 2 * κ ^ 2 * Δ ^ 2 := by ring

/-- Candidate set for `v_k = vStart(F̃)` when the first intersection hits a vertex in `V(F_j)`
(covers both `d_t = 0` and the `V(F_j)` cases of `d_t < 0`). -/
noncomputable def vtxHitCandidates [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (v : V) : Finset V :=
  ball3 G v ∪ (ball1 G v).biUnion (subcase2bFromVert G κ φ)

theorem card_vtxHitCandidates_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ Δ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) (φ : E → Option ℕ) (v : V) :
    (vtxHitCandidates G κ φ v).card ≤ (Δ ^ 3 + 1) + 2 * (Δ + 1) * κ ^ 2 * Δ ^ 2 := by
  unfold vtxHitCandidates
  have hbi : ((ball1 G v).biUnion (subcase2bFromVert G κ φ)).card ≤
      2 * (Δ + 1) * κ ^ 2 * Δ ^ 2 := by
    calc _ ≤ ∑ _w ∈ ball1 G v, (2 * κ ^ 2 * Δ ^ 2) :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun w _ => card_subcase2bFromVert_le hΔ φ w)
      _ = (ball1 G v).card * (2 * κ ^ 2 * Δ ^ 2) := by simp
      _ ≤ (Δ + 1) * (2 * κ ^ 2 * Δ ^ 2) := Nat.mul_le_mul_right _ (card_ball1_le hΔ v)
      _ = 2 * (Δ + 1) * κ ^ 2 * Δ ^ 2 := by ring
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (card_ball3_le hΔ v) hbi)

/-- Candidate set of vertices lying on `P_j.tail` given `v = Pivot(F_j)`. -/
noncomputable def pathVertsFromPivot [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ) (v : V) : Finset V :=
  (neighbors G v).biUnion fun y =>
    (Finset.Icc 1 κ ×ˢ Finset.Icc 1 κ).biUnion fun c =>
      pathVertsFrom G κ φ ℓ y c.1 c.2

theorem card_pathVertsFromPivot_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ Δ ℓ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) (φ : E → Option ℕ) (v : V) :
    (pathVertsFromPivot G κ φ ℓ v).card ≤ 2 * ℓ * Δ * κ ^ 2 := by
  unfold pathVertsFromPivot
  have hinner : ∀ y : V,
      ((Finset.Icc 1 κ ×ˢ Finset.Icc 1 κ).biUnion fun c =>
        pathVertsFrom G κ φ ℓ y c.1 c.2).card ≤ 2 * ℓ * κ ^ 2 := by
    intro y
    calc _ ≤ ∑ _c ∈ Finset.Icc 1 κ ×ˢ Finset.Icc 1 κ, (2 * ℓ) :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun c _ => card_pathVertsFrom_le G κ φ ℓ y c.1 c.2)
      _ = (κ * κ) * (2 * ℓ) := by simp [Finset.card_product, Nat.card_Icc]
      _ = 2 * ℓ * κ ^ 2 := by ring
  calc _ ≤ ∑ _y ∈ neighbors G v, (2 * ℓ * κ ^ 2) :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun y _ => hinner y)
    _ = (neighbors G v).card * (2 * ℓ * κ ^ 2) := by simp
    _ ≤ Δ * (2 * ℓ * κ ^ 2) := Nat.mul_le_mul_right _ (card_neighbors_le hΔ v)
    _ = 2 * ℓ * Δ * κ ^ 2 := by ring

/-- Candidate set for `v_k = vStart(F̃)` when the first intersection hits an internal edge of `P_j`
(used only when `d_t < 0`). -/
noncomputable def edgeHitCandidates [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ) (v : V) : Finset V :=
  (pathVertsFromPivot G κ φ ℓ v).biUnion (neighbors G) ∪
    (pathVertsFromPivot G κ φ ℓ v).biUnion (subcase2bFromVert G κ φ)

theorem card_edgeHitCandidates_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ Δ ℓ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) (φ : E → Option ℕ) (v : V) :
    (edgeHitCandidates G κ φ ℓ v).card ≤ 2 * ℓ * Δ ^ 2 * κ ^ 2 + 4 * ℓ * Δ ^ 3 * κ ^ 4 := by
  unfold edgeHitCandidates
  have hpv := card_pathVertsFromPivot_le (κ := κ) (ℓ := ℓ) hΔ φ v
  have h1 : ((pathVertsFromPivot G κ φ ℓ v).biUnion (neighbors G)).card ≤ 2 * ℓ * Δ ^ 2 * κ ^ 2 := by
    calc _ ≤ ∑ _w ∈ pathVertsFromPivot G κ φ ℓ v, Δ :=
            le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun w _ => card_neighbors_le hΔ w)
      _ = (pathVertsFromPivot G κ φ ℓ v).card * Δ := by simp
      _ ≤ (2 * ℓ * Δ * κ ^ 2) * Δ := Nat.mul_le_mul_right Δ hpv
      _ = 2 * ℓ * Δ ^ 2 * κ ^ 2 := by ring
  have h2 : ((pathVertsFromPivot G κ φ ℓ v).biUnion (subcase2bFromVert G κ φ)).card ≤
      4 * ℓ * Δ ^ 3 * κ ^ 4 := by
    calc _ ≤ ∑ _w ∈ pathVertsFromPivot G κ φ ℓ v, (2 * κ ^ 2 * Δ ^ 2) :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun w _ => card_subcase2bFromVert_le hΔ φ w)
      _ = (pathVertsFromPivot G κ φ ℓ v).card * (2 * κ ^ 2 * Δ ^ 2) := by simp
      _ ≤ (2 * ℓ * Δ * κ ^ 2) * (2 * κ ^ 2 * Δ ^ 2) := Nat.mul_le_mul_right _ hpv
      _ = 4 * ℓ * Δ ^ 3 * κ ^ 4 := by ring
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)

/-! ### Path-end vertex helper and the Claim of Lemma 6.3 -/

/-- The vertex `v_k = vEnd(P_k) = vStart(F̃)` at the end of the truncated path `P_k = st.candP.take ℓ'`. -/
def stepEndVert [DecidableEq V] (G : EdgeGraph V E) (st : MSVAState V E) (ℓ' : ℕ) : V :=
  let Pk := st.candP.take ℓ'
  let yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
  (walkVerts G yK Pk.tail).getD (ℓ' - 1) st.candPivot

/-- **Claim inside Lemma 6.3 of [BernshteynD23] (multigraph edge-picking form)**:
given `v_k = stepEndVert G st ℓ' = vEnd(P_k)`, the previous terminus `(f', u') = terminus G st`
and truncation length `ℓ'` lie in `claimCandidates G κ φ v_k`. -/
theorem claim_prev_mem_candidates [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hge : ¬ st.candP.length < 2 * ℓ) :
    ((terminus G st).1, (terminus G st).2, ℓ') ∈ claimCandidates G κ φ (stepEndVert G st ℓ') := by
  set k := st.steps.length
  have hc := hinv.hcand
  have hFk := hc.hF
  have hPlen : st.candP.length = 2 * ℓ := le_antisymm hc.hPlen (Nat.not_lt.mp hge)
  have hviz := hc.hInv3.resolve_left (by
    rintro ⟨_, hP1⟩; have := congrArg List.length hP1; simp at this; omega)
  obtain ⟨hαψ, hβψ, hViz, _, _⟩ := hviz
  obtain ⟨_, _, hαF, hβF, m, _, hm_le, hPeq⟩ := hViz
  have hm_eq : m = 2 * ℓ := by
    have := congrArg List.length hPeq
    rw [List.length_take, Nat.min_eq_left hm_le] at this; omega
  set ψk := shift φ (chainOfSteps e st.steps)
  have hψFk_prop : G.IsPartialColoring κ (shift ψk st.candF) := hc.hshF.shift_proper
  have hαIcc : st.candAlpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαψ).1
  have hβIcc : st.candBeta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
  have hαneβ : st.candAlpha ≠ st.candBeta := fun heq => hβψ (heq ▸ hαψ)
  set yk := fanVEnd G st.candPivot st.candF hFk
  set Qk := G.maxAltPath κ (shift ψk st.candF) st.candAlpha st.candBeta yk
  have hQk_len : 2 * ℓ - 1 ≤ Qk.length := by
    have h1 : (maxPathChain G κ (shift ψk st.candF) st.candAlpha st.candBeta
        (chainEnd st.candF hFk.1.nonempty) (hFk.2 _ (chainEnd_mem hFk.1.nonempty))).length =
        Qk.length + 1 := rfl
    omega
  set Pk := st.candP.take ℓ'
  have hPk_tail : Pk.tail = Qk.take (ℓ' - 1) := by
    have hPk_eq : Pk = (maxPathChain G κ (shift ψk st.candF) st.candAlpha st.candBeta
        (chainEnd st.candF hFk.1.nonempty) (hFk.2 _ (chainEnd_mem hFk.1.nonempty))).take ℓ' := by
      dsimp only [Pk]; rw [hPeq, List.take_take, Nat.min_eq_left (by omega)]
    rw [hPk_eq]; cases ℓ' with | zero => omega | succ n => rfl
  obtain ⟨hwk, hnodk, _⟩ := walkVerts_maxAltPath_spec hψFk_prop hαIcc hβIcc (Or.inr hβF)
  set vsk := walkVerts G yk Qk
  have hvsk_len : vsk.length = Qk.length + 1 := walkVerts_length G yk Qk
  set v_k := stepEndVert G st ℓ'
  have hvk_eq : v_k = vsk[ℓ' - 1]'(by omega) := by
    dsimp only [v_k, stepEndVert]
    rw [fanLeaves_getLastD_eq_fanVEnd hFk, hPk_tail, walkVerts_take,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
    simp only [Option.getD_some, List.getElem_take]; rfl
  set u_k := vsk[ℓ' - 2]'(by omega)
  set uv_k := Qk[ℓ' - 2]'(by omega)
  have hst_last := hwk.2 (ℓ' - 2) (by change ℓ' - 2 < Qk.length; omega)
  have hvk_mem_uv : v_k ∈ G.ends uv_k := by
    rw [hst_last.2, hvk_eq]
    have hidx : ℓ' - 2 + 1 = ℓ' - 1 := by omega
    simp only [hidx]; exact Sym2.mem_mk_right _ _
  have huv_inc : uv_k ∈ G.incident v_k := EdgeGraph.mem_incident.mpr ⟨hst_last.1, hvk_mem_uv⟩
  -- Apply Lemma 5.7 at index `k`.
  have h57 := lemma_5_7 hinv hℓ hℓ'1 hℓ'2 hge k (by simp [k])
  have hget_k : (st.steps ++ [StepRecord.mk st.candF st.candPivot Pk st.candP ℓ'
      st.candAlpha st.candBeta])[k]'(by simp [k]) =
      ⟨st.candF, st.candPivot, Pk, st.candP, ℓ', st.candAlpha, st.candBeta⟩ := by
    simp only [k, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  rw [show st.candP.take ℓ' = Pk from rfl, hget_k] at h57
  obtain ⟨hFk', hdeg_yk, hcol_Pkt⟩ := h57
  have hyk_eq : fanVEnd G st.candPivot st.candF hFk' = yk := rfl
  rw [hyk_eq] at hdeg_yk
  -- Show `Pk.tail` is a path from `yk` to `v_k`, so `Pk.tail.reverse` starts with `uv_k`.
  have hpath_Pkt : G.IsPathFrom yk v_k Pk.tail := by
    rw [hPk_tail]
    refine ⟨vsk.take ℓ', ?_, ?_, ?_, hnodk.sublist (List.take_sublist _ _)⟩
    · have ht := hwk.take (ℓ' - 1) (by dsimp only [Qk] at hQk_len; omega)
      have hidx : ℓ' - 1 + 1 = ℓ' := by omega
      rwa [hidx] at ht
    · have hne : vsk.take ℓ' ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at this; omega
      rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, List.getElem_take]
      have hhd := walkVerts_head? G yk Qk
      have hne' := walkVerts_ne_nil G yk Qk
      rw [List.head?_eq_some_head hne', List.head_eq_getElem_zero] at hhd
      exact hhd
    · have hne : vsk.take ℓ' ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at this; omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, List.getElem_take]
      have hidx : (vsk.take ℓ').length - 1 = ℓ' - 1 := by rw [List.length_take]; omega
      simp only [hidx, hvk_eq]
  have hpath_rev : G.IsPathFrom v_k yk Pk.tail.reverse := hpath_Pkt.reverse
  have hPkt_len : Pk.tail.length = ℓ' - 1 := by
    rw [hPk_tail, List.length_take, Nat.min_eq_left (by omega)]
  have hPkt_ne : Pk.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
  have huv_eq_last : Pk.tail.getLast hPkt_ne = uv_k := by
    rw [List.getLast_eq_getElem]
    simp only [hPk_tail, List.getElem_take]
    dsimp only [uv_k]
    congr 1
    rw [List.length_take, Nat.min_eq_left (by omega)]; omega
  have hrev_cons : ∃ rest, Pk.tail.reverse = uv_k :: rest := by
    have h1 := List.dropLast_append_getLast hPkt_ne
    refine ⟨Pk.tail.dropLast.reverse, ?_⟩
    conv_lhs => rw [← h1]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, huv_eq_last]
  obtain ⟨rest, hrev_eq⟩ := hrev_cons
  have huv_mem_Pkt : uv_k ∈ Pk.tail := huv_eq_last ▸ List.getLast_mem hPkt_ne
  have hcol_uv := hcol_Pkt uv_k huv_mem_Pkt
  obtain ⟨c₁, c₂, hc₁_eq, hc₂_Icc, hc₁_ne_c₂, hcol_rev, hdeg_c12⟩ :
      ∃ c₁ c₂, φ uv_k = some c₁ ∧ c₂ ∈ Finset.Icc 1 κ ∧ c₁ ≠ c₂ ∧
        (∀ e' ∈ uv_k :: rest, φ e' = some c₁ ∨ φ e' = some c₂) ∧
        bicolorDeg G φ c₁ c₂ yk = 1 := by
    rcases hcol_uv with hαc | hβc
    · refine ⟨st.candAlpha, st.candBeta, hαc, hβIcc, hαneβ, fun e' he' => ?_, hdeg_yk⟩
      exact hcol_Pkt e' (List.mem_reverse.mp (hrev_eq ▸ he'))
    · refine ⟨st.candBeta, st.candAlpha, hβc, hαIcc, hαneβ.symm, fun e' he' => ?_, ?_⟩
      · exact (hcol_Pkt e' (List.mem_reverse.mp (hrev_eq ▸ he'))).symm
      · rwa [bicolorDeg_symm]
  have htrace := traceAltStep_from_first_edge hφ hc₁_ne_c₂ (hrev_eq ▸ hpath_rev) hcol_rev hc₁_eq
    hdeg_c12 (hv_k := hvk_mem_uv)
  have hrev_len : (uv_k :: rest).length = ℓ' - 1 := by
    rw [← hrev_eq, List.length_reverse, hPkt_len]
  rw [hrev_len] at htrace
  -- Witness membership in `claimCandidates`.
  unfold claimCandidates
  rw [Finset.mem_biUnion]
  refine ⟨uv_k, huv_inc, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨c₂, hc₂_Icc, ?_⟩
  simp only [hvk_mem_uv, ↓reduceDIte, hc₁_eq, Option.getD_some, htrace]
  have hℓ'_eq : ℓ' - 1 + 1 = ℓ' := by omega
  rw [hℓ'_eq]
  unfold claimTailCandidates
  set e_end := chainEnd st.candF hFk.1.nonempty
  have hyk_mem_end : yk ∈ G.ends e_end := G.otherEnd_mem _
  have he_end_inc : e_end ∈ G.incident yk :=
    EdgeGraph.mem_incident.mpr ⟨hFk.1.edges_mem _ (chainEnd_mem _), hyk_mem_end⟩
  have hother_yk : G.otherEnd hyk_mem_end = st.candPivot := by
    refine G.otherEnd_eq_of_ends_eq hyk_mem_end ?_
    rw [(G.otherEnd_spec _).symm, Sym2.eq_swap]; rfl
  rw [Finset.mem_biUnion]
  refine ⟨e_end, he_end_inc, ?_⟩
  simp only [hyk_mem_end, ↓reduceDIte, hother_yk]
  obtain ⟨hteq, _, _, _, _⟩ := terminus_eq_of_inv hinv
  set f' := chainStart st.candF hFk.1.nonempty
  have hpiv_mem_f' : st.candPivot ∈ G.ends f' := hFk.2 _ (chainStart_mem _)
  have hf'_inc : f' ∈ G.incident st.candPivot :=
    EdgeGraph.mem_incident.mpr ⟨hFk.1.edges_mem _ (chainStart_mem _), hpiv_mem_f'⟩
  rw [Finset.mem_image]
  refine ⟨f', hf'_inc, ?_⟩
  simp only [hpiv_mem_f', ↓reduceDIte]
  rw [hteq]
  rfl

/-! ### Bicolor-degree telescoping across `steps'` (for Subcase 2b) -/

/-- Shifting `maxPathChain.take m` (`3 ≤ m < fullP.length`) leaves `bicolorDeg` for any
disjoint color pair `{ζ, η}` unchanged at `v = vs[m - 1]`. -/
private theorem bicolorDeg_shift_maxPathChain_take_disj_end [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {ψ : E → Option ℕ} (hψ : G.IsPartialColoring κ ψ)
    {α β ζ η : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    (hζ : ζ ∈ Finset.Icc 1 κ) (hη : η ∈ Finset.Icc 1 κ) (hζη : ζ ≠ η)
    (hζα : ζ ≠ α) (hζβ : ζ ≠ β) (hηα : η ≠ α) (hηβ : η ≠ β)
    {e : E} (he : e ∈ G.edges) (hnone : ψ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ ψ x)
    (hβy : β ∈ G.miss κ ψ (G.otherEnd hx))
    {m : ℕ} (hm3 : 3 ≤ m) (hm_lt : m < (maxPathChain G κ ψ α β e hx).length) :
    let Q := G.maxAltPath κ ψ α β (G.otherEnd hx)
    let vs := walkVerts G (G.otherEnd hx) Q
    let v := vs[m - 1]'(by rw [walkVerts_length]; simp [Q, maxPathChain] at hm_lt ⊢; omega)
    bicolorDeg G (shift ψ ((maxPathChain G κ ψ α β e hx).take m)) ζ η v =
      bicolorDeg G ψ ζ η v := by
  intro Q vs v
  have hsh := isShiftable_maxPathChain_take hψ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  obtain ⟨hw, hnodup, _⟩ := walkVerts_maxAltPath_spec hψ hα hβ (Or.inr hβy)
  have hlt1 : m - 1 < Q.length := by simp [Q, maxPathChain] at hm_lt ⊢; omega
  have hlt2 : m - 2 < Q.length := by omega
  have hvs_len : vs.length = Q.length + 1 := walkVerts_length G _ Q
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax := G.maxAltPath_spec hψ hα hβ (Or.inr hβy)
  have halt : EdgeGraph.AltColors ψ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hdecomp := shift_maxPathChain_take_eq hψ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  have hmax1 := isMaxAltPathFrom_take_update_none hψ hβ hmax hβy hw
    (walkVerts_head? G _ Q) hnodup (by omega) hlt2
  have hQ_m2 := hw.2 (m - 2) hlt2
  have hv_mem : v ∈ G.ends Q[m - 2] := by
    rw [hQ_m2.2]
    have heq : vs[m - 2 + 1]'(by omega) = v := by congr 1; omega
    rw [heq]; exact Sym2.mem_mk_right _ _
  have hv_not_e : v ∉ G.ends e := by
    intro hmem
    rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff] at hmem
    rcases hmem with hvx | hvy
    · have he_prev := hw.2 (m - 2) hlt2
      have he_curr := hw.2 (m - 1) hlt1
      have hx_prev : x ∈ G.ends Q[m - 2] := by
        rw [he_prev.2]
        have heq : vs[m - 2 + 1]'(by omega) = v := by congr 1; omega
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
      have h0 : vs[0]'(by omega) = G.otherEnd hx := by
        have hhd := walkVerts_head? G (G.otherEnd hx) Q
        have hne := walkVerts_ne_nil G (G.otherEnd hx) Q
        rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq] at hhd
        exact hhd
      have hfin := hinj (a₁ := ⟨m - 1, by rw [walkVerts_length]; dsimp only [Q] at hlt1; omega⟩)
        (a₂ := ⟨0, by rw [walkVerts_length]; omega⟩) (hvy.trans h0.symm)
      have := congrArg Fin.val hfin; dsimp at this; omega
  have hvy : v ≠ G.otherEnd hx := fun h => hv_not_e (by rw [h]; exact G.otherEnd_mem hx)
  have hvu : v ≠ vs[m - 2]'(by omega) := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin := hinj (a₁ := ⟨m - 1, by rw [walkVerts_length]; dsimp only [Q] at hlt1; omega⟩)
      (a₂ := ⟨m - 2, by rw [walkVerts_length]; dsimp only [Q] at hlt2; omega⟩) heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  set c_last := if (m - 2) % 2 = 0 then α else β
  have hmiss_v : G.miss κ (shift ψ ((maxPathChain G κ ψ α β e hx).take m)) v =
      insert c_last (G.miss κ ψ v) := by
    rw [hdecomp, EdgeGraph.miss_update_of_not_mem hv_not_e,
      hmax1.miss_flipPath_of_ne hvy hvu,
      miss_update_none_of_mem hψ hQ_m2.1 (halt (m - 2) hlt2) hv_mem]
  have hζ_ne_cl : ζ ≠ c_last := by dsimp only [c_last]; split_ifs <;> assumption
  have hη_ne_cl : η ≠ c_last := by dsimp only [c_last]; split_ifs <;> assumption
  have hζ_iff : ζ ∈ G.miss κ (shift ψ ((maxPathChain G κ ψ α β e hx).take m)) v ↔
      ζ ∈ G.miss κ ψ v := by rw [hmiss_v, Finset.mem_insert]; simp [hζ_ne_cl]
  have hη_iff : η ∈ G.miss κ (shift ψ ((maxPathChain G κ ψ α β e hx).take m)) v ↔
      η ∈ G.miss κ ψ v := by rw [hmiss_v, Finset.mem_insert]; simp [hη_ne_cl]
  simp only [bicolorDeg_eq_count_not_miss hsh.shift_proper hζ hη hζη,
    bicolorDeg_eq_count_not_miss hψ hζ hη hζη, hζ_iff, hη_iff]

/-- Telescoping `bicolorDeg` for a vertex `y` that avoids all fans `V(F_0), …, V(F_k)`:
`bicolorDeg G (shift φ (chainOfSteps e steps')) ζ η y = bicolorDeg G φ ζ η y`, provided
that if `y = vEnd(P_k)` then `{ζ, η}` is disjoint from `{α_k, β_k}`. -/
theorem bicolorDeg_tele_steps' [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {e : E} {x : V} {ℓ ℓ' : ℕ}
    {st : MSVAState V E} (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) (hge : ¬ st.candP.length < 2 * ℓ)
    {ζ η : ℕ} (hζ : ζ ∈ Finset.Icc 1 κ) (hη : η ∈ Finset.Icc 1 κ) (hζη : ζ ≠ η)
    {y : V}
    (hy_not_fans : ∀ (r : ℕ) (hr : r < (st.steps ++ [StepRecord.mk st.candF st.candPivot
      (st.candP.take ℓ') st.candP ℓ' st.candAlpha st.candBeta]).length),
      y ∉ chainVerts G (st.steps ++ [StepRecord.mk st.candF st.candPivot
        (st.candP.take ℓ') st.candP ℓ' st.candAlpha st.candBeta])[r].fan)
    (hy_ne_uk : y ≠ (walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot)
      (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot)
    (hy_vk_disj : y = stepEndVert G st ℓ' →
      ζ ≠ st.candAlpha ∧ ζ ≠ st.candBeta ∧ η ≠ st.candAlpha ∧ η ≠ st.candBeta) :
    let recK : StepRecord V E :=
      ⟨st.candF, st.candPivot, st.candP.take ℓ', st.candP, ℓ', st.candAlpha, st.candBeta⟩
    let steps' := st.steps ++ [recK]
    bicolorDeg G (shift φ (chainOfSteps e steps')) ζ η y = bicolorDeg G φ ζ η y := by
  intro recK steps'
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
      dsimp only; rw [hget, htake]; exact ⟨hc_k, hPlen_k, hℓ'1, hℓ'2, rfl⟩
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
    obtain ⟨hc, _, _, _, hpeq⟩ := hstep_inv i hi
    have hne := hsteps'_neP _ (List.getElem_mem hi)
    rw [chainStart_eq_getElem_zero hne]
    have h0 : steps'[i].path[0]'(List.length_pos_iff.mpr hne) =
        steps'[i].fullPath[0]'(List.length_pos_iff.mpr hc.hPne) := by simp only [hpeq, List.getElem_take]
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
  have htele : ∀ r (hr : r ≤ steps'.length),
      bicolorDeg G (shift φ (chainOfSteps e (steps'.take r))) ζ η y = bicolorDeg G φ ζ η y := by
    intro r hr
    induction r with
    | zero =>
      have hshift_e : shift φ [e] = φ := by
        funext e'
        have hstart_none : φ e = none := by
          have hc0 := (hstep_inv 0 (by omega)).1.hshC
          have h0 : chainOfSteps e (steps'.take 0) = [e] := rfl
          rw [h0] at hc0; exact hc0.2.1
        by_cases h : e' = e
        · subst h; simp [shift, hstart_none]
        · simp [shift, Function.update_of_ne h]
      simp [chainOfSteps, hshift_e]
    | succ i ih =>
      have hi_lt : i < steps'.length := by omega
      rw [← ih (by omega)]
      obtain ⟨hci, hflen_i, htr1_i, htr2_i, hpeq_i⟩ := hstep_inv i hi_lt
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
      let fullPi := maxPathChain G κ (shift ψi sri.fan) sri.alpha sri.beta
        (chainEnd sri.fan hFi.1.nonempty) (hFi.2 _ (chainEnd_mem hFi.1.nonempty))
      have hfullPi_ge : 2 * ℓ ≤ fullPi.length := hmi_eq ▸ hmi_le
      have htr_le : sri.truncLen ≤ fullPi.length := le_trans (le_of_lt htr2_i) hfullPi_ge
      have htr_lt : sri.truncLen < fullPi.length := lt_of_lt_of_le htr2_i hfullPi_ge
      have hPi_take : sri.path = fullPi.take sri.truncLen := by
        rw [hpeq_i, hPi_full_eq, List.take_take, Nat.min_eq_left (by omega)]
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
      have hy_not_Fi : y ∉ chainVerts G sri.fan := hy_not_fans i hi_lt
      have hdeg_Fi : bicolorDeg G (shift ψi sri.fan) ζ η y = bicolorDeg G ψi ζ η y := by
        rw [bicolorDeg_eq_count_not_miss hψFi_prop hζ hη hζη,
          bicolorDeg_eq_count_not_miss hψi_prop hζ hη hζη,
          miss_shift_of_not_mem hy_not_Fi]
      rw [hψi1_eq, ← hdeg_Fi]
      set yi := fanVEnd G sri.pivot sri.fan hFi
      set Qi := G.maxAltPath κ (shift ψi sri.fan) sri.alpha sri.beta yi
      set vsi := walkVerts G yi Qi
      obtain ⟨hwi, hnodi, _⟩ := walkVerts_maxAltPath_spec hψFi_prop hαiIcc hβiIcc (Or.inr hβFi)
      have hQi_len : 2 * ℓ - 1 ≤ Qi.length := by
        have : fullPi.length = Qi.length + 1 := rfl; omega
      have hvsi_len : vsi.length = Qi.length + 1 := walkVerts_length G yi Qi
      set ui := vsi[sri.truncLen - 2]'(by omega)
      set vi := vsi[sri.truncLen - 1]'(by omega)
      have hy_ne_piv : y ≠ sri.pivot := fun heq => hy_not_Fi (heq ▸ pivot_mem_chainVerts hFi)
      have hy_ne_yi : y ≠ yi := fun heq => hy_not_Fi (heq ▸ fanVEnd_mem_chainVerts hFi)
      by_cases hik : i < k
      · have hi1_lt : i + 1 < steps'.length := by omega
        have hnext_inv := (hstep_inv (i + 1) hi1_lt).1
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
          simp only [Option.getD_some, List.getElem_take]; rfl
        have hstep_ui := hwi.2 (sri.truncLen - 2) (by change sri.truncLen - 2 < Qi.length; omega)
        have hstart_i1 : chainStart steps'[i + 1].fan hFi1.1.nonempty =
            Qi[sri.truncLen - 2]'(by omega) := by
          have h1 := hsteps'_linkF (i + 1) hi1_lt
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
          have hstep_eq : vsi[sri.truncLen - 2 + 1]'(by omega) = vi := by congr 1; omega
          rw [hstep_eq] at hs
          rcases hs with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · have hdiag : (G.ends (Qi[sri.truncLen - 2]'(by omega))).IsDiag := by
              rw [hstep_ui.2, hstep_eq]
              change s(ui, vi).IsDiag
              rw [← h1]; simp
            exact (G.loopless _ hstep_ui.1 hdiag).elim
        have hy_ne_ui : y ≠ ui := fun heq =>
          hy_not_fans (i + 1) hi1_lt (by rw [heq, ← hui_eq]; exact pivot_mem_chainVerts hFi1)
        have hy_ne_vi : y ≠ vi := fun heq =>
          hy_not_fans (i + 1) hi1_lt (by
            rw [heq, ← hvi_eq]
            exact mem_chainVerts.mpr ⟨chainStart steps'[i + 1].fan hFi1.1.nonempty,
              chainStart_mem hFi1.1.nonempty, G.otherEnd_mem _⟩)
        have hmiss_eq := miss_shift_maxPathChain_take_of_ne hψFi_prop hαiIcc hβiIcc
          hend_i_mem hend_i_none (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi
          (m := sri.truncLen) (by omega) htr_le hwi (walkVerts_head? G yi Qi) hnodi
          hy_ne_piv hy_ne_yi hy_ne_ui hy_ne_vi
        have hsh_i := isShiftable_maxPathChain_take hψFi_prop hαiIcc hβiIcc hend_i_mem hend_i_none
          (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi (by omega) htr_le
        rw [bicolorDeg_eq_count_not_miss hsh_i.shift_proper hζ hη hζη,
          bicolorDeg_eq_count_not_miss hψFi_prop hζ hη hζη, hmiss_eq]
      · have hik_eq : i = k := by omega
        have hsri_eq : sri = recK := by
          dsimp only [sri]; simp only [hik_eq, steps', k, List.getElem_append_right le_rfl,
            Nat.sub_self, List.getElem_singleton]
        have hPit : sri.path.tail = Qi.take (sri.truncLen - 1) := by
          rw [hPi_take]; cases h : sri.truncLen with | zero => omega | succ n => rfl
        have hgl_yi : (fanLeaves G sri.pivot sri.fan).getLastD sri.pivot = yi :=
          fanLeaves_getLastD_eq_fanVEnd hFi
        have hui_eq : ui = (walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot)
            (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot := by
          have h1 : (walkVerts G yi sri.path.tail).getD (sri.truncLen - 2) sri.pivot = ui := by
            rw [hPit, walkVerts_take, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
            simp only [Option.getD_some, List.getElem_take]; rfl
          rw [← h1, ← hgl_yi]
          simp only [hsri_eq, recK]
        have hvi_eq : vi = stepEndVert G st ℓ' := by
          have h1 : (walkVerts G yi sri.path.tail).getD (sri.truncLen - 1) sri.pivot = vi := by
            rw [hPit, walkVerts_take, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
            simp only [Option.getD_some, List.getElem_take]; rfl
          rw [← h1, ← hgl_yi]
          simp only [hsri_eq, recK, stepEndVert]
        have hy_ne_ui : y ≠ ui := hui_eq.symm ▸ hy_ne_uk
        by_cases hy_vi : y = vi
        · have ⟨hζα, hζβ, hηα, hηβ⟩ := hy_vk_disj (hy_vi.trans hvi_eq)
          have hα_eq : sri.alpha = st.candAlpha := by rw [hsri_eq]
          have hβ_eq : sri.beta = st.candBeta := by rw [hsri_eq]
          rw [hy_vi]
          exact bicolorDeg_shift_maxPathChain_take_disj_end hψFi_prop hαiIcc hβiIcc hζ hη hζη
            (hα_eq ▸ hζα) (hβ_eq ▸ hζβ) (hα_eq ▸ hηα) (hβ_eq ▸ hηβ)
            hend_i_mem hend_i_none (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi
            (by omega) htr_lt
        · have hmiss_eq := miss_shift_maxPathChain_take_of_ne hψFi_prop hαiIcc hβiIcc
            hend_i_mem hend_i_none (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi
            (m := sri.truncLen) (by omega) htr_le hwi (walkVerts_head? G yi Qi) hnodi
            hy_ne_piv hy_ne_yi hy_ne_ui hy_vi
          have hsh_i := isShiftable_maxPathChain_take hψFi_prop hαiIcc hβiIcc hend_i_mem hend_i_none
            (hFi.2 _ (chainEnd_mem hFi.1.nonempty)) hαFi hβFi (by omega) htr_le
          rw [bicolorDeg_eq_count_not_miss hsh_i.shift_proper hζ hη hζη,
            bicolorDeg_eq_count_not_miss hψFi_prop hζ hη hζη, hmiss_eq]
  have hfinal := htele steps'.length le_rfl
  simpa [List.take_length] using hfinal

end Vizing.MSVA
