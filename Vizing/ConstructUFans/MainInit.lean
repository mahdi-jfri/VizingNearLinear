module

public import Vizing.ConstructUFans.Prune

/-!
# Initial u-edge collection (Lemma 7.14) and Claim 7.17 potential function

This file formalizes the first part of Section 7.3 (`build-ufans.tex`, lines 312–324) from
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `initUEdgesOn`, `initUEdgesFrom`, and `initUEdges`: Lean models of Lemma 7.14, turning a given
  subset `U_in ⊆ G.uncolored χ` of `λ` uncolored edges (or all uncolored edges of `χ`) into a
  separable collection `U` of `λ` u-edges in `≤ 4 · m` steps.
* **`lemma_7_14_subset`** and **`lemma_7_14`** (Lemma 7.14, `lem:create u-edges`): prove
  separability, `uFans U = ∅`, `|(uEdges U)| = λ`, `∀ e ∈ uEdges U, e.color ∈ [κ]`, and
  `steps ≤ 4 · m`.
* `constructPotential`: the potential `3(Ψ_f + 2 Ψ_c) + Ψ_e` of Claim 7.17 and its monotonicity
  lemma `constructPotential_mono`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Lemma 7.14: Constructing the initial separable collection of `λ` u-edges -/

/-- One scan step of Lemma 7.14: if edge `e` is uncolored under `χ`, orient it as `(u, v)`,
query `α := Missing-Color_U(u)` (1 step), and insert u-edge `(u, v, α)` into `U` (1 step). -/
noncomputable def initUEdgesStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ)
    (st : Finset (UComponent V E) × ℕ) (e : E) : Finset (UComponent V E) × ℕ :=
  if χ e = none then
    let endsPair := (G.ends e).out
    let u := endsPair.1
    let v := endsPair.2
    let α := mc χ st.1 u
    (insert (.edge ⟨u, v, e, α⟩) st.1, st.2 + 3)
  else
    (st.1, st.2 + 1)

/-- **Lemma 7.14 model** on an explicit edge list `es`: initializes `U = ∅` (`G.edges.card` steps
for `Initialize(G, χ)`) and scans `es` via `initUEdgesStep`. -/
noncomputable def initUEdgesOn [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ) (es : List E) :
    Finset (UComponent V E) × ℕ :=
  es.foldl (initUEdgesStep G mc χ) (∅, G.edges.card)

/-- **Lemma 7.14 model (`initUEdgesFrom`)** for a given subset `U_in` of uncolored edges:
initializes `U = ∅` (`|E(G)|` steps) and scans `U_in.toList`, returning `(U, steps)`. -/
noncomputable def initUEdgesFrom [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ) (U_in : Finset E) :
    Finset (UComponent V E) × ℕ :=
  initUEdgesOn G mc χ U_in.toList

/-- **Lemma 7.14 model (`initUEdges`)**: scans `G.edges.toList` and returns `(U, steps)`. -/
noncomputable def initUEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ) : Finset (UComponent V E) × ℕ :=
  initUEdgesOn G mc χ G.edges.toList

/-- Loop invariant for `initUEdgesStep` after scanning `processed ⊆ G.edges`. -/
private structure InitInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (processed : List E) (st : Finset (UComponent V E) × ℕ) : Prop where
  sep : G.IsSeparable κ χ st.1
  noFans : uFans st.1 = ∅
  edges_eq : (uEdges st.1).image UEdge.edge = processed.toFinset.filter (fun e => χ e = none)
  card_eq : (uEdges st.1).card = (processed.toFinset.filter (fun e => χ e = none)).card
  steps_le : st.2 ≤ G.edges.card + 3 * processed.length

private theorem initUEdgesStep_inv [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {processed : List E} {st : Finset (UComponent V E) × ℕ} {e : E}
    (hinv : InitInv G κ χ processed st) (heG : e ∈ G.edges) (he_not : e ∉ processed) :
    InitInv G κ χ (processed ++ [e]) (initUEdgesStep G mc χ st e) := by
  dsimp only [initUEdgesStep]
  by_cases hnone : χ e = none
  · rw [ite_eq_left_iff.mpr fun h => absurd hnone h]
    set u := (G.ends e).out.1
    set v := (G.ends e).out.2
    set α := mc χ st.1 u
    set eu : UEdge V E := ⟨u, v, e, α⟩
    have hends : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
    have hα_spec := Finset.mem_sdiff.mp (hmc χ st.1 u hχ hinv.sep)
    have heu_valid : G.IsUEdge κ χ eu := ⟨heG, hends, hnone, hα_spec.1⟩
    have he_not_used : ∀ g ∈ st.1, e ∉ g.edges := by
      intro g hg hmem
      cases g with
      | fan f =>
        have hf : f ∈ uFans st.1 := mem_uFans.mpr hg
        rw [hinv.noFans] at hf; simp at hf
      | edge e' =>
        simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at hmem
        have he'_in : e' ∈ uEdges st.1 := mem_uEdges.mpr hg
        have he_img : e ∈ (uEdges st.1).image UEdge.edge :=
          Finset.mem_image.mpr ⟨e', he'_in, hmem.symm⟩
        rw [hinv.edges_eq, Finset.mem_filter, List.mem_toFinset] at he_img
        exact he_not he_img.1
    have hsep' : G.IsSeparable κ χ (insert (.edge eu) st.1) := by
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rw [Finset.mem_insert] at hg
        rcases hg with rfl | hg
        · exact heu_valid
        · exact hinv.sep.1 g hg
      · intro g₁ hg₁ g₂ hg₂ hne
        rw [Finset.mem_insert] at hg₁ hg₂
        rcases hg₁ with rfl | hg₁ <;> rcases hg₂ with rfl | hg₂
        · exact absurd rfl hne
        · rw [Finset.disjoint_left]
          intro e' he'; simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
          subst he'; exact he_not_used g₂ hg₂
        · rw [Finset.disjoint_right]
          intro e' he'; simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
          subst he'; exact he_not_used g₁ hg₁
        · exact hinv.sep.2.1 g₁ hg₁ g₂ hg₂ hne
      · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
        rw [Finset.mem_insert] at hg₁ hg₂
        rcases hg₁ with rfl | hg₁ <;> rcases hg₂ with rfl | hg₂
        · rfl
        · simp only [UComponent.colorAt, UEdge.colorAt, eu] at hc₁
          split_ifs at hc₁ with hx
          · subst hx; simp only [Option.some.injEq] at hc₁; subst hc₁
            exact absurd (mem_assignedColors.mpr ⟨g₂, hg₂, hc₂⟩) hα_spec.2
        · simp only [UComponent.colorAt, UEdge.colorAt, eu] at hc₂
          split_ifs at hc₂ with hx
          · subst hx; simp only [Option.some.injEq] at hc₂; subst hc₂
            exact absurd (mem_assignedColors.mpr ⟨g₁, hg₁, hc₁⟩) hα_spec.2
        · exact hinv.sep.2.2 x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    have heu_not : eu ∉ uEdges st.1 := fun h =>
      he_not_used (.edge eu) (mem_uEdges.mp h) (by simp [UComponent.edges, UEdge.edges, eu])
    have he_not_filt : e ∉ processed.toFinset.filter (fun e' => χ e' = none) := by
      simp [he_not]
    have hfilt_eq : (processed ++ [e]).toFinset.filter (fun e' => χ e' = none) =
        insert e (processed.toFinset.filter (fun e' => χ e' = none)) := by
      ext e'
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton,
        Finset.mem_insert]
      constructor
      · rintro ⟨h1 | rfl, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inr rfl, hnone⟩
        · exact ⟨Or.inl h1, h2⟩
    refine ⟨hsep', by rw [uFans_insert_edge, hinv.noFans], ?_, ?_, ?_⟩
    · rw [uEdges_insert_edge, Finset.image_insert, hinv.edges_eq, hfilt_eq]
    · rw [uEdges_insert_edge, Finset.card_insert_of_notMem heu_not, hinv.card_eq,
        hfilt_eq, Finset.card_insert_of_notMem he_not_filt]
    · have hst := hinv.steps_le
      simp only [List.length_append, List.length_singleton, Nat.mul_succ]
      omega
  · rw [ite_eq_right_iff.mpr fun h => absurd h hnone]
    have hfilt_eq : (processed ++ [e]).toFinset.filter (fun e' => χ e' = none) =
        processed.toFinset.filter (fun e' => χ e' = none) := by
      ext e'
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1 | rfl, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2 hnone
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2⟩
    refine ⟨hinv.sep, hinv.noFans, by rw [hfilt_eq]; exact hinv.edges_eq,
      by rw [hfilt_eq]; exact hinv.card_eq, ?_⟩
    have hst := hinv.steps_le
    simp only [List.length_append, List.length_singleton, Nat.mul_succ]
    omega

private theorem initUEdges_foldl_inv [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) :
    ∀ (rem processed : List E) (st : Finset (UComponent V E) × ℕ),
      InitInv G κ χ processed st →
      (processed ++ rem).Nodup →
      (∀ e ∈ rem, e ∈ G.edges) →
      InitInv G κ χ (processed ++ rem) (rem.foldl (initUEdgesStep G mc χ) st) := by
  intro rem
  induction rem with
  | nil => intro processed st hinv _ _; simpa using hinv
  | cons e tl ih =>
    intro processed st hinv hnodup hmem
    have he_not : e ∉ processed := fun h =>
      (List.nodup_append.mp hnodup).2.2 e h e (List.mem_cons_self ..) rfl
    have hstep := initUEdgesStep_inv hmc hχ hinv (hmem e (List.mem_cons_self ..)) he_not
    have hnodup' : ((processed ++ [e]) ++ tl).Nodup := by simpa [List.append_assoc] using hnodup
    have hres := ih (processed ++ [e]) (initUEdgesStep G mc χ st e) hstep hnodup'
      (fun e' he' => hmem e' (List.mem_cons_of_mem _ he'))
    simpa [List.foldl_cons, List.append_assoc] using hres

/-- **Lemma 7.14** (subset form, Section 7.3, `lem:create u-edges`):
Given a graph `G`, a partial `κ`-edge coloring `χ`, a set `U_in ⊆ G.uncolored χ` of `λ` uncolored
edges, and a `Missing-Color_U` oracle `mc` (which exists whenever `∀ x, G.deg x + 1 ≤ κ` by
Claim 5.5), `initUEdgesFrom` constructs a separable collection `U` of `λ` u-edges (and `0` u-fans)
in at most `4 · m` model steps (`O(m)` time). -/
theorem lemma_7_14_subset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ) :
    let res := G.initUEdgesFrom mc χ U_in
    G.IsSeparable κ χ res.1 ∧
    uFans res.1 = ∅ ∧
    (uEdges res.1).card = U_in.card ∧
    (∀ e ∈ uEdges res.1, e.color ∈ Finset.Icc 1 κ) ∧
    res.2 ≤ 4 * G.edges.card := by
  have hinit : InitInv G κ χ [] (∅, G.edges.card) :=
    ⟨IsSeparable.empty G κ χ, uFans_empty, by simp, by simp, by simp⟩
  have hmemG : ∀ e ∈ U_in.toList, e ∈ G.edges := fun e he =>
    (mem_uncolored.mp (hU_in (Finset.mem_toList.mp he))).1
  have hfinal := initUEdges_foldl_inv hmc hχ U_in.toList [] (∅, G.edges.card) hinit
    (by simpa using Finset.nodup_toList U_in) hmemG
  simp only [List.nil_append] at hfinal
  have hfilt : U_in.toList.toFinset.filter (fun e => χ e = none) = U_in := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_toList]
    exact ⟨fun h => h.1, fun h => ⟨h, (mem_uncolored.mp (hU_in h)).2⟩⟩
  have hlen : U_in.toList.length = U_in.card := Finset.length_toList U_in
  have hle_m : U_in.card ≤ G.edges.card :=
    le_trans (Finset.card_le_card hU_in) (Finset.card_le_card (Finset.filter_subset _ _))
  dsimp only [initUEdgesFrom, initUEdgesOn]
  refine ⟨hfinal.sep, hfinal.noFans, ?_, ?_, ?_⟩
  · have h := hfinal.card_eq
    rw [hfilt] at h; exact h
  · intro e he
    have hval : G.IsUEdge κ χ e := hfinal.sep.1 (.edge e) (mem_uEdges.mp he)
    exact Finset.mem_Icc.mpr (mem_miss.mp hval.2.2.2).1
  · have h := hfinal.steps_le
    rw [hlen] at h; omega

/-- **Lemma 7.14** (Section 7.3, `lem:create u-edges`):
Given a graph `G`, a partial `κ`-edge coloring `χ` with `λ = |uncolored(χ)|` uncolored edges,
and a `Missing-Color_U` oracle `mc` (which exists whenever `∀ x, G.deg x + 1 ≤ κ` by Claim 5.5),
`initUEdges` constructs a separable collection `U` of `λ` u-edges (and `0` u-fans) in at most
`4 · m` model steps (`O(m)` time). -/
theorem lemma_7_14 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) :
    let res := G.initUEdges mc χ
    G.IsSeparable κ χ res.1 ∧
    uFans res.1 = ∅ ∧
    (uEdges res.1).card = (G.uncolored χ).card ∧
    (∀ e ∈ uEdges res.1, e.color ∈ Finset.Icc 1 κ) ∧
    res.2 ≤ 4 * G.edges.card := by
  have hinit : InitInv G κ χ [] (∅, G.edges.card) :=
    ⟨IsSeparable.empty G κ χ, uFans_empty, by simp, by simp, by simp⟩
  have hfinal := initUEdges_foldl_inv hmc hχ G.edges.toList [] (∅, G.edges.card) hinit
    (by simpa using Finset.nodup_toList G.edges) (fun e he => Finset.mem_toList.mp he)
  simp only [List.nil_append] at hfinal
  have hto : G.edges.toList.toFinset = G.edges := by ext e; simp
  have hlen : G.edges.toList.length = G.edges.card := Finset.length_toList G.edges
  dsimp only [initUEdges, initUEdgesOn]
  refine ⟨hfinal.sep, hfinal.noFans, ?_, ?_, ?_⟩
  · have h := hfinal.card_eq
    rw [hto] at h; exact h
  · intro e he
    have hval : G.IsUEdge κ χ e := hfinal.sep.1 (.edge e) (mem_uEdges.mp he)
    exact Finset.mem_Icc.mpr (mem_miss.mp hval.2.2.2).1
  · have h := hfinal.steps_le
    rw [hlen] at h; omega

/-! ### Potential function of Claim 7.17 -/

/-- The potential `3(Ψ_f + 2 Ψ_c) + Ψ_e` of Section 7.3 (Claim 7.17), measuring progress from an
initial coloring `χ₀` to a current state `(χ, U)`. -/
def constructPotential [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (χ₀ χ : E → Option ℕ) (U : Finset (UComponent V E)) : ℕ :=
  3 * ((uFans U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ).card)) + (uEdges U).card

/-- Chaining a local potential inequality across states with non-increasing `|uncolored|`. -/
theorem constructPotential_mono [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {χ₀ χ₁ χ₂ : E → Option ℕ} {U₁ U₂ : Finset (UComponent V E)}
    (h1 : (G.uncolored χ₁).card ≤ (G.uncolored χ₀).card)
    (h2 : (G.uncolored χ₂).card ≤ (G.uncolored χ₁).card)
    (hstep : 3 * (uFans U₁).card + (uEdges U₁).card ≤
      3 * ((uFans U₂).card + 2 * ((G.uncolored χ₁).card - (G.uncolored χ₂).card)) +
        (uEdges U₂).card) :
    G.constructPotential χ₀ χ₁ U₁ ≤ G.constructPotential χ₀ χ₂ U₂ := by
  unfold constructPotential
  omega

end EdgeGraph

end Vizing
