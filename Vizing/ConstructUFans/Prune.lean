module

public import Vizing.ConstructUFans.PruneCases

/-!
# Analysis of `Prune-Vizing-Fans`: Lemmas 7.1, 7.2, 7.3, and 7.4 (Section 7.1)

This file concludes the analysis of `Prune-Vizing-Fans` (`build-ufans.tex`, lines 59–109) from
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `pruneStep_spec`: one step preserves `PruneInv` and satisfies `PruneStepEffect`.
* **`lemma_7_1`** (Lemma 7.1, `lem:good Vfans`): `pruneVizingFans` returns a set `ℱ` of
  vertex-disjoint `U`-avoiding Vizing fans for all remaining u-edges in `E_α(U)`.
* **`lemma_7_2`** (Lemma 7.2): `pruneVizingFans` maintains the invariant that `U` is separable.
* **`lemma_7_3`** (Lemma 7.3, `lem:potential prune`): each time `pruneStep` modifies `χ`, it
  removes at most `2` (in fact exactly `2`) u-edges from `E_α(U)` and either (1) extends `χ` to
  one more edge, or (2) adds a u-fan to `U`.
* **`lemma_7_4`** (Lemma 7.4, `lem:prune`): `pruneVizingFans` runs in `≤ 18 · Δ · λ_α` steps
  (`O(Δ λ_α)` time).
* `pruneVizingFans_spec`: combined specification used in Section 7.3 (Algorithm 4 and Lemma 6.2).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Main step theorem and Lemma 7.3 -/

/-- One step of `Prune-Vizing-Fans` preserves `PruneInv` and satisfies `PruneStepEffect`. -/
theorem pruneStep_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : PruneState V E} {e_i : UEdge V E}
    (hinv : PruneInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup) (hcol_i : e_i.color = α) :
    PruneInv G κ α χ₀ U₀ (processed ++ [e_i]) rem (pruneStep G κ mc st e_i) ∧
    PruneStepEffect G α st (pruneStep G κ mc st e_i) := by
  subst hcol_i
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_i_valid : G.IsUEdge κ st.χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  have hΔ : 1 ≤ G.maxDeg := by
    have hinc : e_i.edge ∈ G.incident e_i.center :=
      mem_incident.mpr ⟨he_i_valid.1, by rw [he_i_valid.2.1]; exact Sym2.mem_mk_left _ _⟩
    exact le_trans (Finset.one_le_card.mpr ⟨_, hinc⟩) (G.deg_le_maxDeg e_i.center)
  have hfan := uAvoidingVizingFan_spec hsimp hinv.sep he_i_U
    (fun x => hmc st.χ st.U x hinv.isPartial hinv.sep)
  set fanRes := G.uAvoidingVizingFan κ st.χ (mc st.χ st.U) e_i
  set F_i := fanRes.1
  set fanSteps := fanRes.2
  have hfanSteps : fanSteps ≤ 3 * G.maxDeg :=
    le_trans hfan.2.2 (Nat.mul_le_mul_left 3 (G.deg_le_maxDeg e_i.center))
  dsimp only [pruneStep]
  change PruneInv G κ e_i.color χ₀ U₀ (processed ++ [e_i]) rem _ ∧ PruneStepEffect G e_i.color st _
  cases hfind : st.fans.find? (fun p => decide (e_i.center ∈ p.2.vertices)) with
  | some hit =>
    rcases hit with ⟨e_j, F_j⟩
    have hmem_j : (e_j, F_j) ∈ st.fans := List.mem_of_find?_eq_some hfind
    have hu_in : e_i.center ∈ F_j.vertices := by simpa using List.find?_some hfind
    obtain ⟨hq, hres⟩ := pruneStep_case1 hinv hnodup rfl hfanSteps hmem_j hu_in
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact hres
  | none =>
    have hu_not : ∀ q ∈ st.fans, e_i.center ∉ q.2.vertices := fun q hq => by
      simpa using List.find?_eq_none.mp hfind q hq
    cases hleaf : firstLeafHit st.fans F_i with
    | none =>
      dsimp only
      -- Disjoint case: add `(e_i, F_i)` to `st.fans`.
      have hleaf_disj := firstLeafHit_eq_none hleaf
      have hF_i_disj : ∀ q ∈ st.fans, F_i.VertexDisjoint q.2 := by
        intro q hq x hx
        rw [VizingFan.vertices, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [hfan.2.1.1]; exact hu_not q hq
        · rw [VizingFan.leafVertices, List.mem_map] at hx
          obtain ⟨l, hl, rfl⟩ := hx
          exact hleaf_disj l hl q hq
      have he_i_not_proc : e_i ∉ processed := fun h =>
        (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
      have hlen_Fi : F_i.leaves.length ≤ G.maxDeg := hfan.1.1.length_le_maxDeg
      refine ⟨⟨hinv.isPartial, hinv.sep,
        fun e he => hinv.rem_mem e (List.mem_cons_of_mem _ he),
        hinv.uEdges_sub, ?_, ?_, ?_, ?_,
        hinv.uncol_le, hinv.colorCount_le, hinv.pot_le, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hinv.fans_nodup⟩
        rw [List.mem_map] at hmem
        obtain ⟨q, hq, hq_eq⟩ := hmem
        have hqp := (hinv.fans_valid q hq).2.2.2
        rw [hq_eq] at hqp
        exact he_i_not_proc hqp
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨hfan.1, hfan.2.1, mem_uEdgesOfColor.mpr ⟨he_i_U, rfl⟩,
            List.mem_append_right _ (List.mem_singleton_self _)⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hinv.fans_valid q hq
          exact ⟨h1, h2, h3, List.mem_append_left _ h4⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        rw [List.mem_cons] at hp₁ hp₂
        rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
        · exact absurd rfl hne
        · exact hF_i_disj p₂ hp₂
        · exact (hF_i_disj p₁ hp₁).symm
        · exact hinv.fans_disj p₁ hp₁ p₂ hp₂ hne
      · intro e he_proc he_U
        rw [List.mem_append, List.mem_singleton] at he_proc
        rcases he_proc with he_p | rfl
        · obtain ⟨F, hF⟩ := hinv.fans_cover e he_p he_U
          exact ⟨F, List.mem_cons_of_mem _ hF⟩
        · exact ⟨F_i, List.mem_cons_self ..⟩
      · show st.steps + (fanSteps + (F_i.leaves.length + 1) + (F_i.leaves.length + 1)) ≤
          16 * G.maxDeg * (processed ++ [e_i]).length
        have hsteps := hinv.steps_le
        simp only [List.length_append, List.length_singleton, Nat.mul_succ]
        omega
    | some hit =>
      rcases hit with ⟨p, e_j, F_j⟩
      obtain ⟨hp, hmem_j, hw_in, hprev⟩ := firstLeafHit_eq_some hleaf
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hp)]
      by_cases hw_eq : F_i.leaves[p].vertex = F_j.center
      · rw [ite_eq_left_iff.mpr fun h => absurd hw_eq h]
        exact pruneStep_case2 hinv hnodup rfl hfanSteps hfan.1 hfan.2.1
          hu_not hp hmem_j hprev hw_eq
      · rw [ite_eq_right_iff.mpr fun h => absurd h hw_eq]
        obtain ⟨hq, hres⟩ := pruneStep_case3 hmc hinv hnodup rfl hfanSteps hfan.1 hfan.2.1
          hu_not hp hmem_j hw_in hprev hw_eq
        rw [dite_eq_left_of_eq_true (eq_true hq)]
        exact hres

/-- **Lemma 7.3** (Section 7.1, `lem:potential prune`):
Each time `Prune-Vizing-Fans` modifies the coloring `χ` (in `pruneStep`), it removes at most `2`
(in fact exactly `2`) u-edges from `E_α(U)` (and no other u-edges from `U`) and either:
1. extends `χ` to one more edge (`|uncolored|` decreases by `1`, `uFans` unchanged), or
2. adds a u-fan to `U` (`|uFans|` increases by `1`, `|uncolored|` unchanged).

Departure from the paper: in Case 3 (`build-ufans.tex:55`), when `Missing-Color_U(w)` returns
`β = α`, `pruneStep` falls into branch (1) instead of creating an invalid u-fan with `β = α`.
See `corrections/paper.md`, "`Prune-Vizing-Fans`, Case 3". -/
theorem lemma_7_3 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : PruneState V E} {e_i : UEdge V E}
    (hinv : PruneInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup) (hcol_i : e_i.color = α)
    (hmod : (pruneStep G κ mc st e_i).χ ≠ st.χ) :
    let st' := pruneStep G κ mc st e_i
    (uEdges st'.U).card + 2 = (uEdges st.U).card ∧
    (uEdgesOfColor st'.U α).card + 2 = (uEdgesOfColor st.U α).card ∧
    (((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧ uFans st'.U = uFans st.U) ∨
     ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
      (uFans st'.U).card = (uFans st.U).card + 1)) := by
  have heff := (pruneStep_spec hsimp hmc hinv hnodup hcol_i).2
  rcases heff with ⟨hχ, _⟩ | hrest
  · exact absurd hχ hmod
  · exact hrest

/-! ### Induction over the full scan and Lemmas 7.1, 7.2, 7.4 -/

private theorem prune_foldl_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} :
    ∀ (rem processed : List (UEdge V E)) (st : PruneState V E),
      PruneInv G κ α χ₀ U₀ processed rem st →
      (processed ++ rem).Nodup →
      (∀ e ∈ rem, e.color = α) →
      PruneInv G κ α χ₀ U₀ (processed ++ rem) [] (rem.foldl (pruneStep G κ mc) st) ∧
      (G.uncolored st.χ).card ≤
        (G.uncolored (rem.foldl (pruneStep G κ mc) st).χ).card + rem.length := by
  intro rem
  induction rem with
  | nil =>
    intro processed st hinv _ _
    exact ⟨by simpa using hinv, by simp⟩
  | cons e_i tl ih =>
    intro processed st hinv hnodup hcols
    have hstep := pruneStep_spec hsimp hmc hinv hnodup (hcols e_i (List.mem_cons_self ..))
    have huncol_step : (G.uncolored st.χ).card ≤
        (G.uncolored (pruneStep G κ mc st e_i).χ).card + 1 := by
      rcases hstep.2 with ⟨hχ, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · rw [hχ]; omega
      · omega
      · omega
    have hnodup' : ((processed ++ [e_i]) ++ tl).Nodup := by
      simpa [List.append_assoc] using hnodup
    have hres := ih (processed ++ [e_i]) (pruneStep G κ mc st e_i) hstep.1 hnodup'
      (fun e he => hcols e (List.mem_cons_of_mem _ he))
    refine ⟨by simpa [List.foldl_cons, List.append_assoc] using hres.1, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    have h2 := hres.2
    omega

/-- Full specification of `pruneVizingFansOn` bundling Lemmas 7.1, 7.2, 7.3 (potential form),
7.4, and the monotonicity / color-count invariants used in Section 7.3. -/
theorem pruneVizingFansOn_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {es : List (UEdge V E)} (hnodup : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e ∈ uEdgesOfColor U α) :
    let res := G.pruneVizingFansOn κ mc χ U es
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ res.U ∧
    G.IsGoodFanSet κ res.χ res.U α res.fans ∧
    uEdges res.U ⊆ uEdges U ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ).card ∧
    (∀ γ, G.colorCount res.χ γ ≤
      G.colorCount χ γ + ((G.uncolored χ).card - (G.uncolored res.χ).card)) ∧
    3 * (uFans U).card + (uEdges U).card ≤
      3 * ((uFans res.U).card + 2 * ((G.uncolored χ).card - (G.uncolored res.χ).card)) +
        (uEdges res.U).card ∧
    res.steps ≤ 18 * G.maxDeg * (uEdgesOfColor U α).card := by
  have hinit : PruneInv G κ α χ U [] es ⟨χ, U, [], 0⟩ :=
    ⟨hχ, hU, fun e he => (mem_uEdgesOfColor.mp ((hes e).mp he)).1, Finset.Subset.refl _,
     List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
     fun _ h => by simp at h, le_refl _, fun _ => by simp, by simp, by simp⟩
  have hfinal := (prune_foldl_inv hsimp hmc es [] ⟨χ, U, [], 0⟩ hinit (by simpa using hnodup)
    (fun e he => (mem_uEdgesOfColor.mp ((hes e).mp he)).2)).1
  simp only [List.nil_append] at hfinal
  set final := es.foldl (pruneStep G κ mc) ⟨χ, U, [], 0⟩
  set cleanup := (final.fans.map fun p => p.2.leaves.length + 1).sum
  have hcard_es : es.length = (uEdgesOfColor U α).card := by
    have hto : es.toFinset = uEdgesOfColor U α := by ext e; simp [hes]
    rw [← hto, List.toFinset_card_of_nodup hnodup]
  have hgood : G.IsGoodFanSet κ final.χ final.U α (final.fans.map Prod.snd).toFinset := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    · intro F hF
      rw [List.mem_toFinset, List.mem_map] at hF
      obtain ⟨p, hp, rfl⟩ := hF
      exact (hfinal.fans_valid p hp).1
    · intro F₁ hF₁ F₂ hF₂ hne
      rw [List.mem_toFinset, List.mem_map] at hF₁ hF₂
      obtain ⟨p₁, hp₁, rfl⟩ := hF₁
      obtain ⟨p₂, hp₂, rfl⟩ := hF₂
      have hp_ne : p₁ ≠ p₂ := fun h => hne (congrArg Prod.snd h)
      exact hfinal.fans_disj p₁ hp₁ p₂ hp₂ hp_ne
    · intro F hF
      rw [List.mem_toFinset, List.mem_map] at hF
      obtain ⟨p, hp, rfl⟩ := hF
      obtain ⟨_, h2, h3, _⟩ := hfinal.fans_valid p hp
      exact ⟨p.1, h3, h2⟩
    · intro e he
      have he_orig : e ∈ uEdgesOfColor U α := uEdgesOfColor_mono hfinal.uEdges_sub he
      obtain ⟨F, hF⟩ := hfinal.fans_cover e ((hes e).mpr he_orig) he
      exact ⟨F, List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, F), hF, rfl⟩),
        (hfinal.fans_valid (e, F) hF).2.1⟩
  have hcleanup_le : cleanup ≤ 2 * G.maxDeg * es.length := by
    cases hfl : final.fans with
    | nil => simp [cleanup, hfl]
    | cons p₀ tl =>
      have hp₀ : p₀ ∈ final.fans := by rw [hfl]; exact List.mem_cons_self ..
      have hp₀_valid := hfinal.fans_valid p₀ hp₀
      have hΔ : 1 ≤ G.maxDeg := by
        have hu : G.IsUEdge κ final.χ p₀.1 :=
          hfinal.sep.1 (.edge p₀.1) (mem_uEdgesOfColor.mp hp₀_valid.2.2.1).1
        have hinc : p₀.1.edge ∈ G.incident p₀.1.center :=
          mem_incident.mpr ⟨hu.1, by rw [hu.2.1]; exact Sym2.mem_mk_left _ _⟩
        exact le_trans (Finset.one_le_card.mpr ⟨_, hinc⟩) (G.deg_le_maxDeg p₀.1.center)
      have hsum_bound : ∀ l : List (UEdge V E × VizingFan V E),
          (∀ p ∈ l, p.2.leaves.length ≤ G.maxDeg) →
          (l.map fun p => p.2.leaves.length + 1).sum ≤ (G.maxDeg + 1) * l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hl a (List.mem_cons_self ..)
          have h2 := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
          rw [Nat.mul_succ]; omega
      have hlen_fans : final.fans.length ≤ es.length := by
        have hsub : (final.fans.map Prod.fst).toFinset ⊆ es.toFinset := by
          intro e he
          rw [List.mem_toFinset, List.mem_map] at he
          obtain ⟨p, hp, rfl⟩ := he
          exact List.mem_toFinset.mpr (hfinal.fans_valid p hp).2.2.2
        calc final.fans.length = (final.fans.map Prod.fst).length := by simp
          _ = (final.fans.map Prod.fst).toFinset.card :=
            (List.toFinset_card_of_nodup hfinal.fans_nodup).symm
          _ ≤ es.toFinset.card := Finset.card_le_card hsub
          _ = es.length := List.toFinset_card_of_nodup hnodup
      have h1 := hsum_bound final.fans (fun p hp => (hfinal.fans_valid p hp).1.1.length_le_maxDeg)
      have h2 : (G.maxDeg + 1) * final.fans.length ≤ (2 * G.maxDeg) * es.length :=
        Nat.mul_le_mul (by omega) hlen_fans
      exact le_trans h1 (by simpa [cleanup] using h2)
  refine ⟨hfinal.isPartial, hfinal.sep, hgood, hfinal.uEdges_sub, hfinal.uncol_le,
    hfinal.colorCount_le, hfinal.pot_le, ?_⟩
  show final.steps + cleanup ≤ 18 * G.maxDeg * (uEdgesOfColor U α).card
  rw [← hcard_es]
  have hsteps := hfinal.steps_le
  have hmul : 18 * G.maxDeg * es.length = 16 * G.maxDeg * es.length + 2 * G.maxDeg * es.length := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

/-- Combined specification of `pruneVizingFans` (Section 7.1), used by Section 7.3. -/
theorem pruneVizingFans_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    let res := G.pruneVizingFans κ mc χ U α
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ res.U ∧
    G.IsGoodFanSet κ res.χ res.U α res.fans ∧
    uEdges res.U ⊆ uEdges U ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ).card ∧
    (∀ γ, G.colorCount res.χ γ ≤
      G.colorCount χ γ + ((G.uncolored χ).card - (G.uncolored res.χ).card)) ∧
    3 * (uFans U).card + (uEdges U).card ≤
      3 * ((uFans res.U).card + 2 * ((G.uncolored χ).card - (G.uncolored res.χ).card)) +
        (uEdges res.U).card ∧
    res.steps ≤ 18 * G.maxDeg * (uEdgesOfColor U α).card :=
  pruneVizingFansOn_spec hsimp hmc hχ hU (Finset.nodup_toList _) (fun _ => Finset.mem_toList)

/-- **Lemma 7.1** (Section 7.1, `lem:good Vfans`):
`Prune-Vizing-Fans` returns a set `ℱ` of vertex-disjoint `U`-avoiding Vizing fans for all
remaining u-edges in `E_α(U)`. -/
theorem lemma_7_1 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    let res := G.pruneVizingFans κ mc χ U α
    G.IsGoodFanSet κ res.χ res.U α res.fans :=
  (pruneVizingFans_spec hsimp hmc hχ hU).2.2.1

/-- **Lemma 7.2** (Section 7.1):
The subroutine `Prune-Vizing-Fans` maintains the invariant that `U` is separable.

Departure from the paper: in Case 3 (`build-ufans.tex:55`), picking an arbitrary
`β ∈ miss_χ(w) \ C_U(w)` can choose `β = α`, violating Definition 5.1 (`β ≠ α`). When
`Missing-Color_U(w)` returns `β = α`, `pruneStep` colors `(u_i, w) ← α` instead of inserting an
invalid u-fan, preserving separability. See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3". -/
theorem lemma_7_2 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    let res := G.pruneVizingFans κ mc χ U α
    G.IsPartialColoring κ res.χ ∧ G.IsSeparable κ res.χ res.U :=
  let h := pruneVizingFans_spec hsimp hmc hχ hU
  ⟨h.1, h.2.1⟩

/-- Per-color edge-count growth of `pruneVizingFans`: each color increases by at most `|E_α(U)|`. -/
theorem pruneVizingFans_colorCount_le_primed [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) (γ : ℕ) :
    G.colorCount (G.pruneVizingFans κ mc χ U α).χ γ ≤
      G.colorCount χ γ + (uEdgesOfColor U α).card := by
  have hinit : PruneInv G κ α χ U [] (uEdgesOfColor U α).toList ⟨χ, U, [], 0⟩ :=
    ⟨hχ, hU, fun e he => (mem_uEdgesOfColor.mp (Finset.mem_toList.mp he)).1, Finset.Subset.refl _,
     List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
     fun _ h => by simp at h, le_refl _, fun _ => by simp, by simp, by simp⟩
  have hfold := prune_foldl_inv hsimp hmc (uEdgesOfColor U α).toList [] ⟨χ, U, [], 0⟩ hinit
    (by simpa using Finset.nodup_toList _)
    (fun e he => (mem_uEdgesOfColor.mp (Finset.mem_toList.mp he)).2)
  have hcc := hfold.1.colorCount_le γ
  have hdiff := hfold.2
  have hlen : (uEdgesOfColor U α).toList.length = (uEdgesOfColor U α).card := Finset.length_toList _
  dsimp only at hdiff
  dsimp only [pruneVizingFans, pruneVizingFansOn]
  omega

/-- **Lemma 7.4** (Section 7.1, `lem:prune`):
We can implement `Prune-Vizing-Fans` to run in `O(Δ · λ_α)` time (specifically at most
`18 · Δ · λ_α` model steps). -/
theorem lemma_7_4 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    (G.pruneVizingFans κ mc χ U α).steps ≤ 18 * G.maxDeg * (uEdgesOfColor U α).card :=
  (pruneVizingFans_spec hsimp hmc hχ hU).2.2.2.2.2.2.2

end EdgeGraph

end Vizing
