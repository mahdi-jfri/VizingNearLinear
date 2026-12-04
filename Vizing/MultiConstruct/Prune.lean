module

public import Vizing.MultiConstruct.PruneCases
public import Vizing.ConstructUFans.MainInit

/-!
# Analysis of multigraph `Prune-Vizing-Fans` (Lemmas 7.1–7.4) and multigraph Lemma 7.14

This file concludes the analysis of multigraph `Prune-Vizing-Fans` (`vizing-for-multi.tex`, lines
133–140; `build-ufans.tex`, lines 59–109) and wraps Lemma 7.14 (`Vizing/ConstructUFans/MainInit.lean`)
for multigraphs:

* `multiPruneStep_spec`: one step of the main loop preserves `MultiPruneInv` and satisfies
  `MultiPruneStepEffect`.
* **`multi_lemma_7_1`** (multigraph Lemma 7.1): `multiPruneVizingFans` returns a set `ℱ` of
  vertex-disjoint `U`-avoiding multigraph Vizing fans for all remaining u-edges in `E_α(U)`.
* **`multi_lemma_7_2`** (multigraph Lemma 7.2): `multiPruneVizingFans` maintains separability of `U`.
* **`multi_lemma_7_3_pre`** and **`multi_lemma_7_3`** (multigraph Lemma 7.3): every modifying step
  (both Step 0 parallel-u-edge preprocessing and the main fan loop) removes 2 `α`-primed u-edges
  from `E_α(U)` and either extends `χ` to 1 more edge or adds a u-fan to `U`.
* **`multi_lemma_7_4`** (multigraph Lemma 7.4): `multiPruneVizingFans` runs in `≤ 25 · Δ · λ_α`
  steps (`O(Δ λ_α)` time).
* `multiPruneVizingFans_spec` and `multiPruneVizingFans_colorCount_le_primed`.
* **`multi_lemma_7_14_subset`** and **`multi_lemma_7_14`**: Lemma 7.14 for loopless multigraphs
  using a `MultiMissingColorsOracle` (reusing `initUEdgesFrom` and `lemma_7_14_subset` from
  `Vizing/ConstructUFans/MainInit.lean`, including the empty-graph `μ = 0` corner case).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Main step theorem and multigraph Lemma 7.3 -/

/-- One step of the main loop of multigraph `Prune-Vizing-Fans` preserves `MultiPruneInv` and
satisfies `MultiPruneStepEffect`. -/
theorem multiPruneStep_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPruneState V E} {e_i : UEdge V E}
    (hinv : MultiPruneInv G κ μ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup) (hcol_i : e_i.color = α) :
    MultiPruneInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem (multiPruneStep G κ μ clrs st e_i) ∧
    MultiPruneStepEffect G α st (multiPruneStep G κ μ clrs st e_i) := by
  subst hcol_i
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_i_valid : G.IsUEdge κ st.χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  have hΔ : 1 ≤ G.maxDeg := by
    have hinc : e_i.edge ∈ G.incident e_i.center :=
      mem_incident.mpr ⟨he_i_valid.1, by rw [he_i_valid.2.1]; exact Sym2.mem_mk_left _ _⟩
    exact le_trans (Finset.one_le_card.mpr ⟨_, hinc⟩) (G.deg_le_maxDeg e_i.center)
  have hfan := uAvoidingMultiVizingFan_spec hinv.isPartial hμ hinv.sep he_i_U
    (fun x => hclrs st.χ st.U x hinv.isPartial hinv.sep)
  set fanRes := G.uAvoidingMultiVizingFan κ μ st.χ (clrs st.χ st.U) e_i
  set F_i := fanRes.1
  set fanSteps := fanRes.2
  have hfanSteps : fanSteps ≤ 8 * G.maxDeg := by
    have h1 := hfan.2.2
    have h2 := G.deg_le_maxDeg e_i.center
    omega
  dsimp only [multiPruneStep]
  change MultiPruneInv G κ μ e_i.color χ₀ U₀ (processed ++ [e_i]) rem _ ∧
    MultiPruneStepEffect G e_i.color st _
  cases hfind : st.fans.find? (fun p => decide (e_i.center ∈ p.2.vertices)) with
  | some hit =>
    rcases hit with ⟨e_j, F_j⟩
    have hmem_j : (e_j, F_j) ∈ st.fans := List.mem_of_find?_eq_some hfind
    have hu_in : e_i.center ∈ F_j.vertices := by simpa using List.find?_some hfind
    obtain ⟨hq, hres⟩ := multiPruneStep_case1 hinv hnodup rfl hfanSteps hmem_j hu_in
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact hres
  | none =>
    have hu_not : ∀ q ∈ st.fans, e_i.center ∉ q.2.vertices := fun q hq => by
      simpa using List.find?_eq_none.mp hfind q hq
    cases hleaf : multiFirstLeafHit st.fans F_i with
    | none =>
      dsimp only
      have hleaf_disj := multiFirstLeafHit_eq_none hleaf
      have hF_i_disj : ∀ q ∈ st.fans, F_i.VertexDisjoint q.2 := by
        intro q hq x hx
        rw [MultiVizingFan.vertices, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [hfan.2.1.1]; exact hu_not q hq
        · rw [MultiVizingFan.leafVertices, List.mem_map] at hx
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
          18 * G.maxDeg * (processed ++ [e_i]).length
        have hsteps := hinv.steps_le
        simp only [List.length_append, List.length_singleton, Nat.mul_succ]
        omega
    | some hit =>
      rcases hit with ⟨p, e_j, F_j⟩
      obtain ⟨hp, hmem_j, hw_in, hprev⟩ := multiFirstLeafHit_eq_some hleaf
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hp)]
      by_cases hw_eq : F_i.leaves[p].vertex = F_j.center
      · rw [ite_eq_left_iff.mpr fun h => absurd hw_eq h]
        exact multiPruneStep_case2 hinv hnodup rfl hfanSteps hfan.1 hfan.2.1
          hu_not hp hmem_j hprev hw_eq
      · rw [ite_eq_right_iff.mpr fun h => absurd h hw_eq]
        obtain ⟨hq, hres⟩ := multiPruneStep_case3 hclrs hinv hnodup rfl hfanSteps hfan.1 hfan.2.1
          hu_not hp hmem_j hw_in hprev hw_eq
        rw [dite_eq_left_of_eq_true (eq_true hq)]
        exact hres

/-- **Multigraph Lemma 7.3 (Step 0 preprocessing)** (`vizing-for-multi.tex:137–138`):
each time `multiPrunePreStep` modifies `χ`, it removes 2 `α`-primed u-edges from `E_α(U)` and
extends `χ` to 1 more edge (without changing `uFans`). -/
theorem multi_lemma_7_3_pre [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPrunePreState V E} {e_i : UEdge V E}
    (hinv : MultiPrunePreInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup) (hcol_i : e_i.color = α)
    (hmod : (multiPrunePreStep G st e_i).χ ≠ st.χ) :
    let st' := multiPrunePreStep G st e_i
    (uEdges st'.U).card + 2 = (uEdges st.U).card ∧
    (uEdgesOfColor st'.U α).card + 2 = (uEdgesOfColor st.U α).card ∧
    (G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧
    uFans st'.U = uFans st.U := by
  have heff := (multiPrunePreStep_spec hinv hnodup hcol_i).2
  rcases heff with ⟨hχ, _⟩ | hrest
  · exact absurd hχ hmod
  · exact hrest

/-- **Multigraph Lemma 7.3 (main fan loop)** (`vizing-for-multi.tex:140`, `build-ufans.tex:93–95`):
each time `multiPruneStep` modifies `χ`, it removes 2 u-edges from `E_α(U)` and either (1) extends
`χ` to 1 more edge, or (2) adds 1 u-fan to `U`.

Departure from the paper: in Case 3 (`build-ufans.tex:55`), when the query returns `β = α`,
`multiPruneStep` falls into branch (1) instead of creating an invalid u-fan with `β = α` (matching
`Vizing/ConstructUFans/Prune.lean`). See `corrections/paper.md`, "`Prune-Vizing-Fans`, Case 3". -/
theorem multi_lemma_7_3 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPruneState V E} {e_i : UEdge V E}
    (hinv : MultiPruneInv G κ μ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup) (hcol_i : e_i.color = α)
    (hmod : (multiPruneStep G κ μ clrs st e_i).χ ≠ st.χ) :
    let st' := multiPruneStep G κ μ clrs st e_i
    (uEdges st'.U).card + 2 = (uEdges st.U).card ∧
    (uEdgesOfColor st'.U α).card + 2 = (uEdgesOfColor st.U α).card ∧
    (((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧ uFans st'.U = uFans st.U) ∨
     ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
      (uFans st'.U).card = (uFans st.U).card + 1)) := by
  have heff := (multiPruneStep_spec hμ hμ_le hclrs hinv hnodup hcol_i).2
  rcases heff with ⟨hχ, _⟩ | hrest
  · exact absurd hχ hmod
  · exact hrest

/-! ### Induction over the full scan and multigraph Lemmas 7.1, 7.2, 7.4 -/

private theorem multiPrune_foldl_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} :
    ∀ (rem processed : List (UEdge V E)) (st : MultiPruneState V E),
      MultiPruneInv G κ μ α χ₀ U₀ processed rem st →
      (processed ++ rem).Nodup →
      (∀ e ∈ rem, e.color = α) →
      MultiPruneInv G κ μ α χ₀ U₀ (processed ++ rem) [] (rem.foldl (multiPruneStep G κ μ clrs) st) ∧
      (G.uncolored st.χ).card ≤
        (G.uncolored (rem.foldl (multiPruneStep G κ μ clrs) st).χ).card + rem.length := by
  intro rem
  induction rem with
  | nil =>
    intro processed st hinv _ _
    exact ⟨by simpa using hinv, by simp⟩
  | cons e_i tl ih =>
    intro processed st hinv hnodup hcols
    have hstep := multiPruneStep_spec hμ hμ_le hclrs hinv hnodup (hcols e_i (List.mem_cons_self ..))
    have huncol_step : (G.uncolored st.χ).card ≤
        (G.uncolored (multiPruneStep G κ μ clrs st e_i).χ).card + 1 := by
      rcases hstep.2 with ⟨hχ, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · rw [hχ]; omega
      · omega
      · omega
    have hnodup' : ((processed ++ [e_i]) ++ tl).Nodup := by
      simpa [List.append_assoc] using hnodup
    have hres := ih (processed ++ [e_i]) (multiPruneStep G κ μ clrs st e_i) hstep.1 hnodup'
      (fun e he => hcols e (List.mem_cons_of_mem _ he))
    refine ⟨by simpa [List.foldl_cons, List.append_assoc] using hres.1, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    have h2 := hres.2
    omega

/-- Full specification of `multiPruneVizingFansOn` combining Step 0 (parallel `α`-primed u-edges)
and the main fan loop (multigraph Lemmas 7.1, 7.2, 7.3 potential form, and 7.4). -/
theorem multiPruneVizingFansOn_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {es : List (UEdge V E)} (hnodup : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e ∈ uEdgesOfColor U α) :
    let res := G.multiPruneVizingFansOn κ μ clrs χ U es
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ res.U ∧
    G.IsGoodMultiFanSet κ μ res.χ res.U α res.fans ∧
    uEdges res.U ⊆ uEdges U ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ).card ∧
    (G.uncolored χ).card ≤ (G.uncolored res.χ).card + (uEdgesOfColor U α).card ∧
    (∀ γ, G.colorCount res.χ γ ≤
      G.colorCount χ γ + ((G.uncolored χ).card - (G.uncolored res.χ).card)) ∧
    3 * (uFans U).card + (uEdges U).card ≤
      3 * ((uFans res.U).card + 2 * ((G.uncolored χ).card - (G.uncolored res.χ).card)) +
        (uEdges res.U).card ∧
    res.steps ≤ 25 * G.maxDeg * (uEdgesOfColor U α).card := by
  have hpre := multiPrunePreOn_spec hχ hU hnodup hes
  set pre := multiPrunePreOn G χ U es
  obtain ⟨hpre_part, hpre_sep, hpre_nodup, hpre_iff, _, hpre_sub, hpre_uncol,
    hpre_uncol_par, hpre_cc, hpre_pot, hpre_len, hpre_steps⟩ := hpre
  have hinit : MultiPruneInv G κ μ α pre.χ pre.U [] pre.par ⟨pre.χ, pre.U, [], 0⟩ :=
    ⟨hpre_part, hpre_sep, fun e he => (mem_uEdgesOfColor.mp ((hpre_iff e).mp he)).1,
     Finset.Subset.refl _, List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
     fun _ h => by simp at h, le_refl _, fun _ => by simp, by simp, by simp⟩
  have hfold := multiPrune_foldl_inv hμ hμ_le hclrs pre.par [] ⟨pre.χ, pre.U, [], 0⟩ hinit
    (by simpa using hpre_nodup)
    (fun e he => (mem_uEdgesOfColor.mp ((hpre_iff e).mp he)).2)
  have hfinal := hfold.1
  simp only [List.nil_append] at hfinal
  set final := pre.par.foldl (multiPruneStep G κ μ clrs) ⟨pre.χ, pre.U, [], 0⟩
  set cleanup := (final.fans.map fun p => p.2.leaves.length + 1).sum
  have hcard_es : es.length = (uEdgesOfColor U α).card := by
    have hto : es.toFinset = uEdgesOfColor U α := by ext e; simp [hes]
    rw [← hto, List.toFinset_card_of_nodup hnodup]
  have hgood : G.IsGoodMultiFanSet κ μ final.χ final.U α (final.fans.map Prod.snd).toFinset := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    · intro F hF
      rw [List.mem_toFinset, List.mem_map] at hF
      obtain ⟨p, hp, rfl⟩ := hF
      exact (hfinal.fans_valid p hp).1
    · intro F₁ hF₁ F₂ hF₂ hne
      rw [List.mem_toFinset, List.mem_map] at hF₁ hF₂
      obtain ⟨p₁, hp₁, rfl⟩ := hF₁
      obtain ⟨p₂, hp₂, rfl⟩ := hF₂
      exact hfinal.fans_disj p₁ hp₁ p₂ hp₂ (fun h => hne (congrArg Prod.snd h))
    · intro F hF
      rw [List.mem_toFinset, List.mem_map] at hF
      obtain ⟨p, hp, rfl⟩ := hF
      obtain ⟨_, h2, h3, _⟩ := hfinal.fans_valid p hp
      exact ⟨p.1, h3, h2⟩
    · intro e he
      have he_pre : e ∈ uEdgesOfColor pre.U α := uEdgesOfColor_mono hfinal.uEdges_sub he
      obtain ⟨F, hF⟩ := hfinal.fans_cover e ((hpre_iff e).mpr he_pre) he
      exact ⟨F, List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, F), hF, rfl⟩),
        (hfinal.fans_valid (e, F) hF).2.1⟩
  have hcleanup_le : cleanup ≤ 2 * G.maxDeg * pre.par.length := by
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
      have hsum_bound : ∀ l : List (UEdge V E × MultiVizingFan V E),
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
      have hlen_fans : final.fans.length ≤ pre.par.length := by
        have hsub : (final.fans.map Prod.fst).toFinset ⊆ pre.par.toFinset := by
          intro e he
          rw [List.mem_toFinset, List.mem_map] at he
          obtain ⟨p, hp, rfl⟩ := he
          exact List.mem_toFinset.mpr (hfinal.fans_valid p hp).2.2.2
        calc final.fans.length = (final.fans.map Prod.fst).length := by simp
          _ = (final.fans.map Prod.fst).toFinset.card :=
            (List.toFinset_card_of_nodup hfinal.fans_nodup).symm
          _ ≤ pre.par.toFinset.card := Finset.card_le_card hsub
          _ = pre.par.length := List.toFinset_card_of_nodup hpre_nodup
      have h1 := hsum_bound final.fans (fun p hp => (hfinal.fans_valid p hp).1.1.length_le_maxDeg)
      have h2 : (G.maxDeg + 1) * final.fans.length ≤ (2 * G.maxDeg) * pre.par.length :=
        Nat.mul_le_mul (by omega) hlen_fans
      exact le_trans h1 (by simpa [cleanup] using h2)
  have hpre_steps_deg : pre.steps ≤ 5 * G.maxDeg * es.length := by
    cases hes_nil : es with
    | nil =>
      rw [hes_nil] at hpre_steps
      simp at hpre_steps
      omega
    | cons e₀ tl =>
      have he₀_U : UComponent.edge e₀ ∈ U :=
        (mem_uEdgesOfColor.mp ((hes e₀).mp (by rw [hes_nil]; exact List.mem_cons_self ..))).1
      have he₀_val : G.IsUEdge κ χ e₀ := hU.1 (.edge e₀) he₀_U
      have hΔ : 1 ≤ G.maxDeg := by
        have hinc : e₀.edge ∈ G.incident e₀.center :=
          mem_incident.mpr ⟨he₀_val.1, by rw [he₀_val.2.1]; exact Sym2.mem_mk_left _ _⟩
        exact le_trans (Finset.one_le_card.mpr ⟨_, hinc⟩) (G.deg_le_maxDeg e₀.center)
      have hmul : 5 * es.length ≤ 5 * G.maxDeg * es.length := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left _ hΔ)
      rw [← hes_nil]
      omega
  dsimp only [multiPruneVizingFansOn]
  refine ⟨hfinal.isPartial, hfinal.sep, hgood,
    Finset.Subset.trans hfinal.uEdges_sub hpre_sub,
    le_trans hfinal.uncol_le hpre_uncol, ?_, ?_, ?_, ?_⟩
  · show (G.uncolored χ).card ≤ (G.uncolored final.χ).card + (uEdgesOfColor U α).card
    have h1 : (G.uncolored pre.χ).card ≤ (G.uncolored final.χ).card + pre.par.length := hfold.2
    have h2 := hfinal.uncol_le
    rw [← hcard_es]
    omega
  · intro γ
    show G.colorCount final.χ γ ≤
      G.colorCount χ γ + ((G.uncolored χ).card - (G.uncolored final.χ).card)
    have h1 := hfinal.colorCount_le γ
    have h2 := hpre_cc γ
    have h3 := hfinal.uncol_le
    omega
  · show 3 * (uFans U).card + (uEdges U).card ≤
      3 * ((uFans final.U).card + 2 * ((G.uncolored χ).card - (G.uncolored final.χ).card)) +
        (uEdges final.U).card
    have h1 := hfinal.pot_le
    have h2 := hfinal.uncol_le
    omega
  · show pre.steps + final.steps + cleanup ≤ 25 * G.maxDeg * (uEdgesOfColor U α).card
    rw [← hcard_es]
    have h1 : final.steps ≤ 18 * G.maxDeg * es.length :=
      le_trans hfinal.steps_le (Nat.mul_le_mul_left _ hpre_len)
    have h2 : cleanup ≤ 2 * G.maxDeg * es.length :=
      le_trans hcleanup_le (Nat.mul_le_mul_left _ hpre_len)
    have hmul : 25 * G.maxDeg * es.length =
        5 * G.maxDeg * es.length + 18 * G.maxDeg * es.length + 2 * G.maxDeg * es.length := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    omega

/-- Combined specification of `multiPruneVizingFans` (Appendix A.3, Section 7.1). -/
theorem multiPruneVizingFans_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    let res := G.multiPruneVizingFans κ μ clrs χ U α
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ res.U ∧
    G.IsGoodMultiFanSet κ μ res.χ res.U α res.fans ∧
    uEdges res.U ⊆ uEdges U ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ).card ∧
    (G.uncolored χ).card ≤ (G.uncolored res.χ).card + (uEdgesOfColor U α).card ∧
    (∀ γ, G.colorCount res.χ γ ≤
      G.colorCount χ γ + ((G.uncolored χ).card - (G.uncolored res.χ).card)) ∧
    3 * (uFans U).card + (uEdges U).card ≤
      3 * ((uFans res.U).card + 2 * ((G.uncolored χ).card - (G.uncolored res.χ).card)) +
        (uEdges res.U).card ∧
    res.steps ≤ 25 * G.maxDeg * (uEdgesOfColor U α).card :=
  multiPruneVizingFansOn_spec hμ hμ_le hclrs hχ hU (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList)

/-- **Multigraph Lemma 7.1** (`vizing-for-multi.tex:140`, `build-ufans.tex:63–65`):
`multiPruneVizingFans` returns a set `ℱ` of vertex-disjoint `U`-avoiding multigraph Vizing fans
for all remaining u-edges in `E_α(U)`. -/
theorem multi_lemma_7_1 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    let res := G.multiPruneVizingFans κ μ clrs χ U α
    G.IsGoodMultiFanSet κ μ res.χ res.U α res.fans :=
  (multiPruneVizingFans_spec hμ hμ_le hclrs hχ hU).2.2.1

/-- **Multigraph Lemma 7.2** (`vizing-for-multi.tex:140`, `build-ufans.tex:75–77`):
`multiPruneVizingFans` maintains the invariant that `U` is separable.

Departure from the paper: in Case 3 (`build-ufans.tex:55`), picking an arbitrary
`β ∈ miss_χ(w) \ C_U(w)` can choose `β = α`, violating Definition 5.1 (`β ≠ α`). When the query
returns `β = α`, `multiPruneStep` colors `(u_i, w) ← α` instead of inserting an invalid u-fan.
See `corrections/paper.md`, "`Prune-Vizing-Fans`, Case 3". -/
theorem multi_lemma_7_2 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    let res := G.multiPruneVizingFans κ μ clrs χ U α
    G.IsPartialColoring κ res.χ ∧ G.IsSeparable κ res.χ res.U :=
  let h := multiPruneVizingFans_spec hμ hμ_le hclrs hχ hU
  ⟨h.1, h.2.1⟩

/-- Per-color edge-count growth of `multiPruneVizingFans`: each color increases by at most
`|E_α(U)|`. -/
theorem multiPruneVizingFans_colorCount_le_primed [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) (γ : ℕ) :
    G.colorCount (G.multiPruneVizingFans κ μ clrs χ U α).χ γ ≤
      G.colorCount χ γ + (uEdgesOfColor U α).card := by
  have h := multiPruneVizingFans_spec (α := α) hμ hμ_le hclrs hχ hU
  have hcc := h.2.2.2.2.2.2.1 γ
  have hdiff := h.2.2.2.2.2.1
  omega

/-- **Multigraph Lemma 7.4** (`vizing-for-multi.tex:140`, `build-ufans.tex:103–105`):
`multiPruneVizingFans` runs in `O(Δ · λ_α)` time (specifically at most `25 · Δ · λ_α` model steps). -/
theorem multi_lemma_7_4 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    (G.multiPruneVizingFans κ μ clrs χ U α).steps ≤ 25 * G.maxDeg * (uEdgesOfColor U α).card :=
  (multiPruneVizingFans_spec hμ hμ_le hclrs hχ hU).2.2.2.2.2.2.2.2

/-! ### Multigraph Lemma 7.14 wrapper (handling `μ = 0` / empty graph cleanly) -/

/-- **Multigraph Lemma 7.14 (subset form)** (`vizing-for-multi.tex:130`, `build-ufans.tex:316–324`):
reuses `initUEdgesFrom` and `lemma_7_14_subset` (`Vizing/ConstructUFans/MainInit.lean`), taking a
`MultiMissingColorsOracle` `clrs` (and handling the empty-graph `μ = 0` corner case). -/
theorem multi_lemma_7_14_subset [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ) :
    let res := G.initUEdgesFrom (singleOfMultiOracle clrs) χ U_in
    G.IsSeparable κ χ res.1 ∧
    uFans res.1 = ∅ ∧
    (uEdges res.1).card = U_in.card ∧
    (∀ e ∈ uEdges res.1, e.color ∈ Finset.Icc 1 κ) ∧
    res.2 ≤ 4 * G.edges.card := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hE_empty : G.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (G.ends e)
      have hpos : 1 ≤ G.mult u v := Finset.one_le_card.mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, huv.symm⟩⟩
      have := hμ u v; omega
    have hU_empty : U_in = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have heG := (mem_uncolored.mp (hU_in he)).1
      rw [hE_empty] at heG; simp at heG
    subst hU_empty
    dsimp only [initUEdgesFrom, initUEdgesOn]
    simp [hE_empty, IsSeparable.empty]
  · have hmc := isMissingColorOracle_singleOfMultiOracle hclrs (by omega)
    exact lemma_7_14_subset hmc hχ hU_in

/-- **Multigraph Lemma 7.14** (`U_in = G.uncolored χ`). -/
theorem multi_lemma_7_14 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) :
    let res := G.initUEdgesFrom (singleOfMultiOracle clrs) χ (G.uncolored χ)
    G.IsSeparable κ χ res.1 ∧
    uFans res.1 = ∅ ∧
    (uEdges res.1).card = (G.uncolored χ).card ∧
    (∀ e ∈ uEdges res.1, e.color ∈ Finset.Icc 1 κ) ∧
    res.2 ≤ 4 * G.edges.card :=
  multi_lemma_7_14_subset hμ hclrs hχ (Finset.Subset.refl _)

end EdgeGraph

end Vizing
