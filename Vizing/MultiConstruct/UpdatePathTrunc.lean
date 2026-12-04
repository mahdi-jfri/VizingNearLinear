module

public import Vizing.MultiConstruct.UpdatePath
public import Vizing.MultiConstruct.PruneHelpers
public import Vizing.ConstructUFans.UpdatePathColor

/-!
# Alternating-path truncation, `multiVizingAt`, and color-count lemmas (Appendix A.3, Section 7.2)

This file proves the multigraph graph-coloring, lookup, color-count, and `multiVizingAt`
lemmas used throughout the analysis of multigraph `Update-Path` and `Reduce-U-Edges`, reusing
the general alternating-path truncation and flip-count lemmas from
`Vizing/ConstructUFans/UpdatePathTrunc.lean` and `Vizing/ConstructUFans/UpdatePathColor.lean`:

* `IsPathFrom.ends_inj`: no simple path in a multigraph can contain two distinct parallel edges.
* Lookup specifications for `findParallelInS` and `findMultiFanOfVertex`.
* `multiRepeatColor_eq`, `multiRepeatIndex_eq`, `multiVizing_eq_of_not_mem`,
  `uncolored_multiVizing`, `card_uncolored_multiVizing`.
* `colorCount_multiVizing_le` and `colorCount_multiVizing_even_le` (reusing `rotateChain_colorCount`,
  `colorCount_flipPath_le`, and `colorCount_update_some`).
* Full specifications and color-count bounds of `multiVizingAt` in both the first-edge-truncated
  (`m = 0`, `build-ufans.tex:156–158`; see `corrections/paper.md`, "`Update-Path`, Case 1") and
  normal (`m > 0`) regimes.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### No simple path contains two parallel edges -/

/-- No simple path in a multigraph contains two distinct edges with the same unordered endpoint
pair (since its vertex sequence is `Nodup`). -/
theorem EdgeGraph.IsPathFrom.ends_inj {G : EdgeGraph V E} {x y : V} {P : List E}
    (hP : G.IsPathFrom x y P) {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (heq : G.ends P[i] = G.ends P[j]) : i = j := by
  obtain ⟨vs, hw, _, _, hnodup⟩ := hP
  have hvl := hw.1
  have h1 := (hw.2 i hi).2
  have h2 := (hw.2 j hj).2
  rw [h1, h2, Sym2.eq_iff] at heq
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  rcases heq with ⟨h0, _⟩ | ⟨h0, h1'⟩
  · have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h0
    simpa using congrArg Fin.val hfin
  · have hfin1 := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h0
    have hfin2 := hinj (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j, by omega⟩) h1'
    have hv1 : i = j + 1 := by simpa using congrArg Fin.val hfin1
    have hv2 : i + 1 = j := by simpa using congrArg Fin.val hfin2
    omega

theorem EdgeGraph.IsPathFrom.eq_of_mem_of_ends_eq {G : EdgeGraph V E} {x y : V} {P : List E}
    (hP : G.IsPathFrom x y P) {e₁ e₂ : E} (h1 : e₁ ∈ P) (h2 : e₂ ∈ P)
    (heq : G.ends e₁ = G.ends e₂) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
  have hij := EdgeGraph.IsPathFrom.ends_inj hP hi hj heq
  subst hij; rfl

/-! ### Lookup helpers -/

theorem findParallelInS_eq_some_iff [DecidableEq V] {G : EdgeGraph V E}
    {ℱ : Finset (MultiVizingFan V E)} {pref : MultiVizingFan V E → List E}
    (hnotpar : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
      ∀ e₁ ∈ pref F₁, ∀ e₂ ∈ pref F₂, G.ends e₁ ≠ G.ends e₂)
    (hpath : ∀ F ∈ ℱ, ∀ e₁ ∈ pref F, ∀ e₂ ∈ pref F, G.ends e₁ = G.ends e₂ → e₁ = e₂)
    {e : E} {F' : MultiVizingFan V E} {e' : E} :
    findParallelInS G ℱ pref e = some (F', e') ↔
      F' ∈ ℱ ∧ e' ∈ pref F' ∧ G.ends e' = G.ends e := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ p : MultiVizingFan V E × E, p.1 ∈ ℱ ∧ p.2 ∈ pref p.1 ∧ G.ends p.2 = G.ends e
    · simp only [findParallelInS, hex, ↓reduceDIte, Option.some.injEq] at h
      have hspec := hex.choose_spec
      rw [h] at hspec; exact hspec
    · simp only [findParallelInS, hex, ↓reduceDIte] at h
      simp at h
  · rintro ⟨hF', he', hends⟩
    have hex : ∃ p : MultiVizingFan V E × E, p.1 ∈ ℱ ∧ p.2 ∈ pref p.1 ∧ G.ends p.2 = G.ends e :=
      ⟨(F', e'), hF', he', hends⟩
    simp only [findParallelInS, hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨hcF, hce, hcends⟩ := hex.choose_spec
    have hFeq : hex.choose.1 = F' := by
      by_contra hne
      exact hnotpar _ hcF _ hF' hne _ hce _ he' (hcends.trans hends.symm)
    have heeq : hex.choose.2 = e' :=
      hpath F' hF' _ (hFeq ▸ hce) _ he' (hcends.trans hends.symm)
    exact Prod.ext hFeq heeq

theorem findParallelInS_eq_none_iff [DecidableEq V] {G : EdgeGraph V E}
    {ℱ : Finset (MultiVizingFan V E)} {pref : MultiVizingFan V E → List E} {e : E} :
    findParallelInS G ℱ pref e = none ↔
      ∀ F' ∈ ℱ, ∀ e' ∈ pref F', G.ends e' ≠ G.ends e := by
  classical
  by_cases hex : ∃ p : MultiVizingFan V E × E, p.1 ∈ ℱ ∧ p.2 ∈ pref p.1 ∧ G.ends p.2 = G.ends e
  · simp only [findParallelInS, hex, ↓reduceDIte, reduceCtorEq, false_iff]
    push Not
    obtain ⟨⟨F', e'⟩, h1, h2, h3⟩ := hex
    exact ⟨F', h1, e', h2, h3⟩
  · simp only [findParallelInS, hex, ↓reduceDIte, true_iff]
    intro F' hF' e' he' hends
    exact hex ⟨(F', e'), hF', he', hends⟩

theorem findMultiFanOfVertex_eq_some_iff [DecidableEq V] {ℱ : Finset (MultiVizingFan V E)}
    (hdisj : MultiFansVertexDisjoint ℱ) {y : V} {F' : MultiVizingFan V E} :
    findMultiFanOfVertex ℱ y = some F' ↔ F' ∈ ℱ ∧ y ∈ F'.vertexSet := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ F ∈ ℱ, y ∈ F.vertexSet
    · simp only [findMultiFanOfVertex, hex, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact hex.choose_spec
    · simp only [findMultiFanOfVertex, hex, ↓reduceDIte] at h
      simp at h
  · rintro ⟨hF', hy⟩
    have hex : ∃ F ∈ ℱ, y ∈ F.vertexSet := ⟨F', hF', hy⟩
    simp only [findMultiFanOfVertex, hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨hcF, hcy⟩ := hex.choose_spec
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj.disjoint_vertexSet hcF hF' hne) hcy hy

theorem findMultiFanOfVertex_eq_none_iff [DecidableEq V] {ℱ : Finset (MultiVizingFan V E)} {y : V} :
    findMultiFanOfVertex ℱ y = none ↔ ∀ F' ∈ ℱ, y ∉ F'.vertexSet := by
  classical
  by_cases hex : ∃ F ∈ ℱ, y ∈ F.vertexSet
  · simp only [findMultiFanOfVertex, hex, ↓reduceDIte, reduceCtorEq, false_iff]
    push Not; exact hex
  · simp only [findMultiFanOfVertex, hex, ↓reduceDIte, true_iff]
    push Not at hex; exact hex

/-! ### `multiRepeatColor`, `multiRepeatIndex`, and `multiVizing` helpers -/

theorem multiRepeatColor_eq [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hnt : ¬ F.IsTrivial G κ χ) :
    multiRepeatColor F = G.multiVizingColor κ χ F := by
  dsimp only [MultiVizingFan.IsTrivial] at hnt
  simp [multiRepeatColor, EdgeGraph.multiVizingColor, hnt]

theorem multiRepeatIndex_eq [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hnt : ¬ F.IsTrivial G κ χ) :
    multiRepeatIndex F = G.multiVizingRepeatIndex κ χ F := by
  simp [multiRepeatIndex, EdgeGraph.multiVizingRepeatIndex, multiRepeatColor_eq hnt]

theorem multiVizingColor_ne_prime [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingColor κ χ F ≠ F.prime := by
  obtain ⟨hj1, hcj⟩ := G.multiVizingRepeatIndex_spec hF hnt
  intro heq
  rw [heq] at hcj
  exact Finset.disjoint_left.mp (hF.init_disjoint_miss _ hj1) hcj hF.prime_miss

/-- `G.multiVizing κ χ F` only modifies edges in `F.leafEdges ∪ G.multiVizingPath κ χ F`. -/
theorem multiVizing_eq_of_not_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {e : E} (heF : e ∉ F.leafEdges) (heP : e ∉ G.multiVizingPath κ χ F) :
    (G.multiVizing κ χ F).1 e = χ e := by
  have hnot_ch : ∀ i (hi : i < F.leaves.length), e ∉ F.parentChainEdges i := by
    intro i hi hmem
    obtain ⟨r, _, hr, rfl⟩ := hF.mem_parentChainEdges_exists hi hmem
    exact heF (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
  have hne_leaf : ∀ i (hi : i < F.leaves.length), e ≠ F.leaves[i].edge := fun i hi heq =>
    heF (heq ▸ by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  by_cases htriv : F.IsTrivial G κ χ
  · simp only [EdgeGraph.multiVizing, htriv, ↓reduceIte, hk1, ↓reduceDIte]
    rw [Function.update_of_ne (hne_leaf _ hk1)]
    exact EdgeGraph.rotateChain_of_not_mem _ _ (hnot_ch _ hk1)
  · obtain ⟨hj1, _⟩ := G.multiVizingRepeatIndex_spec hF htriv
    have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
    simp only [EdgeGraph.multiVizing, htriv, ↓reduceIte, hj, ↓reduceDIte]
    by_cases hy : G.multiVizingPathEnd κ χ F ≠ (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).vertex
    · rw [ite_eq_left_iff.mpr fun h => absurd hy h]
      dsimp only
      rw [Function.update_of_ne (hne_leaf _ hj)]
      rw [EdgeGraph.rotateMultiFan, EdgeGraph.rotateChain_of_not_mem _ _ (hnot_ch _ hj)]
      exact flipPath_of_not_mem _ _ _ heP
    · rw [ite_eq_right_iff.mpr fun h => absurd h hy, dite_eq_left_of_eq_true (eq_true hk1)]
      dsimp only
      rw [Function.update_of_ne (hne_leaf _ hk1)]
      rw [EdgeGraph.rotateMultiFan, EdgeGraph.rotateChain_of_not_mem _ _ (hnot_ch _ hk1)]
      exact flipPath_of_not_mem _ _ _ heP

/-- `G.multiVizing κ χ F` reduces `G.uncolored` by erasing `F.firstEdge hF.nonempty`. -/
theorem uncolored_multiVizing [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    G.uncolored (G.multiVizing κ χ F).1 = (G.uncolored χ).erase (F.firstEdge hF.nonempty) := by
  have hv := G.multiVizing_spec hχ hF
  ext e
  simp only [EdgeGraph.mem_uncolored, Finset.mem_erase]
  constructor
  · rintro ⟨he, hnone⟩
    have hne : e ≠ F.firstEdge hF.nonempty := fun h =>
      hv.1.2.1 e (h ▸ Finset.mem_singleton_self _) hnone
    have hnone0 : χ e = none := by
      by_contra hsome
      exact hv.1.2.2 e he hsome hnone
    exact ⟨hne, he, hnone0⟩
  · rintro ⟨hne, he, hnone0⟩
    refine ⟨he, ?_⟩
    by_contra hsome
    exact hne (hv.2.2.1 e hnone0 hsome)

theorem card_uncolored_multiVizing [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    (G.uncolored (G.multiVizing κ χ F).1).card + 1 = (G.uncolored χ).card := by
  rw [uncolored_multiVizing hχ hF]
  have hmem : F.firstEdge hF.nonempty ∈ G.uncolored χ := by
    rw [EdgeGraph.mem_uncolored, F.firstEdge_eq_getElem hF.nonempty]
    have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    exact ⟨(hF.leaf_edges_mem _ (List.getElem_mem hpos)).1, hF.first_uncolored⟩
  exact Finset.card_erase_add_one hmem

/-! ### Color-count bounds for `multiVizing` -/

/-- Exact `rotateChain` color-count bound for any nodup edge list `es ⊆ G.edges` with `χ es[0] = none`:
each edge `es[t]` (`t + 1 < es.length`) copies `χ es[t + 1]`, and `es[es.length - 1]` becomes `none`,
so `colorCount (rotateChain χ es) γ ≤ colorCount χ γ` even without checking `step_miss`! -/
theorem colorCount_rotateChain_le [DecidableEq E] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {es : List E} (hnodup : es.Nodup) (hne : es ≠ [])
    (hmem : ∀ e ∈ es, e ∈ G.edges) (γ : ℕ) :
    EdgeGraph.colorCount G (EdgeGraph.rotateChain χ es) γ ≤ EdgeGraph.colorCount G χ γ := by
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hidx_get : ∀ {t : ℕ} (ht : t < es.length), es.idxOf? es[t] = some t := by
    intro t ht
    rw [List.idxOf?_eq_some_iff]
    refine ⟨ht, by simp, fun j hj heq => ?_⟩
    have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, ht⟩) heq
    have hval : j = t := by simpa using congrArg Fin.val hfin
    omega
  let φ : E → E := fun e =>
    match es.idxOf? e with
    | some t => if ht : t + 1 < es.length then es[t + 1]'ht else e
    | none => e
  have hφ_lt : ∀ {t : ℕ} (ht : t + 1 < es.length), φ (es[t]'(by omega)) = es[t + 1]'ht := by
    intro t ht; simp only [φ, hidx_get (by omega : t < es.length), ht, ↓reduceDIte]
  have hφ_not : ∀ {e : E}, e ∉ es → φ e = e := by
    intro e he; simp only [φ, List.idxOf?_eq_none_iff.mpr he]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, EdgeGraph.mem_colorClass] at he ⊢
    by_cases hm : e ∈ es
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hm
      by_cases hlt : t + 1 < es.length
      · rw [hφ_lt hlt]
        rw [EdgeGraph.rotateChain_getElem_lt χ hnodup hlt] at he
        exact ⟨hmem _ (List.getElem_mem hlt), he.2⟩
      · have hteq : t = es.length - 1 := by omega
        subst hteq
        rw [EdgeGraph.rotateChain_getElem_last χ hnodup hne] at he; simp at he
    · rw [EdgeGraph.rotateChain_of_not_mem _ _ hm] at he
      rw [hφ_not hm]
      exact he
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, EdgeGraph.mem_colorClass] at he₁ he₂
    by_cases h1 : e₁ ∈ es <;> by_cases h2 : e₂ ∈ es
    · obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem h1
      obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem h2
      have hlt1 : t₁ + 1 < es.length := by
        by_contra hnot; have hteq : t₁ = es.length - 1 := by omega
        subst hteq; rw [EdgeGraph.rotateChain_getElem_last χ hnodup hne] at he₁; simp at he₁
      have hlt2 : t₂ + 1 < es.length := by
        by_contra hnot; have hteq : t₂ = es.length - 1 := by omega
        subst hteq; rw [EdgeGraph.rotateChain_getElem_last χ hnodup hne] at he₂; simp at he₂
      rw [hφ_lt hlt1, hφ_lt hlt2] at heq
      have hfin := hinj (a₁ := ⟨t₁ + 1, hlt1⟩) (a₂ := ⟨t₂ + 1, hlt2⟩) heq
      have hval : t₁ + 1 = t₂ + 1 := by simpa using congrArg Fin.val hfin
      have ht_eq : t₁ = t₂ := by omega
      subst ht_eq; rfl
    · obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem h1
      have hlt1 : t₁ + 1 < es.length := by
        by_contra hnot; have hteq : t₁ = es.length - 1 := by omega
        subst hteq; rw [EdgeGraph.rotateChain_getElem_last χ hnodup hne] at he₁; simp at he₁
      rw [hφ_lt hlt1, hφ_not h2] at heq
      exact absurd (heq ▸ List.getElem_mem hlt1) h2
    · obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem h2
      have hlt2 : t₂ + 1 < es.length := by
        by_contra hnot; have hteq : t₂ = es.length - 1 := by omega
        subst hteq; rw [EdgeGraph.rotateChain_getElem_last χ hnodup hne] at he₂; simp at he₂
      rw [hφ_not h1, hφ_lt hlt2] at heq
      exact absurd (heq.symm ▸ List.getElem_mem hlt2) h1
    · rw [hφ_not h1, hφ_not h2] at heq; exact heq

/-- Calling `G.multiVizing κ χ F` increases `colorCount · γ` by at most `1` for every color `γ`
(and by `0` for `γ ∉ {F.prime, G.multiVizingColor κ χ F}`). -/
theorem colorCount_multiVizing_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) (γ : ℕ) :
    EdgeGraph.colorCount G (G.multiVizing κ χ F).1 γ ≤
      EdgeGraph.colorCount G χ γ +
        if γ = F.prime ∨ γ = G.multiVizingColor κ χ F then 1 else 0 := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hrot_le : ∀ (χ' : E → Option ℕ) (i : ℕ) (hi : i < F.leaves.length),
      EdgeGraph.colorCount G (EdgeGraph.rotateMultiFan χ' F i) γ ≤ EdgeGraph.colorCount G χ' γ := by
    intro χ' i hi
    have hvc := hF.parentChain_isValidRotationChain hi
    exact colorCount_rotateChain_le hvc.es_nodup hvc.nonempty
      (fun e he => by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
        exact (hvc.edges_mem t ht).1) γ
  by_cases htriv : F.IsTrivial G κ χ
  · simp only [EdgeGraph.multiVizing, htriv, ↓reduceIte, hk1, ↓reduceDIte]
    have h1 := colorCount_update_some G (EdgeGraph.rotateMultiFan χ F (F.leaves.length - 1))
      (F.leaves[F.leaves.length - 1]'hk1).edge (G.multiVizingColor κ χ F) γ
    have h2 := hrot_le χ (F.leaves.length - 1) hk1
    split_ifs at h1 ⊢ <;> omega
  · obtain ⟨hj1, _⟩ := G.multiVizingRepeatIndex_spec hF htriv
    have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF htriv
    have hne_cα : G.multiVizingColor κ χ F ≠ F.prime := multiVizingColor_ne_prime hF htriv
    have hAlt := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
    have hflip := colorCount_flipPath_le hne_cα (fun e he => hP_spec.1.1.edges_mem he)
      hP_spec.1.1.nodup hAlt γ
    simp only [EdgeGraph.multiVizing, htriv, ↓reduceIte, hj, ↓reduceDIte]
    set χ₁ := flipPath χ F.prime (G.multiVizingColor κ χ F) (G.multiVizingPath κ χ F)
    have hstep : ∀ (i : ℕ) (hi : i < F.leaves.length),
        EdgeGraph.colorCount G
          (Function.update (EdgeGraph.rotateMultiFan χ₁ F i) (F.leaves[i]'hi).edge
            (some (G.multiVizingColor κ χ F))) γ ≤
        EdgeGraph.colorCount G χ γ +
          if γ = F.prime ∨ γ = G.multiVizingColor κ χ F then 1 else 0 := by
      intro i hi
      have h1 := colorCount_update_some G (EdgeGraph.rotateMultiFan χ₁ F i)
        (F.leaves[i]'hi).edge (G.multiVizingColor κ χ F) γ
      have h2 := hrot_le χ₁ i hi
      by_cases hγ1 : γ = F.prime
      · subst γ
        simp only [hne_cα.symm, ↓reduceIte, true_or] at h1 ⊢
        split_ifs at hflip <;> omega
      · by_cases hγ2 : γ = G.multiVizingColor κ χ F
        · subst γ
          simp only [hγ1, false_and, ↓reduceIte, or_true] at hflip h1 ⊢
          omega
        · simp only [hγ1, hγ2, false_and, or_self, ↓reduceIte] at hflip h1 ⊢
          omega
    by_cases hy : G.multiVizingPathEnd κ χ F ≠ (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).vertex
    · rw [ite_eq_left_iff.mpr fun h => absurd hy h]
      exact hstep _ hj
    · rw [ite_eq_right_iff.mpr fun h => absurd h hy, dite_eq_left_of_eq_true (eq_true hk1)]
      exact hstep _ hk1

/-- Tighter `colorCount` bound for `G.multiVizing` on an even-length path (used in Case 1 and
Case 2' of multigraph `Update-Path`): only `G.multiVizingColor κ χ F` can increase (by `+1`). -/
theorem colorCount_multiVizing_even_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    (heven : (G.multiVizingPath κ χ F).length % 2 = 0) (γ : ℕ) :
    EdgeGraph.colorCount G (G.multiVizing κ χ F).1 γ ≤
      EdgeGraph.colorCount G χ γ + if γ = G.multiVizingColor κ χ F then 1 else 0 := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  obtain ⟨hj1, _⟩ := G.multiVizingRepeatIndex_spec hF hnt
  have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
  obtain ⟨hP_spec, hP_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF hnt
  have hne_cα : G.multiVizingColor κ χ F ≠ F.prime := multiVizingColor_ne_prime hF hnt
  have hAlt := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hflip := colorCount_flipPath_le hne_cα (fun e he => hP_spec.1.1.edges_mem he)
    hP_spec.1.1.nodup hAlt γ
  have hodd_false : ¬ ((G.multiVizingPath κ χ F).length % 2 = 1) := by omega
  simp only [hodd_false, and_false, ↓reduceIte, Nat.add_zero] at hflip
  have hrot_le : ∀ (χ' : E → Option ℕ) (i : ℕ) (hi : i < F.leaves.length),
      EdgeGraph.colorCount G (EdgeGraph.rotateMultiFan χ' F i) γ ≤ EdgeGraph.colorCount G χ' γ := by
    intro χ' i hi
    have hvc := hF.parentChain_isValidRotationChain hi
    exact colorCount_rotateChain_le hvc.es_nodup hvc.nonempty
      (fun e he => by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
        exact (hvc.edges_mem t ht).1) γ
  simp only [EdgeGraph.multiVizing, hnt, ↓reduceIte, hj, ↓reduceDIte]
  set χ₁ := flipPath χ F.prime (G.multiVizingColor κ χ F) (G.multiVizingPath κ χ F)
  by_cases hy : G.multiVizingPathEnd κ χ F ≠ (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).vertex
  · rw [ite_eq_left_iff.mpr fun h => absurd hy h]
    dsimp only
    have h1 := colorCount_update_some G (EdgeGraph.rotateMultiFan χ₁ F (G.multiVizingRepeatIndex κ χ F))
      (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).edge (G.multiVizingColor κ χ F) γ
    have h2 := hrot_le χ₁ _ hj
    omega
  · rw [ite_eq_right_iff.mpr fun h => absurd h hy, dite_eq_left_of_eq_true (eq_true hk1)]
    dsimp only
    have h1 := colorCount_update_some G (EdgeGraph.rotateMultiFan χ₁ F (F.leaves.length - 1))
      (F.leaves[F.leaves.length - 1]'hk1).edge (G.multiVizingColor κ χ F) γ
    have h2 := hrot_le χ₁ _ hk1
    omega

/-! ### Specifications of `multiVizingAt` (`m = 0` and `m > 0`) -/

/-- Specification of `multiVizingAt` when `P[0]` has been uncolored (`c ∈ G.miss κ χ₁ F.center`,
the `m = 0` corner case of Case 1, `build-ufans.tex:156–158`): rotates along `F.parentChain j` and
sets `e_j ← c`. See `corrections/paper.md`, "`Update-Path`, Case 1". -/
theorem multiVizingAt_spec_truncZero [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {e₀ : E} (he₀_col : χ e₀ = some (G.multiVizingColor κ χ F)) (he₀_none : χ₁ e₀ = none)
    (hagree_chain : ∀ e ∈ F.parentChainEdges (G.multiVizingRepeatIndex κ χ F), χ₁ e = χ e)
    (hmiss_sub : ∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ₁ l.vertex)
    (hmiss_u : F.prime ∈ G.miss κ χ₁ F.center)
    (hc_miss : G.multiVizingColor κ χ F ∈ G.miss κ χ₁ F.center) :
    let c := G.multiVizingColor κ χ F
    let res := multiVizingAt G κ χ₁ F
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ 2 * G.deg F.center + μ + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → res.1 e = χ₁ e) ∧
    res.1 e₀ = none ∧
    F.prime ∈ G.miss κ res.1 F.center ∧
    (∀ γ, EdgeGraph.colorCount G res.1 γ ≤
      EdgeGraph.colorCount G χ₁ γ + if γ = c then 1 else 0) ∧
    (∀ z d, d ∈ G.miss κ χ₁ z → d ∉ G.miss κ res.1 z →
      (z = F.center ∧ d = c) ∨ ∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) := by
  obtain ⟨hj1, hcj⟩ := G.multiVizingRepeatIndex_spec hF hnt
  set c := G.multiVizingColor κ χ F
  set j := G.multiVizingRepeatIndex κ χ F
  have hj : j < F.leaves.length := by omega
  have hrc : multiRepeatColor F = c := multiRepeatColor_eq hnt
  have hri : multiRepeatIndex F = j := multiRepeatIndex_eq hnt
  have hres_eq : multiVizingAt G κ χ₁ F =
      (Function.update (EdgeGraph.rotateMultiFan χ₁ F j) (F.leaves[j]'hj).edge (some c),
        F.leaves.length * F.lastColors.card + (F.parentChain j).length + 1) := by
    simp only [multiVizingAt, hrc, hri, hc_miss, ↓reduceIte, hj, ↓reduceDIte]
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hvc0 := hF.parentChain_isValidRotationChain hj
  have helen := F.parentChainEdges_length hp hj
  have hvlen := F.parentChainVertices_length hp hj
  have hspec_ch := F.parentChain_spec hp hj
  -- Every edge on `parentChainEdges j` keeps its color under `χ₁`, and leaves keep their `C_r`.
  have hvc1 : G.IsValidRotationChain κ χ₁ F.center (F.parentChainVertices j) (F.parentChainEdges j) := by
    refine ⟨hvc0.nonempty, hvc0.length_eq, hvc0.center_not_mem, hvc0.ws_nodup, hvc0.edges_mem, ?_, ?_⟩
    · rw [hagree_chain _ (List.getElem_mem _)]; exact hvc0.first_uncolored
    · intro t ht
      rw [hagree_chain _ (List.getElem_mem ht)]
      have ht' : t + 1 < (F.parentChain j).length := by rwa [helen] at ht
      obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
      rw [F.parentChainEdges_getElem hp hj ht, F.parentChainVertices_getElem hp hj (by omega)]
      obtain ⟨_, d, hd_mem, hd_eq⟩ := hF.parent_spec ((F.parentChain j)[t + 1]'ht') hr1 hpos1
      have hr0 : (F.parentChain j)[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hj
      exact ⟨d, hd_eq, hmiss_sub _ (List.getElem_mem hr0) (by simpa [hpar] using hd_mem)⟩
  have hch_last : (F.parentChain j)[(F.parentChain j).length - 1]'(by
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega) = j := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil j)]; exact F.parentChain_getLast j
  have helast_eq : (F.parentChainEdges j).getLast hvc1.nonempty = (F.leaves[j]'hj).edge := by
    rw [List.getLast_eq_getElem hvc1.nonempty,
      F.parentChainEdges_getElem hp hj (by have := List.length_pos_iff.mpr hvc1.nonempty; omega)]
    have hidx : (F.parentChain j)[(F.parentChainEdges j).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega) = j := by simpa [helen] using hch_last
    simp only [hidx]
  have hwlast_eq : (F.parentChainVertices j)[(F.parentChainVertices j).length - 1]'(by
      have := List.length_pos_iff.mpr hvc1.nonempty; omega) = (F.leaves[j]'hj).vertex := by
    rw [F.parentChainVertices_getElem hp hj (by have := List.length_pos_iff.mpr hvc1.nonempty; omega)]
    have hidx : (F.parentChain j)[(F.parentChainVertices j).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega) = j := by simpa [hvlen] using hch_last
    simp only [hidx]
  have hfirst_eq : (F.parentChainEdges j)[0]'(List.length_pos_iff.mpr hvc1.nonempty) =
      F.firstEdge hF.nonempty := by
    rw [F.parentChainEdges_getElem hp hj (List.length_pos_iff.mpr hvc1.nonempty),
      F.firstEdge_eq_getElem hF.nonempty]
    have h0 : (F.parentChain j)[0]'(by rw [← helen]; exact List.length_pos_iff.mpr hvc1.nonempty) = 0 := by
      rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil j)]; exact hspec_ch.1
    simp only [h0]
  have hc_vj1 : c ∈ G.miss κ χ₁
      ((F.parentChainVertices j)[(F.parentChainVertices j).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega)) := by
    rw [hwlast_eq]; exact hmiss_sub _ (List.getElem_mem hj) hcj
  obtain ⟨hext, _, hrem⟩ := hvc1.update_rotateChain_spec hχ₁ hc_miss hc_vj1
  rw [helast_eq, hfirst_eq] at hext
  rw [helast_eq] at hrem
  -- `e₀` cannot lie on `parentChainEdges j` (nor equal `F.leaves[j].edge`), since `χ e₀ = some c`
  -- while `χ₁ e₀ = none` and `hagree_chain` holds!
  have he₀_not_ch : e₀ ∉ F.parentChainEdges j := by
    intro hmem
    have h1 := hagree_chain e₀ hmem
    rw [he₀_none, he₀_col] at h1; simp at h1
  have he₀_ne_ej : e₀ ≠ (F.leaves[j]'hj).edge := fun h =>
    he₀_not_ch (h ▸ helast_eq ▸ List.getLast_mem hvc1.nonempty)
  have hne_cα : c ≠ F.prime := multiVizingColor_ne_prime hF hnt
  -- Cost bound: `F.leaves.length * μ + |parentChain j| + 1 ≤ 2 * deg(u) + μ + 1`.
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hlast_card : F.lastColors.card = μ := by
    rw [F.lastColors_eq_getElem hF.nonempty]; exact hF.leaf_colors_card _ (List.getElem_mem hk1)
  have hscan_le : F.leaves.length * F.lastColors.card ≤ G.deg F.center - 1 + μ := by
    rw [hlast_card]
    have hmul := hF.length_sub_one_mul_le_deg_sub_one hχ
    have hsplit : F.leaves.length * μ = (F.leaves.length - 1) * μ + μ := by
      have : F.leaves.length = (F.leaves.length - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
    omega
  have hch_len : (F.parentChain j).length ≤ G.deg F.center := by
    have h1 := F.parentChain_length_le hp hj
    have h2 := hF.length_le_deg
    omega
  dsimp only
  rw [hres_eq]
  dsimp only
  refine ⟨hext, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hrot_none : EdgeGraph.rotateMultiFan χ₁ F j (F.leaves[j]'hj).edge = none := by
      rw [← helast_eq]; exact EdgeGraph.rotateChain_getLast χ₁ hvc1.es_nodup hvc1.nonempty
    rw [EdgeGraph.update_some_card_uncolored (hF.leaf_edges_mem _ (List.getElem_mem hj)).1 hrot_none c]
    exact hvc1.rotateChain_card_uncolored
  · intro e heF
    have hnot_ch : e ∉ F.parentChainEdges j := fun hmem => by
      obtain ⟨r, _, hr, rfl⟩ := hF.mem_parentChainEdges_exists hj hmem
      exact heF (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
    have hne_ej : e ≠ (F.leaves[j]'hj).edge := fun h =>
      heF (h ▸ by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    rw [Function.update_of_ne hne_ej, EdgeGraph.rotateMultiFan,
      EdgeGraph.rotateChain_of_not_mem _ _ hnot_ch]
  · rw [Function.update_of_ne he₀_ne_ej, EdgeGraph.rotateMultiFan,
      EdgeGraph.rotateChain_of_not_mem _ _ he₀_not_ch, he₀_none]
  · by_contra hnot
    rcases hrem F.center F.prime hmiss_u hnot with ⟨_, hce⟩ | ⟨hcv, _⟩ | ⟨t, ht, hcv, _⟩
    · exact hne_cα hce.symm
    · exact hvc1.center_not_mem (hcv ▸ List.getElem_mem (by have := hvc1.length_eq; omega))
    · exact hvc1.center_not_mem (hcv ▸ List.getElem_mem (by have := hvc1.length_eq; omega))
  · intro γ
    have h1 := colorCount_update_some G (EdgeGraph.rotateMultiFan χ₁ F j)
      (F.leaves[j]'hj).edge c γ
    have h2 : EdgeGraph.colorCount G (EdgeGraph.rotateMultiFan χ₁ F j) γ =
        EdgeGraph.colorCount G χ₁ γ := hvc1.rotateChain_colorCount γ
    omega
  · intro z d hd hd'
    rcases hrem z d hd hd' with ⟨rfl, rfl⟩ | ⟨hz, rfl⟩ | ⟨t, ht, hzw, hde⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hwlast_eq] at hz
      exact Or.inr ⟨F.leaves[j]'hj, List.getElem_mem hj, hz, hcj⟩
    · have ht' : t + 1 < (F.parentChain j).length := by rwa [helen] at ht
      obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
      rw [hagree_chain _ (List.getElem_mem ht)] at hde
      rw [F.parentChainEdges_getElem hp hj ht] at hde
      rw [F.parentChainVertices_getElem hp hj (by omega)] at hzw
      obtain ⟨_, d₀, hd₀_mem, hd₀_eq⟩ := hF.parent_spec ((F.parentChain j)[t + 1]'ht') hr1 hpos1
      rw [hde] at hd₀_eq
      have hdeq : d = d₀ := Option.some.inj hd₀_eq
      subst hdeq
      have hr0 : (F.parentChain j)[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hj
      exact Or.inr ⟨F.leaves[(F.parentChain j)[t]'(by omega)]'hr0,
        List.getElem_mem hr0, hzw, by simpa [hpar] using hd₀_mem⟩

/-- Specification of `multiVizingAt` in the normal regime (`m > 0`, where `c ∉ G.miss κ χ₁ F.center`
and `F` remains a valid non-trivial multigraph Vizing fan under `χ₁`):
`multiVizingAt G κ χ₁ F = G.multiVizing κ χ₁ F`, extends `χ₁` to `F.firstEdge`, and removes no
color of `miss_χ(w)` at the truncated endpoint `w = vs[m]`. -/
theorem multiVizingAt_spec_truncPos [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    (hF₁ : G.IsMultiVizingFan κ μ χ₁ F) (hnt₁ : ¬ F.IsTrivial G κ χ₁)
    {P : List E} {vs : List V} {y : V}
    (hP : G.IsMaxAltPathFrom κ χ F.prime (G.multiVizingColor κ χ F) F.center y P)
    (hw : G.WalkVertices P vs)
    {m : ℕ} (hm0 : 0 < m) (hm : m < P.length)
    (hQ_eq : G.multiVizingPath κ χ₁ F = P.take m)
    (hy₁ : G.multiVizingPathEnd κ χ₁ F = vs[m]'(by rw [hw.1]; omega)) :
    let res := multiVizingAt G κ χ₁ F
    res = G.multiVizing κ χ₁ F ∧
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ 2 * G.deg F.center + μ + m + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → e ∉ P.take m → res.1 e = χ₁ e) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∈ G.miss κ χ₁ z → d ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (z = F.center ∧ d = F.prime)) := by
  have hcol_eq : G.multiVizingColor κ χ₁ F = G.multiVizingColor κ χ F :=
    (multiRepeatColor_eq hnt₁).symm.trans (multiRepeatColor_eq hnt)
  obtain ⟨hQ_spec, _, hc_not_u1, hc_Icc, hα_Icc⟩ := G.multiVizingPath_spec hχ₁ hF₁ hnt₁
  have hrc_not : multiRepeatColor F ∉ G.miss κ χ₁ F.center := by
    rw [multiRepeatColor_eq hnt₁]; exact hc_not_u1
  have hres_eq : multiVizingAt G κ χ₁ F = G.multiVizing κ χ₁ F := by
    simp only [multiVizingAt, hrc_not, ↓reduceIte]
  have hvspec := G.multiVizing_spec hχ₁ hF₁
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hAlt := (hP.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hvl := hw.1
  have hboth_not_miss : F.prime ∉ G.miss κ χ (vs[m]'(by omega)) ∧
      G.multiVizingColor κ χ F ∉ G.miss κ χ (vs[m]'(by omega)) := by
    have hstep_prev := hw.2 (m - 1) (by omega)
    have hstep_curr := hw.2 m hm
    have hcol_prev := hAlt (m - 1) (by omega)
    have hcol_curr := hAlt m hm
    have hv_prev : vs[m]'(by omega) ∈ G.ends P[m - 1] := by
      rw [hstep_prev.2]
      have hidx : m - 1 + 1 = m := by omega
      simp only [hidx]; exact Sym2.mem_mk_right _ _
    have hv_curr : vs[m]'(by omega) ∈ G.ends P[m] := by
      rw [hstep_curr.2]; exact Sym2.mem_mk_left _ _
    by_cases hpar : m % 2 = 0
    · have hodd : (m - 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte] at hcol_prev
      simp only [hpar, ↓reduceIte] at hcol_curr
      exact ⟨EdgeGraph.not_mem_miss_of_color hstep_prev.1 hv_prev hcol_prev,
        EdgeGraph.not_mem_miss_of_color hstep_curr.1 hv_curr hcol_curr⟩
    · have heven : (m - 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte] at hcol_prev
      simp only [hpar, ↓reduceIte] at hcol_curr
      exact ⟨EdgeGraph.not_mem_miss_of_color hstep_curr.1 hv_curr hcol_curr,
        EdgeGraph.not_mem_miss_of_color hstep_prev.1 hv_prev hcol_prev⟩
  have hQ_len : (G.multiVizingPath κ χ₁ F).length = m := by
    rw [hQ_eq, List.length_take]; omega
  dsimp only
  refine ⟨hres_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact hvspec.1
  · rw [hres_eq, ← hQ_len]; exact hvspec.2.1
  · rw [hres_eq]; exact card_uncolored_multiVizing hχ₁ hF₁
  · intro e heF heQ
    rw [hres_eq]
    exact multiVizing_eq_of_not_mem hF₁ heF (hQ_eq ▸ heQ)
  · intro z d hd hd₁ hd'
    rw [hres_eq] at hd'
    rcases hvspec.2.2.2 z d hd₁ hd' with
      ⟨l, hl, rfl, hdl⟩ | ⟨htriv₁, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, hnot_flip⟩
    · exact Or.inl ⟨l, hl, rfl, hdl⟩
    · exact absurd htriv₁ hnt₁
    · exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨_, _, hd_ab⟩ := hQ_spec.mem_sdiff_miss_flipPath hχ₁ hα_Icc hc_Icc hd₁ hnot_flip
      rw [hy₁] at hd
      rcases hd_ab with rfl | rfl
      · exact absurd hd hboth_not_miss.1
      · rw [hcol_eq] at hd
        exact absurd hd hboth_not_miss.2

end Vizing
