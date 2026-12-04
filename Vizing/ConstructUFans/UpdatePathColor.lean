module

public import Vizing.ConstructUFans.UpdatePathTrunc

/-!
# Color-count bounds for `vizing` and `vizingAt` (Section 7.2)

This file proves bounds on `EdgeGraph.colorCount G χ γ = |{e ∈ G.edges | χ e = some γ}|` under:
* single-edge uncoloring and coloring (`colorCount_update_none`, `colorCount_update_some`),
* fan rotation and trivial extension (`colorCount_rotateFan`, `colorCount_extendTrivialFan`),
* alternating-path flipping (`colorCount_flipPath_le`),
* `G.vizing` (`colorCount_vizing_le`) and `vizingAt` (`colorCount_vizingAt_truncZero`,
  `colorCount_vizingAt_truncPos`).

These bounds are used in Claim 7.12 (bounding the number `m'_α` of `α`-colored edges throughout
`Reduce-U-Edges`) and in the interface corollary for Claim 7.15 (bounding `m'_γ` for every color
`γ` in `Construct-U-Fans`).
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

theorem colorCount_update_none [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ)
    (e₀ : E) (γ : ℕ) :
    EdgeGraph.colorCount G (Function.update χ e₀ none) γ ≤ EdgeGraph.colorCount G χ γ := by
  refine Finset.card_le_card fun e he => ?_
  rw [EdgeGraph.mem_colorClass] at he ⊢
  by_cases h : e = e₀
  · subst h; simp at he
  · rw [Function.update_of_ne h] at he; exact he

theorem colorCount_update_some [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ)
    (e₀ : E) (c : ℕ) (γ : ℕ) :
    EdgeGraph.colorCount G (Function.update χ e₀ (some c)) γ ≤
      EdgeGraph.colorCount G χ γ + if γ = c then 1 else 0 := by
  have hsub : (G.edges.filter fun e => Function.update χ e₀ (some c) e = some γ) ⊆
      (if γ = c then insert e₀ (G.edges.filter fun e => χ e = some γ)
       else G.edges.filter fun e => χ e = some γ) := by
    intro e he
    rw [Finset.mem_filter] at he
    by_cases h : e = e₀
    · subst h
      simp only [Function.update_self, Option.some.injEq] at he
      have hγc : γ = c := he.2.symm
      simp [hγc]
    · rw [Function.update_of_ne h] at he
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr he)
      · exact Finset.mem_filter.mpr he
  calc EdgeGraph.colorCount G (Function.update χ e₀ (some c)) γ
      ≤ (if γ = c then insert e₀ (G.edges.filter fun e => χ e = some γ)
         else G.edges.filter fun e => χ e = some γ).card := Finset.card_le_card hsub
    _ ≤ EdgeGraph.colorCount G χ γ + if γ = c then 1 else 0 := by
        split_ifs
        · exact Finset.card_insert_le _ _
        · simp [EdgeGraph.colorCount, EdgeGraph.colorClass]

theorem colorCount_rotateFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i < F.leaves.length) (γ : ℕ) :
    EdgeGraph.colorCount G (EdgeGraph.rotateFan χ F i) γ ≤ EdgeGraph.colorCount G χ γ := by
  classical
  let φ : E → E := fun e =>
    match F.leafEdges.idxOf? e with
    | some r =>
      if hr : r < i ∧ r + 1 < F.leaves.length then F.leaves[r + 1].edge else e
    | none => e
  have hmem_idx : ∀ {r : ℕ} (hr : r < F.leaves.length),
      F.leafEdges.idxOf? F.leaves[r].edge = some r := by
    intro r hr
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by simpa [VizingFan.leafEdges] using hr, by simp [VizingFan.leafEdges], fun j hj => ?_⟩
    simp only [VizingFan.leafEdges, List.getElem_map]
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
    have hfin := hinj (a₁ := ⟨j, by simpa [VizingFan.leafEdges] using (by omega : j < F.leaves.length)⟩)
      (a₂ := ⟨r, by simpa [VizingFan.leafEdges] using hr⟩) (by simpa [VizingFan.leafEdges] using heq)
    have hval : j = r := by simpa using congrArg Fin.val hfin
    omega
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, EdgeGraph.mem_colorClass] at he ⊢
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hidx := hmem_idx hr
      by_cases hri : r < i
      · have hr1 : r + 1 < F.leaves.length := by omega
        have hrot := EdgeGraph.rotateFan_leafEdge_lt hF hri hr
        rw [hrot] at he
        simp only [φ, hidx, hri, hr1, and_self, ↓reduceDIte]
        exact ⟨(hF.leaf_edges_mem _ (List.getElem_mem hr1)).1,
          (hF.chain_color r hr1).trans he.2⟩
      · by_cases hreq : r = i
        · subst hreq
          rw [EdgeGraph.rotateFan_leafEdge_eq hF hr] at he; simp at he
        · have hir : i < r := by omega
          have hrot := EdgeGraph.rotateFan_leafEdge_gt hF hir hr
          rw [hrot] at he
          have hnot : ¬ (r < i ∧ r + 1 < F.leaves.length) := by omega
          simp only [φ, hidx, hnot, ↓reduceDIte]
          exact he
    · have hnone : F.leafEdges.idxOf? e = none := List.idxOf?_eq_none_iff.mpr hfe
      rw [EdgeGraph.rotateFan_of_not_mem _ _ _ hfe] at he
      simp only [φ, hnone]
      exact he
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, EdgeGraph.mem_colorClass] at he₁ he₂
    have hnot_i : ∀ {e : E}, EdgeGraph.rotateFan χ F i e = some γ →
        F.leafEdges.idxOf? e ≠ some i := by
      intro e hc hidx
      have hi_mem : e = F.leaves[i].edge := by
        have h1 := (List.idxOf?_eq_some_iff.mp hidx).2.1
        simpa [VizingFan.leafEdges] using h1.symm
      rw [hi_mem, EdgeGraph.rotateFan_leafEdge_eq hF hi] at hc
      simp at hc
    have hinj_e := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
    rcases Option.eq_none_or_eq_some (F.leafEdges.idxOf? e₁) with h1 | ⟨r₁, h1⟩ <;>
    rcases Option.eq_none_or_eq_some (F.leafEdges.idxOf? e₂) with h2 | ⟨r₂, h2⟩
    · simp only [φ, h1, h2] at heq; exact heq
    · have hr₂ : r₂ < F.leaves.length := by
        have := (List.idxOf?_eq_some_iff.mp h2).1; simpa [VizingFan.leafEdges] using this
      by_cases hlt₂ : r₂ < i ∧ r₂ + 1 < F.leaves.length
      · simp only [φ, h1, h2, hlt₂, and_self, ↓reduceDIte] at heq
        have hmem1 : e₁ ∈ F.leafEdges := by
          rw [heq, VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hlt₂.2, rfl⟩
        exact absurd hmem1 (List.idxOf?_eq_none_iff.mp h1)
      · simp only [φ, h1, h2, hlt₂, ↓reduceDIte] at heq; exact heq
    · have hr₁ : r₁ < F.leaves.length := by
        have := (List.idxOf?_eq_some_iff.mp h1).1; simpa [VizingFan.leafEdges] using this
      by_cases hlt₁ : r₁ < i ∧ r₁ + 1 < F.leaves.length
      · simp only [φ, h1, h2, hlt₁, and_self, ↓reduceDIte] at heq
        have hmem2 : e₂ ∈ F.leafEdges := by
          rw [← heq, VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hlt₁.2, rfl⟩
        exact absurd hmem2 (List.idxOf?_eq_none_iff.mp h2)
      · simp only [φ, h1, h2, hlt₁, ↓reduceDIte] at heq; exact heq
    · have hr₁ : r₁ < F.leaves.length := by
        have := (List.idxOf?_eq_some_iff.mp h1).1; simpa [VizingFan.leafEdges] using this
      have hr₂ : r₂ < F.leaves.length := by
        have := (List.idxOf?_eq_some_iff.mp h2).1; simpa [VizingFan.leafEdges] using this
      have he₁_eq : e₁ = F.leaves[r₁].edge := by
        have := (List.idxOf?_eq_some_iff.mp h1).2.1; simpa [VizingFan.leafEdges] using this.symm
      have he₂_eq : e₂ = F.leaves[r₂].edge := by
        have := (List.idxOf?_eq_some_iff.mp h2).2.1; simpa [VizingFan.leafEdges] using this.symm
      have hne₁ : r₁ ≠ i := fun h => hnot_i he₁.2 (h ▸ h1)
      have hne₂ : r₂ ≠ i := fun h => hnot_i he₂.2 (h ▸ h2)
      by_cases hlt₁ : r₁ < i ∧ r₁ + 1 < F.leaves.length <;>
      by_cases hlt₂ : r₂ < i ∧ r₂ + 1 < F.leaves.length
      · simp only [φ, h1, h2, hlt₁, hlt₂, and_self, ↓reduceDIte] at heq
        have hfin := hinj_e (a₁ := ⟨r₁ + 1, by simpa [VizingFan.leafEdges] using hlt₁.2⟩)
          (a₂ := ⟨r₂ + 1, by simpa [VizingFan.leafEdges] using hlt₂.2⟩)
          (by simpa [VizingFan.leafEdges] using heq)
        have hreq : r₁ = r₂ := by have := congrArg Fin.val hfin; dsimp at this; omega
        subst hreq; exact he₁_eq.trans he₂_eq.symm
      · simp only [φ, h1, h2, hlt₁, hlt₂, and_self, ↓reduceDIte] at heq
        rw [he₂_eq] at heq
        have hfin := hinj_e (a₁ := ⟨r₁ + 1, by simpa [VizingFan.leafEdges] using hlt₁.2⟩)
          (a₂ := ⟨r₂, by simpa [VizingFan.leafEdges] using hr₂⟩)
          (by simpa [VizingFan.leafEdges] using heq)
        have hreq : r₁ + 1 = r₂ := by simpa using congrArg Fin.val hfin
        omega
      · simp only [φ, h1, h2, hlt₁, hlt₂, and_self, ↓reduceDIte] at heq
        rw [he₁_eq] at heq
        have hfin := hinj_e (a₁ := ⟨r₁, by simpa [VizingFan.leafEdges] using hr₁⟩)
          (a₂ := ⟨r₂ + 1, by simpa [VizingFan.leafEdges] using hlt₂.2⟩)
          (by simpa [VizingFan.leafEdges] using heq)
        have hreq : r₁ = r₂ + 1 := by simpa using congrArg Fin.val hfin
        omega
      · simp only [φ, h1, h2, hlt₁, hlt₂, ↓reduceDIte] at heq; exact heq

theorem colorCount_extendTrivialFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) (γ : ℕ) :
    EdgeGraph.colorCount G (EdgeGraph.extendTrivialFan χ F) γ ≤
      EdgeGraph.colorCount G χ γ + if γ = F.lastColor then 1 else 0 := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  rw [EdgeGraph.extendTrivialFan_eq_update_rotate hF]
  exact le_trans (colorCount_update_some G _ _ _ γ)
    (Nat.add_le_add_right (colorCount_rotateFan hF (by omega) γ) _)

private theorem card_range_parity (n : ℕ) :
    ((Finset.range n).filter fun i => i % 2 = 0).card = (n + 1) / 2 ∧
    ((Finset.range n).filter fun i => i % 2 = 1).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hnot : n ∉ Finset.range n := Finset.notMem_range_self
    have hnot0 : n ∉ (Finset.range n).filter (fun i => i % 2 = 0) :=
      fun h => hnot (Finset.mem_filter.mp h).1
    have hnot1 : n ∉ (Finset.range n).filter (fun i => i % 2 = 1) :=
      fun h => hnot (Finset.mem_filter.mp h).1
    by_cases hp : n % 2 = 0
    · have hp1 : n % 2 ≠ 1 := by omega
      constructor
      · simp only [hp, ↓reduceIte, Finset.card_insert_of_notMem hnot0, ih.1]; omega
      · simp only [hp1, ↓reduceIte, ih.2]; omega
    · have hp1 : n % 2 = 1 := by omega
      constructor
      · simp only [hp, ↓reduceIte, ih.1]; omega
      · simp only [hp1, ↓reduceIte, Finset.card_insert_of_notMem hnot1, ih.2]; omega

/-- Exact `EdgeGraph.colorCount` bound from flipping an alternating path `P` with `AltColors χ c α P`. -/
theorem colorCount_flipPath_le [DecidableEq E] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {α c : ℕ} (hne : c ≠ α) {P : List E}
    (hmem : ∀ e ∈ P, e ∈ G.edges) (hnodup : P.Nodup)
    (hAlt : EdgeGraph.AltColors χ c α P) (γ : ℕ) :
    EdgeGraph.colorCount G (flipPath χ α c P) γ ≤
      EdgeGraph.colorCount G χ γ + if γ = α ∧ P.length % 2 = 1 then 1 else 0 := by
  have hPsub : P.toFinset ⊆ G.edges := fun e he => hmem e (List.mem_toFinset.mp he)
  have hsplit : ∀ (χ' : E → Option ℕ),
      EdgeGraph.colorCount G χ' γ =
        (P.toFinset.filter fun e => χ' e = some γ).card +
        ((G.edges \ P.toFinset).filter fun e => χ' e = some γ).card := by
    intro χ'
    rw [EdgeGraph.colorCount, EdgeGraph.colorClass, ← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨he, hc⟩
        by_cases h : e ∈ P.toFinset
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨⟨he, h⟩, hc⟩
      · rintro (⟨h, hc⟩ | ⟨⟨he, _⟩, hc⟩)
        · exact ⟨hPsub h, hc⟩
        · exact ⟨he, hc⟩
    · exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have hout : ((G.edges \ P.toFinset).filter fun e => flipPath χ α c P e = some γ) =
      ((G.edges \ P.toFinset).filter fun e => χ e = some γ) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset]
    constructor <;> rintro ⟨⟨he, hnot⟩, hc⟩
    · rw [flipPath_of_not_mem _ _ _ hnot] at hc; exact ⟨⟨he, hnot⟩, hc⟩
    · rw [flipPath_of_not_mem _ _ _ hnot]; exact ⟨⟨he, hnot⟩, hc⟩
  rw [hsplit (flipPath χ α c P), hsplit χ, hout]
  suffices h : (P.toFinset.filter fun e => flipPath χ α c P e = some γ).card ≤
      (P.toFinset.filter fun e => χ e = some γ).card + if γ = α ∧ P.length % 2 = 1 then 1 else 0 by
    omega
  have hcard_idx : ∀ (q : E → Prop) [DecidablePred q],
      (P.toFinset.filter q).card =
        ((Finset.range P.length).filter fun i => ∃ hi : i < P.length, q P[i]).card := by
    intro q _
    refine Finset.card_bij (fun e he => P.idxOf e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, List.mem_toFinset] at he
      rw [Finset.mem_filter, Finset.mem_range]
      have hlt := List.idxOf_lt_length_of_mem he.1
      exact ⟨hlt, hlt, by rw [List.getElem_idxOf hlt]; exact he.2⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter, List.mem_toFinset] at he₁ he₂
      have h1 := List.idxOf_lt_length_of_mem he₁.1
      have h2 := List.idxOf_lt_length_of_mem he₂.1
      have hget : P[P.idxOf e₁]'h1 = P[P.idxOf e₂]'h2 := by simp [heq]
      rwa [List.getElem_idxOf h1, List.getElem_idxOf h2] at hget
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨_, hi', hq⟩ := hi
      refine ⟨P[i], Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi'), hq⟩, ?_⟩
      exact List.Nodup.idxOf_getElem hnodup i hi'
  classical
  rw [hcard_idx, hcard_idx]
  have hflip_alt : ∀ (i : ℕ) (hi : i < P.length),
      flipPath χ α c P P[i] = some (if i % 2 = 0 then α else c) := by
    intro i hi
    rw [flipPath_of_mem _ _ _ (List.getElem_mem hi), hAlt i hi]
    split_ifs
    · exact swapColor_some_right α c
    · exact swapColor_some_left α c
  by_cases hγα : γ = α
  · subst γ
    have hlhs : ((Finset.range P.length).filter fun i => ∃ hi : i < P.length,
        flipPath χ α c P P[i] = some α) =
        (Finset.range P.length).filter fun i => i % 2 = 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, _, hc⟩
        rw [hflip_alt i hi] at hc
        split_ifs at hc with hpar
        · exact ⟨hi, hpar⟩
        · exact absurd (Option.some.inj hc) hne
      · rintro ⟨hi, hpar⟩
        exact ⟨hi, hi, by rw [hflip_alt i hi]; simp [hpar]⟩
    have hrhs : ((Finset.range P.length).filter fun i => ∃ hi : i < P.length,
        χ P[i] = some α) =
        (Finset.range P.length).filter fun i => i % 2 = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, _, hc⟩
        rw [hAlt i hi] at hc
        split_ifs at hc with hpar
        · exact absurd (Option.some.inj hc) hne
        · omega
      · rintro ⟨hi, hpar⟩
        refine ⟨hi, hi, ?_⟩
        rw [hAlt i hi]
        have hne0 : i % 2 ≠ 0 := by omega
        simp [hne0]
    rw [hlhs, hrhs, (card_range_parity P.length).1, (card_range_parity P.length).2]
    split_ifs <;> omega
  · by_cases hγc : γ = c
    · subst γ
      have hlhs : ((Finset.range P.length).filter fun i => ∃ hi : i < P.length,
          flipPath χ α c P P[i] = some c) =
          (Finset.range P.length).filter fun i => i % 2 = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, _, hc⟩
          rw [hflip_alt i hi] at hc
          split_ifs at hc with hpar
          · exact absurd (Option.some.inj hc).symm hne
          · omega
        · rintro ⟨hi, hpar⟩
          refine ⟨hi, hi, ?_⟩
          rw [hflip_alt i hi]
          have hne0 : i % 2 ≠ 0 := by omega
          simp [hne0]
      have hrhs : ((Finset.range P.length).filter fun i => ∃ hi : i < P.length,
          χ P[i] = some c) =
          (Finset.range P.length).filter fun i => i % 2 = 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, _, hc⟩
          rw [hAlt i hi] at hc
          split_ifs at hc with hpar
          · exact ⟨hi, hpar⟩
          · exact absurd (Option.some.inj hc).symm hne
        · rintro ⟨hi, hpar⟩
          exact ⟨hi, hi, by rw [hAlt i hi]; simp [hpar]⟩
      rw [hlhs, hrhs, (card_range_parity P.length).1, (card_range_parity P.length).2]
      omega
    · have hlhs : ((Finset.range P.length).filter fun i => ∃ hi : i < P.length,
          flipPath χ α c P P[i] = some γ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨hi_lt, _, hc⟩ := hi
        rw [hflip_alt i hi_lt] at hc
        split_ifs at hc
        · exact hγα (Option.some.inj hc).symm
        · exact hγc (Option.some.inj hc).symm
      rw [hlhs]; simp

/-- Calling `G.vizing κ χ F` increases `EdgeGraph.colorCount G · γ` by at most `1` for every color `γ`
(and by `0` for `γ ∉ {F.prime, F.lastColor}`). -/
theorem colorCount_vizing_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (γ : ℕ) :
    EdgeGraph.colorCount G (G.vizing κ χ F).1 γ ≤
      EdgeGraph.colorCount G χ γ + if γ = F.prime ∨ γ = F.lastColor then 1 else 0 := by
  by_cases htriv : F.IsTrivial G κ χ
  · have hv : (G.vizing κ χ F).1 = EdgeGraph.extendTrivialFan χ F := by
      simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
    rw [hv]
    have hle := colorCount_extendTrivialFan hF γ
    split_ifs at hle ⊢ <;> omega
  · obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF htriv
    have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, hP0⟩ := EdgeGraph.vizingPath_spec hχ hF htriv
    have hne_cα : F.lastColor ≠ F.prime := by
      rw [← hcj]; exact hF.init_color_ne_prime hj1
    have hAlt := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
    have hflip_cnt := colorCount_flipPath_le hne_cα (fun e he => hP_spec.1.1.edges_mem he)
      hP_spec.1.1.nodup hAlt γ
    have hα_Icc : F.prime ∈ Finset.Icc 1 κ :=
      Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF.prime_miss).1
    have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
      rw [← hcj]
      exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hj_lt))).1
    set P := G.vizingPath κ χ F
    set χ₁ := flipPath χ F.prime F.lastColor P
    have hfan_not_in_P : ∀ (r : ℕ) (hr : r + 1 < F.leaves.length), r ≠ EdgeGraph.repeatIndex F →
        F.leaves[r + 1].edge ∉ P := by
      intro r hr hrne hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have hcr := hF.chain_color r hr
      have hcP := hAlt i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP
      split_ifs at h
      · exact hrne (hF.init_color_inj hχ hr hj1 (h.trans hcj.symm))
      · exact hF.init_color_ne_prime hr h
    have hfirst_not_in_P : (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ∉ P := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have hcP := hAlt i hi; rw [heq, hF.first_uncolored] at hcP; simp at hcP
    have hck_miss_u1 : F.lastColor ∈ G.miss κ χ₁ F.center := by
      rw [hP_spec.miss_flipPath_start_of_miss_left hχ hck_Icc hP_ne hF.prime_miss]
      exact Finset.mem_insert_self _ _
    by_cases hy : G.vizingPathEnd κ χ F ≠ F.leaves[EdgeGraph.repeatIndex F].vertex
    · have hv : (G.vizing κ χ F).1 = EdgeGraph.extendTrivialFan χ₁
          ⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ := by
        simp only [EdgeGraph.vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
        exact congrArg Prod.fst (ite_eq_left_iff.mpr fun h => absurd hy h)
      rw [hv]
      let Fpref : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩
      have hpref_len : Fpref.leaves.length = EdgeGraph.repeatIndex F + 1 := by
        simp [Fpref, Nat.min_eq_left (by omega : EdgeGraph.repeatIndex F + 1 ≤ F.leaves.length)]
      have hpref_ne : Fpref.leaves ≠ [] := by
        intro hnil; have := congrArg List.length hnil; rw [hpref_len] at this; simp at this
      have hpref_last : Fpref.lastColor = F.lastColor := by
        rw [Fpref.lastColor_eq_getElem hpref_ne]
        simp only [Fpref, hpref_len, Nat.add_sub_cancel, List.getElem_take]; exact hcj
      have hFpref : G.IsVizingFan κ χ₁ Fpref := by
        refine ⟨hpref_ne,
          fun h => hF.center_not_mem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) h),
          hF.leaves_nodup.sublist (List.Sublist.map _ (List.take_sublist _ _)),
          hck_miss_u1, ?_, fun l hl => hF.leaf_edges_mem l (List.mem_of_mem_take hl), ?_, ?_,
          Or.inl (hpref_last ▸ hck_miss_u1)⟩
        · intro l hl
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
          have hr' : r ≤ EdgeGraph.repeatIndex F := by rw [hpref_len] at hr; omega
          simp only [Fpref, List.getElem_take]
          have horig := hF.leaf_color_miss F.leaves[r] (List.getElem_mem (by omega))
          by_contra hnot
          obtain ⟨_, hv_end, hc_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc horig hnot
          rcases hv_end with hvc | hvy
          · exact hF.center_not_mem (hvc ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
          · by_cases hrj : r = EdgeGraph.repeatIndex F
            · subst hrj; exact hy hvy.symm
            · rcases hc_ab with hcα | hcck
              · exact hF.init_color_ne_prime (by omega) hcα
              · exact hrj (hF.init_color_inj hχ (by omega) hj1 (hcck.trans hcj.symm))
        · simp only [Fpref, List.getElem_take]
          change flipPath χ F.prime F.lastColor P F.leaves[0].edge = none
          rw [flipPath_of_not_mem _ _ _ hfirst_not_in_P]; exact hF.first_uncolored
        · intro r hr; rw [hpref_len] at hr; simp only [Fpref, List.getElem_take]
          change flipPath χ F.prime F.lastColor P F.leaves[r + 1].edge = some F.leaves[r].color
          rw [flipPath_of_not_mem _ _ _ (hfan_not_in_P r (by omega) (by omega))]
          exact hF.chain_color r (by omega)
      have hext := colorCount_extendTrivialFan hFpref γ
      rw [hpref_last] at hext
      change EdgeGraph.colorCount G (EdgeGraph.extendTrivialFan χ₁ Fpref) γ ≤ _
      have hlt : EdgeGraph.colorCount G (EdgeGraph.extendTrivialFan χ₁ Fpref) γ ≤
          EdgeGraph.colorCount G χ γ + (if γ = F.prime ∧ P.length % 2 = 1 then 1 else 0) +
          (if γ = F.lastColor then 1 else 0) := by omega
      by_cases h1 : γ = F.prime
      · subst γ; simp only [hne_cα.symm, ↓reduceIte, true_or] at hlt ⊢; split_ifs at hlt <;> omega
      · by_cases h2 : γ = F.lastColor
        · subst γ; simp only [h1, false_and, ↓reduceIte, or_true] at hlt ⊢; omega
        · simp only [h1, h2, false_and, or_self, ↓reduceIte] at hlt ⊢; omega
    · push Not at hy
      let j := EdgeGraph.repeatIndex F
      let lj := F.leaves[j]'hj_lt
      let Fmod : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
      have hv : (G.vizing κ χ F).1 = EdgeGraph.extendTrivialFan χ₁ Fmod := by
        have hny : ¬ (G.vizingPathEnd κ χ F ≠ F.leaves[j].vertex) := not_not.mpr hy
        simp only [EdgeGraph.vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
        exact congrArg Prod.fst (ite_eq_right_iff.mpr fun h => absurd h hny)
      rw [hv]
      have hmod_len : Fmod.leaves.length = F.leaves.length := by simp [Fmod]
      have hmod_ne : Fmod.leaves ≠ [] := by
        intro hnil; have := congrArg List.length hnil; rw [hmod_len, List.length_nil] at this
        exact hF.nonempty (List.eq_nil_of_length_eq_zero this)
      have hmod_verts : Fmod.leafVertices = F.leafVertices := by
        refine List.ext_getElem (by simp [VizingFan.leafVertices, Fmod]) fun r hr1 hr2 => ?_
        simp only [VizingFan.leafVertices, List.getElem_map, Fmod]
        by_cases hrj : r = j
        · subst hrj; simp [lj]
        · simp [List.getElem_set_ne (Ne.symm hrj)]
      have hmod_edges : ∀ (s : ℕ) (hs : s < F.leaves.length),
          (Fmod.leaves[s]'(by rw [hmod_len]; exact hs)).edge = F.leaves[s].edge := by
        intro s hs; simp only [Fmod]
        by_cases hsj : s = j
        · subst hsj; simp [lj]
        · rw [List.getElem_set_ne (Ne.symm hsj)]
      have hmod_last : Fmod.lastColor = F.lastColor := by
        rw [Fmod.lastColor_eq_getElem hmod_ne, F.lastColor_eq_getElem hF.nonempty]
        simp only [Fmod, hmod_len]
        have hne_jl : j ≠ F.leaves.length - 1 := by omega
        rw [List.getElem_set_ne hne_jl]
      have hej1_color1 : χ₁ F.leaves[j + 1].edge = some F.prime := by
        have hpos : 0 < P.length := List.length_pos_iff.mpr hP_ne
        have hmem : F.leaves[j + 1].edge ∈ P := hP0 ▸ List.getElem_mem hpos
        change flipPath χ F.prime F.lastColor P F.leaves[j + 1].edge = some F.prime
        rw [flipPath_of_mem _ _ _ hmem, hF.chain_color j hj1, hcj, swapColor_some_right]
      have hα_miss_vj1 : F.prime ∈ G.miss κ χ₁ lj.vertex := by
        have hck_vj : F.lastColor ∈ G.miss κ χ lj.vertex :=
          hcj ▸ hF.leaf_color_miss F.leaves[j] (List.getElem_mem hj_lt)
        rw [← hy] at hck_vj ⊢
        change F.prime ∈ G.miss κ (flipPath χ F.prime F.lastColor P) _
        rw [← flipPath_reverse]
        exact hP_spec.reverse.miss_flipPath_start_mem_left hχ hα_Icc hck_vj
      have hFmod : G.IsVizingFan κ χ₁ Fmod := by
        refine ⟨hmod_ne, hmod_verts ▸ hF.center_not_mem, hmod_verts ▸ hF.leaves_nodup,
          hck_miss_u1, ?_, ?_, ?_, ?_, Or.inl (hmod_last ▸ hck_miss_u1)⟩
        · intro l hl
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
          rw [hmod_len] at hr; simp only [Fmod]
          by_cases hrj : r = j
          · subst hrj; simp [hα_miss_vj1]
          · rw [List.getElem_set_ne (Ne.symm hrj)]
            have hv_ne_u : F.leaves[r].vertex ≠ F.center := fun h =>
              hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
            have hv_ne_y : F.leaves[r].vertex ≠ G.vizingPathEnd κ χ F := by
              rw [hy]; intro h
              have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
              have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafVertices] using hr⟩)
                (a₂ := ⟨j, by simpa [VizingFan.leafVertices] using hj_lt⟩)
                (by simpa [VizingFan.leafVertices] using h)
              exact hrj (by simpa using congrArg Fin.val hfin)
            rw [hP_spec.miss_flipPath_of_ne hv_ne_u hv_ne_y]
            exact hF.leaf_color_miss F.leaves[r] (List.getElem_mem hr)
        · intro l hl
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
          have hrF : r < F.leaves.length := by rw [← hmod_len]; exact hr
          simp only [Fmod]
          by_cases hrj : r = j
          · subst r; simp only [List.getElem_set_self]
            exact hF.leaf_edges_mem F.leaves[j] (List.getElem_mem hj_lt)
          · rw [List.getElem_set_ne (Ne.symm hrj)]
            exact hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hrF)
        · rw [hmod_edges 0 (List.length_pos_iff.mpr hF.nonempty)]
          change flipPath χ F.prime F.lastColor P F.leaves[0].edge = none
          rw [flipPath_of_not_mem _ _ _ hfirst_not_in_P]; exact hF.first_uncolored
        · intro r hr; rw [hmod_len] at hr; rw [hmod_edges (r + 1) hr]
          by_cases hrj : r = j
          · subst hrj; simp only [Fmod, List.getElem_set_self]; exact hej1_color1
          · simp only [Fmod, List.getElem_set_ne (Ne.symm hrj)]
            change flipPath χ F.prime F.lastColor P F.leaves[r + 1].edge = some F.leaves[r].color
            rw [flipPath_of_not_mem _ _ _ (hfan_not_in_P r hr hrj)]
            exact hF.chain_color r hr
      have hext := colorCount_extendTrivialFan hFmod γ
      rw [hmod_last] at hext
      have hlt : EdgeGraph.colorCount G (EdgeGraph.extendTrivialFan χ₁ Fmod) γ ≤
          EdgeGraph.colorCount G χ γ + (if γ = F.prime ∧ P.length % 2 = 1 then 1 else 0) +
          (if γ = F.lastColor then 1 else 0) := by omega
      by_cases h1 : γ = F.prime
      · subst γ; simp only [hne_cα.symm, ↓reduceIte, true_or] at hlt ⊢; split_ifs at hlt <;> omega
      · by_cases h2 : γ = F.lastColor
        · subst γ; simp only [h1, false_and, ↓reduceIte, or_true] at hlt ⊢; omega
        · simp only [h1, h2, false_and, or_self, ↓reduceIte] at hlt ⊢; omega

/-- Tighter `EdgeGraph.colorCount` bound for `vizing` on an even-length path (used in Case 1 of
`Update-Path`, where `m` is even and uncoloring `e₁` cancels the `+1` on `F.lastColor`!):
for every `γ ≠ F.lastColor`, `EdgeGraph.colorCount G (G.vizing κ χ F).1 γ ≤ EdgeGraph.colorCount G χ γ`. -/
theorem colorCount_vizing_even_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (htriv : ¬ F.IsTrivial G κ χ)
    (heven : (G.vizingPath κ χ F).length % 2 = 0) (γ : ℕ) :
    EdgeGraph.colorCount G (G.vizing κ χ F).1 γ ≤
      EdgeGraph.colorCount G χ γ + if γ = F.lastColor then 1 else 0 := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF htriv
  have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
  obtain ⟨hP_spec, hP_ne, hP0⟩ := EdgeGraph.vizingPath_spec hχ hF htriv
  have hne_cα : F.lastColor ≠ F.prime := by
    rw [← hcj]; exact hF.init_color_ne_prime hj1
  have hAlt := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hflip_cnt := colorCount_flipPath_le hne_cα (fun e he => hP_spec.1.1.edges_mem he)
    hP_spec.1.1.nodup hAlt γ
  have hodd_false : ¬ ((G.vizingPath κ χ F).length % 2 = 1) := by omega
  simp only [hodd_false, and_false, ↓reduceIte, Nat.add_zero] at hflip_cnt
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF.prime_miss).1
  have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
    rw [← hcj]
    exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hj_lt))).1
  set P := G.vizingPath κ χ F
  set χ₁ := flipPath χ F.prime F.lastColor P
  have hfan_not_in_P : ∀ (r : ℕ) (hr : r + 1 < F.leaves.length), r ≠ EdgeGraph.repeatIndex F →
      F.leaves[r + 1].edge ∉ P := by
    intro r hr hrne hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hcr := hF.chain_color r hr
    have hcP := hAlt i hi; rw [heq, hcr] at hcP
    have h := Option.some.inj hcP
    split_ifs at h
    · exact hrne (hF.init_color_inj hχ hr hj1 (h.trans hcj.symm))
    · exact hF.init_color_ne_prime hr h
  have hfirst_not_in_P : (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ∉ P := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hcP := hAlt i hi; rw [heq, hF.first_uncolored] at hcP; simp at hcP
  have hck_miss_u1 : F.lastColor ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hck_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  -- Note: on an even-length path `P`, the last edge of `P` has color `α`, so `c_k` is missing at `y`,
  -- wait: `y` could still be `v_j`, so handle both `y ≠ v_j` and `y = v_j`.
  by_cases hy : G.vizingPathEnd κ χ F ≠ F.leaves[EdgeGraph.repeatIndex F].vertex
  · have hv : (G.vizing κ χ F).1 = EdgeGraph.extendTrivialFan χ₁
        ⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ := by
      simp only [EdgeGraph.vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
      exact congrArg Prod.fst (ite_eq_left_iff.mpr fun h => absurd hy h)
    rw [hv]
    let Fpref : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩
    have hpref_len : Fpref.leaves.length = EdgeGraph.repeatIndex F + 1 := by
      simp [Fpref, Nat.min_eq_left (by omega : EdgeGraph.repeatIndex F + 1 ≤ F.leaves.length)]
    have hpref_ne : Fpref.leaves ≠ [] := by
      intro hnil; have := congrArg List.length hnil; rw [hpref_len] at this; simp at this
    have hpref_last : Fpref.lastColor = F.lastColor := by
      rw [Fpref.lastColor_eq_getElem hpref_ne]
      simp only [Fpref, hpref_len, Nat.add_sub_cancel, List.getElem_take]; exact hcj
    have hFpref : G.IsVizingFan κ χ₁ Fpref := by
      refine ⟨hpref_ne,
        fun h => hF.center_not_mem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) h),
        hF.leaves_nodup.sublist (List.Sublist.map _ (List.take_sublist _ _)),
        hck_miss_u1, ?_, fun l hl => hF.leaf_edges_mem l (List.mem_of_mem_take hl), ?_, ?_,
        Or.inl (hpref_last ▸ hck_miss_u1)⟩
      · intro l hl
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        have hr' : r ≤ EdgeGraph.repeatIndex F := by rw [hpref_len] at hr; omega
        simp only [Fpref, List.getElem_take]
        have horig := hF.leaf_color_miss F.leaves[r] (List.getElem_mem (by omega))
        by_contra hnot
        obtain ⟨_, hv_end, hc_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc horig hnot
        rcases hv_end with hvc | hvy
        · exact hF.center_not_mem (hvc ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
        · by_cases hrj : r = EdgeGraph.repeatIndex F
          · subst hrj; exact hy hvy.symm
          · rcases hc_ab with hcα | hcck
            · exact hF.init_color_ne_prime (by omega) hcα
            · exact hrj (hF.init_color_inj hχ (by omega) hj1 (hcck.trans hcj.symm))
      · simp only [Fpref, List.getElem_take]
        change flipPath χ F.prime F.lastColor P F.leaves[0].edge = none
        rw [flipPath_of_not_mem _ _ _ hfirst_not_in_P]; exact hF.first_uncolored
      · intro r hr; rw [hpref_len] at hr; simp only [Fpref, List.getElem_take]
        change flipPath χ F.prime F.lastColor P F.leaves[r + 1].edge = some F.leaves[r].color
        rw [flipPath_of_not_mem _ _ _ (hfan_not_in_P r (by omega) (by omega))]
        exact hF.chain_color r (by omega)
    have hext := colorCount_extendTrivialFan hFpref γ
    rw [hpref_last] at hext
    change EdgeGraph.colorCount G (EdgeGraph.extendTrivialFan χ₁ Fpref) γ ≤ _
    omega
  · push Not at hy
    let j := EdgeGraph.repeatIndex F
    let lj := F.leaves[j]'hj_lt
    let Fmod : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
    have hv : (G.vizing κ χ F).1 = EdgeGraph.extendTrivialFan χ₁ Fmod := by
      have hny : ¬ (G.vizingPathEnd κ χ F ≠ F.leaves[j].vertex) := not_not.mpr hy
      simp only [EdgeGraph.vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
      exact congrArg Prod.fst (ite_eq_right_iff.mpr fun h => absurd h hny)
    rw [hv]
    have hmod_len : Fmod.leaves.length = F.leaves.length := by simp [Fmod]
    have hmod_ne : Fmod.leaves ≠ [] := by
      intro hnil; have := congrArg List.length hnil; rw [hmod_len, List.length_nil] at this
      exact hF.nonempty (List.eq_nil_of_length_eq_zero this)
    have hmod_verts : Fmod.leafVertices = F.leafVertices := by
      refine List.ext_getElem (by simp [VizingFan.leafVertices, Fmod]) fun r hr1 hr2 => ?_
      simp only [VizingFan.leafVertices, List.getElem_map, Fmod]
      by_cases hrj : r = j
      · subst hrj; simp [lj]
      · simp [List.getElem_set_ne (Ne.symm hrj)]
    have hmod_edges : ∀ (s : ℕ) (hs : s < F.leaves.length),
        (Fmod.leaves[s]'(by rw [hmod_len]; exact hs)).edge = F.leaves[s].edge := by
      intro s hs; simp only [Fmod]
      by_cases hsj : s = j
      · subst hsj; simp [lj]
      · rw [List.getElem_set_ne (Ne.symm hsj)]
    have hmod_last : Fmod.lastColor = F.lastColor := by
      rw [Fmod.lastColor_eq_getElem hmod_ne, F.lastColor_eq_getElem hF.nonempty]
      simp only [Fmod, hmod_len]
      have hne_jl : j ≠ F.leaves.length - 1 := by omega
      rw [List.getElem_set_ne hne_jl]
    have hej1_color1 : χ₁ F.leaves[j + 1].edge = some F.prime := by
      have hpos : 0 < P.length := List.length_pos_iff.mpr hP_ne
      have hmem : F.leaves[j + 1].edge ∈ P := hP0 ▸ List.getElem_mem hpos
      change flipPath χ F.prime F.lastColor P F.leaves[j + 1].edge = some F.prime
      rw [flipPath_of_mem _ _ _ hmem, hF.chain_color j hj1, hcj, swapColor_some_right]
    have hα_miss_vj1 : F.prime ∈ G.miss κ χ₁ lj.vertex := by
      have hck_vj : F.lastColor ∈ G.miss κ χ lj.vertex :=
        hcj ▸ hF.leaf_color_miss F.leaves[j] (List.getElem_mem hj_lt)
      rw [← hy] at hck_vj ⊢
      change F.prime ∈ G.miss κ (flipPath χ F.prime F.lastColor P) _
      rw [← flipPath_reverse]
      exact hP_spec.reverse.miss_flipPath_start_mem_left hχ hα_Icc hck_vj
    have hFmod : G.IsVizingFan κ χ₁ Fmod := by
      refine ⟨hmod_ne, hmod_verts ▸ hF.center_not_mem, hmod_verts ▸ hF.leaves_nodup,
        hck_miss_u1, ?_, ?_, ?_, ?_, Or.inl (hmod_last ▸ hck_miss_u1)⟩
      · intro l hl
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        rw [hmod_len] at hr; simp only [Fmod]
        by_cases hrj : r = j
        · subst hrj; simp [hα_miss_vj1]
        · rw [List.getElem_set_ne (Ne.symm hrj)]
          have hv_ne_u : F.leaves[r].vertex ≠ F.center := fun h =>
            hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
          have hv_ne_y : F.leaves[r].vertex ≠ G.vizingPathEnd κ χ F := by
            rw [hy]; intro h
            have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
            have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafVertices] using hr⟩)
              (a₂ := ⟨j, by simpa [VizingFan.leafVertices] using hj_lt⟩)
              (by simpa [VizingFan.leafVertices] using h)
            exact hrj (by simpa using congrArg Fin.val hfin)
          rw [hP_spec.miss_flipPath_of_ne hv_ne_u hv_ne_y]
          exact hF.leaf_color_miss F.leaves[r] (List.getElem_mem hr)
      · intro l hl
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        have hrF : r < F.leaves.length := by rw [← hmod_len]; exact hr
        simp only [Fmod]
        by_cases hrj : r = j
        · subst r; simp only [List.getElem_set_self]
          exact hF.leaf_edges_mem F.leaves[j] (List.getElem_mem hj_lt)
        · rw [List.getElem_set_ne (Ne.symm hrj)]
          exact hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hrF)
      · rw [hmod_edges 0 (List.length_pos_iff.mpr hF.nonempty)]
        change flipPath χ F.prime F.lastColor P F.leaves[0].edge = none
        rw [flipPath_of_not_mem _ _ _ hfirst_not_in_P]; exact hF.first_uncolored
      · intro r hr; rw [hmod_len] at hr; rw [hmod_edges (r + 1) hr]
        by_cases hrj : r = j
        · subst hrj; simp only [Fmod, List.getElem_set_self]; exact hej1_color1
        · simp only [Fmod, List.getElem_set_ne (Ne.symm hrj)]
          change flipPath χ F.prime F.lastColor P F.leaves[r + 1].edge = some F.leaves[r].color
          rw [flipPath_of_not_mem _ _ _ (hfan_not_in_P r hr hrj)]
          exact hF.chain_color r hr
    have hext := colorCount_extendTrivialFan hFmod γ
    rw [hmod_last] at hext
    omega

end Vizing
