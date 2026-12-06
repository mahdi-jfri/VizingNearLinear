module

public import Vizing.Coloring.UAvoid
public import Vizing.Multi.MultiUAvoid

/-!
# Agreement of simple-graph and multigraph Vizing fans and rotation at `μ = 1`

This file proves the fan-level and rotation-level agreement between Definition 4.1
(`Vizing/Coloring/VizingFan.lean`) and Definition A.2 (`Vizing/Multi/MultiVizingFan.lean`) when
`μ = 1`:

* `VizingFan.toMulti` and `MultiVizingFan.toSimple`: conversions between simple-graph and
  multigraph Vizing fans (`c_i ↔ {c_i}`, `p(i) = i - 1`), with `F.toMulti.toSimple = F`.
* `EdgeGraph.IsMultiVizingFan.one_parent_eq`: for any proper partial coloring `χ` and any
  multigraph Vizing fan with `μ = 1`, the parent map is forced to be `p(i) = i - 1` for all
  `0 < i < k`.
* `EdgeGraph.isMultiVizingFan_toMulti_iff` and `EdgeGraph.IsMultiVizingFan.toSimple_isVizingFan`:
  exact equivalence between Definition A.2 at `μ = 1` and Definition 4.1.
* `EdgeGraph.rotateMultiFan_toMulti_eq_rotateFan`: pointwise equality of multigraph fan rotation
  and `rotateFan`.

The chain-level and `U`-avoidance agreement theorems are in `Vizing/Multi/SimpleAgreement.lean`.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Conversions between `VizingFan` and `MultiVizingFan` -/

/-- Convert a simple-graph Vizing fan `F` (Definition 4.1) into a multigraph Vizing fan
(Definition A.2) with singleton color sets `{c_i}` and parent map `p(i) = i - 1`. -/
def VizingFan.toMulti (F : VizingFan V E) : MultiVizingFan V E where
  center := F.center
  prime := F.prime
  leaves := F.leaves.mapIdx fun i l => ⟨l.vertex, l.edge, {l.color}, i - 1⟩

/-- Convert a multigraph Vizing fan `F` (with `μ = 1`, i.e., singleton color sets) into a
simple-graph Vizing fan by extracting the unique color of each leaf. -/
def MultiVizingFan.toSimple (F : MultiVizingFan V E) : VizingFan V E where
  center := F.center
  prime := F.prime
  leaves := F.leaves.map fun l =>
    ⟨l.vertex, l.edge, if h : l.colors.Nonempty then l.colors.min' h else 0⟩

@[simp]
theorem VizingFan.toMulti_center (F : VizingFan V E) : F.toMulti.center = F.center := rfl

@[simp]
theorem VizingFan.toMulti_prime (F : VizingFan V E) : F.toMulti.prime = F.prime := rfl

@[simp]
theorem MultiVizingFan.toSimple_center (F : MultiVizingFan V E) : F.toSimple.center = F.center := rfl

@[simp]
theorem MultiVizingFan.toSimple_prime (F : MultiVizingFan V E) : F.toSimple.prime = F.prime := rfl

theorem VizingFan.toMulti_leaves_length (F : VizingFan V E) :
    F.toMulti.leaves.length = F.leaves.length := by
  simp [VizingFan.toMulti]

theorem VizingFan.toMulti_leaves_getElem (F : VizingFan V E) {i : ℕ} (hi : i < F.leaves.length) :
    F.toMulti.leaves[i]'(by rw [F.toMulti_leaves_length]; exact hi) =
      ⟨F.leaves[i].vertex, F.leaves[i].edge, {F.leaves[i].color}, i - 1⟩ := by
  simp [VizingFan.toMulti]

theorem VizingFan.toMulti_leafVertices (F : VizingFan V E) :
    F.toMulti.leafVertices = F.leafVertices := by
  refine List.ext_getElem (by simp [MultiVizingFan.leafVertices, VizingFan.leafVertices,
      VizingFan.toMulti]) fun i hi₁ hi₂ => ?_
  simp [MultiVizingFan.leafVertices, VizingFan.leafVertices, VizingFan.toMulti]

theorem VizingFan.toMulti_leafEdges (F : VizingFan V E) :
    F.toMulti.leafEdges = F.leafEdges := by
  refine List.ext_getElem (by simp [MultiVizingFan.leafEdges, VizingFan.leafEdges,
      VizingFan.toMulti]) fun i hi₁ hi₂ => ?_
  simp [MultiVizingFan.leafEdges, VizingFan.leafEdges, VizingFan.toMulti]

theorem VizingFan.toMulti_lastColors {F : VizingFan V E} (hne : F.leaves ≠ []) :
    F.toMulti.lastColors = {F.lastColor} := by
  have hne' : F.toMulti.leaves ≠ [] := by
    intro h; apply hne; simpa [VizingFan.toMulti] using h
  rw [MultiVizingFan.lastColors_eq_getElem hne', VizingFan.lastColor_eq_getElem hne]
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hne
  have hget := F.toMulti_leaves_getElem (i := F.leaves.length - 1) (by omega)
  have hlen := F.toMulti_leaves_length
  simp only [hlen]
  rw [hget]

theorem VizingFan.toMulti_toSimple (F : VizingFan V E) : F.toMulti.toSimple = F := by
  cases F with | mk u α ls =>
  simp only [VizingFan.toMulti, MultiVizingFan.toSimple, VizingFan.mk.injEq, true_and]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp

theorem MultiVizingFan.toSimple_leaves_length (F : MultiVizingFan V E) :
    F.toSimple.leaves.length = F.leaves.length := by
  simp [MultiVizingFan.toSimple]

theorem MultiVizingFan.toSimple_leafVertices (F : MultiVizingFan V E) :
    F.toSimple.leafVertices = F.leafVertices := by
  simp [MultiVizingFan.toSimple, VizingFan.leafVertices, MultiVizingFan.leafVertices,
    List.map_map, Function.comp_def]

theorem MultiVizingFan.toSimple_leafEdges (F : MultiVizingFan V E) :
    F.toSimple.leafEdges = F.leafEdges := by
  simp [MultiVizingFan.toSimple, VizingFan.leafEdges, MultiVizingFan.leafEdges,
    List.map_map, Function.comp_def]

theorem singleton_of_card_one {s : Finset ℕ} (h : s.card = 1) :
    s = {if hne : s.Nonempty then s.min' hne else 0} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  subst hc
  simp

private theorem parentChainAux_of_pred {leaves : List (MultiFanLeaf V E)}
    (hp : ∀ (r : ℕ) (hr : r < leaves.length), 0 < r → leaves[r].parent = r - 1) :
    ∀ (fuel i : ℕ), i ≤ fuel → i < leaves.length →
      MultiVizingFan.parentChainAux leaves fuel i = List.range (i + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi _
    have hi0 : i = 0 := by omega
    subst hi0
    simp [MultiVizingFan.parentChainAux]
  | succ f ih =>
    intro i hi hlen
    cases i with
    | zero => simp [MultiVizingFan.parentChainAux]
    | succ m =>
      have hcond : 0 < m + 1 ∧ m + 1 < leaves.length := ⟨Nat.zero_lt_succ m, hlen⟩
      simp only [MultiVizingFan.parentChainAux, hcond, and_self, ↓reduceDIte]
      have hpm : (leaves[m + 1]'hlen).parent = m := hp (m + 1) hlen (Nat.zero_lt_succ m)
      rw [hpm, ih m (by omega) (by omega), ← List.range_succ]

theorem MultiVizingFan.parentChain_of_pred {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent = r - 1)
    {i : ℕ} (hi : i < F.leaves.length) :
    F.parentChain i = List.range (i + 1) :=
  parentChainAux_of_pred hp i i (le_refl i) hi

theorem VizingFan.toMulti_parentChain (F : VizingFan V E) {i : ℕ} (hi : i < F.leaves.length) :
    F.toMulti.parentChain i = List.range (i + 1) := by
  refine MultiVizingFan.parentChain_of_pred (fun r hr _ => ?_) (by rw [F.toMulti_leaves_length]; exact hi)
  have hr' : r < F.leaves.length := by rwa [F.toMulti_leaves_length] at hr
  simp [F.toMulti_leaves_getElem hr']

theorem VizingFan.toMulti_parentChainEdges (F : VizingFan V E) {i : ℕ} (hi : i < F.leaves.length) :
    F.toMulti.parentChainEdges i = F.leafEdges.take (i + 1) := by
  have hp : ∀ (r : ℕ) (hr : r < F.toMulti.leaves.length), 0 < r → F.toMulti.leaves[r].parent < r := by
    intro r hr hpos
    have hr' : r < F.leaves.length := by rwa [F.toMulti_leaves_length] at hr
    rw [F.toMulti_leaves_getElem hr']; dsimp only; omega
  have hi' : i < F.toMulti.leaves.length := by rw [F.toMulti_leaves_length]; exact hi
  have hlen1 : (F.toMulti.parentChainEdges i).length = i + 1 := by
    rw [MultiVizingFan.parentChainEdges_length hp hi', F.toMulti_parentChain hi, List.length_range]
  have hlen2 : (F.leafEdges.take (i + 1)).length = i + 1 := by
    simp [VizingFan.leafEdges]; omega
  refine List.ext_getElem (by omega) fun t ht₁ ht₂ => ?_
  rw [MultiVizingFan.parentChainEdges_getElem hp hi' ht₁]
  have ht_lt : t < i + 1 := by omega
  have hch_t : (F.toMulti.parentChain i)[t]'(by rw [F.toMulti_parentChain hi, List.length_range]; exact ht_lt) = t := by
    simp [F.toMulti_parentChain hi]
  simp only [hch_t]
  rw [F.toMulti_leaves_getElem (by omega : t < F.leaves.length)]
  simp [VizingFan.leafEdges]

namespace EdgeGraph

/-! ### Equivalence of Definition A.2 at `μ = 1` and Definition 4.1 -/

/-- For a proper partial coloring `χ` and a multigraph Vizing fan with `μ = 1`, the parent map is
uniquely forced to be `p(i) = i - 1` for every `0 < i < F.leaves.length`. -/
theorem IsMultiVizingFan.one_parent_eq [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ 1 χ F) :
    ∀ (i : ℕ) (hi : i < F.leaves.length), 0 < i → F.leaves[i].parent = i - 1 := by
  have hpinj : ∀ {i₁ i₂ : ℕ} (hi₁ : i₁ < F.leaves.length) (hi₂ : i₂ < F.leaves.length),
      0 < i₁ → 0 < i₂ → F.leaves[i₁].parent = F.leaves[i₂].parent → i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂ hpos₁ hpos₂ hpeq
    obtain ⟨hp₁, c₁, hc₁_mem, hc₁_eq⟩ := hF.parent_spec i₁ hi₁ hpos₁
    obtain ⟨hp₂, c₂, hc₂_mem, hc₂_eq⟩ := hF.parent_spec i₂ hi₂ hpos₂
    have hcard := hF.leaf_colors_card (F.leaves[F.leaves[i₁].parent]'(by omega))
      (List.getElem_mem (by omega))
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard
    have hc₁_eq₀ : c₁ = c₀ := Finset.mem_singleton.mp (hc₀ ▸ hc₁_mem)
    have hc₂_eq₀ : c₂ = c₀ := by
      have : c₂ ∈ (F.leaves[F.leaves[i₁].parent]'(by omega)).colors := by
        simpa [hpeq] using hc₂_mem
      exact Finset.mem_singleton.mp (hc₀ ▸ this)
    subst hc₁_eq₀; subst hc₂_eq₀
    have hm₁ := hF.leaf_edges_mem F.leaves[i₁] (List.getElem_mem hi₁)
    have hm₂ := hF.leaf_edges_mem F.leaves[i₂] (List.getElem_mem hi₂)
    have hu₁ : F.center ∈ G.ends F.leaves[i₁].edge := by rw [hm₁.2]; exact Sym2.mem_mk_left _ _
    have hu₂ : F.center ∈ G.ends F.leaves[i₂].edge := by rw [hm₂.2]; exact Sym2.mem_mk_left _ _
    have hedge := hχ.eq_of_mem_ends_color hm₁.1 hm₂.1 hu₁ hu₂ hc₁_eq hc₂_eq
    have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
    have hfin := hinj (a₁ := ⟨i₁, by simpa [MultiVizingFan.leafEdges] using hi₁⟩)
      (a₂ := ⟨i₂, by simpa [MultiVizingFan.leafEdges] using hi₂⟩)
      (by simpa [MultiVizingFan.leafEdges] using hedge)
    simpa using congrArg Fin.val hfin
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hpos
    have hplt := hF.parent_lt hi hpos
    by_contra hne
    have hq_lt : F.leaves[i].parent + 1 < i := by omega
    have hq_par := ih (F.leaves[i].parent + 1) hq_lt (by omega) (Nat.zero_lt_succ _)
    have heq := hpinj (by omega : F.leaves[i].parent + 1 < F.leaves.length) hi
      (Nat.zero_lt_succ _) hpos (by simpa using hq_par)
    omega

/-- **Equivalence (forward)**: a simple-graph Vizing fan `F` (Definition 4.1) satisfies
Definition A.2 with `μ = 1` iff `F` is a valid simple-graph Vizing fan. -/
theorem isMultiVizingFan_toMulti_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E} :
    G.IsMultiVizingFan κ 1 χ F.toMulti ↔ G.IsVizingFan κ χ F := by
  constructor
  · intro hM
    have hne : F.leaves ≠ [] := by
      intro h; apply hM.nonempty; simp [VizingFan.toMulti, h]
    have hlen := F.toMulti_leaves_length
    have hpar := hM.one_parent_eq hχ
    refine ⟨hne, by rw [← F.toMulti_leafVertices]; exact hM.center_not_mem,
      by rw [← F.toMulti_leafVertices]; exact hM.leaves_nodup,
      hM.prime_miss, ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hsub := hM.leaf_colors_miss (F.toMulti.leaves[i]'(by rw [hlen]; exact hi))
        (List.getElem_mem (by rw [hlen]; exact hi))
      rw [F.toMulti_leaves_getElem hi] at hsub
      exact Finset.singleton_subset_iff.mp hsub
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hm := hM.leaf_edges_mem (F.toMulti.leaves[i]'(by rw [hlen]; exact hi))
        (List.getElem_mem (by rw [hlen]; exact hi))
      rw [F.toMulti_leaves_getElem hi] at hm
      exact hm
    · have h0 := hM.first_uncolored
      have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hne
      have hget0 := F.toMulti_leaves_getElem hpos
      simpa [hget0] using h0
    · intro i hi
      have hi1 : i + 1 < F.toMulti.leaves.length := by rw [hlen]; exact hi
      obtain ⟨_, c, hc_mem, hc_eq⟩ := hM.parent_spec (i + 1) hi1 (Nat.zero_lt_succ i)
      have hpi : F.toMulti.leaves[i + 1].parent = i := by simpa using hpar (i + 1) hi1 (Nat.zero_lt_succ i)
      simp only [hpi] at hc_mem
      rw [F.toMulti_leaves_getElem (by omega : i < F.leaves.length)] at hc_mem
      rw [F.toMulti_leaves_getElem hi] at hc_eq
      have hceq : c = (F.leaves[i]'(by omega)).color := Finset.mem_singleton.mp hc_mem
      exact hceq ▸ hc_eq
    · rcases hM.term_cond with ⟨c, hc⟩ | ⟨i, hi, c, hc⟩
      · rw [F.toMulti_lastColors hne, Finset.mem_inter, Finset.mem_singleton] at hc
        exact Or.inl (hc.1 ▸ hc.2)
      · right
        have hi' : i + 1 < F.leaves.length := by rwa [hlen] at hi
        rw [F.toMulti_lastColors hne, F.toMulti_leaves_getElem (by omega : i < F.leaves.length),
          Finset.mem_inter, Finset.mem_singleton, Finset.mem_singleton] at hc
        exact ⟨i, hi', hc.2.symm.trans hc.1⟩
  · intro hF
    have hne' : F.toMulti.leaves ≠ [] := by
      intro h; apply hF.nonempty; simpa [VizingFan.toMulti] using h
    have hlen := F.toMulti_leaves_length
    refine ⟨hne', by rw [F.toMulti_leafVertices]; exact hF.center_not_mem,
      by rw [F.toMulti_leafVertices]; exact hF.leaves_nodup, hF.prime_miss,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi' : i < F.leaves.length := by rwa [hlen] at hi
      rw [F.toMulti_leaves_getElem hi']
      exact Finset.singleton_subset_iff.mpr (hF.leaf_color_miss _ (List.getElem_mem hi'))
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi' : i < F.leaves.length := by rwa [hlen] at hi
      rw [F.toMulti_leaves_getElem hi']
      exact Finset.card_singleton _
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi' : i < F.leaves.length := by rwa [hlen] at hi
      rw [F.toMulti_leaves_getElem hi']
      exact hF.leaf_edges_mem _ (List.getElem_mem hi')
    · have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
      have hget0 := F.toMulti_leaves_getElem hpos
      change χ (F.toMulti.leaves[0]'(by rw [hlen]; exact hpos)).edge = none
      rw [hget0]
      exact hF.first_uncolored
    · intro i hi hpos
      have hi' : i < F.leaves.length := by rwa [hlen] at hi
      have hget := F.toMulti_leaves_getElem hi'
      have hp_lt : (F.toMulti.leaves[i]'hi).parent < i := by rw [hget]; dsimp only; omega
      refine ⟨hp_lt, (F.leaves[i - 1]'(by omega)).color, ?_, ?_⟩
      · have hp_eq : (F.toMulti.leaves[i]'hi).parent = i - 1 := by rw [hget]
        simp only [hp_eq]
        rw [F.toMulti_leaves_getElem (by omega : i - 1 < F.leaves.length)]
        exact Finset.mem_singleton_self _
      · rw [hget]
        have hch := hF.chain_color (i - 1) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        simpa [hidx] using hch
    · intro i hi
      have hi' : i + 1 < F.leaves.length := by rwa [hlen] at hi
      rw [F.toMulti_leaves_getElem (by omega : i < F.leaves.length)]
      exact Finset.disjoint_singleton_left.mpr (hF.init_color_not_mem_miss hi')
    · intro i j hi hj hij
      have hi' : i + 1 < F.leaves.length := by rwa [hlen] at hi
      have hj' : j + 1 < F.leaves.length := by rwa [hlen] at hj
      rw [F.toMulti_leaves_getElem (by omega : i < F.leaves.length),
        F.toMulti_leaves_getElem (by omega : j < F.leaves.length)]
      exact Finset.disjoint_singleton.mpr fun h => hij (hF.init_color_inj hχ hi' hj' h)
    · rw [F.toMulti_lastColors hF.nonempty]
      rcases hF.term_cond with htriv | ⟨i, hi, hci⟩
      · exact Or.inl ⟨F.lastColor, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, htriv⟩⟩
      · right
        refine ⟨i, by rw [hlen]; exact hi, F.lastColor, ?_⟩
        rw [F.toMulti_leaves_getElem (by omega : i < F.leaves.length), Finset.mem_inter]
        exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton.mpr hci.symm⟩

/-- **Equivalence (backward)**: any multigraph Vizing fan `F` with `μ = 1` projects via `toSimple`
to a valid simple-graph Vizing fan (Definition 4.1). -/
theorem IsMultiVizingFan.toSimple_isVizingFan [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ 1 χ F) : G.IsVizingFan κ χ F.toSimple := by
  have hpar := hF.one_parent_eq hχ
  have hlen := F.toSimple_leaves_length
  have hne : F.toSimple.leaves ≠ [] := by
    intro h; apply hF.nonempty; simpa [MultiVizingFan.toSimple] using h
  refine ⟨hne, by rw [F.toSimple_leafVertices]; exact hF.center_not_mem,
    by rw [F.toSimple_leafVertices]; exact hF.leaves_nodup, hF.prime_miss,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < F.leaves.length := by rwa [hlen] at hi
    have hsing := singleton_of_card_one (hF.leaf_colors_card F.leaves[i] (List.getElem_mem hi'))
    have hsub := hF.leaf_colors_miss F.leaves[i] (List.getElem_mem hi')
    rw [hsing] at hsub
    simpa [MultiVizingFan.toSimple] using Finset.singleton_subset_iff.mp hsub
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < F.leaves.length := by rwa [hlen] at hi
    simpa [MultiVizingFan.toSimple] using hF.leaf_edges_mem F.leaves[i] (List.getElem_mem hi')
  · simpa [MultiVizingFan.toSimple] using hF.first_uncolored
  · intro i hi
    have hi' : i + 1 < F.leaves.length := by rwa [hlen] at hi
    obtain ⟨_, c, hc_mem, hc_eq⟩ := hF.parent_spec (i + 1) hi' (Nat.zero_lt_succ i)
    have hpi : F.leaves[i + 1].parent = i := by simpa using hpar (i + 1) hi' (Nat.zero_lt_succ i)
    simp only [hpi] at hc_mem
    have hsing := singleton_of_card_one (hF.leaf_colors_card _ (List.getElem_mem (by omega : i < F.leaves.length)))
    rw [hsing, Finset.mem_singleton] at hc_mem
    simpa [MultiVizingFan.toSimple, hc_mem] using hc_eq
  · have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hsing_last : F.lastColors = {F.toSimple.lastColor} := by
      rw [F.lastColors_eq_getElem hF.nonempty, F.toSimple.lastColor_eq_getElem hne]
      simpa [MultiVizingFan.toSimple, hlen] using
        singleton_of_card_one (hF.leaf_colors_card _ (List.getElem_mem (by omega : F.leaves.length - 1 < F.leaves.length)))
    rcases hF.term_cond with ⟨c, hc⟩ | ⟨i, hi, c, hc⟩
    · rw [hsing_last, Finset.mem_inter, Finset.mem_singleton] at hc
      exact Or.inl (hc.1 ▸ hc.2)
    · right
      have hsing_i := singleton_of_card_one
        (hF.leaf_colors_card _ (List.getElem_mem (by omega : i < F.leaves.length)))
      rw [hsing_last, hsing_i, Finset.mem_inter, Finset.mem_singleton, Finset.mem_singleton] at hc
      refine ⟨i, by rw [hlen]; exact hi, ?_⟩
      simpa [MultiVizingFan.toSimple] using hc.2.symm.trans hc.1

/-- Multigraph fan rotation agrees pointwise with `rotateFan` on `F.toMulti`. -/
theorem rotateMultiFan_toMulti_eq_rotateFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i < F.leaves.length) :
    rotateMultiFan χ F.toMulti i = rotateFan χ F i := by
  have hch : F.toMulti.parentChainEdges i = F.leafEdges.take (i + 1) :=
    F.toMulti_parentChainEdges hi
  have hnodup_e : F.leafEdges.Nodup := hF.leafEdges_nodup
  have hnodup_take : (F.leafEdges.take (i + 1)).Nodup :=
    hnodup_e.sublist (List.take_sublist _ _)
  have htake_len : (F.leafEdges.take (i + 1)).length = i + 1 := by
    simp [VizingFan.leafEdges]; omega
  funext e
  rw [rotateMultiFan, hch]
  by_cases hmem : e ∈ F.leafEdges.take (i + 1)
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    have ht_i : t ≤ i := by omega
    have hget_e : (F.leafEdges.take (i + 1))[t]'ht = (F.leaves[t]'(by omega)).edge := by
      simp [VizingFan.leafEdges]
    by_cases hlt : t < i
    · rw [rotateChain_getElem_lt χ hnodup_take (by omega : t + 1 < (F.leafEdges.take (i + 1)).length)]
      have hget_e1 : (F.leafEdges.take (i + 1))[t + 1]'(by omega) = (F.leaves[t + 1]'(by omega)).edge := by
        simp [VizingFan.leafEdges]
      rw [hget_e, hget_e1, hF.chain_color t (by omega), rotateFan_leafEdge_lt hF hlt (by omega)]
    · have hteq : t = i := by omega
      subst hteq
      have hlast := rotateChain_getElem_last χ hnodup_take (by
        intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega)
      have hidx_eq : (F.leafEdges.take (t + 1)).length - 1 = t := by omega
      simp only [hidx_eq] at hlast
      rw [hlast, hget_e, rotateFan_leafEdge_eq hF hi]
  · rw [rotateChain_of_not_mem _ _ hmem]
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hir : i < r := by
        by_contra hle
        push Not at hle
        apply hmem
        have hr_take : r < (F.leafEdges.take (i + 1)).length := by omega
        have hget : (F.leafEdges.take (i + 1))[r]'hr_take = F.leaves[r].edge := by
          simp [VizingFan.leafEdges]
        rw [← hget]
        exact List.getElem_mem hr_take
      rw [rotateFan_leafEdge_gt hF hir hr]
    · rw [rotateFan_of_not_mem _ _ _ hfe]

end EdgeGraph

end Vizing
