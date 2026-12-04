module

public import Mathlib.Data.List.Nodup
public import Vizing.Multi.RotationChain

/-!
# Vizing fans for multigraphs and tree rotation (Appendix A.1, Definition A.2)

This file formalizes Definition A.2 and fan rotation (`vizing-for-multi.tex`, lines 16–38) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* **Definition A.2 (`MultiFanLeaf`, `MultiVizingFan`, `IsMultiVizingFan`)**: an `α`-primed
  multigraph Vizing fan `F = (u, α), (v₁, e₁, C₁), …, (v_k, e_k, C_k)` with center `u`, leaves
  `v₁, …, v_k`, missing-color sets `C_i ⊆ miss_χ(v_i)` of size `μ`, and parent map `p(i) < i`
  satisfying `χ(e_i) ∈ C_{p(i)}` for `i > 1`; together with trivial fans (`IsTrivial`).
* **Parent chains (`parentChain`)**: for any leaf index `i < k`, the unique strictly increasing
  chain `0 = i_0 < i_1 < … < i_{ℓ-1} = i` given by iterating `p`.
* **Multigraph fan rotation (`rotateMultiFan`)**: specialization of `rotateChain`
  (`Vizing/Multi/RotationChain.lean`) to `F.parentChain i`, proving properness, freeing `e_i`,
  palette invariance at `u`, newly colored edge characterization, and exact palette removals.
-/

@[expose] public section

namespace Vizing

/-- One leaf entry `(v_i, e_i, C_i)` of a multigraph Vizing fan (Definition A.2, Appendix A.1),
recording the leaf vertex `v_i`, the edge `e_i` between the center `u` and `v_i`, the set
`C_i ⊆ miss_χ(v_i)` of `μ` missing colors, and the parent index `p(i) < i` of item 3 (`0` for
the first leaf `i = 0`). -/
structure MultiFanLeaf (V E : Type*) where
  vertex : V
  edge : E
  colors : Finset ℕ
  parent : ℕ
  deriving DecidableEq

/-- A Vizing fan for a multigraph `F = (u, α), (v₁, e₁, C₁), …, (v_k, e_k, C_k)` (Definition A.2,
Appendix A.1). -/
structure MultiVizingFan (V E : Type*) where
  center : V
  prime : ℕ
  leaves : List (MultiFanLeaf V E)
  deriving DecidableEq

namespace MultiVizingFan

variable {V E : Type*}

/-- The list of leaf vertices `[v₁, …, v_k]` of `F`. -/
def leafVertices (F : MultiVizingFan V E) : List V :=
  F.leaves.map (·.vertex)

/-- The list of fan edges `[e₁, …, e_k]` of `F`. -/
def leafEdges (F : MultiVizingFan V E) : List E :=
  F.leaves.map (·.edge)

/-- The list of leaf color sets `[C₁, …, C_k]` of `F`. -/
def leafColors (F : MultiVizingFan V E) : List (Finset ℕ) :=
  F.leaves.map (·.colors)

/-- All vertices appearing in `F` (its center and leaves). -/
def vertices (F : MultiVizingFan V E) : List V :=
  F.center :: F.leafVertices

/-- The last color set `C_k` of a multigraph Vizing fan (`∅` if `leaves` is empty). -/
def lastColors (F : MultiVizingFan V E) : Finset ℕ :=
  (F.leaves.getLast?.map (·.colors)).getD ∅

/-- The first leaf vertex `v₁` of `F` (when `F.leaves ≠ []`). -/
def firstVertex (F : MultiVizingFan V E) (h : F.leaves ≠ []) : V :=
  (F.leaves.head h).vertex

/-- The first edge `e₁` of `F` (when `F.leaves ≠ []`). -/
def firstEdge (F : MultiVizingFan V E) (h : F.leaves ≠ []) : E :=
  (F.leaves.head h).edge

/-- `F` is *`α`-primed* if its priming color is `α` (Appendix A.1). -/
def IsPrimed (F : MultiVizingFan V E) (α : ℕ) : Prop :=
  F.prime = α

/-- A multigraph Vizing fan `F` is *trivial* if `C_k ∩ miss_χ(u) ≠ ∅` (Appendix A.1). -/
def IsTrivial [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (F : MultiVizingFan V E) : Prop :=
  (F.lastColors ∩ G.miss κ χ F.center).Nonempty

instance [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (F : MultiVizingFan V E) : Decidable (F.IsTrivial G κ χ) :=
  inferInstanceAs (Decidable (F.lastColors ∩ G.miss κ χ F.center).Nonempty)

theorem lastColors_eq_getElem {F : MultiVizingFan V E} (hne : F.leaves ≠ []) :
    F.lastColors = (F.leaves[F.leaves.length - 1]'(by
      have := List.length_pos_iff.mpr hne; omega)).colors := by
  simp [lastColors, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]

theorem firstEdge_eq_getElem {F : MultiVizingFan V E} (hne : F.leaves ≠ []) :
    F.firstEdge hne = (F.leaves[0]'(List.length_pos_iff.mpr hne)).edge := by
  simp [firstEdge, List.head_eq_getElem_zero]

theorem firstVertex_eq_getElem {F : MultiVizingFan V E} (hne : F.leaves ≠ []) :
    F.firstVertex hne = (F.leaves[0]'(List.length_pos_iff.mpr hne)).vertex := by
  simp [firstVertex, List.head_eq_getElem_zero]

/-! ### Parent chains along `p` -/

/-- Auxiliary fuel-bounded construction of the parent chain ending at leaf index `i`. -/
def parentChainAux (leaves : List (MultiFanLeaf V E)) : ℕ → ℕ → List ℕ
  | 0, i => [i]
  | fuel + 1, i =>
    if hi : 0 < i ∧ i < leaves.length then
      parentChainAux leaves fuel (leaves[i]'(hi.2)).parent ++ [i]
    else [i]

/-- The parent chain `0 = i_0 < i_1 < … < i_{ℓ-1} = i` (1-based: `1 = i_1 < … < i_ℓ = i`)
obtained by iterating the parent map `p` of Definition A.2 from leaf index `i`. -/
def parentChain (F : MultiVizingFan V E) (i : ℕ) : List ℕ :=
  parentChainAux F.leaves i i

/-- The list of edges `[e_{i_0}, …, e_{i_{ℓ-1}}]` along the parent chain of leaf index `i`. -/
def parentChainEdges (F : MultiVizingFan V E) (i : ℕ) : List E :=
  (F.parentChain i).filterMap fun r => (F.leaves[r]?).map (·.edge)

/-- The list of leaf vertices `[v_{i_0}, …, v_{i_{ℓ-1}}]` along the parent chain of leaf `i`. -/
def parentChainVertices (F : MultiVizingFan V E) (i : ℕ) : List V :=
  (F.parentChain i).filterMap fun r => (F.leaves[r]?).map (·.vertex)

theorem parentChainAux_ne_nil (leaves : List (MultiFanLeaf V E)) (fuel i : ℕ) :
    parentChainAux leaves fuel i ≠ [] := by
  cases fuel with
  | zero => simp [parentChainAux]
  | succ f =>
    simp only [parentChainAux]
    split_ifs <;> simp

theorem parentChain_ne_nil (F : MultiVizingFan V E) (i : ℕ) :
    F.parentChain i ≠ [] :=
  parentChainAux_ne_nil F.leaves i i

theorem parentChainAux_getLast (leaves : List (MultiFanLeaf V E)) (fuel i : ℕ) :
    (parentChainAux leaves fuel i).getLast (parentChainAux_ne_nil leaves fuel i) = i := by
  cases fuel with
  | zero => simp [parentChainAux]
  | succ f =>
    simp only [parentChainAux]
    split_ifs <;> simp

theorem parentChain_getLast (F : MultiVizingFan V E) (i : ℕ) :
    (F.parentChain i).getLast (F.parentChain_ne_nil i) = i :=
  parentChainAux_getLast F.leaves i i

/-- Specification of `parentChainAux`: when every `0 < r < leaves.length` has `leaves[r].parent < r`
and `i ≤ fuel` with `i < leaves.length`, the chain starts at `0`, ends at `i`, is strictly
increasing, stays in `[0, i]`, and follows `parent` pointers at every step. -/
theorem parentChainAux_spec {leaves : List (MultiFanLeaf V E)}
    (hp : ∀ (r : ℕ) (hr : r < leaves.length), 0 < r → leaves[r].parent < r) :
    ∀ (fuel i : ℕ), i ≤ fuel → i < leaves.length →
      let ch := parentChainAux leaves fuel i
      (ch.head (parentChainAux_ne_nil leaves fuel i) = 0) ∧
      (∀ r ∈ ch, r ≤ i) ∧
      ch.Pairwise (· < ·) ∧
      (∀ (t : ℕ) (ht : t + 1 < ch.length),
        ∃ hr : ch[t + 1] < leaves.length,
          0 < ch[t + 1] ∧ (leaves[ch[t + 1]]'hr).parent = ch[t]'(by omega)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi hlen
    have hi0 : i = 0 := by omega
    subst hi0
    simp [parentChainAux]
  | succ f ih =>
    intro i hi hlen
    by_cases hi0 : i = 0
    · subst hi0
      simp [parentChainAux]
    · have hcond : 0 < i ∧ i < leaves.length := ⟨by omega, hlen⟩
      have hunf : parentChainAux leaves (f + 1) i =
          parentChainAux leaves f (leaves[i]'hlen).parent ++ [i] := by
        simp only [parentChainAux, hcond, and_self, ↓reduceDIte]
      have hplt : (leaves[i]'hlen).parent < i := hp i hlen (by omega)
      have hsub := ih (leaves[i]'hlen).parent (by omega) (by omega)
      let prev := parentChainAux leaves f (leaves[i]'hlen).parent
      have hprev_ne : prev ≠ [] := parentChainAux_ne_nil leaves f (leaves[i]'hlen).parent
      have hprev_last : prev.getLast hprev_ne = (leaves[i]'hlen).parent :=
        parentChainAux_getLast leaves f (leaves[i]'hlen).parent
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hhead : (parentChainAux leaves (f + 1) i).head
            (parentChainAux_ne_nil leaves (f + 1) i) = prev.head hprev_ne := by
          simp only [hunf, prev]
          exact List.head_append_of_ne_nil hprev_ne
        rw [hhead]
        exact hsub.1
      · intro r hr
        rw [hunf, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | hri
        · exact le_trans (hsub.2.1 r hr) (by omega)
        · rw [hri]
      · rw [hunf, List.pairwise_append]
        refine ⟨hsub.2.2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact lt_of_le_of_lt (hsub.2.1 a ha) hplt
      · intro t ht
        have hlen_ch : (parentChainAux leaves (f + 1) i).length = prev.length + 1 := by
          rw [hunf, List.length_append, List.length_singleton]
        by_cases hlt : t + 1 < prev.length
        · have hget1 : (parentChainAux leaves (f + 1) i)[t + 1]'ht = prev[t + 1]'hlt := by
            simp only [hunf]
            exact List.getElem_append_left hlt
          have hget0 : (parentChainAux leaves (f + 1) i)[t]'(by omega) =
              prev[t]'(by omega) := by
            simp only [hunf]
            exact List.getElem_append_left (by change t < prev.length; omega)
          rw [hget1, hget0]
          exact hsub.2.2.2 t hlt
        · have ht_eq : t + 1 = prev.length := by omega
          have hget1 : (parentChainAux leaves (f + 1) i)[t + 1]'ht = i := by
            simp only [hunf]
            rw [List.getElem_append_right (by change prev.length ≤ t + 1; omega)]
            simp [ht_eq]
          have hget0 : (parentChainAux leaves (f + 1) i)[t]'(by omega) =
              (leaves[i]'hlen).parent := by
            have h0 : (parentChainAux leaves (f + 1) i)[t]'(by omega) = prev[t]'(by omega) := by
              simp only [hunf]
              exact List.getElem_append_left (by change t < prev.length; omega)
            rw [h0, ← hprev_last, List.getLast_eq_getElem hprev_ne]
            congr 1; omega
          rw [hget1, hget0]
          exact ⟨hlen, by omega, rfl⟩

theorem parentChain_spec {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    (F.parentChain i).head (F.parentChain_ne_nil i) = 0 ∧
    (∀ r ∈ F.parentChain i, r ≤ i) ∧
    (F.parentChain i).Pairwise (· < ·) ∧
    (∀ (t : ℕ) (ht : t + 1 < (F.parentChain i).length),
      ∃ hr : (F.parentChain i)[t + 1] < F.leaves.length,
        0 < (F.parentChain i)[t + 1] ∧
        (F.leaves[(F.parentChain i)[t + 1]]'hr).parent = (F.parentChain i)[t]'(by omega)) :=
  parentChainAux_spec hp i i (le_refl i) hi

theorem parentChain_nodup {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    (F.parentChain i).Nodup :=
  ((F.parentChain_spec hp hi).2.2.1).imp fun h => ne_of_lt h

theorem parentChain_length_le {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    (F.parentChain i).length ≤ i + 1 := by
  have hnodup := F.parentChain_nodup hp hi
  have hsub : (F.parentChain i).toFinset ⊆ Finset.range (i + 1) := by
    intro r hr
    rw [List.mem_toFinset] at hr
    rw [Finset.mem_range]
    have := (F.parentChain_spec hp hi).2.1 r hr
    omega
  calc (F.parentChain i).length
      = (F.parentChain i).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range (i + 1)).card := Finset.card_le_card hsub
    _ = i + 1 := Finset.card_range (i + 1)

private theorem filterMap_getElem_eq_pmap {α β : Type*} (l : List α) (f : α → β) :
    ∀ (ch : List ℕ) (h : ∀ r ∈ ch, r < l.length),
      ch.filterMap (fun r => (l[r]?).map f) = ch.pmap (fun r hr => f (l[r]'hr)) h
  | [], _ => rfl
  | a :: t, h => by
    have ha : a < l.length := h a (List.mem_cons_self ..)
    simp only [List.filterMap_cons, List.pmap, List.getElem?_eq_getElem ha, Option.map_some]
    congr 1
    exact filterMap_getElem_eq_pmap l f t (fun r hr => h r (List.mem_cons_of_mem a hr))

theorem parentChainEdges_eq_map {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    F.parentChainEdges i =
      (F.parentChain i).pmap (fun r hr => (F.leaves[r]'hr).edge)
        (fun r hr => lt_of_le_of_lt ((F.parentChain_spec hp hi).2.1 r hr) hi) :=
  filterMap_getElem_eq_pmap F.leaves (·.edge) (F.parentChain i) _

theorem parentChainVertices_eq_map {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    F.parentChainVertices i =
      (F.parentChain i).pmap (fun r hr => (F.leaves[r]'hr).vertex)
        (fun r hr => lt_of_le_of_lt ((F.parentChain_spec hp hi).2.1 r hr) hi) :=
  filterMap_getElem_eq_pmap F.leaves (·.vertex) (F.parentChain i) _

theorem parentChainEdges_length {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    (F.parentChainEdges i).length = (F.parentChain i).length := by
  rw [parentChainEdges_eq_map hp hi, List.length_pmap]

theorem parentChainVertices_length {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) :
    (F.parentChainVertices i).length = (F.parentChain i).length := by
  rw [parentChainVertices_eq_map hp hi, List.length_pmap]

theorem parentChainEdges_getElem {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) {t : ℕ} (ht : t < (F.parentChainEdges i).length) :
    let ht' : t < (F.parentChain i).length := by rwa [parentChainEdges_length hp hi] at ht
    let hr : (F.parentChain i)[t]'ht' < F.leaves.length :=
      lt_of_le_of_lt ((F.parentChain_spec hp hi).2.1 _ (List.getElem_mem ht')) hi
    (F.parentChainEdges i)[t]'ht = (F.leaves[(F.parentChain i)[t]'ht']'hr).edge := by
  simp only [parentChainEdges_eq_map hp hi, List.getElem_pmap]

theorem parentChainVertices_getElem {F : MultiVizingFan V E}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {i : ℕ} (hi : i < F.leaves.length) {t : ℕ} (ht : t < (F.parentChainVertices i).length) :
    let ht' : t < (F.parentChain i).length := by rwa [parentChainVertices_length hp hi] at ht
    let hr : (F.parentChain i)[t]'ht' < F.leaves.length :=
      lt_of_le_of_lt ((F.parentChain_spec hp hi).2.1 _ (List.getElem_mem ht')) hi
    (F.parentChainVertices i)[t]'ht = (F.leaves[(F.parentChain i)[t]'ht']'hr).vertex := by
  simp only [parentChainVertices_eq_map hp hi, List.getElem_pmap]

end MultiVizingFan

namespace EdgeGraph

variable {V E : Type*}

/-- Every multigraph has `maxMult ≤ maxDeg`. -/
theorem maxMult_le_maxDeg [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    G.maxMult ≤ G.maxDeg := by
  rw [maxMult]
  refine Finset.sup_le fun e _ => ?_
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (G.ends e)
  have hu : u ∈ G.ends e := by
    rw [← huv]; exact Sym2.mem_mk_left u v
  have hsub : (G.edges.filter fun e' => G.ends e' = G.ends e) ⊆ G.incident u := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    exact mem_incident.mpr ⟨he'.1, he'.2 ▸ hu⟩
  exact le_trans (Finset.card_le_card hsub) (G.deg_le_maxDeg u)

/-- **Definition A.2 (Vizing fan for multigraphs, Appendix A.1, `def:multifans`).**
A multigraph Vizing fan `F = (u, α), (v₁, e₁, C₁), …, (v_k, e_k, C_k)` (with parent map `p`)
has `k ≥ 1`, distinct vertices `u, v₁, …, v_k`, and satisfies:
1. `α ∈ miss_χ(u)` and `C_i ⊆ miss_χ(v_i)` of size `μ` for all `i ∈ [k]`.
2. `v₁, …, v_k` are distinct neighbors of `u` and `e_i` is an edge with endpoints `u` and `v_i`.
3. `χ(e₁) = ⊥` and for all `i > 1`, `p(i) ∈ [i - 1]` satisfies `χ(e_i) ∈ C_{p(i)}`.
4. The sets `C₁, …, C_{k-1}, miss_χ(u)` are mutually disjoint.
5. Either `C_k ∩ miss_χ(u) ≠ ∅` or `C_k ∩ (C₁ ∪ … ∪ C_{k-1}) ≠ ∅`. -/
structure IsMultiVizingFan [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : Prop where
  nonempty : F.leaves ≠ []
  center_not_mem : F.center ∉ F.leafVertices
  leaves_nodup : F.leafVertices.Nodup
  prime_miss : F.prime ∈ G.miss κ χ F.center
  leaf_colors_miss : ∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ l.vertex
  leaf_colors_card : ∀ l ∈ F.leaves, l.colors.card = μ
  leaf_edges_mem : ∀ l ∈ F.leaves, l.edge ∈ G.edges ∧ G.ends l.edge = s(F.center, l.vertex)
  first_uncolored : χ (F.leaves[0]'(List.length_pos_iff.mpr nonempty)).edge = none
  parent_spec : ∀ (i : ℕ) (hi : i < F.leaves.length), 0 < i →
    ∃ hp : F.leaves[i].parent < i,
      ∃ c ∈ (F.leaves[F.leaves[i].parent]'(by omega)).colors,
        χ F.leaves[i].edge = some c
  init_disjoint_miss : ∀ (i : ℕ) (hi : i + 1 < F.leaves.length),
    Disjoint (F.leaves[i]'(by omega)).colors (G.miss κ χ F.center)
  init_pairwise_disjoint : ∀ (i j : ℕ) (hi : i + 1 < F.leaves.length)
    (hj : j + 1 < F.leaves.length), i ≠ j →
    Disjoint (F.leaves[i]'(by omega)).colors (F.leaves[j]'(by omega)).colors
  term_cond : (F.lastColors ∩ G.miss κ χ F.center).Nonempty ∨
    ∃ (i : ℕ) (hi : i + 1 < F.leaves.length),
      (F.lastColors ∩ (F.leaves[i]'(by omega)).colors).Nonempty

/-! ### Basic structural properties of multigraph Vizing fans -/

theorem IsMultiVizingFan.vertices_nodup [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) :
    F.vertices.Nodup :=
  List.nodup_cons.mpr ⟨hF.center_not_mem, hF.leaves_nodup⟩

theorem IsMultiVizingFan.parent_lt [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {i : ℕ} (hi : i < F.leaves.length) (hpos : 0 < i) :
    F.leaves[i].parent < i :=
  (hF.parent_spec i hi hpos).1

theorem IsMultiVizingFan.parent_color [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {i : ℕ} (hi : i < F.leaves.length) (hpos : 0 < i) :
    ∃ c ∈ (F.leaves[F.leaves[i].parent]'(by have := hF.parent_lt hi hpos; omega)).colors,
      χ F.leaves[i].edge = some c :=
  (hF.parent_spec i hi hpos).2

theorem IsMultiVizingFan.mu_pos [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) :
    0 < μ := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hcard : F.lastColors.card = μ := by
    rw [F.lastColors_eq_getElem hF.nonempty]
    exact hF.leaf_colors_card _ (List.getElem_mem (by omega))
  rw [← hcard, Finset.card_pos]
  rcases hF.term_cond with ⟨c, hc⟩ | ⟨i, _, c, hc⟩
  · exact ⟨c, (Finset.mem_inter.mp hc).1⟩
  · exact ⟨c, (Finset.mem_inter.mp hc).1⟩

theorem IsMultiVizingFan.leafEdges_nodup [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) :
    F.leafEdges.Nodup := by
  rw [MultiVizingFan.leafEdges, List.nodup_map_iff_inj_on]
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 := (hF.leaf_edges_mem l₁ hl₁).2
    have h2 := (hF.leaf_edges_mem l₂ hl₂).2
    rw [heq] at h1
    have hv : l₁.vertex = l₂.vertex := Sym2.congr_right.mp (h1.symm.trans h2)
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hl₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hl₂
    have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
    have hfin := hinj (a₁ := ⟨i₁, by simpa [MultiVizingFan.leafVertices] using hi₁⟩)
      (a₂ := ⟨i₂, by simpa [MultiVizingFan.leafVertices] using hi₂⟩)
      (by simpa [MultiVizingFan.leafVertices] using hv)
    have hii : i₁ = i₂ := by simpa using congrArg Fin.val hfin
    subst hii; rfl
  · exact List.Nodup.of_map _ hF.leaves_nodup

/-- Uniqueness of the parent index: if `c ∈ C_p` and `c ∈ C_q` with `p, q < k - 1`, then `p = q`. -/
theorem IsMultiVizingFan.init_index_unique [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {p q : ℕ} (hp : p + 1 < F.leaves.length) (hq : q + 1 < F.leaves.length)
    {c : ℕ} (hcp : c ∈ (F.leaves[p]'(by omega)).colors)
    (hcq : c ∈ (F.leaves[q]'(by omega)).colors) : p = q := by
  by_contra hne
  exact Finset.disjoint_left.mp (hF.init_pairwise_disjoint p q hp hq hne) hcp hcq

/-- In particular, for any `0 < i < k`, the parent `p(i)` is the unique index `< k - 1` whose
color set contains `χ(e_i)`. -/
theorem IsMultiVizingFan.parent_unique [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {i j : ℕ} (hi : i < F.leaves.length) (hpos : 0 < i) (hj : j + 1 < F.leaves.length)
    {c : ℕ} (hc : χ F.leaves[i].edge = some c) (hcj : c ∈ (F.leaves[j]'(by omega)).colors) :
    F.leaves[i].parent = j := by
  obtain ⟨hp, c', hc'p, hc'⟩ := hF.parent_spec i hi hpos
  rw [hc] at hc'
  have hceq : c = c' := Option.some.inj hc'
  subst hceq
  exact hF.init_index_unique (by omega) hj hc'p hcj

/-- Every color in `C_0 ∪ … ∪ C_{k-2}` is used on some edge incident to `u`, hence
`(k - 1) * μ ≤ |coloredIncident(u)| ≤ deg(u) - 1`. -/
theorem IsMultiVizingFan.length_sub_one_mul_le_coloredIncident [DecidableEq V] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    (F.leaves.length - 1) * μ ≤ (G.coloredIncident χ F.center).card := by
  let S : Finset ℕ :=
    (Finset.range (F.leaves.length - 1)).biUnion fun i =>
      if hi : i < F.leaves.length then F.leaves[i].colors else ∅
  have hS_sub : S ⊆ G.usedColors χ F.center := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨i, hi_mem, hci⟩ := hc
    rw [Finset.mem_range] at hi_mem
    have hi : i < F.leaves.length := by omega
    simp only [hi, ↓reduceDIte] at hci
    have hc_Icc : c ∈ Finset.Icc 1 κ :=
      Finset.mem_Icc.mpr (mem_miss.mp (hF.leaf_colors_miss _ (List.getElem_mem hi) hci)).1
    have hnot : c ∉ G.miss κ χ F.center :=
      Finset.disjoint_left.mp (hF.init_disjoint_miss i (by omega)) hci
    rw [miss_eq_sdiff_usedColors, Finset.mem_sdiff] at hnot
    push Not at hnot
    exact hnot hc_Icc
  have hS_card : S.card = (F.leaves.length - 1) * μ := by
    rw [Finset.card_biUnion]
    · calc ∑ i ∈ Finset.range (F.leaves.length - 1),
              (if hi : i < F.leaves.length then F.leaves[i].colors else ∅).card
          = ∑ _i ∈ Finset.range (F.leaves.length - 1), μ := by
            refine Finset.sum_congr rfl fun i hi_mem => ?_
            rw [Finset.mem_range] at hi_mem
            have hi : i < F.leaves.length := by omega
            simp only [hi, ↓reduceDIte]
            exact hF.leaf_colors_card _ (List.getElem_mem hi)
        _ = (F.leaves.length - 1) * μ := by simp
    · intro i hi j hj hij
      have hi_r : i < F.leaves.length - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj_r : j < F.leaves.length - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have hi' : i < F.leaves.length := by omega
      have hj' : j < F.leaves.length := by omega
      simp only [Function.onFun, hi', hj', ↓reduceDIte]
      exact hF.init_pairwise_disjoint i j (by omega) (by omega) hij
  calc (F.leaves.length - 1) * μ
      = S.card := hS_card.symm
    _ ≤ (G.usedColors χ F.center).card := Finset.card_le_card hS_sub
    _ = (G.coloredIncident χ F.center).card := card_usedColors hχ F.center

theorem IsMultiVizingFan.length_sub_one_mul_le_deg_sub_one [DecidableEq V] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    (F.leaves.length - 1) * μ ≤ G.deg F.center - 1 := by
  have h1 := hF.length_sub_one_mul_le_coloredIncident hχ
  have h2 := card_coloredIncident_add_uncoloredIncident G χ F.center
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hm0 := hF.leaf_edges_mem F.leaves[0] (List.getElem_mem hpos)
  have hu0 : (F.leaves[0]'hpos).edge ∈ G.uncoloredIncident χ F.center :=
    mem_uncoloredIncident.mpr ⟨hm0.1, by rw [hm0.2]; exact Sym2.mem_mk_left _ _, hF.first_uncolored⟩
  have hunc : 1 ≤ (G.uncoloredIncident χ F.center).card := Finset.card_pos.mpr ⟨_, hu0⟩
  omega

/-- Number of inductive steps `k - 1` is at most `(deg(u) - 1) / μ ≤ Δ / μ` (checking Lemma A.3's
bound "within at most `Δ / μ` steps"). -/
theorem IsMultiVizingFan.length_sub_one_le_div [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    F.leaves.length - 1 ≤ (G.deg F.center - 1) / μ :=
  (Nat.le_div_iff_mul_le hF.mu_pos).mpr (hF.length_sub_one_mul_le_deg_sub_one hχ)

theorem IsMultiVizingFan.length_le_deg [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) :
    F.leaves.length ≤ G.deg F.center := by
  classical
  have hsub : F.leafEdges.toFinset ⊆ G.incident F.center := by
    intro e he
    rw [List.mem_toFinset, MultiVizingFan.leafEdges, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    have hm := hF.leaf_edges_mem l hl
    exact mem_incident.mpr ⟨hm.1, by rw [hm.2]; exact Sym2.mem_mk_left _ _⟩
  calc F.leaves.length = F.leafEdges.length := by simp [MultiVizingFan.leafEdges]
    _ = F.leafEdges.toFinset.card := (List.toFinset_card_of_nodup hF.leafEdges_nodup).symm
    _ ≤ (G.incident F.center).card := Finset.card_le_card hsub

theorem IsMultiVizingFan.length_le_maxDeg [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) :
    F.leaves.length ≤ G.maxDeg :=
  le_trans hF.length_le_deg (G.deg_le_maxDeg F.center)

/-- For a non-trivial multigraph Vizing fan and any color `c ∈ C_k ∩ (C_1 ∪ … ∪ C_{k-1})`, there
is a unique index `j < k - 1` with `c ∈ C_j`. -/
theorem IsMultiVizingFan.exists_unique_repeat [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    ∃ c ∈ F.lastColors, ∃ j : ℕ, ∃ hj : j + 1 < F.leaves.length,
      c ∈ (F.leaves[j]'(by omega)).colors ∧
      ∀ j' (hj' : j' + 1 < F.leaves.length),
        c ∈ (F.leaves[j']'(by omega)).colors → j' = j := by
  rcases hF.term_cond with htriv | ⟨j, hj, c, hc⟩
  · exact absurd htriv hnt
  · rw [Finset.mem_inter] at hc
    exact ⟨c, hc.1, j, hj, hc.2, fun j' hj' hcj' => hF.init_index_unique hj' hj hcj' hc.2⟩

/-! ### Rotating a multigraph Vizing fan (`rotateMultiFan`) -/

/-- **Rotating colors around a multigraph Vizing fan `F`** to 0-based leaf index `i`
(`i < F.leaves.length`, Appendix A.1): follows the parent chain `1 = i_1 < … < i_ℓ = i` given by
`p` and sets `χ(e_{i_1}) ← χ(e_{i_2}), …, χ(e_{i_{ℓ-1}}) ← χ(e_{i_ℓ}), χ(e_{i_ℓ}) ← ⊥`. -/
def rotateMultiFan [DecidableEq E] (χ : E → Option ℕ) (F : MultiVizingFan V E) (i : ℕ) (e : E) :
    Option ℕ :=
  rotateChain χ (F.parentChainEdges i) e

/-- For a valid multigraph Vizing fan `F` and any `i < F.leaves.length`, the parent chain of `i`
is a valid rotation chain. -/
theorem IsMultiVizingFan.parentChain_isValidRotationChain [DecidableEq V] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {i : ℕ} (hi : i < F.leaves.length) :
    G.IsValidRotationChain κ χ F.center (F.parentChainVertices i) (F.parentChainEdges i) := by
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hspec := F.parentChain_spec hp hi
  have helen := F.parentChainEdges_length hp hi
  have hvlen := F.parentChainVertices_length hp hi
  have hne : F.parentChainEdges i ≠ [] := by
    intro hnil
    have h0 : (F.parentChainEdges i).length = 0 := by simp [hnil]
    rw [helen] at h0
    exact F.parentChain_ne_nil i (List.eq_nil_of_length_eq_zero h0)
  refine ⟨hne, by rw [hvlen, helen], ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨t, ht, hvt⟩ := List.getElem_of_mem hmem
    have hget := F.parentChainVertices_getElem hp hi ht
    rw [hvt] at hget
    have ht' : t < (F.parentChain i).length := by rwa [hvlen] at ht
    have hr : (F.parentChain i)[t]'ht' < F.leaves.length :=
      lt_of_le_of_lt (hspec.2.1 _ (List.getElem_mem ht')) hi
    exact hF.center_not_mem (hget ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
  · rw [List.nodup_iff_injective_getElem]
    intro a b heq
    dsimp only at heq
    have ha := F.parentChainVertices_getElem hp hi a.2
    have hb := F.parentChainVertices_getElem hp hi b.2
    rw [ha, hb] at heq
    have ha' : a.1 < (F.parentChain i).length := by rw [← hvlen]; exact a.2
    have hb' : b.1 < (F.parentChain i).length := by rw [← hvlen]; exact b.2
    have hra : (F.parentChain i)[a.1]'ha' < F.leaves.length :=
      lt_of_le_of_lt (hspec.2.1 _ (List.getElem_mem ha')) hi
    have hrb : (F.parentChain i)[b.1]'hb' < F.leaves.length :=
      lt_of_le_of_lt (hspec.2.1 _ (List.getElem_mem hb')) hi
    have hinj_v := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
    have hfin_v := hinj_v
      (a₁ := ⟨(F.parentChain i)[a.1]'ha', by simpa [MultiVizingFan.leafVertices] using hra⟩)
      (a₂ := ⟨(F.parentChain i)[b.1]'hb', by simpa [MultiVizingFan.leafVertices] using hrb⟩)
      (by simpa [MultiVizingFan.leafVertices] using heq)
    have hch_eq : (F.parentChain i)[a.1]'ha' = (F.parentChain i)[b.1]'hb' := by
      simpa using congrArg Fin.val hfin_v
    have hinj_c := List.nodup_iff_injective_getElem.mp (F.parentChain_nodup hp hi)
    have hfin_c := hinj_c (a₁ := ⟨a.1, ha'⟩) (a₂ := ⟨b.1, hb'⟩) hch_eq
    exact Fin.ext (by simpa using congrArg Fin.val hfin_c)
  · intro t ht
    rw [F.parentChainEdges_getElem hp hi ht, F.parentChainVertices_getElem hp hi (by omega)]
    have ht' : t < (F.parentChain i).length := by rwa [helen] at ht
    have hr : (F.parentChain i)[t]'ht' < F.leaves.length :=
      lt_of_le_of_lt (hspec.2.1 _ (List.getElem_mem ht')) hi
    exact hF.leaf_edges_mem _ (List.getElem_mem hr)
  · have hpos : 0 < (F.parentChainEdges i).length := List.length_pos_iff.mpr hne
    rw [F.parentChainEdges_getElem hp hi hpos]
    have h0 : (F.parentChain i)[0]'(by omega) = 0 := by
      rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil i)]
      exact hspec.1
    simp only [h0]
    exact hF.first_uncolored
  · intro t ht
    rw [F.parentChainEdges_getElem hp hi ht, F.parentChainVertices_getElem hp hi (by omega)]
    have ht' : t + 1 < (F.parentChain i).length := by rwa [helen] at ht
    obtain ⟨hr1, hpos1, hpar⟩ := hspec.2.2.2 t ht'
    obtain ⟨_, c, hc_col, hc_eq⟩ := hF.parent_spec ((F.parentChain i)[t + 1]'ht') hr1 hpos1
    have hr0 : (F.parentChain i)[t]'(by omega) < F.leaves.length :=
      lt_of_le_of_lt (hspec.2.1 _ (List.getElem_mem (by omega))) hi
    have hcmiss : c ∈ G.miss κ χ (F.leaves[(F.parentChain i)[t]'(by omega)]'hr0).vertex := by
      apply hF.leaf_colors_miss _ (List.getElem_mem hr0)
      simpa [hpar] using hc_col
    exact ⟨c, hc_eq, hcmiss⟩

theorem IsMultiVizingFan.rotateMultiFan_isPartialColoring [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    G.IsPartialColoring κ (rotateMultiFan χ F i) :=
  (hF.parentChain_isValidRotationChain hi).rotateChain_isPartialColoring hχ

/-- Rotating a multigraph Vizing fan `F` to leaf `i` frees edge `e_i` (`χ'(e_i) = ⊥`). -/
theorem IsMultiVizingFan.rotateMultiFan_target_eq_none [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    rotateMultiFan χ F i F.leaves[i].edge = none := by
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hvc := hF.parentChain_isValidRotationChain hi
  have hlast := rotateChain_getLast χ hvc.es_nodup hvc.nonempty
  have helen := F.parentChainEdges_length hp hi
  have hpos : 0 < (F.parentChainEdges i).length := List.length_pos_iff.mpr hvc.nonempty
  have hlast_eq : (F.parentChainEdges i).getLast hvc.nonempty = F.leaves[i].edge := by
    rw [List.getLast_eq_getElem hvc.nonempty, F.parentChainEdges_getElem hp hi (by omega)]
    have hch_last : (F.parentChain i)[(F.parentChainEdges i).length - 1]'(by omega) = i := by
      have := F.parentChain_getLast i
      rw [List.getLast_eq_getElem (F.parentChain_ne_nil i)] at this
      simpa [helen] using this
    simp only [hch_last]
  rw [← hlast_eq]
  exact hlast

/-- Rotating a multigraph Vizing fan `F` leaves the palette of the center `u` unchanged. -/
theorem IsMultiVizingFan.miss_rotateMultiFan_center [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    G.miss κ (rotateMultiFan χ F i) F.center = G.miss κ χ F.center :=
  (hF.parentChain_isValidRotationChain hi).miss_rotateChain_center

/-- The only edge that can change from uncolored to colored during `rotateMultiFan` is `e₁`. -/
theorem IsMultiVizingFan.rotateMultiFan_newly_colored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) {e : E}
    (hnone : χ e = none) (hsome : rotateMultiFan χ F i e ≠ none) :
    e = F.firstEdge hF.nonempty := by
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hvc := hF.parentChain_isValidRotationChain hi
  have heq := hvc.rotateChain_newly_colored hnone hsome
  have hpos : 0 < (F.parentChainEdges i).length := List.length_pos_iff.mpr hvc.nonempty
  rw [heq, F.parentChainEdges_getElem hp hi hpos, F.firstEdge_eq_getElem hF.nonempty]
  have h0 : (F.parentChain i)[0]'(by rw [← F.parentChainEdges_length hp hi]; exact hpos) = 0 := by
    rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil i)]
    exact (F.parentChain_spec hp hi).1
  simp only [h0]

/-- Rotating a multigraph Vizing fan `F` can only remove a color `c ∈ C_r` from the palette of
leaf `v_r` (for some leaf `r < i` on the parent chain). -/
theorem IsMultiVizingFan.mem_sdiff_miss_rotateMultiFan [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) {z : V} {c : ℕ}
    (hc : c ∈ G.miss κ χ z) (hc' : c ∉ G.miss κ (rotateMultiFan χ F i) z) :
    ∃ r, ∃ _ : r < i, ∃ hr : r < F.leaves.length,
      z = F.leaves[r].vertex ∧ c ∈ F.leaves[r].colors := by
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hvc := hF.parentChain_isValidRotationChain hi
  obtain ⟨t, ht, hzw, hce⟩ := hvc.mem_sdiff_miss_rotateChain hc hc'
  have helen := F.parentChainEdges_length hp hi
  have hvlen := F.parentChainVertices_length hp hi
  have ht' : t + 1 < (F.parentChain i).length := by rwa [helen] at ht
  have hspec := F.parentChain_spec hp hi
  obtain ⟨hr1, hpos1, hpar⟩ := hspec.2.2.2 t ht'
  rw [F.parentChainVertices_getElem hp hi (by omega)] at hzw
  rw [F.parentChainEdges_getElem hp hi ht] at hce
  obtain ⟨_, c₀, hc₀_mem, hc₀_eq⟩ := hF.parent_spec ((F.parentChain i)[t + 1]'ht') hr1 hpos1
  rw [hce] at hc₀_eq
  have hceq : c = c₀ := Option.some.inj hc₀_eq
  subst hceq
  set r := (F.parentChain i)[t]'(by omega)
  have hri : r < i := by
    have hlt_step : r < (F.parentChain i)[t + 1]'ht' := by
      rw [← hpar]; exact hF.parent_lt hr1 hpos1
    have hle_i : (F.parentChain i)[t + 1]'ht' ≤ i := hspec.2.1 _ (List.getElem_mem ht')
    omega
  have hr : r < F.leaves.length := by omega
  refine ⟨r, hri, hr, hzw, ?_⟩
  simpa [r, hpar] using hc₀_mem

theorem IsMultiVizingFan.rotateMultiFan_zero [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    rotateMultiFan χ F 0 = χ := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hed : F.parentChainEdges 0 = [F.leaves[0].edge] := by
    simp [MultiVizingFan.parentChainEdges, MultiVizingFan.parentChain,
      MultiVizingFan.parentChainAux, List.getElem?_eq_getElem hpos]
  change rotateChain χ (F.parentChainEdges 0) = χ
  rw [hed]
  exact rotateChain_singleton hF.first_uncolored

end EdgeGraph

end Vizing
