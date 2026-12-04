module

public import Vizing.MSVA.Record
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Graph Neighborhoods and Alternating-Path Tracing Helpers for Lemma 6.3

This file provides the finite-set bounds and deterministic alternating-path tracing tools used
in the counting proof of **Lemma 6.3 of [BernshteynD23]** (multigraph form):

* Neighborhoods and distance balls `neighbors`, `ball1`, `ball2`, `ball3`, and `twoStepVerts`
  with exact degree bounds `≤ Δ`, `≤ Δ + 1`, `≤ Δ² + 1`, `≤ Δ³ + 1`, and `≤ Δ²`.
* `traceAltStep`: deterministic tracing along a `{c_next, c_other}`-alternating path under a
  proper partial coloring `φ`, yielding:
  - `traceAltStep_of_isAltPathFrom`: recovers both the endpoint `y` and the length `R.length`
    of any simple alternating path ending at a vertex with `bicolorDeg G φ c₁ c₂ y = 1`;
  - `bicolorEndpoints_card_le_two`: for fixed `(w, ζ, η)` with `ζ ≠ η`, every vertex `y` that
    is `(φ, ζη)`-related to `w` with `bicolorDeg G φ ζ η y = 1` lies in a 2-element set;
  - `altPath_eq_take_maxAltPath`: any simple `{γ, δ}`-alternating path starting at `y` with
    `bicolorDeg G φ γ δ y = 1` is a prefix of `G.maxAltPath κ φ γ δ y`.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Neighborhoods, distance balls, and two-step vertices -/

/-- The finite set of neighbors of `v` in `G` (other endpoints of edges in `G.incident v`). -/
def neighbors [DecidableEq V] (G : EdgeGraph V E) (v : V) : Finset V :=
  (G.incident v).image fun e => if h : v ∈ G.ends e then G.otherEnd h else v

theorem mem_neighbors_iff [DecidableEq V] {G : EdgeGraph V E} {v w : V} :
    w ∈ neighbors G v ↔ ∃ e ∈ G.edges, G.ends e = s(v, w) := by
  simp only [neighbors, Finset.mem_image, EdgeGraph.mem_incident]
  constructor
  · rintro ⟨e, ⟨he, hv⟩, rfl⟩
    simp only [hv, ↓reduceDIte]
    exact ⟨e, he, (G.otherEnd_spec hv).symm⟩
  · rintro ⟨e, he, hends⟩
    have hv : v ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
    refine ⟨e, ⟨he, hv⟩, ?_⟩
    simp only [hv, ↓reduceDIte]
    exact G.otherEnd_eq_of_ends_eq hv hends

theorem mem_neighbors_symm [DecidableEq V] {G : EdgeGraph V E} {v w : V}
    (h : w ∈ neighbors G v) : v ∈ neighbors G w := by
  rw [mem_neighbors_iff] at h ⊢
  obtain ⟨e, he, hends⟩ := h
  exact ⟨e, he, hends.trans (Sym2.eq_swap)⟩

theorem card_neighbors_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (v : V) :
    (neighbors G v).card ≤ Δ :=
  le_trans Finset.card_image_le (hΔ v)

theorem card_neighbors_erase_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) {v w : V} (hw : w ∈ neighbors G v) :
    ((neighbors G w).erase v).card ≤ Δ - 1 := by
  have hv : v ∈ neighbors G w := mem_neighbors_symm hw
  have h1 := Finset.card_erase_add_one hv
  have h2 := card_neighbors_le hΔ w
  omega

/-- Closed 1-ball `N_G[v] = {v} ∪ N_G(v)`. -/
def ball1 [DecidableEq V] (G : EdgeGraph V E) (v : V) : Finset V :=
  insert v (neighbors G v)

theorem mem_ball1_self [DecidableEq V] (G : EdgeGraph V E) (v : V) :
    v ∈ ball1 G v :=
  Finset.mem_insert_self v _

theorem mem_ball1_of_mem_neighbors [DecidableEq V] {G : EdgeGraph V E} {v w : V}
    (h : w ∈ neighbors G v) : w ∈ ball1 G v :=
  Finset.mem_insert_of_mem h

theorem mem_ball1_of_fan [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) {w : V} (hw : w ∈ chainVerts G F) :
    w ∈ ball1 G x := by
  obtain ⟨e, heF, hwe⟩ := mem_chainVerts.mp hw
  have hx : x ∈ G.ends e := hF.2 e heF
  rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff] at hwe
  rcases hwe with rfl | rfl
  · exact mem_ball1_self G _
  · exact mem_ball1_of_mem_neighbors (mem_neighbors_iff.mpr
      ⟨e, hF.1.edges_mem e heF, (G.otherEnd_spec hx).symm⟩)

theorem card_ball1_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (v : V) :
    (ball1 G v).card ≤ Δ + 1 := by
  have h1 := Finset.card_insert_le v (neighbors G v)
  have h2 := card_neighbors_le hΔ v
  change (insert v (neighbors G v)).card ≤ Δ + 1
  omega

/-- Closed 2-ball around `v`. -/
def ball2 [DecidableEq V] (G : EdgeGraph V E) (v : V) : Finset V :=
  ball1 G v ∪ (neighbors G v).biUnion fun w => (neighbors G w).erase v

theorem mem_ball2_of_dist2 [DecidableEq V] {G : EdgeGraph V E} {v u w : V}
    (hu : u ∈ ball1 G v) (hw : w ∈ ball1 G u) :
    w ∈ ball2 G v := by
  rw [ball2, Finset.mem_union]
  rw [ball1, Finset.mem_insert] at hu hw
  rcases hu with rfl | hu_nbr
  · left; exact Finset.mem_insert.mpr hw
  · rcases hw with rfl | hw_nbr
    · left; exact mem_ball1_of_mem_neighbors hu_nbr
    · by_cases hwv : w = v
      · left; rw [hwv]; exact mem_ball1_self G v
      · right
        exact Finset.mem_biUnion.mpr ⟨u, hu_nbr, Finset.mem_erase.mpr ⟨hwv, hw_nbr⟩⟩

theorem card_ball2_sdiff_ball1_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (v : V) :
    (ball2 G v \ ball1 G v).card ≤ Δ * (Δ - 1) := by
  have hsub : ball2 G v \ ball1 G v ⊆ (neighbors G v).biUnion fun w => (neighbors G w).erase v := by
    intro x hx
    rw [Finset.mem_sdiff, ball2, Finset.mem_union] at hx
    exact hx.1.resolve_left hx.2
  calc (ball2 G v \ ball1 G v).card
      ≤ ((neighbors G v).biUnion fun w => (neighbors G w).erase v).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ neighbors G v, ((neighbors G w).erase v).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ neighbors G v, (Δ - 1) := Finset.sum_le_sum fun w hw => card_neighbors_erase_le hΔ hw
    _ = (neighbors G v).card * (Δ - 1) := by simp
    _ ≤ Δ * (Δ - 1) := Nat.mul_le_mul_right _ (card_neighbors_le hΔ v)

theorem card_ball2_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (v : V) :
    (ball2 G v).card ≤ Δ ^ 2 + 1 := by
  have hunion : ball2 G v = ball1 G v ∪ (ball2 G v \ ball1 G v) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx; by_cases h1 : x ∈ ball1 G v; exact Or.inl h1; exact Or.inr ⟨hx, h1⟩
    · rintro (h1 | ⟨h2, _⟩)
      · exact Finset.mem_union_left _ h1
      · exact h2
  have hcard : (ball2 G v).card ≤ (ball1 G v).card + (ball2 G v \ ball1 G v).card := by
    calc (ball2 G v).card = (ball1 G v ∪ (ball2 G v \ ball1 G v)).card := congrArg Finset.card hunion
      _ ≤ (ball1 G v).card + (ball2 G v \ ball1 G v).card := Finset.card_union_le _ _
  have h1 := card_ball1_le hΔ v
  have h2 := card_ball2_sdiff_ball1_le hΔ v
  cases Δ with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero] at h2
    omega
  | succ d =>
    have hmul : (d + 1) * (d + 1 - 1) + (d + 1) = (d + 1) ^ 2 := by
      have hsub : d + 1 - 1 = d := by omega
      rw [hsub]; ring
    omega

/-- Closed 3-ball around `v`. -/
def ball3 [DecidableEq V] (G : EdgeGraph V E) (v : V) : Finset V :=
  ball2 G v ∪ (ball2 G v \ ball1 G v).biUnion fun w => neighbors G w \ ball1 G v

theorem mem_ball3_of_dist3 [DecidableEq V] {G : EdgeGraph V E} {v u x y : V}
    (hu : u ∈ ball1 G v) (hx : x ∈ ball1 G u) (hy : y ∈ ball1 G x) :
    y ∈ ball3 G v := by
  have hx2 : x ∈ ball2 G v := mem_ball2_of_dist2 hu hx
  by_cases hx1 : x ∈ ball1 G v
  · exact Finset.mem_union_left _ (mem_ball2_of_dist2 hx1 hy)
  · rw [ball1, Finset.mem_insert] at hy
    rcases hy with rfl | hy_nbr
    · exact Finset.mem_union_left _ hx2
    · by_cases hy1 : y ∈ ball1 G v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy1)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩,
            Finset.mem_sdiff.mpr ⟨hy_nbr, hy1⟩⟩)

theorem card_ball3_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (v : V) :
    (ball3 G v).card ≤ Δ ^ 3 + 1 := by
  have hcard : (ball3 G v).card ≤ (ball2 G v).card +
      ((ball2 G v \ ball1 G v).biUnion fun w => neighbors G w \ ball1 G v).card :=
    Finset.card_union_le _ _
  have hstep : ∀ w ∈ ball2 G v \ ball1 G v, (neighbors G w \ ball1 G v).card ≤ Δ - 1 := by
    intro w hw
    rw [Finset.mem_sdiff, ball2, Finset.mem_union] at hw
    have hw_bi := hw.1.resolve_left hw.2
    rw [Finset.mem_biUnion] at hw_bi
    obtain ⟨u, hu_nbr, hw_u⟩ := hw_bi
    have hu_in_w : u ∈ neighbors G w := mem_neighbors_symm (Finset.mem_erase.mp hw_u).2
    have hu_in_b1 : u ∈ ball1 G v := mem_ball1_of_mem_neighbors hu_nbr
    have hsub : neighbors G w \ ball1 G v ⊆ (neighbors G w).erase u := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      exact Finset.mem_erase.mpr ⟨fun hzu => hz.2 (hzu ▸ hu_in_b1), hz.1⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hu_in_w
    have h3 := card_neighbors_le hΔ w
    omega
  have hbi : ((ball2 G v \ ball1 G v).biUnion fun w => neighbors G w \ ball1 G v).card ≤
      Δ * (Δ - 1) * (Δ - 1) := by
    calc ((ball2 G v \ ball1 G v).biUnion fun w => neighbors G w \ ball1 G v).card
        ≤ ∑ w ∈ ball2 G v \ ball1 G v, (neighbors G w \ ball1 G v).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ ball2 G v \ ball1 G v, (Δ - 1) := Finset.sum_le_sum hstep
      _ = (ball2 G v \ ball1 G v).card * (Δ - 1) := by simp
      _ ≤ Δ * (Δ - 1) * (Δ - 1) := Nat.mul_le_mul_right _ (card_ball2_sdiff_ball1_le hΔ v)
  have h2 := card_ball2_le hΔ v
  cases Δ with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero] at hbi
    omega
  | succ d =>
    have hsub : d + 1 - 1 = d := by omega
    rw [hsub] at hbi
    have hpow : (d + 1) ^ 3 = (d + 1) ^ 2 + (d + 1) * d * d + d * (d + 1) := by ring
    omega

/-- Vertices reachable from `y` by a 2-edge walk (including `y` itself via a parallel edge or
backtrack). Its cardinality is at most `Δ²`. -/
def twoStepVerts [DecidableEq V] (G : EdgeGraph V E) (y : V) : Finset V :=
  (neighbors G y).biUnion (neighbors G)

theorem mem_twoStepVerts_of_fan [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) :
    fanVStart G x F hF ∈ twoStepVerts G (fanVEnd G x F hF) := by
  rw [twoStepVerts, Finset.mem_biUnion]
  refine ⟨x, ?_, ?_⟩
  · exact mem_neighbors_iff.mpr ⟨chainEnd F hF.1.nonempty,
      hF.1.edges_mem _ (chainEnd_mem _), by rw [(G.otherEnd_spec _).symm, Sym2.eq_swap]; rfl⟩
  · exact mem_neighbors_iff.mpr ⟨chainStart F hF.1.nonempty,
      hF.1.edges_mem _ (chainStart_mem _), (G.otherEnd_spec _).symm⟩

theorem card_twoStepVerts_le [DecidableEq V] {G : EdgeGraph V E} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (y : V) :
    (twoStepVerts G y).card ≤ Δ ^ 2 := by
  calc (twoStepVerts G y).card
      ≤ ∑ z ∈ neighbors G y, (neighbors G z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ neighbors G y, Δ := Finset.sum_le_sum fun z _ => card_neighbors_le hΔ z
    _ = (neighbors G y).card * Δ := by simp
    _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (card_neighbors_le hΔ y)
    _ = Δ ^ 2 := (sq Δ).symm

/-! ### Deterministic alternating-path tracing -/

/-- Follow the unique `{c_next, c_other}`-alternating path from `v` under a proper partial
coloring `φ`, starting with an edge of color `c_next`, for up to `fuel` steps; returns
`(endVertex, len + stepsTaken)`. -/
noncomputable def traceAltStep [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (φ : E → Option ℕ) (c_next c_other : ℕ) :
    ℕ → V → ℕ → V × ℕ
  | 0, v, len => (v, len)
  | fuel + 1, v, len =>
      match ((G.incident v).filter fun e => φ e = some c_next).toList with
      | [] => (v, len)
      | e :: _ =>
          let w := if h : v ∈ G.ends e then G.otherEnd h else v
          traceAltStep G φ c_other c_next fuel w (len + 1)

private theorem filter_color_eq_singleton [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {v : V} {e : E} (he : e ∈ G.edges) (hv : v ∈ G.ends e) {c : ℕ} (hc : φ e = some c) :
    ((G.incident v).filter fun e' => φ e' = some c) = {e} := by
  ext e'
  simp only [Finset.mem_filter, EdgeGraph.mem_incident, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨he', hv'⟩, hc'⟩
    exact hφ.eq_of_mem_ends_color he' he hv' hv hc' hc
  · rintro rfl
    exact ⟨⟨he, hv⟩, hc⟩

private theorem filter_color_eq_empty [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {v : V} {c : ℕ}
    (hnone : ∀ e ∈ G.edges, v ∈ G.ends e → φ e ≠ some c) :
    ((G.incident v).filter fun e' => φ e' = some c) = ∅ := by
  ext e'
  simp only [Finset.mem_filter, EdgeGraph.mem_incident, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨he', hv'⟩
  exact hnone e' he' hv'

/-- Stepping `traceAltStep` along an alternating path `R` from `v` to `y` that cannot be extended
at `y` (no edge of the next alternating color is incident to `y`) recovers `(y, len + R.length)`. -/
theorem traceAltStep_of_path [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {c_next c_other : ℕ} {v y : V} {R : List E}
    (hpath : G.IsPathFrom v y R)
    (halt : EdgeGraph.AltColors φ c_next c_other R)
    (hend : ∀ e ∈ G.edges, y ∈ G.ends e →
      φ e ≠ some (if R.length % 2 = 0 then c_next else c_other))
    {fuel len : ℕ} (hfuel : R.length ≤ fuel) :
    traceAltStep G φ c_next c_other fuel v len = (y, len + R.length) := by
  induction R generalizing fuel len v c_next c_other with
  | nil =>
    have hvy : v = y := hpath.eq_of_nil
    subst hvy
    simp only [List.length_nil, Nat.zero_mod, ↓reduceIte] at hend
    cases fuel with
    | zero => simp [traceAltStep]
    | succ fuel' =>
      simp only [traceAltStep, filter_color_eq_empty hend, Finset.toList_empty,
        List.length_nil, Nat.add_zero]
  | cons e rest ih =>
    obtain ⟨vs, hw, hhead, hlast, hnodup⟩ := hpath
    cases vs with
    | nil => simp at hhead
    | cons v₀ vs' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases vs' with
      | nil =>
        have hlen := hw.1
        simp at hlen
      | cons w rest_vs =>
        have h0 := hw.2 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ] at h0
        have hv_mem : v₀ ∈ G.ends e := by rw [h0.2]; exact Sym2.mem_mk_left _ _
        have hother : G.otherEnd hv_mem = w := G.otherEnd_eq_of_ends_eq hv_mem h0.2
        have hcol0 : φ e = some c_next := by
          have := halt 0 (by simp)
          simpa only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte] using this
        cases fuel with
        | zero => simp at hfuel
        | succ fuel' =>
          have hsing := filter_color_eq_singleton hφ h0.1 hv_mem hcol0
          simp only [traceAltStep, hsing, Finset.toList_singleton, hv_mem, ↓reduceDIte, hother]
          have hpath_rest : G.IsPathFrom w y rest := by
            refine ⟨w :: rest_vs, ?_, rfl, ?_, (List.nodup_cons.mp hnodup).2⟩
            · refine ⟨by have := hw.1; simp at this ⊢; omega, fun i hi => ?_⟩
              have hstep := hw.2 (i + 1) (by simp; omega)
              simpa only [List.getElem_cons_succ] using hstep
            · simpa using hlast
          have halt_rest : EdgeGraph.AltColors φ c_other c_next rest := by
            intro i hi
            have h := halt (i + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at h
            by_cases hp : i % 2 = 0
            · have hp1 : (i + 1) % 2 = 1 := by omega
              simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
            · have hp1 : (i + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
          have hend_rest : ∀ e' ∈ G.edges, y ∈ G.ends e' →
              φ e' ≠ some (if rest.length % 2 = 0 then c_other else c_next) := by
            intro e' he' hy'
            have h := hend e' he' hy'
            simp only [List.length_cons] at h
            by_cases hp : rest.length % 2 = 0
            · have hp1 : (rest.length + 1) % 2 = 1 := by omega
              simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
            · have hp1 : (rest.length + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
          have hrec := ih hpath_rest halt_rest hend_rest (len := len + 1) (by simp at hfuel; omega)
          rw [hrec]
          simp only [List.length_cons, Prod.mk.injEq, true_and]
          omega

/-- Any path whose edges are all colored `c₁` or `c₂` (`c₁ ≠ c₂`) under a proper coloring `φ`
is alternating (`AltColors φ c₁ c₂ R ∨ AltColors φ c₂ c₁ R`). -/
theorem altColors_of_path_two_colors [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) {v y : V} {R : List E}
    (hpath : G.IsPathFrom v y R)
    (hcol : ∀ e ∈ R, φ e = some c₁ ∨ φ e = some c₂) :
    EdgeGraph.AltColors φ c₁ c₂ R ∨ EdgeGraph.AltColors φ c₂ c₁ R := by
  cases R with
  | nil => exact Or.inl (EdgeGraph.AltColors.nil φ c₁ c₂)
  | cons e₀ rest =>
    have hnd : (e₀ :: rest).Nodup := hpath.nodup
    obtain ⟨vs, hw, _, _, _⟩ := hpath
    have hadj : ∀ i (hi : i + 1 < (e₀ :: rest).length),
        φ (e₀ :: rest)[i] ≠ φ (e₀ :: rest)[i + 1] := by
      intro i hi heq
      have hs1 := hw.2 i (by omega)
      have hs2 := hw.2 (i + 1) hi
      have hne_e : (e₀ :: rest)[i] ≠ (e₀ :: rest)[i + 1] := by
        intro he
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) he
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hshare : ∃ z, z ∈ G.ends (e₀ :: rest)[i] ∧ z ∈ G.ends (e₀ :: rest)[i + 1] :=
        ⟨vs[i + 1]'(by have := hw.1; omega),
          by rw [hs1.2]; exact Sym2.mem_mk_right _ _,
          by rw [hs2.2]; exact Sym2.mem_mk_left _ _⟩
      rcases hcol _ (List.getElem_mem (by omega : i < (e₀ :: rest).length)) with hc | hc
      · exact hφ.2 _ hs1.1 _ hs2.1 hne_e hshare c₁ hc (heq.symm.trans hc)
      · exact hφ.2 _ hs1.1 _ hs2.1 hne_e hshare c₂ hc (heq.symm.trans hc)
    have hstep_alt : ∀ a b, a ≠ b → (∀ e ∈ e₀ :: rest, φ e = some a ∨ φ e = some b) →
        φ e₀ = some a → EdgeGraph.AltColors φ a b (e₀ :: rest) := by
      intro a b hab hcol' h0 i hi
      induction i with
      | zero => simpa using h0
      | succ k ih =>
        have hprev := ih (by omega)
        have hne_k := hadj k hi
        rcases hcol' _ (List.getElem_mem hi) with ha | hb
        · by_cases hp : (k + 1) % 2 = 0
          · simp only [hp, ↓reduceIte]; exact ha
          · have hkp : k % 2 = 0 := by omega
            simp only [hkp, ↓reduceIte] at hprev
            exact absurd (hprev.trans ha.symm) hne_k
        · by_cases hp : (k + 1) % 2 = 0
          · have hkp : k % 2 = 1 := by omega
            simp only [hkp] at hprev
            exact absurd (hprev.trans hb.symm) hne_k
          · simp only [hp, ↓reduceIte]; exact hb
    rcases hcol e₀ List.mem_cons_self with h1 | h2
    · exact Or.inl (hstep_alt c₁ c₂ hne hcol h1)
    · exact Or.inr (hstep_alt c₂ c₁ hne.symm (fun e he => (hcol e he).symm) h2)

/-- At the end vertex `y` of a nonempty `{c_next, c_other}`-alternating path `R` (`c_next ≠ c_other`)
with `bicolorDeg G φ c_next c_other y = 1`, no edge incident to `y` has the next alternating color. -/
theorem no_next_color_at_bicolorDeg_one [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (_hφ : G.IsPartialColoring κ φ)
    {c_next c_other : ℕ} (hne : c_next ≠ c_other) {v y : V} {R : List E}
    (hpath : G.IsPathFrom v y R) (hRne : R ≠ [])
    (halt : EdgeGraph.AltColors φ c_next c_other R)
    (hdeg : bicolorDeg G φ c_next c_other y = 1) :
    ∀ e ∈ G.edges, y ∈ G.ends e →
      φ e ≠ some (if R.length % 2 = 0 then c_next else c_other) := by
  obtain ⟨vs, hw, _, hlast, _⟩ := hpath
  have hlen_pos : 0 < R.length := List.length_pos_iff.mpr hRne
  set e_last := R[R.length - 1]'(by omega)
  have hst := hw.2 (R.length - 1) (by omega)
  have hy_end : vs[R.length]'(by have := hw.1; omega) = y := by
    have hne_vs : vs ≠ [] := by intro h; rw [h] at hlast; simp at hlast
    rw [List.getLast?_eq_some_getLast hne_vs, Option.some.injEq, List.getLast_eq_getElem] at hlast
    have hidx : vs.length - 1 = R.length := by have := hw.1; omega
    simpa [hidx] using hlast
  have hy_last : y ∈ G.ends e_last := by
    rw [hst.2]
    have hidx : R.length - 1 + 1 = R.length := by omega
    simp only [hidx, hy_end]
    exact Sym2.mem_mk_right _ _
  have hcol_last := halt (R.length - 1) (by omega)
  intro e he hye hcol_e
  have hne_e : e ≠ e_last := by
    intro heq; subst heq
    rw [hcol_last, Option.some.injEq] at hcol_e
    by_cases hp : R.length % 2 = 0
    · have hp1 : (R.length - 1) % 2 = 1 := by omega
      simp only [hp, hp1, ↓reduceIte] at hcol_e
      exact hne.symm hcol_e
    · have hp1 : (R.length - 1) % 2 = 0 := by omega
      simp only [hp, hp1, ↓reduceIte] at hcol_e
      exact hne hcol_e
  have he_bi : e ∈ bicolorIncident G φ c_next c_other y := by
    rw [mem_bicolorIncident]
    refine ⟨he, hye, ?_⟩
    split_ifs at hcol_e <;> [exact Or.inl hcol_e; exact Or.inr hcol_e]
  have hlast_bi : e_last ∈ bicolorIncident G φ c_next c_other y := by
    rw [mem_bicolorIncident]
    refine ⟨hst.1, hy_last, ?_⟩
    split_ifs at hcol_last <;> [exact Or.inl hcol_last; exact Or.inr hcol_last]
  have hcard1 : (bicolorIncident G φ c_next c_other y).card ≤ 1 := by
    rw [← bicolorDeg]; omega
  exact hne_e (Finset.card_le_one.mp hcard1 e he_bi e_last hlast_bi)

/-- **Claim helper**: if `R` is a nonempty simple `{c₁, c₂}`-alternating path under `φ` starting
at `v_k` with first edge `uv_k` (`φ uv_k = some c₁`, `c₁ ≠ c₂`) and ending at `y_k` with
`bicolorDeg G φ c₁ c₂ y_k = 1`, then `traceAltStep G φ c₂ c₁ G.edges.card u_k 1 = (y_k, R.length)`,
where `u_k` is the other endpoint of `uv_k`. -/
theorem traceAltStep_from_first_edge [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) {v_k y_k : V} {uv_k : E} {rest : List E}
    (hpath : G.IsPathFrom v_k y_k (uv_k :: rest))
    (hcol : ∀ e ∈ uv_k :: rest, φ e = some c₁ ∨ φ e = some c₂)
    (hcol_first : φ uv_k = some c₁)
    (hdeg : bicolorDeg G φ c₁ c₂ y_k = 1)
    {hv_k : v_k ∈ G.ends uv_k} :
    traceAltStep G φ c₂ c₁ G.edges.card (G.otherEnd hv_k) 1 = (y_k, (uv_k :: rest).length) := by
  have halt_all : EdgeGraph.AltColors φ c₁ c₂ (uv_k :: rest) := by
    rcases altColors_of_path_two_colors hφ hne hpath hcol with h1 | h2
    · exact h1
    · have h0 := h2 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte, hcol_first, Option.some.injEq] at h0
      exact absurd h0 hne
  obtain ⟨vs, hw, hhead, hlast, hnodup⟩ := hpath
  cases vs with
  | nil => simp at hhead
  | cons v₀ vs' =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases vs' with
    | nil => have := hw.1; simp at this
    | cons u_k rest_vs =>
      have h0 := hw.2 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ] at h0
      have hu_eq : G.otherEnd hv_k = u_k := G.otherEnd_eq_of_ends_eq hv_k h0.2
      rw [hu_eq]
      have hpath_rest : G.IsPathFrom u_k y_k rest := by
        refine ⟨u_k :: rest_vs, ?_, rfl, ?_, (List.nodup_cons.mp hnodup).2⟩
        · refine ⟨by have := hw.1; simp at this ⊢; omega, fun i hi => ?_⟩
          have hstep := hw.2 (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using hstep
        · simpa using hlast
      have halt_rest : EdgeGraph.AltColors φ c₂ c₁ rest := by
        intro i hi
        have h := halt_all (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        by_cases hp : i % 2 = 0
        · have hp1 : (i + 1) % 2 = 1 := by omega
          simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
        · have hp1 : (i + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
      have hend_all := no_next_color_at_bicolorDeg_one hφ hne
        ⟨v₀ :: u_k :: rest_vs, hw, rfl, hlast, hnodup⟩ (List.cons_ne_nil _ _) halt_all hdeg
      have hend_rest : ∀ e' ∈ G.edges, y_k ∈ G.ends e' →
          φ e' ≠ some (if rest.length % 2 = 0 then c₂ else c₁) := by
        intro e' he' hy'
        have h := hend_all e' he' hy'
        simp only [List.length_cons] at h
        by_cases hp : rest.length % 2 = 0
        · have hp1 : (rest.length + 1) % 2 = 1 := by omega
          simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
        · have hp1 : (rest.length + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte] at h ⊢; exact h
      have hfuel : rest.length ≤ G.edges.card := by
        have hnd : rest.Nodup := hpath_rest.nodup
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun e' he' => hpath_rest.edges_mem (List.mem_toFinset.mp he')
      have hres := traceAltStep_of_path hφ hpath_rest halt_rest hend_rest (len := 1) hfuel
      rw [hres]
      simp only [List.length_cons, Prod.mk.injEq, true_and]
      omega

/-- **Subcase 2b 2-endpoint set**: the at most 2 endpoints of the `{ζ, η}`-component of `w` under `φ`. -/
noncomputable def bicolorEndpoints [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (φ : E → Option ℕ) (ζ η : ℕ) (w : V) : Finset V :=
  {(traceAltStep G φ ζ η G.edges.card w 0).1, (traceAltStep G φ η ζ G.edges.card w 0).1}

theorem card_bicolorEndpoints_le_two [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (φ : E → Option ℕ) (ζ η : ℕ) (w : V) :
    (bicolorEndpoints G φ ζ η w).card ≤ 2 :=
  Finset.card_le_two

theorem mem_bicolorEndpoints_of_related [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {ζ η : ℕ} (hζ : ζ ∈ Finset.Icc 1 κ) (hη : η ∈ Finset.Icc 1 κ) (hne : ζ ≠ η)
    {w y : V} (hrel : BicolorRelated G φ ζ η y w)
    (hdeg : bicolorDeg G φ ζ η y = 1) :
    y ∈ bicolorEndpoints G φ ζ η w := by
  obtain ⟨Q, hQ⟩ := hrel.symm
  have hfuel : Q.length ≤ G.edges.card := by
    rw [← List.toFinset_card_of_nodup hQ.1.nodup]
    exact Finset.card_le_card fun e he => hQ.1.edges_mem (List.mem_toFinset.mp he)
  rw [bicolorEndpoints, Finset.mem_insert, Finset.mem_singleton]
  cases Q with
  | nil =>
    have hwy : w = y := hQ.1.eq_of_nil
    subst hwy
    have hlt2 : bicolorDeg G φ ζ η w < 2 := by omega
    rw [bicolorDeg_lt_two_iff hφ hζ hη hne] at hlt2
    rcases hlt2 with hζm | hηm
    · left
      have hres := traceAltStep_of_path hφ hQ.1 (EdgeGraph.AltColors.nil φ ζ η)
        (fun e he hw => by simpa using (EdgeGraph.mem_miss.mp hζm).2 e he hw) (len := 0) hfuel
      exact (congrArg Prod.fst hres).symm
    · right
      have hres := traceAltStep_of_path hφ hQ.1 (EdgeGraph.AltColors.nil φ η ζ)
        (fun e he hw => by simpa using (EdgeGraph.mem_miss.mp hηm).2 e he hw) (len := 0) hfuel
      exact (congrArg Prod.fst hres).symm
  | cons e rest =>
    rcases hQ.2 with h1 | h2
    · left
      have hend := no_next_color_at_bicolorDeg_one hφ hne hQ.1 (List.cons_ne_nil _ _) h1 hdeg
      have hres := traceAltStep_of_path hφ hQ.1 h1 hend (len := 0) hfuel
      exact (congrArg Prod.fst hres).symm
    · right
      have hdeg' : bicolorDeg G φ η ζ y = 1 := by rwa [bicolorDeg_symm]
      have hend := no_next_color_at_bicolorDeg_one hφ hne.symm hQ.1 (List.cons_ne_nil _ _) h2 hdeg'
      have hres := traceAltStep_of_path hφ hQ.1 h2 hend (len := 0) hfuel
      exact (congrArg Prod.fst hres).symm

/-- **Path prefix helper for `P_j.tail`**: any simple path `R` starting at `y` whose edges are
all colored `γ` or `δ` under proper `φ` (`γ ≠ δ`, `γ, δ ∈ [κ]`), with `bicolorDeg G φ γ δ y = 1`,
is a prefix of `G.maxAltPath κ φ γ δ y`. -/
theorem path_eq_take_maxAltPath [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {γ δ : ℕ} (hγ : γ ∈ Finset.Icc 1 κ) (hδ : δ ∈ Finset.Icc 1 κ) (hne : γ ≠ δ)
    {y z : V} {R : List E} (hpath : G.IsPathFrom y z R)
    (hcol : ∀ e ∈ R, φ e = some γ ∨ φ e = some δ)
    (hdeg : bicolorDeg G φ γ δ y = 1) :
    R = (G.maxAltPath κ φ γ δ y).take R.length := by
  have hmiss : γ ∈ G.miss κ φ y ∨ δ ∈ G.miss κ φ y :=
    (bicolorDeg_lt_two_iff hφ hγ hδ hne y).mp (by omega)
  have hmax := G.maxAltPath_spec hφ hγ hδ hmiss
  set Q := G.maxAltPath κ φ γ δ y
  have hndR : R.Nodup := hpath.nodup
  obtain ⟨vsR, hwR, hheadR, _, _⟩ := hpath
  obtain ⟨vsQ, hwQ, hheadQ, hlastQ, _⟩ := hmax.1.1
  -- Helper: prefix equality of both edges and vertices up to `k ≤ R.length`.
  have hpref : ∀ k (hk : k ≤ R.length),
      ∃ hkQ : k ≤ Q.length,
        (∀ i (hi : i < k), R[i]'(by omega) = Q[i]'(by omega)) ∧
        vsR[k]'(by have := hwR.1; omega) = vsQ[k]'(by have := hwQ.1; omega) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Nat.zero_le _, fun i hi => by omega, ?_⟩
      have hneR : vsR ≠ [] := by intro h; rw [h] at hheadR; simp at hheadR
      have hneQ : vsQ ≠ [] := by intro h; rw [h] at hheadQ; simp at hheadQ
      rw [List.head?_eq_some_head hneR, List.head_eq_getElem_zero, Option.some.injEq] at hheadR
      rw [List.head?_eq_some_head hneQ, List.head_eq_getElem_zero, Option.some.injEq] at hheadQ
      exact hheadR.trans hheadQ.symm
    | succ k ih =>
      obtain ⟨hkQ, hEqE, hEqV⟩ := ih (by omega)
      have hstR := hwR.2 k (by omega)
      have hcolR_k := hcol R[k] (List.getElem_mem (by omega))
      -- Show `k < Q.length` (otherwise `Q` ended at `vsQ[k] = vsR[k]`, contradicting maximality!).
      have hk_lt_Q : k < Q.length := by
        by_contra hnot
        have hkeq : k = Q.length := by omega
        have hendQ : vsQ[k]'(by have := hwQ.1; omega) = G.maxAltPathEnd κ φ γ δ y := by
          have hneQ : vsQ ≠ [] := by intro h; rw [h] at hheadQ; simp at hheadQ
          rw [List.getLast?_eq_some_getLast hneQ, Option.some.injEq, List.getLast_eq_getElem] at hlastQ
          have hidx : vsQ.length - 1 = k := by have := hwQ.1; omega
          simpa [hidx] using hlastQ
        have hy_end : vsR[k]'(by have := hwR.1; omega) = G.maxAltPathEnd κ φ γ δ y :=
          hEqV.trans hendQ
        have hmem_e : G.maxAltPathEnd κ φ γ δ y ∈ G.ends R[k] := by
          rw [← hy_end, hstR.2]; exact Sym2.mem_mk_left _ _
        cases k with
        | zero =>
          have hQnil : Q = [] := List.eq_nil_of_length_eq_zero hkeq.symm
          have hboth := hmax.2.1 hQnil
          have hy0 : G.maxAltPathEnd κ φ γ δ y = y :=
            ((hQnil ▸ hmax.1.1) : G.IsPathFrom y (G.maxAltPathEnd κ φ γ δ y) []).eq_of_nil.symm
          rw [hy0] at hmem_e
          rcases hcolR_k with hγc | hδc
          · exact (EdgeGraph.mem_miss.mp hboth.1).2 R[0] hstR.1 hmem_e hγc
          · exact (EdgeGraph.mem_miss.mp hboth.2).2 R[0] hstR.1 hmem_e hδc
        | succ k' =>
          have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hmiss_end := (hmax.2.2 hQne).2
          have hne_prev : R[k']'(by omega) ≠ R[k' + 1]'(by omega) := by
            intro he
            have hinj := List.nodup_iff_injective_getElem.mp hndR
            have hfin := hinj (a₁ := ⟨k', by omega⟩) (a₂ := ⟨k' + 1, by omega⟩) he
            have := congrArg Fin.val hfin; dsimp at this; omega
          have hstPrev := hwR.2 k' (by omega)
          have hmem_prev : G.maxAltPathEnd κ φ γ δ y ∈ G.ends (R[k']'(by omega)) := by
            rw [← hy_end, hstPrev.2]; exact Sym2.mem_mk_right _ _
          rcases hcol (R[k']'(by omega)) (List.getElem_mem (by omega)) with hc1 | hc2
          · rcases hcolR_k with hc1' | hc2'
            · exact hφ.2 _ hstPrev.1 _ hstR.1 hne_prev ⟨_, hmem_prev, hmem_e⟩ γ hc1 hc1'
            · rcases hmiss_end with hγm | hδm
              · exact (EdgeGraph.mem_miss.mp hγm).2 _ hstPrev.1 hmem_prev hc1
              · exact (EdgeGraph.mem_miss.mp hδm).2 _ hstR.1 hmem_e hc2'
          · rcases hcolR_k with hc1' | hc2'
            · rcases hmiss_end with hγm | hδm
              · exact (EdgeGraph.mem_miss.mp hγm).2 _ hstR.1 hmem_e hc1'
              · exact (EdgeGraph.mem_miss.mp hδm).2 _ hstPrev.1 hmem_prev hc2
            · exact hφ.2 _ hstPrev.1 _ hstR.1 hne_prev ⟨_, hmem_prev, hmem_e⟩ δ hc2 hc2'
      -- Now `k < Q.length`, show `R[k] = Q[k]`!
      have hstQ := hwQ.2 k hk_lt_Q
      have hRk_eq_Qk : R[k]'(by omega) = Q[k]'hk_lt_Q := by
        have hcolQ_k : φ (Q[k]'hk_lt_Q) = some γ ∨ φ (Q[k]'hk_lt_Q) = some δ := by
          rcases hmax.1.2 with ha | hb
          · have := ha k hk_lt_Q; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
          · have := hb k hk_lt_Q; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
        have hmemR : vsR[k]'(by have := hwR.1; omega) ∈ G.ends (R[k]'(by omega)) := by
          rw [hstR.2]; exact Sym2.mem_mk_left _ _
        have hmemQ : vsR[k]'(by have := hwR.1; omega) ∈ G.ends (Q[k]'hk_lt_Q) := by
          rw [hEqV, hstQ.2]; exact Sym2.mem_mk_left _ _
        cases k with
        | zero =>
          have hy_eq : vsR[0]'(by have := hwR.1; omega) = y := by
            have hneR : vsR ≠ [] := by intro h; rw [h] at hheadR; simp at hheadR
            rw [List.head?_eq_some_head hneR, List.head_eq_getElem_zero, Option.some.injEq] at hheadR
            exact hheadR
          have h1 : R[0]'(by omega) ∈ bicolorIncident G φ γ δ y :=
            mem_bicolorIncident.mpr ⟨hstR.1, hy_eq ▸ hmemR, hcolR_k⟩
          have h2 : Q[0]'hk_lt_Q ∈ bicolorIncident G φ γ δ y :=
            mem_bicolorIncident.mpr ⟨hstQ.1, hy_eq ▸ hmemQ, hcolQ_k⟩
          exact Finset.card_le_one.mp (by rw [← bicolorDeg]; exact le_of_eq hdeg) _ h1 _ h2
        | succ k' =>
          have hprev_eq := hEqE k' (by omega)
          have hneR : R[k']'(by omega) ≠ R[k' + 1]'(by omega) := by
            intro he
            have hinj := List.nodup_iff_injective_getElem.mp hndR
            have hfin := hinj (a₁ := ⟨k', by omega⟩) (a₂ := ⟨k' + 1, by omega⟩) he
            have := congrArg Fin.val hfin; dsimp at this; omega
          have hneQ : Q[k']'(by omega) ≠ Q[k' + 1]'hk_lt_Q := by
            intro he
            have hinj := List.nodup_iff_injective_getElem.mp hmax.1.1.nodup
            have hfin := hinj (a₁ := ⟨k', by omega⟩) (a₂ := ⟨k' + 1, hk_lt_Q⟩) he
            have := congrArg Fin.val hfin; dsimp at this; omega
          have hstPrev := hwR.2 k' (by omega)
          have hmemPrev : vsR[k' + 1]'(by have := hwR.1; omega) ∈ G.ends (R[k']'(by omega)) := by
            rw [hstPrev.2]; exact Sym2.mem_mk_right _ _
          rcases hcol (R[k']'(by omega)) (List.getElem_mem (by omega)) with hc1 | hc2
          · have hR_δ : φ (R[k' + 1]'(by omega)) = some δ := hcolR_k.resolve_left fun h =>
              hφ.2 _ hstPrev.1 _ hstR.1 hneR ⟨_, hmemPrev, hmemR⟩ γ hc1 h
            have hQ_δ : φ (Q[k' + 1]'hk_lt_Q) = some δ := hcolQ_k.resolve_left fun h =>
              hφ.2 _ (hprev_eq ▸ hstPrev.1) _ hstQ.1 hneQ ⟨_, hprev_eq ▸ hmemPrev, hmemQ⟩ γ
                (hprev_eq ▸ hc1) h
            exact hφ.eq_of_mem_ends_color hstR.1 hstQ.1 hmemR hmemQ hR_δ hQ_δ
          · have hR_γ : φ (R[k' + 1]'(by omega)) = some γ := hcolR_k.resolve_right fun h =>
              hφ.2 _ hstPrev.1 _ hstR.1 hneR ⟨_, hmemPrev, hmemR⟩ δ hc2 h
            have hQ_γ : φ (Q[k' + 1]'hk_lt_Q) = some γ := hcolQ_k.resolve_right fun h =>
              hφ.2 _ (hprev_eq ▸ hstPrev.1) _ hstQ.1 hneQ ⟨_, hprev_eq ▸ hmemPrev, hmemQ⟩ δ
                (hprev_eq ▸ hc2) h
            exact hφ.eq_of_mem_ends_color hstR.1 hstQ.1 hmemR hmemQ hR_γ hQ_γ
      refine ⟨by omega, fun i hi => ?_, ?_⟩
      · by_cases hik : i < k
        · exact hEqE i hik
        · have hik_eq : i = k := by omega
          subst hik_eq; exact hRk_eq_Qk
      · have hs := hstR.2.symm.trans ((congrArg G.ends hRk_eq_Qk).trans hstQ.2)
        rw [hEqV, Sym2.eq_iff] at hs
        rcases hs with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
  obtain ⟨hRleQ, hEqE, _⟩ := hpref R.length le_rfl
  refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hRleQ]) fun i hi _ => ?_
  rw [List.getElem_take]
  exact hEqE i hi

end Vizing.MSVA
