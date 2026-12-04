module

public import Vizing.Final.MultiInterfaces
public import Vizing.Final.WrapUp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Per-edge `O(Δ + n)` Vizing fan and chain bounds and no-isolated-vertex helpers

This file provides the `O(Δ + n)` per-edge running-time bounds for extending a partial edge
coloring by one edge via a Vizing fan and Vizing chain (Lemma 4.2 for simple graphs and
Lemma A.3 with `multiVizing` for loopless multigraphs), as required by Case 1 of Lemma C.4 and the
`Δ ≥ n` multigraph bypass of Corollary C.1, part 2 (`small-delta.tex:61, 109-123`) of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear
Time* (arXiv:2410.05240v3):

* `vizingExtendEdge_spec_vert`: for any simple graph `G` on `V` (`n = Fintype.card V`),
  `vizingExtendEdge G χ e` extends `χ` to `e` in at most `4 * G.maxDeg + n + 2` steps (and
  `≤ 5 * n + 2` steps), using `EdgeGraph.IsPathFrom.length_le_card_univ` (`|P| + 1 ≤ n`).
* `vizingColorRemaining_spec_vert`: extends `χ` to every edge in `es` in at most
  `es.length * (4 * G.maxDeg + n + 2)` (and `≤ es.length * (5 * n + 2)`) steps.
* `multiVizingExtendEdge_spec_vert`: wrapper highlighting the `≤ 11 * G.maxDeg + n + 2` bound of
  `multiVizingExtendEdge_spec` (`Vizing/Final/MultiInterfaces.lean`).
* `multiVizingColorRemaining` and `multiVizingColorRemaining_spec`: loop extending a partial
  `(G.maxDeg + G.maxMult)`-edge coloring of any loopless multigraph `G` to every edge in `es` in
  at most `es.length * (11 * G.maxDeg + n + 2)` (and `≤ es.length * (11 * G.maxDeg + m + 2)`)
  steps.
* Handshaking and no-isolated-vertex bridges: `sum_deg_eq_two_mul_card_edges`,
  `two_mul_card_edges_le_card_mul_maxDeg`, `card_le_two_mul_card_edges_of_no_isolated`,
  `no_isolated_ofSimpleGraph`, `no_isolated_ofEdgeList`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Vizing

/-! ### Handshaking and no-isolated-vertex bounds -/

section Handshaking

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Handshaking identity on `EdgeGraph`: `∑ v : V, G.deg v = 2 * G.edges.card`. -/
theorem sum_deg_eq_two_mul_card_edges (G : EdgeGraph V E) :
    ∑ v : V, G.deg v = 2 * G.edges.card := by
  have hswap : ∑ v : V, (G.incident v).card =
      ∑ e ∈ G.edges, (Finset.univ.filter fun v : V => v ∈ G.ends e).card := by
    calc ∑ v : V, (G.incident v).card
        = ∑ v : V, ∑ e ∈ G.edges, if v ∈ G.ends e then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [EdgeGraph.incident, Finset.card_filter]
      _ = ∑ e ∈ G.edges, ∑ v : V, if v ∈ G.ends e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ G.edges, (Finset.univ.filter fun v : V => v ∈ G.ends e).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
  have htwo : ∀ e ∈ G.edges, (Finset.univ.filter fun v : V => v ∈ G.ends e).card = 2 := by
    intro e he
    let u := (G.ends e).out.1
    let v := (G.ends e).out.2
    have huv : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
    have hne : u ≠ v := G.ne_of_ends_eq he huv
    have hfilt : (Finset.univ.filter fun w : V => w ∈ G.ends e) = ({u, v} : Finset V) := by
      ext w
      simp [huv, Sym2.mem_iff]
    rw [hfilt, Finset.card_pair hne]
  calc ∑ v : V, G.deg v
      = ∑ e ∈ G.edges, (Finset.univ.filter fun v : V => v ∈ G.ends e).card := hswap
    _ = ∑ _e ∈ G.edges, 2 := Finset.sum_congr rfl htwo
    _ = 2 * G.edges.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Handshaking upper bound: `2 * G.edges.card ≤ Fintype.card V * G.maxDeg`. -/
theorem two_mul_card_edges_le_card_mul_maxDeg (G : EdgeGraph V E) :
    2 * G.edges.card ≤ Fintype.card V * G.maxDeg := by
  calc 2 * G.edges.card
      = ∑ v : V, G.deg v := (sum_deg_eq_two_mul_card_edges G).symm
    _ ≤ ∑ _v : V, G.maxDeg := Finset.sum_le_sum fun v _ => G.deg_le_maxDeg v
    _ = Fintype.card V * G.maxDeg := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- No-isolated-vertex lower bound on edges: if every vertex has positive degree, then
`Fintype.card V ≤ 2 * G.edges.card`. -/
theorem card_le_two_mul_card_edges_of_no_isolated {G : EdgeGraph V E}
    (hno : ∀ v : V, 0 < G.deg v) : Fintype.card V ≤ 2 * G.edges.card := by
  calc Fintype.card V
      = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.deg v := Finset.sum_le_sum fun v _ => hno v
    _ = 2 * G.edges.card := sum_deg_eq_two_mul_card_edges G

/-- Bridge from `SmallDegreeEdgeColoringStatement`'s no-isolated-vertex condition
`∀ v, ∃ w, G.Adj v w` to `∀ v, 0 < (EdgeGraph.ofSimpleGraph G es hes).deg v`. -/
theorem no_isolated_ofSimpleGraph {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (hno : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w) :
    ∀ v : Fin n, 0 < (EdgeGraph.ofSimpleGraph G es hes).deg v := by
  intro v
  rw [EdgeGraph.deg_ofSimpleGraph hes v]
  obtain ⟨w, hvw⟩ := hno v
  exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

/-- Bridge from `SmallDegreeMultigraphEdgeColoringStatement`'s no-isolated-vertex condition
`∀ v, 0 < multiDegree es v` to `∀ v, 0 < (EdgeGraph.ofEdgeList es hloop).deg v`. -/
theorem no_isolated_ofEdgeList {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (hno : ∀ v : Fin n, 0 < multiDegree es v) :
    ∀ v : Fin n, 0 < (EdgeGraph.ofEdgeList es hloop).deg v := by
  intro v
  rw [EdgeGraph.deg_ofEdgeList es hloop v]
  exact hno v

end Handshaking

/-! ### Simple-graph `O(Δ + n)` per-edge extension (Lemma 4.2) -/

section SimplePerEdge

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Per-edge `O(Δ + n)` bound for `vizingExtendEdge` (Lemma 4.2, simple graphs).**

A maximal alternating path `P` of a proper partial coloring visits each vertex at most once, so
`|P| + 1 ≤ |V|` (`EdgeGraph.IsPathFrom.length_le_card_univ`). Together with `vizingFan_spec`
(`≤ 3 * Δ`) and `lemma_4_2` (`≤ Δ + |P| + 1`), `vizingExtendEdge` extends `χ` to an uncolored
edge `e` in at most `4 * Δ + n + 2` steps (and at most `5 * n + 2` steps, since `Δ < n`). -/
theorem vizingExtendEdge_spec_vert {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    {e : E} (he : e ∈ G.uncolored χ) :
    let res := vizingExtendEdge G χ e
    G.ExtendsToEdge (G.maxDeg + 1) χ res.1 e ∧
    (G.uncolored res.1).card + 1 ≤ (G.uncolored χ).card ∧
    res.2 ≤ 4 * G.maxDeg + Fintype.card V + 2 ∧
    res.2 ≤ 5 * Fintype.card V + 2 := by
  have he_mem : e ∈ G.edges ∧ χ e = none := EdgeGraph.mem_uncolored.mp he
  have hclr : ∀ x, pickMissingColor G (G.maxDeg + 1) χ x ∈ G.miss (G.maxDeg + 1) χ x := fun x =>
    pickMissingColor_mem hχ (by have := G.deg_le_maxDeg x; omega)
  have hspec0 := vizingExtendEdge_spec hsimp hχ he
  dsimp only [vizingExtendEdge]
  rw [dite_eq_left_of_eq_true (eq_true he_mem)]
  set u := (G.ends e).out.1
  set v := (G.ends e).out.2
  have huv : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
  set clr := pickMissingColor G (G.maxDeg + 1) χ
  have hfan := G.vizingFan_spec hsimp hclr he_mem.1 huv he_mem.2 (hclr u)
  set fanRes := G.vizingFan (G.maxDeg + 1) χ clr u v e (clr u)
  have hF : G.IsVizingFan (G.maxDeg + 1) χ fanRes.1 := hfan.1
  have hv := G.lemma_4_2 hχ hF
  set P := G.vizingPath (G.maxDeg + 1) χ fanRes.1
  have hP_le_n : P.length ≤ Fintype.card V := by
    dsimp only [P, EdgeGraph.vizingPath]
    split_ifs with htriv
    · simp
    · have hpspec := G.vizingPath_spec hχ hF htriv
      dsimp only [EdgeGraph.vizingPath] at hpspec
      rw [ite_eq_right_iff.mpr fun h => absurd h htriv] at hpspec
      have hlen := hpspec.1.1.1.length_le_card_univ
      omega
  have hdeg_le : G.deg u ≤ G.maxDeg := G.deg_le_maxDeg u
  have hΔ_pos : 1 ≤ G.maxDeg := G.one_le_maxDeg_of_nonempty ⟨e, he_mem.1⟩
  have hΔ_lt_n : G.maxDeg + 1 ≤ Fintype.card V := G.maxDeg_add_one_le_card hsimp hΔ_pos
  have hfan_steps : fanRes.2 ≤ 3 * G.deg u := hfan.2.2.2.2.2
  have hv_steps : (G.vizing (G.maxDeg + 1) χ fanRes.1).2 ≤ G.maxDeg + P.length + 1 := hv.2
  have hstep_n : fanRes.2 + (G.vizing (G.maxDeg + 1) χ fanRes.1).2 + 1 ≤
      4 * G.maxDeg + Fintype.card V + 2 := by omega
  have hstep_5n : fanRes.2 + (G.vizing (G.maxDeg + 1) χ fanRes.1).2 + 1 ≤
      5 * Fintype.card V + 2 := by omega
  have hext : G.ExtendsToEdge (G.maxDeg + 1) χ (G.vizing (G.maxDeg + 1) χ fanRes.1).1 e := by
    simpa [vizingExtendEdge, he_mem, u, v, clr, fanRes] using hspec0.1
  have hcard : (G.uncolored (G.vizing (G.maxDeg + 1) χ fanRes.1).1).card + 1 ≤
      (G.uncolored χ).card := by
    simpa [vizingExtendEdge, he_mem, u, v, clr, fanRes] using hspec0.2.1
  exact ⟨hext, hcard, hstep_n, hstep_5n⟩

/-- **Multi-edge `O(Δ + n)` bound for `vizingColorRemaining` (Lemma C.4, Case 1, simple graphs).**

Extends `χ` to every edge in `es` (preserving all already-colored edges) in at most
`es.length * (4 * G.maxDeg + Fintype.card V + 2)` steps (and `≤ es.length * (5 * Fintype.card V + 2)`
steps). -/
theorem vizingColorRemaining_spec_vert {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    ∀ (es : List E) (χ : E → Option ℕ),
      (∀ e ∈ es, e ∈ G.edges) →
      G.IsPartialColoring (G.maxDeg + 1) χ →
      let res := vizingColorRemaining G es χ
      G.IsPartialColoring (G.maxDeg + 1) res.1 ∧
      (∀ e ∈ G.edges, χ e ≠ none → res.1 e ≠ none) ∧
      (∀ e ∈ es, res.1 e ≠ none) ∧
      res.2 ≤ es.length * (4 * G.maxDeg + Fintype.card V + 2) ∧
      res.2 ≤ es.length * (5 * Fintype.card V + 2) := by
  intro es
  induction es with
  | nil =>
    intro χ _ hχ
    exact ⟨hχ, fun _ _ h => h, fun _ h => by simp at h, by simp [vizingColorRemaining],
      by simp [vizingColorRemaining]⟩
  | cons e es ih =>
    intro χ hmem hχ
    have he_mem : e ∈ G.edges := hmem e (List.mem_cons_self ..)
    have hes_mem : ∀ e' ∈ es, e' ∈ G.edges := fun e' he' => hmem e' (List.mem_cons_of_mem _ he')
    set step := vizingExtendEdge G χ e
    have hstep : G.IsPartialColoring (G.maxDeg + 1) step.1 ∧
        (∀ e' ∈ G.edges, χ e' ≠ none → step.1 e' ≠ none) ∧
        step.1 e ≠ none ∧
        step.2 ≤ 4 * G.maxDeg + Fintype.card V + 2 ∧
        step.2 ≤ 5 * Fintype.card V + 2 := by
      by_cases hnone : χ e = none
      · have he_unc : e ∈ G.uncolored χ := EdgeGraph.mem_uncolored.mpr ⟨he_mem, hnone⟩
        have hv := vizingExtendEdge_spec_vert hsimp hχ he_unc
        exact ⟨hv.1.1, hv.1.2.2, hv.1.2.1 e (Finset.mem_singleton_self e), hv.2.2.1, hv.2.2.2⟩
      · have hnot : ¬ (e ∈ G.edges ∧ χ e = none) := fun h => hnone h.2
        have hstep_eq : step = (χ, 1) := by
          unfold step vizingExtendEdge
          exact dite_eq_right_of_eq_false (eq_false hnot)
        rw [hstep_eq]
        exact ⟨hχ, fun _ _ h => h, hnone, by omega, by omega⟩
    have hih := ih step.1 hes_mem hstep.1
    dsimp only [vizingColorRemaining]
    refine ⟨hih.1, fun e' he' hne => hih.2.1 e' he' (hstep.2.1 e' he' hne), ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hih.2.1 e' he_mem hstep.2.2.1
      · exact hih.2.2.1 e' he'
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hih.2.2.2.1 hstep.2.2.2.1
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hih.2.2.2.2 hstep.2.2.2.2

end SimplePerEdge

/-! ### Multigraph `O(Δ + n)` per-edge extension (Lemma A.3 + `multiVizing`) -/

section MultiPerEdge

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Per-edge `O(Δ + n)` bound for `multiVizingExtendEdge` (Lemma A.3 + multigraph Vizing chain).**

Re-exports the vertex-count bound `≤ 11 * G.maxDeg + Fintype.card V + 2` from
`multiVizingExtendEdge_spec` (`Vizing/Final/MultiInterfaces.lean`) alongside the edge-count bound. -/
theorem multiVizingExtendEdge_spec_vert {G : EdgeGraph V E}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    {e : E} (he : e ∈ G.uncolored χ) :
    let res := multiVizingExtendEdge G χ e
    G.ExtendsToEdge (G.maxDeg + G.maxMult) χ res.1 e ∧
    (G.uncolored res.1).card + 1 ≤ (G.uncolored χ).card ∧
    res.2 ≤ 11 * G.maxDeg + Fintype.card V + 2 ∧
    res.2 ≤ 11 * G.maxDeg + G.edges.card + 2 := by
  have h := multiVizingExtendEdge_spec hχ he
  exact ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1⟩

/-- Multigraph loop extending a partial `(G.maxDeg + G.maxMult)`-edge coloring `χ` to every edge in
`es` via `multiVizingExtendEdge` (Lemma A.3 + multigraph Vizing chain). -/
noncomputable def multiVizingColorRemaining (G : EdgeGraph V E) :
    List E → (E → Option ℕ) → (E → Option ℕ) × ℕ
  | [], χ => (χ, 0)
  | e :: es, χ =>
    let step := multiVizingExtendEdge G χ e
    let rest := multiVizingColorRemaining G es step.1
    (rest.1, step.2 + rest.2)

/-- **Multi-edge `O(Δ + n)` bound for `multiVizingColorRemaining` (Corollary C.1, part 2).**

Extends a partial `(G.maxDeg + G.maxMult)`-edge coloring `χ` of any loopless multigraph `G` to
every edge in `es` (preserving all already-colored edges) in at most
`es.length * (11 * G.maxDeg + Fintype.card V + 2)` steps (and at most
`es.length * (11 * G.maxDeg + G.edges.card + 2)` steps). -/
theorem multiVizingColorRemaining_spec {G : EdgeGraph V E} :
    ∀ (es : List E) (χ : E → Option ℕ),
      (∀ e ∈ es, e ∈ G.edges) →
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ →
      let res := multiVizingColorRemaining G es χ
      G.IsPartialColoring (G.maxDeg + G.maxMult) res.1 ∧
      (∀ e ∈ G.edges, χ e ≠ none → res.1 e ≠ none) ∧
      (∀ e ∈ es, res.1 e ≠ none) ∧
      res.2 ≤ es.length * (11 * G.maxDeg + Fintype.card V + 2) ∧
      res.2 ≤ es.length * (11 * G.maxDeg + G.edges.card + 2) := by
  intro es
  induction es with
  | nil =>
    intro χ _ hχ
    exact ⟨hχ, fun _ _ h => h, fun _ h => by simp at h, by simp [multiVizingColorRemaining],
      by simp [multiVizingColorRemaining]⟩
  | cons e es ih =>
    intro χ hmem hχ
    have he_mem : e ∈ G.edges := hmem e (List.mem_cons_self ..)
    have hes_mem : ∀ e' ∈ es, e' ∈ G.edges := fun e' he' => hmem e' (List.mem_cons_of_mem _ he')
    set step := multiVizingExtendEdge G χ e
    have hstep : G.IsPartialColoring (G.maxDeg + G.maxMult) step.1 ∧
        (∀ e' ∈ G.edges, χ e' ≠ none → step.1 e' ≠ none) ∧
        step.1 e ≠ none ∧
        step.2 ≤ 11 * G.maxDeg + Fintype.card V + 2 ∧
        step.2 ≤ 11 * G.maxDeg + G.edges.card + 2 := by
      by_cases hnone : χ e = none
      · have he_unc : e ∈ G.uncolored χ := EdgeGraph.mem_uncolored.mpr ⟨he_mem, hnone⟩
        have hv := multiVizingExtendEdge_spec_vert hχ he_unc
        exact ⟨hv.1.1, hv.1.2.2, hv.1.2.1 e (Finset.mem_singleton_self e), hv.2.2.1, hv.2.2.2⟩
      · have hnot : ¬ (e ∈ G.edges ∧ χ e = none) := fun h => hnone h.2
        have hstep_eq : step = (χ, 1) := by
          unfold step multiVizingExtendEdge
          exact dite_eq_right_of_eq_false (eq_false hnot)
        rw [hstep_eq]
        exact ⟨hχ, fun _ _ h => h, hnone, by omega, by omega⟩
    have hih := ih step.1 hes_mem hstep.1
    dsimp only [multiVizingColorRemaining]
    refine ⟨hih.1, fun e' he' hne => hih.2.1 e' he' (hstep.2.1 e' he' hne), ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hih.2.1 e' he_mem hstep.2.2.1
      · exact hih.2.2.1 e' he'
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hih.2.2.2.1 hstep.2.2.2.1
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hih.2.2.2.2 hstep.2.2.2.2

end MultiPerEdge

end Vizing
