module

public import Mathlib.Data.Nat.Log
public import Vizing.Bipartite.ColorCombine
import Mathlib.Tactic.Ring

/-!
# Theorem 3.1: recursive Euler-partition model, correctness, call count, and work bound

This file models the recursive algorithm of **Theorem 3.1** (`thm:main:bipartite`, Section 3 of
`bipartite.tex`) using the building blocks of `Vizing/Bipartite/ColorCombine.lean`:

* `bipartiteColorRec` and `bipartiteColorRec_isFull`: recursive Euler-partition model proving
  that every bipartite graph `G` with a `SubgraphEulerPartition G` receives a full `Δ`-edge
  coloring (`G.IsFullColoring G.maxDeg χ`).
* `bipartiteColorRec_bounds`: proves the per-node Lemma 3.2 call count
  `topCalls ≤ 40 * Δ * (log₂(max |V| 1) + 1)` (`O(Δ · log n)`) and the total work recurrence
  `work ≤ 81 * m * (log₂(max |V| 1) + 1) * (clog₂ Δ + 1)` (`Õ(m)`).
* `theorem_3_1_model` and `theorem_3_1_model_simple`: main model theorems instantiated with
  Algorithm 1 (`bipExtStepOfAlg1`), including the bridge to `IsEdgeColoring` on `SimpleGraph (Fin n)`.
* `example_theorem_3_1_C4`: explicit construction on the 4-cycle `C₄` showing that all hypotheses
  (`IsBipartite`, `SubgraphEulerPartition`, `BipExtStep`) hold simultaneously.
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-- Output of the recursive model of Theorem 3.1 on a subgraph `G.restrict H hH`:
* `χ`: the resulting full `Δ`-edge coloring,
* `topCalls`: the number of Lemma 3.2 invocations at the root node (`0` if `Δ ≤ 1`),
* `work`: total abstract work, charging `|H|` for the Euler partition and color-class setup at
  each node plus `|H| / Δ + 1` per Lemma 3.2 invocation (representing `O(m' / Δ')` times the
  polylogarithmic factor of Lemma 3.2). -/
structure BipColorRecOut (E : Type*) where
  χ : E → Option ℕ
  topCalls : ℕ
  work : ℕ

/-- Recursive construction of **Theorem 3.1** together with its inductive full-coloring proof
(so that `extendMatching` receives valid partial-coloring preconditions at each recursive step). -/
noncomputable def bipartiteColorRecAux [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (hbip : G.toSimpleGraph.IsBipartite)
    (euler : SubgraphEulerPartition G) (extStep : BipExtStep V E)
    (H : Finset E) (hH : H ⊆ G.edges) :
    { out : BipColorRecOut E // (G.restrict H hH).IsFullColoring (G.restrict H hH).maxDeg out.χ } :=
  let GH := G.restrict H hH
  let Δ := GH.maxDeg
  if h0 : Δ = 0 then
    ⟨{ χ := fun _ => none, topCalls := 0, work := 0 }, by
      have hHempty : H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hu_ex : ∃ u, u ∈ GH.ends e :=
          Sym2.ind (fun u v => ⟨u, Sym2.mem_mk_left u v⟩) (GH.ends e)
        obtain ⟨u, hu⟩ := hu_ex
        have hpos : 0 < GH.deg u := Finset.card_pos.mpr ⟨e, mem_incident.mpr ⟨he, hu⟩⟩
        have hle : GH.deg u ≤ Δ := GH.deg_le_maxDeg u
        omega
      refine ⟨⟨fun e he => absurd he (by simp [restrict, hHempty]),
               fun e₁ he₁ => absurd he₁ (by simp [restrict, hHempty])⟩,
              fun e he => absurd he (by simp [restrict, hHempty])⟩⟩
  else if h1 : Δ = 1 then
    ⟨{ χ := fun e => if e ∈ H then some 1 else none, topCalls := 0, work := H.card }, by
      refine ⟨⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ c hc₁ hc₂ => ?_⟩,
              fun e he => ?_⟩
      · have heH : e ∈ H := he
        simp only [heH, ↓reduceIte, Option.some.injEq] at hc
        rw [← hc]
        exact ⟨le_rfl, le_of_eq h1.symm⟩
      · have hdeg : GH.deg v ≤ 1 := h1 ▸ GH.deg_le_maxDeg v
        have hmem₁ : e₁ ∈ GH.incident v := mem_incident.mpr ⟨he₁, hv₁⟩
        have hmem₂ : e₂ ∈ GH.incident v := mem_incident.mpr ⟨he₂, hv₂⟩
        have htwo : 2 ≤ GH.deg v := by
          have hsub : ({e₁, e₂} : Finset E) ⊆ GH.incident v := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at hle; exact hle
        omega
      · have heH : e ∈ H := he; simp [heH]⟩
  else
    have h2 : 2 ≤ Δ := by omega
    let sp := euler.split H hH h2
    let E₁ := sp.1
    let E₂ := sp.2
    have hE₁_H : E₁ ⊆ H := Finset.subset_union_left.trans (euler.union H hH h2).subset
    have hE₂_H : E₂ ⊆ H := Finset.subset_union_right.trans (euler.union H hH h2).subset
    have hE₁ : E₁ ⊆ G.edges := hE₁_H.trans hH
    have hE₂ : E₂ ⊆ G.edges := hE₂_H.trans hH
    have hΔ₁_le : (G.restrict E₁ hE₁).maxDeg ≤ (Δ + 1) / 2 := euler.maxDeg_fst H hH h2
    have hΔ₂_le : (G.restrict E₂ hE₂).maxDeg ≤ (Δ + 1) / 2 := euler.maxDeg_snd H hH h2
    have _hlt₁ : (G.restrict E₁ hE₁).maxDeg < Δ := by omega
    have _hlt₂ : (G.restrict E₂ hE₂).maxDeg < Δ := by omega
    let rec₁ := bipartiteColorRecAux G hbip euler extStep E₁ hE₁
    let rec₂ := bipartiteColorRecAux G hbip euler extStep E₂ hE₂
    let χ_comb := combineDisjointColorings E₁ ((Δ + 1) / 2) rec₁.1.χ rec₂.1.χ
    let unc := uncolorTwoLeastCommon GH Δ χ_comb
    let χ₀ := unc.1
    let U₁ := unc.2.1
    let U₂ := unc.2.2
    have hfull₁ : (GH.restrict E₁ hE₁_H).IsFullColoring ((Δ + 1) / 2) rec₁.1.χ :=
      IsFullColoring.mono rec₁.2 hΔ₁_le
    have hfull₂ : (GH.restrict E₂ hE₂_H).IsFullColoring ((Δ + 1) / 2) rec₂.1.χ :=
      IsFullColoring.mono rec₂.2 hΔ₂_le
    have hcomb_full : GH.IsFullColoring (Δ + 2) χ_comb :=
      IsFullColoring.mono
        (isFullColoring_combineDisjointColorings hE₁_H hE₂_H
          (euler.union H hH h2) hfull₁ hfull₂) (by omega)
    have hunc := uncolorTwoLeastCommon_spec hcomb_full
    have hbipH : GH.toSimpleGraph.IsBipartite := IsBipartite.restrict hbip H hH
    have hΔm : Δ ≤ GH.edges.card := GH.maxDeg_le_card_edges
    have hU₁_un : ∀ e ∈ U₁, χ₀ e = none := fun e he =>
      (mem_uncolored.mp (hunc.2.2.2.2.symm ▸ Finset.mem_union_left U₂ he)).2
    let ext₁ := extendMatching GH Δ extStep hbipH h2 le_rfl hΔm χ₀ U₁ hunc.1 hunc.2.1 hU₁_un
    have hext₁ := extendMatching_spec GH Δ extStep hbipH h2 le_rfl hΔm χ₀ U₁ hunc.1 hunc.2.1 hU₁_un
    let U₂' := U₂.filter fun e => ext₁.1 e = none
    have hU₂'_match : GH.IsMatching U₂' := hunc.2.2.1.subset (Finset.filter_subset _ _)
    have hU₂'_un : ∀ e ∈ U₂', ext₁.1 e = none := fun e he => (Finset.mem_filter.mp he).2
    let ext₂ := extendMatching GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂' hext₁.1 hU₂'_match hU₂'_un
    have hext₂ := extendMatching_spec GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂' hext₁.1 hU₂'_match hU₂'_un
    let calls := ext₁.2 + ext₂.2
    ⟨{ χ := ext₂.1
       topCalls := calls
       work := rec₁.1.work + rec₂.1.work + H.card + calls * (H.card / Δ + 1) }, by
      refine ⟨hext₂.1, fun e he => ?_⟩
      by_cases h0e : χ₀ e = none
      · have he_union : e ∈ U₁ ∪ U₂ := hunc.2.2.2.2 ▸ mem_uncolored.mpr ⟨he, h0e⟩
        rcases Finset.mem_union.mp he_union with h1u | h2u
        · exact hext₂.2.1.2.2 e he (hext₁.2.1.2.1 e h1u)
        · by_cases h1e : ext₁.1 e = none
          · exact hext₂.2.1.2.1 e (Finset.mem_filter.mpr ⟨h2u, h1e⟩)
          · exact hext₂.2.1.2.2 e he h1e
      · exact hext₂.2.1.2.2 e he (hext₁.2.1.2.2 e he h0e)⟩
termination_by (G.restrict H hH).maxDeg

/-- Recursive model of **Theorem 3.1** (Section 3, `bipartite.tex` Lines 20–36):
* Base case `Δ = 0`: empty graph, `0` colors.
* Base case `Δ = 1`: matching, color every edge with `1`.
* Recursive case `Δ ≥ 2`: Euler partition into `E₁, E₂` of max degree `≤ ⌈Δ/2⌉`, recursively color
  both, combine with disjoint color sets, uncolor the two least common color classes into matchings
  `U₁, U₂`, and repeatedly apply Lemma 3.2 to `U₁` and then `U₂`. -/
noncomputable def bipartiteColorRec [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (hbip : G.toSimpleGraph.IsBipartite)
    (euler : SubgraphEulerPartition G) (extStep : BipExtStep V E)
    (H : Finset E) (hH : H ⊆ G.edges) : BipColorRecOut E :=
  (bipartiteColorRecAux G hbip euler extStep H hH).1

/-- Correctness of `bipartiteColorRec`: returns a full `Δ`-edge coloring of `G.restrict H hH`. -/
theorem bipartiteColorRec_isFull [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (hbip : G.toSimpleGraph.IsBipartite)
    (euler : SubgraphEulerPartition G) (extStep : BipExtStep V E)
    (H : Finset E) (hH : H ⊆ G.edges) :
    (G.restrict H hH).IsFullColoring (G.restrict H hH).maxDeg
      (bipartiteColorRec G hbip euler extStep H hH).χ :=
  (bipartiteColorRecAux G hbip euler extStep H hH).2

/-- **Bounds on per-node Lemma 3.2 calls and total work of Theorem 3.1**:
1. At every node `H` of the recursion with maximum degree `Δ`, `topCalls ≤ 40 * Δ * (log₂(max |V| 1) + 1)`.
2. Across the entire recursion tree, `work ≤ 81 * |H| * (log₂(max |V| 1) + 1) * (clog₂ Δ + 1)`. -/
theorem bipartiteColorRec_bounds [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (hbip : G.toSimpleGraph.IsBipartite)
    (euler : SubgraphEulerPartition G) (extStep : BipExtStep V E) :
    ∀ (d : ℕ) (H : Finset E) (hH : H ⊆ G.edges),
      (G.restrict H hH).maxDeg ≤ d →
      let out := bipartiteColorRec G hbip euler extStep H hH
      let L := Nat.log 2 (max (Fintype.card V) 1) + 1
      out.topCalls ≤ 40 * (G.restrict H hH).maxDeg * L ∧
      out.work ≤ 81 * H.card * L * (Nat.clog 2 (G.restrict H hH).maxDeg + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hH hΔd
    set L := Nat.log 2 (max (Fintype.card V) 1) + 1
    have hL_pos : 1 ≤ L := Nat.succ_pos _
    unfold bipartiteColorRec
    unfold bipartiteColorRecAux
    dsimp only
    by_cases h0 : (G.restrict H hH).maxDeg = 0
    · simp only [h0, ↓reduceDIte]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · by_cases h1 : (G.restrict H hH).maxDeg = 1
      · simp only [h1, ↓reduceDIte]
        refine ⟨Nat.zero_le _, ?_⟩
        have h1le : 1 ≤ 81 * L * (Nat.clog 2 1 + 1) := by
          rw [Nat.clog_one_right]; omega
        calc H.card = H.card * 1 := (Nat.mul_one _).symm
          _ ≤ H.card * (81 * L * (Nat.clog 2 1 + 1)) := Nat.mul_le_mul_left _ h1le
          _ = 81 * H.card * L * (Nat.clog 2 1 + 1) := by ring
      · simp only [h0, h1, ↓reduceDIte]
        set GH := G.restrict H hH
        set Δ := GH.maxDeg
        have h2 : 2 ≤ Δ := by omega
        set sp := euler.split H hH h2
        set E₁ := sp.1
        set E₂ := sp.2
        have hE₁_H : E₁ ⊆ H := Finset.subset_union_left.trans (euler.union H hH h2).subset
        have hE₂_H : E₂ ⊆ H := Finset.subset_union_right.trans (euler.union H hH h2).subset
        have hE₁ : E₁ ⊆ G.edges := hE₁_H.trans hH
        have hE₂ : E₂ ⊆ G.edges := hE₂_H.trans hH
        have hΔ₁_le : (G.restrict E₁ hE₁).maxDeg ≤ (Δ + 1) / 2 := euler.maxDeg_fst H hH h2
        have hΔ₂_le : (G.restrict E₂ hE₂).maxDeg ≤ (Δ + 1) / 2 := euler.maxDeg_snd H hH h2
        have hhalf_lt : (Δ + 1) / 2 < d := by omega
        have hih₁ := ih ((Δ + 1) / 2) hhalf_lt E₁ hE₁ hΔ₁_le
        have hih₂ := ih ((Δ + 1) / 2) hhalf_lt E₂ hE₂ hΔ₂_le
        set rec₁ := bipartiteColorRecAux G hbip euler extStep E₁ hE₁
        set rec₂ := bipartiteColorRecAux G hbip euler extStep E₂ hE₂
        set χ_comb := combineDisjointColorings E₁ ((Δ + 1) / 2) rec₁.1.χ rec₂.1.χ
        set unc := uncolorTwoLeastCommon GH Δ χ_comb
        have hfull₁ : (GH.restrict E₁ hE₁_H).IsFullColoring ((Δ + 1) / 2) rec₁.1.χ :=
          IsFullColoring.mono rec₁.2 hΔ₁_le
        have hfull₂ : (GH.restrict E₂ hE₂_H).IsFullColoring ((Δ + 1) / 2) rec₂.1.χ :=
          IsFullColoring.mono rec₂.2 hΔ₂_le
        have hcomb_full : GH.IsFullColoring (Δ + 2) χ_comb :=
          IsFullColoring.mono
            (isFullColoring_combineDisjointColorings hE₁_H hE₂_H
              (euler.union H hH h2) hfull₁ hfull₂) (by omega)
        have hunc := uncolorTwoLeastCommon_spec hcomb_full
        have hbipH : GH.toSimpleGraph.IsBipartite := IsBipartite.restrict hbip H hH
        have hΔm : Δ ≤ GH.edges.card := GH.maxDeg_le_card_edges
        have hU₁_un : ∀ e ∈ unc.2.1, unc.1 e = none := fun e he =>
          (mem_uncolored.mp (hunc.2.2.2.2.symm ▸ Finset.mem_union_left unc.2.2 he)).2
        set ext₁ := extendMatching GH Δ extStep hbipH h2 le_rfl hΔm unc.1 unc.2.1 hunc.1 hunc.2.1 hU₁_un
        have hext₁ := extendMatching_spec GH Δ extStep hbipH h2 le_rfl hΔm unc.1 unc.2.1 hunc.1 hunc.2.1 hU₁_un
        set U₂' := unc.2.2.filter fun e => ext₁.1 e = none
        have hU₂'_match : GH.IsMatching U₂' := hunc.2.2.1.subset (Finset.filter_subset (fun e => ext₁.1 e = none) unc.2.2)
        have hU₂'_un : ∀ e ∈ U₂', ext₁.1 e = none := fun e he => (Finset.mem_filter.mp he).2
        have hext₂ := extendMatching_spec GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂' hext₁.1 hU₂'_match hU₂'_un
        have hcalls : ext₁.2 + (extendMatching GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂'
            hext₁.1 hU₂'_match hU₂'_un).2 ≤ 40 * Δ * L := by
          have h1c : ext₁.2 ≤ 20 * Δ * L := hext₁.2.2.2
          have h2c : (extendMatching GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂'
            hext₁.1 hU₂'_match hU₂'_un).2 ≤ 20 * Δ * L := hext₂.2.2.2
          have h40 : 20 * Δ * L + 20 * Δ * L = 40 * Δ * L := by ring
          omega
        refine ⟨hcalls, ?_⟩
        have hclog_step : Nat.clog 2 ((Δ + 1) / 2) + 1 = Nat.clog 2 Δ := by
          rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < Δ)]
          have hsub : Δ + 2 - 1 = Δ + 1 := by omega
          rw [hsub]
        have hclog₁ : Nat.clog 2 (G.restrict E₁ hE₁).maxDeg + 1 ≤ Nat.clog 2 Δ := by
          have := Nat.clog_mono_right 2 hΔ₁_le; omega
        have hclog₂ : Nat.clog 2 (G.restrict E₂ hE₂).maxDeg + 1 ≤ Nat.clog 2 Δ := by
          have := Nat.clog_mono_right 2 hΔ₂_le; omega
        have hcard_part : E₁.card + E₂.card = H.card := by
          rw [← Finset.card_union_of_disjoint (euler.disjoint H hH h2), euler.union H hH h2]
        have hw₁ : rec₁.1.work ≤ 81 * E₁.card * L * Nat.clog 2 Δ :=
          le_trans hih₁.2 (Nat.mul_le_mul_left _ hclog₁)
        have hw₂ : rec₂.1.work ≤ 81 * E₂.card * L * Nat.clog 2 Δ :=
          le_trans hih₂.2 (Nat.mul_le_mul_left _ hclog₂)
        have hmul_div : Δ * (H.card / Δ + 1) ≤ 2 * H.card := by
          have hle1 := Nat.mul_div_le H.card Δ
          have hΔH : Δ ≤ H.card := hΔm
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hlevel : (ext₁.2 + (extendMatching GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂'
            hext₁.1 hU₂'_match hU₂'_un).2) * (H.card / Δ + 1) ≤ 80 * H.card * L := by
          calc (ext₁.2 + (extendMatching GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂'
                  hext₁.1 hU₂'_match hU₂'_un).2) * (H.card / Δ + 1)
              ≤ (40 * Δ * L) * (H.card / Δ + 1) := Nat.mul_le_mul_right _ hcalls
            _ = 40 * L * (Δ * (H.card / Δ + 1)) := by ring
            _ ≤ 40 * L * (2 * H.card) := Nat.mul_le_mul_left _ hmul_div
            _ = 80 * H.card * L := by ring
        have hH_le : H.card ≤ H.card * L := Nat.le_mul_of_pos_right _ hL_pos
        calc rec₁.1.work + rec₂.1.work + H.card +
              (ext₁.2 + (extendMatching GH Δ extStep hbipH h2 le_rfl hΔm ext₁.1 U₂'
                hext₁.1 hU₂'_match hU₂'_un).2) * (H.card / Δ + 1)
            ≤ 81 * E₁.card * L * Nat.clog 2 Δ + 81 * E₂.card * L * Nat.clog 2 Δ +
              H.card * L + 80 * H.card * L := by omega
          _ = 81 * (E₁.card + E₂.card) * L * Nat.clog 2 Δ + 81 * H.card * L := by ring
          _ = 81 * H.card * L * (Nat.clog 2 Δ + 1) := by rw [hcard_part]; ring

/-- **Theorem 3.1 (mathematical model)** (Section 3, `thm:main:bipartite`):
Given a bipartite graph `G` with a `SubgraphEulerPartition G`, running `bipartiteColorRec` with
Algorithm 1 (`bipExtStepOfAlg1`) produces a full `Δ`-edge coloring of `G` with at most
`40 * Δ * (log₂(max |V| 1) + 1)` applications of Lemma 3.2 at the root (`O(Δ · log n)`) and total
abstract work at most `81 * m * (log₂(max |V| 1) + 1) * (clog₂ Δ + 1)` (`Õ(m)`). -/
theorem theorem_3_1_model [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (hbip : G.toSimpleGraph.IsBipartite)
    (euler : SubgraphEulerPartition G) :
    let out := bipartiteColorRec G hbip euler bipExtStepOfAlg1 G.edges Finset.Subset.rfl
    G.IsFullColoring G.maxDeg out.χ ∧
    out.topCalls ≤ 40 * G.maxDeg * (Nat.log 2 (max (Fintype.card V) 1) + 1) ∧
    out.work ≤ 81 * G.edges.card * (Nat.log 2 (max (Fintype.card V) 1) + 1) *
      (Nat.clog 2 G.maxDeg + 1) := by
  have hG_eq : G.restrict G.edges Finset.Subset.rfl = G := by cases G; rfl
  have hfull := bipartiteColorRec_isFull G hbip euler bipExtStepOfAlg1 G.edges Finset.Subset.rfl
  have hb := bipartiteColorRec_bounds G hbip euler bipExtStepOfAlg1
    G.maxDeg G.edges Finset.Subset.rfl (by rw [hG_eq])
  rw [hG_eq] at hfull hb
  exact ⟨hfull, hb.1, hb.2⟩

/-- Bridge to `IsEdgeColoring` (`Vizing/Statement/Graph.lean`): `theorem_3_1_model` yields a
`Gs.maxDegree`-edge coloring of any simple bipartite graph `Gs : SimpleGraph (Fin n)`. -/
theorem theorem_3_1_model_simple {n : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
    (es : List (Fin n × Fin n)) (hes : IsEdgeList Gs es) (hbip : Gs.IsBipartite)
    (euler : SubgraphEulerPartition (ofSimpleGraph Gs es hes)) :
    ∃ χ_s : Sym2 (Fin n) → ℕ, IsEdgeColoring Gs Gs.maxDegree χ_s := by
  have hbip' : (ofSimpleGraph Gs es hes).toSimpleGraph.IsBipartite := by
    rwa [toSimpleGraph_ofSimpleGraph hes]
  have hm := theorem_3_1_model (ofSimpleGraph Gs es hes) hbip' euler
  have hfull : (ofSimpleGraph Gs es hes).IsFullColoring Gs.maxDegree
      (bipartiteColorRec (ofSimpleGraph Gs es hes) hbip' euler bipExtStepOfAlg1
        (ofSimpleGraph Gs es hes).edges Finset.Subset.rfl).χ := by
    rw [← maxDeg_ofSimpleGraph hes]; exact hm.1
  obtain ⟨χ_s, hcol, _⟩ := exists_isEdgeColoring_of_isFullColoring hfull
  exact ⟨χ_s, hcol⟩

/-! ### Non-vacuity example: the 4-cycle `C₄` (`Δ = 2`, bipartite) -/

/-- The 4-cycle `C₄` on `Fin 4` with 4 edges `0-1, 1-2, 2-3, 3-0`. -/
def cycle4Graph : EdgeGraph (Fin 4) (Fin 4) where
  edges := Finset.univ
  ends
    | 0 => s(0, 1)
    | 1 => s(1, 2)
    | 2 => s(2, 3)
    | 3 => s(3, 0)
  loopless e _ := by fin_cases e <;> decide

private theorem cycle4_isBipartite : cycle4Graph.toSimpleGraph.IsBipartite := by
  refine ⟨⟨fun v => if v.1 % 2 = 0 then 0 else 1, fun {u v} ⟨e, _, he⟩ => ?_⟩⟩
  fin_cases e <;> fin_cases u <;> fin_cases v <;> simp_all [cycle4Graph]

private def cycle4_euler : SubgraphEulerPartition cycle4Graph where
  split H _ _ := (H.filter fun e => e.1 % 2 = 0, H.filter fun e => e.1 % 2 ≠ 0)
  disjoint H _ _ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  union H _ _ := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : e.1 % 2 = 0 <;> simp [h]
  maxDeg_fst H hH hΔ := by
    dsimp only
    have hle1 : (cycle4Graph.restrict (H.filter fun e => e.1 % 2 = 0)
        (Finset.Subset.trans (Finset.filter_subset _ _) hH)).maxDeg ≤ 1 := by
      refine Finset.sup_le fun v _ => ?_
      have hsub : (cycle4Graph.restrict (H.filter fun e => e.1 % 2 = 0)
            (Finset.Subset.trans (Finset.filter_subset _ _) hH)).incident v ⊆
          (Finset.univ.filter fun e : Fin 4 => e.1 % 2 = 0 ∧ v ∈ cycle4Graph.ends e) := by
        intro e he
        rw [mem_incident] at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he.1).2, he.2⟩
      have hc : (Finset.univ.filter fun e : Fin 4 => e.1 % 2 = 0 ∧ v ∈ cycle4Graph.ends e).card ≤ 1 := by
        fin_cases v <;> decide
      exact le_trans (Finset.card_le_card hsub) hc
    omega
  maxDeg_snd H hH hΔ := by
    dsimp only
    have hle1 : (cycle4Graph.restrict (H.filter fun e => e.1 % 2 ≠ 0)
        (Finset.Subset.trans (Finset.filter_subset _ _) hH)).maxDeg ≤ 1 := by
      refine Finset.sup_le fun v _ => ?_
      have hsub : (cycle4Graph.restrict (H.filter fun e => e.1 % 2 ≠ 0)
            (Finset.Subset.trans (Finset.filter_subset _ _) hH)).incident v ⊆
          (Finset.univ.filter fun e : Fin 4 => e.1 % 2 ≠ 0 ∧ v ∈ cycle4Graph.ends e) := by
        intro e he
        rw [mem_incident] at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he.1).2, he.2⟩
      have hc : (Finset.univ.filter fun e : Fin 4 => e.1 % 2 ≠ 0 ∧ v ∈ cycle4Graph.ends e).card ≤ 1 := by
        fin_cases v <;> decide
      exact le_trans (Finset.card_le_card hsub) hc
    omega

/-- Non-vacuity check: all hypotheses of `theorem_3_1_model` hold simultaneously on the 4-cycle
`C₄`, yielding a `2`-edge coloring of `C₄`. -/
theorem example_theorem_3_1_C4 :
    ∃ χ : Fin 4 → Option ℕ, cycle4Graph.IsFullColoring cycle4Graph.maxDeg χ :=
  ⟨(bipartiteColorRec cycle4Graph cycle4_isBipartite cycle4_euler bipExtStepOfAlg1
      cycle4Graph.edges Finset.Subset.rfl).χ,
   (theorem_3_1_model cycle4Graph cycle4_isBipartite cycle4_euler).1⟩

end Bipartite

end Vizing
