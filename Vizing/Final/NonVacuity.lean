module

public import Vizing.Final.MainModel
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Non-vacuity of the Section 10 subroutine interfaces and composition theorems

This file demonstrates that the parameter structures introduced in `Vizing/Final/Interfaces.lean`
(`ConstructUFansAlgo`, `ColorUFansAlgo`, `EulerPartitionAlgo`) are simultaneously satisfiable
(non-vacuous), and that the hypotheses of the top-level model theorems (`lemma_10_2_model`,
`lemma_10_4_model`, `lemma_10_5_model`, `vizingMainModel_spec`) and probability wrappers
(`lemma_10_2_tail`, `lemma_10_4_tail`, `theorem_1_1_compose_whp`) can all hold at once:

* `constructUFansAlgo_fin2`: explicit `ConstructUFansAlgo V (Fin 2)` using `vizingExtendEdge`
  (Lemma 4.2) for any finite vertex type `V`.
* `colorUFansAlgo_fin2`: explicit `ColorUFansAlgo V (Fin 2)` using `EdgeGraph.activateUFan`
  (`Vizing/Coloring/UComponent.lean`) for any finite vertex type `V`.
* `eulerPartitionAlgo_fin2`: explicit `EulerPartitionAlgo V (Fin 2)` splitting any graph on at
  most 2 edges into two halves of size at most 1 (hence `maxDeg ≤ 1 ≤ Δ/2 + 1`).
* `interfaces_nonvacuous`: simultaneous witness of all three subroutine interfaces together with
  a concrete run of `vizingMainModel` on a 2-edge star on `Fin 3` (which also admits a nonempty
  separable u-fan collection).
* `theorem_1_1_compose_whp_nonvacuous`: witness that the hypotheses of `theorem_1_1_compose_whp`
  are simultaneously satisfiable on a probability space.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Vizing

section Fin2Instances

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit `ConstructUFansAlgo V (Fin 2)` extending `χ` to one uncolored edge via
`vizingExtendEdge` (Lemma 4.2). Since `m ≤ 2 ≤ 18`, `⌈λ / 18⌉ ≤ 1`. -/
noncomputable def constructUFansAlgo_fin2 : ConstructUFansAlgo V (Fin 2) where
  constCuf := 7
  constCuf_pos := by omega
  run G χ :=
    if h : (G.uncolored χ).Nonempty then
      let res := vizingExtendEdge G χ h.choose
      (res.1, ∅, res.2)
    else
      (χ, ∅, 1)
  spec G χ hsimp hχ := by
    have hm_le2 : G.edges.card ≤ 2 := by
      have : G.edges.card ≤ (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa using this
    have hlam_le2 : (G.uncolored χ).card ≤ 2 := le_trans (G.card_uncolored_le_card_edges χ) hm_le2
    by_cases hne : (G.uncolored χ).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      dsimp only
      have hv := vizingExtendEdge_spec hsimp hχ hne.choose_spec
      have hsep : G.IsSeparable (G.maxDeg + 1) (vizingExtendEdge G χ hne.choose).1 ∅ :=
        ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      have hfans : IsUFanOnly (∅ : Finset (UComponent V (Fin 2))) := fun _ h => by simp at h
      have hlam_pos : 1 ≤ (G.uncolored χ).card := Finset.card_pos.mpr hne
      have hceil1 : ceilDiv (G.uncolored χ).card 18 = 1 := by
        apply Nat.le_antisymm
        · exact (ceilDiv_le_iff (by omega : 1 ≤ 18)).mpr (by omega)
        · exact ceilDiv_pos hlam_pos (by omega)
      refine ⟨hv.1.1, by omega, hsep, hfans, Or.inl (by omega), ?_⟩
      have hsteps := hv.2.2.2
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      dsimp only
      have hlam0 : (G.uncolored χ).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hsep : G.IsSeparable (G.maxDeg + 1) χ ∅ :=
        ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      have hfans : IsUFanOnly (∅ : Finset (UComponent V (Fin 2))) := fun _ h => by simp at h
      refine ⟨hχ, le_rfl, hsep, hfans, Or.inl (by simp [hlam0]), by omega⟩

/-- Explicit `ColorUFansAlgo V (Fin 2)` activating one u-fan via `EdgeGraph.activateUFan`.
Since `2 * |U| ≤ m ≤ 2`, we have `|U| = 1`, so `⌈|U| / 1⌉ = 1`. -/
noncomputable def colorUFansAlgo_fin2 : ColorUFansAlgo V (Fin 2) where
  Choice := Unit
  colorDenom := 1
  constAct := 1
  constIter := 1
  constSucc := 1
  colorDenom_pos := le_rfl
  constAct_pos := le_rfl
  constIter_pos := le_rfl
  constSucc_pos := le_rfl
  succBound _ lamFans := lamFans
  succBound_le _ _ := by simp
  run G χ U _ :=
    if h : (extractUFans U).Nonempty then
      (G.activateUFan (G.maxDeg + 1) χ h.choose, 0, 1)
    else
      (χ, 0, 1)
  spec G χ U _ _hsimp hχ hsep hfans hUpos := by
    have hcard_eq : (extractUFans U).card = U.card := card_extractUFans_of_isUFanOnly hfans
    have hne : (extractUFans U).Nonempty := Finset.card_pos.mp (by omega)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    dsimp only
    set f := hne.choose
    have hf_mem : f ∈ extractUFans U := hne.choose_spec
    have hfan_mem : UComponent.fan f ∈ U := by
      simp only [extractUFans, Finset.mem_biUnion] at hf_mem
      obtain ⟨g, hg, hfg⟩ := hf_mem
      obtain ⟨f', rfl⟩ := hfans g hg
      simp only [Finset.mem_singleton] at hfg
      subst hfg
      exact hg
    have hf : G.IsUFan (G.maxDeg + 1) χ f := hsep.1 (.fan f) hfan_mem
    have hact := G.activateUFan_extends hχ hf
    have hm_le2 : G.edges.card ≤ 2 := by
      have : G.edges.card ≤ (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa using this
    have h2U := two_mul_card_le_card_edges_of_separable_fans hsep hfans
    have hU1 : U.card = 1 := by omega
    have hceil1 : ceilDiv U.card 1 = 1 := by
      rw [hU1, ceilDiv_one]
    have hcol : ∃ C ⊆ G.uncolored χ,
        G.ExtendsTo (G.maxDeg + 1) χ (G.activateUFan (G.maxDeg + 1) χ f) C ∧
        ceilDiv U.card 1 ≤ C.card := by
      rcases hact with hext | hext
      · have he1 : f.edge₁ ∈ G.uncolored χ :=
          EdgeGraph.mem_uncolored.mpr ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩
        exact ⟨{f.edge₁}, Finset.singleton_subset_iff.mpr he1, hext.2, by simp [hceil1]⟩
      · have he2 : f.edge₂ ∈ G.uncolored χ :=
          EdgeGraph.mem_uncolored.mpr ⟨hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩
        exact ⟨{f.edge₂}, Finset.singleton_subset_iff.mpr he2, hext.2, by simp [hceil1]⟩
    refine ⟨hcol, ?_⟩
    have hm_pos : 1 ≤ G.edges.card := by omega
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left U.card hm_pos
  primeCounting G χ U _ _ _ hfans hUpos :=
    ⟨{ State := Unit
       avail := fun _ => extractUFans U
       good := fun _ => extractUFans U
       iterSteps := fun _ _ => 0
       avail_nonempty := fun _ => by
         have hcard := card_extractUFans_of_isUFanOnly hfans
         exact Finset.card_pos.mp (by omega)
       good_subset := fun _ => Finset.Subset.refl _
       lemma_8_5 := fun _ => by omega
       lemma_8_7 := fun _ _ _ => by simp }⟩

/-- Explicit `EulerPartitionAlgo V (Fin 2)` splitting any graph on at most 2 edges into two halves
each of size at most `1` (so every vertex has degree at most `1 ≤ H.maxDeg / 2 + 1`). -/
def eulerPartitionAlgo_fin2 : EulerPartitionAlgo V (Fin 2) where
  constEuler := 1
  constEuler_pos := le_rfl
  split H :=
    if h : (0 : Fin 2) ∈ H.edges then
      ({(0 : Fin 2)}, H.edges.erase 0, 1)
    else
      (∅, H.edges, 1)
  spec H := by
    have hcard_le1_of_not0 : (0 : Fin 2) ∉ H.edges → H.edges.card ≤ 1 := by
      intro hnot
      have hsub : H.edges ⊆ {(1 : Fin 2)} := by
        intro e he
        fin_cases e
        · exact absurd he hnot
        · simp
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hcard_erase0 : (H.edges.erase 0).card ≤ 1 := by
      have hsub : H.edges.erase 0 ⊆ {(1 : Fin 2)} := by
        intro e he
        rw [Finset.mem_erase] at he
        fin_cases e
        · exact absurd rfl he.1
        · simp
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hmaxDeg_le_card : ∀ (E' : Finset (Fin 2)) (hE' : E' ⊆ H.edges),
        E'.card ≤ 1 → (H.restrict E' hE').maxDeg ≤ H.maxDeg / 2 + 1 := by
      intro E' hE' hle
      have h1 : (H.restrict E' hE').maxDeg ≤ (H.restrict E' hE').edges.card :=
        EdgeGraph.maxDeg_le_card_edges _
      change (H.restrict E' hE').maxDeg ≤ E'.card at h1
      omega
    by_cases h0 : (0 : Fin 2) ∈ H.edges
    · simp only [h0, ↓reduceDIte]
      refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 H.edges),
        by rw [Finset.singleton_union, Finset.insert_erase h0],
        fun h₁ => hmaxDeg_le_card _ h₁ (by simp),
        fun h₂ => hmaxDeg_le_card _ h₂ hcard_erase0,
        by omega⟩
    · simp only [h0, ↓reduceDIte]
      have hle1 : H.edges.card ≤ 1 := hcard_le1_of_not0 h0
      refine ⟨Finset.disjoint_empty_left _, Finset.empty_union _,
        fun h₁ => hmaxDeg_le_card _ h₁ (by simp),
        fun h₂ => hmaxDeg_le_card _ h₂ hle1,
        by omega⟩

end Fin2Instances

/-- **Simultaneous non-vacuity of all Section 10 subroutine interfaces:**
on `V = Fin 3, E = Fin 2`, all three subroutine structures (`EulerPartitionAlgo`,
`ConstructUFansAlgo`, `ColorUFansAlgo`) are simultaneously inhabited, and running
`vizingMainModel` on the 2-edge star `0-1, 0-2` (which admits a valid u-fan) produces a full
`3`-edge coloring. -/
theorem interfaces_nonvacuous :
    ∃ (ep : EulerPartitionAlgo (Fin 3) (Fin 2))
      (cuf : ConstructUFansAlgo (Fin 3) (Fin 2))
      (col : ColorUFansAlgo (Fin 3) (Fin 2))
      (c : col.Choice),
      let G : EdgeGraph (Fin 3) (Fin 2) :=
        { edges := Finset.univ
          ends := fun i => if i = 0 then s((0 : Fin 3), 1) else s((0 : Fin 3), 2)
          loopless := fun i _ => by fin_cases i <;> decide }
      G.IsSimple ∧
      G.IsFullColoring (G.maxDeg + 1)
        (vizingMainModel ep cuf col (fun _ _ => c) (fun _ => c) G).coloring := by
  refine ⟨eulerPartitionAlgo_fin2, constructUFansAlgo_fin2, colorUFansAlgo_fin2, (), ?_, ?_⟩
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact (vizingMainModel_spec eulerPartitionAlgo_fin2 constructUFansAlgo_fin2
      colorUFansAlgo_fin2 (fun _ _ => ()) (fun _ => ())
      (by intro i _ j _ hij; fin_cases i <;> fin_cases j <;> simp_all)).1

/-- **Non-vacuity of `theorem_1_1_compose_whp`:**
all hypotheses of `theorem_1_1_compose_whp` hold simultaneously on the trivial probability space
`(Unit, Measure.dirac ())`. -/
theorem theorem_1_1_compose_whp_nonvacuous :
    ∀ d : ℕ, ∃ _K : ℕ, ∀ n : ℕ,
      1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        (Measure.dirac () : Measure Unit) Set.univ :=
  theorem_1_1_compose_whp (Ω := Unit) (μ := Measure.dirac ())
    (n := fun n : ℕ => n) (f := fun _ => 1)
    (Target := fun _ _ => Set.univ)
    (BadDict := fun _ _ => ∅) (BadEuler := fun _ _ => ∅) (BadWrap := fun _ _ => ∅)
    (K_dict := fun _ => 1) (K_euler := fun _ => 1) (K_wrap := fun _ => 1)
    (fun _ _ _ _ => Set.Subset.refl _)
    (fun _ _ _ _ => trivial)
    (fun _ _ => by simp)
    (fun _ _ => by simp)
    (fun _ _ => by simp)

end Vizing
