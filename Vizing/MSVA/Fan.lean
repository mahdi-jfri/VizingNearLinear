module

public import Vizing.MSVA.PathShift

/-!
# Multigraph fans, Fact 2.7, Vizing chains, and non-intersecting chains

This file formalizes Section 2.3 (`prelim.tex`) of A. Dhawan, *Edge-Coloring Algorithms for
Bounded Degree Multigraphs* (arXiv:2307.06579v3) and Sections 3.3–3.4 & Definition 5.1 of
A. Bernshteyn and A. Dhawan, *Fast algorithms for Vizing's theorem on bounded degree graphs*
(arXiv:2303.05408v5):

* Multigraph fans (`IsFan`, `fanVStart`, `fanVEnd`) — Definition 2.5 of [Dhawan24].
* Hopeful, successful, and disappointed fans (`IsHopefulFan`, `IsSuccessfulFan`,
  `IsDisappointedFan`) — Definition 2.6 of [Dhawan24].
* Exact palette changes of shifting a fan (`miss_shift_fan_pivot`, `mem_miss_shift_fan_of_ne`).
* **Fact 2.7** of [Dhawan24] (`fact_2_7`) and its simple-graph specialization
  **[Bernshteyn22, Fact 4.7]** (`fact_4_7_ber22`).
* Vizing chains (`IsVizingChain`) and non-intersecting multi-step chains (`IsNonIntersecting`,
  Definition 5.1 of [BernshteynD23] / Definition 4.1 of [Dhawan24]).
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Multigraph fans and Fact 2.7 of [Dhawan24] -/

/-- **Definition 2.5 of [Dhawan24] (Multigraph fans)**: a chain `F = (e₀, …, eₖ₋₁)` all of whose
edges contain a common pivot vertex `x`. In a multigraph, non-pivot endpoints `yᵢ` need not be
distinct (though consecutive `yᵢ, yᵢ₊₁` are distinct by `IsChain.adj`). -/
def IsFan (G : EdgeGraph V E) (x : V) (F : List E) : Prop :=
  IsChain G F ∧ ∀ e ∈ F, x ∈ G.ends e

/-- Start non-pivot vertex `vStart(F) = y₀` of a fan `F` with pivot `x`. -/
def fanVStart [DecidableEq V] (G : EdgeGraph V E) (x : V) (F : List E) (hF : IsFan G x F) : V :=
  G.otherEnd (hF.2 _ (chainStart_mem hF.1.nonempty))

/-- End non-pivot vertex `vEnd(F) = yₖ₋₁` of a fan `F` with pivot `x`. -/
def fanVEnd [DecidableEq V] (G : EdgeGraph V E) (x : V) (F : List E) (hF : IsFan G x F) : V :=
  G.otherEnd (hF.2 _ (chainEnd_mem hF.1.nonempty))

theorem fanVStart_ne_pivot [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) : fanVStart G x F hF ≠ x :=
  G.otherEnd_ne (hF.1.edges_mem _ (chainStart_mem hF.1.nonempty)) _

theorem fanVEnd_ne_pivot [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) : fanVEnd G x F hF ≠ x :=
  G.otherEnd_ne (hF.1.edges_mem _ (chainEnd_mem hF.1.nonempty)) _

theorem fanVEnd_mem_chainVerts [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) : fanVEnd G x F hF ∈ chainVerts G F :=
  mem_chainVerts.mpr ⟨chainEnd F hF.1.nonempty, chainEnd_mem hF.1.nonempty, G.otherEnd_mem _⟩

theorem pivot_mem_chainVerts [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) : x ∈ chainVerts G F :=
  mem_chainVerts.mpr ⟨chainStart F hF.1.nonempty, chainStart_mem hF.1.nonempty, hF.2 _ (chainStart_mem _)⟩

theorem IsFan.take {G : EdgeGraph V E} {x : V} {F : List E} (hF : IsFan G x F) {j : ℕ}
    (hj : 1 ≤ j) : IsFan G x (F.take j) :=
  ⟨hF.1.take hj, fun e he => hF.2 e (List.mem_of_mem_take he)⟩

/-- **Definition 2.6 of [Dhawan24] / Definition 3.6 of [BernshteynD23] (Hopeful fan)**:
a `φ`-shiftable fan `F` with pivot `x` and end vertex `y = vEnd(F)` such that
`deg(x; φ, αβ) < 2` and `deg(y; φ, αβ) < 2`.

Both sources begin Definition 3.6 / Definition 2.6 with "suppose that `F` is not `φ`-happy". We
leave that clause out, as `IsHopefulEdge` does. `FirstFan` (Algorithms 3.1 / A.1) stops only when
`min β(yₖ) ∈ M(φ, x)`, so it can return a happy fan with `β ∉ M(φ, x)`: on the 7-vertex simple
graph with `Δ = 3`, `κ = 4`, edges `xy₀ (⊥)`, `xy₁ (1)`, `xy₂ (2)`, `y₀a (2)`, `y₀b (4)`,
`y₁c (3)`, `y₂a (3)` (so `M(x) = {3, 4}`, `M(y₀) = {1, 3}`, `M(y₁) = {2, 4}`, `M(y₂) = {1, 4}`),
it returns `(F = (xy₀, xy₁, xy₂), β = 1, j = 1)`, and both `F` (via color `4`) and
`F|1 = (xy₀)` (via color `3`) are `φ`-happy. With the clause, Lemma 3.9 / Lemma A.1 would fail
there. No later step uses the clause, since the invariant of Algorithm 5.3 is "happy or
hopeful". See `corrections/cited.md`, "[BernshteynD23], Definition 3.6, and [Dhawan24],
Definition 2.6". -/
def IsHopefulFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (α β : ℕ) (x : V) (F : List E) : Prop :=
  ∃ hF : IsFan G x F, IsShiftable G κ φ F ∧
    α ∈ Finset.Icc 1 κ ∧ β ∈ Finset.Icc 1 κ ∧
    bicolorDeg G φ α β x < 2 ∧ bicolorDeg G φ α β (fanVEnd G x F hF) < 2

/-- **Definition 2.6 of [Dhawan24] (Successful fan)**: a `(φ, αβ)`-hopeful fan `F` whose pivot
and end vertex are not `(Shift(φ, F), αβ)`-related. -/
def IsSuccessfulFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (α β : ℕ) (x : V) (F : List E) : Prop :=
  ∃ h : IsHopefulFan G κ φ α β x F,
    ¬ BicolorRelated G (shift φ F) α β x (fanVEnd G x F h.1)

/-- **Definition 2.6 of [Dhawan24] (Disappointed fan)**: a `(φ, αβ)`-hopeful fan that is not
`(φ, αβ)`-successful. -/
def IsDisappointedFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (α β : ℕ) (x : V) (F : List E) : Prop :=
  IsHopefulFan G κ φ α β x F ∧ ¬ IsSuccessfulFan G κ φ α β x F

/-- Shifting a `φ`-shiftable fan `F` leaves the missing colors of its pivot `x` unchanged. -/
theorem miss_shift_fan_pivot [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {x : V} {F : List E} (hF : IsFan G x F) (hsh : IsShiftable G κ φ F) :
    G.miss κ (shift φ F) x = G.miss κ φ x := by
  ext c
  simp only [EdgeGraph.mem_miss]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h e he hxe hce
    by_cases heF : e ∈ F
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heF
      cases i with
      | zero =>
        have h0 : F[0] = chainStart F hF.1.nonempty := (chainStart_eq_getElem_zero _).symm
        rw [h0, hsh.2.1] at hce; simp at hce
      | succ j =>
        have hprev := h F[j] (hF.1.edges_mem _ (List.getElem_mem (by omega)))
          (hF.2 _ (List.getElem_mem (by omega)))
        rw [shift_getElem_of_lt hF.1.nodup hi] at hprev
        exact hprev hce
    · exact h e he hxe (by rwa [shift_of_not_mem heF])
  · intro h e he hxe hce
    by_cases heF : e ∈ F
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heF
      by_cases hlt : i + 1 < F.length
      · rw [shift_getElem_of_lt hF.1.nodup hlt] at hce
        exact h F[i + 1] (hF.1.edges_mem _ (List.getElem_mem hlt))
          (hF.2 _ (List.getElem_mem hlt)) hce
      · have hi_last : i = F.length - 1 := by omega
        have hgl : F[i] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1
        rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hce; simp at hce
    · rw [shift_of_not_mem heF] at hce
      exact h e he hxe hce

/-- Exact characterization of `M(Shift(φ, F), z)` for any vertex `z` and `φ`-shiftable fan `F`. -/
theorem mem_miss_shift_fan_of_ne [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {x : V} {F : List E} (hF : IsFan G x F)
    {z : V} {c : ℕ} (hc : c ∈ Finset.Icc 1 κ) :
    c ∈ G.miss κ (shift φ F) z ↔
      (c ∈ G.miss κ φ z ∨ ∃ (i : ℕ) (hi : i < F.length), z ∈ G.ends F[i] ∧ φ F[i] = some c) ∧
      ∀ (i : ℕ) (hi : i + 1 < F.length), z ∈ G.ends F[i] → φ F[i + 1] ≠ some c := by
  constructor
  · intro hmiss
    refine ⟨?_, ?_⟩
    · by_cases hm : c ∈ G.miss κ φ z
      · exact Or.inl hm
      · right
        obtain ⟨e, he, hze, hce⟩ := EdgeGraph.exists_edge_of_not_mem_miss hc hm
        have heF : e ∈ F := by
          by_contra hnot
          exact (EdgeGraph.mem_miss.mp hmiss).2 e he hze (by rwa [shift_of_not_mem hnot])
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heF
        exact ⟨i, hi, hze, hce⟩
    · intro i hi hzi hcol
      have hsh := (EdgeGraph.mem_miss.mp hmiss).2 F[i]
        (hF.1.edges_mem _ (List.getElem_mem (by omega))) hzi
      rw [shift_getElem_of_lt hF.1.nodup hi] at hsh
      exact hsh hcol
  · rintro ⟨h1, h2⟩
    rw [EdgeGraph.mem_miss]
    refine ⟨Finset.mem_Icc.mp hc, fun e he hze hce => ?_⟩
    by_cases heF : e ∈ F
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heF
      by_cases hlt : i + 1 < F.length
      · rw [shift_getElem_of_lt hF.1.nodup hlt] at hce
        exact h2 i hlt hze hce
      · have hi_last : i = F.length - 1 := by omega
        have hgl : F[i] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1
        rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hce; simp at hce
    · rw [shift_of_not_mem heF] at hce
      rcases h1 with hm | ⟨i, hi, hzi, hci⟩
      · exact (EdgeGraph.mem_miss.mp hm).2 e he hze hce
      · have hne : e ≠ F[i] := fun h => heF (h ▸ List.getElem_mem hi)
        exact hφ.2 e he F[i] (hF.1.edges_mem _ (List.getElem_mem hi)) hne ⟨z, hze, hzi⟩ c hce hci

/-- **Fact 2.7 of [Dhawan24]** (`prelim.tex:406-419`):
let `F = (e₀, …, eₖ₋₁)` be a `φ`-shiftable fan with pivot `x` and end `y = vEnd(F)`, and let
`ψ = Shift(φ, F)`. If `F` is `(φ, αβ)`-hopeful (resp. successful) and `φ(eᵢ₊₁) ∉ {α, β}` for every
`0 ≤ i < k - 1` with `y ∈ G.ends eᵢ`, then `End(F)` is `(ψ, αβ)`-hopeful (resp. successful).

The proof of Fact 2.7 (`prelim.tex:414`) writes
`M(ψ, y) = M(φ, y) ∪ {φ(eᵢ) : i ∈ I} \ {φ(eᵢ₊₁) : i ∈ I}` for `I = {0 ≤ i < k - 1 : eᵢ ∈ E_G(x, y)}`,
which leaves out the color `φ(eₖ₋₁)` that `y` gains when `eₖ₋₁` is uncolored (for example in a
simple-graph fan of length 2, where `I = ∅` and `φ(e₁) ∈ M(ψ, y₁) \ M(φ, y₁)`). The extra color
only makes `deg(y; ψ, αβ)` smaller, so the proof's inequality still holds; we prove it with the
exact description `mem_miss_shift_fan_of_ne`. See `corrections/cited.md`, "[Dhawan24], proof of
Fact 2.7". -/
theorem fact_2_7 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ} {x : V} {F : List E}
    (hF : IsFan G x F) (hsh : IsShiftable G κ φ F)
    (hI : ∀ (i : ℕ) (hi : i + 1 < F.length),
      fanVEnd G x F hF ∈ G.ends F[i] → φ F[i + 1] ≠ some α ∧ φ F[i + 1] ≠ some β) :
    (IsHopefulFan G κ φ α β x F → IsHopefulEdge G κ (shift φ F) α β (chainEnd F hF.1.nonempty)) ∧
    (IsSuccessfulFan G κ φ α β x F → IsSuccessfulEdge G κ (shift φ F) α β (chainEnd F hF.1.nonempty)) := by
  let y := fanVEnd G x F hF
  have hhop : IsHopefulFan G κ φ α β x F →
      IsHopefulEdge G κ (shift φ F) α β (chainEnd F hF.1.nonempty) := by
    rintro ⟨hF', _, hα, hβ, hdx, hdy⟩
    have hψ := hsh.shift_proper
    have hdx' : bicolorDeg G (shift φ F) α β x < 2 := by
      by_cases hab : α = β
      · subst hab
        have hle1 : bicolorDeg G (shift φ F) α α x ≤ 1 := by
          refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
          rw [mem_bicolorIncident] at h1 h2
          exact hψ.eq_of_mem_ends_color h1.1 h2.1 h1.2.1 h2.2.1
            (h1.2.2.elim id id) (h2.2.2.elim id id)
        omega
      · rwa [bicolorDeg_eq_of_miss_eq hψ hφ hα hβ hab (miss_shift_fan_pivot hF hsh)]
    have hdy' : bicolorDeg G (shift φ F) α β y < 2 := by
      by_cases hab : α = β
      · subst hab
        have hle1 : bicolorDeg G (shift φ F) α α y ≤ 1 := by
          refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
          rw [mem_bicolorIncident] at h1 h2
          exact hψ.eq_of_mem_ends_color h1.1 h2.1 h1.2.1 h2.2.1
            (h1.2.2.elim id id) (h2.2.2.elim id id)
        omega
      · rw [bicolorDeg_lt_two_iff hψ hα hβ hab]
        rw [bicolorDeg_lt_two_iff hφ hα hβ hab] at hdy
        rcases hdy with hαy | hβy
        · left
          exact (mem_miss_shift_fan_of_ne hφ hF hα).mpr
            ⟨Or.inl hαy, fun i hi hzi => (hI i hi hzi).1⟩
        · right
          exact (mem_miss_shift_fan_of_ne hφ hF hβ).mpr
            ⟨Or.inl hβy, fun i hi hzi => (hI i hi hzi).2⟩
    refine ⟨hF.1.edges_mem _ (chainEnd_mem _), shift_chainEnd hF.1.nodup _, hα, hβ, ?_⟩
    intro u hu
    have hends : G.ends (chainEnd F hF.1.nonempty) = s(x, y) := (G.otherEnd_spec _).symm
    rw [hends, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact hdx'
    · exact hdy'
  refine ⟨hhop, fun ⟨hh, hnotrel⟩ => ⟨hhop hh, fun u v huv => ?_⟩⟩
  have hends : G.ends (chainEnd F hF.1.nonempty) = s(x, y) := (G.otherEnd_spec _).symm
  rw [hends, Sym2.eq_iff] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnotrel
  · exact fun hrel => hnotrel hrel.symm

/-- **[Bernshteyn22, Fact 4.7]** (simple-graph specialization of Fact 2.7):
in a simple graph, `I` is empty because all edges of `F` are distinct and incident to `x`, so
`End(F)` is always `(Shift(φ, F), αβ)`-hopeful (resp. successful) whenever `F` is. -/
theorem fact_4_7_ber22 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ} {x : V} {F : List E}
    (hF : IsFan G x F) (hsh : IsShiftable G κ φ F) :
    (IsHopefulFan G κ φ α β x F → IsHopefulEdge G κ (shift φ F) α β (chainEnd F hF.1.nonempty)) ∧
    (IsSuccessfulFan G κ φ α β x F → IsSuccessfulEdge G κ (shift φ F) α β (chainEnd F hF.1.nonempty)) := by
  refine fact_2_7 hφ hF hsh fun i hi hzi => ?_
  exfalso
  have h1 : G.ends F[i] = s(x, fanVEnd G x F hF) := by
    have hx : x ∈ G.ends F[i] := hF.2 _ (List.getElem_mem (by omega))
    have hs := (G.otherEnd_spec hx).symm
    have hz' : fanVEnd G x F hF ∈ s(x, G.otherEnd hx) := hs ▸ hzi
    rw [Sym2.mem_iff] at hz'
    rcases hz' with hxe | hye
    · exact (fanVEnd_ne_pivot hF hxe).elim
    · rwa [hye]
  have h2 : G.ends (chainEnd F hF.1.nonempty) = s(x, fanVEnd G x F hF) := (G.otherEnd_spec _).symm
  have heq : F[i] = chainEnd F hF.1.nonempty :=
    hsimp _ (hF.1.edges_mem _ (List.getElem_mem (by omega))) _
      (hF.1.edges_mem _ (chainEnd_mem _)) (h1.trans h2.symm)
  rw [chainEnd_eq_getElem_last] at heq
  have hinj := List.nodup_iff_injective_getElem.mp hF.1.nodup
  have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨F.length - 1, by omega⟩) heq
  have := congrArg Fin.val hfin; dsimp at this; omega

/-! ### Vizing chains and non-intersecting multi-step chains -/

/-- **Definition 3.7 of [BernshteynD23] (Vizing chains, multigraph form)**:
a pair `(F, P)` where `F` is a `(φ, αβ)`-hopeful fan with pivot `x`, `α ∈ M(Shift(φ, F), x)`,
`β ∈ M(Shift(φ, F), vEnd(F))`, and `P` is a nonempty initial segment of
`P(End(F); Shift(φ, F), αβ)` with `vStart(P) = x`. -/
def IsVizingChain [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (α β : ℕ) (x : V) (F P : List E) : Prop :=
  ∃ hF : IsFan G x F, IsHopefulFan G κ φ α β x F ∧
    α ∈ G.miss κ (shift φ F) x ∧ β ∈ G.miss κ (shift φ F) (fanVEnd G x F hF) ∧
    ∃ m : ℕ, 1 ≤ m ∧
      m ≤ (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).length ∧
      P = (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).take m

/-- **Definition 5.1 of [BernshteynD23] / Definition 4.1 of [Dhawan24] (Non-intersecting chains)**:
for a sequence of `(Fᵢ, Pᵢ)` pairs, for all `0 ≤ i < j < k`:
`V(Fᵢ) ∩ V(Fⱼ + Pⱼ) = ∅` and `EInt(Pᵢ) ∩ E(Fⱼ + Pⱼ) = ∅`. -/
def IsNonIntersecting [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (steps : List (List E × List E)) : Prop :=
  ∀ (i j : ℕ) (hi : i < steps.length) (hj : j < steps.length), i < j →
    Disjoint (chainVerts G steps[i].1) (chainVerts G (chainSum steps[j].1 steps[j].2)) ∧
    Disjoint (internalEdges steps[i].2) (chainEdges (chainSum steps[j].1 steps[j].2))

end Vizing.MSVA
