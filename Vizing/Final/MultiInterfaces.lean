module

public import Vizing.Final.Interfaces
public import Vizing.Multi.MultiVizingFanBuild
public import Vizing.Multi.MultiVizingChain

/-!
# Multigraph subroutine interfaces for Appendix A / Section 10 (Lemmas A.7, A.8, 10.2, A.10)

This file defines the mathematical interfaces of the multigraph subroutines used by the multigraph
Section 10 algorithms (`multiExtendTo`, `multiEulerColor`) of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time*
(arXiv:2410.05240v3), Appendix A (`vizing-for-multi.tex`) and Appendix C (`small-delta.tex`):

* Multigraph `EdgeGraph` helpers (`one_le_maxMult_of_nonempty`, `maxMult_eq_zero_of_edges_empty`,
  `maxMult_le_add_of_partition`) and the vertex-count path bound `IsPathFrom.length_le_card_univ`.
* `MultiConstructUFansAlgo`: parameter structure for multigraph `Construct-U-Fans` (Lemma A.7,
  `vizing-for-multi.tex:80-86`), operating with `G.maxDeg + G.maxMult` colors on any loopless
  multigraph and returning `(χ', U_fans, steps)` with deterministic cost `O(m + Δ λ + 1)` and
  either at least `⌈λ / cufDenom⌉` newly colored edges or a separable collection of at least
  `⌈λ / cufDenom⌉` u-fans.
* `MultiColorUFansAlgo`: parameter structure for multigraph `Color-U-Fans` (Lemma A.8 and
  multigraph Lemma 10.1, `vizing-for-multi.tex:91-96`, `Vizing/ColorUFans/MultiLemma10_1.lean`),
  operating with `G.maxDeg + G.maxMult` colors on any loopless multigraph.
* `MultiEulerPartitionAlgo`: parameter structure for the multigraph Euler partition (Appendix A,
  `vizing-for-multi.tex:106-116`), splitting `H` into two edge-disjoint subgraphs with
  `m(Hᵢ) ≤ ⌈m(H)/2⌉`, `Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1`, and `μ(Hᵢ) ≤ ⌈μ(H)/2⌉` in `O(m(H) + 1)` steps.
* `pickMissingColors`, `multiVizingExtendEdge`, and `multiVizingExtendEdge_spec`: direct
  single-edge extension for loopless multigraphs plugging in Lemma A.3 (`EdgeGraph.multiVizingFan`,
  `EdgeGraph.lemma_A_3`) and `EdgeGraph.multiVizing` / `EdgeGraph.multiVizing_extends` from
  `Vizing/Multi/`, achieving both `≤ 11 Δ + m + 2 ≤ 12 m + 2` and `≤ 11 Δ + n + 2` steps.
-/

@[expose] public section

namespace Vizing

/-! ### Multigraph `EdgeGraph` helpers -/

namespace EdgeGraph

variable {V E : Type*}

/-- If a loopless multigraph has at least one edge, its maximum multiplicity is at least `1`. -/
theorem one_le_maxMult_of_nonempty [DecidableEq V] {G : EdgeGraph V E}
    (hne : G.edges.Nonempty) : 1 ≤ G.maxMult := by
  obtain ⟨e, he⟩ := hne
  have h1 : 1 ≤ (G.edges.filter fun e' => G.ends e' = G.ends e).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  exact le_trans h1
    (Finset.le_sup (f := fun e => (G.edges.filter fun e' => G.ends e' = G.ends e).card) he)

/-- If a loopless multigraph has no edges, its maximum multiplicity is `0`. -/
theorem maxMult_eq_zero_of_edges_empty [DecidableEq V] {G : EdgeGraph V E}
    (hemp : G.edges = ∅) : G.maxMult = 0 := by
  simp [maxMult, hemp]

/-- Splitting `H.edges` into disjoint `E₁ ∪ E₂ = H.edges` satisfies
`H.maxMult ≤ H₁.maxMult + H₂.maxMult`. -/
theorem maxMult_le_add_of_partition [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {E₁ E₂ : Finset E} (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges) :
    H.maxMult ≤ (H.restrict E₁ h₁).maxMult + (H.restrict E₂ h₂).maxMult := by
  unfold maxMult
  refine Finset.sup_le fun e he => ?_
  let f : Finset E → Finset E := fun S => S.filter fun e' => H.ends e' = H.ends e
  have hfilt : f H.edges = f E₁ ∪ f E₂ := by
    ext e'
    simp only [f, Finset.mem_filter, Finset.mem_union]
    rw [← hunion, Finset.mem_union]
    tauto
  have hdisj_f : Disjoint (f E₁) (f E₂) :=
    Finset.disjoint_left.mpr fun e' h1' h2' =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1').1 (Finset.mem_filter.mp h2').1
  have hcard : (f H.edges).card = (f E₁).card + (f E₂).card := by
    rw [hfilt, Finset.card_union_of_disjoint hdisj_f]
  have hle1 : (f E₁).card ≤ (H.restrict E₁ h₁).maxMult := by
    by_cases hne : (f E₁).Nonempty
    · obtain ⟨e₁, he₁⟩ := hne
      have he₁' := Finset.mem_filter.mp he₁
      have hsup := Finset.le_sup
        (f := fun e₀ => ((H.restrict E₁ h₁).edges.filter fun e' =>
          (H.restrict E₁ h₁).ends e' = (H.restrict E₁ h₁).ends e₀).card) he₁'.1
      simpa [f, restrict, maxMult, he₁'.2] using hsup
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hle2 : (f E₂).card ≤ (H.restrict E₂ h₂).maxMult := by
    by_cases hne : (f E₂).Nonempty
    · obtain ⟨e₂, he₂⟩ := hne
      have he₂' := Finset.mem_filter.mp he₂
      have hsup := Finset.le_sup
        (f := fun e₀ => ((H.restrict E₂ h₂).edges.filter fun e' =>
          (H.restrict E₂ h₂).ends e' = (H.restrict E₂ h₂).ends e₀).card) he₂'.1
      simpa [f, restrict, maxMult, he₂'.2] using hsup
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  change (f H.edges).card ≤ (H.restrict E₁ h₁).maxMult + (H.restrict E₂ h₂).maxMult
  omega

/-- Every simple vertex-path `P` in `G` has length strictly less than `|V|` (`P.length + 1 ≤ |V|`). -/
theorem IsPathFrom.length_le_card_univ [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    {u v : V} {P : List E} (hP : G.IsPathFrom u v P) :
    P.length + 1 ≤ Fintype.card V := by
  obtain ⟨vs, hw, _, _, hnd⟩ := hP
  have hcard : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup hnd
  have hle : vs.toFinset.card ≤ Fintype.card V := by
    calc vs.toFinset.card ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hlen : vs.length = P.length + 1 := hw.1
  omega

end EdgeGraph

/-! ### Interface 1: Multigraph `Construct-U-Fans` (Lemma A.7, Appendix A) -/

/-- **Subroutine interface for multigraph `Construct-U-Fans` (Lemma A.7, `vizing-for-multi.tex:80-86`).**

Given any loopless multigraph `G` and a partial `(G.maxDeg + G.maxMult)`-edge coloring `χ` with
`λ = |G.uncolored χ|` uncolored edges, `run G χ` deterministically returns `(χ', U_fans, steps)`
such that:
1. `χ'` is a proper partial `(G.maxDeg + G.maxMult)`-edge coloring with `|G.uncolored χ'| ≤ λ`;
2. `U_fans` is a separable collection of u-fans w.r.t. `χ'`;
3. Either at least `⌈λ / cufDenom⌉` net edges are colored (`λ - |G.uncolored χ'| ≥ ⌈λ / cufDenom⌉`),
   or `|U_fans| ≥ ⌈λ / cufDenom⌉`;
4. `steps ≤ constCuf * (m + G.maxDeg * λ + 1)`. -/
structure MultiConstructUFansAlgo (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
  cufDenom : ℕ
  cufDenom_pos : 1 ≤ cufDenom
  constCuf : ℕ
  constCuf_pos : 1 ≤ constCuf
  run : EdgeGraph V E → (E → Option ℕ) → (E → Option ℕ) × Finset (UComponent V E) × ℕ
  spec :
    ∀ (G : EdgeGraph V E) (χ : E → Option ℕ),
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ →
      let res := run G χ
      let χ' := res.1
      let U := res.2.1
      let steps := res.2.2
      let lam := (G.uncolored χ).card
      let lam' := (G.uncolored χ').card
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ' ∧
      lam' ≤ lam ∧
      G.IsSeparable (G.maxDeg + G.maxMult) χ' U ∧
      IsUFanOnly U ∧
      (ceilDiv lam cufDenom ≤ lam - lam' ∨ ceilDiv lam cufDenom ≤ U.card) ∧
      steps ≤ constCuf * (G.edges.card + G.maxDeg * lam + 1)

/-! ### Interface 2: Multigraph `Color-U-Fans` (Lemma A.8 & Multigraph Lemma 10.1) -/

/-- **Subroutine interface for multigraph `Color-U-Fans` (Lemma A.8 & multigraph Lemma 10.1,
`vizing-for-multi.tex:91-96`, `Vizing/ColorUFans/MultiLemma10_1.lean`).**

Parameterized by a type `Choice` of random-choice traces and by the algorithm's constants
(`colorDenom`, `constAct`, `constIter`, `constSucc`). Given any loopless multigraph `G`, a partial
`(G.maxDeg + G.maxMult)`-edge coloring `χ`, a nonempty separable collection `U` of `λ_fans = |U| ≥ 1`
u-fans, and a trace `ρ : Choice`, `run G χ U ρ` returns `(χ', primeIters, steps)` where:
1. `χ'` extends `χ` (`G.ExtendsTo (G.maxDeg + G.maxMult) χ χ' C`) to a subset `C ⊆ G.uncolored χ`
   of at least `⌈λ_fans / colorDenom⌉` newly colored edges (`vizing-for-multi.tex:91-93`);
2. `steps` satisfies the Lemma 10.1 cost decomposition
   `λ_fans * steps ≤ λ_fans * (constAct * m) + primeIters * (constIter * m)`;
3. `succBound G λ_fans ≤ constSucc * λ_fans` bounds the successful `Prime-U-Fans` iterations needed;
4. `primeCounting` witnesses Lemma 8.5 (`≥ 1/4` success fraction) and Lemma 8.7 (`O(m / λ_fans)`). -/
structure MultiColorUFansAlgo (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
  Choice : Type
  colorDenom : ℕ
  constAct : ℕ
  constIter : ℕ
  constSucc : ℕ
  colorDenom_pos : 1 ≤ colorDenom
  constAct_pos : 1 ≤ constAct
  constIter_pos : 1 ≤ constIter
  constSucc_pos : 1 ≤ constSucc
  succBound : EdgeGraph V E → ℕ → ℕ
  succBound_le : ∀ G lamFans, succBound G lamFans ≤ constSucc * lamFans
  run : EdgeGraph V E → (E → Option ℕ) → Finset (UComponent V E) → Choice →
    (E → Option ℕ) × ℕ × ℕ
  spec :
    ∀ (G : EdgeGraph V E) (χ : E → Option ℕ) (U : Finset (UComponent V E)) (ρ : Choice),
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ →
      G.IsSeparable (G.maxDeg + G.maxMult) χ U →
      IsUFanOnly U →
      1 ≤ U.card →
      let res := run G χ U ρ
      let χ' := res.1
      let t := res.2.1
      let steps := res.2.2
      (∃ C ⊆ G.uncolored χ, G.ExtendsTo (G.maxDeg + G.maxMult) χ χ' C ∧
        ceilDiv U.card colorDenom ≤ C.card) ∧
      U.card * steps ≤ U.card * (constAct * G.edges.card) + t * (constIter * G.edges.card)
  primeCounting :
    ∀ (G : EdgeGraph V E) (χ : E → Option ℕ) (U : Finset (UComponent V E)),
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ →
      G.IsSeparable (G.maxDeg + G.maxMult) χ U →
      IsUFanOnly U →
      1 ≤ U.card →
      Nonempty (PrimeUFansCounting V E constIter G.edges.card U.card)

/-! ### Interface 3: Multigraph Euler partition (Appendix A, Lemma A.10) -/

/-- **Subroutine interface for the multigraph Euler partition (Appendix A, `vizing-for-multi.tex:106-116`).**

Splits any loopless multigraph `H` into two edge-disjoint subgraphs `H₁, H₂` with:
- `m(Hᵢ) ≤ ⌈m(H) / 2⌉` (`(H.edges.card + 1) / 2`),
- `Δ(Hᵢ) ≤ ⌊Δ(H) / 2⌋ + 1`,
- `μ(Hᵢ) ≤ ⌈μ(H) / 2⌉` (`(H.maxMult + 1) / 2`),
in `O(m(H) + 1)` deterministic steps.

Departure from the paper: `vizing-for-multi.tex:107-108` claims a plain Euler partition gives
`Δ(Hᵢ) ≤ ⌈Δ/2⌉` and `μ(Hᵢ) ≤ ⌈μ/2⌉`; a plain Euler tour need not halve multiplicities and no
edge partition of `K₃` achieves `⌈Δ/2⌉`. Splitting parallel pairs first and taking an Euler tour
of the simple remainder (`Vizing.eulerPartitionModel_spec` in `Vizing/Graph/EulerModel.lean`)
achieves `Δ(Hᵢ) ≤ ⌊Δ/2⌋ + 1` and `μ(Hᵢ) ≤ ⌈μ/2⌉`, which gives `2 · (⌊Δ/2⌋ + 1 + ⌈μ/2⌉) ≤ Δ + μ + 3`
colors (at most `3` classes uncolored). See `corrections/paper.md`, "The Euler partition, the
degree bound" and "The Euler partition of a multigraph". -/
structure MultiEulerPartitionAlgo (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
  constEuler : ℕ
  constEuler_pos : 1 ≤ constEuler
  split : EdgeGraph V E → Finset E × Finset E × ℕ
  spec :
    ∀ (H : EdgeGraph V E),
      let res := split H
      let E₁ := res.1
      let E₂ := res.2.1
      let steps := res.2.2
      Disjoint E₁ E₂ ∧
      E₁ ∪ E₂ = H.edges ∧
      E₁.card ≤ (H.edges.card + 1) / 2 ∧
      E₂.card ≤ (H.edges.card + 1) / 2 ∧
      (∀ (h₁ : E₁ ⊆ H.edges), (H.restrict E₁ h₁).maxDeg ≤ H.maxDeg / 2 + 1) ∧
      (∀ (h₂ : E₂ ⊆ H.edges), (H.restrict E₂ h₂).maxDeg ≤ H.maxDeg / 2 + 1) ∧
      (∀ (h₁ : E₁ ⊆ H.edges), (H.restrict E₁ h₁).maxMult ≤ (H.maxMult + 1) / 2) ∧
      (∀ (h₂ : E₂ ⊆ H.edges), (H.restrict E₂ h₂).maxMult ≤ (H.maxMult + 1) / 2) ∧
      steps ≤ constEuler * (H.edges.card + 1)

/-- Forget the multiplicity and edge-count bounds to obtain an `EulerPartitionAlgo`. -/
def MultiEulerPartitionAlgo.toEulerPartitionAlgo {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] (ep : MultiEulerPartitionAlgo V E) : EulerPartitionAlgo V E where
  constEuler := ep.constEuler
  constEuler_pos := ep.constEuler_pos
  split := ep.split
  spec H :=
    let h := ep.spec H
    ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-! ### Interface 4 (plugged in directly): Multigraph one-edge extension (Lemma A.3 + Vizing chain) -/

section MultiVizingDirect

variable {V E : Type*} [DecidableEq V]

/-- Choose a subset of `μ` missing colors at vertex `x` under a partial `κ`-coloring `χ`
(returning `∅` as fallback if fewer than `μ` colors are missing; when `deg(x) + μ ≤ κ`, at least
`μ` missing colors always exist by `card_miss_add_deg`). -/
noncomputable def pickMissingColors (G : EdgeGraph V E) (κ μ : ℕ) (χ : E → Option ℕ) (x : V) :
    Finset ℕ :=
  if h : ∃ C : Finset ℕ, C ⊆ G.miss κ χ x ∧ C.card = μ then h.choose else ∅

theorem pickMissingColors_spec {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {x : V} (hκ : G.deg x + μ ≤ κ) :
    pickMissingColors G κ μ χ x ⊆ G.miss κ χ x ∧
    (pickMissingColors G κ μ χ x).card = μ := by
  have hcard := G.card_miss_add_deg hχ x
  have hex : ∃ C : Finset ℕ, C ⊆ G.miss κ χ x ∧ C.card = μ :=
    Finset.exists_subset_card_eq (by omega)
  simp only [pickMissingColors, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Extend a partial `(G.maxDeg + G.maxMult)`-edge coloring `χ` of any loopless multigraph `G` to
one uncolored edge `e` by running `multiVizingFan` (Lemma A.3) followed by `multiVizing`
(multigraph Vizing chain, `Vizing/Multi/MultiVizingChain.lean`). Returns `(χ', steps)`. -/
noncomputable def multiVizingExtendEdge [Fintype V] [DecidableEq E] (G : EdgeGraph V E)
    (χ : E → Option ℕ) (e : E) : (E → Option ℕ) × ℕ :=
  if _ : e ∈ G.edges ∧ χ e = none then
    let κ := G.maxDeg + G.maxMult
    let μ := G.maxMult
    let u := (G.ends e).out.1
    let v := (G.ends e).out.2
    let clrs := pickMissingColors G κ μ χ
    let α := pickMissingColor G κ χ u
    let fanRes := G.multiVizingFan κ μ χ clrs u v e α
    let vizRes := G.multiVizing κ χ fanRes.1
    (vizRes.1, fanRes.2 + vizRes.2 + 1)
  else
    (χ, 1)

/-- **Direct multigraph single-edge extension from Lemma A.3 and `multiVizing_extends`
(`Vizing/Multi/`).**

Given any loopless multigraph `G`, a proper partial `(G.maxDeg + G.maxMult)`-edge coloring `χ`,
and an uncolored edge `e ∈ G.uncolored χ`, `multiVizingExtendEdge` extends `χ` to `e` in:
- at most `11 * G.maxDeg + G.edges.card + 2 ≤ 12 * G.edges.card + 2` steps (using `|P| ≤ m` and
  `Δ ≤ m`), and
- at most `11 * G.maxDeg + Fintype.card V + 2` steps (using `|P| ≤ n`, for the `Δ ≥ n` bypass in
  Corollary C.1, part 2). -/
theorem multiVizingExtendEdge_spec [Fintype V] [DecidableEq E] {G : EdgeGraph V E}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    {e : E} (he : e ∈ G.uncolored χ) :
    let res := multiVizingExtendEdge G χ e
    G.ExtendsToEdge (G.maxDeg + G.maxMult) χ res.1 e ∧
    (G.uncolored res.1).card + 1 ≤ (G.uncolored χ).card ∧
    res.2 ≤ 11 * G.maxDeg + G.edges.card + 2 ∧
    res.2 ≤ 12 * G.edges.card + 2 ∧
    res.2 ≤ 11 * G.maxDeg + Fintype.card V + 2 := by
  have he_mem : e ∈ G.edges ∧ χ e = none := EdgeGraph.mem_uncolored.mp he
  have hμ_pos : 1 ≤ G.maxMult := G.one_le_maxMult_of_nonempty ⟨e, he_mem.1⟩
  have hκ_one : ∀ x : V, G.deg x + 1 ≤ G.maxDeg + G.maxMult := fun x => by
    have := G.deg_le_maxDeg x; omega
  have hκ_μ : ∀ x : V, G.deg x + G.maxMult ≤ G.maxDeg + G.maxMult := fun x =>
    Nat.add_le_add_right (G.deg_le_maxDeg x) G.maxMult
  have hα : pickMissingColor G (G.maxDeg + G.maxMult) χ (G.ends e).out.1 ∈
      G.miss (G.maxDeg + G.maxMult) χ (G.ends e).out.1 :=
    pickMissingColor_mem hχ (hκ_one _)
  have hclrs : ∀ x : V,
      pickMissingColors G (G.maxDeg + G.maxMult) G.maxMult χ x ⊆
        G.miss (G.maxDeg + G.maxMult) χ x ∧
      (pickMissingColors G (G.maxDeg + G.maxMult) G.maxMult χ x).card = G.maxMult :=
    fun x => pickMissingColors_spec hχ (hκ_μ x)
  have hunf : multiVizingExtendEdge G χ e =
      let κ := G.maxDeg + G.maxMult
      let μ := G.maxMult
      let u := (G.ends e).out.1
      let v := (G.ends e).out.2
      let clrs := pickMissingColors G κ μ χ
      let α := pickMissingColor G κ χ u
      let fanRes := G.multiVizingFan κ μ χ clrs u v e α
      let vizRes := G.multiVizing κ χ fanRes.1
      (vizRes.1, fanRes.2 + vizRes.2 + 1) := by
    unfold multiVizingExtendEdge
    exact dite_eq_left_of_eq_true (eq_true he_mem)
  dsimp only
  rw [hunf]
  dsimp only
  let u := (G.ends e).out.1
  let v := (G.ends e).out.2
  have huv : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
  let clrs := pickMissingColors G (G.maxDeg + G.maxMult) G.maxMult χ
  let α := pickMissingColor G (G.maxDeg + G.maxMult) χ u
  have hfan := (G.lemma_A_3 hχ le_rfl he_mem.1 huv he_mem.2 hα).2 clrs hclrs
  let fanRes := G.multiVizingFan (G.maxDeg + G.maxMult) G.maxMult χ clrs u v e α
  have hF : G.IsMultiVizingFan (G.maxDeg + G.maxMult) G.maxMult χ fanRes.1 := hfan.1
  have hfirst : fanRes.1.firstEdge hF.nonempty = e := (hfan.2.2.2.1 hF.nonempty).2
  have hv := G.multiVizing_extends hχ hF
  rw [hfirst] at hv
  let P := G.multiVizingPath (G.maxDeg + G.maxMult) χ fanRes.1
  have hP_le_m : P.length ≤ G.edges.card := by
    change (G.multiVizingPath (G.maxDeg + G.maxMult) χ fanRes.1).length ≤ G.edges.card
    unfold EdgeGraph.multiVizingPath
    split_ifs with htriv
    · simp
    · have hspec := G.multiVizingPath_spec hχ hF htriv
      dsimp only [EdgeGraph.multiVizingPath] at hspec
      rw [ite_eq_right_iff.mpr fun h => absurd h htriv] at hspec
      exact hspec.1.1.1.length_le_card_edges
  have hP_le_n : P.length ≤ Fintype.card V := by
    change (G.multiVizingPath (G.maxDeg + G.maxMult) χ fanRes.1).length ≤ Fintype.card V
    unfold EdgeGraph.multiVizingPath
    split_ifs with htriv
    · simp
    · have hspec := G.multiVizingPath_spec hχ hF htriv
      dsimp only [EdgeGraph.multiVizingPath] at hspec
      rw [ite_eq_right_iff.mpr fun h => absurd h htriv] at hspec
      have hlen := hspec.1.1.1.length_le_card_univ
      omega
  have hcard : (G.uncolored (G.multiVizing (G.maxDeg + G.maxMult) χ fanRes.1).1).card + 1 ≤
      (G.uncolored χ).card := by
    have hsub : G.uncolored (G.multiVizing (G.maxDeg + G.maxMult) χ fanRes.1).1 ⊆
        G.uncolored χ \ {e} :=
      hv.1.uncolored_subset
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),
      Finset.card_singleton] at hle
    have hpos : 1 ≤ (G.uncolored χ).card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  have hmax_le : G.maxDeg ≤ G.edges.card := G.maxDeg_le_card_edges
  have hfan_steps : fanRes.2 ≤ 8 * G.maxDeg := hfan.2.2.2.2.2
  have hv_steps : (G.multiVizing (G.maxDeg + G.maxMult) χ fanRes.1).2 ≤
      3 * G.maxDeg + P.length + 1 := hv.2
  refine ⟨hv.1, hcard, ?_, ?_, ?_⟩
  · exact Nat.add_le_add_right (by omega : fanRes.2 + (G.multiVizing _ χ fanRes.1).2 ≤
      11 * G.maxDeg + G.edges.card + 1) 1
  · exact Nat.add_le_add_right (by omega : fanRes.2 + (G.multiVizing _ χ fanRes.1).2 ≤
      12 * G.edges.card + 1) 1
  · exact Nat.add_le_add_right (by omega : fanRes.2 + (G.multiVizing _ χ fanRes.1).2 ≤
      11 * G.maxDeg + Fintype.card V + 1) 1

end MultiVizingDirect

end Vizing
