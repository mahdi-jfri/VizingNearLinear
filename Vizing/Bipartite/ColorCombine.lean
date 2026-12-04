module

public import Mathlib.Data.Nat.Log
public import Vizing.Bipartite.Lemma32
import Mathlib.Tactic.Ring

/-!
# Theorem 3.1 building blocks: Euler partition spec, color combination, uncoloring, and matching extension

This file provides the building blocks used by the recursive model of **Theorem 3.1**
(`Vizing/Bipartite/Theorem31.lean`):

* `SubgraphEulerPartition G`: parameter specifying an Euler partition of the bipartite graph `G`
  (since bipartite graphs have no odd cycles, every subgraph `H` with `2 ≤ maxDeg H` partitions
  into two edge-disjoint subgraphs of maximum degree at most `⌈maxDeg H / 2⌉`).
* `BipExtStep V E`: parameter specifying one successful invocation of Lemma 3.2, instantiated
  unconditionally for all bipartite graphs by `bipExtStepOfAlg1` via
  `exists_bipartiteExtension_good_run`.
* `combineDisjointColorings` and `uncolorTwoLeastCommon`: combine the two recursive `⌈Δ/2⌉`-edge
  colorings using disjoint color sets and uncolor the two least common color classes, yielding a
  partial `Δ`-edge coloring and two edge-disjoint uncolored matchings `U₁`, `U₂`.
* `extendMatching` and `extendMatching_spec`: repeatedly apply Lemma 3.2 to a matching `U` until
  all edges of `U` are colored, proving correctness and the `O(Δ · log n)` invocation count
  `calls ≤ 20 * Δ * (log₂(max |V| 1) + 1)`.
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-! ### Tool parameters: bipartite Euler partition and Lemma 3.2 step -/

/-- Specification of an Euler partition of a bipartite graph (Section 3, Proof of Theorem 3.1):
for every edge subset `H ⊆ G.edges` whose induced subgraph has maximum degree `Δ ≥ 2`, splits `H`
into two disjoint sets `E₁, E₂` with `E₁ ∪ E₂ = H` and maximum degree at most
`⌈Δ / 2⌉ = (Δ + 1) / 2` in each half. -/
structure SubgraphEulerPartition [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) where
  split : ∀ (H : Finset E) (hH : H ⊆ G.edges), 2 ≤ (G.restrict H hH).maxDeg → Finset E × Finset E
  disjoint : ∀ H hH hΔ, Disjoint (split H hH hΔ).1 (split H hH hΔ).2
  union : ∀ H hH hΔ, (split H hH hΔ).1 ∪ (split H hH hΔ).2 = H
  maxDeg_fst : ∀ H hH hΔ,
    (G.restrict (split H hH hΔ).1
      ((Finset.subset_union_left.trans (union H hH hΔ).subset).trans hH)).maxDeg ≤
      ((G.restrict H hH).maxDeg + 1) / 2
  maxDeg_snd : ∀ H hH hΔ,
    (G.restrict (split H hH hΔ).2
      ((Finset.subset_union_right.trans (union H hH hΔ).subset).trans hH)).maxDeg ≤
      ((G.restrict H hH).maxDeg + 1) / 2

/-- Specification of one successful application of Lemma 3.2 (`BipartiteExtension`): given a
bipartite graph `G` with `2 ≤ Δ`, `G.maxDeg ≤ Δ`, `Δ ≤ G.edges.card`, a partial `Δ`-edge coloring
`χ`, and a nonempty uncolored matching `U`, returns a partial `Δ`-edge coloring `χ'` extending `χ`
to a subset `S ⊆ U` with `U.card ≤ 20 * Δ * S.card` and `1 ≤ S.card`. -/
structure BipExtStep (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
  step : ∀ (G : EdgeGraph V E) (Δ : ℕ) (χ : E → Option ℕ) (U : Finset E),
    G.toSimpleGraph.IsBipartite → 2 ≤ Δ → G.maxDeg ≤ Δ → Δ ≤ G.edges.card →
    G.IsPartialColoring Δ χ → G.IsMatching U → (∀ e ∈ U, χ e = none) → 0 < U.card →
    (E → Option ℕ) × Finset E
  isPartial : ∀ (G : EdgeGraph V E) Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos,
    G.IsPartialColoring Δ (step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).1
  extends_to : ∀ (G : EdgeGraph V E) Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos,
    G.ExtendsTo Δ χ (step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).1
      (step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).2
  subset_U : ∀ (G : EdgeGraph V E) Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos,
    (step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).2 ⊆ U
  progress : ∀ (G : EdgeGraph V E) Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos,
    U.card ≤ 20 * Δ * (step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).2.card
  card_pos : ∀ (G : EdgeGraph V E) Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos,
    1 ≤ (step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).2.card

/-- Instantiation of `BipExtStep` directly from Algorithm 1 (`exists_bipartiteExtension_good_run`),
showing that the Lemma 3.2 specification holds unconditionally for every bipartite graph. -/
noncomputable def bipExtStepOfAlg1 [Fintype V] [DecidableEq V] [DecidableEq E] : BipExtStep V E := by
  classical
  have hex : ∀ (G : EdgeGraph V E) (Δ : ℕ) (χ : E → Option ℕ) (U : Finset E),
      G.toSimpleGraph.IsBipartite → 2 ≤ Δ → G.maxDeg ≤ Δ → Δ ≤ G.edges.card →
      G.IsPartialColoring Δ χ → G.IsMatching U → (∀ e ∈ U, χ e = none) → 0 < U.card →
      ∃ p : (E → Option ℕ) × Finset E,
        G.IsPartialColoring Δ p.1 ∧ G.ExtendsTo Δ χ p.1 p.2 ∧ p.2 ⊆ U ∧
        U.card ≤ 20 * Δ * p.2.card ∧ 1 ≤ p.2.card := by
    intro G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
    obtain ⟨ch⟩ := exists_bipExtChoices G Δ
    obtain ⟨α, β, hlc⟩ := G.exists_twoLeastCommon h2 χ
    obtain ⟨χ', S, h1, h2', h3, h4, h5⟩ :=
      exists_bipartiteExtension_good_run ch hbip (by omega) hΔ hΔm hU hpos hχ hun hlc
    exact ⟨(χ', S), h1, h2', h3, h4, h5⟩
  exact {
    step := fun G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos =>
      (hex G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).choose
    isPartial := fun G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos =>
      (hex G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).choose_spec.1
    extends_to := fun G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos =>
      (hex G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).choose_spec.2.1
    subset_U := fun G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos =>
      (hex G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).choose_spec.2.2.1
    progress := fun G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos =>
      (hex G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).choose_spec.2.2.2.1
    card_pos := fun G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos =>
      (hex G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).choose_spec.2.2.2.2 }

/-! ### Combining disjoint colorings and uncoloring two least common color classes -/

/-- Combine a full `κ`-coloring `χ₁` of `E₁` and a full `κ`-coloring `χ₂` of `E₂` using disjoint
color sets `{1, …, κ}` and `{κ + 1, …, 2κ}`. -/
def combineDisjointColorings [DecidableEq E] (E₁ : Finset E) (κ : ℕ)
    (χ₁ χ₂ : E → Option ℕ) (e : E) : Option ℕ :=
  if e ∈ E₁ then χ₁ e else (χ₂ e).map (· + κ)

/-- Combining full `κ`-colorings of a partition `(E₁, E₂)` of `G.edges` yields a full
`(2 * κ)`-edge coloring of `G`. -/
theorem isFullColoring_combineDisjointColorings [DecidableEq E] {G : EdgeGraph V E}
    {E₁ E₂ : Finset E} (hE₁ : E₁ ⊆ G.edges) (hE₂ : E₂ ⊆ G.edges)
    (hunion : E₁ ∪ E₂ = G.edges) {κ : ℕ}
    {χ₁ χ₂ : E → Option ℕ}
    (h1 : (G.restrict E₁ hE₁).IsFullColoring κ χ₁)
    (h2 : (G.restrict E₂ hE₂).IsFullColoring κ χ₂) :
    G.IsFullColoring (2 * κ) (combineDisjointColorings E₁ κ χ₁ χ₂) := by
  have hmem_E₂ : ∀ {e}, e ∈ G.edges → e ∉ E₁ → e ∈ E₂ := by
    intro e he hnot
    rw [← hunion, Finset.mem_union] at he
    exact he.resolve_left hnot
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he c hc
    unfold combineDisjointColorings at hc
    split_ifs at hc with h1e
    · have hb := h1.1.1 e h1e c hc; omega
    · have h2e := hmem_E₂ he h1e
      rcases Option.eq_none_or_eq_some (χ₂ e) with hn | ⟨d, hd⟩
      · rw [hn] at hc; simp at hc
      · rw [hd] at hc; simp only [Option.map_some, Option.some.injEq] at hc
        have hb := h2.1.1 e h2e d hd; omega
  · intro e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
    unfold combineDisjointColorings at hc₁ hc₂
    split_ifs at hc₁ hc₂ with h11 h12 h22
    · exact h1.1.2 e₁ h11 e₂ h12 hne hadj c hc₁ hc₂
    · have h22' := hmem_E₂ he₂ h12
      rcases Option.eq_none_or_eq_some (χ₂ e₂) with hn | ⟨d₂, hd₂⟩
      · rw [hn] at hc₂; simp at hc₂
      · rw [hd₂] at hc₂; simp only [Option.map_some, Option.some.injEq] at hc₂
        have hb1 := h1.1.1 e₁ h11 c hc₁
        have hb2 := h2.1.1 e₂ h22' d₂ hd₂
        omega
    · have h21' := hmem_E₂ he₁ h11
      rcases Option.eq_none_or_eq_some (χ₂ e₁) with hn | ⟨d₁, hd₁⟩
      · rw [hn] at hc₁; simp at hc₁
      · rw [hd₁] at hc₁; simp only [Option.map_some, Option.some.injEq] at hc₁
        have hb1 := h2.1.1 e₁ h21' d₁ hd₁
        have hb2 := h1.1.1 e₂ h22 c hc₂
        omega
    · have h21' := hmem_E₂ he₁ h11
      have h22' := hmem_E₂ he₂ h22
      rcases Option.eq_none_or_eq_some (χ₂ e₁) with hn | ⟨d₁, hd₁⟩
      · rw [hn] at hc₁; simp at hc₁
      · rcases Option.eq_none_or_eq_some (χ₂ e₂) with hn2 | ⟨d₂, hd₂⟩
        · rw [hn2] at hc₂; simp at hc₂
        · rw [hd₁] at hc₁; rw [hd₂] at hc₂
          simp only [Option.map_some, Option.some.injEq] at hc₁ hc₂
          have hdeq : d₁ = d₂ := by omega
          exact h2.1.2 e₁ h21' e₂ h22' hne hadj d₁ hd₁ (hdeq ▸ hd₂)
  · intro e he
    unfold combineDisjointColorings
    split_ifs with h1e
    · exact h1.2 e h1e
    · have h2e := hmem_E₂ he h1e
      have hne := h2.2 e h2e
      rcases Option.eq_none_or_eq_some (χ₂ e) with hn | ⟨d, hd⟩
      · exact absurd hn hne
      · simp [hd]

/-- Weakening the color bound of a full coloring from `κ₁` to `κ₂ ≥ κ₁`. -/
theorem IsFullColoring.mono {G : EdgeGraph V E} {κ₁ κ₂ : ℕ} {χ : E → Option ℕ}
    (h : G.IsFullColoring κ₁ χ) (hle : κ₁ ≤ κ₂) : G.IsFullColoring κ₂ χ :=
  ⟨⟨fun e he c hc => let hb := h.1.1 e he c hc; ⟨hb.1, le_trans hb.2 hle⟩, h.1.2⟩, h.2⟩

/-- Order-preserving bijection from `[1, Δ + 2] \ {a, b}` (with `1 ≤ a < b ≤ Δ + 2`) onto `[1, Δ]`. -/
def relabelDropTwo (a b c : ℕ) : ℕ :=
  if c < a then c else if c < b then c - 1 else c - 2

theorem relabelDropTwo_bounds {Δ a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ Δ + 2)
    (hc1 : 1 ≤ c) (hc2 : c ≤ Δ + 2) (hca : c ≠ a) (hcb : c ≠ b) :
    1 ≤ relabelDropTwo a b c ∧ relabelDropTwo a b c ≤ Δ := by
  unfold relabelDropTwo
  split_ifs <;> omega

theorem relabelDropTwo_inj {a b c₁ c₂ : ℕ} (hab : a < b)
    (h1a : c₁ ≠ a) (h1b : c₁ ≠ b) (h2a : c₂ ≠ a) (h2b : c₂ ≠ b)
    (heq : relabelDropTwo a b c₁ = relabelDropTwo a b c₂) : c₁ = c₂ := by
  unfold relabelDropTwo at heq
  split_ifs at heq <;> omega

/-- Uncoloring the two least common color classes of a full `(Δ + 2)`-edge coloring `χ_comb`
produces a partial `Δ`-edge coloring `χ₀` together with two edge-disjoint matchings `U₁, U₂`
whose union is `G.uncolored χ₀` (Section 3, Proof of Theorem 3.1). -/
noncomputable def uncolorTwoLeastCommon (G : EdgeGraph V E) (Δ : ℕ) (χ_comb : E → Option ℕ) :
    (E → Option ℕ) × Finset E × Finset E := by
  classical
  have hlc := G.exists_twoLeastCommon (by omega : 2 ≤ Δ + 2) χ_comb
  let c₁ := hlc.choose
  let c₂ := hlc.choose_spec.choose
  let a := min c₁ c₂
  let b := max c₁ c₂
  let χ₀ : E → Option ℕ := fun e =>
    match χ_comb e with
    | none => none
    | some c => if c = a ∨ c = b then none else some (relabelDropTwo a b c)
  exact (χ₀, G.colorClass χ_comb a, G.colorClass χ_comb b)

theorem uncolorTwoLeastCommon_spec [DecidableEq E] {G : EdgeGraph V E} {Δ : ℕ}
    {χ_comb : E → Option ℕ} (hfull : G.IsFullColoring (Δ + 2) χ_comb) :
    let res := uncolorTwoLeastCommon G Δ χ_comb
    G.IsPartialColoring Δ res.1 ∧
    G.IsMatching res.2.1 ∧
    G.IsMatching res.2.2 ∧
    Disjoint res.2.1 res.2.2 ∧
    G.uncolored res.1 = res.2.1 ∪ res.2.2 := by
  classical
  unfold uncolorTwoLeastCommon
  dsimp only
  set hlc := G.exists_twoLeastCommon (by omega : 2 ≤ Δ + 2) χ_comb
  set c₁ := hlc.choose
  set c₂ := hlc.choose_spec.choose
  have hspec : G.IsTwoLeastCommon (Δ + 2) χ_comb c₁ c₂ := hlc.choose_spec.choose_spec
  have hc1 := Finset.mem_Icc.mp hspec.1
  have hc2 := Finset.mem_Icc.mp hspec.2.1
  have hne : c₁ ≠ c₂ := hspec.2.2.1
  set a := min c₁ c₂
  set b := max c₁ c₂
  have ha1 : 1 ≤ a := le_min hc1.1 hc2.1
  have hab : a < b := by unfold a b; omega
  have hb2 : b ≤ Δ + 2 := max_le hc1.2 hc2.2
  refine ⟨⟨?_, ?_⟩, hfull.1.isMatching_colorClass a, hfull.1.isMatching_colorClass b, ?_, ?_⟩
  · intro e he c hc
    dsimp only at hc
    rcases Option.eq_none_or_eq_some (χ_comb e) with hn | ⟨d, hd⟩
    · rw [hn] at hc; simp at hc
    · rw [hd] at hc; dsimp only at hc
      split_ifs at hc with habd
      push Not at habd
      simp only [Option.some.injEq] at hc
      have hdb := hfull.1.1 e he d hd
      rw [← hc]
      exact relabelDropTwo_bounds ha1 hab hb2 hdb.1 hdb.2 habd.1 habd.2
  · intro e₁ he₁ e₂ he₂ hne_e hadj c hc₁ hc₂
    dsimp only at hc₁ hc₂
    rcases Option.eq_none_or_eq_some (χ_comb e₁) with hn₁ | ⟨d₁, hd₁⟩
    · rw [hn₁] at hc₁; simp at hc₁
    · rcases Option.eq_none_or_eq_some (χ_comb e₂) with hn₂ | ⟨d₂, hd₂⟩
      · rw [hn₂] at hc₂; simp at hc₂
      · rw [hd₁] at hc₁; rw [hd₂] at hc₂; dsimp only at hc₁ hc₂
        split_ifs at hc₁ hc₂ with h1 h2
        push Not at h1 h2
        simp only [Option.some.injEq] at hc₁ hc₂
        have hdeq := relabelDropTwo_inj hab h1.1 h1.2 h2.1 h2.2 (hc₁.trans hc₂.symm)
        exact hfull.1.2 e₁ he₁ e₂ he₂ hne_e hadj d₁ hd₁ (hdeq ▸ hd₂)
  · rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_colorClass] at h1 h2
    have heq : a = b := Option.some.inj (h1.2.symm.trans h2.2)
    omega
  · ext e
    simp only [mem_uncolored, Finset.mem_union, mem_colorClass]
    constructor
    · rintro ⟨heE, hnone⟩
      rcases Option.eq_none_or_eq_some (χ_comb e) with hn | ⟨d, hd⟩
      · exact absurd hn (hfull.2 e heE)
      · rw [hd] at hnone; dsimp only at hnone
        split_ifs at hnone with habd
        rcases habd with rfl | rfl
        · exact Or.inl ⟨heE, hd⟩
        · exact Or.inr ⟨heE, hd⟩
    · rintro (⟨heE, hae⟩ | ⟨heE, hbe⟩)
      · exact ⟨heE, by rw [hae]; simp⟩
      · exact ⟨heE, by rw [hbe]; simp⟩

/-! ### Repeated application of Lemma 3.2 to color a matching (`O(Δ · log n)` calls) -/

private theorem pow_add_mul_le_succ_pow (a : ℕ) :
    ∀ n : ℕ, 1 ≤ n → a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_mul_le_succ_pow a (k + 1) (by omega)
    have hmul : (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) ≤ (a + 1) ^ (k + 1) * (a + 1) :=
      Nat.mul_le_mul_right (a + 1) ih
    have hexp : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := pow_succ (a + 1) (k + 1)
    have hpow1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have hpow2 : a ^ (k + 1) = a ^ k * a := pow_succ a k
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub, hexp]
    have hcalc : a ^ (k + 2) + (k + 2) * a ^ (k + 1) ≤
        (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
      rw [hpow1, hpow2]
      have h1 : (a ^ k * a + (k + 1) * a ^ k) * (a + 1) =
          a ^ k * a * a + (k + 2) * (a ^ k * a) + (k + 1) * a ^ k := by ring
      omega
    exact le_trans hcalc hmul

private theorem two_mul_pred_pow_le_pow {N : ℕ} (hN : 2 ≤ N) :
    2 * (N - 1) ^ N ≤ N ^ N := by
  have h := pow_add_mul_le_succ_pow (N - 1) N (by omega)
  have hN_eq : N - 1 + 1 = N := by omega
  rw [hN_eq] at h
  have h1 : (N - 1) ^ N = (N - 1) ^ (N - 1) * (N - 1) := by
    rw [← pow_succ, hN_eq]
  have h2 : 2 * (N - 1) ^ N ≤ (N - 1) ^ N + N * (N - 1) ^ (N - 1) := by
    have : (N - 1) * (N - 1) ^ (N - 1) ≤ N * (N - 1) ^ (N - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at h1
    omega
  exact le_trans h2 h

/-- Repeatedly apply Lemma 3.2 (`extStep`) to color all edges of a matching `U`, returning
`(finalColoring, numCalls)`. -/
noncomputable def extendMatching [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (extStep : BipExtStep V E)
    (hbip : G.toSimpleGraph.IsBipartite) (h2 : 2 ≤ Δ) (hΔ : G.maxDeg ≤ Δ)
    (hΔm : Δ ≤ G.edges.card)
    (χ : E → Option ℕ) (U : Finset E)
    (hχ : G.IsPartialColoring Δ χ) (hU : G.IsMatching U) (hun : ∀ e ∈ U, χ e = none) :
    (E → Option ℕ) × ℕ :=
  if hpos : 0 < U.card then
    let res := extStep.step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
    let χ₁ := res.1
    let S := res.2
    let U' := U.filter fun e => χ₁ e = none
    have _hU'_lt : U'.card < U.card := by
      have hsub : U' ⊆ U \ S := by
        intro e he
        have hf := Finset.mem_filter.mp he
        refine Finset.mem_sdiff.mpr ⟨hf.1, fun hS => ?_⟩
        exact (extStep.extends_to G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos).2.1 e hS hf.2
      have hSsub := extStep.subset_U G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hSpos := extStep.card_pos G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hsdiff : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSsub
      have hSpos' : 1 ≤ S.card := hSpos
      have hle := Finset.card_le_card hsub
      omega
    have hχ₁ := extStep.isPartial G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
    have hU' := hU.subset (Finset.filter_subset _ _)
    have hun' : ∀ e ∈ U', χ₁ e = none := fun e he => (Finset.mem_filter.mp he).2
    let recRes := extendMatching G Δ extStep hbip h2 hΔ hΔm χ₁ U' hχ₁ hU' hun'
    (recRes.1, recRes.2 + 1)
  else
    (χ, 0)
termination_by U.card

private theorem extendMatching_spec_aux [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (extStep : BipExtStep V E)
    (hbip : G.toSimpleGraph.IsBipartite) (h2 : 2 ≤ Δ) (hΔ : G.maxDeg ≤ Δ)
    (hΔm : Δ ≤ G.edges.card) :
    ∀ (n : ℕ) (χ : E → Option ℕ) (U : Finset E)
      (hχ : G.IsPartialColoring Δ χ) (hU : G.IsMatching U) (hun : ∀ e ∈ U, χ e = none),
      U.card ≤ n →
      let out := extendMatching G Δ extStep hbip h2 hΔ hΔm χ U hχ hU hun
      G.IsPartialColoring Δ out.1 ∧
      G.ExtendsTo Δ χ out.1 U ∧
      (0 < out.2 → (20 * Δ) ^ (out.2 - 1) ≤ (20 * Δ - 1) ^ (out.2 - 1) * U.card)
  | 0, χ, U, hχ, hU, hun, hle => by
    have h0 : ¬ (0 < U.card) := by omega
    unfold extendMatching
    simp only [h0, ↓reduceDIte]
    have hUempty : U = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨hχ, ⟨hχ, fun e he => by simp [hUempty] at he, fun _ _ h => h⟩, fun h => by omega⟩
  | n + 1, χ, U, hχ, hU, hun, hle => by
    unfold extendMatching
    by_cases hpos : 0 < U.card
    · simp only [hpos, ↓reduceDIte]
      set res := extStep.step G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      set χ₁ := res.1
      set S := res.2
      set U' := U.filter fun e => χ₁ e = none
      have hχ₁ := extStep.isPartial G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hext₁ := extStep.extends_to G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hSsub : S ⊆ U := extStep.subset_U G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hSprog : U.card ≤ 20 * Δ * S.card := extStep.progress G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hSpos : 1 ≤ S.card := extStep.card_pos G Δ χ U hbip h2 hΔ hΔm hχ hU hun hpos
      have hU'_sub_sdiff : U' ⊆ U \ S := by
        intro e he
        have hf := Finset.mem_filter.mp he
        exact Finset.mem_sdiff.mpr ⟨hf.1, fun hS => hext₁.2.1 e hS hf.2⟩
      have hU'_add_S : U'.card + S.card ≤ U.card := by
        have hsdiff : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSsub
        have hle' := Finset.card_le_card hU'_sub_sdiff
        omega
      have hU'_lt : U'.card < U.card := by omega
      have hshrink : 20 * Δ * U'.card ≤ (20 * Δ - 1) * U.card := by
        have h1 : 20 * Δ * U'.card + 20 * Δ * S.card ≤ 20 * Δ * U.card := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hU'_add_S
        have h2' : (20 * Δ - 1) * U.card + U.card = 20 * Δ * U.card := by
          have : 20 * Δ = (20 * Δ - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      have hU' : G.IsMatching U' := hU.subset (Finset.filter_subset (fun e => χ₁ e = none) U)
      have hun' : ∀ e ∈ U', χ₁ e = none := fun e he => (Finset.mem_filter.mp he).2
      have ih := extendMatching_spec_aux G Δ extStep hbip h2 hΔ hΔm n χ₁ U' hχ₁ hU' hun' (by omega)
      set recOut := extendMatching G Δ extStep hbip h2 hΔ hΔm χ₁ U' hχ₁ hU' hun'
      refine ⟨ih.1, ?_, ?_⟩
      · refine ⟨ih.1, ?_, fun e he hne => ih.2.1.2.2 e he (hext₁.2.2 e he hne)⟩
        intro e heU
        by_cases h1e : χ₁ e = none
        · exact ih.2.1.2.1 e (Finset.mem_filter.mpr ⟨heU, h1e⟩)
        · exact ih.2.1.2.2 e (hU.1 heU) h1e
      · intro _
        rw [Nat.add_sub_cancel]
        by_cases hc : recOut.2 = 0
        · rw [hc, pow_zero, pow_zero, one_mul]; exact hpos
        · have hih_c := ih.2.2 (by omega)
          have hpow1 : (20 * Δ) ^ recOut.2 = (20 * Δ) ^ (recOut.2 - 1) * (20 * Δ) := by
            have : recOut.2 = (recOut.2 - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          have hpow2 : (20 * Δ - 1) ^ recOut.2 = (20 * Δ - 1) ^ (recOut.2 - 1) * (20 * Δ - 1) := by
            have : recOut.2 = (recOut.2 - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          calc (20 * Δ) ^ recOut.2
              = (20 * Δ) ^ (recOut.2 - 1) * (20 * Δ) := hpow1
            _ ≤ ((20 * Δ - 1) ^ (recOut.2 - 1) * U'.card) * (20 * Δ) :=
                Nat.mul_le_mul_right (20 * Δ) hih_c
            _ = (20 * Δ - 1) ^ (recOut.2 - 1) * (20 * Δ * U'.card) := by ring
            _ ≤ (20 * Δ - 1) ^ (recOut.2 - 1) * ((20 * Δ - 1) * U.card) :=
                Nat.mul_le_mul_left _ hshrink
            _ = (20 * Δ - 1) ^ recOut.2 * U.card := by rw [hpow2]; ring
    · simp only [hpos, ↓reduceDIte]
      have hUempty : U = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨hχ, ⟨hχ, fun e he => by simp [hUempty] at he, fun _ _ h => h⟩, fun h => by omega⟩

/-- **Correctness and `O(Δ · log n)` invocation bound for `extendMatching`** (Theorem 3.1):
repeatedly applying Lemma 3.2 colors all edges of a matching `U` in at most
`20 * Δ * (Nat.log 2 (max |V| 1) + 1)` invocations. -/
theorem extendMatching_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (extStep : BipExtStep V E)
    (hbip : G.toSimpleGraph.IsBipartite) (h2 : 2 ≤ Δ) (hΔ : G.maxDeg ≤ Δ)
    (hΔm : Δ ≤ G.edges.card)
    (χ : E → Option ℕ) (U : Finset E)
    (hχ : G.IsPartialColoring Δ χ) (hU : G.IsMatching U) (hun : ∀ e ∈ U, χ e = none) :
    let out := extendMatching G Δ extStep hbip h2 hΔ hΔm χ U hχ hU hun
    G.IsPartialColoring Δ out.1 ∧
    G.ExtendsTo Δ χ out.1 U ∧
    out.2 ≤ 20 * Δ * (Nat.log 2 (max U.card 1) + 1) ∧
    out.2 ≤ 20 * Δ * (Nat.log 2 (max (Fintype.card V) 1) + 1) := by
  have haux := extendMatching_spec_aux G Δ extStep hbip h2 hΔ hΔm U.card χ U hχ hU hun le_rfl
  set out := extendMatching G Δ extStep hbip h2 hΔ hΔm χ U hχ hU hun
  have hcalls_U : out.2 ≤ 20 * Δ * (Nat.log 2 (max U.card 1) + 1) := by
    by_contra hgt
    push Not at hgt
    set N := 20 * Δ
    set L := Nat.log 2 (max U.card 1) + 1
    have hN2 : 2 ≤ N := by omega
    have hpos : 0 < out.2 := by omega
    have hgeom := haux.2.2 hpos
    have hmono : N ^ (N * L) ≤ (N - 1) ^ (N * L) * U.card := by
      have hdiff : N * L + (out.2 - 1 - N * L) = out.2 - 1 := by omega
      have hpow_le : (N - 1) ^ (out.2 - 1 - N * L) ≤ N ^ (out.2 - 1 - N * L) :=
        Nat.pow_le_pow_left (by omega) _
      have h1 : N ^ (N * L) * N ^ (out.2 - 1 - N * L) ≤
          ((N - 1) ^ (N * L) * (N - 1) ^ (out.2 - 1 - N * L)) * U.card := by
        rw [← pow_add, ← pow_add, hdiff]; exact hgeom
      have h2' : ((N - 1) ^ (N * L) * (N - 1) ^ (out.2 - 1 - N * L)) * U.card ≤
          ((N - 1) ^ (N * L) * U.card) * N ^ (out.2 - 1 - N * L) := by
        calc ((N - 1) ^ (N * L) * (N - 1) ^ (out.2 - 1 - N * L)) * U.card
            = ((N - 1) ^ (N * L) * U.card) * (N - 1) ^ (out.2 - 1 - N * L) := by ring
          _ ≤ ((N - 1) ^ (N * L) * U.card) * N ^ (out.2 - 1 - N * L) :=
              Nat.mul_le_mul_left _ hpow_le
      exact Nat.le_of_mul_le_mul_right (le_trans h1 h2') (pow_pos (by omega : 0 < N) _)
    have h2L : 2 ^ L * (N - 1) ^ (N * L) ≤ N ^ (N * L) := by
      rw [pow_mul (N - 1) N L, pow_mul N N L, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow hN2) L
    have hUlt : U.card < 2 ^ L :=
      lt_of_le_of_lt (le_max_left _ _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max U.card 1))
    have hstrict : (N - 1) ^ (N * L) * U.card < (N - 1) ^ (N * L) * 2 ^ L :=
      Nat.mul_lt_mul_of_pos_left hUlt (pow_pos (by omega : 0 < N - 1) _)
    rw [Nat.mul_comm] at h2L
    omega
  have hcalls_V : out.2 ≤ 20 * Δ * (Nat.log 2 (max (Fintype.card V) 1) + 1) := by
    have hUV : max U.card 1 ≤ max (Fintype.card V) 1 := by
      have h2U := hU.two_mul_card_le; omega
    have hlog : Nat.log 2 (max U.card 1) ≤ Nat.log 2 (max (Fintype.card V) 1) :=
      Nat.log_mono_right hUV
    exact le_trans hcalls_U (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1))
  exact ⟨haux.1, haux.2.1, hcalls_U, hcalls_V⟩

end Bipartite

end Vizing
