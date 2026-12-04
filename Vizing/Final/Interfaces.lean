module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Vizing.Coloring.Graph
public import Vizing.Coloring.Basic
public import Vizing.Coloring.UComponent
public import Vizing.Coloring.VizingChain
public import Vizing.Bipartite.Basic

/-!
# Subroutine interfaces for Section 10 (the final algorithm)

This file defines the mathematical interfaces of the subroutines called by the Section 10
algorithms (`Extend-To`, `Euler-Color`, `Wrap-Up`) of S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3),
together with shared ceiling-division and graph helpers:

* `ceilDiv`: exact natural-number ceiling division `⌈a / b⌉` (`(a + b - 1) / b`), with basic
  identities (`ceilDiv_ceilDiv`, `le_mul_ceilDiv`, `mul_ceilDiv_lt_add`).
* `IsUFanOnly`: predicate asserting that every element of a `Finset (UComponent V E)` is a u-fan
  (no u-edges), with the edge-disjointness bound `2 * U.card ≤ G.edges.card`.
* `ConstructUFansAlgo`: parameter structure for `Construct-U-Fans` (Lemma 6.2, Section 7),
  operating with `G.maxDeg + 1` colors and returning `(χ', U_fans, steps)` with deterministic cost
  `O(m + Δ λ + 1)` and either at least `⌈λ / 18⌉` newly colored edges or a separable collection of
  at least `⌈λ / 18⌉` u-fans.
* `PrimeUFansCounting` and `ColorUFansAlgo`: parameter structures for `Color-U-Fans` (Lemmas 6.3
  and 10.1, Section 8), stated in terms of what Lemmas 6.3 and 10.1 use — the fraction of u-fans
  of `U` colored (`1 / colorDenom`), the per-iteration success fraction (at least `1/4`), the
  steps per iteration (`O(m / |U|)`), and a deterministic linear bound on the total successes the
  run needs (`succBound G |U| ≤ constSucc * |U|`), with no hardcoded internal constants.
* `EulerPartitionAlgo`: parameter structure for the Euler partition (Section 10, Lemma 10.4),
  splitting `H` into two edge-disjoint subgraphs with maximum degree at most `⌊Δ(H)/2⌋ + 1` in
  `O(m(H) + 1)` deterministic steps.
* For Lemma 4.2 (`Vizing-Fan` + `Vizing`), Section 10 plugs in `EdgeGraph.vizingFan`,
  `EdgeGraph.vizing`, `vizingFan_spec`, and `lemma_4_2` from `Vizing/Coloring/` directly; this
  file provides the single-edge extension wrapper `vizingExtendEdge` with its `O(m)` step bound.
-/

@[expose] public section

namespace Vizing

/-! ### Ceiling division on `ℕ` -/

/-- Exact natural-number ceiling division `⌈a / b⌉`, equal to `0` when `a = 0` or `b = 0`. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

@[simp]
theorem ceilDiv_zero_left (b : ℕ) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  cases b with
  | zero => simp
  | succ k =>
    have h : 0 + (k + 1) - 1 = k := by omega
    rw [h]
    exact Nat.div_eq_of_lt (by omega)

@[simp]
theorem ceilDiv_zero_right (a : ℕ) : ceilDiv a 0 = 0 := by
  simp [ceilDiv]

theorem ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  simp [ceilDiv]

theorem ceilDiv_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ ceilDiv a b := by
  unfold ceilDiv
  exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by omega)

theorem ceilDiv_mono_left {a₁ a₂ b : ℕ} (h : a₁ ≤ a₂) : ceilDiv a₁ b ≤ ceilDiv a₂ b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

theorem le_mul_ceilDiv {a b : ℕ} (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ (by omega)
  omega

theorem ceilDiv_le_iff {a b k : ℕ} (hb : 1 ≤ b) : ceilDiv a b ≤ k ↔ a ≤ b * k := by
  unfold ceilDiv
  constructor
  · intro hk
    have := le_mul_ceilDiv (a := a) hb
    unfold ceilDiv at this
    exact le_trans this (Nat.mul_le_mul_left b hk)
  · intro hle
    have hlt : a + b - 1 < b * (k + 1) := by
      have : b * (k + 1) = b * k + b := Nat.mul_succ b k
      omega
    have hdiv := Nat.div_lt_of_lt_mul hlt
    omega

theorem ceilDiv_antitone_right {a b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (h : b₁ ≤ b₂) :
    ceilDiv a b₂ ≤ ceilDiv a b₁ := by
  have hb₂ : 1 ≤ b₂ := le_trans hb₁ h
  rw [ceilDiv_le_iff hb₂]
  exact le_trans (le_mul_ceilDiv hb₁) (Nat.mul_le_mul_right _ h)

theorem mul_ceilDiv_lt_add {a b : ℕ} (hb : 1 ≤ b) : b * ceilDiv a b < a + b := by
  unfold ceilDiv
  have h := Nat.mul_div_le (a + b - 1) b
  omega

theorem mul_ceilDiv_le_add {a b : ℕ} : b * ceilDiv a b ≤ a + b - 1 := by
  unfold ceilDiv
  exact Nat.mul_div_le (a + b - 1) b

theorem ceilDiv_le_div_add_one (a b : ℕ) : ceilDiv a b ≤ a / b + 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ceilDiv]
  · rw [ceilDiv_le_iff hb]
    have hmod := Nat.div_add_mod a b
    have hlt : a % b < b := Nat.mod_lt a hb
    have hmul : b * (a / b + 1) = b * (a / b) + b := Nat.mul_succ b (a / b)
    omega

theorem div_le_ceilDiv (a b : ℕ) : a / b ≤ ceilDiv a b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ceilDiv]
  · unfold ceilDiv
    exact Nat.div_le_div_right (by omega)

/-- Iterated ceiling division identity: `⌈⌈a / b⌉ / c⌉ = ⌈a / (b · c)⌉` for `b, c ≥ 1`. -/
theorem ceilDiv_ceilDiv (a : ℕ) {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ceilDiv (ceilDiv a b) c = ceilDiv a (b * c) := by
  have hbc : 1 ≤ b * c := Nat.mul_pos hb hc
  apply Nat.le_antisymm
  · rw [ceilDiv_le_iff hc, ceilDiv_le_iff hb]
    have h1 := le_mul_ceilDiv (a := a) hbc
    calc a ≤ b * c * ceilDiv a (b * c) := h1
      _ = b * (c * ceilDiv a (b * c)) := Nat.mul_assoc b c _
  · rw [ceilDiv_le_iff hbc]
    have h1 := le_mul_ceilDiv (a := a) hb
    have h2 := le_mul_ceilDiv (a := ceilDiv a b) hc
    calc a ≤ b * ceilDiv a b := h1
      _ ≤ b * (c * ceilDiv (ceilDiv a b) c) := Nat.mul_le_mul_left b h2
      _ = b * c * ceilDiv (ceilDiv a b) c := (Nat.mul_assoc b c _).symm

/-- `⌈a / b⌉ ≤ 2 * (a / b)` whenever `b ≤ a` and `b ≥ 1`. -/
theorem ceilDiv_le_two_mul_div {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ceilDiv a b ≤ 2 * (a / b) := by
  have h1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have h2 := ceilDiv_le_div_add_one a b
  omega

/-- For `a ≥ 1, b ≥ 1`, `a + b ≤ 2 * b * ceilDiv a b`. -/
theorem add_le_two_mul_mul_ceilDiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a + b ≤ 2 * b * ceilDiv a b := by
  have h1 : a ≤ b * ceilDiv a b := le_mul_ceilDiv hb
  have h2 : 1 ≤ ceilDiv a b := ceilDiv_pos ha hb
  have h3 : b ≤ b * ceilDiv a b := by simpa using Nat.mul_le_mul_left b h2
  have h4 : 2 * b * ceilDiv a b = b * ceilDiv a b + b * ceilDiv a b := by
    rw [Nat.two_mul, Nat.add_mul]
  omega

/-! ### Graph helpers -/

namespace EdgeGraph

variable {V E : Type*}

/-- Every vertex degree is at most the number of edges of `G`. -/
theorem deg_le_card_edges [DecidableEq V] (G : EdgeGraph V E) (u : V) :
    G.deg u ≤ G.edges.card := by
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The number of uncolored edges is at most the total number of edges. -/
theorem card_uncolored_le_card_edges (G : EdgeGraph V E) (χ : E → Option ℕ) :
    (G.uncolored χ).card ≤ G.edges.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- In a simple graph on `V`, every vertex has degree at most `|V| - 1`, so `Δ + 1 ≤ |V|`
whenever `G` has at least one edge (or `V` is nonempty). -/
theorem deg_lt_card_univ [Fintype V] [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    (u : V) : G.deg u < Fintype.card V ∨ Fintype.card V = 0 := by
  by_cases hV : Fintype.card V = 0
  · exact Or.inr hV
  · left
    have hcard : (G.incident u).card ≤ (Finset.univ.erase u).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => if hu : u ∈ G.ends e then G.otherEnd hu else u) ?_ ?_
      · intro e he
        rw [Finset.mem_coe, mem_incident] at he
        simp only [he.2, ↓reduceDIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact G.otherEnd_ne he.1 he.2
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_coe, mem_incident] at he₁ he₂
        simp only [he₁.2, he₂.2, ↓reduceDIte] at heq
        have hs₁ := G.otherEnd_spec he₁.2
        have hs₂ := G.otherEnd_spec he₂.2
        rw [heq] at hs₁
        exact hsimp e₁ he₁.1 e₂ he₂.1 (hs₁.symm.trans hs₂)
    have herase : (Finset.univ.erase u).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    unfold deg
    omega

/-- In a simple graph with `1 ≤ Δ` (or nonempty `V`), `Δ + 1 ≤ |V|`. -/
theorem maxDeg_add_one_le_card [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    (hsimp : G.IsSimple) (hpos : 1 ≤ G.maxDeg) : G.maxDeg + 1 ≤ Fintype.card V := by
  have hne : Nonempty V := by
    by_contra hempty
    have h0 : G.maxDeg = 0 := by
      unfold maxDeg
      have : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty)
      rw [this]; simp
    omega
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hlt : G.maxDeg < Fintype.card V := by
    unfold maxDeg
    refine (Finset.sup_lt_iff hcard_pos).mpr fun u _ => ?_
    rcases G.deg_lt_card_univ hsimp u with h | h
    · exact h
    · omega
  omega

/-- In a simple graph on `V`, `m ≤ |V| * |V|`. -/
theorem card_edges_le_card_sq [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    (hsimp : G.IsSimple) : G.edges.card ≤ Fintype.card V * Fintype.card V := by
  by_cases hne : G.edges.Nonempty
  · have hpair : G.edges.card ≤ (Finset.univ : Finset (V × V)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (G.ends e).out) ?_ ?_
      · intro e _
        exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_coe] at he₁ he₂
        have h1 : s((G.ends e₁).out.1, (G.ends e₁).out.2) = G.ends e₁ := Quot.out_eq (G.ends e₁)
        have h2 : s((G.ends e₂).out.1, (G.ends e₂).out.2) = G.ends e₂ := Quot.out_eq (G.ends e₂)
        change (G.ends e₁).out = (G.ends e₂).out at heq
        rw [heq] at h1
        exact hsimp e₁ he₁ e₂ he₂ (h1.symm.trans h2)
    simpa [Finset.card_univ, Fintype.card_prod] using hpair
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- If a graph has at least one edge, its maximum degree is at least `1`. -/
theorem one_le_maxDeg_of_nonempty [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    (hne : G.edges.Nonempty) : 1 ≤ G.maxDeg := by
  obtain ⟨e, he⟩ := hne
  let u := (G.ends e).out.1
  let v := (G.ends e).out.2
  have huv : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
  have hinc : e ∈ G.incident u := mem_incident.mpr ⟨he, by rw [huv]; exact Sym2.mem_mk_left u v⟩
  have hdeg : 1 ≤ G.deg u := Finset.card_pos.mpr ⟨e, hinc⟩
  exact le_trans hdeg (G.deg_le_maxDeg u)

/-- If a graph has no edges, its maximum degree is `0`. -/
theorem maxDeg_eq_zero_of_edges_empty [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    (hemp : G.edges = ∅) : G.maxDeg = 0 := by
  have hle : G.maxDeg ≤ G.edges.card := G.maxDeg_le_card_edges
  rw [hemp, Finset.card_empty] at hle
  omega

/-- Splitting `H.edges` into `E₁ ⊔ E₂` satisfies `H.maxDeg ≤ H₁.maxDeg + H₂.maxDeg`. -/
theorem maxDeg_le_add_of_partition [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {E₁ E₂ : Finset E} (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges) :
    H.maxDeg ≤ (H.restrict E₁ h₁).maxDeg + (H.restrict E₂ h₂).maxDeg := by
  unfold maxDeg
  refine Finset.sup_le fun v _ => ?_
  have hinc : H.incident v = (H.restrict E₁ h₁).incident v ∪ (H.restrict E₂ h₂).incident v := by
    ext e
    simp only [mem_incident, restrict, Finset.mem_union]
    rw [← hunion, Finset.mem_union]
    tauto
  have hdisj_inc : Disjoint ((H.restrict E₁ h₁).incident v) ((H.restrict E₂ h₂).incident v) := by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    rw [mem_incident] at he₁ he₂
    exact Finset.disjoint_left.mp hdisj he₁.1 he₂.1
  have hdeg : H.deg v = (H.restrict E₁ h₁).deg v + (H.restrict E₂ h₂).deg v := by
    unfold deg
    rw [hinc, Finset.card_union_of_disjoint hdisj_inc]
  rw [hdeg]
  exact Nat.add_le_add ((H.restrict E₁ h₁).deg_le_maxDeg v) ((H.restrict E₂ h₂).deg_le_maxDeg v)

/-- If a graph on `V` has `|V| ≤ 1`, then it has no edges (`m = 0`). -/
theorem card_edges_eq_zero_of_card_le_one [Fintype V] [DecidableEq V] {G : EdgeGraph V E}
    (hcard : Fintype.card V ≤ 1) : G.edges.card = 0 := by
  by_contra hne
  have hne' : G.edges.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨e, he⟩ := hne'
  let u := (G.ends e).out.1
  let v := (G.ends e).out.2
  have huv : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
  have hne_uv : u ≠ v := G.ne_of_ends_eq he huv
  have h2 : 2 ≤ Fintype.card V := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne_uv, Finset.card_univ] at hc
    exact hc
  omega

end EdgeGraph

/-! ### U-fan-only collections -/

/-- A collection `U` of u-components consists solely of u-fans (no u-edges). -/
def IsUFanOnly {V E : Type*} (U : Finset (UComponent V E)) : Prop :=
  ∀ g ∈ U, ∃ f : UFan V E, g = UComponent.fan f

/-- Extract the underlying `UFan`s from a collection `U : Finset (UComponent V E)`. -/
def extractUFans {V E : Type*} [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) :
    Finset (UFan V E) :=
  U.biUnion fun g => match g with | .fan f => {f} | .edge _ => ∅

theorem mem_extractUFans {V E : Type*} [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {f : UFan V E} :
    f ∈ extractUFans U ↔ UComponent.fan f ∈ U := by
  simp only [extractUFans, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hg, hfg⟩
    cases g with
    | fan f' =>
      simp only [Finset.mem_singleton] at hfg
      rwa [hfg]
    | edge _ => simp at hfg
  · intro hf
    exact ⟨.fan f, hf, Finset.mem_singleton_self f⟩

theorem card_extractUFans_of_isUFanOnly {V E : Type*} [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} (hfans : IsUFanOnly U) :
    (extractUFans U).card = U.card := by
  symm
  refine Finset.card_bij
    (fun g hg => (hfans g hg).choose) ?_ ?_ ?_
  · intro g hg
    have heq : g = .fan (hfans g hg).choose := (hfans g hg).choose_spec
    exact mem_extractUFans.mpr (heq ▸ hg)
  · intro g₁ hg₁ g₂ hg₂ heq
    have h1 : g₁ = .fan (hfans g₁ hg₁).choose := (hfans g₁ hg₁).choose_spec
    have h2 : g₂ = .fan (hfans g₂ hg₂).choose := (hfans g₂ hg₂).choose_spec
    rw [h1, h2, heq]
  · intro f hf
    have hg : UComponent.fan f ∈ U := mem_extractUFans.mp hf
    refine ⟨.fan f, hg, ?_⟩
    have hch : UComponent.fan f = UComponent.fan (hfans (.fan f) hg).choose :=
      (hfans (.fan f) hg).choose_spec
    exact (UComponent.fan.inj hch).symm

/-- Every separable collection of u-fans uses `2 * |U|` distinct uncolored edges of `G`, so
`2 * |U| ≤ m`. -/
theorem two_mul_card_le_card_edges_of_separable_fans {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hsep : G.IsSeparable κ χ U) (hfans : IsUFanOnly U) :
    2 * U.card ≤ G.edges.card := by
  have hsub : U.biUnion UComponent.edges ⊆ G.edges := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨g, hgU, heg⟩ := he
    obtain ⟨f, rfl⟩ := hfans g hgU
    have hf : G.IsUFan κ χ f := hsep.1 (.fan f) hgU
    simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
    rcases heg with rfl | rfl
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.1
  have hdisj : Set.PairwiseDisjoint (U : Set (UComponent V E)) UComponent.edges :=
    fun g₁ hg₁ g₂ hg₂ hne => hsep.2.1 g₁ hg₁ g₂ hg₂ hne
  have hbi : (U.biUnion UComponent.edges).card = ∑ g ∈ U, g.edges.card :=
    Finset.card_biUnion hdisj
  have htwo : ∀ g ∈ U, g.edges.card = 2 := by
    intro g hgU
    obtain ⟨f, rfl⟩ := hfans g hgU
    have hf : G.IsUFan κ χ f := hsep.1 (.fan f) hgU
    have hne_e : f.edge₁ ≠ f.edge₂ := by
      intro heq
      have h1 := hf.2.2.2.2.2.1
      have h2 := hf.2.2.2.2.2.2.2.2.1
      rw [heq] at h1
      have hpair := h1.symm.trans h2
      have hleaf := Sym2.congr_right.mp hpair
      exact hf.2.2.1 hleaf
    simp [UComponent.edges, UFan.edges, Finset.card_pair hne_e]
  have hsum : ∑ g ∈ U, g.edges.card = 2 * U.card := by
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  calc 2 * U.card = (U.biUnion UComponent.edges).card := by rw [hbi, hsum]
    _ ≤ G.edges.card := Finset.card_le_card hsub

/-- Extending `χ` to a subset `C ⊆ G.uncolored χ` reduces the uncolored edge count by at least
`C.card`. -/
theorem card_uncolored_add_le_of_extendsTo {V E : Type*} [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ χ' : E → Option ℕ} {C : Finset E}
    (hC : C ⊆ G.uncolored χ) (hext : G.ExtendsTo κ χ χ' C) :
    (G.uncolored χ').card + C.card ≤ (G.uncolored χ).card := by
  have h1 := Finset.card_le_card hext.uncolored_subset
  rw [Finset.card_sdiff_of_subset hC] at h1
  have h2 := Finset.card_le_card hC
  omega

/-- Every nonempty separable collection of u-fans implies `Δ ≥ 2`. -/
theorem two_le_maxDeg_of_separable_fans_nonempty {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hsep : G.IsSeparable κ χ U) (hfans : IsUFanOnly U) (hne : U.Nonempty) :
    2 ≤ G.maxDeg := by
  obtain ⟨g, hgU⟩ := hne
  obtain ⟨f, rfl⟩ := hfans g hgU
  have hf : G.IsUFan κ χ f := hsep.1 (.fan f) hgU
  have hne_e : f.edge₁ ≠ f.edge₂ := by
    intro heq
    have h1 := hf.2.2.2.2.2.1
    have h2 := hf.2.2.2.2.2.2.2.2.1
    rw [heq] at h1
    exact hf.2.2.1 (Sym2.congr_right.mp (h1.symm.trans h2))
  have hinc₁ : f.edge₁ ∈ G.incident f.center :=
    EdgeGraph.mem_incident.mpr ⟨hf.2.2.2.2.1, by rw [hf.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _⟩
  have hinc₂ : f.edge₂ ∈ G.incident f.center :=
    EdgeGraph.mem_incident.mpr ⟨hf.2.2.2.2.2.2.2.1,
      by rw [hf.2.2.2.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _⟩
  have hsub : ({f.edge₁, f.edge₂} : Finset E) ⊆ G.incident f.center := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hdeg : 2 ≤ G.deg f.center := by
    unfold EdgeGraph.deg
    calc 2 = ({f.edge₁, f.edge₂} : Finset E).card := (Finset.card_pair hne_e).symm
      _ ≤ (G.incident f.center).card := Finset.card_le_card hsub
  exact le_trans hdeg (G.deg_le_maxDeg f.center)

/-! ### Interface 1: `Construct-U-Fans` (Lemma 6.2, Section 7) -/

/-- **Subroutine interface for `Construct-U-Fans` (Lemma 6.2, Section 7).**

Given a simple graph `G` and a partial `(G.maxDeg + 1)`-edge coloring `χ` with
`λ = |G.uncolored χ|` uncolored edges, `run G χ` deterministically returns `(χ', U_fans, steps)`
such that:
1. `χ'` is a proper partial `(G.maxDeg + 1)`-edge coloring with `|G.uncolored χ'| ≤ λ`;
2. `U_fans` is a separable collection of u-fans w.r.t. `χ'`;
3. Either at least `⌈λ / 18⌉` net edges are colored (`λ - |G.uncolored χ'| ≥ ⌈λ / 18⌉`),
   or `|U_fans| ≥ ⌈λ / 18⌉`;
4. `steps ≤ constCuf * (m + G.maxDeg * λ + 1)`. -/
structure ConstructUFansAlgo (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
  constCuf : ℕ
  constCuf_pos : 1 ≤ constCuf
  run : EdgeGraph V E → (E → Option ℕ) → (E → Option ℕ) × Finset (UComponent V E) × ℕ
  spec :
    ∀ (G : EdgeGraph V E) (χ : E → Option ℕ),
      G.IsSimple →
      G.IsPartialColoring (G.maxDeg + 1) χ →
      let res := run G χ
      let χ' := res.1
      let U := res.2.1
      let steps := res.2.2
      let lam := (G.uncolored χ).card
      let lam' := (G.uncolored χ').card
      G.IsPartialColoring (G.maxDeg + 1) χ' ∧
      lam' ≤ lam ∧
      G.IsSeparable (G.maxDeg + 1) χ' U ∧
      IsUFanOnly U ∧
      (ceilDiv lam 18 ≤ lam - lam' ∨ ceilDiv lam 18 ≤ U.card) ∧
      steps ≤ constCuf * (G.edges.card + G.maxDeg * lam + 1)

/-! ### Interface 2: `Color-U-Fans` (Lemmas 6.3 and 10.1, Section 8) -/

/-- **Counting form of one `Prime-U-Fans` iteration (Lemmas 8.5 and 8.7, Section 8).**

Records what Lemma 10.1 uses from `Prime-U-Fans`: from any active state `s`, the available u-fan
set is nonempty, at least a quarter of the choices succeed (Lemma 8.5: `4 * |good| ≥ |avail|`),
and each iteration's step count is at most `constIter * (m / λ_fans)` (Lemma 8.7, written
integrally without division rounding as `λ_fans * iterSteps ≤ constIter * m`). -/
structure PrimeUFansCounting (V E : Type*) [DecidableEq V] [DecidableEq E]
    (constIter : ℕ) (m lamFans : ℕ) where
  State : Type
  avail : State → Finset (UFan V E)
  good : State → Finset (UFan V E)
  iterSteps : State → UFan V E → ℕ
  avail_nonempty : ∀ s, (avail s).Nonempty
  good_subset : ∀ s, good s ⊆ avail s
  lemma_8_5 : ∀ s, (avail s).card ≤ 4 * (good s).card
  lemma_8_7 : ∀ s f, f ∈ avail s → lamFans * iterSteps s f ≤ constIter * m

/-- **Subroutine interface for `Color-U-Fans` (Lemmas 6.3 and 10.1, Section 8).**

Parameterized by a type `Choice` of random-choice traces and by the algorithm's own constants
(`colorDenom`, `constAct`, `constIter`, `constSucc`), with no hardcoded internal regime constants.
Given a simple graph `G`, a partial `(G.maxDeg + 1)`-edge coloring `χ`, a nonempty separable
collection `U` of `λ_fans = |U| ≥ 1` u-fans, and a trace `ρ : Choice`, `run G χ U ρ` returns
`(χ', primeIters, steps)` where:
1. `χ'` extends `χ` (`G.ExtendsTo (G.maxDeg + 1) χ χ' C`) to a subset `C ⊆ G.uncolored χ` of at
   least `⌈λ_fans / colorDenom⌉` newly colored edges (`Ω(|U|)` edges colored, Lemma 6.3,
   `alg.tex:25-27`, `logn.tex:30-31`);
2. `steps` satisfies the cost decomposition of Lemma 10.1 (`logn.tex:38-55`):
   `λ_fans * steps ≤ λ_fans * (constAct * m) + primeIters * (constIter * m)`,
   equivalent in `ℝ` to `steps ≤ constAct * m + primeIters * constIter * (m / λ_fans)`;
3. `succBound G λ_fans ≤ constSucc * λ_fans` is a deterministic upper bound on the number of
   successful `Prime-U-Fans` iterations needed by the run (feeding `Vizing.lemma_10_1_tail` in
   `Vizing/Prob/Binomial.lean`);
4. `primeCounting` witnesses the per-iteration success fraction (`≥ 1/4`, Lemma 8.5) and step
   bound (`O(m / λ_fans)`, Lemma 8.7). -/
structure ColorUFansAlgo (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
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
      G.IsSimple →
      G.IsPartialColoring (G.maxDeg + 1) χ →
      G.IsSeparable (G.maxDeg + 1) χ U →
      IsUFanOnly U →
      1 ≤ U.card →
      let res := run G χ U ρ
      let χ' := res.1
      let t := res.2.1
      let steps := res.2.2
      (∃ C ⊆ G.uncolored χ, G.ExtendsTo (G.maxDeg + 1) χ χ' C ∧
        ceilDiv U.card colorDenom ≤ C.card) ∧
      U.card * steps ≤ U.card * (constAct * G.edges.card) + t * (constIter * G.edges.card)
  primeCounting :
    ∀ (G : EdgeGraph V E) (χ : E → Option ℕ) (U : Finset (UComponent V E)),
      G.IsSimple →
      G.IsPartialColoring (G.maxDeg + 1) χ →
      G.IsSeparable (G.maxDeg + 1) χ U →
      IsUFanOnly U →
      1 ≤ U.card →
      Nonempty (PrimeUFansCounting V E constIter G.edges.card U.card)

/-! ### Interface 3: Euler partition (Section 10, Lemma 10.4) -/

/-- **Subroutine interface for the Euler partition (Section 10, Lemma 10.4).**

Departure from the paper: `logn.tex:118` and `alg.tex:46` claim `Δ(Gᵢ) ≤ ⌈Δ/2⌉`, which fails on
odd-edge even-degree graphs such as `K₃` (`Δ = 2, m = 3`). Standard Euler partition gives two
edge-disjoint subgraphs with `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` in `O(m + 1)` deterministic steps. See
`corrections/paper.md`, "The Euler partition, the degree bound". -/
structure EulerPartitionAlgo (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E] where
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
      (∀ (h₁ : E₁ ⊆ H.edges), (H.restrict E₁ h₁).maxDeg ≤ H.maxDeg / 2 + 1) ∧
      (∀ (h₂ : E₂ ⊆ H.edges), (H.restrict E₂ h₂).maxDeg ≤ H.maxDeg / 2 + 1) ∧
      steps ≤ constEuler * (H.edges.card + 1)

/-! ### Interface 4 (plugged in directly): Lemma 4.2 (`Vizing-Fan` + `Vizing`) -/

section VizingDirect

variable {V E : Type*} [DecidableEq V]

/-- Choose an arbitrary missing color at vertex `x` under a partial `κ`-coloring `χ`
(returning `1` as fallback if the palette were empty; when `deg(x) + 1 ≤ κ`, the palette is
nonempty by `card_uncoloredIncident_lt_card_miss`). -/
noncomputable def pickMissingColor (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (x : V) : ℕ :=
  if h : (G.miss κ χ x).Nonempty then h.choose else 1

theorem pickMissingColor_mem {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {x : V} (hκ : G.deg x + 1 ≤ κ) :
    pickMissingColor G κ χ x ∈ G.miss κ χ x := by
  have hne : (G.miss κ χ x).Nonempty := by
    have hc := EdgeGraph.card_uncoloredIncident_lt_card_miss hχ hκ
    exact Finset.card_pos.mp (by omega)
  simp only [pickMissingColor, hne, ↓reduceDIte]
  exact hne.choose_spec

/-- Extend a partial `(G.maxDeg + 1)`-edge coloring `χ` of a simple graph `G` to one uncolored
edge `e` by running Algorithm 2 (`vizingFan`) followed by Algorithm 3 (`vizing`, Lemma 4.2).
Returns `(χ', steps)`. -/
noncomputable def vizingExtendEdge [Fintype V] [DecidableEq E] (G : EdgeGraph V E)
    (χ : E → Option ℕ) (e : E) : (E → Option ℕ) × ℕ :=
  if _ : e ∈ G.edges ∧ χ e = none then
    let u := (G.ends e).out.1
    let v := (G.ends e).out.2
    let clr := pickMissingColor G (G.maxDeg + 1) χ
    let fanRes := G.vizingFan (G.maxDeg + 1) χ clr u v e (clr u)
    let vizRes := G.vizing (G.maxDeg + 1) χ fanRes.1
    (vizRes.1, fanRes.2 + vizRes.2 + 1)
  else
    (χ, 1)

/-- **Direct `O(m)` single-edge extension from Lemma 4.2 (`Vizing/Coloring/VizingChain.lean`).**

Given a simple graph `G`, a proper partial `(G.maxDeg + 1)`-edge coloring `χ`, and an uncolored
edge `e ∈ G.uncolored χ`, `vizingExtendEdge` extends `χ` to `e` in at most
`4 * G.maxDeg + G.edges.card + 2 ≤ 5 * G.edges.card + 2` steps (using `|P| ≤ m` and `Δ ≤ m`).

Departure from the paper: The proof of Lemma 10.5 (`logn.tex:165`) bounds each of the `O(log n)`
final edge extensions by `O(n)` (`O(n log n)` total), which exceeds `O(m log n)` when `m ≪ n`;
using Lemma 4.2 directly gives `O(Δ + |P|) = O(m)` steps per edge. See `corrections/paper.md`,
"Lemma 10.5, the last edges". -/
theorem vizingExtendEdge_spec [Fintype V] [DecidableEq E] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    {e : E} (he : e ∈ G.uncolored χ) :
    let res := vizingExtendEdge G χ e
    G.ExtendsToEdge (G.maxDeg + 1) χ res.1 e ∧
    (G.uncolored res.1).card + 1 ≤ (G.uncolored χ).card ∧
    res.2 ≤ 4 * G.maxDeg + G.edges.card + 2 ∧
    res.2 ≤ 5 * G.edges.card + 2 := by
  have he_mem : e ∈ G.edges ∧ χ e = none := EdgeGraph.mem_uncolored.mp he
  have hclr : ∀ x, pickMissingColor G (G.maxDeg + 1) χ x ∈ G.miss (G.maxDeg + 1) χ x := fun x =>
    pickMissingColor_mem hχ (by have := G.deg_le_maxDeg x; omega)
  dsimp only [vizingExtendEdge]
  rw [dite_eq_left_of_eq_true (eq_true he_mem)]
  set u := (G.ends e).out.1
  set v := (G.ends e).out.2
  have huv : G.ends e = s(u, v) := (Quot.out_eq (G.ends e)).symm
  set clr := pickMissingColor G (G.maxDeg + 1) χ
  have hfan := G.vizingFan_spec hsimp hclr he_mem.1 huv he_mem.2 (hclr u)
  set fanRes := G.vizingFan (G.maxDeg + 1) χ clr u v e (clr u)
  have hF : G.IsVizingFan (G.maxDeg + 1) χ fanRes.1 := hfan.1
  have hfirst : fanRes.1.firstEdge hF.nonempty = e := (hfan.2.2.2.1 hF.nonempty).2
  have hv := G.lemma_4_2 hχ hF
  rw [hfirst] at hv
  set P := G.vizingPath (G.maxDeg + 1) χ fanRes.1
  have hP_le : P.length ≤ G.edges.card := by
    dsimp only [P, EdgeGraph.vizingPath]
    split_ifs with htriv
    · simp
    · have hspec := G.vizingPath_spec hχ hF htriv
      dsimp only [EdgeGraph.vizingPath] at hspec
      rw [ite_eq_right_iff.mpr fun h => absurd h htriv] at hspec
      exact hspec.1.1.1.length_le_card_edges
  have hcard : (G.uncolored (G.vizing (G.maxDeg + 1) χ fanRes.1).1).card + 1 ≤
      (G.uncolored χ).card := by
    have hsub : G.uncolored (G.vizing (G.maxDeg + 1) χ fanRes.1).1 ⊆ G.uncolored χ \ {e} :=
      hv.1.uncolored_subset
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),
      Finset.card_singleton] at hle
    have hpos : 1 ≤ (G.uncolored χ).card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  have hdeg_le : G.deg u ≤ G.maxDeg := G.deg_le_maxDeg u
  have hmax_le : G.maxDeg ≤ G.edges.card := G.maxDeg_le_card_edges
  have hfan_steps : fanRes.2 ≤ 3 * G.deg u := hfan.2.2.2.2.2
  have hv_steps : (G.vizing (G.maxDeg + 1) χ fanRes.1).2 ≤ G.maxDeg + P.length + 1 := hv.2
  refine ⟨hv.1, hcard, ?_, ?_⟩ <;> omega

end VizingDirect

end Vizing
