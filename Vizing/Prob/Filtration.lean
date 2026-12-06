module

public import WordRAM.CoinsFresh
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Prefix stopping-time filtrations on `coins`

This file constructs the σ-algebra and filtration of the random bits consumed by a sequence of
prefix-determined stages of a WordRAM run, and proves the conditional upper- and lower-tail
lemmas needed to reduce WordRAM programs to `Vizing.proposition_10_3_of_condTail`
(`Vizing/Prob/Domination.lean`) and `Vizing.binomial_domination_of_setIntegral` /
`Vizing.lemma_10_1_tail_of_setIntegral` (`Vizing/Prob/Binomial.lean`).

## Main definitions and results

* `PrefixPos pos`: `pos : (ℕ → Bool) → Option ℕ` is a prefix-determined stopping position.
* `stoppedAlgebra pos`: the sub-σ-algebra of sets measurable on `ℕ → Bool` whose membership is
  invariant under changing bits at indices `≥ q` whenever `pos ω = some q`.
* `stoppedFiltration pos hmono`: a `Filtration ℕ inferInstance` built from any monotone sequence
  of stopping positions `pos : ℕ → (ℕ → Bool) → Option ℕ`.
* `measurable_stoppedAlgebra_of_prefix` and `eq_of_measurable_stoppedAlgebra`: characterize
  measurability with respect to `stoppedAlgebra pos`.
* `coins_inter_le_of_prefix_pieces` / `coins_inter_ge_of_prefix_pieces`: combine per-cylinder
  upper or lower bounds on a `PrefixDetermined` partition into a global bound on `coins (A ∩ E)`.
* `coins_inter_le_of_prefix` / `coins_real_inter_le_of_prefix`: conditional upper-tail bound on
  every `stoppedAlgebra`-measurable set `A` from a fresh-bits tail bound on bits `≥ q`.
* `le_setIntegral_indicator_of_prefix`: conditional success-probability lower bound on every
  `stoppedAlgebra`-measurable set `A` from a fresh-bits success bound on bits `≥ q`.
-/

@[expose] public section

namespace Vizing

open WordRAM MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Prefix cylinders and `PrefixPos` -/

/-- Extend a finite prefix `b : Fin q → Bool` by `false` to an infinite bit stream. -/
def prefixExtend (q : ℕ) (b : Fin q → Bool) : ℕ → Bool :=
  fun i => if h : i < q then b ⟨i, h⟩ else false

/-- The prefix cylinder `{ω | ∀ i : Fin q, ω i = b i}`. -/
def prefixCyl (q : ℕ) (b : Fin q → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i : Fin q, ω i.1 = b i}

theorem prefixCyl_dependsOn (q : ℕ) (b : Fin q → Bool) :
    DependsOn (· ∈ prefixCyl q b) {i | i < q} := by
  intro ω₁ ω₂ heq
  apply propext
  constructor
  · intro h i; rw [← heq i.1 i.isLt, h i]
  · intro h i; rw [heq i.1 i.isLt, h i]

theorem prefixCyl_measurable (q : ℕ) (b : Fin q → Bool) :
    MeasurableSet (prefixCyl q b) :=
  measurableSet_of_dependsOn_finite (Set.finite_lt_nat q) (prefixCyl_dependsOn q b)

theorem prefixExtend_mem_prefixCyl (q : ℕ) (b : Fin q → Bool) :
    prefixExtend q b ∈ prefixCyl q b := by
  intro i
  simp [prefixExtend, i.isLt]

/-- A stopping bit-position `pos : (ℕ → Bool) → Option ℕ` is prefix-determined if `pos ω = some q`
depends only on the first `q` bits of `ω`. -/
def PrefixPos (pos : (ℕ → Bool) → Option ℕ) : Prop :=
  ∀ ⦃ω ω' q⦄, pos ω = some q → (∀ j < q, ω' j = ω j) → pos ω' = some q

theorem PrefixPos.const (q : ℕ) : PrefixPos (fun _ => some q) :=
  fun _ _ _ h _ => h

theorem PrefixPos.of_prefixDetermined {X : Type*} {τ : (ℕ → Bool) → Option (ℕ × X)}
    (hτ : PrefixDetermined τ) : PrefixPos (fun ω => (τ ω).map Prod.fst) := by
  intro ω ω' q hq heq
  cases h : τ ω with
  | none => simp [h] at hq
  | some qx =>
    simp only [h, Option.map_some, Option.some.injEq] at hq
    subst hq
    dsimp only
    rw [hτ h heq]
    rfl

/-! ### Stopped σ-algebra and filtration -/

/-- The stopped σ-algebra of a stopping position `pos : (ℕ → Bool) → Option ℕ`: sets measurable
in the product σ-algebra whose membership depends only on the first `q` bits whenever
`pos ω = some q`. -/
@[instance_reducible]
def stoppedAlgebra (pos : (ℕ → Bool) → Option ℕ) : MeasurableSpace (ℕ → Bool) where
  MeasurableSet' A :=
    MeasurableSet A ∧
    ∀ (ω ω' : ℕ → Bool) (q : ℕ), pos ω = some q → (∀ j < q, ω' j = ω j) → (ω ∈ A ↔ ω' ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ hA =>
    ⟨hA.1.compl, fun ω ω' q hq heq => not_congr (hA.2 ω ω' q hq heq)⟩
  measurableSet_iUnion := fun _ hf =>
    ⟨MeasurableSet.iUnion fun i => (hf i).1, fun ω ω' q hq heq => by
      simp only [Set.mem_iUnion]
      exact exists_congr fun i => (hf i).2 ω ω' q hq heq⟩

theorem stoppedAlgebra_le (pos : (ℕ → Bool) → Option ℕ) :
    stoppedAlgebra pos ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  fun _ hA => hA.1

theorem stoppedAlgebra_mono {pos₁ pos₂ : (ℕ → Bool) → Option ℕ}
    (h : ∀ ω q₂, pos₂ ω = some q₂ → ∃ q₁ ≤ q₂, pos₁ ω = some q₁) :
    stoppedAlgebra pos₁ ≤ stoppedAlgebra pos₂ := by
  intro A hA
  refine ⟨hA.1, fun ω ω' q₂ hq₂ heq => ?_⟩
  obtain ⟨q₁, hq₁₂, hq₁⟩ := h ω q₂ hq₂
  exact hA.2 ω ω' q₁ hq₁ fun j hj => heq j (lt_of_lt_of_le hj hq₁₂)

/-- Filtration generated by a monotone sequence of stopping positions `pos : ℕ → (ℕ → Bool) → Option ℕ`. -/
def stoppedFiltration (pos : ℕ → (ℕ → Bool) → Option ℕ)
    (hmono : ∀ i ω q₂, pos (i + 1) ω = some q₂ → ∃ q₁ ≤ q₂, pos i ω = some q₁) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq i := stoppedAlgebra (pos i)
  mono' := monotone_nat_of_le_succ fun i => stoppedAlgebra_mono (hmono i)
  le' i := stoppedAlgebra_le (pos i)

/-- A measurable function that is invariant under changing bits `≥ q` whenever `pos ω = some q` is
`stoppedAlgebra pos`-measurable. -/
theorem measurable_stoppedAlgebra_of_prefix {α : Type*} [MeasurableSpace α]
    {pos : (ℕ → Bool) → Option ℕ} {f : (ℕ → Bool) → α}
    (hf : Measurable f)
    (hpre : ∀ ⦃ω ω' q⦄, pos ω = some q → (∀ j < q, ω' j = ω j) → f ω = f ω') :
    Measurable[stoppedAlgebra pos] f := by
  intro s hs
  refine ⟨hf hs, fun ω ω' q hq heq => ?_⟩
  simp only [Set.mem_preimage, hpre hq heq]

/-- Conversely, a `stoppedAlgebra pos`-measurable function into a space with measurable singletons
depends only on the first `q` bits whenever `pos ω = some q`. -/
theorem eq_of_measurable_stoppedAlgebra {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {pos : (ℕ → Bool) → Option ℕ} {f : (ℕ → Bool) → α}
    (hf : Measurable[stoppedAlgebra pos] f)
    {ω ω' : ℕ → Bool} {q : ℕ} (hq : pos ω = some q) (heq : ∀ j < q, ω' j = ω j) :
    f ω = f ω' := by
  have hmem : MeasurableSet[stoppedAlgebra pos] (f ⁻¹' {f ω}) := hf (measurableSet_singleton (f ω))
  have hiff := hmem.2 ω ω' q hq heq
  exact (hiff.mp rfl).symm

/-- Measurability of a piecewise function defined on the prefix cylinders of a `PrefixDetermined`
map `τ`. -/
theorem measurable_match_prefixDetermined_fun {X α : Type*} [MeasurableSpace α]
    (τ : (ℕ → Bool) → Option (ℕ × X)) (hτ : PrefixDetermined τ)
    (c₀ : α) (g : X → (ℕ → Bool) → α)
    (hg : ∀ ω q x, τ ω = some (q, x) → Measurable (g x)) :
    Measurable (fun ω => match τ ω with | none => c₀ | some (_, x) => g x ω) := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl p.1.1 p.1.2
  have hpiece_meas : ∀ p, MeasurableSet (piece p) := fun p => prefixCyl_measurable p.1.1 p.1.2
  choose val hval using fun p : {p : I // good p} => p.2
  have hτ_on : ∀ p ω, ω ∈ piece p → τ ω = some (p.1.1, val p) := fun p ω hω =>
    hτ (hval p) fun i hi => by simp [prefixExtend, hi, hω ⟨i, hi⟩]
  have hpiece_union : (⋃ p : {p : I // good p}, piece p) = {ω | (τ ω).isSome} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨p, hω⟩
      exact ⟨(p.1.1, val p), hτ_on p ω hω⟩
    · rintro ⟨⟨q, x⟩, hω⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ hω fun i hi => by simp [prefixExtend, hi, b]⟩
      exact ⟨⟨⟨q, b⟩, hgood⟩, fun _ => rfl⟩
  have hdom_meas : MeasurableSet {ω | (τ ω).isSome} := by
    rw [← hpiece_union]
    exact MeasurableSet.iUnion hpiece_meas
  intro s hs
  have hpre : (fun ω => match τ ω with | none => c₀ | some (_, x) => g x ω) ⁻¹' s =
      (⋃ p : {p : I // good p}, piece p ∩ g (val p) ⁻¹' s) ∪
      (if c₀ ∈ s then {ω | (τ ω).isSome}ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    cases h : τ ω with
    | none =>
      have hnot : ∀ p, ω ∉ piece p := fun p hmem => by rw [hτ_on p ω hmem] at h; cases h
      simp only [hnot, false_and, exists_false, false_or]
      by_cases hc : c₀ ∈ s <;> simp [hc, h]
    | some qx =>
      rcases qx with ⟨q, x⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ h fun i hi => by simp [prefixExtend, hi, b]⟩
      let p₀ : {p : I // good p} := ⟨⟨q, b⟩, hgood⟩
      have hmem₀ : ω ∈ piece p₀ := fun _ => rfl
      have hnot_compl : ω ∉ (if c₀ ∈ s then {ω | (τ ω).isSome}ᶜ else ∅) := by
        split_ifs <;> simp [h]
      simp only [hnot_compl, or_false]
      constructor
      · intro hgx
        have hval₀ : val p₀ = x := by
          have h1 := (hτ_on p₀ ω hmem₀).symm.trans h
          injection h1 with hp
          exact congrArg Prod.snd hp
        exact ⟨p₀, hmem₀, hval₀.symm ▸ hgx⟩
      · rintro ⟨p, hmem, hgx⟩
        have hvalp : val p = x := by
          have h1 := (hτ_on p ω hmem).symm.trans h
          injection h1 with hp
          exact congrArg Prod.snd hp
        exact hvalp ▸ hgx
  rw [hpre]
  refine (MeasurableSet.iUnion fun p =>
    (hpiece_meas p).inter (hg _ _ _ (hval p) hs)).union ?_
  split_ifs
  · exact hdom_meas.compl
  · exact MeasurableSet.empty

/-! ### Prefix-cylinder partition and conditional probability lemmas -/

/-- Helper: partition `{ω | (τ ω).isSome}` into countable disjoint prefix cylinders, and combine
per-cylinder measure bounds into a global bound on `A ∩ E`. -/
theorem coins_inter_le_of_prefix_pieces {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {A E : Set (ℕ → Bool)} (hA : MeasurableSet A) (c : ENNReal)
    (hnone : coins (A ∩ {ω | τ ω = none} ∩ E) ≤ c * coins (A ∩ {ω | τ ω = none}))
    (hpiece : ∀ q (b : Fin q → Bool) x, τ (prefixExtend q b) = some (q, x) →
      coins ((A ∩ prefixCyl q b) ∩ E) ≤ c * coins (A ∩ prefixCyl q b)) :
    coins (A ∩ E) ≤ c * coins A := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl p.1.1 p.1.2
  have hpiece_meas : ∀ p, MeasurableSet (piece p) := fun p => prefixCyl_measurable p.1.1 p.1.2
  choose val hval using fun p : {p : I // good p} => p.2
  have hτ_on : ∀ p ω, ω ∈ piece p → τ ω = some (p.1.1, val p) := fun p ω hω =>
    hτ (hval p) fun i hi => by simp [prefixExtend, hi, hω ⟨i, hi⟩]
  have hpiece_disj : Pairwise fun p₁ p₂ => Disjoint (piece p₁) (piece p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have heq := (hτ_on p₁ ω h₁).symm.trans (hτ_on p₂ ω h₂)
    injection heq with hprod
    have hq : p₁.1.1 = p₂.1.1 := congrArg Prod.fst hprod
    apply hne
    rcases p₁ with ⟨⟨q₁, b₁⟩, _⟩
    rcases p₂ with ⟨⟨q₂, b₂⟩, _⟩
    dsimp only at hq
    subst hq
    ext
    · rfl
    · apply heq_of_eq
      funext i
      exact (h₁ i).symm.trans (h₂ i)
  have hpiece_union : (⋃ p : {p : I // good p}, piece p) = {ω | (τ ω).isSome} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨p, hω⟩
      exact ⟨(p.1.1, val p), hτ_on p ω hω⟩
    · rintro ⟨⟨q, x⟩, hω⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ hω fun i hi => by simp [prefixExtend, hi, b]⟩
      exact ⟨⟨⟨q, b⟩, hgood⟩, fun _ => rfl⟩
  have hdom_meas : MeasurableSet {ω | (τ ω).isSome} := by
    rw [← hpiece_union]
    exact MeasurableSet.iUnion hpiece_meas
  have hnone_eq : {ω | τ ω = none} = {ω | (τ ω).isSome}ᶜ := by
    ext ω; cases τ ω <;> simp
  have hnone_meas : MeasurableSet {ω | τ ω = none} := hnone_eq ▸ hdom_meas.compl
  have hA_split : A = (A ∩ {ω | τ ω = none}) ∪ (⋃ p : {p : I // good p}, A ∩ piece p) := by
    rw [← Set.inter_iUnion, hpiece_union, hnone_eq, ← Set.inter_union_distrib_left,
      Set.compl_union_self, Set.inter_univ]
  have hAE_sub : A ∩ E ⊆ (A ∩ {ω | τ ω = none} ∩ E) ∪
      (⋃ p : {p : I // good p}, (A ∩ piece p) ∩ E) := by
    intro ω ⟨hωA, hωE⟩
    cases h : τ ω with
    | none => exact Or.inl ⟨⟨hωA, h⟩, hωE⟩
    | some qx =>
      right
      have hmem : ω ∈ ⋃ p : {p : I // good p}, piece p := by
        rw [hpiece_union]; simp [h]
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨p, ⟨hωA, hp⟩, hωE⟩
  have hdisj_A : Disjoint (A ∩ {ω | τ ω = none}) (⋃ p : {p : I // good p}, A ∩ piece p) := by
    rw [← Set.inter_iUnion, hpiece_union, hnone_eq]
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => h₁.2 h₂.2
  have hdisj_Ap : Pairwise fun p₁ p₂ => Disjoint (A ∩ piece p₁) (A ∩ piece p₂) :=
    fun p₁ p₂ hne => (hpiece_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_Ap : ∀ p, MeasurableSet (A ∩ piece p) := fun p => hA.inter (hpiece_meas p)
  calc coins (A ∩ E)
      ≤ coins ((A ∩ {ω | τ ω = none} ∩ E) ∪ ⋃ p : {p : I // good p}, (A ∩ piece p) ∩ E) :=
        measure_mono hAE_sub
    _ ≤ coins (A ∩ {ω | τ ω = none} ∩ E) + coins (⋃ p : {p : I // good p}, (A ∩ piece p) ∩ E) :=
        measure_union_le _ _
    _ ≤ coins (A ∩ {ω | τ ω = none} ∩ E) + ∑' p : {p : I // good p}, coins ((A ∩ piece p) ∩ E) :=
        add_le_add le_rfl (measure_iUnion_le _)
    _ ≤ c * coins (A ∩ {ω | τ ω = none}) + ∑' p : {p : I // good p}, c * coins (A ∩ piece p) :=
        add_le_add hnone (tsum_le_tsum fun p => hpiece p.1.1 p.1.2 (val p) (hval p))
    _ = c * (coins (A ∩ {ω | τ ω = none}) + ∑' p : {p : I // good p}, coins (A ∩ piece p)) := by
        rw [ENNReal.tsum_mul_left, mul_add]
    _ = c * (coins (A ∩ {ω | τ ω = none}) + coins (⋃ p : {p : I // good p}, A ∩ piece p)) := by
        rw [measure_iUnion hdisj_Ap hmeas_Ap]
    _ = c * coins A := by
        rw [← measure_union hdisj_A (MeasurableSet.iUnion hmeas_Ap), ← hA_split]

/-- **Conditional upper-tail bound on `stoppedAlgebra`**: if `A` is measurable with respect to
`stoppedAlgebra (fun ω => (τ ω).map Prod.fst)`, and from every reachable `(q, x)` the event `E`
is contained in a fresh-bits event `B` (depending only on bits `≥ q`) of measure `≤ c`, while
`A ∩ {τ = none} ∩ E` has measure `≤ c * coins (A ∩ {τ = none})`, then `coins (A ∩ E) ≤ c * coins A`. -/
theorem coins_inter_le_of_prefix {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {A E : Set (ℕ → Bool)}
    (hA : MeasurableSet[stoppedAlgebra (fun ω => (τ ω).map Prod.fst)] A) (c : ENNReal)
    (hnone : coins (A ∩ {ω | τ ω = none} ∩ E) ≤ c * coins (A ∩ {ω | τ ω = none}))
    (hfresh : ∀ ω q x, τ ω = some (q, x) →
      ∃ B : Set (ℕ → Bool), DependsOn (· ∈ B) {j | q ≤ j} ∧ coins B ≤ c ∧
        ∀ ω', (∀ j < q, ω' j = ω j) → ω' ∈ E → ω' ∈ B) :
    coins (A ∩ E) ≤ c * coins A := by
  refine coins_inter_le_of_prefix_pieces τ hτ hA.1 c hnone fun q b x hx => ?_
  by_cases hmem : prefixExtend q b ∈ A
  · have hsub_A : prefixCyl q b ⊆ A := by
      intro ω hω
      have hpos : (τ (prefixExtend q b)).map Prod.fst = some q := by simp [hx]
      exact (hA.2 (prefixExtend q b) ω q hpos fun j hj => by simp [prefixExtend, hj, hω ⟨j, hj⟩]).mp hmem
    have hA_eq : A ∩ prefixCyl q b = prefixCyl q b := Set.inter_eq_right.mpr hsub_A
    obtain ⟨B, hB_dep, hB_le, hB_imp⟩ := hfresh (prefixExtend q b) q x hx
    have hsub : prefixCyl q b ∩ E ⊆ prefixCyl q b ∩ B := by
      intro ω ⟨hωc, hωE⟩
      exact ⟨hωc, hB_imp ω (fun j hj => by simp [prefixExtend, hj, hωc ⟨j, hj⟩]) hωE⟩
    rw [hA_eq]
    calc coins (prefixCyl q b ∩ E)
        ≤ coins (prefixCyl q b ∩ B) := measure_mono hsub
      _ = coins (prefixCyl q b) * coins B :=
          coins_inter_eq_mul_lt_ge q (prefixCyl_dependsOn q b) hB_dep
      _ ≤ coins (prefixCyl q b) * c := mul_le_mul_right hB_le _
      _ = c * coins (prefixCyl q b) := mul_comm _ _
  · have hdisj : A ∩ prefixCyl q b = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hωA hωc
      have hpos : (τ (prefixExtend q b)).map Prod.fst = some q := by simp [hx]
      exact hmem ((hA.2 (prefixExtend q b) ω q hpos fun j hj => by simp [prefixExtend, hj, hωc ⟨j, hj⟩]).mpr hωA)
    rw [hdisj, Set.empty_inter, measure_empty, mul_zero]

/-- Real-valued (`coins.real`) form of `coins_inter_le_of_prefix`. -/
theorem coins_real_inter_le_of_prefix {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {A E : Set (ℕ → Bool)}
    (hA : MeasurableSet[stoppedAlgebra (fun ω => (τ ω).map Prod.fst)] A) {c : ℝ} (hc : 0 ≤ c)
    (hnone : coins (A ∩ {ω | τ ω = none} ∩ E) ≤ ENNReal.ofReal c * coins (A ∩ {ω | τ ω = none}))
    (hfresh : ∀ ω q x, τ ω = some (q, x) →
      ∃ B : Set (ℕ → Bool), DependsOn (· ∈ B) {j | q ≤ j} ∧ coins B ≤ ENNReal.ofReal c ∧
        ∀ ω', (∀ j < q, ω' j = ω j) → ω' ∈ E → ω' ∈ B) :
    coins.real (A ∩ E) ≤ coins.real A * c := by
  have hle := coins_inter_le_of_prefix τ hτ hA (ENNReal.ofReal c) hnone hfresh
  have hfin : ENNReal.ofReal c * coins A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top coins A)
  have hr := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_comm] at hr
  simpa [measureReal_def] using hr

/-- **Piecewise conditional lower bound along a `PrefixDetermined` map** (dual of
`coins_inter_le_of_prefix_pieces`): if `p * coins (A ∩ {τ ω = none}) ≤ coins (A ∩ {τ ω = none} ∩ E)`
and `p * coins (A ∩ prefixCyl q b) ≤ coins ((A ∩ prefixCyl q b) ∩ E)` for every reachable `(q, b)`,
then `p * coins A ≤ coins (A ∩ E)`. -/
theorem coins_inter_ge_of_prefix_pieces {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {A E : Set (ℕ → Bool)} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {p : ENNReal}
    (hnone : p * coins (A ∩ {ω | τ ω = none}) ≤ coins (A ∩ {ω | τ ω = none} ∩ E))
    (hpiece : ∀ (q : ℕ) (b : Fin q → Bool) (x : X), τ (prefixExtend q b) = some (q, x) →
      p * coins (A ∩ prefixCyl q b) ≤ coins ((A ∩ prefixCyl q b) ∩ E)) :
    p * coins A ≤ coins (A ∩ E) := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl p.1.1 p.1.2
  have hpiece_meas : ∀ idx, MeasurableSet (piece idx) := fun idx => prefixCyl_measurable idx.1.1 idx.1.2
  choose val hval using fun idx : {idx : I // good idx} => idx.2
  have hτ_on : ∀ idx ω, ω ∈ piece idx → τ ω = some (idx.1.1, val idx) := fun idx ω hω =>
    hτ (hval idx) fun i hi => by simp [prefixExtend, hi, hω ⟨i, hi⟩]
  have hpiece_disj : Pairwise fun p₁ p₂ => Disjoint (piece p₁) (piece p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have heq := (hτ_on p₁ ω h₁).symm.trans (hτ_on p₂ ω h₂)
    injection heq with hprod
    have hq : p₁.1.1 = p₂.1.1 := congrArg Prod.fst hprod
    apply hne
    rcases p₁ with ⟨⟨q₁, b₁⟩, _⟩
    rcases p₂ with ⟨⟨q₂, b₂⟩, _⟩
    dsimp only at hq
    subst hq
    ext
    · rfl
    · apply heq_of_eq
      funext i
      exact (h₁ i).symm.trans (h₂ i)
  have hpiece_union : (⋃ idx : {idx : I // good idx}, piece idx) = {ω | (τ ω).isSome} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨idx, hω⟩
      exact ⟨(idx.1.1, val idx), hτ_on idx ω hω⟩
    · rintro ⟨⟨q, x⟩, hω⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ hω fun i hi => by simp [prefixExtend, hi, b]⟩
      exact ⟨⟨⟨q, b⟩, hgood⟩, fun _ => rfl⟩
  have hdom_meas : MeasurableSet {ω | (τ ω).isSome} := by
    rw [← hpiece_union]
    exact MeasurableSet.iUnion hpiece_meas
  have hnone_eq : {ω | τ ω = none} = {ω | (τ ω).isSome}ᶜ := by
    ext ω; cases τ ω <;> simp
  have hA_split : A = (A ∩ {ω | τ ω = none}) ∪ (⋃ idx : {idx : I // good idx}, A ∩ piece idx) := by
    rw [← Set.inter_iUnion, hpiece_union, hnone_eq, ← Set.inter_union_distrib_left,
      Set.compl_union_self, Set.inter_univ]
  have hAE_split : A ∩ E =
      (A ∩ {ω | τ ω = none} ∩ E) ∪ (⋃ idx : {idx : I // good idx}, (A ∩ piece idx) ∩ E) := by
    rw [← Set.iUnion_inter, ← Set.union_inter_distrib_right, ← hA_split]
  have hdisj_A : Disjoint (A ∩ {ω | τ ω = none}) (⋃ idx : {idx : I // good idx}, A ∩ piece idx) := by
    rw [← Set.inter_iUnion, hpiece_union, hnone_eq]
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => h₁.2 h₂.2
  have hdisj_AE : Disjoint (A ∩ {ω | τ ω = none} ∩ E)
      (⋃ idx : {idx : I // good idx}, (A ∩ piece idx) ∩ E) :=
    hdisj_A.mono Set.inter_subset_left (by rw [← Set.iUnion_inter]; exact Set.inter_subset_left)
  have hdisj_Ap : Pairwise fun p₁ p₂ => Disjoint (A ∩ piece p₁) (A ∩ piece p₂) :=
    fun p₁ p₂ hne => (hpiece_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hdisj_ApE : Pairwise fun p₁ p₂ => Disjoint ((A ∩ piece p₁) ∩ E) ((A ∩ piece p₂) ∩ E) :=
    fun p₁ p₂ hne => (hdisj_Ap hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_Ap : ∀ idx, MeasurableSet (A ∩ piece idx) := fun idx => hA.inter (hpiece_meas idx)
  have hmeas_ApE : ∀ idx, MeasurableSet ((A ∩ piece idx) ∩ E) := fun idx => (hmeas_Ap idx).inter hE
  calc p * coins A
      = p * (coins (A ∩ {ω | τ ω = none}) + coins (⋃ idx : {idx : I // good idx}, A ∩ piece idx)) := by
        rw [← measure_union hdisj_A (MeasurableSet.iUnion hmeas_Ap), ← hA_split]
    _ = p * coins (A ∩ {ω | τ ω = none}) + ∑' idx : {idx : I // good idx}, p * coins (A ∩ piece idx) := by
        rw [measure_iUnion hdisj_Ap hmeas_Ap, mul_add, ENNReal.tsum_mul_left]
    _ ≤ coins (A ∩ {ω | τ ω = none} ∩ E) + ∑' idx : {idx : I // good idx}, coins ((A ∩ piece idx) ∩ E) :=
        add_le_add hnone (tsum_le_tsum fun idx => hpiece idx.1.1 idx.1.2 (val idx) (hval idx))
    _ = coins (A ∩ {ω | τ ω = none} ∩ E) + coins (⋃ idx : {idx : I // good idx}, (A ∩ piece idx) ∩ E) := by
        rw [measure_iUnion hdisj_ApE hmeas_ApE]
    _ = coins (A ∩ E) := by
        rw [← measure_union hdisj_AE (MeasurableSet.iUnion hmeas_ApE), ← hAE_split]

/-- **Conditional success-probability lower bound on `stoppedAlgebra`**: if `A` is measurable
with respect to `stoppedAlgebra (fun ω => (τ ω).map Prod.fst)`, `E` contains `{τ ω = none}`, and
from every reachable `(q, x)` there is a fresh-bits event `G` (depending only on bits `≥ q`) of
measure `≥ p` contained in `E` on the cylinder of `ω`, then `p * coins A ≤ coins (A ∩ E)`. -/
theorem coins_inter_ge_of_prefix {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {A E : Set (ℕ → Bool)}
    (hA : MeasurableSet[stoppedAlgebra (fun ω => (τ ω).map Prod.fst)] A) (hE : MeasurableSet E)
    {p : ENNReal} (hp : p ≤ 1)
    (hnone : ∀ ω, τ ω = none → ω ∈ E)
    (hfresh : ∀ ω q x, τ ω = some (q, x) →
      ∃ G : Set (ℕ → Bool), DependsOn (· ∈ G) {j | q ≤ j} ∧ p ≤ coins G ∧
        ∀ ω', (∀ j < q, ω' j = ω j) → ω' ∈ G → ω' ∈ E) :
    p * coins A ≤ coins (A ∩ E) := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl p.1.1 p.1.2
  have hpiece_meas : ∀ idx, MeasurableSet (piece idx) := fun idx => prefixCyl_measurable idx.1.1 idx.1.2
  choose val hval using fun idx : {idx : I // good idx} => idx.2
  have hτ_on : ∀ idx ω, ω ∈ piece idx → τ ω = some (idx.1.1, val idx) := fun idx ω hω =>
    hτ (hval idx) fun i hi => by simp [prefixExtend, hi, hω ⟨i, hi⟩]
  have hpiece_disj : Pairwise fun p₁ p₂ => Disjoint (piece p₁) (piece p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have heq := (hτ_on p₁ ω h₁).symm.trans (hτ_on p₂ ω h₂)
    injection heq with hprod
    have hq : p₁.1.1 = p₂.1.1 := congrArg Prod.fst hprod
    apply hne
    rcases p₁ with ⟨⟨q₁, b₁⟩, _⟩
    rcases p₂ with ⟨⟨q₂, b₂⟩, _⟩
    dsimp only at hq
    subst hq
    ext
    · rfl
    · apply heq_of_eq
      funext i
      exact (h₁ i).symm.trans (h₂ i)
  have hpiece_union : (⋃ idx : {idx : I // good idx}, piece idx) = {ω | (τ ω).isSome} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨idx, hω⟩
      exact ⟨(idx.1.1, val idx), hτ_on idx ω hω⟩
    · rintro ⟨⟨q, x⟩, hω⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ hω fun i hi => by simp [prefixExtend, hi, b]⟩
      exact ⟨⟨⟨q, b⟩, hgood⟩, fun _ => rfl⟩
  have hdom_meas : MeasurableSet {ω | (τ ω).isSome} := by
    rw [← hpiece_union]
    exact MeasurableSet.iUnion hpiece_meas
  have hnone_eq : {ω | τ ω = none} = {ω | (τ ω).isSome}ᶜ := by
    ext ω; cases τ ω <;> simp
  have hnone_meas : MeasurableSet {ω | τ ω = none} := hnone_eq ▸ hdom_meas.compl
  have hA_split : A = (A ∩ {ω | τ ω = none}) ∪ (⋃ idx : {idx : I // good idx}, A ∩ piece idx) := by
    rw [← Set.inter_iUnion, hpiece_union, hnone_eq, ← Set.inter_union_distrib_left,
      Set.compl_union_self, Set.inter_univ]
  have hAE_split : A ∩ E =
      (A ∩ {ω | τ ω = none} ∩ E) ∪ (⋃ idx : {idx : I // good idx}, (A ∩ piece idx) ∩ E) := by
    rw [← Set.iUnion_inter, ← Set.union_inter_distrib_right, ← hA_split]
  have hdisj_A : Disjoint (A ∩ {ω | τ ω = none}) (⋃ idx : {idx : I // good idx}, A ∩ piece idx) := by
    rw [← Set.inter_iUnion, hpiece_union, hnone_eq]
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => h₁.2 h₂.2
  have hdisj_AE : Disjoint (A ∩ {ω | τ ω = none} ∩ E)
      (⋃ idx : {idx : I // good idx}, (A ∩ piece idx) ∩ E) :=
    hdisj_A.mono Set.inter_subset_left (by rw [← Set.iUnion_inter]; exact Set.inter_subset_left)
  have hdisj_Ap : Pairwise fun p₁ p₂ => Disjoint (A ∩ piece p₁) (A ∩ piece p₂) :=
    fun p₁ p₂ hne => (hpiece_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hdisj_ApE : Pairwise fun p₁ p₂ => Disjoint ((A ∩ piece p₁) ∩ E) ((A ∩ piece p₂) ∩ E) :=
    fun p₁ p₂ hne => (hdisj_Ap hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_Ap : ∀ idx, MeasurableSet (A ∩ piece idx) := fun idx => hA.1.inter (hpiece_meas idx)
  have hmeas_ApE : ∀ idx, MeasurableSet ((A ∩ piece idx) ∩ E) := fun idx => (hmeas_Ap idx).inter hE
  have hnone_sub : A ∩ {ω | τ ω = none} = A ∩ {ω | τ ω = none} ∩ E := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, hnone ω h2⟩, fun ⟨h, _⟩ => h⟩
  have hpiece_ge : ∀ idx : {idx : I // good idx},
      p * coins (A ∩ piece idx) ≤ coins ((A ∩ piece idx) ∩ E) := fun idx => by
    by_cases hmem : prefixExtend idx.1.1 idx.1.2 ∈ A
    · have hsub_A : piece idx ⊆ A := by
        intro ω hω
        have hpos : (τ (prefixExtend idx.1.1 idx.1.2)).map Prod.fst = some idx.1.1 := by
          simp [hval idx]
        exact (hA.2 (prefixExtend idx.1.1 idx.1.2) ω idx.1.1 hpos fun j hj => by simp [prefixExtend, hj, hω ⟨j, hj⟩]).mp hmem
      have hA_eq : A ∩ piece idx = piece idx := Set.inter_eq_right.mpr hsub_A
      obtain ⟨G, hG_dep, hG_ge, hG_imp⟩ := hfresh (prefixExtend idx.1.1 idx.1.2) idx.1.1 (val idx) (hval idx)
      have hsub : piece idx ∩ G ⊆ piece idx ∩ E := by
        intro ω ⟨hωc, hωG⟩
        exact ⟨hωc, hG_imp ω (fun j hj => by simp [prefixExtend, hj, hωc ⟨j, hj⟩]) hωG⟩
      rw [hA_eq]
      calc p * coins (piece idx)
          = coins (piece idx) * p := mul_comm _ _
        _ ≤ coins (piece idx) * coins G := mul_le_mul_right hG_ge _
        _ = coins (piece idx ∩ G) := (coins_inter_eq_mul_lt_ge idx.1.1 (prefixCyl_dependsOn _ _) hG_dep).symm
        _ ≤ coins (piece idx ∩ E) := measure_mono hsub
    · have hdisj : A ∩ piece idx = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hωA hωc
        have hpos : (τ (prefixExtend idx.1.1 idx.1.2)).map Prod.fst = some idx.1.1 := by
          simp [hval idx]
        exact hmem ((hA.2 (prefixExtend idx.1.1 idx.1.2) ω idx.1.1 hpos fun j hj => by simp [prefixExtend, hj, hωc ⟨j, hj⟩]).mpr hωA)
      rw [hdisj, Set.empty_inter, measure_empty, mul_zero]
  calc p * coins A
      = p * (coins (A ∩ {ω | τ ω = none}) + coins (⋃ idx : {idx : I // good idx}, A ∩ piece idx)) := by
        rw [← measure_union hdisj_A (MeasurableSet.iUnion hmeas_Ap), ← hA_split]
    _ = p * coins (A ∩ {ω | τ ω = none}) + ∑' idx : {idx : I // good idx}, p * coins (A ∩ piece idx) := by
        rw [measure_iUnion hdisj_Ap hmeas_Ap, mul_add, ENNReal.tsum_mul_left]
    _ ≤ coins (A ∩ {ω | τ ω = none} ∩ E) + ∑' idx : {idx : I // good idx}, coins ((A ∩ piece idx) ∩ E) := by
        refine add_le_add ?_ (tsum_le_tsum hpiece_ge)
        rw [← hnone_sub]
        exact mul_le_of_le_one_left' hp
    _ = coins (A ∩ {ω | τ ω = none} ∩ E) + coins (⋃ idx : {idx : I // good idx}, (A ∩ piece idx) ∩ E) := by
        rw [measure_iUnion hdisj_ApE hmeas_ApE]
    _ = coins (A ∩ E) := by
        rw [← measure_union hdisj_AE (MeasurableSet.iUnion hmeas_ApE), ← hAE_split]

/-- Set-integral form of `coins_inter_ge_of_prefix`, matching `Vizing.binomial_domination_of_setIntegral`
and `Vizing.lemma_10_1_tail_of_setIntegral`. -/
theorem le_setIntegral_indicator_of_prefix {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {A E : Set (ℕ → Bool)}
    (hA : MeasurableSet[stoppedAlgebra (fun ω => (τ ω).map Prod.fst)] A) (hE : MeasurableSet E)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnone : ∀ ω, τ ω = none → ω ∈ E)
    (hfresh : ∀ ω q x, τ ω = some (q, x) →
      ∃ G : Set (ℕ → Bool), DependsOn (· ∈ G) {j | q ≤ j} ∧ ENNReal.ofReal p ≤ coins G ∧
        ∀ ω', (∀ j < q, ω' j = ω j) → ω' ∈ G → ω' ∈ E) :
    coins.real A * p ≤ ∫ ω in A, E.indicator (fun _ => (1 : ℝ)) ω ∂coins := by
  have hp_le : ENNReal.ofReal p ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hge := coins_inter_ge_of_prefix τ hτ hA hE hp_le hnone hfresh
  have hr := ENNReal.toReal_mono (measure_ne_top coins _) hge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, mul_comm] at hr
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  simpa [measureReal_def] using hr

/-- Null-event propagation across a `PrefixDetermined` stage: if on every reachable `(q, x)`,
`E` is contained in a fresh-bits null set on bits `≥ q`, then `{ω | (τ ω).isSome} ∩ E` is null. -/
theorem coins_null_of_prefix_null {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) {E : Set (ℕ → Bool)}
    (hfresh : ∀ ω q x, τ ω = some (q, x) →
      ∃ B : Set (ℕ → Bool), DependsOn (· ∈ B) {j | q ≤ j} ∧ coins B = 0 ∧
        ∀ ω', (∀ j < q, ω' j = ω j) → ω' ∈ E → ω' ∈ B) :
    coins ({ω | (τ ω).isSome} ∩ E) = 0 := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl p.1.1 p.1.2
  choose val hval using fun p : {p : I // good p} => p.2
  have hτ_on : ∀ p ω, ω ∈ piece p → τ ω = some (p.1.1, val p) := fun p ω hω =>
    hτ (hval p) fun i hi => by simp [prefixExtend, hi, hω ⟨i, hi⟩]
  have hsub : {ω | (τ ω).isSome} ∩ E ⊆ ⋃ p : {p : I // good p}, (piece p ∩ E) := by
    rintro ω ⟨hsome, hωE⟩
    obtain ⟨⟨q, x⟩, hω⟩ := Option.isSome_iff_exists.mp hsome
    let b : Fin q → Bool := fun i => ω i.1
    have hgood : good ⟨q, b⟩ := ⟨x, hτ hω fun i hi => by simp [prefixExtend, hi, b]⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨q, b⟩, hgood⟩, fun _ => rfl, hωE⟩
  refine le_antisymm ?_ zero_le
  calc coins ({ω | (τ ω).isSome} ∩ E)
      ≤ coins (⋃ p : {p : I // good p}, (piece p ∩ E)) := measure_mono hsub
    _ ≤ ∑' p : {p : I // good p}, coins (piece p ∩ E) := measure_iUnion_le _
    _ = 0 := by
        refine tsum_eq_zero_iff.mpr fun p => ?_
        obtain ⟨B, hB_dep, hB0, hB_imp⟩ := hfresh (prefixExtend p.1.1 p.1.2) p.1.1 (val p) (hval p)
        have hsubp : piece p ∩ E ⊆ piece p ∩ B := fun ω ⟨hωc, hωE⟩ =>
          ⟨hωc, hB_imp ω (fun j hj => by simp [prefixExtend, hj, hωc ⟨j, hj⟩]) hωE⟩
        refine le_antisymm ?_ zero_le
        calc coins (piece p ∩ E)
            ≤ coins (piece p ∩ B) := measure_mono hsubp
          _ = coins (piece p) * coins B :=
              coins_inter_eq_mul_lt_ge p.1.1 (prefixCyl_dependsOn _ _) hB_dep
          _ = 0 := by rw [hB0, mul_zero]

end Vizing
