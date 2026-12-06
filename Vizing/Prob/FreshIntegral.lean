module

public import WordRAM.CoinsFresh
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Fresh-bits Lebesgue integral tower and prefix Fubini lemmas

This file extends `WordRAM.CoinsFresh` from event bounds (`coins_fresh_bits_mul`) to
Lebesgue integrals (`lintegral`) of `ENNReal`-valued functions under `coins`:

* `measurable_cylinderEvents_of_dependsOn`: a measurable function depending only on coordinates
  in `S` is measurable with respect to `cylinderEvents S`.
* `coins_setLIntegral_eq_mul_lt_ge`: for an event `A` depending on bits `< q` and a measurable
  `f : (ℕ → Bool) → ENNReal` depending on bits `≥ q`,
  `∫⁻ ω in A, f ω ∂coins = coins A * ∫⁻ ω, f ω ∂coins`.
* `coins_lintegral_bind_le` (and `_eq`, `_const_le`, `_add_le`): the fresh-bits
  integral tower lemma for a `PrefixDetermined` first stage `τ` followed by a fresh-bits
  measurable function `f`. This single lemma drives sequential composition, loops, and
  random-choice averaging for expected cost (`TriE`).
* `coins_fubini_prefix`: exact Fubini identity splitting `coins` into the first `q` bits
  and the shifted tail `fun i => ω (q + i)`.
-/

public section

namespace Vizing

open WordRAM MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Any measurable function on `ℕ → Bool` depending only on coordinates in `S` is
`cylinderEvents S`-measurable. -/
theorem measurable_cylinderEvents_of_dependsOn {α : Type*} [MeasurableSpace α]
    {S : Set ℕ} {f : (ℕ → Bool) → α} (hm : Measurable f) (hf : DependsOn f S) :
    Measurable[cylinderEvents S] f := by
  classical
  let proj : (ℕ → Bool) → ℕ → Bool := fun ω i => if i ∈ S then ω i else false
  have hproj_meas : @Measurable _ _ (cylinderEvents S) inferInstance proj := by
    rw [@measurable_pi_iff _ _ _ (cylinderEvents S)]
    intro i
    by_cases hi : i ∈ S
    · simp only [proj, hi, ↓reduceIte]
      exact measurable_cylinderEvent_apply hi
    · simp only [proj, hi, ↓reduceIte]
      exact measurable_const
  have hcomp : f = f ∘ proj := by
    funext ω
    exact hf fun i hi => by simp [proj, hi]
  rw [hcomp]
  exact hm.comp hproj_meas

/-- Under `coins`, integrating a measurable function depending only on bits `≥ q` over a set
depending only on bits `< q` factors into the measure of the set times the full integral. -/
theorem coins_setLIntegral_eq_mul_lt_ge (q : ℕ) {A : Set (ℕ → Bool)}
    (hA : DependsOn (· ∈ A) {i | i < q}) {f : (ℕ → Bool) → ENNReal}
    (hmf : Measurable f) (hf : DependsOn f {i | q ≤ i}) :
    (∫⁻ ω in A, f ω ∂coins) = coins A * ∫⁻ ω, f ω ∂coins := by
  have hmA : MeasurableSet A := measurableSet_of_dependsOn_finite (Set.finite_lt_nat q) hA
  have hMA : MeasurableSet[cylinderEvents {i | i < q}] A :=
    measurableSet_cylinderEvents_of_dependsOn hmA hA
  have hMf : Measurable[cylinderEvents {i | q ≤ i}] f :=
    measurable_cylinderEvents_of_dependsOn hmf hf
  have hdisj : Disjoint ({i : ℕ | q ≤ i}) ({i : ℕ | i < q}) :=
    Set.disjoint_left.mpr fun _ hi₁ hi₂ => absurd (Set.mem_ofPred_eq.mp hi₂)
      (not_lt.mpr (Set.mem_ofPred_eq.mp hi₁))
  have hind : Indep (cylinderEvents ({i : ℕ | q ≤ i})) (cylinderEvents ({i : ℕ | i < q})) coins :=
    indep_cylinderEvents_of_disjoint hdisj
  have hmul : (∫⁻ ω, f ω * A.indicator (fun _ => (1 : ENNReal)) ω ∂coins) =
      (∫⁻ ω, f ω ∂coins) * ∫⁻ ω, A.indicator (fun _ => (1 : ENNReal)) ω ∂coins := by
    refine lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator
      cylinderEvents_le_pi 1 hmA ?_ hMf
    exact indepSets_of_indepSets_of_le_right hind (Set.singleton_subset_iff.mpr hMA)
  have hind_eq : (fun ω => f ω * A.indicator (fun _ => (1 : ENNReal)) ω) = A.indicator f := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [← lintegral_indicator hmA, ← hind_eq, hmul, lintegral_indicator_const hmA, one_mul, mul_comm]

private def prefixExtend' (q : ℕ) (b : Fin q → Bool) : ℕ → Bool :=
  fun i => if h : i < q then b ⟨i, h⟩ else false

private def prefixCyl' (q : ℕ) (b : Fin q → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i : Fin q, ω i.1 = b i}

private theorem prefixCyl'_dependsOn (q : ℕ) (b : Fin q → Bool) :
    DependsOn (· ∈ prefixCyl' q b) {i | i < q} := by
  intro ω₁ ω₂ heq
  apply propext
  constructor
  · intro h i; rw [← heq i.1 i.isLt, h i]
  · intro h i; rw [heq i.1 i.isLt, h i]

private theorem prefixCyl'_measurable (q : ℕ) (b : Fin q → Bool) :
    MeasurableSet (prefixCyl' q b) :=
  measurableSet_of_dependsOn_finite (Set.finite_lt_nat q) (prefixCyl'_dependsOn q b)

/-- **Fresh-bits Lebesgue integral tower (exact equality).**
If `τ` is `PrefixDetermined` and for every reachable `(q, x)` the function `f x` is measurable,
depends only on bits `≥ q`, and integrates to `g x`, then integrating `f x ω` over `τ ω = some (_, x)`
equals integrating `g x` over `τ ω = some (_, x)`. -/
theorem coins_lintegral_bind_eq {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) (f : X → (ℕ → Bool) → ENNReal) (g : X → ENNReal)
    (hf_meas : ∀ ω q x, τ ω = some (q, x) → Measurable (f x))
    (hf_dep : ∀ ω q x, τ ω = some (q, x) → DependsOn (f x) {i | q ≤ i})
    (hge : ∀ ω q x, τ ω = some (q, x) → (∫⁻ ω', f x ω' ∂coins) = g x) :
    (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins) =
      ∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => g x) ∂coins := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend' p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl' p.1.1 p.1.2
  have hpiece_meas : ∀ p, MeasurableSet (piece p) :=
    fun p => prefixCyl'_measurable p.1.1 p.1.2
  have hpiece_disj : Pairwise fun p₁ p₂ => Disjoint (piece p₁) (piece p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rcases p₁ with ⟨⟨q₁, b₁⟩, x₁, hx₁⟩
    rcases p₂ with ⟨⟨q₂, b₂⟩, x₂, hx₂⟩
    have hτ₁ : τ ω = some (q₁, x₁) := hτ hx₁ fun i hi => by
      have : ω i = b₁ ⟨i, hi⟩ := h₁ ⟨i, hi⟩
      simp [prefixExtend', hi, this]
    have hτ₂ : τ ω = some (q₂, x₂) := hτ hx₂ fun i hi => by
      have : ω i = b₂ ⟨i, hi⟩ := h₂ ⟨i, hi⟩
      simp [prefixExtend', hi, this]
    have hq : q₁ = q₂ := by
      have heq := hτ₁.symm.trans hτ₂
      injection heq with hprod
      exact congrArg Prod.fst hprod
    apply hne
    ext
    · exact hq
    · subst hq
      apply heq_of_eq
      funext i
      exact (h₁ i).symm.trans (h₂ i)
  have hpiece_union : (⋃ p : {p : I // good p}, piece p) = {ω | (τ ω).isSome} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨q, b⟩, x, hx⟩, hω⟩
      refine ⟨(q, x), hτ hx fun i hi => ?_⟩
      simp [prefixExtend', hi, hω ⟨i, hi⟩]
    · rintro ⟨⟨q, x⟩, hω⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ hω fun i hi => by simp [prefixExtend', hi, b]⟩
      exact ⟨⟨⟨q, b⟩, hgood⟩, fun _ => rfl⟩
  have hdom_meas : MeasurableSet {ω | (τ ω).isSome} := by
    rw [← hpiece_union]
    exact MeasurableSet.iUnion hpiece_meas
  choose val hval using fun p : {p : I // good p} => p.2
  have hτ_on : ∀ p ω, ω ∈ piece p → τ ω = some (p.1.1, val p) := by
    intro p ω hω
    exact hτ (hval p) fun i hi => by simp [prefixExtend', hi, hω ⟨i, hi⟩]
  have hLHS : (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins) =
      ∫⁻ ω in {ω | (τ ω).isSome},
        (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins := by
    rw [← lintegral_indicator hdom_meas]
    congr 1; funext ω
    cases h : τ ω <;> simp [h]
  have hRHS : (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => g x) ∂coins) =
      ∫⁻ ω in {ω | (τ ω).isSome},
        (match τ ω with | none => 0 | some (_, x) => g x) ∂coins := by
    rw [← lintegral_indicator hdom_meas]
    congr 1; funext ω
    cases h : τ ω <;> simp [h]
  rw [hLHS, hRHS, ← hpiece_union,
    lintegral_iUnion hpiece_meas hpiece_disj,
    lintegral_iUnion hpiece_meas hpiece_disj]
  refine tsum_congr fun p => ?_
  have hcongr_L :
      (∫⁻ ω in piece p, (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins) =
        ∫⁻ ω in piece p, f (val p) ω ∂coins := by
    refine setLIntegral_congr_fun (hpiece_meas p) fun ω hω => ?_
    rw [hτ_on p ω hω]
  have hcongr_R :
      (∫⁻ ω in piece p, (match τ ω with | none => 0 | some (_, x) => g x) ∂coins) =
        ∫⁻ ω in piece p, g (val p) ∂coins := by
    refine setLIntegral_congr_fun (hpiece_meas p) fun ω hω => ?_
    rw [hτ_on p ω hω]
  rw [hcongr_L, hcongr_R,
    coins_setLIntegral_eq_mul_lt_ge p.1.1 (prefixCyl'_dependsOn _ _)
      (hf_meas _ _ _ (hval p)) (hf_dep _ _ _ (hval p)),
    hge _ _ _ (hval p), setLIntegral_const, mul_comm]

/-- **Fresh-bits Lebesgue integral tower (upper bound).**
If `τ` is `PrefixDetermined` and for every reachable `(q, x)` the function `f x` is measurable,
depends only on bits `≥ q`, and satisfies `∫⁻ ω', f x ω' ∂coins ≤ g x`, then
`∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins ≤
  ∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => g x) ∂coins`. -/
theorem coins_lintegral_bind_le {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) (f : X → (ℕ → Bool) → ENNReal) (g : X → ENNReal)
    (hf_meas : ∀ ω q x, τ ω = some (q, x) → Measurable (f x))
    (hf_dep : ∀ ω q x, τ ω = some (q, x) → DependsOn (f x) {i | q ≤ i})
    (hle : ∀ ω q x, τ ω = some (q, x) → (∫⁻ ω', f x ω' ∂coins) ≤ g x) :
    (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins) ≤
      ∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => g x) ∂coins := by
  rw [coins_lintegral_bind_eq τ hτ f (fun x => ∫⁻ ω', f x ω' ∂coins) hf_meas hf_dep
    (fun _ _ _ _ => rfl)]
  refine lintegral_mono fun ω => ?_
  cases h : τ ω with
  | none => exact le_rfl
  | some qx => exact hle ω qx.1 qx.2 h

/-- Constant-bound corollary of `coins_lintegral_bind_le`. -/
theorem coins_lintegral_bind_const_le {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) (f : X → (ℕ → Bool) → ENNReal) (C : ENNReal)
    (hf_meas : ∀ ω q x, τ ω = some (q, x) → Measurable (f x))
    (hf_dep : ∀ ω q x, τ ω = some (q, x) → DependsOn (f x) {i | q ≤ i})
    (hle : ∀ ω q x, τ ω = some (q, x) → (∫⁻ ω', f x ω' ∂coins) ≤ C) :
    (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => f x ω) ∂coins) ≤
      coins {ω | (τ ω).isSome} * C := by
  have h1 := coins_lintegral_bind_le τ hτ f (fun _ => C) hf_meas hf_dep hle
  refine h1.trans (le_of_eq ?_)
  have hdom : MeasurableSet {ω | (τ ω).isSome} := by
    let I := Σ q : ℕ, (Fin q → Bool)
    let good (p : I) : Prop := ∃ x, τ (prefixExtend' p.1 p.2) = some (p.1, x)
    have hu : (⋃ p : {p : I // good p}, prefixCyl' p.1.1 p.1.2) = {ω | (τ ω).isSome} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
      constructor
      · rintro ⟨⟨⟨q, b⟩, x, hx⟩, hω⟩
        exact ⟨(q, x), hτ hx fun i hi => by simp [prefixExtend', hi, hω ⟨i, hi⟩]⟩
      · rintro ⟨⟨q, x⟩, hω⟩
        let b : Fin q → Bool := fun i => ω i.1
        exact ⟨⟨⟨q, b⟩, x, hτ hω fun i hi => by simp [prefixExtend', hi, b]⟩, fun _ => rfl⟩
    rw [← hu]
    exact MeasurableSet.iUnion fun p => prefixCyl'_measurable p.1.1 p.1.2
  have heq : (fun ω => match τ ω with | none => (0 : ENNReal) | some (_, _) => C) =
      {ω | (τ ω).isSome}.indicator (fun _ => C) := by
    funext ω
    cases h : τ ω <;> simp [h]
  rw [heq, lintegral_indicator_const hdom, mul_comm]

/-- Any function of the form `fun ω => match τ ω with | none => 0 | some (_, x) => a x` for a
`PrefixDetermined` map `τ` is measurable (it is constant on each of countably many disjoint
measurable prefix cylinders). -/
theorem measurable_match_prefixDetermined {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) (a : X → ENNReal) :
    Measurable (fun ω => match τ ω with | none => (0 : ENNReal) | some (_, x) => a x) := by
  classical
  let I := Σ q : ℕ, (Fin q → Bool)
  let good (p : I) : Prop := ∃ x, τ (prefixExtend' p.1 p.2) = some (p.1, x)
  let piece (p : {p : I // good p}) : Set (ℕ → Bool) := prefixCyl' p.1.1 p.1.2
  have hpiece_meas : ∀ p, MeasurableSet (piece p) :=
    fun p => prefixCyl'_measurable p.1.1 p.1.2
  choose val hval using fun p : {p : I // good p} => p.2
  have hτ_on : ∀ p ω, ω ∈ piece p → τ ω = some (p.1.1, val p) := fun p ω hω =>
    hτ (hval p) fun i hi => by simp [prefixExtend', hi, hω ⟨i, hi⟩]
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
  have heq : (fun ω => match τ ω with | none => (0 : ENNReal) | some (_, x) => a x) =
      fun ω => ∑' p : {p : I // good p}, (piece p).indicator (fun _ => a (val p)) ω := by
    funext ω
    cases h : τ ω with
    | none =>
      symm
      refine tsum_eq_zero_iff.mpr fun p => ?_
      have hnot : ω ∉ piece p := fun hmem => by rw [hτ_on p ω hmem] at h; cases h
      simp [hnot]
    | some qx =>
      rcases qx with ⟨q, x⟩
      let b : Fin q → Bool := fun i => ω i.1
      have hgood : good ⟨q, b⟩ := ⟨x, hτ h fun i hi => by simp [prefixExtend', hi, b]⟩
      let p₀ : {p : I // good p} := ⟨⟨q, b⟩, hgood⟩
      have hmem₀ : ω ∈ piece p₀ := fun _ => rfl
      have hx : val p₀ = x := by
        have h1 := (hτ_on p₀ ω hmem₀).symm.trans h
        injection h1 with hp
        exact congrArg Prod.snd hp
      rw [tsum_eq_single p₀]
      · simp [hmem₀, hx]
      · intro p hp
        have hnot : ω ∉ piece p := fun hmem =>
          Set.disjoint_left.mp (hpiece_disj hp) hmem hmem₀
        simp [hnot]
  rw [heq]
  exact Measurable.tsum fun p => measurable_const.indicator (hpiece_meas p)

/-- Additive corollary of `coins_lintegral_bind_le`: drives `TriE.seq` and loops. -/
theorem coins_lintegral_bind_add_le {X : Type*} (τ : (ℕ → Bool) → Option (ℕ × X))
    (hτ : PrefixDetermined τ) (a : X → ENNReal) (h : X → (ℕ → Bool) → ENNReal) (E : ENNReal)
    (hh_meas : ∀ ω q x, τ ω = some (q, x) → Measurable (h x))
    (hh_dep : ∀ ω q x, τ ω = some (q, x) → DependsOn (h x) {i | q ≤ i})
    (hle : ∀ ω q x, τ ω = some (q, x) → (∫⁻ ω', h x ω' ∂coins) ≤ E) :
    (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => a x + h x ω) ∂coins) ≤
      (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => a x) ∂coins) +
        coins {ω | (τ ω).isSome} * E := by
  have hstep := coins_lintegral_bind_le τ hτ (fun x ω => a x + h x ω) (fun x => a x + E)
    (fun ω q x hω => measurable_const.add (hh_meas ω q x hω))
    (fun ω q x hω ω₁ ω₂ heq => by dsimp only; rw [hh_dep ω q x hω heq])
    (fun ω q x hω => by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact add_le_add_right (hle ω q x hω) (a x))
  refine hstep.trans (le_of_eq ?_)
  have hsplit : (fun ω => match τ ω with | none => (0 : ENNReal) | some (_, x) => a x + E) =
      fun ω => (match τ ω with | none => 0 | some (_, x) => a x) +
        (match τ ω with | none => 0 | some _ => E) := by
    funext ω
    cases τ ω <;> simp
  rw [hsplit, lintegral_add_left (measurable_match_prefixDetermined τ hτ a)]
  congr 1
  have hdom : MeasurableSet {ω | (τ ω).isSome} := by
    let I := Σ q : ℕ, (Fin q → Bool)
    let good (p : I) : Prop := ∃ x, τ (prefixExtend' p.1 p.2) = some (p.1, x)
    have hu : (⋃ p : {p : I // good p}, prefixCyl' p.1.1 p.1.2) = {ω | (τ ω).isSome} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Option.isSome_iff_exists]
      constructor
      · rintro ⟨⟨⟨q, b⟩, x, hx⟩, hω⟩
        exact ⟨(q, x), hτ hx fun i hi => by simp [prefixExtend', hi, hω ⟨i, hi⟩]⟩
      · rintro ⟨⟨q, x⟩, hω⟩
        let b : Fin q → Bool := fun i => ω i.1
        exact ⟨⟨⟨q, b⟩, x, hτ hω fun i hi => by simp [prefixExtend', hi, b]⟩, fun _ => rfl⟩
    rw [← hu]
    exact MeasurableSet.iUnion fun p => prefixCyl'_measurable p.1.1 p.1.2
  have heq : (fun ω => match τ ω with | none => (0 : ENNReal) | some _ => E) =
      {ω | (τ ω).isSome}.indicator (fun _ => E) := by
    funext ω
    cases h : τ ω <;> simp [h]
  rw [heq, lintegral_indicator_const hdom, mul_comm]

/-- Exact Fubini identity splitting `coins` into the first `q` bits and the shifted tail. -/
theorem coins_split_prefix_sum (q : ℕ) (E : (Fin q → Bool) → (ℕ → Bool) → Prop)
    (hEm : ∀ b, MeasurableSet {ω | E b ω}) :
    coins {ω | E (fun i : Fin q => ω i.1) (fun i => ω (q + i))} =
      (2⁻¹ : ENNReal) ^ q * ∑ b : Fin q → Bool, coins {ω | E b ω} := by
  have hpart : {ω | E (fun i : Fin q => ω i.1) (fun i => ω (q + i))} =
      ⋃ b ∈ (Finset.univ : Finset (Fin q → Bool)),
        (prefixCyl' q b ∩ {ω | E b (fun i => ω (q + i))}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff]
    constructor
    · intro hE
      exact ⟨fun i => ω i.1, trivial, fun _ => rfl, hE⟩
    · rintro ⟨b, -, hb, hE⟩
      have hbeq : (fun i : Fin q => ω i.1) = b := funext hb
      rwa [hbeq]
  have hdisj :
      ((Finset.univ : Finset (Fin q → Bool)) : Set (Fin q → Bool)).PairwiseDisjoint
        (fun b => prefixCyl' q b ∩ {ω | E b (fun i => ω (q + i))}) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    funext i
    exact (h₁.1 i).symm.trans (h₂.1 i)
  have hshift_meas : Measurable (fun (ω : ℕ → Bool) i => ω (q + i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (q + i)
  have hmeas : ∀ b ∈ (Finset.univ : Finset (Fin q → Bool)),
      MeasurableSet (prefixCyl' q b ∩ {ω | E b (fun i => ω (q + i))}) := fun b _ =>
    (prefixCyl'_measurable q b).inter ((hEm b).preimage hshift_meas)
  rw [hpart, measure_biUnion_finset hdisj hmeas, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hdep : DependsOn (· ∈ {ω : ℕ → Bool | E b (fun i => ω (q + i))}) {i | q ≤ i} := by
    intro ω₁ ω₂ heq
    have hs : (fun i => ω₁ (q + i)) = (fun i => ω₂ (q + i)) :=
      funext fun i => heq (q + i) (Nat.le_add_right q i)
    show (E b (fun i => ω₁ (q + i))) = (E b (fun i => ω₂ (q + i)))
    rw [hs]
  rw [coins_inter_eq_mul_lt_ge q (prefixCyl'_dependsOn q b) hdep]
  rw [show coins (prefixCyl' q b) = (2⁻¹ : ENNReal) ^ q from coins_prefix_cylinder q b,
    show coins {ω | E b fun i => ω (q + i)} = coins {ω | E b ω} from
      coins_shift_preimage_eq q (hEm b)]

/-- Exact prefix Fubini identity: the probability of `E (prefix q ω) (shift q ω)` equals the
expectation over `ω₂ ~ coins` of the conditional probability over the first `q` bits. -/
theorem coins_fubini_prefix (q : ℕ) (E : (Fin q → Bool) → (ℕ → Bool) → Prop)
    [∀ ω₂, DecidablePred fun b => E b ω₂]
    (hEm : ∀ b, MeasurableSet {ω | E b ω}) :
    coins {ω | E (fun i : Fin q => ω i.1) (fun i => ω (q + i))} =
      ∫⁻ ω₂, (2⁻¹ : ENNReal) ^ q *
        ((Finset.univ.filter fun b : Fin q → Bool => E b ω₂).card : ENNReal) ∂coins := by
  rw [coins_split_prefix_sum q E hEm]
  have hcard : ∀ ω₂,
      ((Finset.univ.filter fun b : Fin q → Bool => E b ω₂).card : ENNReal) =
        ∑ b : Fin q → Bool, {ω | E b ω}.indicator (fun _ => (1 : ENNReal)) ω₂ := by
    intro ω₂
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : E b ω₂ <;> simp [h]
  simp_rw [hcard, Finset.mul_sum]
  rw [lintegral_finsetSum _ fun b _ =>
    (measurable_const.indicator (hEm b)).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_const_mul _ (measurable_const.indicator (hEm b)),
    lintegral_indicator_const (hEm b), one_mul]

end Vizing
