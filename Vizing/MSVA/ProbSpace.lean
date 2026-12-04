module

public import Vizing.MSVA.Record
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Ring

/-!
# MSVA Probability Space and Stopping Time

This file defines the probability space for one randomized call to Algorithm 5.3 of
[BernshteynD23] (in the loopless multigraph form of [Dhawan24]):
- `MSVAStart V E`: the starting oriented edge `(e, x)` with discrete measurable space.
- `MSVASample V E := MSVAStart V E × (ℕ → ℕ)`: starting pair plus infinite sequence of truncation
  lengths.
- `msvaMeasure G φ ℓ`: product of the uniform distribution on `orientedUncolored G φ` and the
  i.i.d. infinite product (`Measure.infinitePi`) of uniform distributions on `[ℓ, 2ℓ - 1]`.
- `msvaIterCount G κ φ ℓ : MSVASample V E → ℕ∞`: stopping time `T` (number of `while`-loop
  iterations before termination, or `⊤`).
- `msvaTotalSteps G κ φ ℓ : MSVASample V E → ℕ∞`: total elementary step count including
  initialization, loop & rollbacks, shifting along the output happy chain `C`, and scanning up to
  `κ` colors to augment `End(C)`.
- `msvaMeasure_iterCount_ge_eq`: exact identity `Pr[T ≥ t | φ] = |ℐ^(t)| / (2 λ ℓ^t)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Sample space and product probability measure -/

/-- The initial random choice `(e, x)` of MSVA: an uncolored edge `e` and one of its endpoints `x`,
equipped with the discrete measurable space. -/
structure MSVAStart (V E : Type*) where
  edge : E
  vert : V
  deriving DecidableEq

instance : MeasurableSpace (MSVAStart V E) := ⊤

instance : DiscreteMeasurableSpace (MSVAStart V E) := ⟨fun _ => trivial⟩

/-- Full sample space for one randomized call to MSVA: the starting oriented uncolored edge
`(e, x)` together with an infinite sequence `seq : ℕ → ℕ` of random truncation lengths. -/
abbrev MSVASample (V E : Type*) := MSVAStart V E × (ℕ → ℕ)

/-- Finset of valid starting oriented uncolored edges wrapped in `MSVAStart`. -/
def startFinset [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (φ : E → Option ℕ) :
    Finset (MSVAStart V E) :=
  (orientedUncolored G φ).image fun p => ⟨p.1, p.2⟩

theorem card_startFinset [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (φ : E → Option ℕ) :
    (startFinset G φ).card = 2 * (G.uncolored φ).card := by
  rw [startFinset, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
    cases p₁; cases p₂; cases h; rfl)]
  exact card_orientedUncolored G φ

theorem mem_startFinset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {φ : E → Option ℕ}
    {s : MSVAStart V E} :
    s ∈ startFinset G φ ↔ (s.edge, s.vert) ∈ orientedUncolored G φ := by
  simp only [startFinset, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro h; exact ⟨(s.edge, s.vert), h, by cases s; rfl⟩

/-- Probability measure for one randomized call to MSVA on `(G, φ, ℓ)`: uniform choice of an
oriented uncolored edge `(e, x)` independently of i.i.d. uniform choices in `[ℓ, 2ℓ - 1]`. -/
noncomputable def msvaMeasure [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (φ : E → Option ℕ) (ℓ : ℕ) : Measure (MSVASample V E) :=
  (Measure.uniformOfFinset (startFinset G φ)).prod
    (Measure.infinitePi fun _ : ℕ => Measure.uniformOfFinset (Finset.Ico ℓ (2 * ℓ)))

private theorem isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  have hne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  exact ENNReal.div_self hne (ENNReal.natCast_ne_top _)

theorem isProbabilityMeasure_msvaMeasure [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {ℓ : ℕ}
    (hU : 1 ≤ (G.uncolored φ).card) (hℓ : 1 ≤ ℓ) :
    IsProbabilityMeasure (msvaMeasure G φ ℓ) := by
  have hS : (startFinset G φ).Nonempty := by
    rw [← Finset.card_pos, card_startFinset]; omega
  have hI : (Finset.Ico ℓ (2 * ℓ)).Nonempty := by
    rw [← Finset.card_pos, Nat.card_Ico]; omega
  have : IsProbabilityMeasure (Measure.uniformOfFinset (startFinset G φ)) :=
    isProbabilityMeasure_uniformOfFinset hS
  have : ∀ _ : ℕ, IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Ico ℓ (2 * ℓ))) :=
    fun _ => isProbabilityMeasure_uniformOfFinset hI
  unfold msvaMeasure
  infer_instance

/-! ### Running prefixes, stopping time `T`, and total elementary step count -/

/-- First `t` truncation lengths read from an infinite sequence `seq : ℕ → ℕ`. -/
def prefixLengths (seq : ℕ → ℕ) (t : ℕ) : List ℕ :=
  List.ofFn fun i : Fin t => seq i.val

theorem prefixLengths_zero (seq : ℕ → ℕ) : prefixLengths seq 0 = [] := rfl

theorem prefixLengths_succ (seq : ℕ → ℕ) (t : ℕ) :
    prefixLengths seq (t + 1) = prefixLengths seq t ++ [seq t] := by
  apply List.ext_getElem
  · simp [prefixLengths]
  · intro i hi1 hi2
    simp only [prefixLengths, List.getElem_ofFn]
    by_cases hilt : i < t
    · rw [List.getElem_append_left (by simp; exact hilt)]
      simp
    · have hieq : i = t := by simp [prefixLengths] at hi1; omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp

theorem prefixLengths_length (seq : ℕ → ℕ) (t : ℕ) : (prefixLengths seq t).length = t :=
  List.length_ofFn

theorem mem_prefixLengths_iff {seq : ℕ → ℕ} {t a : ℕ} :
    a ∈ prefixLengths seq t ↔ ∃ i < t, seq i = a := by
  simp only [prefixLengths, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- Result of running MSVA for `t` iterations on sample `ω` (`none` if `ω.1.vert ∉ G.ends ω.1.edge`). -/
noncomputable def msvaRunAt [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ)
    (ω : MSVASample V E) (t : ℕ) : Option (MSVARunResult V E) :=
  if h : ω.1.vert ∈ G.ends ω.1.edge then
    some (msvaRun G κ φ ω.1.edge ω.1.vert h ℓ (prefixLengths ω.2 t))
  else none

/-- Predicate asserting that MSVA on sample `ω` is still running after `t` iterations. -/
def msvaRunningAt [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ)
    (ω : MSVASample V E) (t : ℕ) : Prop :=
  ∃ (h : ω.1.vert ∈ G.ends ω.1.edge) (st : MSVAState V E) (ds : List ℤ),
    msvaRun G κ φ ω.1.edge ω.1.vert h ℓ (prefixLengths ω.2 t) = .running st ds

theorem msvaRunningAt_antitone [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ : ℕ} {ω : MSVASample V E}
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h2 : msvaRunningAt G κ φ ℓ ω t₂) :
    msvaRunningAt G κ φ ℓ ω t₁ := by
  obtain ⟨hx, st₂, ds₂, hrun₂⟩ := h2
  have hpre : prefixLengths ω.2 t₂ =
      prefixLengths ω.2 t₁ ++ (List.ofFn fun i : Fin (t₂ - t₁) => ω.2 (t₁ + i.val)) := by
    apply List.ext_getElem
    · simp only [prefixLengths_length, List.length_append, List.length_ofFn]; omega
    · intro k hk1 hk2
      by_cases hk : k < t₁
      · rw [List.getElem_append_left (by simp [prefixLengths_length]; exact hk)]
        simp [prefixLengths]
      · rw [List.getElem_append_right (by simp [prefixLengths_length]; omega)]
        have hsub : t₁ + (k - t₁) = k := by omega
        simp [prefixLengths, hsub]
  unfold msvaRun at hrun₂
  rw [hpre, msvaLoop_append] at hrun₂
  cases h1 : msvaLoop G κ ℓ (msvaInit G κ φ ω.1.edge ω.1.vert hx ℓ) (prefixLengths ω.2 t₁) [] with
  | running st₁ ds₁ => exact ⟨hx, st₁, ds₁, h1⟩
  | done _ _ _ => rw [h1] at hrun₂; simp at hrun₂
  | fail _ => rw [h1] at hrun₂; simp at hrun₂

/-- Number `T(ω) : ℕ∞` of `while`-loop iterations taken by MSVA on sample `ω` before terminating
(i.e. `T(ω) = t` iff MSVA is still running after `t` steps and terminates on step `t + 1`;
`T(ω) = ⊤` if MSVA never terminates). -/
noncomputable def msvaIterCount [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ)
    (ω : MSVASample V E) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ t : ℕ, n = (t : ℕ∞) ∧ msvaRunningAt G κ φ ℓ ω t }

theorem msvaIterCount_ge_iff_of_mem [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ : ℕ} {ω : MSVASample V E}
    (hx : ω.1.vert ∈ G.ends ω.1.edge) (t : ℕ) :
    (t : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω ↔ msvaRunningAt G κ φ ℓ ω t := by
  constructor
  · intro hle
    by_contra hnot
    have hub : ∀ n ∈ { n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ msvaRunningAt G κ φ ℓ ω k },
        n < (t : ℕ∞) := by
      rintro _ ⟨k, rfl, hk⟩
      have hkt : k < t := by
        by_contra hge
        exact hnot (msvaRunningAt_antitone (by omega) hk)
      exact Nat.cast_lt.mpr hkt
    cases t with
    | zero =>
      exact hnot ⟨hx, msvaInit G κ φ ω.1.edge ω.1.vert hx ℓ, [], rfl⟩
    | succ t' =>
      have hub' : ∀ n ∈ { n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ msvaRunningAt G κ φ ℓ ω k },
          n ≤ (t' : ℕ∞) := by
        rintro _ ⟨k, rfl, hk⟩
        have hlt := hub _ ⟨k, rfl, hk⟩
        have hlt' : k < t' + 1 := Nat.cast_lt.mp hlt
        exact Nat.cast_le.mpr (by omega)
      have hsup : msvaIterCount G κ φ ℓ ω ≤ (t' : ℕ∞) := sSup_le hub'
      have hcontra : ((t' + 1 : ℕ) : ℕ∞) ≤ (t' : ℕ∞) := le_trans hle hsup
      have : t' + 1 ≤ t' := Nat.cast_le.mp hcontra
      omega
  · intro hrun
    exact le_sSup ⟨t, rfl, hrun⟩

theorem msvaIterCount_ge_succ_iff [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ : ℕ} {ω : MSVASample V E} (t : ℕ) :
    ((t + 1 : ℕ) : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω ↔ msvaRunningAt G κ φ ℓ ω (t + 1) := by
  by_cases hx : ω.1.vert ∈ G.ends ω.1.edge
  · exact msvaIterCount_ge_iff_of_mem hx (t + 1)
  · constructor
    · intro hle
      have hempty : { n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ msvaRunningAt G κ φ ℓ ω k } = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro k _ ⟨hx', _, _, _⟩; exact hx hx'
      unfold msvaIterCount at hle
      rw [hempty, sSup_empty] at hle
      simp at hle
    · rintro ⟨hx', _, _, _⟩; exact absurd hx' hx

/-- Total elementary step count of one call to MSVA on sample `ω`, including initialization,
all `while`-loop iterations and rollbacks, shifting along the output happy chain `C` (`C.length`),
and scanning up to `κ` colors to augment `End(C)` (`⊤` if MSVA does not terminate). -/
noncomputable def msvaTotalSteps [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ)
    (ω : MSVASample V E) : ℕ∞ :=
  if msvaIterCount G κ φ ℓ ω = ⊤ then ⊤
  else
    match msvaRunAt G κ φ ℓ ω ((msvaIterCount G κ φ ℓ ω).toNat + 1) with
    | some (.done C _ totalSteps) => ((totalSteps + C.length + κ : ℕ) : ℕ∞)
    | _ => ⊤

theorem msvaTotalSteps_of_coe [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ : ℕ} {ω : MSVASample V E} {t : ℕ}
    (hT : msvaIterCount G κ φ ℓ ω = (t : ℕ∞)) :
    msvaTotalSteps G κ φ ℓ ω =
      match msvaRunAt G κ φ ℓ ω (t + 1) with
      | some (.done C _ totalSteps) => ((totalSteps + C.length + κ : ℕ) : ℕ∞)
      | _ => ⊤ := by
  unfold msvaTotalSteps
  simp [hT]

/-! ### Measurability of `msvaRunningAt`, `msvaIterCount`, and `msvaTotalSteps` -/

private def projPrefix (t : ℕ) (ω : MSVASample V E) : MSVAStart V E × (Fin t → ℕ) :=
  (ω.1, fun i : Fin t => ω.2 i.val)

private theorem measurable_projPrefix (t : ℕ) :
    Measurable (projPrefix (V := V) (E := E) t) := by
  refine Measurable.prodMk measurable_fst ?_
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply i.val).comp measurable_snd

private theorem measurableSet_of_factors_projPrefix (t : ℕ)
    {P : MSVAStart V E × (Fin t → ℕ) → Prop} :
    MeasurableSet { ω : MSVASample V E | P (projPrefix t ω) } := by
  -- Every subset of `MSVAStart V E × (Fin t → ℕ)` is a countable union of measurable rectangles
  -- indexed by `f : Fin t → ℕ`.
  let A : Set (MSVAStart V E × (Fin t → ℕ)) := { x | P x }
  have hA : MeasurableSet A := by
    have hdecomp : A = ⋃ f : Fin t → ℕ, ({ s : MSVAStart V E | (s, f) ∈ A } ×ˢ ({f} : Set (Fin t → ℕ))) := by
      ext ⟨s, f⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨f, h, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact hg
    rw [hdecomp]
    refine MeasurableSet.iUnion fun f => MeasurableSet.prod MeasurableSet.of_discrete ?_
    have hsing : ({f} : Set (Fin t → ℕ)) = Set.pi Set.univ fun i : Fin t => ({f i} : Set ℕ) := by
      ext g; simp [funext_iff]
    rw [hsing]
    exact MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete
  exact measurable_projPrefix t hA

theorem measurableSet_msvaRunningAt [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ) :
    MeasurableSet { ω : MSVASample V E | msvaRunningAt G κ φ ℓ ω t } := by
  have hEq : { ω : MSVASample V E | msvaRunningAt G κ φ ℓ ω t } =
      { ω | ∃ (h : (projPrefix t ω).1.vert ∈ G.ends (projPrefix t ω).1.edge)
          (st : MSVAState V E) (ds : List ℤ),
          msvaRun G κ φ (projPrefix t ω).1.edge (projPrefix t ω).1.vert h ℓ
            (List.ofFn (projPrefix t ω).2) = .running st ds } := rfl
  rw [hEq]
  exact measurableSet_of_factors_projPrefix t
    (P := fun p => ∃ (h : p.1.vert ∈ G.ends p.1.edge) (st : MSVAState V E) (ds : List ℤ),
      msvaRun G κ φ p.1.edge p.1.vert h ℓ (List.ofFn p.2) = .running st ds)

theorem measurable_msvaIterCount [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ) :
    Measurable (msvaIterCount G κ φ ℓ) := by
  have hge : ∀ k : ℕ, MeasurableSet { ω : MSVASample V E | (k : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } := by
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      have hEq : { ω | ((k' + 1 : ℕ) : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } =
          { ω | msvaRunningAt G κ φ ℓ ω (k' + 1) } := by
        ext ω; exact msvaIterCount_ge_succ_iff k'
      rw [hEq]
      exact measurableSet_msvaRunningAt G κ φ ℓ (k' + 1)
  have hsing : ∀ n : ℕ∞, MeasurableSet (msvaIterCount G κ φ ℓ ⁻¹' {n}) := by
    intro n
    cases n with
    | top =>
      have hEq : msvaIterCount G κ φ ℓ ⁻¹' {⊤} =
          ⋂ k : ℕ, { ω | (k : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro h k; rw [h]; exact le_top
        · intro h
          cases hT : msvaIterCount G κ φ ℓ ω with
          | top => rfl
          | coe m =>
            have hm := h (m + 1)
            rw [hT] at hm
            have : m + 1 ≤ m := Nat.cast_le.mp hm
            omega
      rw [hEq]
      exact MeasurableSet.iInter hge
    | coe k =>
      have hEq : msvaIterCount G κ φ ℓ ⁻¹' {(k : ℕ∞)} =
          { ω | (k : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } \
          { ω | ((k + 1 : ℕ) : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases hT : msvaIterCount G κ φ ℓ ω with
        | top => simp
        | coe m =>
          simp only [Nat.cast_inj, Nat.cast_le]
          omega
      rw [hEq]
      exact (hge k).diff (hge (k + 1))
  intro s _
  have hs : s = ⋃ n ∈ s, ({n} : Set ℕ∞) := by ext x; simp
  rw [hs, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ => hsing n

theorem measurable_msvaTotalSteps [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ : ℕ) :
    Measurable (msvaTotalSteps G κ φ ℓ) := by
  have hT_meas := measurable_msvaIterCount G κ φ ℓ
  intro s _
  have hdecomp : msvaTotalSteps G κ φ ℓ ⁻¹' s =
      ((msvaIterCount G κ φ ℓ ⁻¹' {⊤}) ∩ { _ω | (⊤ : ℕ∞) ∈ s }) ∪
      ⋃ t : ℕ, ((msvaIterCount G κ φ ℓ ⁻¹' {(t : ℕ∞)}) ∩
        { ω | (match msvaRunAt G κ φ ℓ ω (t + 1) with
               | some (.done C _ totalSteps) => ((totalSteps + C.length + κ : ℕ) : ℕ∞)
               | _ => ⊤) ∈ s }) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    unfold msvaTotalSteps
    cases msvaIterCount G κ φ ℓ ω with
    | top => simp
    | coe t => simp; exact Iff.rfl
  rw [hdecomp]
  refine MeasurableSet.union ?_ ?_
  · refine (hT_meas MeasurableSet.of_discrete).inter ?_
    by_cases hs : (⊤ : ℕ∞) ∈ s
    · simp [hs]
    · simp [hs]
  · refine MeasurableSet.iUnion fun t => ?_
    refine (hT_meas MeasurableSet.of_discrete).inter ?_
    have hfac : { ω : MSVASample V E |
        (match msvaRunAt G κ φ ℓ ω (t + 1) with
         | some (.done C _ totalSteps) => ((totalSteps + C.length + κ : ℕ) : ℕ∞)
         | _ => ⊤) ∈ s } =
        { ω | (match (if h : (projPrefix (t + 1) ω).1.vert ∈ G.ends (projPrefix (t + 1) ω).1.edge then
                  some (msvaRun G κ φ (projPrefix (t + 1) ω).1.edge (projPrefix (t + 1) ω).1.vert h ℓ
                    (List.ofFn (projPrefix (t + 1) ω).2))
                else none) with
               | some (.done C _ totalSteps) => ((totalSteps + C.length + κ : ℕ) : ℕ∞)
               | _ => ⊤) ∈ s } := rfl
    rw [hfac]
    exact measurableSet_of_factors_projPrefix (t + 1)
      (P := fun p => (match (if h : p.1.vert ∈ G.ends p.1.edge then
          some (msvaRun G κ φ p.1.edge p.1.vert h ℓ (List.ofFn p.2))
        else none) with
       | some (.done C _ totalSteps) => ((totalSteps + C.length + κ : ℕ) : ℕ∞)
       | _ => ⊤) ∈ s)

/-! ### Support and exact tail probability formula -/

/-- Full support of `msvaMeasure G φ ℓ`: valid starting pair and all truncation lengths in
`[ℓ, 2ℓ - 1]`. -/
def validSampleSet [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (φ : E → Option ℕ) (ℓ : ℕ) : Set (MSVASample V E) :=
  { ω : MSVASample V E |
    (ω.1.edge, ω.1.vert) ∈ orientedUncolored G φ ∧ ∀ i : ℕ, ω.2 i ∈ Finset.Ico ℓ (2 * ℓ) }

theorem msvaMeasure_validSampleSet_compl [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {ℓ : ℕ}
    (hU : 1 ≤ (G.uncolored φ).card) (hℓ : 1 ≤ ℓ) :
    msvaMeasure G φ ℓ (validSampleSet G φ ℓ)ᶜ = 0 := by
  have hS : (startFinset G φ).Nonempty := by
    rw [← Finset.card_pos, card_startFinset]; omega
  have hI : (Finset.Ico ℓ (2 * ℓ)).Nonempty := by
    rw [← Finset.card_pos, Nat.card_Ico]; omega
  have : IsProbabilityMeasure (Measure.uniformOfFinset (startFinset G φ)) :=
    isProbabilityMeasure_uniformOfFinset hS
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Ico ℓ (2 * ℓ))) :=
    isProbabilityMeasure_uniformOfFinset hI
  have : IsProbabilityMeasure (msvaMeasure G φ ℓ) := isProbabilityMeasure_msvaMeasure hU hℓ
  have hcompl : (validSampleSet G φ ℓ)ᶜ =
      ((startFinset G φ : Set (MSVAStart V E))ᶜ ×ˢ Set.univ) ∪
      ⋃ i : ℕ, (Set.univ ×ˢ Set.pi ({i} : Finset ℕ) (fun _ => (Finset.Ico ℓ (2 * ℓ) : Set ℕ)ᶜ)) := by
    ext ω
    simp only [validSampleSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall,
      Set.mem_union, Set.mem_prod, Finset.mem_coe, mem_startFinset, Set.mem_univ, and_true,
      Set.mem_iUnion, true_and, Set.mem_pi, Finset.mem_singleton, forall_eq]
    tauto
  rw [hcompl]
  have h1 : msvaMeasure G φ ℓ ((startFinset G φ : Set (MSVAStart V E))ᶜ ×ˢ Set.univ) = 0 := by
    unfold msvaMeasure
    rw [Measure.prod_prod, Measure.uniformOfFinset_apply]
    simp
  have h2 : ∀ i : ℕ, msvaMeasure G φ ℓ
      (Set.univ ×ˢ Set.pi ({i} : Finset ℕ) (fun _ => (Finset.Ico ℓ (2 * ℓ) : Set ℕ)ᶜ)) = 0 := by
    intro i
    unfold msvaMeasure
    rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    simp only [Finset.prod_singleton, Measure.uniformOfFinset_apply]
    simp
  have hle : msvaMeasure G φ ℓ (((startFinset G φ : Set (MSVAStart V E))ᶜ ×ˢ Set.univ) ∪
      ⋃ i : ℕ, (Set.univ ×ˢ Set.pi ({i} : Finset ℕ) (fun _ => (Finset.Ico ℓ (2 * ℓ) : Set ℕ)ᶜ))) ≤ 0 := by
    calc _ ≤ msvaMeasure G φ ℓ ((startFinset G φ : Set (MSVAStart V E))ᶜ ×ˢ Set.univ) +
            msvaMeasure G φ ℓ (⋃ i : ℕ, (Set.univ ×ˢ Set.pi ({i} : Finset ℕ)
              (fun _ => (Finset.Ico ℓ (2 * ℓ) : Set ℕ)ᶜ))) := measure_union_le _ _
      _ ≤ 0 + ∑' i : ℕ, msvaMeasure G φ ℓ (Set.univ ×ˢ Set.pi ({i} : Finset ℕ)
            (fun _ => (Finset.Ico ℓ (2 * ℓ) : Set ℕ)ᶜ)) := by
          rw [h1]; exact add_le_add_right (measure_iUnion_le _) 0
      _ = 0 := by rw [zero_add, ENNReal.tsum_eq_zero.mpr h2]
  exact nonpos_iff_eq_zero.mp hle

theorem ae_validSampleSet [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {ℓ : ℕ}
    (hU : 1 ≤ (G.uncolored φ).card) (hℓ : 1 ≤ ℓ) :
    ∀ᵐ ω ∂(msvaMeasure G φ ℓ), ω ∈ validSampleSet G φ ℓ := by
  rw [ae_iff]
  exact msvaMeasure_validSampleSet_compl hU hℓ

/-- Cylinder box corresponding to a single finite input `I = ((e, x), f) ∈ allInputs G φ ℓ t`. -/
private def inputBox (t : ℕ) (I : (E × V) × (Fin t → ℕ)) : Set (MSVASample V E) :=
  ({MSVAStart.mk I.1.1 I.1.2} : Set (MSVAStart V E)) ×ˢ
    Set.pi (Finset.range t) (fun i => if h : i < t then {I.2 ⟨i, h⟩} else Set.univ)

private theorem msvaMeasure_inputBox [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {ℓ t : ℕ}
    (hU : 1 ≤ (G.uncolored φ).card) (hℓ : 1 ≤ ℓ)
    {I : (E × V) × (Fin t → ℕ)} (hI : I ∈ allInputs G φ ℓ t) :
    msvaMeasure G φ ℓ (inputBox t I) =
      ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
  have hS : (startFinset G φ).Nonempty := by
    rw [← Finset.card_pos, card_startFinset]; omega
  have hIco : (Finset.Ico ℓ (2 * ℓ)).Nonempty := by
    rw [← Finset.card_pos, Nat.card_Ico]; omega
  have : IsProbabilityMeasure (Measure.uniformOfFinset (startFinset G φ)) :=
    isProbabilityMeasure_uniformOfFinset hS
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Ico ℓ (2 * ℓ))) :=
    isProbabilityMeasure_uniformOfFinset hIco
  rw [allInputs, Finset.mem_product, Fintype.mem_piFinset] at hI
  obtain ⟨h1, h2⟩ := hI
  unfold msvaMeasure inputBox
  rw [Measure.prod_prod]
  have hstart_mem : MSVAStart.mk I.1.1 I.1.2 ∈ startFinset G φ := mem_startFinset.mpr h1
  rw [Measure.uniformOfFinset_apply_singleton_of_mem hstart_mem, card_startFinset]
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have hprod : ∏ i ∈ Finset.range t,
      (Measure.uniformOfFinset (Finset.Ico ℓ (2 * ℓ)))
        (if h : i < t then {I.2 ⟨i, h⟩} else Set.univ) =
      ((ℓ ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
    have hterm : ∀ i ∈ Finset.range t,
        (Measure.uniformOfFinset (Finset.Ico ℓ (2 * ℓ)))
          (if h : i < t then {I.2 ⟨i, h⟩} else Set.univ) = (ℓ : ℝ≥0∞)⁻¹ := by
      intro i hi
      have hilt : i < t := Finset.mem_range.mp hi
      rw [dite_eq_left_of_eq_true (eq_true hilt)]
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (h2 ⟨i, hilt⟩), Nat.card_Ico]
      have hsub : 2 * ℓ - ℓ = ℓ := by omega
      rw [hsub]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      ← ENNReal.inv_pow, Nat.cast_pow]
  rw [hprod, ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul]

/-- Exact tail probability of `msvaIterCount`: for every `t : ℕ`,
`Pr[T ≥ t | φ] = |ℐ^(t)| / (2 λ ℓ^t)`. -/
theorem msvaMeasure_iterCount_ge_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ : ℕ}
    (hU : 1 ≤ (G.uncolored φ).card) (hℓ : 1 ≤ ℓ) (t : ℕ) :
    msvaMeasure G φ ℓ { ω | (t : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } =
      ((runningInputs G κ φ ℓ t).card : ℝ≥0∞) /
        ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ≥0∞) := by
  let S : Set (MSVASample V E) := ⋃ I ∈ runningInputs G κ φ ℓ t, inputBox (V := V) (E := E) t I
  have hS_meas : msvaMeasure G φ ℓ S =
      ((runningInputs G κ φ ℓ t).card : ℝ≥0∞) /
        ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ≥0∞) := by
    have hdisj : Set.PairwiseDisjoint (runningInputs G κ φ ℓ t : Set ((E × V) × (Fin t → ℕ)))
        (inputBox (V := V) (E := E) t) := by
      intro I₁ _ I₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      apply hne
      simp only [inputBox, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi] at h1 h2
      have hfst : I₁.1 = I₂.1 := by
        have h := h1.1.symm.trans h2.1
        exact Prod.ext (congrArg MSVAStart.edge h) (congrArg MSVAStart.vert h)
      have hsnd : I₁.2 = I₂.2 := by
        funext i
        have hi1 := h1.2 i.val (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        have hi2 := h2.2 i.val (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)] at hi1 hi2
        exact (Set.mem_singleton_iff.mp hi1).symm.trans (Set.mem_singleton_iff.mp hi2)
      exact Prod.ext hfst hsnd
    have hbox_meas : ∀ I ∈ runningInputs G κ φ ℓ t, MeasurableSet (inputBox (V := V) (E := E) t I) := by
      intro I _
      exact MeasurableSet.prod MeasurableSet.of_discrete
        (MeasurableSet.pi (Finset.countable_toSet (Finset.range t)) fun _ _ => MeasurableSet.of_discrete)
    rw [measure_biUnion_finset hdisj hbox_meas]
    have hterm : ∀ I ∈ runningInputs G κ φ ℓ t,
        msvaMeasure G φ ℓ (inputBox (V := V) (E := E) t I) =
          ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
      intro I hI
      obtain ⟨he, hnone, hx, hls, _⟩ := mem_runningInputs.mp hI
      exact msvaMeasure_inputBox hU hℓ (mem_allInputs.mpr ⟨he, hnone, hx, hls⟩)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul,
      mul_comm]
  rw [← hS_meas]
  have hae : ({ ω | (t : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } : Set (MSVASample V E)) =ᵐ[msvaMeasure G φ ℓ] S := by
    filter_upwards [ae_validSampleSet hU hℓ] with ω hω
    apply propext
    simp only [S, Set.mem_iUnion, exists_prop]
    have ⟨he, hnone, hx⟩ := mem_orientedUncolored.mp hω.1
    rw [msvaIterCount_ge_iff_of_mem hx t]
    let I : (E × V) × (Fin t → ℕ) := ((ω.1.edge, ω.1.vert), fun i : Fin t => ω.2 i.val)
    have hω_box : ω ∈ inputBox (V := V) (E := E) t I := by
      simp only [inputBox, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi]
      refine ⟨rfl, fun i hi => ?_⟩
      have hilt : i < t := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      rw [dite_eq_left_of_eq_true (eq_true hilt)]
      rfl
    constructor
    · intro hrun
      obtain ⟨hx', st, ds, hmsva⟩ := hrun
      refine ⟨I, ?_, hω_box⟩
      rw [mem_runningInputs]
      exact ⟨he, hnone, hx, fun i => Finset.mem_Ico.mp (hω.2 i.val), st, ds,
        by simpa [I, prefixLengths] using hmsva⟩
    · rintro ⟨J, hJ, hωJ⟩
      have hIJ : I = J := by
        simp only [inputBox, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi] at hωJ
        have h1 : I.1 = J.1 :=
          Prod.ext (congrArg MSVAStart.edge hωJ.1) (congrArg MSVAStart.vert hωJ.1)
        have h2 : I.2 = J.2 := by
          funext i
          have hi := hωJ.2 i.val (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
          rw [dite_eq_left_of_eq_true (eq_true i.isLt)] at hi
          exact Set.mem_singleton_iff.mp hi
        exact Prod.ext h1 h2
      rw [← hIJ, mem_runningInputs] at hJ
      obtain ⟨_, _, _, _, st, ds, hmsva⟩ := hJ
      exact ⟨hx, st, ds, by simpa [I, prefixLengths] using hmsva⟩
  exact measure_congr hae

end Vizing.MSVA
