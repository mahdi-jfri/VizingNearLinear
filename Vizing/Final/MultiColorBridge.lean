module

public import Vizing.Final.MultiInterfaces
public import Vizing.Final.SubroutineBridges
public import Vizing.MultiConstruct.Main

/-!
# Multigraph subroutine bridges (`multi7` Lemma A.7 & `multi8` Lemma A.8 / Lemma 10.1)

This file plugs the verified multigraph `Construct-U-Fans` model (`Vizing/MultiConstruct/Main.lean`,
Lemma A.7) into `MultiConstructUFansAlgo` and specializes the unified Section 8 sequential bridges
(`Vizing/Final/SubroutineBridges.lean`, single `(constAct, constIter) = (10, 780)` split,
`colorDenom = 864`, `constSucc = 2`, `colorUFansConstUf 10 780 2 = 6250`) to loopless multigraphs
at palette size `κ = G.maxDeg + G.maxMult`:

* `lemma_A_7_meets_interface` and `multiConstructUFansAlgoOfMulti7`: multigraph `Construct-U-Fans`
  bridge from `EdgeGraph.lemma_A_7_all` (`cufDenom = 18`, `constCuf = 718`).
* `colorUFansSeq_multi_meets_interface`: deterministic `ExtendsTo` progress (`⌈|U₀| / 864⌉`) and
  `(10, 780)` cost bound for valid terminated runs of `EdgeGraph.colorUFansSeqRunK`.
* `colorUFansSeq_multi_to_lemma_10_1_tail_iters`: connects `EdgeGraph.colorUFansSeqRun_specK` at
  `(G.maxDeg, G.maxDeg + G.maxMult)` to `colorUFansT0 10 780` and `colorUFans_tail_iters_ge`.
* `lemma_10_1_multi_exact_meets_interface`: wraps `EdgeGraph.lemma_10_1_multi_exact` on
  `U : Finset (UComponent V E)` for the paper's uniform sequential run (`colorUFansSeqStateAt` /
  `colorUFansSeqTotalSteps`), giving a.s. termination, `ExtendsTo` progress `⌈|U| / 864⌉`,
  expected steps `≤ 6250 · m`, and exponential tails `exp(-δ |U| / 100)` and
  `exp(-δ λ / (100 · cufDenom))`.
* `multiPrimeUFansCountingOfMulti8` and `multiColorUFansAlgoOfMulti8`: construct
  `PrimeUFansCounting` and the universal `MultiColorUFansAlgo V E` from `colorUFansSeqStepK`.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Multigraph `Construct-U-Fans` bridge (`multi7`, Lemma A.7) -/

section Multi7Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Direct wrapper showing `EdgeGraph.lemma_A_7_all` (`Vizing/MultiConstruct/Main.lean`) satisfies
the exact postcondition of `MultiConstructUFansAlgo.spec` with `cufDenom = 18` and
`constCuf = 718`. -/
theorem lemma_A_7_meets_interface {G : EdgeGraph V E}
    {clrs : EdgeGraph.MultiMissingColorsOracle V E}
    (hclrs : G.IsMultiMissingColorsOracle (G.maxDeg + G.maxMult) G.maxMult clrs)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ) :
    let res := G.multiConstructUFans (G.maxDeg + G.maxMult) G.maxMult clrs χ (G.uncolored χ)
    let U := EdgeGraph.uFanCollection res.U
    let lam := (G.uncolored χ).card
    let lam' := (G.uncolored res.χ).card
    G.IsPartialColoring (G.maxDeg + G.maxMult) res.χ ∧
    lam' ≤ lam ∧
    G.IsSeparable (G.maxDeg + G.maxMult) res.χ U ∧
    IsUFanOnly U ∧
    (ceilDiv lam 18 ≤ lam - lam' ∨ ceilDiv lam 18 ≤ U.card) ∧
    res.steps + res.U.card ≤ 718 * (G.edges.card + G.maxDeg * lam + 1) := by
  have h := G.lemma_A_7_all hclrs hχ
  refine ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, ?_, le_trans h.2.2.2.2.2 (by omega)⟩
  rcases h.2.2.2.2.1 with h1 | h2
  · exact Or.inl ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mpr h1)
  · exact Or.inr ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mpr h2)

/-- **Universal `MultiConstructUFansAlgo V E` built directly from `multi7`'s Lemma A.7
(`EdgeGraph.multiConstructUFans`, `Vizing/MultiConstruct/Main.lean`).**

Runs `EdgeGraph.multiConstructUFans` with `G.maxDeg + G.maxMult` colors on all uncolored edges,
using a missing-color oracle from `EdgeGraph.exists_multiMissingColorsOracle`, with
`cufDenom = 18` and `constCuf = 718`. -/
noncomputable def multiConstructUFansAlgoOfMulti7 : MultiConstructUFansAlgo V E where
  cufDenom := 18
  cufDenom_pos := by omega
  constCuf := 718
  constCuf_pos := by omega
  run G χ :=
    let hκ : ∀ x : V, G.deg x + G.maxMult ≤ G.maxDeg + G.maxMult := fun x =>
      Nat.add_le_add_right (G.deg_le_maxDeg x) G.maxMult
    let clrs := (G.exists_multiMissingColorsOracle hκ).choose
    let res := G.multiConstructUFans (G.maxDeg + G.maxMult) G.maxMult clrs χ (G.uncolored χ)
    (res.χ, EdgeGraph.uFanCollection res.U, res.steps + res.U.card)
  spec G χ hχ := by
    have hκ : ∀ x : V, G.deg x + G.maxMult ≤ G.maxDeg + G.maxMult := fun x =>
      Nat.add_le_add_right (G.deg_le_maxDeg x) G.maxMult
    have hclrs : G.IsMultiMissingColorsOracle (G.maxDeg + G.maxMult) G.maxMult
        (G.exists_multiMissingColorsOracle hκ).choose :=
      (G.exists_multiMissingColorsOracle hκ).choose_spec
    exact lemma_A_7_meets_interface hclrs hχ

end Multi7Bridge

/-! ### Multigraph specializations (`κ = G.maxDeg + G.maxMult`) of the unified Section 8 bridges -/

section Multi8Bridges

variable {V E : Type*}

/-- Multigraph specialization (`κ = G.maxDeg + G.maxMult`) of
`colorUFansSeq_meets_interface_kappa` (`(constAct, constIter) = (10, 780)`, `colorDenom = 864`). -/
theorem colorUFansSeq_multi_meets_interface [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀)
    (hU₀ : G.IsSeparableUFans (G.maxDeg + G.maxMult) χ₀ U₀)
    (hlam : 1 ≤ U₀.card)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoicesK G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices)
    (hdone : ¬ (G.colorUFansSeqRunK G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).active
        G.maxDeg U₀.card) :
    let st' := G.colorUFansSeqRunK G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices
    let steps := st'.detSteps + st'.primeSteps
    (∃ C ⊆ G.uncolored χ₀, G.ExtendsTo (G.maxDeg + G.maxMult) χ₀ st'.prime.coloring C ∧
      ceilDiv U₀.card 864 ≤ C.card) ∧
    U₀.card * steps ≤ U₀.card * (10 * G.edges.card) + choices.length * (780 * G.edges.card) := by
  have hmult : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  exact colorUFansSeq_meets_interface_kappa (Nat.le_add_right _ _) (by omega)
    pickColors hpcol pickFan hpick hχ₀ hU₀ hlam hval hdone

/-- Multigraph specialization (`κ = G.maxDeg + G.maxMult`) of
`colorUFansSeq_to_lemma_10_1_tail_iters_kappa`. -/
theorem colorUFansSeq_multi_to_lemma_10_1_tail_iters [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀)
    (hU₀ : G.IsSeparableUFans (G.maxDeg + G.maxMult) χ₀ U₀)
    (hlam : 1 ≤ U₀.card)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoicesK G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices)
    (hdone : ¬ (G.colorUFansSeqRunK G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).active
        G.maxDeg U₀.card)
    {δ : ℝ} (hδ : 0 < δ)
    (hExceed : (1 + δ) * (2 * colorUFansT0 10 780 G.edges.card U₀.card U₀.card) ≤
      (((G.colorUFansSeqRunK G.maxDeg (G.maxDeg + G.maxMult) U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).detSteps +
        (G.colorUFansSeqRunK G.maxDeg (G.maxDeg + G.maxMult) U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).primeSteps : ℕ) : ℝ)) :
    (1 + δ) * (8 * (U₀.card : ℝ)) ≤ (choices.length : ℝ) := by
  have hmult : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  exact colorUFansSeq_to_lemma_10_1_tail_iters_kappa (Nat.le_add_right _ _) (by omega)
    pickColors hpcol pickFan hpick hχ₀ hU₀ hlam hval hdone hδ hExceed

/-- Multigraph specialization (`κ = G.maxDeg + G.maxMult`) of `lemma_10_1_kappa_meets_interface`,
directly wrapping `EdgeGraph.lemma_10_1_multi_exact` on the paper's uniform sequential run. -/
theorem lemma_10_1_multi_exact_meets_interface [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀)
    (hsep : G.IsSeparable (G.maxDeg + G.maxMult) χ₀ U) (hfans : IsUFanOnly U)
    (hlam : 1 ≤ U.card)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀)
    {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i ω).active G.maxDeg (extractUFans U).card →
      choice i ω ∈
        (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω).prime.ufans)
    (hstate_meas : ∀ i st, MeasurableSet[ℱ i]
      {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st})
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)]
      (G.colorUFansSeqSuccAt G.maxDeg (G.maxDeg + G.maxMult) (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i))
    (hunif : ∀ i A, MeasurableSet[ℱ i] A → ∀ st : EdgeGraph.ColorUFansSeqState V E,
      st.active G.maxDeg (extractUFans U).card → ∀ S ⊆ st.prime.ufans,
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st} ∩ {ω | choice i ω ∈ S}) *
        (st.prime.ufans.card : ℝ) =
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st}) * (S.card : ℝ)) :
    let U₀ := extractUFans U
    let state := G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let stopTime := G.colorUFansSeqStopTime G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let totalSteps := G.colorUFansSeqTotalSteps G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let T₀ : ℝ := 6250 * (G.edges.card : ℝ)
    P {ω | stopTime ω = ⊤} = 0 ∧
    (∀ ω (h : ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card),
      let st := state (Nat.find h) ω
      st.colored ⊆ G.uncolored χ₀ ∧
      G.ExtendsTo (G.maxDeg + G.maxMult) χ₀ st.prime.coloring st.colored ∧
      ceilDiv U.card 864 ≤ st.colored.card) ∧
    ∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal T₀ ∧
    (∀ δ : ℝ, 0 < δ →
      P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
        Real.exp (-(δ * (U.card : ℝ) / 100))) ∧
    (∀ {lam cufDenom : ℕ}, 1 ≤ cufDenom → ceilDiv lam cufDenom ≤ U.card →
      ∀ δ : ℝ, 0 < δ →
        P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
          Real.exp (-(δ * (lam : ℝ) / ((100 * cufDenom : ℕ) : ℝ)))) := by
  have hmult : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  exact lemma_10_1_kappa_meets_interface (Nat.le_add_right _ _) (by omega)
    pickColors hpcol pickFan hpick hχ₀ hsep hfans hlam ℱ hvalid hstate_meas hX_meas hunif

end Multi8Bridges

/-! ### Universal `MultiColorUFansAlgo V E` built directly from `multi8` -/

section MultiColorUFansInstance

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Construct `PrimeUFansCounting V E 780 G.edges.card U.card` for loopless multigraphs directly
from `primeUFansCountingOfSec8K` at `κ = G.maxDeg + G.maxMult`. -/
noncomputable def multiPrimeUFansCountingOfMulti8
    {G : EdgeGraph V E} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    (hsep : G.IsSeparable (G.maxDeg + G.maxMult) χ U) (hfans : IsUFanOnly U)
    (hUpos : 1 ≤ U.card) :
    PrimeUFansCounting V E 780 G.edges.card U.card :=
  primeUFansCountingOfSec8K (Nat.le_add_right _ _) (by have := G.maxMult_le_maxDeg; omega)
    hχ hsep hfans hUpos

/-- **Universal `MultiColorUFansAlgo V E` built directly from `multi8`'s `colorUFansSeqStepK`.**

Uses the single unified Section 8 split `colorDenom = 864`, `constAct = 10`, `constIter = 780`,
`constSucc = 2` (so `colorUFansConstUf 10 780 2 = 6250`, matching `EdgeGraph.lemma_10_1_multi_exact`'s
`T₀ = 6250 · m` identically), and `succBound _ lamFans = lamFans`.

**Trace device:** `run` calls `seqRunDriven` on `choice = (B, ρ)`. On every terminating trace of
length `≤ B` it agrees identically with the paper's sequential run `EdgeGraph.colorUFansSeqRunK`
(`seqRunDriven_eq_colorUFansSeqRunK`); it differs ONLY if still active after `B` steps, where it
switches to picking a good u-fan so `run` is total. Every probabilistic statement in `Vizing/Final/`
refers directly to the paper's uniform run (`colorUFansSeqStateAt` / `colorUFansSeqRunK`). -/
noncomputable def multiColorUFansAlgoOfMulti8 : MultiColorUFansAlgo V E where
  Choice := ℕ × (ℕ → ℕ)
  colorDenom := 864
  constAct := 10
  constIter := 780
  constSucc := 2
  colorDenom_pos := by omega
  constAct_pos := by omega
  constIter_pos := by omega
  constSucc_pos := by omega
  succBound _ lamFans := lamFans
  succBound_le _ _ := by omega
  run G χ U choice :=
    let κ := G.maxDeg + G.maxMult
    let U₀ := extractUFans U
    let pickColors : (E → Option ℕ) → ℕ × ℕ := fun χ' => G.twoLeastCommon κ χ'
    let pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E := fun _ hΦ => hΦ.choose
    let hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ := fun _ hΦ => hΦ.choose_spec
    let st₀ := EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ U₀
    let res := seqRunDriven G G.maxDeg κ U₀.card pickColors pickFan hpick
      choice.1 choice.2 (choice.1 + U₀.card) 0 st₀
    (res.1.prime.coloring, res.2, res.1.detSteps + res.1.primeSteps)
  spec G χ U choice hχ hsep hfans hUpos :=
    seqRunDriven_meets_specK (Nat.le_add_right _ _) (by have := G.maxMult_le_maxDeg; omega)
      choice hχ hsep hfans hUpos
  primeCounting G χ U hχ hsep hfans hUpos :=
    ⟨multiPrimeUFansCountingOfMulti8 hχ hsep hfans hUpos⟩

end MultiColorUFansInstance

end Vizing
