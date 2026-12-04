module

public import Vizing.ConstructUFans.Main
public import Vizing.ColorUFans.MultiLemma10_1
public import Vizing.Final.Interfaces
public import Vizing.Final.ExtendToArith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridges plugging Section 7 (`Construct-U-Fans`) and Section 8 (`Color-U-Fans`) into Section 10

This file connects the Section 7 model (`Vizing/ConstructUFans/Main.lean`, Algorithm 4 and
Lemma 6.2) and the Section 8 sequential model (`Vizing/ColorUFans/`, Algorithms 6–8, Lemma 6.3,
and Lemma 10.1) to the Section 10 interfaces and arithmetic in `Vizing/Final/`, using ONE unified
Section 8 cost split `(constAct = 10, constIter = 780)` (`colorDenom = 864`, `constSucc = 2`,
giving `colorUFansConstUf 10 780 2 = 6250` matching `EdgeGraph.lemma_10_1_multi`'s `T₀ = 6250 · m`)
derived once for general palette size `κ` (`G.maxDeg ≤ κ ≤ 2 · G.maxDeg`) and specialized to both
simple graphs (`κ = G.maxDeg + 1`) here and loopless multigraphs (`κ = G.maxDeg + G.maxMult`) in
`Vizing/Final/MultiColorBridge.lean`:

* **`lemma_6_2_meets_interface`** and **`constructUFansAlgoOfSec7`**: Section 7 (`Construct-U-Fans`)
  bridge into `ConstructUFansAlgo V E` (`constCuf = 390`).
* **`asUComponents_extractUFans`** and **`isSeparableUFans_extractUFans`**: convert between
  `IsSeparable κ χ U ∧ IsUFanOnly U` and `IsSeparableUFans κ χ (extractUFans U)`.
* **`colorUFansSeq_meets_interface_kappa`**: general-`κ` deterministic bridge from
  `EdgeGraph.colorUFansSeqRun_specK` to the `ExtendsTo` progress (`⌈|U| / 864⌉`) and `(10, 780)`
  cost bound.
* **`colorUFansSeq_to_lemma_10_1_tail_iters_kappa`** and **`colorUFansSeq_to_lemma_10_1_tail_iters`**:
  connect `EdgeGraph.colorUFansSeqRun_specK` to `colorUFansT0 10 780` and `colorUFans_tail_iters_ge`.
* **`lemma_10_1_kappa_meets_interface`** and **`lemma_10_1_simple_meets_interface`**: wrap
  `EdgeGraph.lemma_10_1_multi` on `U : Finset (UComponent V E)` for the paper's actual uniform
  sequential run (`colorUFansSeqStateAt` / `colorUFansSeqTotalSteps`), giving a.s. termination,
  `ExtendsTo` progress `⌈|U| / 864⌉`, expected steps `≤ 6250 · m`, and exponential tails
  `exp(-δ |U| / 100)` and `exp(-δ λ / (100 · cufDenom))`.
* **`primeUFansCountingOfSec8K`**, **`seqRunDriven`**, **`seqRunDriven_eq_colorUFansSeqRunK`**,
  **`seqRunDriven_meets_specK`**, and **`colorUFansAlgoOfSec8`**: build `PrimeUFansCounting` and
  the universal simple-graph `ColorUFansAlgo V E` from `colorUFansSeqStepK`.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Plugging in `Construct-U-Fans` (Section 7, Lemma 6.2) -/

section Sec7Bridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Direct wrapper showing `EdgeGraph.lemma_6_2_all` (`Vizing/ConstructUFans/Main.lean`) satisfies
the exact postcondition of `ConstructUFansAlgo.spec`. -/
theorem lemma_6_2_meets_interface {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {mc : EdgeGraph.MissingColorOracle V E}
    (hmc : G.IsMissingColorOracle (G.maxDeg + 1) mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ) :
    let res := G.constructUFans (G.maxDeg + 1) mc χ (G.uncolored χ)
    let U := EdgeGraph.uFanCollection res.U
    let lam := (G.uncolored χ).card
    let lam' := (G.uncolored res.χ).card
    G.IsPartialColoring (G.maxDeg + 1) res.χ ∧
    lam' ≤ lam ∧
    G.IsSeparable (G.maxDeg + 1) res.χ U ∧
    IsUFanOnly U ∧
    (ceilDiv lam 18 ≤ lam - lam' ∨ ceilDiv lam 18 ≤ U.card) ∧
    res.steps + res.U.card ≤ 390 * (G.edges.card + G.maxDeg * lam + 1) := by
  have h := G.lemma_6_2_all hsimp hmc hχ
  refine ⟨h.1, h.2.2.2.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.2⟩
  rcases h.2.2.2.2.1 with h1 | h2
  · exact Or.inl ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mpr h1)
  · exact Or.inr ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mpr h2)

/-- **Construct `ConstructUFansAlgo V E` from Algorithm 4 (`EdgeGraph.constructUFans`, Lemma 6.2).**

Runs `EdgeGraph.constructUFans` with `G.maxDeg + 1` colors on all uncolored edges, with a
missing-color oracle from `EdgeGraph.exists_missingColorOracle`, and charges `res.U.card` steps to
extract the u-fans from `res.U`. -/
noncomputable def constructUFansAlgoOfSec7 : ConstructUFansAlgo V E where
  constCuf := 390
  constCuf_pos := by omega
  run G χ :=
    let hκ : ∀ x : V, G.deg x + 1 ≤ G.maxDeg + 1 := fun x =>
      Nat.succ_le_succ (G.deg_le_maxDeg x)
    let mc := (G.exists_missingColorOracle hκ).choose
    let res := G.constructUFans (G.maxDeg + 1) mc χ (G.uncolored χ)
    (res.χ, EdgeGraph.uFanCollection res.U, res.steps + res.U.card)
  spec G χ hsimp hχ := by
    have hκ : ∀ x : V, G.deg x + 1 ≤ G.maxDeg + 1 := fun x =>
      Nat.succ_le_succ (G.deg_le_maxDeg x)
    have hmc : G.IsMissingColorOracle (G.maxDeg + 1) (G.exists_missingColorOracle hκ).choose :=
      (G.exists_missingColorOracle hκ).choose_spec
    exact lemma_6_2_meets_interface hsimp hmc hχ

end Sec7Bridge

/-! ### Unified Section 8 bridges (`(constAct, constIter) = (10, 780)`, general `κ`) -/

section Sec8UnifiedBridge

variable {V E : Type*}

/-- For any u-fan-only collection `U : Finset (UComponent V E)`, `asUComponents (extractUFans U) = U`. -/
theorem asUComponents_extractUFans [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} (hfans : IsUFanOnly U) :
    EdgeGraph.asUComponents (extractUFans U) = U := by
  ext g
  constructor
  · intro hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    exact mem_extractUFans.mp hf
  · intro hg
    obtain ⟨f, rfl⟩ := hfans g hg
    exact EdgeGraph.mem_asUComponents.mpr (mem_extractUFans.mpr hg)

/-- Convert `IsSeparable κ χ U ∧ IsUFanOnly U` into `IsSeparableUFans κ χ (extractUFans U)`. -/
theorem isSeparableUFans_extractUFans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hsep : G.IsSeparable κ χ U) (hfans : IsUFanOnly U) :
    G.IsSeparableUFans κ χ (extractUFans U) := by
  unfold EdgeGraph.IsSeparableUFans
  rwa [asUComponents_extractUFans hfans]

/-- **Unified deterministic bridge from `EdgeGraph.colorUFansSeqRun_specK` (single `(10, 780)` split):**
every valid terminated sequential run of `colorUFansSeqRunK` at `(G.maxDeg, κ)` with
`G.maxDeg ≤ κ ≤ 2 * G.maxDeg` satisfies the `ExtendsTo` progress (`⌈|U₀| / 864⌉`) and the
`(constAct = 10, constIter = 780)` cost bound. -/
theorem colorUFansSeq_meets_interface_kappa [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} (hΔκ : G.maxDeg ≤ κ) (hκ2Δ : κ ≤ 2 * G.maxDeg)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparableUFans κ χ₀ U₀)
    (hlam : 1 ≤ U₀.card)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoicesK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices)
    (hdone : ¬ (G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).active G.maxDeg U₀.card) :
    let st' := G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices
    let steps := st'.detSteps + st'.primeSteps
    (∃ C ⊆ G.uncolored χ₀, G.ExtendsTo κ χ₀ st'.prime.coloring C ∧ ceilDiv U₀.card 864 ≤ C.card) ∧
    U₀.card * steps ≤ U₀.card * (10 * G.edges.card) + choices.length * (780 * G.edges.card) := by
  have hΔ : 2 ≤ G.maxDeg := hU₀.two_le_maxDeg (Finset.card_pos.mp (by omega))
  have hm : 2 * U₀.card ≤ G.edges.card := hU₀.two_mul_card_le
  have hinit := G.colorUFansSeqInit_invK hΔ pickColors hpcol hχ₀ hU₀ hlam
  have hrun := G.colorUFansSeqRun_specK hΔ le_rfl hΔκ hκ2Δ hm hlam
    pickColors hpcol pickFan hpick hinit hval
  set st' := G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
    (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices
  obtain ⟨hext, hsub, h864, _, _⟩ :=
    (G.colorUFansSeq_step_specK hΔ le_rfl hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick
      hrun.1).2 hdone
  have hst := (hrun.2.2.2.2 hdone).2.2
  simp only [EdgeGraph.colorUFansSeqInit, Nat.add_zero] at hst
  have hdiv : U₀.card * (G.edges.card / U₀.card) ≤ G.edges.card := Nat.mul_div_le _ _
  refine ⟨⟨st'.colored, hsub, hext, (ceilDiv_le_iff (by omega : 1 ≤ 864)).mpr h864⟩, ?_⟩
  calc U₀.card * (st'.detSteps + st'.primeSteps)
      ≤ U₀.card * (10 * G.edges.card + choices.length * (780 * (G.edges.card / U₀.card))) :=
        Nat.mul_le_mul_left U₀.card hst
    _ = U₀.card * (10 * G.edges.card) +
          choices.length * (780 * (U₀.card * (G.edges.card / U₀.card))) := by ring
    _ ≤ U₀.card * (10 * G.edges.card) + choices.length * (780 * G.edges.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 780 hdiv)) _

/-- **Unified bridge from `EdgeGraph.colorUFansSeqRun_specK` to `colorUFans_tail_iters_ge`
(general `κ`, single `(10, 780)` split):**
any terminated sequential trace whose total steps `st'.detSteps + st'.primeSteps` reach
`(1 + δ) · 2 T₀` (with `T₀ = colorUFansT0 10 780 G.edges.card U₀.card U₀.card = 3130 · m`) executes
at least `(1 + δ) · (8 · U₀.card)` `Prime-U-Fans` iterations. -/
theorem colorUFansSeq_to_lemma_10_1_tail_iters_kappa [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} (hΔκ : G.maxDeg ≤ κ) (hκ2Δ : κ ≤ 2 * G.maxDeg)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparableUFans κ χ₀ U₀)
    (hlam : 1 ≤ U₀.card)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoicesK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices)
    (hdone : ¬ (G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).active G.maxDeg U₀.card)
    {δ : ℝ} (hδ : 0 < δ)
    (hExceed : (1 + δ) * (2 * colorUFansT0 10 780 G.edges.card U₀.card U₀.card) ≤
      (((G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).detSteps +
        (G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).primeSteps : ℕ) : ℝ)) :
    (1 + δ) * (8 * (U₀.card : ℝ)) ≤ (choices.length : ℝ) := by
  have hm : 2 * U₀.card ≤ G.edges.card := hU₀.two_mul_card_le
  have hm_pos : 1 ≤ G.edges.card := by omega
  have hlam_pos : (0 : ℝ) < (U₀.card : ℝ) := by exact_mod_cast (by omega : 0 < U₀.card)
  have hcost := (colorUFansSeq_meets_interface_kappa hΔκ hκ2Δ pickColors hpcol pickFan hpick
    hχ₀ hU₀ hlam hval hdone).2
  have hcostR : (U₀.card : ℝ) *
      (((G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).detSteps +
        (G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).primeSteps : ℕ) : ℝ) ≤
      (U₀.card : ℝ) * ((10 : ℝ) * (G.edges.card : ℝ)) +
        (choices.length : ℝ) * ((780 : ℝ) * (G.edges.card : ℝ)) := by
    exact_mod_cast hcost
  have hstR : (((G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).detSteps +
      (G.colorUFansSeqRunK G.maxDeg κ U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).primeSteps : ℕ) : ℝ) ≤
      (10 : ℝ) * (G.edges.card : ℝ) +
        (choices.length : ℝ) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ))) := by
    have hmul_rhs : (U₀.card : ℝ) *
        ((10 : ℝ) * (G.edges.card : ℝ) +
          (choices.length : ℝ) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ)))) =
        (U₀.card : ℝ) * ((10 : ℝ) * (G.edges.card : ℝ)) +
          (choices.length : ℝ) * ((780 : ℝ) * (G.edges.card : ℝ)) := by
      field_simp [hlam_pos.ne']
    nlinarith [hcostR, hmul_rhs]
  have hge := colorUFans_tail_iters_ge (constAct := 10) (constIter := 780) (K := U₀.card)
    (by omega) hm_pos hlam hδ (le_trans hExceed hstR)
  have htarg : colorUFansTargetSucc U₀.card U₀.card = U₀.card := by
    unfold colorUFansTargetSucc
    exact Nat.max_eq_left ((ceilDiv_le_iff (by omega : 1 ≤ 100)).mpr (by omega))
  rwa [htarg] at hge

/-- Simple-graph specialization of `colorUFansSeq_to_lemma_10_1_tail_iters_kappa` at
`κ = G.maxDeg + 1`. -/
theorem colorUFansSeq_to_lemma_10_1_tail_iters [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hΔ : 2 ≤ G.maxDeg)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + 1) χ' →
      G.IsTwoLeastCommon (G.maxDeg + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀) (hU₀ : G.IsSeparableUFans (G.maxDeg + 1) χ₀ U₀)
    (hlam : 1 ≤ U₀.card)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoices G.maxDeg U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices)
    (hdone : ¬ (G.colorUFansSeqRun G.maxDeg U₀.card pickColors pickFan hpick
      (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).active G.maxDeg U₀.card)
    {δ : ℝ} (hδ : 0 < δ)
    (hExceed : (1 + δ) * (2 * colorUFansT0 10 780 G.edges.card U₀.card U₀.card) ≤
      (((G.colorUFansSeqRun G.maxDeg U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).detSteps +
        (G.colorUFansSeqRun G.maxDeg U₀.card pickColors pickFan hpick
        (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ₀ U₀) choices).primeSteps : ℕ) : ℝ)) :
    (1 + δ) * (8 * (U₀.card : ℝ)) ≤ (choices.length : ℝ) :=
  colorUFansSeq_to_lemma_10_1_tail_iters_kappa (by omega) (by omega)
    pickColors hpcol pickFan hpick hχ₀ hU₀ hlam hval hdone hδ hExceed

/-- **Unified probabilistic bridge from `EdgeGraph.lemma_10_1_multi` to the Section 10 / `Extend-To`
interface (for the paper's actual uniform `colorUFansSeqRunK` run, general `κ`):**

Takes a u-fan-only separable collection `U : Finset (UComponent V E)` with `1 ≤ U.card` (extracting
`U₀ = extractUFans U`), and translates `EdgeGraph.lemma_10_1_multi` at `(G.maxDeg, κ)`
(`G.maxDeg ≤ κ ≤ 2 · G.maxDeg`) into:
1. Almost sure termination (`stopTime < ⊤` a.s.);
2. On every terminating outcome: `G.ExtendsTo κ χ₀ st.prime.coloring st.colored`,
   `st.colored ⊆ G.uncolored χ₀`, and `ceilDiv U.card 864 ≤ st.colored.card`;
3. Expected runtime `∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal (6250 · m)` (where
   `6250 = colorUFansConstUf 10 780 2`);
4. Exponential tail `exp(-δ |U| / 100)` at `T₀ = 6250 · m`;
5. Whenever `ceilDiv lam cufDenom ≤ U.card` (`1 ≤ cufDenom`), the `Extend-To`-ready tail
   `exp(-δ lam / (100 · cufDenom))` matching `lemma_10_2_tail_gen`. -/
theorem lemma_10_1_kappa_meets_interface [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} (hΔκ : G.maxDeg ≤ κ) (hκ2Δ : κ ≤ 2 * G.maxDeg)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hχ₀ : G.IsPartialColoring κ χ₀)
    (hsep : G.IsSeparable κ χ₀ U) (hfans : IsUFanOnly U)
    (hlam : 1 ≤ U.card)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀)
    {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt G.maxDeg κ (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i ω).active G.maxDeg (extractUFans U).card →
      choice i ω ∈
        (G.colorUFansSeqStateAt G.maxDeg κ (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω).prime.ufans)
    (hstate_meas : ∀ i st, MeasurableSet[ℱ i]
      {ω | G.colorUFansSeqStateAt G.maxDeg κ (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st})
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)]
      (G.colorUFansSeqSuccAt G.maxDeg κ (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i))
    (hunif : ∀ i A, MeasurableSet[ℱ i] A → ∀ st : EdgeGraph.ColorUFansSeqState V E,
      st.active G.maxDeg (extractUFans U).card → ∀ S ⊆ st.prime.ufans,
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg κ (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st} ∩ {ω | choice i ω ∈ S}) *
        (st.prime.ufans.card : ℝ) =
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg κ (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st}) * (S.card : ℝ)) :
    let U₀ := extractUFans U
    let state := G.colorUFansSeqStateAt G.maxDeg κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
    let stopTime := G.colorUFansSeqStopTime G.maxDeg κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
    let totalSteps := G.colorUFansSeqTotalSteps G.maxDeg κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
    let T₀ : ℝ := 6250 * (G.edges.card : ℝ)
    P {ω | stopTime ω = ⊤} = 0 ∧
    (∀ ω (h : ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card),
      let st := state (Nat.find h) ω
      st.colored ⊆ G.uncolored χ₀ ∧
      G.ExtendsTo κ χ₀ st.prime.coloring st.colored ∧
      ceilDiv U.card 864 ≤ st.colored.card) ∧
    ∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal T₀ ∧
    (∀ δ : ℝ, 0 < δ →
      P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
        Real.exp (-(δ * (U.card : ℝ) / 100))) ∧
    (∀ {lam cufDenom : ℕ}, 1 ≤ cufDenom → ceilDiv lam cufDenom ≤ U.card →
      ∀ δ : ℝ, 0 < δ →
        P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
          Real.exp (-(δ * (lam : ℝ) / ((100 * cufDenom : ℕ) : ℝ)))) := by
  have hU₀ : G.IsSeparableUFans κ χ₀ (extractUFans U) := isSeparableUFans_extractUFans hsep hfans
  have hcard : (extractUFans U).card = U.card := card_extractUFans_of_isUFanOnly hfans
  have hlam₀ : 1 ≤ (extractUFans U).card := by omega
  obtain ⟨hterm, hprog, hexp, htail⟩ := G.lemma_10_1_multi le_rfl hΔκ hκ2Δ pickColors hpcol
    pickFan hpick hχ₀ hU₀ hlam₀ ℱ hvalid hstate_meas hX_meas hunif
  refine ⟨hterm, ?_, hexp, ?_, ?_⟩
  · intro ω h
    obtain ⟨hext, hsub, h864⟩ := hprog ω h
    have hceil : ceilDiv U.card 864 ≤
        (G.colorUFansSeqStateAt G.maxDeg κ (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice (Nat.find h) ω).colored.card := by
      rw [← hcard]
      exact (ceilDiv_le_iff (by omega : 1 ≤ 864)).mpr h864
    exact ⟨hsub, hext, hceil⟩
  · intro δ hδ
    have h := htail δ hδ
    refine h.trans (le_of_eq ?_)
    rw [hcard]; congr 1; ring
  · intro lam cufDenom hcd hU_ge δ hδ
    have h := htail δ hδ
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [hcard]
    have hcd_pos : (0 : ℝ) < (cufDenom : ℝ) := by exact_mod_cast (by omega : 0 < cufDenom)
    have hdiv_le : (lam : ℝ) / (cufDenom : ℝ) ≤ (U.card : ℝ) := by
      calc (lam : ℝ) / (cufDenom : ℝ) ≤ (ceilDiv lam cufDenom : ℝ) := div_le_ceilDiv_real hcd
        _ ≤ (U.card : ℝ) := by exact_mod_cast hU_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hδ.le
    have hrew : δ * ((lam : ℝ) / (cufDenom : ℝ)) / 100 =
        δ * (lam : ℝ) / ((100 * cufDenom : ℕ) : ℝ) := by
      push_cast; field_simp [hcd_pos.ne']
    have hle2 : δ * ((lam : ℝ) / (cufDenom : ℝ)) / 100 ≤ δ * (U.card : ℝ) / 100 := by linarith
    linarith

/-- Simple-graph specialization (`κ = G.maxDeg + 1`) of `lemma_10_1_kappa_meets_interface`,
directly giving Lemma 10.1 (`logn.tex:29-55`) for the paper's uniform sequential run on simple
graphs. -/
theorem lemma_10_1_simple_meets_interface [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + 1) χ' →
      G.IsTwoLeastCommon (G.maxDeg + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀)
    (hsep : G.IsSeparable (G.maxDeg + 1) χ₀ U) (hfans : IsUFanOnly U)
    (hlam : 1 ≤ U.card)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀)
    {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + 1) (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i ω).active G.maxDeg (extractUFans U).card →
      choice i ω ∈
        (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + 1) (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω).prime.ufans)
    (hstate_meas : ∀ i st, MeasurableSet[ℱ i]
      {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + 1) (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st})
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)]
      (G.colorUFansSeqSuccAt G.maxDeg (G.maxDeg + 1) (extractUFans U).card
        pickColors pickFan hpick χ₀ (extractUFans U) choice i))
    (hunif : ∀ i A, MeasurableSet[ℱ i] A → ∀ st : EdgeGraph.ColorUFansSeqState V E,
      st.active G.maxDeg (extractUFans U).card → ∀ S ⊆ st.prime.ufans,
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + 1) (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st} ∩ {ω | choice i ω ∈ S}) *
        (st.prime.ufans.card : ℝ) =
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + 1) (extractUFans U).card
          pickColors pickFan hpick χ₀ (extractUFans U) choice i ω = st}) * (S.card : ℝ)) :
    let U₀ := extractUFans U
    let state := G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + 1) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let stopTime := G.colorUFansSeqStopTime G.maxDeg (G.maxDeg + 1) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let totalSteps := G.colorUFansSeqTotalSteps G.maxDeg (G.maxDeg + 1) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let T₀ : ℝ := 6250 * (G.edges.card : ℝ)
    P {ω | stopTime ω = ⊤} = 0 ∧
    (∀ ω (h : ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card),
      let st := state (Nat.find h) ω
      st.colored ⊆ G.uncolored χ₀ ∧
      G.ExtendsTo (G.maxDeg + 1) χ₀ st.prime.coloring st.colored ∧
      ceilDiv U.card 864 ≤ st.colored.card) ∧
    ∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal T₀ ∧
    (∀ δ : ℝ, 0 < δ →
      P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
        Real.exp (-(δ * (U.card : ℝ) / 100))) ∧
    (∀ {lam cufDenom : ℕ}, 1 ≤ cufDenom → ceilDiv lam cufDenom ≤ U.card →
      ∀ δ : ℝ, 0 < δ →
        P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
          Real.exp (-(δ * (lam : ℝ) / ((100 * cufDenom : ℕ) : ℝ)))) := by
  have hΔ : 2 ≤ G.maxDeg := two_le_maxDeg_of_separable_fans_nonempty hsep hfans
    (Finset.card_pos.mp (by omega))
  exact lemma_10_1_kappa_meets_interface (by omega) (by omega) pickColors hpcol pickFan hpick
    hχ₀ hsep hfans hlam ℱ hvalid hstate_meas hX_meas hunif

end Sec8UnifiedBridge

/-! ### Shared Section 8 `PrimeUFansCounting`, trace driver, and `colorUFansAlgoOfSec8` -/

section Sec8Instance

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Construct `PrimeUFansCounting V E 780 G.edges.card U.card` directly from Section 8's
`colorUFansSeq_step_specK` for any palette size `κ` with `G.maxDeg ≤ κ ≤ 2 * G.maxDeg` and any
nonempty u-fan-only separable collection `U`. -/
noncomputable def primeUFansCountingOfSec8K
    {G : EdgeGraph V E} {κ : ℕ} (hΔκ : G.maxDeg ≤ κ) (hκ2Δ : κ ≤ 2 * G.maxDeg)
    {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (_hχ : G.IsPartialColoring κ χ)
    (hsep : G.IsSeparable κ χ U) (hfans : IsUFanOnly U)
    (hUpos : 1 ≤ U.card) :
    PrimeUFansCounting V E 780 G.edges.card U.card :=
  let U₀ := extractUFans U
  let pickColors : (E → Option ℕ) → ℕ × ℕ := fun χ' => G.twoLeastCommon κ χ'
  let pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E := fun _ hΦ => hΦ.choose
  let hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ := fun _ hΦ => hΦ.choose_spec
  have hU₀ := isSeparableUFans_extractUFans hsep hfans
  have hcard := card_extractUFans_of_isUFanOnly hfans
  have hΔ : 2 ≤ G.maxDeg := hU₀.two_le_maxDeg (Finset.card_pos.mp (by omega))
  have hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2 :=
    fun χ' _ => G.twoLeastCommon_spec (by omega) χ'
  { State := { st : EdgeGraph.ColorUFansSeqState V E //
      G.ColorUFansSeqInvK G.maxDeg κ U₀.card χ st ∧ st.active G.maxDeg U₀.card }
    avail := fun s => s.1.prime.ufans
    good := fun s => s.1.prime.ufans.filter fun f =>
      (G.colorUFansSeqStepK G.maxDeg κ U₀.card pickColors pickFan hpick s.1 f).2 = true
    iterSteps := fun s f =>
      (G.colorUFansSeqStepK G.maxDeg κ U₀.card pickColors pickFan hpick s.1 f).1.primeSteps -
        s.1.primeSteps
    avail_nonempty := fun s =>
      Finset.card_pos.mp ((G.colorUFansSeq_step_specK hΔ le_rfl hΔκ hκ2Δ
        hU₀.two_mul_card_le (by omega) pickColors hpcol pickFan hpick s.2.1).1 s.2.2).2.1
    good_subset := fun _ => Finset.filter_subset _ _
    lemma_8_5 := fun s =>
      ((G.colorUFansSeq_step_specK hΔ le_rfl hΔκ hκ2Δ
        hU₀.two_mul_card_le (by omega) pickColors hpcol pickFan hpick s.2.1).1 s.2.2).2.2.2.1
    lemma_8_7 := fun s f hf => by
      have hstep := (((G.colorUFansSeq_step_specK hΔ le_rfl hΔκ hκ2Δ
        hU₀.two_mul_card_le (by omega) pickColors hpcol pickFan hpick s.2.1).1
        s.2.2).2.2.2.2 f hf).2.1
      have hsub : (G.colorUFansSeqStepK G.maxDeg κ U₀.card pickColors pickFan hpick s.1 f).1.primeSteps -
          s.1.primeSteps ≤ 780 * (G.edges.card / U₀.card) := by
        dsimp only [U₀] at hstep ⊢
        omega
      have hdiv : U₀.card * (G.edges.card / U₀.card) ≤ G.edges.card := Nat.mul_div_le _ _
      rw [← hcard]
      calc U₀.card * ((G.colorUFansSeqStepK G.maxDeg κ U₀.card pickColors pickFan hpick s.1 f).1.primeSteps -
              s.1.primeSteps)
          ≤ U₀.card * (780 * (G.edges.card / U₀.card)) := Nat.mul_le_mul_left _ hsub
        _ = 780 * (U₀.card * (G.edges.card / U₀.card)) := by ring
        _ ≤ 780 * G.edges.card := Nat.mul_le_mul_left 780 hdiv }

/-- **Total trace driver for `colorUFansSeqStepK`:**
follows the supplied choice stream `ρ : ℕ → ℕ` (selecting the `ρ idx % |st.prime.ufans|`-th
element of `st.prime.ufans.toList`) for the first `B` active iterations, stopping immediately when
`¬ st.active Δ lam0`.

**Exact difference from the paper's Las Vegas run (`EdgeGraph.colorUFansSeqRunK` /
`EdgeGraph.colorUFansSeqStateAt`):**
- On every trace that terminates within at most `B` steps, `seqRunDriven` executes the EXACT same
  sequence of `colorUFansSeqStepK` transitions and returns the EXACT same state and iteration count
  as `EdgeGraph.colorUFansSeqRunK` (proved formally in `seqRunDriven_eq_colorUFansSeqRunK`).
- It differs from the paper's run ONLY if `st.active Δ lam0` still holds after `B` steps
  (`idx ≥ B`): whereas the paper's Las Vegas algorithm continues drawing u-fans (and fails to
  terminate on measure-zero adversarial streams), `seqRunDriven` switches at `idx ≥ B` to picking a
  deterministic good u-fan (`good.Nonempty.choose`, guaranteed to exist by Lemma 8.5) so that
  `ColorUFansAlgo.run` / `MultiColorUFansAlgo.run` is a total Lean function terminating in at most
  `B + lam0` steps.
- Every probabilistic theorem in `Vizing/Final/` (including `lemma_10_1_kappa_meets_interface`,
  `lemma_10_1_simple_meets_interface`, `lemma_10_1_multi_exact_meets_interface`, `lemma_10_2_tail`,
  `lemma_10_2_multi_tail`, `lemma_10_4_tail`, `lemma_A_10_tail`, and the closed w.h.p. theorems)
  is stated directly about the paper's uniform run (`colorUFansSeqStateAt` / `colorUFansSeqRunK`),
  never about this fallback branch. -/
noncomputable def seqRunDriven (G : EdgeGraph V E) (Δ κ lam0 : ℕ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (B : ℕ) (ρ : ℕ → ℕ) :
    ℕ → ℕ → EdgeGraph.ColorUFansSeqState V E → EdgeGraph.ColorUFansSeqState V E × ℕ
  | 0, _, st => (st, 0)
  | fuel + 1, idx, st =>
    if st.active Δ lam0 then
      let good := st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true
      if hne : st.prime.ufans.Nonempty then
        let f :=
          if idx < B then
            let ls := st.prime.ufans.toList
            if hls : 0 < ls.length then
              ls[ρ idx % ls.length]'(Nat.mod_lt _ hls)
            else hne.choose
          else if hg : good.Nonempty then
            hg.choose
          else
            hne.choose
        let r := G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f
        let rest := seqRunDriven G Δ κ lam0 pickColors pickFan hpick B ρ fuel (idx + 1) r.1
        (rest.1, rest.2 + 1)
      else
        (st, 0)
    else
      (st, 0)

omit [Fintype V] in
/-- **Exact agreement of `seqRunDriven` with the paper's `EdgeGraph.colorUFansSeqRunK` on every
terminating choice prefix of length `≤ B`:** whenever `choices` drives `st` to a terminated state
with `idx + choices.length ≤ B` and `choices.length ≤ fuel` and each `choices[i]` matches
`st_i.prime.ufans.toList[ρ (idx + i) % len]`, `seqRunDriven` returns
`(G.colorUFansSeqRunK ... st choices, choices.length)` without ever invoking the `idx ≥ B` fallback. -/
theorem seqRunDriven_eq_colorUFansSeqRunK (G : EdgeGraph V E) (Δ κ lam0 : ℕ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (B : ℕ) (ρ : ℕ → ℕ) :
    ∀ (choices : List (UFan V E)) (fuel idx : ℕ) (st : EdgeGraph.ColorUFansSeqState V E),
      choices.length ≤ fuel →
      idx + choices.length ≤ B →
      (∀ i (hi : i < choices.length),
        let sti := G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st (choices.take i)
        sti.active Δ lam0 ∧
        ∃ hls : 0 < sti.prime.ufans.toList.length,
          choices[i]'hi =
            sti.prime.ufans.toList[ρ (idx + i) % sti.prime.ufans.toList.length]'(Nat.mod_lt _ hls)) →
      ¬ (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st choices).active Δ lam0 →
      seqRunDriven G Δ κ lam0 pickColors pickFan hpick B ρ fuel idx st =
        (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st choices, choices.length) := by
  intro choices
  induction choices with
  | nil =>
    intro fuel idx st _ _ _ hdone
    simp only [EdgeGraph.colorUFansSeqRunK, List.length_nil] at hdone ⊢
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      dsimp only [seqRunDriven]
      rw [ite_eq_right_iff.mpr fun h => absurd h hdone]
  | cons f rest ih =>
    intro fuel idx st hfuel hB hmatch hdone
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have h0 := hmatch 0 (by simp)
      simp only [List.take_zero, EdgeGraph.colorUFansSeqRunK, List.getElem_cons_zero,
        Nat.add_zero] at h0
      obtain ⟨hact0, hls0, hf0⟩ := h0
      have hne0 : st.prime.ufans.Nonempty := by
        have hcard : 0 < st.prime.ufans.card := by
          simpa [Finset.length_toList] using hls0
        exact Finset.card_pos.mp hcard
      have hidx_lt : idx < B := by simp at hB; omega
      simp only [seqRunDriven, hact0, hne0, hidx_lt, hls0, ↓reduceIte, ↓reduceDIte]
      rw [← hf0]
      set st1 := (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).1
      have hih := ih fuel' (idx + 1) st1 (by simp at hfuel; omega) (by simp at hB; omega)
        (fun i hi => by
          have hi' := hmatch (i + 1) (by simp; omega)
          simpa only [List.take_succ_cons, EdgeGraph.colorUFansSeqRunK, List.getElem_cons_succ,
            Nat.add_assoc, Nat.add_comm 1 i] using hi')
        (by simpa only [EdgeGraph.colorUFansSeqRunK] using hdone)
      rw [hih]
      simp [EdgeGraph.colorUFansSeqRunK, st1]

private theorem seqRunDriven_spec {G : EdgeGraph V E} {Δ κ lam0 : ℕ}
    (hΔ : 2 ≤ Δ) (hdeg : G.maxDeg ≤ Δ) (hΔκ : Δ ≤ κ) (hκ2Δ : κ ≤ 2 * Δ)
    (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} (B : ℕ) (ρ : ℕ → ℕ) :
    ∀ (fuel idx : ℕ) (st : EdgeGraph.ColorUFansSeqState V E),
      G.ColorUFansSeqInvK Δ κ lam0 χ₀ st →
      (B - idx) + (lam0 - st.succCount) ≤ fuel →
      let res := seqRunDriven G Δ κ lam0 pickColors pickFan hpick B ρ fuel idx st
      G.ColorUFansSeqInvK Δ κ lam0 χ₀ res.1 ∧
      ¬ res.1.active Δ lam0 ∧
      res.1.primeSteps ≤ st.primeSteps + res.2 * (780 * (G.edges.card / lam0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx st hinv hfuel
    dsimp only [seqRunDriven]
    have hnot : ¬ st.active Δ lam0 := by
      intro hact
      have hsp := G.colorUFansSeq_step_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol
        pickFan hpick hinv
      have hlt := (hsp.1 hact).2.2.1
      omega
    exact ⟨hinv, hnot, by simp⟩
  | succ fuel ih =>
    intro idx st hinv hfuel
    dsimp only [seqRunDriven]
    by_cases hact : st.active Δ lam0
    · rw [ite_eq_left_iff.mpr fun h => absurd hact h]
      have hsp := G.colorUFansSeq_step_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol
        pickFan hpick hinv
      have hact_sp := hsp.1 hact
      have hne : st.prime.ufans.Nonempty := Finset.card_pos.mp hact_sp.2.1
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      set good := st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true
      have hgood_ne : good.Nonempty := by
        refine Finset.card_pos.mp ?_
        have h85 := hact_sp.2.2.2.1
        have hpos := hact_sp.2.1
        omega
      let f :=
        if idx < B then
          let ls := st.prime.ufans.toList
          if hls : 0 < ls.length then
            ls[ρ idx % ls.length]'(Nat.mod_lt _ hls)
          else hne.choose
        else if hg : good.Nonempty then
          hg.choose
        else
          hne.choose
      have hf_mem : f ∈ st.prime.ufans := by
        dsimp only [f]
        by_cases hlt : idx < B
        · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
          split_ifs with hls
          · exact Finset.mem_toList.mp (List.getElem_mem _)
          · exact hne.choose_spec
        · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
          rw [dite_eq_left_of_eq_true (eq_true hgood_ne)]
          exact (Finset.mem_filter.mp hgood_ne.choose_spec).1
      have hstep := hact_sp.2.2.2.2 f hf_mem
      set r := G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f
      have hfuel' : (B - (idx + 1)) + (lam0 - r.1.succCount) ≤ fuel := by
        by_cases hlt : idx < B
        · have hsc : st.succCount ≤ r.1.succCount := by
            have := hstep.2.2; split_ifs at this <;> omega
          omega
        · have hf_eq : f = hgood_ne.choose := by
            dsimp only [f]
            rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
            exact dite_eq_left_of_eq_true (eq_true hgood_ne)
          have hr_true : r.2 = true := by
            have hmem_g : f ∈ good := hf_eq ▸ hgood_ne.choose_spec
            exact (Finset.mem_filter.mp hmem_g).2
          have hsc : r.1.succCount = st.succCount + 1 := by
            simpa [hr_true] using hstep.2.2
          have hlt_sc : st.succCount < lam0 := hact_sp.2.2.1
          omega
      have hih := ih (idx + 1) r.1 hstep.1 hfuel'
      dsimp only
      refine ⟨hih.1, hih.2.1, ?_⟩
      have hps1 := hstep.2.1
      have hps2 := hih.2.2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hact]
      exact ⟨hinv, hact, by simp⟩

/-- **Unified specification of `seqRunDriven` for any palette size `κ` with
`G.maxDeg ≤ κ ≤ 2 * G.maxDeg` (`(constAct, constIter) = (10, 780)`, `colorDenom = 864`):**
returns a coloring extending `χ` (`G.ExtendsTo κ χ χ' C`) to a subset `C ⊆ G.uncolored χ` with
`ceilDiv U.card 864 ≤ C.card` and step bound `U.card * steps ≤ U.card * (10 * m) + t * (780 * m)`.
Shared by `colorUFansAlgoOfSec8` (`κ = G.maxDeg + 1`) and `multiColorUFansAlgoOfMulti8`
(`κ = G.maxDeg + G.maxMult`). -/
theorem seqRunDriven_meets_specK {G : EdgeGraph V E} {κ : ℕ}
    (hΔκ : G.maxDeg ≤ κ) (hκ2Δ : κ ≤ 2 * G.maxDeg)
    {χ : E → Option ℕ} {U : Finset (UComponent V E)} (choice : ℕ × (ℕ → ℕ))
    (hχ : G.IsPartialColoring κ χ) (hsep : G.IsSeparable κ χ U) (hfans : IsUFanOnly U)
    (hUpos : 1 ≤ U.card) :
    let U₀ := extractUFans U
    let pickColors : (E → Option ℕ) → ℕ × ℕ := fun χ' => G.twoLeastCommon κ χ'
    let pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E := fun _ hΦ => hΦ.choose
    let hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ := fun _ hΦ => hΦ.choose_spec
    let st₀ := EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ U₀
    let res := seqRunDriven G G.maxDeg κ U₀.card pickColors pickFan hpick
      choice.1 choice.2 (choice.1 + U₀.card) 0 st₀
    (∃ C ⊆ G.uncolored χ, G.ExtendsTo κ χ res.1.prime.coloring C ∧ ceilDiv U.card 864 ≤ C.card) ∧
    U.card * (res.1.detSteps + res.1.primeSteps) ≤
      U.card * (10 * G.edges.card) + res.2 * (780 * G.edges.card) := by
  dsimp only
  set U₀ := extractUFans U
  have hU₀ : G.IsSeparableUFans κ χ U₀ := isSeparableUFans_extractUFans hsep hfans
  have hcard : U₀.card = U.card := card_extractUFans_of_isUFanOnly hfans
  have hlam₀ : 1 ≤ U₀.card := by omega
  have hΔ : 2 ≤ G.maxDeg := hU₀.two_le_maxDeg (Finset.card_pos.mp (by omega))
  let pickColors : (E → Option ℕ) → ℕ × ℕ := fun χ' => G.twoLeastCommon κ χ'
  have hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2 :=
    fun χ' _ => G.twoLeastCommon_spec (by omega) χ'
  let pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E := fun _ hΦ => hΦ.choose
  have hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ := fun _ hΦ => hΦ.choose_spec
  have hinit := G.colorUFansSeqInit_invK hΔ pickColors hpcol hχ hU₀ hlam₀
  have hrun := seqRunDriven_spec hΔ le_rfl hΔκ hκ2Δ hU₀.two_mul_card_le hlam₀ pickColors hpcol
    pickFan hpick choice.1 choice.2 (choice.1 + U₀.card) 0
    (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ U₀) hinit
    (by simp [EdgeGraph.colorUFansSeqInit])
  set res := seqRunDriven G G.maxDeg κ U₀.card pickColors pickFan hpick
    choice.1 choice.2 (choice.1 + U₀.card) 0
    (EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ U₀)
  have hsp := G.colorUFansSeq_step_specK hΔ le_rfl hΔκ hκ2Δ hU₀.two_mul_card_le hlam₀
    pickColors hpcol pickFan hpick hrun.1
  obtain ⟨hext, hsub, h864, hdet, _⟩ := hsp.2 hrun.2.1
  have hceil : ceilDiv U.card 864 ≤ res.1.colored.card := by
    rw [← hcard]
    exact (ceilDiv_le_iff (by omega : 1 ≤ 864)).mpr h864
  have hprime : res.1.primeSteps ≤ res.2 * (780 * (G.edges.card / U₀.card)) := by
    simpa [EdgeGraph.colorUFansSeqInit] using hrun.2.2
  have hdiv : U₀.card * (G.edges.card / U₀.card) ≤ G.edges.card := Nat.mul_div_le _ _
  refine ⟨⟨res.1.colored, hsub, hext, hceil⟩, ?_⟩
  rw [← hcard]
  calc U₀.card * (res.1.detSteps + res.1.primeSteps)
      ≤ U₀.card * (10 * G.edges.card + res.2 * (780 * (G.edges.card / U₀.card))) :=
        Nat.mul_le_mul_left U₀.card (Nat.add_le_add hdet hprime)
    _ = U₀.card * (10 * G.edges.card) +
          res.2 * (780 * (U₀.card * (G.edges.card / U₀.card))) := by ring
    _ ≤ U₀.card * (10 * G.edges.card) + res.2 * (780 * G.edges.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 780 hdiv)) _

/-- **Universal simple-graph `ColorUFansAlgo V E` built directly from Section 8's
`colorUFansSeqStepK` (`κ = G.maxDeg + 1`).**

Uses the single unified Section 8 split `colorDenom = 864`, `constAct = 10`, `constIter = 780`,
`constSucc = 2` (so `colorUFansConstUf 10 780 2 = 6250`, matching `EdgeGraph.lemma_10_1_multi`'s
`T₀ = 6250 · m` identically), and `succBound _ lamFans = lamFans`.

**Trace device:** `run` calls `seqRunDriven` on `choice = (B, ρ)`. On every terminating trace of
length `≤ B` it agrees identically with the paper's sequential run `EdgeGraph.colorUFansSeqRunK`
(`seqRunDriven_eq_colorUFansSeqRunK`); it differs ONLY if still active after `B` steps, where it
switches to picking a good u-fan so `run` is total. Every probabilistic statement in `Vizing/Final/`
refers directly to the paper's uniform run (`colorUFansSeqStateAt` / `colorUFansSeqRunK`). -/
noncomputable def colorUFansAlgoOfSec8 : ColorUFansAlgo V E where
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
    let κ := G.maxDeg + 1
    let U₀ := extractUFans U
    let pickColors : (E → Option ℕ) → ℕ × ℕ := fun χ' => G.twoLeastCommon κ χ'
    let pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E := fun _ hΦ => hΦ.choose
    let hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ := fun _ hΦ => hΦ.choose_spec
    let st₀ := EdgeGraph.colorUFansSeqInit G.maxDeg pickColors χ U₀
    let res := seqRunDriven G G.maxDeg κ U₀.card pickColors pickFan hpick
      choice.1 choice.2 (choice.1 + U₀.card) 0 st₀
    (res.1.prime.coloring, res.2, res.1.detSteps + res.1.primeSteps)
  spec G χ U choice _hsimp hχ hsep hfans hUpos := by
    have hΔ : 2 ≤ G.maxDeg := two_le_maxDeg_of_separable_fans_nonempty hsep hfans
      (Finset.card_pos.mp (by omega))
    exact seqRunDriven_meets_specK (by omega) (by omega) choice hχ hsep hfans hUpos
  primeCounting G χ U _hsimp hχ hsep hfans hUpos := by
    have hΔ : 2 ≤ G.maxDeg := two_le_maxDeg_of_separable_fans_nonempty hsep hfans
      (Finset.card_pos.mp (by omega))
    exact ⟨primeUFansCountingOfSec8K (by omega) (by omega) hχ hsep hfans hUpos⟩

end Sec8Instance

end Vizing
