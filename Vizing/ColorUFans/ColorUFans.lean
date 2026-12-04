module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Vizing.ColorUFans.PrimeAnalysis
public import Vizing.ColorUFans.Activate
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 6 (`Color-U-Fans`) and Section 8.3 (Lemma 6.3 / Lemma A.8 counting)

This file models Algorithm 6 (`Color-U-Fans`, `color-ufans.tex:9-21`, Appendix A Lemma A.8) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), with the smallest repair for small
`|U|`, for any loopless multigraph and palette `[κ]` with `Δ ≤ κ` (covering both simple graphs at
`κ = Δ + 1` and multigraphs at `κ = Δ + μ`), and proves the counting and deterministic runtime
parts of Lemma 6.3 and Lemma A.8:

* `bernoulli_lower_bound` and `bernoulli_decay_ge_half`: Bernoulli's inequality
  `(1 - 1 / Δ)^r ≥ 1 / 2` for `r ≤ Δ / 2` and the multiplicative `|U|` lower bound of Section 8.3.
* General-palette per-round model `colorUFansRoundK`, full loop `colorUFansRunK` (up to `⌊Δ / 2⌋`
  rounds with guard `λ₀ ≤ 2 * |U|`), `colorUFansRunK_no_guard_of_large`, and
  **`lemma_6_3_counting_kappa`** (`λ₀ ≤ 864 * |C|`, steps `≤ 17 * m + t * (990 * (m / λ₀))`).
* Simple-graph `κ = Δ + 1` specializations `colorUFansRound`, `colorUFansRun`,
  `ColorUFansValidRounds`, `colorUFansRun_no_guard_of_large`, `colorUFansRun_spec`,
  **`lemma_6_3_counting`**, and `colorUFans_hypotheses_satisfiable`.

The flattened sequential view and single-step interface for Lemma 10.1 (`logn.tex:29-55`) are in
`Vizing/ColorUFans/SeqInterface.lean`, and the probabilistic multigraph Lemma 10.1 and Lemma A.8
are in `Vizing/ColorUFans/MultiLemma10_1.lean`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Bernoulli's inequality and multiplicative `|U|` decay (Section 8.3) -/

/-- **Bernoulli's inequality** for Section 8.3 (`color-ufans.tex:239`):
for every `Δ ≥ 2` and `r ≤ Δ / 2`, `(1 - 1 / Δ) ^ r ≥ 1 / 2`. -/
theorem bernoulli_lower_bound {Δ r : ℕ} (hΔ : 2 ≤ Δ) (hr : r ≤ Δ / 2) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (Δ : ℝ)) ^ r := by
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have hle : (-2 : ℝ) ≤ -(1 / (Δ : ℝ)) := by
    have h1 : (1 : ℝ) / Δ ≤ 1 := by rw [div_le_one hΔ_pos]; exact_mod_cast (by omega : 1 ≤ Δ)
    linarith
  have hbern := one_add_mul_le_pow hle r
  have hstep : (1 : ℝ) + (r : ℝ) * (-(1 / (Δ : ℝ))) = 1 - (r : ℝ) / (Δ : ℝ) := by ring
  have h2r : (2 : ℝ) * (r : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ Δ)
  have hr_div : (r : ℝ) / (Δ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hΔ_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpow : (1 + -(1 / (Δ : ℝ))) ^ r = (1 - 1 / (Δ : ℝ)) ^ r := by ring_nf
  linarith [hbern, hstep, hpow]

/-- Multiplicative decay via Bernoulli's inequality (Section 8.3, `color-ufans.tex:238-240`):
if a sequence `u : ℕ → ℕ` starts at `u 0 = lam0` and drops by at most a `(1 - 1 / Δ)` factor per
step for `r ≤ Δ / 2` steps (as holds from Claims 8.2 and 8.11 whenever `|U| ≥ 48 * Δ`), then
`(u r : ℝ) ≥ (lam0 : ℝ) * (1 - 1 / Δ) ^ r ≥ (lam0 : ℝ) / 2`. -/
theorem bernoulli_decay_ge_half {Δ lam0 : ℕ} (hΔ : 2 ≤ Δ) {u : ℕ → ℕ}
    (hu0 : u 0 = lam0)
    (hstep : ∀ i < Δ / 2, (Δ - 1) * u i ≤ Δ * u (i + 1))
    {r : ℕ} (hr : r ≤ Δ / 2) :
    (lam0 : ℝ) / 2 ≤ (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r ∧
    (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r ≤ (u r : ℝ) := by
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have h2 : (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r ≤ (u r : ℝ) := by
    induction r with
    | zero => simp [hu0]
    | succ j ih =>
      have hj : j < Δ / 2 := by omega
      have hih := ih (by omega)
      have hs : ((Δ - 1 : ℕ) : ℝ) * (u j : ℝ) ≤ (Δ : ℝ) * (u (j + 1) : ℝ) := by
        exact_mod_cast hstep j hj
      have hcast : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
      rw [hcast] at hs
      have hfac : (u j : ℝ) * (1 - 1 / (Δ : ℝ)) ≤ (u (j + 1) : ℝ) := by
        have heq : (u j : ℝ) * (1 - 1 / (Δ : ℝ)) = ((Δ : ℝ) - 1) * (u j : ℝ) / (Δ : ℝ) := by
          field_simp
        rw [heq, div_le_iff₀ hΔ_pos]
        linarith
      have hnn : (0 : ℝ) ≤ 1 - 1 / (Δ : ℝ) := by
        have : (1 : ℝ) / Δ ≤ 1 := by rw [div_le_one hΔ_pos]; exact_mod_cast (by omega : 1 ≤ Δ)
        linarith
      calc (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ (j + 1)
          = ((lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ j) * (1 - 1 / (Δ : ℝ)) := by rw [pow_succ, mul_assoc]
        _ ≤ (u j : ℝ) * (1 - 1 / (Δ : ℝ)) := mul_le_mul_of_nonneg_right hih hnn
        _ ≤ (u (j + 1) : ℝ) := hfac
  have h1 : (lam0 : ℝ) / 2 ≤ (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r := by
    have hb := bernoulli_lower_bound hΔ hr
    have hlam_nn : (0 : ℝ) ≤ lam0 := Nat.cast_nonneg lam0
    nlinarith
  exact ⟨h1, h2⟩

/-! ### Per-round and full model of Algorithm 6 (`Color-U-Fans`, general palette `[κ]`) -/

/-- **One outer iteration of Algorithm 6 (`Color-U-Fans`, `color-ufans.tex:15-17`; Appendix A
Lemma A.8)** with degree parameter `Δ` and palette `[κ]`:
1. Pick two least common colors `(α, β)` among `[κ]` via `pickColors χ` (`1` step).
2. Run Algorithm 7 `Prime-U-Fans` (`primeUFansK`, with `λ ← |U|`, target `⌈|U| / (48 * Δ)⌉`, and
   cap `128 * m / |U|`) on `choices`.
3. Run Algorithm 8 `Activate-U-Fans` (`activateUFansK`) on the primed fans `Φ`.
Returns `(χ', U', newlyColoredEdges, primeItersUsed, totalSteps)`. -/
noncomputable def colorUFansRoundK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ : E → Option ℕ) (U : Finset (UFan V E)) (choices : List (UFan V E)) :
    (E → Option ℕ) × Finset (UFan V E) × Finset E × ℕ × ℕ :=
  let ab := pickColors χ
  let pr := G.primeUFansK Δ κ ab.1 ab.2 χ U choices
  let ac := G.activateUFansK κ pickFan hpick pr.1
  (ac.1.coloring, ac.1.ufans, ac.2.1, pr.2.1, 1 + pr.2.2 + ac.2.2)

/-- Specification of one completed outer round of `Color-U-Fans` for an arbitrary palette `[κ]`. -/
theorem colorUFansRoundK_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ : ℕ} (hΔ : 1 ≤ Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlam : 1 ≤ U.card)
    {choices : List (UFan V E)}
    (hval : G.PrimeUFansValidChoicesK Δ κ (pickColors χ).1 (pickColors χ).2 χ U choices)
    (hdone : primeTarget Δ U.card ≤
      (G.primeUFansK Δ κ (pickColors χ).1 (pickColors χ).2 χ U choices).1.primed.card) :
    let r := G.colorUFansRoundK Δ κ pickColors pickFan hpick χ U choices
    let k := primeTarget Δ U.card
    G.ExtendsTo κ χ r.1 r.2.2.1 ∧
    r.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans κ r.1 r.2.1 ∧
    k ≤ 3 * r.2.2.1.card ∧
    U.card - 5 * k ≤ r.2.1.card ∧
    r.2.1.card + r.2.2.1.card ≤ U.card ∧
    (48 * Δ ≤ U.card → (Δ - 1) * U.card ≤ Δ * r.2.1.card) ∧
    r.2.2.2.2 ≤ 1 + 2 * (G.colorCount χ (pickColors χ).1 + G.colorCount χ (pickColors χ).2) +
      14 * k + r.2.2.2.1 * (396 * (G.edges.card / U.card)) := by
  have hlc := hpcol χ hχ
  set α := (pickColors χ).1
  set β := (pickColors χ).2
  set k := primeTarget Δ U.card
  have hpr := primeUFansK_spec hχ hU hlam hlc hval
  set pr := G.primeUFansK Δ κ α β χ U choices
  have hΦeq : pr.1.primed.card = k := le_antisymm hpr.2.2.2.2.1 hdone
  have hpr_χ := hpr.1.2.2.2.1
  have hpr_U := hpr.1.2.2.2.2.1
  have hpr_Φ := hpr.1.2.2.2.2.2.1
  have hpr_uncol : G.uncolored pr.1.coloring = G.uncolored χ := hpr.2.1
  have hac_9 := lemma_8_9_kappa pickFan hpick hpr_χ hpr_U hpr_Φ
  have hac_10 := lemma_8_10_exact_kappa pickFan hpick hpr_χ hpr_U hpr_Φ
  have hac_11 := claim_8_11_kappa pickFan hpick hpr_χ hpr_U hpr_Φ
  have hac_drop := activateUFansK_card_ufans_add_colored_le pickFan hpick hpr_χ hpr_U hpr_Φ
  set ac := G.activateUFansK κ pickFan hpick pr.1
  have hext : G.ExtendsTo κ χ ac.1.coloring ac.2.1 := by
    refine ⟨hac_9.1.1, hac_9.1.2.1, fun e he hne => ?_⟩
    have hne_pr : pr.1.coloring e ≠ none := by
      intro hnone
      have hmem : e ∈ G.uncolored pr.1.coloring := mem_uncolored.mpr ⟨he, hnone⟩
      rw [hpr_uncol] at hmem
      exact hne (mem_uncolored.mp hmem).2
    exact hac_9.1.2.2 e he hne_pr
  have hsub : ac.2.1 ⊆ G.uncolored χ := by
    rw [← hpr_uncol]; exact hac_9.2.1
  have hUdrop_pr : U.card - 3 * k ≤ pr.1.ufans.card := by
    have h := hpr.2.2.2.2.2.1
    rwa [hΦeq] at h
  have hUdrop_ac : pr.1.ufans.card - 2 * k ≤ ac.1.ufans.card := by
    simpa only [hΦeq] using hac_11.2.1
  have hUdrop5 : U.card - 5 * k ≤ ac.1.ufans.card := by omega
  have hcnt_le : G.colorCount pr.1.coloring α + G.colorCount pr.1.coloring β ≤
      G.colorCount χ α + G.colorCount χ β := Nat.add_le_add hpr.2.2.1 hpr.2.2.2.1
  have hmult : 48 * Δ ≤ U.card → (Δ - 1) * U.card ≤ Δ * ac.1.ufans.card := by
    intro h48
    have h24 : 24 * Δ * k ≤ U.card := mul_primeTarget_le hΔ h48
    have h5k_le : 5 * Δ * k ≤ U.card := by
      have : 5 * Δ * k ≤ 24 * Δ * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_right Δ (by omega))
      omega
    have h5le : 5 * k ≤ U.card := by
      have : 5 * k ≤ 5 * Δ * k := by
        calc 5 * k = 5 * 1 * k := by omega
          _ ≤ 5 * Δ * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 5 hΔ)
      omega
    have hmul1 : Δ * (U.card - 5 * k) ≤ Δ * ac.1.ufans.card := Nat.mul_le_mul_left Δ hUdrop5
    have hmul2 : Δ * (U.card - 5 * k) + 5 * Δ * k = Δ * U.card := by
      have : Δ * (U.card - 5 * k + 5 * k) = Δ * U.card := by rw [Nat.sub_add_cancel h5le]
      rw [Nat.mul_add] at this
      have h5eq : Δ * (5 * k) = 5 * Δ * k := by ring
      omega
    have hsubΔ : (Δ - 1) * U.card + U.card = Δ * U.card := by
      have : (Δ - 1 + 1) * U.card = Δ * U.card := by congr 1; omega
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  dsimp only [colorUFansRoundK]
  refine ⟨hext, hsub, hac_11.1, ?_, hUdrop5, ?_, hmult, ?_⟩
  · show k ≤ 3 * ac.2.1.card
    simpa only [hΦeq] using hac_9.2.2.1
  · show ac.1.ufans.card + ac.2.1.card ≤ U.card
    have hpr_le := hpr.2.2.2.2.2.2.1
    omega
  · have hpr_steps := hpr.2.2.2.2.2.2.2
    rw [hΦeq] at hac_10
    show 1 + pr.2.2 + ac.2.2 ≤
      1 + 2 * (G.colorCount χ α + G.colorCount χ β) + 14 * k + pr.2.1 * (396 * (G.edges.card / U.card))
    omega

/-- **Algorithm 6 (`Color-U-Fans`, `color-ufans.tex:9-21`; Appendix A Lemma A.8)** for an arbitrary
palette `[κ]`, run on a list `roundChoices` of per-round sample lists (of length `Δ / 2`), with
the smallest repair guard `lam0 ≤ 2 * U.card` before each round.

Departure from the paper: Algorithm 6 (`color-ufans.tex:14`) runs `Δ / 2` unconditional rounds;
when `|U_init| < 48 * Δ`, each round has target `1` and can remove up to `5` u-fans, which may
empty `U` or let `m / |U|` blow up beyond `O(m / λ₀)`. Adding the single guard `lam0 ≤ 2 * U.card`
never fires when `λ₀ ≥ 96 * Δ` (`colorUFansRunK_no_guard_of_large`), and for small `λ₀` guarantees
`|U| ≥ λ₀ / 2` before every executed round, `Ω(λ₀)` newly colored edges, and `O(m / λ₀)` time per
`Prime-U-Fans` iteration. See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8". -/
noncomputable def colorUFansRunK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    (E → Option ℕ) → Finset (UFan V E) → List (List (UFan V E)) →
      (E → Option ℕ) × Finset (UFan V E) × Finset E × ℕ × ℕ
  | χ, U, [] => (χ, U, ∅, 0, 0)
  | χ, U, cs :: rest =>
    if lam0 ≤ 2 * U.card then
      let r := G.colorUFansRoundK Δ κ pickColors pickFan hpick χ U cs
      let r' := G.colorUFansRunK Δ κ lam0 pickColors pickFan hpick r.1 r.2.1 rest
      (r'.1, r'.2.1, r.2.2.1 ∪ r'.2.2.1, r.2.2.2.1 + r'.2.2.2.1, r.2.2.2.2 + r'.2.2.2.2)
    else
      (χ, U, ∅, 0, 0)

/-- Validity and completion predicate for a list of per-round choice lists for `colorUFansRunK`. -/
noncomputable def ColorUFansValidRoundsK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    (E → Option ℕ) → Finset (UFan V E) → List (List (UFan V E)) → Prop
  | _, _, [] => True
  | χ, U, cs :: rest =>
    lam0 ≤ 2 * U.card →
      G.PrimeUFansValidChoicesK Δ κ (pickColors χ).1 (pickColors χ).2 χ U cs ∧
      primeTarget Δ U.card ≤
        (G.primeUFansK Δ κ (pickColors χ).1 (pickColors χ).2 χ U cs).1.primed.card ∧
      let r := G.colorUFansRoundK Δ κ pickColors pickFan hpick χ U cs
      G.ColorUFansValidRoundsK Δ κ lam0 pickColors pickFan hpick r.1 r.2.1 rest

/-- Arithmetic helper: when `lam0 ≤ 2 * lam` and `2 * lam0 ≤ m`, we have
`396 * (m / lam) ≤ 990 * (m / lam0)`. -/
private theorem mul_div_le_of_half {m lam0 lam : ℕ}
    (hm : 2 * lam0 ≤ m) (hlam0 : 1 ≤ lam0) (hhalf : lam0 ≤ 2 * lam) :
    396 * (m / lam) ≤ 990 * (m / lam0) := by
  have h2 : 2 ≤ m / lam0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlam : 1 ≤ lam := by omega
  have hdiv : m / lam ≤ 2 * (m / lam0) + 1 := by
    have hm_eq := Nat.div_add_mod m lam0
    have hmod : m % lam0 < lam0 := Nat.mod_lt _ (by omega)
    have hlt : m < lam * (2 * (m / lam0) + 2) := by
      have h1 : m < lam0 * (m / lam0 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2' : lam0 * (m / lam0 + 1) ≤ (2 * lam) * (m / lam0 + 1) :=
        Nat.mul_le_mul_right _ hhalf
      have h3 : (2 * lam) * (m / lam0 + 1) = lam * (2 * (m / lam0) + 2) := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < lam)).mpr (by rw [Nat.mul_comm _ lam]; exact hlt)
    omega
  omega

/-- **Section 8.3 Bernoulli decay (general palette `[κ]`)**: whenever `96 * Δ ≤ lam0` and
`(lam0 : ℝ) * (1 - 1 / Δ) ^ r₀ ≤ U.card` with `r₀ + roundChoices.length ≤ Δ / 2`, every round
maintains `|U| ≥ λ₀ * (1 - 1 / Δ)^r ≥ λ₀ / 2 ≥ 48 * Δ`, so the guard `lam0 ≤ 2 * U.card` never
fires throughout `colorUFansRunK`. -/
theorem colorUFansRunK_no_guard_of_large [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 : ℕ} (hΔ : 2 ≤ Δ) (h96 : 96 * Δ ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    {roundChoices : List (List (UFan V E))} {r₀ : ℕ}
    (hlen : r₀ + roundChoices.length ≤ Δ / 2)
    (hU_bern : (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r₀ ≤ (U.card : ℝ))
    (hval : G.ColorUFansValidRoundsK Δ κ lam0 pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRunK Δ κ lam0 pickColors pickFan hpick χ U roundChoices
    (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ (r₀ + roundChoices.length) ≤ (res.2.1.card : ℝ) ∧
    lam0 ≤ 2 * res.2.1.card := by
  induction roundChoices generalizing χ U r₀ with
  | nil =>
    simp only [colorUFansRunK, List.length_nil, Nat.add_zero]
    have hb := bernoulli_lower_bound hΔ (by omega : r₀ ≤ Δ / 2)
    have hlam_nn : (0 : ℝ) ≤ lam0 := Nat.cast_nonneg lam0
    have hhalf_r : (lam0 : ℝ) / 2 ≤ (U.card : ℝ) := by nlinarith
    have hhalf : lam0 ≤ 2 * U.card := by exact_mod_cast (by linarith : (lam0 : ℝ) ≤ 2 * (U.card : ℝ))
    exact ⟨hU_bern, hhalf⟩
  | cons cs rest ih =>
    have hb0 := bernoulli_lower_bound hΔ (by omega : r₀ ≤ Δ / 2)
    have hlam_nn : (0 : ℝ) ≤ lam0 := Nat.cast_nonneg lam0
    have hhalf0_r : (lam0 : ℝ) / 2 ≤ (U.card : ℝ) := by nlinarith
    have hhalf0 : lam0 ≤ 2 * U.card := by exact_mod_cast (by linarith : (lam0 : ℝ) ≤ 2 * (U.card : ℝ))
    have h48 : 48 * Δ ≤ U.card := by omega
    obtain ⟨hval1, hdone1, hval_rest⟩ := hval hhalf0
    have hr := colorUFansRoundK_spec (by omega : 1 ≤ Δ) pickColors hpcol pickFan hpick hχ hU
      (by omega) hval1 hdone1
    set r := G.colorUFansRoundK Δ κ pickColors pickFan hpick χ U cs
    have hmult_nat : (Δ - 1) * U.card ≤ Δ * r.2.1.card := hr.2.2.2.2.2.2.1 h48
    have hΔ_pos : (0 : ℝ) < Δ := by positivity
    have hU_next : (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ (r₀ + 1) ≤ (r.2.1.card : ℝ) := by
      have hs : ((Δ - 1 : ℕ) : ℝ) * (U.card : ℝ) ≤ (Δ : ℝ) * (r.2.1.card : ℝ) := by
        exact_mod_cast hmult_nat
      have hcast : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
      rw [hcast] at hs
      have hfac : (U.card : ℝ) * (1 - 1 / (Δ : ℝ)) ≤ (r.2.1.card : ℝ) := by
        have heq : (U.card : ℝ) * (1 - 1 / (Δ : ℝ)) = ((Δ : ℝ) - 1) * (U.card : ℝ) / (Δ : ℝ) := by
          field_simp
        rw [heq, div_le_iff₀ hΔ_pos]
        linarith
      have hnn : (0 : ℝ) ≤ 1 - 1 / (Δ : ℝ) := by
        have : (1 : ℝ) / Δ ≤ 1 := by rw [div_le_one hΔ_pos]; exact_mod_cast (by omega : 1 ≤ Δ)
        linarith
      calc (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ (r₀ + 1)
          = ((lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r₀) * (1 - 1 / (Δ : ℝ)) := by rw [pow_succ, mul_assoc]
        _ ≤ (U.card : ℝ) * (1 - 1 / (Δ : ℝ)) := mul_le_mul_of_nonneg_right hU_bern hnn
        _ ≤ (r.2.1.card : ℝ) := hfac
    have hih := ih hr.1.1 hr.2.2.1 (r₀ := r₀ + 1) (by simp only [List.length_cons] at hlen; omega)
      hU_next hval_rest
    dsimp only [colorUFansRunK]
    rw [ite_eq_left_iff.mpr fun h => absurd hhalf0 h]
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hih

/-- Inductive specification of `colorUFansRunK` over any list of per-round choices when `Δ ≤ κ`. -/
theorem colorUFansRunK_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hΔκ : Δ ≤ κ)
    (hm : 2 * lam0 ≤ G.edges.card) (hlam0 : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hUle : U.card ≤ lam0)
    {roundChoices : List (List (UFan V E))}
    (hval : G.ColorUFansValidRoundsK Δ κ lam0 pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRunK Δ κ lam0 pickColors pickFan hpick χ U roundChoices
    G.ExtendsTo κ χ res.1 res.2.2.1 ∧
    res.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans κ res.1 res.2.1 ∧
    res.2.1.card + res.2.2.1.card ≤ U.card ∧
    ∃ execRounds sSmall sLarge : ℕ,
      execRounds ≤ roundChoices.length ∧
      execRounds ≤ sSmall + sLarge ∧
      sSmall + res.2.1.card ≤ U.card ∧
      24 * Δ * sLarge ≤ execRounds * lam0 ∧
      sSmall + sLarge ≤ 3 * res.2.2.1.card ∧
      U.card - 5 * (sSmall + sLarge) ≤ res.2.1.card ∧
      execRounds * lam0 ≤ 96 * Δ * (sSmall + sLarge) ∧
      (lam0 ≤ 2 * res.2.1.card → execRounds = roundChoices.length) ∧
      res.2.2.2.2 * Δ ≤
        execRounds * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge) * Δ +
        res.2.2.2.1 * (990 * (G.edges.card / lam0)) * Δ := by
  induction roundChoices generalizing χ U with
  | nil =>
    simp only [colorUFansRunK, List.length_nil]
    exact ⟨⟨hχ, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
      Finset.empty_subset _, hU, by simp,
      0, 0, 0, le_rfl, le_rfl, by simp, by simp, by simp, by simp, by simp, fun _ => rfl, by simp⟩
  | cons cs rest ih =>
    dsimp only [colorUFansRunK]
    by_cases hguard : lam0 ≤ 2 * U.card
    · rw [ite_eq_left_iff.mpr fun h => absurd hguard h]
      obtain ⟨hval1, hdone1, hval_rest⟩ := hval hguard
      have hUpos : 1 ≤ U.card := by omega
      have hr := colorUFansRoundK_spec (by omega : 1 ≤ Δ) pickColors hpcol pickFan hpick
        hχ hU hUpos hval1 hdone1
      set k := primeTarget Δ U.card
      set r := G.colorUFansRoundK Δ κ pickColors pickFan hpick χ U cs
      have hih := ih hr.1.1 hr.2.2.1 (by have := hr.2.2.2.2.2.1; omega) hval_rest
      set r' := G.colorUFansRunK Δ κ lam0 pickColors pickFan hpick r.1 r.2.1 rest
      obtain ⟨hext', hsub', hU', hdrop', exec', sSmall', sLarge', hexle', hex_le_s',
        hsm', hlg', hcol', hU5', hlow', hfull', hst'⟩ := hih
      have hdisj_C : Disjoint r.2.2.1 r'.2.2.1 := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        exact hr.1.2.1 e he₁ (mem_uncolored.mp (hsub' he₂)).2
      have hcard_C : (r.2.2.1 ∪ r'.2.2.1).card = r.2.2.1.card + r'.2.2.1.card :=
        Finset.card_union_of_disjoint hdisj_C
      have hext_all : G.ExtendsTo κ χ r'.1 (r.2.2.1 ∪ r'.2.2.1) :=
        hr.1.trans (fun e he => (mem_uncolored.mp (hr.2.1 he)).1) hext'
      have hsub_all : r.2.2.1 ∪ r'.2.2.1 ⊆ G.uncolored χ := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hr.2.1 h1
        · exact (Finset.mem_sdiff.mp (hr.1.uncolored_subset (hsub' h2))).1
      have hlc := hpcol χ hχ
      have h2m : Δ * (G.colorCount χ (pickColors χ).1 + G.colorCount χ (pickColors χ).2) ≤
          2 * G.edges.card :=
        le_trans (Nat.mul_le_mul_right _ hΔκ) hlc.mul_add_le
      have hdiv_le : 396 * (G.edges.card / U.card) ≤ 990 * (G.edges.card / lam0) :=
        mul_div_le_of_half hm hlam0 hguard
      have hr_steps_Δ : r.2.2.2.2 * Δ ≤
          (Δ + 4 * G.edges.card) + 14 * k * Δ +
          r.2.2.2.1 * (990 * (G.edges.card / lam0)) * Δ := by
        have h1 : r.2.2.2.2 ≤ 1 + 2 * (G.colorCount χ (pickColors χ).1 +
            G.colorCount χ (pickColors χ).2) + 14 * k +
            r.2.2.2.1 * (990 * (G.edges.card / lam0)) := by
          have := hr.2.2.2.2.2.2.2
          have hmul : r.2.2.2.1 * (396 * (G.edges.card / U.card)) ≤
              r.2.2.2.1 * (990 * (G.edges.card / lam0)) := Nat.mul_le_mul_left _ hdiv_le
          omega
        have hmul := Nat.mul_le_mul_right Δ h1
        have hcalc : (1 + 2 * (G.colorCount χ (pickColors χ).1 + G.colorCount χ (pickColors χ).2) +
            14 * k + r.2.2.2.1 * (990 * (G.edges.card / lam0))) * Δ =
            Δ + 2 * (Δ * (G.colorCount χ (pickColors χ).1 + G.colorCount χ (pickColors χ).2)) +
            14 * k * Δ + r.2.2.2.1 * (990 * (G.edges.card / lam0)) * Δ := by ring
        omega
      have hk_pos : 1 ≤ k := primeTarget_pos (by omega) hUpos
      have hk_96 : lam0 ≤ 96 * Δ * k := by
        have hle : U.card ≤ 48 * Δ * k := le_mul_primeTarget (by omega : 1 ≤ Δ) (lam := U.card)
        have h2mul : 2 * (48 * Δ * k) = 96 * Δ * k := by ring
        omega
      have hsplit_sl : ∃ sSmall'' sLarge'' : ℕ,
          sSmall'' + sLarge'' = k + (sSmall' + sLarge') ∧
          sSmall'' + r'.2.1.card ≤ U.card ∧
          24 * Δ * sLarge'' ≤ (exec' + 1) * lam0 := by
        by_cases hsmall : U.card ≤ 48 * Δ
        · have hk1 : k = 1 := primeTarget_eq_one_of_le (by omega) hUpos hsmall
          refine ⟨sSmall' + 1, sLarge', by omega, ?_, ?_⟩
          · have hc1 : 1 ≤ r.2.2.1.card := by have := hr.2.2.2.1; omega
            have hdrop1 : r.2.1.card + r.2.2.1.card ≤ U.card := hr.2.2.2.2.2.1
            omega
          · have : (exec' + 1) * lam0 = exec' * lam0 + lam0 := by ring
            omega
        · have h24k : 24 * Δ * k ≤ lam0 :=
            le_trans (mul_primeTarget_le (by omega) (by omega)) hUle
          refine ⟨sSmall', sLarge' + k, by omega, ?_, ?_⟩
          · have hdrop1 : r.2.1.card + r.2.2.1.card ≤ U.card := hr.2.2.2.2.2.1
            omega
          · have h1 : 24 * Δ * (sLarge' + k) = 24 * Δ * sLarge' + 24 * Δ * k := by ring
            have h2 : (exec' + 1) * lam0 = exec' * lam0 + lam0 := by ring
            omega
      obtain ⟨sSmall'', sLarge'', hsum_sl, hsm'', hlg''⟩ := hsplit_sl
      dsimp only
      refine ⟨hext_all, hsub_all, hU', ?_, exec' + 1, sSmall'', sLarge'', ?_, ?_, hsm'', hlg'',
        ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := hr.2.2.2.2.2.1
        omega
      · simp only [List.length_cons]; omega
      · omega
      · have h1 := hr.2.2.2.1
        omega
      · have h1 := hr.2.2.2.2.1
        omega
      · have hL : (exec' + 1) * lam0 = exec' * lam0 + lam0 := by ring
        have hR : 96 * Δ * (sSmall'' + sLarge'') = 96 * Δ * k + 96 * Δ * (sSmall' + sLarge') := by
          rw [hsum_sl]; ring
        omega
      · intro h2r'
        simp only [List.length_cons]
        have := hfull' h2r'
        omega
      · have hL : (r.2.2.2.2 + r'.2.2.2.2) * Δ = r.2.2.2.2 * Δ + r'.2.2.2.2 * Δ := by ring
        have hR1 : (exec' + 1) * (Δ + 4 * G.edges.card) =
            exec' * (Δ + 4 * G.edges.card) + (Δ + 4 * G.edges.card) := by ring
        have hR2 : 14 * (sSmall'' + sLarge'') * Δ =
            14 * k * Δ + 14 * (sSmall' + sLarge') * Δ := by rw [hsum_sl]; ring
        have hR3 : (r.2.2.2.1 + r'.2.2.2.1) * (990 * (G.edges.card / lam0)) * Δ =
            r.2.2.2.1 * (990 * (G.edges.card / lam0)) * Δ +
            r'.2.2.2.1 * (990 * (G.edges.card / lam0)) * Δ := by ring
        omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hguard]
      exact ⟨⟨hχ, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
        Finset.empty_subset _, hU, by simp,
        0, 0, 0, Nat.zero_le _, le_rfl, by simp, by simp, by simp, by simp, by simp,
        fun h => absurd h hguard, by simp⟩

/-- **Lemma 6.3 / Lemma A.8 (counting and deterministic runtime part, general palette `[κ]`)**
(Section 8.3, `color-ufans.tex:234-241`; Appendix A, `vizing-for-multi.tex:91-96`):
Given any loopless multigraph `G`, parameters `Δ, κ` with `2 ≤ Δ` and `Δ ≤ κ` (e.g. `κ = Δ + μ`
or `κ = Δ + 1`), a partial `κ`-edge coloring `χ`, and a separable collection `U` of
`lam0 = U.card ≥ 1` u-fans, running Algorithm 6 (`Color-U-Fans`) for `Δ / 2` rounds with guard
`lam0 ≤ 2 * |U|`:
1. Extends `χ` to a set `C ⊆ G.uncolored χ` with `U.card ≤ 864 * C.card` (`Ω(λ₀)` newly colored).
2. Preserves separability of `U`, and whenever `96 * Δ ≤ U.card` keeps `|U| ≥ λ₀ / 2` throughout
   (so the guard never fires).
3. Runs in at most `17 * m + t * (990 * (m / λ₀))` steps, where `t` is the total number of
   `Prime-U-Fans` iterations across all executed rounds. -/
theorem lemma_6_3_counting_kappa [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hΔκ : Δ ≤ κ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlam : 1 ≤ U.card)
    {roundChoices : List (List (UFan V E))}
    (hlen : roundChoices.length = Δ / 2)
    (hval : G.ColorUFansValidRoundsK Δ κ U.card pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRunK Δ κ U.card pickColors pickFan hpick χ U roundChoices
    G.ExtendsTo κ χ res.1 res.2.2.1 ∧
    res.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans κ res.1 res.2.1 ∧
    U.card ≤ 864 * res.2.2.1.card ∧
    (G.uncolored res.1).card + res.2.2.1.card ≤ (G.uncolored χ).card ∧
    (96 * Δ ≤ U.card → U.card ≤ 2 * res.2.1.card) ∧
    res.2.2.2.2 ≤ 17 * G.edges.card + res.2.2.2.1 * (990 * (G.edges.card / U.card)) := by
  have hm : 2 * U.card ≤ G.edges.card := hU.two_mul_card_le
  have hspec := colorUFansRunK_spec hΔ hΔκ hm hlam pickColors hpcol pickFan hpick hχ hU le_rfl hval
  obtain ⟨hext, hsub, hU', _, execRounds, sSmall, sLarge, hexle, hex_le_s, hsm, hlg,
    hcol, hU5, hlow, hfull, hst⟩ := hspec
  set res := G.colorUFansRunK Δ κ U.card pickColors pickFan hpick χ U roundChoices
  refine ⟨hext, hsub, hU', ?_, ?_, ?_, ?_⟩
  · by_cases hhalf : U.card ≤ 2 * res.2.1.card
    · have hex_eq : execRounds = Δ / 2 := (hfull hhalf).trans hlen
      have h3R : Δ ≤ 3 * (Δ / 2) := by omega
      have hmul : Δ * U.card ≤ 288 * Δ * (sSmall + sLarge) := by
        calc Δ * U.card ≤ 3 * (Δ / 2) * U.card := Nat.mul_le_mul_right U.card h3R
          _ = 3 * ((Δ / 2) * U.card) := by ring
          _ ≤ 3 * (96 * Δ * (sSmall + sLarge)) := Nat.mul_le_mul_left 3 (hex_eq ▸ hlow)
          _ = 288 * Δ * (sSmall + sLarge) := by ring
      have hlam_s : U.card ≤ 288 * (sSmall + sLarge) :=
        Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm 288 Δ, Nat.mul_assoc] at hmul; exact hmul)
          (by omega : 0 < Δ)
      omega
    · omega
  · have h1 := Finset.card_le_card hext.uncolored_subset
    have h2 := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · intro h96
    exact (colorUFansRunK_no_guard_of_large hΔ h96 pickColors hpcol pickFan hpick hχ hU
      (r₀ := 0) (by omega) (by simp) hval).2
  · have hΔpos : 0 < Δ := by omega
    have hex_half : execRounds ≤ Δ / 2 := by omega
    have hlg_le : 48 * sLarge ≤ U.card := by
      have h1 : 48 * Δ * sLarge ≤ 2 * (execRounds * U.card) := by
        have : 48 * Δ * sLarge = 2 * (24 * Δ * sLarge) := by ring
        omega
      have h2 : 2 * (execRounds * U.card) ≤ Δ * U.card := by
        calc 2 * (execRounds * U.card) = (2 * execRounds) * U.card := by ring
          _ ≤ Δ * U.card := Nat.mul_le_mul_right U.card (by omega)
      have h3 : Δ * (48 * sLarge) ≤ Δ * U.card := by
        have : Δ * (48 * sLarge) = 48 * Δ * sLarge := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h3 hΔpos
    have hs_le : sSmall + sLarge ≤ 2 * U.card := by omega
    have ha : execRounds * Δ ≤ G.edges.card * Δ := Nat.mul_le_mul_right Δ (by omega)
    have hb : execRounds * (4 * G.edges.card) ≤ 2 * G.edges.card * Δ := by
      calc execRounds * (4 * G.edges.card) = (2 * execRounds) * (2 * G.edges.card) := by ring
        _ ≤ Δ * (2 * G.edges.card) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * G.edges.card * Δ := by ring
    have hc : 14 * (sSmall + sLarge) * Δ ≤ 14 * G.edges.card * Δ := by
      calc 14 * (sSmall + sLarge) * Δ ≤ 14 * (2 * U.card) * Δ :=
            Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 14 hs_le)
        _ ≤ 14 * G.edges.card * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 14 hm)
    have hsplit : execRounds * (Δ + 4 * G.edges.card) =
        execRounds * Δ + execRounds * (4 * G.edges.card) := by ring
    have hsum : G.edges.card * Δ + 2 * G.edges.card * Δ + 14 * G.edges.card * Δ =
        17 * G.edges.card * Δ := by ring
    have htot : res.2.2.2.2 * Δ ≤
        (17 * G.edges.card + res.2.2.2.1 * (990 * (G.edges.card / U.card))) * Δ := by
      have hadd : (17 * G.edges.card + res.2.2.2.1 * (990 * (G.edges.card / U.card))) * Δ =
          17 * G.edges.card * Δ + res.2.2.2.1 * (990 * (G.edges.card / U.card)) * Δ := by ring
      omega
    exact Nat.le_of_mul_le_mul_right htot hΔpos

/-! ### Simple-graph (`κ = Δ + 1`) specializations -/

/-- **One outer iteration of Algorithm 6 (`Color-U-Fans`)** at palette size `Δ + 1`
(specialization of `colorUFansRoundK`). -/
noncomputable def colorUFansRound [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ : E → Option ℕ) (U : Finset (UFan V E)) (choices : List (UFan V E)) :
    (E → Option ℕ) × Finset (UFan V E) × Finset E × ℕ × ℕ :=
  G.colorUFansRoundK Δ (Δ + 1) pickColors pickFan hpick χ U choices

theorem colorUFansRound_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlam : 1 ≤ U.card)
    {choices : List (UFan V E)}
    (hval : G.PrimeUFansValidChoices Δ (pickColors χ).1 (pickColors χ).2 χ U choices)
    (hdone : primeTarget Δ U.card ≤
      (G.primeUFans Δ (pickColors χ).1 (pickColors χ).2 χ U choices).1.primed.card) :
    let r := G.colorUFansRound Δ pickColors pickFan hpick χ U choices
    let k := primeTarget Δ U.card
    G.ExtendsTo (Δ + 1) χ r.1 r.2.2.1 ∧
    r.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans (Δ + 1) r.1 r.2.1 ∧
    k ≤ 3 * r.2.2.1.card ∧
    U.card - 5 * k ≤ r.2.1.card ∧
    r.2.1.card + r.2.2.1.card ≤ U.card ∧
    (48 * Δ ≤ U.card → (Δ - 1) * U.card ≤ Δ * r.2.1.card) ∧
    r.2.2.2.2 ≤ 1 + 2 * (G.colorCount χ (pickColors χ).1 + G.colorCount χ (pickColors χ).2) +
      14 * k + r.2.2.2.1 * (396 * (G.edges.card / U.card)) :=
  colorUFansRoundK_spec hΔ pickColors hpcol pickFan hpick hχ hU hlam hval hdone

/-- **Algorithm 6 (`Color-U-Fans`)** at palette size `Δ + 1` (specialization of `colorUFansRunK`).

Departure from the paper: Algorithm 6 (`color-ufans.tex:14`) runs `Δ / 2` unconditional rounds;
when `|U_init| < 48 * Δ`, each round can remove up to `5` u-fans and empty `U` or blow up
`m / |U|`. Adding the guard `lam0 ≤ 2 * U.card` never fires when `λ₀ ≥ 96 * Δ`
(`colorUFansRun_no_guard_of_large`) and keeps `|U| ≥ λ₀ / 2` before every executed round for small
`λ₀`. See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8". -/
noncomputable def colorUFansRun [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    (E → Option ℕ) → Finset (UFan V E) → List (List (UFan V E)) →
      (E → Option ℕ) × Finset (UFan V E) × Finset E × ℕ × ℕ :=
  G.colorUFansRunK Δ (Δ + 1) lam0 pickColors pickFan hpick

/-- Validity and completion predicate for `colorUFansRun` at palette size `Δ + 1`. -/
abbrev ColorUFansValidRounds [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    (E → Option ℕ) → Finset (UFan V E) → List (List (UFan V E)) → Prop :=
  G.ColorUFansValidRoundsK Δ (Δ + 1) lam0 pickColors pickFan hpick

theorem colorUFansRun_no_guard_of_large [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 : ℕ} (hΔ : 2 ≤ Δ) (h96 : 96 * Δ ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    {roundChoices : List (List (UFan V E))} {r₀ : ℕ}
    (hlen : r₀ + roundChoices.length ≤ Δ / 2)
    (hU_bern : (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ r₀ ≤ (U.card : ℝ))
    (hval : G.ColorUFansValidRounds Δ lam0 pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRun Δ lam0 pickColors pickFan hpick χ U roundChoices
    (lam0 : ℝ) * (1 - 1 / (Δ : ℝ)) ^ (r₀ + roundChoices.length) ≤ (res.2.1.card : ℝ) ∧
    lam0 ≤ 2 * res.2.1.card :=
  colorUFansRunK_no_guard_of_large hΔ h96 pickColors hpcol pickFan hpick hχ hU hlen hU_bern hval

theorem colorUFansRun_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 : ℕ} (hΔ : 2 ≤ Δ)
    (hm : 2 * lam0 ≤ G.edges.card) (hlam0 : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hUle : U.card ≤ lam0)
    {roundChoices : List (List (UFan V E))}
    (hval : G.ColorUFansValidRounds Δ lam0 pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRun Δ lam0 pickColors pickFan hpick χ U roundChoices
    G.ExtendsTo (Δ + 1) χ res.1 res.2.2.1 ∧
    res.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans (Δ + 1) res.1 res.2.1 ∧
    res.2.1.card + res.2.2.1.card ≤ U.card ∧
    ∃ execRounds sSmall sLarge : ℕ,
      execRounds ≤ roundChoices.length ∧
      execRounds ≤ sSmall + sLarge ∧
      sSmall + res.2.1.card ≤ U.card ∧
      24 * Δ * sLarge ≤ execRounds * lam0 ∧
      sSmall + sLarge ≤ 3 * res.2.2.1.card ∧
      U.card - 5 * (sSmall + sLarge) ≤ res.2.1.card ∧
      execRounds * lam0 ≤ 96 * Δ * (sSmall + sLarge) ∧
      (lam0 ≤ 2 * res.2.1.card → execRounds = roundChoices.length) ∧
      res.2.2.2.2 * Δ ≤
        execRounds * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge) * Δ +
        res.2.2.2.1 * (990 * (G.edges.card / lam0)) * Δ :=
  colorUFansRunK_spec hΔ (Nat.le_succ Δ) hm hlam0 pickColors hpcol pickFan hpick hχ hU hUle hval

/-- **Lemma 6.3 (Counting and deterministic runtime part, palette `Δ + 1`)**:
Specialization of `lemma_6_3_counting_kappa` to `κ = Δ + 1`. -/
theorem lemma_6_3_counting [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlam : 1 ≤ U.card)
    {roundChoices : List (List (UFan V E))}
    (hlen : roundChoices.length = Δ / 2)
    (hval : G.ColorUFansValidRounds Δ U.card pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRun Δ U.card pickColors pickFan hpick χ U roundChoices
    G.ExtendsTo (Δ + 1) χ res.1 res.2.2.1 ∧
    res.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans (Δ + 1) res.1 res.2.1 ∧
    U.card ≤ 864 * res.2.2.1.card ∧
    (G.uncolored res.1).card + res.2.2.1.card ≤ (G.uncolored χ).card ∧
    (96 * Δ ≤ U.card → U.card ≤ 2 * res.2.1.card) ∧
    res.2.2.2.2 ≤ 17 * G.edges.card + res.2.2.2.1 * (990 * (G.edges.card / U.card)) :=
  lemma_6_3_counting_kappa hΔ (Nat.le_succ Δ) pickColors hpcol pickFan hpick hχ hU hlam hlen hval

/-! ### Non-vacuity check -/

/-- Existence witness verifying that the hypotheses of `lemma_6_3_counting` and
`colorUFansSeq_step_spec` are simultaneously satisfiable (on the 3-vertex star `K_{1,2}` with
`Δ = 2` and `1` u-fan). -/
theorem colorUFans_hypotheses_satisfiable :
    ∃ (G : EdgeGraph (Fin 3) (Fin 2)) (χ : Fin 2 → Option ℕ) (U : Finset (UFan (Fin 3) (Fin 2))),
      G.maxDeg = 2 ∧
      G.IsPartialColoring 3 χ ∧
      G.IsSeparableUFans 3 χ U ∧
      U.card = 1 := by
  let G : EdgeGraph (Fin 3) (Fin 2) :=
    { edges := Finset.univ
      ends := fun i => if i = 0 then s(0, 1) else s(0, 2)
      loopless := fun i _ => by fin_cases i <;> decide }
  let χ : Fin 2 → Option ℕ := fun _ => none
  let f : UFan (Fin 3) (Fin 2) := ⟨0, 1, 2, 0, 1, 1, 2⟩
  refine ⟨G, χ, {f}, ?_, ?_, ?_, by simp⟩
  · decide
  · refine ⟨fun _ _ _ h => by simp [χ] at h, fun _ _ _ _ _ _ _ h => by simp [χ] at h⟩
  · refine IsSeparableUFans.of_fields ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_singleton] at hg; subst hg
      refine ⟨by decide, by decide, by decide, by decide,
        Finset.mem_univ _, rfl, rfl, Finset.mem_univ _, rfl, rfl,
        mem_miss.mpr ⟨by decide, fun _ _ _ h => by simp [χ] at h⟩,
        mem_miss.mpr ⟨by decide, fun _ _ _ h => by simp [χ] at h⟩,
        mem_miss.mpr ⟨by decide, fun _ _ _ h => by simp [χ] at h⟩⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_singleton] at hg₁ hg₂
      exact absurd (hg₁.trans hg₂.symm) hne
    · intro _ g₁ hg₁ g₂ hg₂ _ _ _
      rw [Finset.mem_singleton] at hg₁ hg₂
      exact hg₁.trans hg₂.symm

end EdgeGraph

end Vizing
