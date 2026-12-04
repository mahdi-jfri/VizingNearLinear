module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.ColorUFans
import Mathlib.Tactic.Ring

/-!
# Sequential interface of `Color-U-Fans` for Lemma 10.1 (Section 10 & Appendix A)

This file provides the flattened sequential transition view of Algorithm 6 (`Color-U-Fans`, with
the paper's Algorithm 7 `Prime-U-Fans` using per-call `λ ← |U|` and `|Φ| < λ / (48 * Δ)` plus the
smallest repair guard `λ₀ ≤ 2 * |U|`) for both loopless multigraphs with palette `[κ]`
(`G.maxDeg ≤ Δ`, `Δ ≤ κ ≤ 2 * Δ`) and the simple-graph palette `κ = Δ + 1`, where all `while`-loop
iterations of `Prime-U-Fans` across all executed rounds are numbered sequentially `1, 2, …, t`:

* `ColorUFansSeqState`, `ColorUFansSeqState.active`, `colorUFansSeqInit`,
  `colorUFansSeqStepK` / `colorUFansSeqStep`, `colorUFansSeqRunK` / `colorUFansSeqRun`,
  `colorUFansSeqRunSuccsK` / `colorUFansSeqRunSuccs`,
  `ColorUFansSeqValidChoicesK` / `ColorUFansSeqValidChoices`,
  `ColorUFansSeqInvK` / `ColorUFansSeqInv`, `colorUFansSeqInit_invK` / `colorUFansSeqInit_inv`.
* **`colorUFansSeq_step_specK`** (multigraph `(Δ, κ)` form) and **`colorUFansSeq_step_spec`**
  (simple-graph `κ = Δ + 1` form): at every active step (`st.round < Δ / 2 ∧ lam0 ≤ 2 * st.roundLam`):
  1. `st.roundLam ≤ 2 * |U|` and `1 ≤ |U|` (so `U` is non-empty and uniform sampling is well-defined),
  2. `st.succCount < lam0` (deterministic upper bound `s = lam0` on total successes, matching
     `Vizing.lemma_10_1_tail` in `Vizing/Prob/Binomial.lean` with `lam0 / 100 ≤ lam0`),
  3. at least `1 / 4` of `f ∈ U` succeed (`|U| ≤ 4 * goodCount`, Lemma 8.5),
  4. every choice adds at most `780 * (m / lam0)` to `primeSteps` (Lemma 8.7), and
  5. `succCount` increases by `1` on success and `0` on failure.
  Once inactive (`¬ st.active Δ lam0`), `Color-U-Fans` has extended `χ₀` to at least
  `⌈lam0 / 864⌉` newly colored edges with `detSteps ≤ 10 * m` deterministically, and further steps
  are no-ops returning `(st, true)`.
* **`colorUFansSeqRun_specK`** and **`colorUFansSeqRun_spec`**: multi-step trace specifications
  bounding total steps by `10 * m + t * (780 * (m / lam0))` after `t` sequential iterations and
  showing that reaching `lam0` total `true` steps guarantees termination (`¬ st'.active Δ lam0`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Sequential state and transition of `Color-U-Fans` -/

/-- State of the flattened sequential view of `Color-U-Fans` (Lemma 10.1): tracks the outer round
index `round`, the per-round starting size `roundLam` (`λ ← |U|` on Line 41 of Algorithm 7), the
two least common colors `(alpha, beta)`, the inner `PrimeState`, the accumulated newly colored
edges `colored`, the total successful `Prime-U-Fans` iterations `succCount`, and the step counters
`primeSteps` and `detSteps`. -/
structure ColorUFansSeqState (V E : Type*) where
  round : ℕ
  roundLam : ℕ
  alpha : ℕ
  beta : ℕ
  prime : PrimeState V E
  colored : Finset E
  succCount : ℕ
  primeSteps : ℕ
  detSteps : ℕ

/-- Whether `Color-U-Fans` has not yet terminated: fewer than `Δ / 2` outer rounds have finished
and the smallest-repair guard `lam0 ≤ 2 * st.roundLam` holds. -/
def ColorUFansSeqState.active (Δ lam0 : ℕ) (st : ColorUFansSeqState V E) : Prop :=
  st.round < Δ / 2 ∧ lam0 ≤ 2 * st.roundLam

instance (Δ lam0 : ℕ) (st : ColorUFansSeqState V E) : Decidable (st.active Δ lam0) :=
  inferInstanceAs (Decidable (st.round < Δ / 2 ∧ lam0 ≤ 2 * st.roundLam))

/-- Initial sequential state of `Color-U-Fans`. -/
def colorUFansSeqInit (Δ : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan V E)) : ColorUFansSeqState V E :=
  let ab := pickColors χ
  { round := 0
    roundLam := U.card
    alpha := ab.1
    beta := ab.2
    prime := ⟨χ, U, ∅⟩
    colored := ∅
    succCount := 0
    primeSteps := 0
    detSteps := if 0 < Δ / 2 ∧ 1 ≤ U.card then 1 else 0 }

/-- One sequential step of `Color-U-Fans` with degree parameter `Δ` and palette `[κ]` on a sampled
u-fan `f`:
* If `Color-U-Fans` has already terminated (`¬ st.active Δ lam0`), returns `(st, true)` (no-op
  padding matching the adapted indicator sequence in Lemma 10.1).
* Otherwise runs one `Prime-U-Fans` iteration (`primeUFansStepK`) using this round's `st.roundLam`;
  whenever `|Φ|` reaches `primeTarget Δ st.roundLam`, immediately runs `Activate-U-Fans`
  (`activateUFansK`) and advances to the next outer round with `roundLam ← |U'|`.
Returns `(nextState, succeeded)`. -/
noncomputable def colorUFansSeqStepK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (st : ColorUFansSeqState V E) (f : UFan V E) : ColorUFansSeqState V E × Bool :=
  if st.active Δ lam0 then
    let r := G.primeUFansStepK κ st.roundLam st.alpha st.beta st.prime f
    if r.2.1 then
      if r.1.primed.card < primeTarget Δ st.roundLam then
        ({ st with
            prime := r.1
            succCount := st.succCount + 1
            primeSteps := st.primeSteps + r.2.2 }, true)
      else
        let ac := G.activateUFansK κ pickFan hpick r.1
        let ab' := pickColors ac.1.coloring
        let nextRound := st.round + 1
        let nextLam := ac.1.ufans.card
        ({ round := nextRound
           roundLam := nextLam
           alpha := ab'.1
           beta := ab'.2
           prime := ⟨ac.1.coloring, ac.1.ufans, ∅⟩
           colored := st.colored ∪ ac.2.1
           succCount := st.succCount + 1
           primeSteps := st.primeSteps + r.2.2
           detSteps := st.detSteps + ac.2.2 +
             (if nextRound < Δ / 2 ∧ lam0 ≤ 2 * nextLam then 1 else 0) }, true)
    else
      ({ st with
          prime := r.1
          primeSteps := st.primeSteps + r.2.2 }, false)
  else
    (st, true)

/-- Run `colorUFansSeqStepK` sequentially on a list of sampled u-fans `choices`. -/
noncomputable def colorUFansSeqRunK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ColorUFansSeqState V E → List (UFan V E) → ColorUFansSeqState V E
  | st, [] => st
  | st, f :: rest =>
    G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick
      (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).1 rest

/-- Number of steps along `choices` where `colorUFansSeqStepK` returns `true` (equals
`∑_{i < k} X_i` in Lemma 10.1). -/
noncomputable def colorUFansSeqRunSuccsK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ColorUFansSeqState V E → List (UFan V E) → ℕ
  | _, [] => 0
  | st, f :: rest =>
    let r := G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f
    (if r.2 then 1 else 0) + G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick r.1 rest

/-- Validity of a flat sequence of sampled u-fans for `colorUFansSeqRunK`: every choice consumed
while `st.active Δ lam0` belongs to `st.prime.ufans`. -/
noncomputable def ColorUFansSeqValidChoicesK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ColorUFansSeqState V E → List (UFan V E) → Prop
  | _, [] => True
  | st, f :: rest =>
    (st.active Δ lam0 → f ∈ st.prime.ufans) ∧
    G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick
      (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).1 rest

/-! ### Global sequential invariant and Lemma 10.1 interface (general `(Δ, κ)`) -/

/-- Global invariant of `ColorUFansSeqState` maintained at every sequential step of `Color-U-Fans`
with degree parameter `Δ` and palette `[κ]`. -/
def ColorUFansSeqInvK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (χ₀ : E → Option ℕ) (st : ColorUFansSeqState V E) : Prop :=
  st.round ≤ Δ / 2 ∧
  st.roundLam ≤ lam0 ∧
  (st.active Δ lam0 → st.prime.primed.card < primeTarget Δ st.roundLam) ∧
  (¬ st.active Δ lam0 → st.prime.primed = ∅) ∧
  st.succCount ≤ lam0 ∧
  G.PrimeInvK κ st.alpha st.beta st.prime ∧
  G.ExtendsTo κ χ₀ st.prime.coloring st.colored ∧
  st.colored ⊆ G.uncolored χ₀ ∧
  st.roundLam - 3 * st.prime.primed.card ≤ st.prime.ufans.card ∧
  st.prime.ufans.card ≤ st.roundLam ∧
  ∃ sSmall sLarge : ℕ,
    st.succCount = sSmall + sLarge + st.prime.primed.card ∧
    st.round ≤ sSmall + sLarge ∧
    sSmall + st.roundLam ≤ lam0 ∧
    24 * Δ * sLarge ≤ st.round * lam0 ∧
    sSmall + sLarge ≤ 3 * st.colored.card ∧
    lam0 - 5 * (sSmall + sLarge) ≤ st.roundLam ∧
    st.round * lam0 ≤ 96 * Δ * (sSmall + sLarge) ∧
    st.detSteps * Δ ≤
      (if st.active Δ lam0 then Δ else 0) +
      st.round * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge) * Δ

theorem colorUFansSeqInit_invK [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ : ℕ} (hΔ : 2 ≤ Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparableUFans κ χ₀ U₀)
    (hlam : 1 ≤ U₀.card) :
    G.ColorUFansSeqInvK Δ κ U₀.card χ₀ (colorUFansSeqInit Δ pickColors χ₀ U₀) := by
  have hact : (colorUFansSeqInit Δ pickColors χ₀ U₀).active Δ U₀.card := by
    simp only [ColorUFansSeqState.active, colorUFansSeqInit]
    omega
  refine ⟨by simp [colorUFansSeqInit], le_rfl, ?_, fun h => absurd hact h, Nat.zero_le _,
    primeInvK_init hχ₀ hU₀ (hpcol χ₀ hχ₀),
    ⟨hχ₀, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
    Finset.empty_subset _, by simp [colorUFansSeqInit], le_rfl,
    0, 0, by simp [colorUFansSeqInit], le_rfl, by simp [colorUFansSeqInit], by simp, by simp,
    by simp [colorUFansSeqInit], by simp [colorUFansSeqInit], ?_⟩
  · intro _
    simp only [colorUFansSeqInit, Finset.card_empty]
    exact primeTarget_pos (by omega) hlam
  · rw [ite_eq_left_iff.mpr fun h => absurd hact h]
    have hcond : 0 < Δ / 2 ∧ 1 ≤ U₀.card := by omega
    simp [colorUFansSeqInit, hcond]

/-- Helper: at any active state satisfying `ColorUFansSeqInvK`, `st.succCount < lam0`. -/
private theorem succCount_lt_of_active {Δ lam0 round roundLam primedCard sSmall sLarge : ℕ}
    (hΔ : 2 ≤ Δ) (hlam : 1 ≤ lam0) (hround : round < Δ / 2)
    (hhalf : lam0 ≤ 2 * roundLam) (hrle : roundLam ≤ lam0)
    (hΦlt : primedCard < primeTarget Δ roundLam)
    (hsm : sSmall + roundLam ≤ lam0) (hlg : 24 * Δ * sLarge ≤ round * lam0) :
    sSmall + sLarge + primedCard < lam0 := by
  have hΔpos : 0 < Δ := by omega
  have hrpos : 1 ≤ roundLam := by omega
  have h2sm : 2 * sSmall ≤ lam0 := by omega
  by_cases hsmall : roundLam ≤ 48 * Δ
  · have hk1 : primeTarget Δ roundLam = 1 := primeTarget_eq_one_of_le (by omega) hrpos hsmall
    have hΦ0 : primedCard = 0 := by omega
    have h48lg : 48 * sLarge < lam0 := by
      have h2r : 2 * round < Δ := by omega
      have h1 : 48 * Δ * sLarge ≤ 2 * round * lam0 := by
        have hL : 48 * Δ * sLarge = 2 * (24 * Δ * sLarge) := by ring
        have hR : 2 * round * lam0 = 2 * (round * lam0) := by ring
        omega
      have h2 : 2 * round * lam0 < Δ * lam0 := Nat.mul_lt_mul_of_pos_right h2r (by omega)
      have h3 : Δ * (48 * sLarge) < Δ * lam0 := by
        have : Δ * (48 * sLarge) = 48 * Δ * sLarge := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h3
    omega
  · set k := primeTarget Δ roundLam
    have h24k : 24 * Δ * k ≤ lam0 :=
      le_trans (mul_primeTarget_le (by omega) (by omega)) hrle
    have h48lg : 48 * (sLarge + k) ≤ lam0 := by
      have h1 : 24 * Δ * (sLarge + k) ≤ (round + 1) * lam0 := by
        have hL : 24 * Δ * (sLarge + k) = 24 * Δ * sLarge + 24 * Δ * k := by ring
        have hR : (round + 1) * lam0 = round * lam0 + lam0 := by ring
        omega
      have h2 : 48 * Δ * (sLarge + k) ≤ Δ * lam0 := by
        have hL : 48 * Δ * (sLarge + k) = 2 * (24 * Δ * (sLarge + k)) := by ring
        have hR : 2 * (round + 1) ≤ Δ := by omega
        have hmul : 2 * ((round + 1) * lam0) ≤ Δ * lam0 := by
          calc 2 * ((round + 1) * lam0) = (2 * (round + 1)) * lam0 := by ring
            _ ≤ Δ * lam0 := Nat.mul_le_mul_right lam0 hR
        omega
      have h3 : Δ * (48 * (sLarge + k)) ≤ Δ * lam0 := by
        have : Δ * (48 * (sLarge + k)) = 48 * Δ * (sLarge + k) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h3 hΔpos
    omega

/-- Shared single-step sequential specification parameterized by Lemma 8.5 (`h85`), used for both
multigraphs (`colorUFansSeq_step_specK`) and simple graphs (`colorUFansSeq_step_spec`). -/
private theorem colorUFansSeq_step_spec_of_lemma_8_5 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hΔκ : Δ ≤ κ)
    (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (h85 : ∀ (lam' α' β' : ℕ) (st' : PrimeState V E), 1 ≤ lam' → G.PrimeInvK κ α' β' st' →
      lam' ≤ 2 * st'.ufans.card → 48 * Δ * st'.primed.card ≤ lam' →
      st'.ufans.card ≤
        4 * (st'.ufans.filter fun f => (G.primeUFansStepK κ lam' α' β' st' f).2.1 = true).card)
    {χ₀ : E → Option ℕ} {st : ColorUFansSeqState V E}
    (hinv : G.ColorUFansSeqInvK Δ κ lam0 χ₀ st) :
    (st.active Δ lam0 →
      st.roundLam ≤ 2 * st.prime.ufans.card ∧
      1 ≤ st.prime.ufans.card ∧
      st.succCount < lam0 ∧
      st.prime.ufans.card ≤ 4 * (st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true).card ∧
      ∀ f ∈ st.prime.ufans,
        let r := G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f
        G.ColorUFansSeqInvK Δ κ lam0 χ₀ r.1 ∧
        r.1.primeSteps ≤ st.primeSteps + 780 * (G.edges.card / lam0) ∧
        r.1.succCount = st.succCount + (if r.2 then 1 else 0)) ∧
    (¬ st.active Δ lam0 →
      G.ExtendsTo κ χ₀ st.prime.coloring st.colored ∧
      st.colored ⊆ G.uncolored χ₀ ∧
      lam0 ≤ 864 * st.colored.card ∧
      st.detSteps ≤ 10 * G.edges.card ∧
      ∀ f, G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f = (st, true)) := by
  obtain ⟨hRle, hlamle, hΦlt, hΦdone, hsucc_le, hPinv, hext, hsub, hUdrop3, hUle_rl,
    sSmall, sLarge, hsucc, hR_le_s, hsm, hlg, hcol_lo, hU5, hlow, hdet⟩ := hinv
  refine ⟨?_, ?_⟩
  · intro hact
    obtain ⟨hrlt, hhalf⟩ := hact
    have hrpos : 1 ≤ st.roundLam := by omega
    have hΦlt_k : st.prime.primed.card < primeTarget Δ st.roundLam := hΦlt ⟨hrlt, hhalf⟩
    have h48lt : 48 * Δ * st.prime.primed.card < st.roundLam :=
      (lt_primeTarget_iff (by omega)).mp hΦlt_k
    have hUbig : st.roundLam ≤ 2 * st.prime.ufans.card := by
      have h6 : 6 * st.prime.primed.card ≤ st.roundLam := by
        have : 6 * st.prime.primed.card ≤ 48 * Δ * st.prime.primed.card := by
          calc 6 * st.prime.primed.card ≤ 48 * 1 * st.prime.primed.card := by omega
            _ ≤ 48 * Δ * st.prime.primed.card :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 (by omega))
        omega
      omega
    have hUpos : 1 ≤ st.prime.ufans.card := by omega
    have hsucc_lt : st.succCount < lam0 := by
      rw [hsucc]
      exact succCount_lt_of_active hΔ hlam hrlt hhalf hlamle hΦlt_k hsm hlg
    have hgood : st.prime.ufans.card ≤ 4 * (st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true).card := by
      have hgood85 := h85 st.roundLam st.alpha st.beta st.prime hrpos hPinv hUbig (le_of_lt h48lt)
      have hfilt : (st.prime.ufans.filter fun f =>
          (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true) =
          (st.prime.ufans.filter fun f =>
            (G.primeUFansStepK κ st.roundLam st.alpha st.beta st.prime f).2.1 = true) := by
        ext f
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        dsimp only [colorUFansSeqStepK]
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨hrlt, hhalf⟩ h]
        cases h : (G.primeUFansStepK κ st.roundLam st.alpha st.beta st.prime f).2.1
        · simp
        · simp only [↓reduceIte]; split_ifs <;> simp
      rw [hfilt]
      exact hgood85
    refine ⟨hUbig, hUpos, hsucc_lt, hgood, fun f hfU => ?_⟩
    have hstep := primeUFansStepK_spec (lam0 := st.roundLam) hPinv hfU
    have hcost := lemma_8_7_of_half_kappa (κ := κ) (α := st.alpha) (β := st.beta) hm hlam hhalf st.prime f
    set r := G.primeUFansStepK κ st.roundLam st.alpha st.beta st.prime f
    dsimp only [colorUFansSeqStepK]
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨hrlt, hhalf⟩ h]
    cases hok : r.2.1
    · have hreq : r.1 = st.prime := hstep.2.2.2.2.1 hok
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨?_, Nat.add_le_add_left hcost _, trivial⟩
      change G.ColorUFansSeqInvK Δ κ lam0 χ₀
        { round := st.round, roundLam := st.roundLam, alpha := st.alpha, beta := st.beta,
          prime := r.1, colored := st.colored, succCount := st.succCount,
          primeSteps := st.primeSteps + r.2.2, detSteps := st.detSteps }
      rw [hreq]
      exact ⟨hRle, hlamle, hΦlt, hΦdone, hsucc_le, hPinv, hext, hsub, hUdrop3, hUle_rl,
        sSmall, sLarge, hsucc, hR_le_s, hsm, hlg, hcol_lo, hU5, hlow, hdet⟩
    · obtain ⟨hUdrop1, hUle1, hΦinc⟩ := hstep.2.2.2.2.2 hok
      have hext_r : G.ExtendsTo κ χ₀ r.1.coloring st.colored := by
        refine ⟨hstep.1.2.2.2.1, ?_, ?_⟩
        · intro e he
          have h1 := hext.2.1 e he
          intro hnone
          have hmem : e ∈ G.uncolored r.1.coloring :=
            mem_uncolored.mpr ⟨(mem_uncolored.mp (hsub he)).1, hnone⟩
          rw [hstep.2.1] at hmem
          exact h1 (mem_uncolored.mp hmem).2
        · intro e he hne hnone
          have hmem : e ∈ G.uncolored r.1.coloring := mem_uncolored.mpr ⟨he, hnone⟩
          rw [hstep.2.1] at hmem
          exact hext.2.2 e he hne (mem_uncolored.mp hmem).2
      simp only [↓reduceIte]
      by_cases hlt_k : r.1.primed.card < primeTarget Δ st.roundLam
      · rw [ite_eq_left_iff.mpr fun h => absurd hlt_k h]
        dsimp only
        refine ⟨⟨hRle, hlamle, fun _ => hlt_k, fun h => absurd ⟨hrlt, hhalf⟩ h,
          Nat.succ_le_of_lt hsucc_lt, hstep.1, hext_r, hsub, ?_, le_trans hUle1 hUle_rl,
          sSmall, sLarge, ?_, hR_le_s, hsm, hlg, hcol_lo, hU5, hlow, hdet⟩,
          Nat.add_le_add_left hcost _, rfl⟩
        · show st.roundLam - 3 * r.1.primed.card ≤ r.1.ufans.card
          omega
        · show st.succCount + 1 = sSmall + sLarge + r.1.primed.card
          omega
      · set k := primeTarget Δ st.roundLam
        have hΦeq_k : r.1.primed.card = k := by omega
        rw [ite_eq_right_iff.mpr fun h => absurd h hlt_k]
        dsimp only
        set ac := G.activateUFansK κ pickFan hpick r.1
        have hr_χ := hstep.1.2.2.2.1
        have hr_U := hstep.1.2.2.2.2.1
        have hr_Φ := hstep.1.2.2.2.2.2.1
        have hac_9 := lemma_8_9_kappa pickFan hpick hr_χ hr_U hr_Φ
        have hac_10 := lemma_8_10_exact_kappa pickFan hpick hr_χ hr_U hr_Φ
        have hac_11 := claim_8_11_kappa pickFan hpick hr_χ hr_U hr_Φ
        have hac_drop := activateUFansK_card_ufans_add_colored_le pickFan hpick hr_χ hr_U hr_Φ
        have hdisj_C : Disjoint st.colored ac.2.1 := by
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          exact hext_r.2.1 e he₁ (mem_uncolored.mp (hac_9.2.1 he₂)).2
        have hcard_C : (st.colored ∪ ac.2.1).card = st.colored.card + ac.2.1.card :=
          Finset.card_union_of_disjoint hdisj_C
        have hext_next : G.ExtendsTo κ χ₀ ac.1.coloring (st.colored ∪ ac.2.1) :=
          hext_r.trans (fun e he => (mem_uncolored.mp (hsub he)).1) hac_9.1
        have hsub_next : st.colored ∪ ac.2.1 ⊆ G.uncolored χ₀ := by
          intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hsub h1
          · exact (Finset.mem_sdiff.mp (hext_r.uncolored_subset (hac_9.2.1 h2))).1
        have hlc' := hpcol ac.1.coloring hac_9.1.1
        have hPinv' := primeInvK_init hac_9.1.1 hac_11.1 hlc'
        have h2m_r : Δ * (G.colorCount r.1.coloring st.alpha + G.colorCount r.1.coloring st.beta) ≤
            2 * G.edges.card :=
          le_trans (Nat.mul_le_mul_right _ hΔκ) hstep.1.2.2.2.2.2.2
        have hnextLam_le : ac.1.ufans.card ≤ st.roundLam := by
          have : ac.1.ufans.card ≤ r.1.ufans.card := hac_11.2.2
          omega
        have hdet_next : (st.detSteps + ac.2.2 +
            (if st.round + 1 < Δ / 2 ∧ lam0 ≤ 2 * ac.1.ufans.card then 1 else 0)) * Δ ≤
            (if st.round + 1 < Δ / 2 ∧ lam0 ≤ 2 * ac.1.ufans.card then Δ else 0) +
            (st.round + 1) * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge + k) * Δ := by
          have hdet_old : st.detSteps * Δ ≤
              Δ + st.round * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge) * Δ := by
            have h1 := hdet
            rwa [ite_eq_left_iff.mpr fun h => absurd ⟨hrlt, hhalf⟩ h] at h1
          have hac_Δ : ac.2.2 * Δ ≤ 4 * G.edges.card + 14 * k * Δ := by
            rw [hΦeq_k] at hac_10
            have hmul : ac.2.2 * Δ ≤
                (2 * (G.colorCount r.1.coloring st.alpha +
                  G.colorCount r.1.coloring st.beta) + 14 * k) * Δ :=
              Nat.mul_le_mul_right Δ hac_10
            have hcalc : (2 * (G.colorCount r.1.coloring st.alpha +
                G.colorCount r.1.coloring st.beta) + 14 * k) * Δ =
                2 * (Δ * (G.colorCount r.1.coloring st.alpha +
                  G.colorCount r.1.coloring st.beta)) + 14 * k * Δ := by ring
            omega
          have hmul_split : (st.detSteps + ac.2.2 +
              (if st.round + 1 < Δ / 2 ∧ lam0 ≤ 2 * ac.1.ufans.card then 1 else 0)) * Δ =
              st.detSteps * Δ + ac.2.2 * Δ +
              (if st.round + 1 < Δ / 2 ∧ lam0 ≤ 2 * ac.1.ufans.card then Δ else 0) := by
            split_ifs <;> ring
          have hR_split : (st.round + 1) * (Δ + 4 * G.edges.card) =
              st.round * (Δ + 4 * G.edges.card) + (Δ + 4 * G.edges.card) := by ring
          have hS_split : 14 * (sSmall + sLarge + k) * Δ =
              14 * (sSmall + sLarge) * Δ + 14 * k * Δ := by ring
          omega
        have hk_pos : 1 ≤ k := primeTarget_pos (by omega) hrpos
        have hk_96 : lam0 ≤ 96 * Δ * k := by
          have hle : st.roundLam ≤ 48 * Δ * k := le_mul_primeTarget (by omega : 1 ≤ Δ)
          have h2mul : 2 * (48 * Δ * k) = 96 * Δ * k := by ring
          omega
        have hsplit_sl : ∃ sSmall' sLarge' : ℕ,
            sSmall' + sLarge' = sSmall + sLarge + k ∧
            sSmall' + ac.1.ufans.card ≤ lam0 ∧
            24 * Δ * sLarge' ≤ (st.round + 1) * lam0 := by
          by_cases hsmall : st.roundLam ≤ 48 * Δ
          · have hk1 : k = 1 := primeTarget_eq_one_of_le (by omega) hrpos hsmall
            have hc1 : 1 ≤ ac.2.1.card := by
              have : k ≤ 3 * ac.2.1.card := by simpa only [hΦeq_k] using hac_9.2.2.1
              omega
            have hdrop_ac : ac.1.ufans.card + ac.2.1.card ≤ r.1.ufans.card := hac_drop
            refine ⟨sSmall + 1, sLarge, by omega, by omega, ?_⟩
            have : (st.round + 1) * lam0 = st.round * lam0 + lam0 := by ring
            omega
          · have h24k : 24 * Δ * k ≤ lam0 :=
              le_trans (mul_primeTarget_le (by omega) (by omega)) hlamle
            refine ⟨sSmall, sLarge + k, by omega, by omega, ?_⟩
            have h1 : 24 * Δ * (sLarge + k) = 24 * Δ * sLarge + 24 * Δ * k := by ring
            have h2 : (st.round + 1) * lam0 = st.round * lam0 + lam0 := by ring
            omega
        obtain ⟨sSmall', sLarge', hsum_sl, hsm', hlg'⟩ := hsplit_sl
        refine ⟨⟨Nat.succ_le_of_lt hrlt, le_trans hnextLam_le hlamle,
          fun h => by
            dsimp only [ColorUFansSeqState.active] at h
            simp only [Finset.card_empty]
            exact primeTarget_pos (by omega) (by omega),
          fun _ => rfl, Nat.succ_le_of_lt hsucc_lt, hPinv', hext_next, hsub_next, by simp, le_rfl,
          sSmall', sLarge', ?_, ?_, hsm', hlg', ?_, ?_, ?_, ?_⟩,
          Nat.add_le_add_left hcost _, rfl⟩
        · show st.succCount + 1 = sSmall' + sLarge' + (∅ : Finset (UFan V E)).card
          simp only [Finset.card_empty, Nat.add_zero]; omega
        · show st.round + 1 ≤ sSmall' + sLarge'
          omega
        · show sSmall' + sLarge' ≤ 3 * (st.colored ∪ ac.2.1).card
          have hk3 : k ≤ 3 * ac.2.1.card := by simpa only [hΦeq_k] using hac_9.2.2.1
          omega
        · show lam0 - 5 * (sSmall' + sLarge') ≤ ac.1.ufans.card
          have hacU : r.1.ufans.card - 2 * k ≤ ac.1.ufans.card := by
            simpa only [hΦeq_k] using hac_11.2.1
          omega
        · show (st.round + 1) * lam0 ≤ 96 * Δ * (sSmall' + sLarge')
          have hL : (st.round + 1) * lam0 = st.round * lam0 + lam0 := by ring
          have hR : 96 * Δ * (sSmall' + sLarge') = 96 * Δ * (sSmall + sLarge) + 96 * Δ * k := by
            rw [hsum_sl]; ring
          omega
        · show (st.detSteps + ac.2.2 +
              (if st.round + 1 < Δ / 2 ∧ lam0 ≤ 2 * ac.1.ufans.card then 1 else 0)) * Δ ≤
              (if st.round + 1 < Δ / 2 ∧ lam0 ≤ 2 * ac.1.ufans.card then Δ else 0) +
              (st.round + 1) * (Δ + 4 * G.edges.card) + 14 * (sSmall' + sLarge') * Δ
          rw [hsum_sl]; exact hdet_next
  · intro hnact
    have hΔpos : 0 < Δ := by omega
    have hΦ0 : st.prime.primed = ∅ := hΦdone hnact
    have hsucc_eq : st.succCount = sSmall + sLarge := by
      rw [hsucc, hΦ0, Finset.card_empty, Nat.add_zero]
    have hcol_864 : lam0 ≤ 864 * st.colored.card := by
      by_cases hhalf : lam0 ≤ 2 * st.roundLam
      · have heq : st.round = Δ / 2 := by
          have : ¬ st.round < Δ / 2 := fun h => hnact ⟨h, hhalf⟩
          omega
        have h3R : Δ ≤ 3 * (Δ / 2) := by omega
        have hmul : Δ * lam0 ≤ 288 * Δ * (sSmall + sLarge) := by
          calc Δ * lam0 ≤ 3 * (Δ / 2) * lam0 := Nat.mul_le_mul_right lam0 h3R
            _ = 3 * ((Δ / 2) * lam0) := by ring
            _ ≤ 3 * (96 * Δ * (sSmall + sLarge)) := Nat.mul_le_mul_left 3 (heq ▸ hlow)
            _ = 288 * Δ * (sSmall + sLarge) := by ring
        have hlam_s : lam0 ≤ 288 * (sSmall + sLarge) :=
          Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm 288 Δ, Nat.mul_assoc] at hmul; exact hmul)
            hΔpos
        omega
      · omega
    have hdet_eq : st.detSteps * Δ ≤
        st.round * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge) * Δ := by
      have h1 := hdet
      rwa [ite_eq_right_iff.mpr fun h => absurd h hnact, zero_add] at h1
    have hdet_bound : st.round * (Δ + 4 * G.edges.card) + 14 * (sSmall + sLarge) * Δ ≤
        10 * G.edges.card * Δ := by
      have hs_le : sSmall + sLarge ≤ lam0 := by omega
      have ha : st.round * Δ ≤ G.edges.card * Δ := Nat.mul_le_mul_right Δ (by omega)
      have hb : st.round * (4 * G.edges.card) ≤ 2 * G.edges.card * Δ := by
        calc st.round * (4 * G.edges.card) = (2 * st.round) * (2 * G.edges.card) := by ring
          _ ≤ Δ * (2 * G.edges.card) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * G.edges.card * Δ := by ring
      have hc : 14 * (sSmall + sLarge) * Δ ≤ 7 * G.edges.card * Δ := by
        calc 14 * (sSmall + sLarge) * Δ ≤ 14 * lam0 * Δ :=
              Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 14 hs_le)
          _ = 7 * (2 * lam0) * Δ := by ring
          _ ≤ 7 * G.edges.card * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 7 hm)
      have hsplit : st.round * (Δ + 4 * G.edges.card) =
          st.round * Δ + st.round * (4 * G.edges.card) := by ring
      have hsum : G.edges.card * Δ + 2 * G.edges.card * Δ + 7 * G.edges.card * Δ =
          10 * G.edges.card * Δ := by ring
      omega
    have hdet_le : st.detSteps ≤ 10 * G.edges.card :=
      Nat.le_of_mul_le_mul_right (le_trans hdet_eq hdet_bound) hΔpos
    have hnoop : ∀ f, G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f = (st, true) := by
      intro f
      dsimp only [colorUFansSeqStepK]
      rw [ite_eq_right_iff.mpr fun h => absurd h hnact]
    exact ⟨hext, hsub, hcol_864, hdet_le, hnoop⟩

/-- **Single-step Lemma 10.1 interface (multigraph `(Δ, κ)` form)** (`logn.tex:29-55`; Appendix A,
Lemma A.8): for any loopless multigraph `G` with `G.maxDeg ≤ Δ`, `2 ≤ Δ`, `Δ ≤ κ ≤ 2 * Δ` (in
particular `κ = Δ + μ` with `μ ≤ Δ`), at every sequential step `st` satisfying
`ColorUFansSeqInvK Δ κ lam0 χ₀ st`:
1. While `st.active Δ lam0`, `|U| ≥ 1`, `st.succCount < lam0`, at least `1/4` of `f ∈ U` succeed
   (`lemma_8_5_multi`), and every `f ∈ U` preserves `ColorUFansSeqInvK` and adds at most
   `780 * (m / lam0)` to `primeSteps`.
2. Once `¬ st.active Δ lam0`, `st` extends `χ₀` to `st.colored ⊆ G.uncolored χ₀` with
   `lam0 ≤ 864 * st.colored.card`, `st.detSteps ≤ 10 * m`, and further steps are no-ops returning
   `(st, true)`. -/
theorem colorUFansSeq_step_specK [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDeg ≤ Δ)
    (hΔκ : Δ ≤ κ) (hκ2Δ : κ ≤ 2 * Δ) (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {st : ColorUFansSeqState V E}
    (hinv : G.ColorUFansSeqInvK Δ κ lam0 χ₀ st) :
    (st.active Δ lam0 →
      st.roundLam ≤ 2 * st.prime.ufans.card ∧
      1 ≤ st.prime.ufans.card ∧
      st.succCount < lam0 ∧
      st.prime.ufans.card ≤ 4 * (st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true).card ∧
      ∀ f ∈ st.prime.ufans,
        let r := G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f
        G.ColorUFansSeqInvK Δ κ lam0 χ₀ r.1 ∧
        r.1.primeSteps ≤ st.primeSteps + 780 * (G.edges.card / lam0) ∧
        r.1.succCount = st.succCount + (if r.2 then 1 else 0)) ∧
    (¬ st.active Δ lam0 →
      G.ExtendsTo κ χ₀ st.prime.coloring st.colored ∧
      st.colored ⊆ G.uncolored χ₀ ∧
      lam0 ≤ 864 * st.colored.card ∧
      st.detSteps ≤ 10 * G.edges.card ∧
      ∀ f, G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f = (st, true)) :=
  colorUFansSeq_step_spec_of_lemma_8_5 hΔ hΔκ hm hlam pickColors hpcol pickFan hpick
    (fun _ _ _ _ hrpos hP hUb h48 => lemma_8_5_multi hrpos hdeg hκ2Δ hP hUb h48) hinv

/-- Shared multi-step trace specification parameterized by Lemma 8.5 (`h85`). -/
private theorem colorUFansSeqRun_spec_of_lemma_8_5 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hΔκ : Δ ≤ κ)
    (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (h85 : ∀ (lam' α' β' : ℕ) (st' : PrimeState V E), 1 ≤ lam' → G.PrimeInvK κ α' β' st' →
      lam' ≤ 2 * st'.ufans.card → 48 * Δ * st'.primed.card ≤ lam' →
      st'.ufans.card ≤
        4 * (st'.ufans.filter fun f => (G.primeUFansStepK κ lam' α' β' st' f).2.1 = true).card)
    {χ₀ : E → Option ℕ} {st : ColorUFansSeqState V E}
    (hinv : G.ColorUFansSeqInvK Δ κ lam0 χ₀ st)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick st choices) :
    let st' := G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st choices
    let succs := G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick st choices
    G.ColorUFansSeqInvK Δ κ lam0 χ₀ st' ∧
    st'.primeSteps ≤ st.primeSteps + choices.length * (780 * (G.edges.card / lam0)) ∧
    (st'.active Δ lam0 → st'.succCount = st.succCount + succs ∧ st.succCount + succs < lam0) ∧
    (lam0 ≤ st.succCount + succs → ¬ st'.active Δ lam0) ∧
    (¬ st'.active Δ lam0 →
      G.ExtendsTo κ χ₀ st'.prime.coloring st'.colored ∧
      lam0 ≤ 864 * st'.colored.card ∧
      st'.detSteps + st'.primeSteps ≤
        10 * G.edges.card + st.primeSteps + choices.length * (780 * (G.edges.card / lam0))) := by
  have hmain : ∀ (cs : List (UFan V E)) (s : ColorUFansSeqState V E),
      G.ColorUFansSeqInvK Δ κ lam0 χ₀ s →
      G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick s cs →
      let s' := G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick s cs
      let sc := G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick s cs
      G.ColorUFansSeqInvK Δ κ lam0 χ₀ s' ∧
      s'.primeSteps ≤ s.primeSteps + cs.length * (780 * (G.edges.card / lam0)) ∧
      (s'.active Δ lam0 → s'.succCount = s.succCount + sc) := by
    intro cs
    induction cs with
    | nil =>
      intro s hs _
      exact ⟨hs, by simp [colorUFansSeqRunK], fun _ => by simp [colorUFansSeqRunK, colorUFansSeqRunSuccsK]⟩
    | cons f rest ih =>
      intro s hs ⟨hf, hrest⟩
      have hsp := colorUFansSeq_step_spec_of_lemma_8_5 hΔ hΔκ hm hlam pickColors hpcol pickFan hpick h85 hs
      set step := G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick s f
      have h1 : G.ColorUFansSeqInvK Δ κ lam0 χ₀ step.1 ∧
          step.1.primeSteps ≤ s.primeSteps + 780 * (G.edges.card / lam0) ∧
          (step.1.active Δ lam0 → step.1.succCount = s.succCount + (if step.2 then 1 else 0)) ∧
          (¬ s.active Δ lam0 → ¬ step.1.active Δ lam0) := by
        by_cases hact : s.active Δ lam0
        · have h := (hsp.1 hact).2.2.2.2 f (hf hact)
          exact ⟨h.1, h.2.1, fun _ => h.2.2, fun hn => absurd hact hn⟩
        · have hnoop : step = (s, true) := (hsp.2 hact).2.2.2.2 f
          rw [hnoop]
          exact ⟨hs, Nat.le_add_right _ _, fun ha => absurd ha hact, fun _ => hact⟩
      have hih := ih step.1 h1.1 hrest
      refine ⟨hih.1, ?_, ?_⟩
      · simp only [colorUFansSeqRunK, List.length_cons]
        show (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick step.1 rest).primeSteps ≤
          s.primeSteps + (rest.length + 1) * (780 * (G.edges.card / lam0))
        have hmul : (rest.length + 1) * (780 * (G.edges.card / lam0)) =
            rest.length * (780 * (G.edges.card / lam0)) + 780 * (G.edges.card / lam0) := by ring
        omega
      · intro hact'
        simp only [colorUFansSeqRunK, colorUFansSeqRunSuccsK] at hact' ⊢
        show (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick step.1 rest).succCount =
          s.succCount + ((if step.2 then 1 else 0) +
            G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick step.1 rest)
        have hstep_act : step.1.active Δ lam0 := by
          by_contra hnot
          have hstay : ∀ (l : List (UFan V E)) (x : ColorUFansSeqState V E),
              G.ColorUFansSeqInvK Δ κ lam0 χ₀ x → ¬ x.active Δ lam0 →
              G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick x l = x := by
            intro l
            induction l with
            | nil => intro _ _ _; rfl
            | cons g gs ih' =>
              intro x hx hnx
              have hnx' := ((colorUFansSeq_step_spec_of_lemma_8_5 hΔ hΔκ hm hlam pickColors hpcol
                pickFan hpick h85 hx).2 hnx).2.2.2.2 g
              simp only [colorUFansSeqRunK, hnx']
              exact ih' x hx hnx
          rw [hstay rest step.1 h1.1 hnot] at hact'
          exact hnot hact'
        have heq1 := h1.2.2.1 hstep_act
        have heq2 := hih.2.2 hact'
        omega
  obtain ⟨hinv', hps', hsc'⟩ := hmain choices st hinv hval
  have hsp' := colorUFansSeq_step_spec_of_lemma_8_5 hΔ hΔκ hm hlam pickColors hpcol pickFan hpick h85 hinv'
  have hact_lt : (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st choices).active Δ lam0 →
      (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st choices).succCount =
        st.succCount + G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick st choices ∧
      st.succCount + G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick st choices < lam0 := by
    intro hact
    have heq := hsc' hact
    have hlt := (hsp'.1 hact).2.2.1
    exact ⟨heq, by omega⟩
  refine ⟨hinv', hps', hact_lt, fun hge hact => by have := (hact_lt hact).2; omega, fun hnact => ?_⟩
  obtain ⟨hext, _, hcol, hdet, _⟩ := hsp'.2 hnact
  exact ⟨hext, hcol, by omega⟩

/-- **Multi-step specification of `colorUFansSeqRunK` (multigraph `(Δ, κ)` form)**:
bounds total steps by `10 * m + t * (780 * (m / lam0))` after `t` sequential iterations and shows
that reaching `lam0` total `true` steps guarantees termination (`¬ st'.active Δ lam0`), supplying
the exact `s = lam0` target for `Vizing.lemma_10_1_tail`. -/
theorem colorUFansSeqRun_specK [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDeg ≤ Δ)
    (hΔκ : Δ ≤ κ) (hκ2Δ : κ ≤ 2 * Δ) (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {st : ColorUFansSeqState V E}
    (hinv : G.ColorUFansSeqInvK Δ κ lam0 χ₀ st)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick st choices) :
    let st' := G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st choices
    let succs := G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick st choices
    G.ColorUFansSeqInvK Δ κ lam0 χ₀ st' ∧
    st'.primeSteps ≤ st.primeSteps + choices.length * (780 * (G.edges.card / lam0)) ∧
    (st'.active Δ lam0 → st'.succCount = st.succCount + succs ∧ st.succCount + succs < lam0) ∧
    (lam0 ≤ st.succCount + succs → ¬ st'.active Δ lam0) ∧
    (¬ st'.active Δ lam0 →
      G.ExtendsTo κ χ₀ st'.prime.coloring st'.colored ∧
      lam0 ≤ 864 * st'.colored.card ∧
      st'.detSteps + st'.primeSteps ≤
        10 * G.edges.card + st.primeSteps + choices.length * (780 * (G.edges.card / lam0))) :=
  colorUFansSeqRun_spec_of_lemma_8_5 hΔ hΔκ hm hlam pickColors hpcol pickFan hpick
    (fun _ _ _ _ hrpos hP hUb h48 => lemma_8_5_multi hrpos hdeg hκ2Δ hP hUb h48) hinv hval

/-! ### Simple-graph (`κ = Δ + 1`) specializations -/

noncomputable def colorUFansSeqStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (st : ColorUFansSeqState V E) (f : UFan V E) : ColorUFansSeqState V E × Bool :=
  G.colorUFansSeqStepK Δ (Δ + 1) lam0 pickColors pickFan hpick st f

noncomputable def colorUFansSeqRun [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ColorUFansSeqState V E → List (UFan V E) → ColorUFansSeqState V E :=
  G.colorUFansSeqRunK Δ (Δ + 1) lam0 pickColors pickFan hpick

noncomputable def colorUFansSeqRunSuccs [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ColorUFansSeqState V E → List (UFan V E) → ℕ :=
  G.colorUFansSeqRunSuccsK Δ (Δ + 1) lam0 pickColors pickFan hpick

abbrev ColorUFansSeqValidChoices [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ColorUFansSeqState V E → List (UFan V E) → Prop :=
  G.ColorUFansSeqValidChoicesK Δ (Δ + 1) lam0 pickColors pickFan hpick

def ColorUFansSeqInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 : ℕ) (χ₀ : E → Option ℕ) (st : ColorUFansSeqState V E) : Prop :=
  G.ColorUFansSeqInvK Δ (Δ + 1) lam0 χ₀ st

theorem colorUFansSeqInit_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring (Δ + 1) χ₀) (hU₀ : G.IsSeparableUFans (Δ + 1) χ₀ U₀)
    (hlam : 1 ≤ U₀.card) :
    G.ColorUFansSeqInv Δ U₀.card χ₀ (colorUFansSeqInit Δ pickColors χ₀ U₀) :=
  colorUFansSeqInit_invK hΔ pickColors hpcol hχ₀ hU₀ hlam

theorem colorUFansSeq_step_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {st : ColorUFansSeqState V E}
    (hinv : G.ColorUFansSeqInv Δ lam0 χ₀ st) :
    (st.active Δ lam0 →
      st.roundLam ≤ 2 * st.prime.ufans.card ∧
      1 ≤ st.prime.ufans.card ∧
      st.succCount < lam0 ∧
      st.prime.ufans.card ≤ 4 * (st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStep Δ lam0 pickColors pickFan hpick st f).2 = true).card ∧
      ∀ f ∈ st.prime.ufans,
        let r := G.colorUFansSeqStep Δ lam0 pickColors pickFan hpick st f
        G.ColorUFansSeqInv Δ lam0 χ₀ r.1 ∧
        r.1.primeSteps ≤ st.primeSteps + 780 * (G.edges.card / lam0) ∧
        r.1.succCount = st.succCount + (if r.2 then 1 else 0)) ∧
    (¬ st.active Δ lam0 →
      G.ExtendsTo (Δ + 1) χ₀ st.prime.coloring st.colored ∧
      st.colored ⊆ G.uncolored χ₀ ∧
      lam0 ≤ 864 * st.colored.card ∧
      st.detSteps ≤ 10 * G.edges.card ∧
      ∀ f, G.colorUFansSeqStep Δ lam0 pickColors pickFan hpick st f = (st, true)) :=
  colorUFansSeq_step_spec_of_lemma_8_5 hΔ (Nat.le_succ Δ) hm hlam pickColors hpcol pickFan hpick
    (fun _ _ _ _ hrpos hP hUb h48 => lemma_8_5 (by omega) hrpos hP hUb h48) hinv

theorem colorUFansSeqRun_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 : ℕ} (hΔ : 2 ≤ Δ) (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (Δ + 1) χ' →
      G.IsTwoLeastCommon (Δ + 1) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {st : ColorUFansSeqState V E}
    (hinv : G.ColorUFansSeqInv Δ lam0 χ₀ st)
    {choices : List (UFan V E)}
    (hval : G.ColorUFansSeqValidChoices Δ lam0 pickColors pickFan hpick st choices) :
    let st' := G.colorUFansSeqRun Δ lam0 pickColors pickFan hpick st choices
    let succs := G.colorUFansSeqRunSuccs Δ lam0 pickColors pickFan hpick st choices
    G.ColorUFansSeqInv Δ lam0 χ₀ st' ∧
    st'.primeSteps ≤ st.primeSteps + choices.length * (780 * (G.edges.card / lam0)) ∧
    (st'.active Δ lam0 → st'.succCount = st.succCount + succs ∧ st.succCount + succs < lam0) ∧
    (lam0 ≤ st.succCount + succs → ¬ st'.active Δ lam0) ∧
    (¬ st'.active Δ lam0 →
      G.ExtendsTo (Δ + 1) χ₀ st'.prime.coloring st'.colored ∧
      lam0 ≤ 864 * st'.colored.card ∧
      st'.detSteps + st'.primeSteps ≤
        10 * G.edges.card + st.primeSteps + choices.length * (780 * (G.edges.card / lam0))) :=
  colorUFansSeqRun_spec_of_lemma_8_5 hΔ (Nat.le_succ Δ) hm hlam pickColors hpcol pickFan hpick
    (fun _ _ _ _ hrpos hP hUb h48 => lemma_8_5 (by omega) hrpos hP hUb h48) hinv hval

end EdgeGraph

end Vizing
