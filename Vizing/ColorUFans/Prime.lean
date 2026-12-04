module

public import Vizing.ColorUFans.PrimeStep

/-!
# Algorithm 7 (`Prime-U-Fans`), single-step invariant, and Lemma 8.7 (Section 8.1)

This file re-exports the general-palette `[κ]` model and single-step specification from
`Vizing/ColorUFans/PrimeStep.lean` and provides the simple-graph `κ = Δ + 1` specializations
(`primeStepSucceeds`, `primeUFansStep`, `primeUFansRun`, `primeUFans`, `PrimeInv`,
`lemma_8_7_raw`, `lemma_8_7`, `lemma_8_7_of_half`, `primeUFansStep_spec`).

Multi-step Claims 8.1, 8.2 and Lemmas 8.3, 8.5 are proved in `Vizing/ColorUFans/PrimeAnalysis.lean`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Whether sampling u-fan `f` passes both conditions (Lines 51 and 53) of Algorithm 7 at palette
size `Δ + 1`. -/
noncomputable def primeStepSucceeds [DecidableEq V] (G : EdgeGraph V E) (Δ lam α β : ℕ)
    (st : PrimeState V E) (f : UFan V E) : Prop :=
  G.primeStepSucceedsK (Δ + 1) lam α β st f

/-- **One iteration of the `while` loop in Algorithm 7 (`Prime-U-Fans`, Section 8.1)** at palette
size `Δ + 1` (specialization of `primeUFansStepK`).

Departure from the paper: Algorithm 7 (`color-ufans.tex:54-56`) has two bugs: (1) flipping both
`P_v` and `P_w` when `P_v = P_w` cancels the flip; (2) when `|P_x| = 0` for `x ∈ {u, v, w}`,
flipping the empty path does not damage an existing `g ∈ U \ {f}` sharing `c_{f'}(x)` at `x`,
violating separability of `U`. This model flips `P_w` only when `maxAltPathEnd(v) ≠ w` and deletes
any `g ∈ U \ {f}` conflicting with `f'` at `(u, α')`, `(v, β')`, or `(w, β')`. See
`corrections/paper.md`, "`Prime-U-Fans`". -/
noncomputable def primeUFansStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 α β : ℕ) (st : PrimeState V E) (f : UFan V E) :
    PrimeState V E × Bool × ℕ :=
  G.primeUFansStepK (Δ + 1) lam0 α β st f

/-- The `while` loop of Algorithm 7 (`Prime-U-Fans`, lines 42–59) at palette size `Δ + 1`
(specialization of `primeUFansRunK`). -/
noncomputable def primeUFansRun [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam α β k : ℕ) : PrimeState V E → List (UFan V E) → PrimeState V E × ℕ × ℕ :=
  G.primeUFansRunK (Δ + 1) lam α β k

/-- **Algorithm 7 (`Prime-U-Fans(U, α, β)`, `color-ufans.tex:36-63`)** at palette size `Δ + 1`
(specialization of `primeUFansK`). -/
noncomputable def primeUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ α β : ℕ) (χ : E → Option ℕ) (U : Finset (UFan V E)) (choices : List (UFan V E)) :
    PrimeState V E × ℕ × ℕ :=
  G.primeUFansK Δ (Δ + 1) α β χ U choices

/-- Invariant maintained by `Prime-U-Fans` throughout its `while` loop at palette size `Δ + 1`
(specialization of `PrimeInvK`). -/
def PrimeInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ α β : ℕ)
    (st : PrimeState V E) : Prop :=
  G.PrimeInvK (Δ + 1) α β st

/-- Helper: `primeUFansStep` succeeds iff `primeStepSucceeds` holds. -/
theorem primeUFansStep_snd_eq_true_iff [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ lam0 α β : ℕ) (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStep Δ lam0 α β st f).2.1 = true ↔ G.primeStepSucceeds Δ lam0 α β st f :=
  G.primeUFansStepK_snd_eq_true_iff (Δ + 1) lam0 α β st f

/-- **Lemma 8.7** (Section 8.1, `lem:bipartite:2`):
Each iteration of `Prime-U-Fans` runs in at most `2 * (128 * m / lam0) + 26` steps deterministically. -/
theorem lemma_8_7_raw [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ lam0 α β : ℕ)
    (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStep Δ lam0 α β st f).2.2 ≤ 2 * G.primeCostCap lam0 + 26 :=
  G.lemma_8_7_raw_kappa (Δ + 1) lam0 α β st f

/-- **Lemma 8.7** (`O(m / λ)` form, `color-ufans.tex:161-168`): when `2 * lam ≤ m` and `1 ≤ lam`,
each iteration takes at most `396 * (m / lam)` steps deterministically. -/
theorem lemma_8_7 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ lam α β : ℕ}
    (hm : 2 * lam ≤ G.edges.card) (hlam : 1 ≤ lam)
    (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStep Δ lam α β st f).2.2 ≤ 396 * (G.edges.card / lam) :=
  lemma_8_7_kappa hm hlam st f

/-- Corollary of Lemma 8.7 when the per-call `lam` satisfies `lam0 ≤ 2 * lam`:
each iteration takes at most `780 * (m / lam0)` steps. -/
theorem lemma_8_7_of_half [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ lam0 lam α β : ℕ}
    (hm : 2 * lam0 ≤ G.edges.card) (hlam0 : 1 ≤ lam0) (hhalf : lam0 ≤ 2 * lam)
    (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStep Δ lam α β st f).2.2 ≤ 780 * (G.edges.card / lam0) :=
  lemma_8_7_of_half_kappa hm hlam0 hhalf st f

/-- Complete single-step theorem for `primeUFansStep` at palette size `Δ + 1`
(specialization of `primeUFansStepK_spec`). -/
theorem primeUFansStep_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 α β : ℕ} {st : PrimeState V E}
    (hinv : G.PrimeInv Δ α β st) {f : UFan V E} (hfU : f ∈ st.ufans) :
    let res := G.primeUFansStep Δ lam0 α β st f
    G.PrimeInv Δ α β res.1 ∧
    G.uncolored res.1.coloring = G.uncolored st.coloring ∧
    G.colorCount res.1.coloring α ≤ G.colorCount st.coloring α ∧
    G.colorCount res.1.coloring β ≤ G.colorCount st.coloring β ∧
    (res.2.1 = false → res.1 = st) ∧
    (res.2.1 = true →
      st.ufans.card - 3 ≤ res.1.ufans.card ∧
      res.1.ufans.card ≤ st.ufans.card ∧
      res.1.primed.card = st.primed.card + 1) :=
  primeUFansStepK_spec hinv hfU

end EdgeGraph

end Vizing
