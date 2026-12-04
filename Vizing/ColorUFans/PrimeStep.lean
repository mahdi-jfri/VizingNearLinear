module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.AltPathCount
import Mathlib.Tactic.Ring

/-!
# Algorithm 7 (`Prime-U-Fans`), single-step invariant, and Lemma 8.7 for arbitrary palette `[κ]`

This file models Algorithm 7 (`Prime-U-Fans`, `color-ufans.tex:36-63`, Appendix A Lemma A.8) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), on any loopless multigraph with an
arbitrary palette `[κ]` (covering both simple graphs at `κ = Δ + 1` and multigraphs at
`κ = Δ + μ`), and proves its single-step invariant and per-iteration step bound:

* `PrimeState`, `primeTouchedVertices`, `primeTarget` (`⌈λ / (48 * Δ)⌉`), `primeCostCap`
  (`⌊128 * m / λ⌋`), `primeStepSucceedsK`, `primeUFansStepK`, `primeUFansRunK`, and `primeUFansK`
  (Algorithm 7 verbatim with palette `[κ]`, `λ ← |U|`, `|Φ| < λ / (48 * Δ)`, cap `128 * m / λ`).
* **`lemma_8_7_raw_kappa`**, **`lemma_8_7_kappa`** (`≤ 396 * (m / λ)`), and
  **`lemma_8_7_of_half_kappa`** (`≤ 780 * (m / λ₀)` when `λ₀ ≤ 2 * λ`).
* **`primeUFansStepK_spec`**: single-step preservation of `PrimeInvK` (Claim 8.1 with
  `κ * (m_α + m_β) ≤ 2 * m`, separability of `U`, Lemma 8.3), `uncolored` invariance, and net
  `|U|` loss `≤ 3`. Because `EdgeGraph` identifies parallel edges by distinct elements of `E` and
  `IsPartialColoring` assigns distinct colors to parallel edges, none of these steps requires
  `G.IsSimple`.

The `κ = Δ + 1` simple-graph wrappers are in `Vizing/ColorUFans/Prime.lean`, and the multi-step
Claims 8.1, 8.2 and Lemmas 8.3, 8.5 are in `Vizing/ColorUFans/PrimeAnalysis.lean`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### State and model of Algorithm 7 (`Prime-U-Fans`) -/

/-- State maintained by `Prime-U-Fans` (Algorithm 7, Section 8.1): the current partial coloring
`coloring`, the separable collection of u-fans `ufans` (`U`), and the subset `primed` (`Φ ⊆ U`)
of vertex-disjoint `{α, β}`-primed u-fans. -/
structure PrimeState (V E : Type*) where
  coloring : E → Option ℕ
  ufans : Finset (UFan V E)
  primed : Finset (UFan V E)

/-- The set `S ∪ {u, v, w}` of vertices checked against `Φ` on Line 53 of Algorithm 7. -/
noncomputable def primeTouchedVertices [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (α β : ℕ) (f : UFan V E) : Finset V :=
  {f.center, f.leaf₁, f.leaf₂,
   G.primeSlotEnd κ χ α β f ⟨0, by omega⟩,
   G.primeSlotEnd κ χ α β f ⟨1, by omega⟩,
   G.primeSlotEnd κ χ α β f ⟨2, by omega⟩}

/-- The target number of primed u-fans `⌈λ / (48 * Δ)⌉` in Line 42 of Algorithm 7
(`while |Φ| < λ / (48 * Δ)`): for `1 ≤ Δ`, `j < primeTarget Δ lam ↔ 48 * Δ * j < lam`. -/
def primeTarget (Δ lam : ℕ) : ℕ :=
  (lam + 48 * Δ - 1) / (48 * Δ)

theorem lt_primeTarget_iff {Δ lam j : ℕ} (hΔ : 1 ≤ Δ) :
    j < primeTarget Δ lam ↔ 48 * Δ * j < lam := by
  unfold primeTarget
  have hpos : 0 < 48 * Δ := by omega
  have h1 : j < (lam + 48 * Δ - 1) / (48 * Δ) ↔ j + 1 ≤ (lam + 48 * Δ - 1) / (48 * Δ) := by omega
  rw [h1, Nat.le_div_iff_mul_le hpos]
  have hmul : (j + 1) * (48 * Δ) = 48 * Δ * j + 48 * Δ := by ring
  omega

theorem primeTarget_pos {Δ lam : ℕ} (hΔ : 1 ≤ Δ) (hlam : 1 ≤ lam) :
    1 ≤ primeTarget Δ lam :=
  (lt_primeTarget_iff hΔ).mpr (by omega)

theorem primeTarget_eq_one_of_le {Δ lam : ℕ} (hΔ : 1 ≤ Δ) (hlam : 1 ≤ lam)
    (hle : lam ≤ 48 * Δ) : primeTarget Δ lam = 1 := by
  have hge : 1 ≤ primeTarget Δ lam := primeTarget_pos hΔ hlam
  have hnotlt : ¬ 1 < primeTarget Δ lam := by
    rw [lt_primeTarget_iff hΔ]; omega
  omega

theorem le_mul_primeTarget {Δ lam : ℕ} (hΔ : 1 ≤ Δ) :
    lam ≤ 48 * Δ * primeTarget Δ lam := by
  by_contra hlt
  push Not at hlt
  have := (lt_primeTarget_iff hΔ).mpr hlt
  omega

theorem mul_primeTarget_le {Δ lam : ℕ} (hΔ : 1 ≤ Δ) (hge : 48 * Δ ≤ lam) :
    24 * Δ * primeTarget Δ lam ≤ lam := by
  have hpos : 1 ≤ primeTarget Δ lam := primeTarget_pos hΔ (by omega)
  have hlt : primeTarget Δ lam - 1 < primeTarget Δ lam := by omega
  have hprev : 48 * Δ * (primeTarget Δ lam - 1) < lam := (lt_primeTarget_iff hΔ).mp hlt
  have hsplit : 48 * Δ * primeTarget Δ lam = 48 * Δ * (primeTarget Δ lam - 1) + 48 * Δ := by
    have : primeTarget Δ lam = (primeTarget Δ lam - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have h2 : 48 * Δ * primeTarget Δ lam = 2 * (24 * Δ * primeTarget Δ lam) := by ring
  omega

/-- The length cap `B = ⌊128 * m / lam⌋` on Line 51 of Algorithm 7. -/
def primeCostCap (G : EdgeGraph V E) (lam : ℕ) : ℕ :=
  128 * G.edges.card / lam

/-- Whether sampling u-fan `f` passes both conditions (Lines 51 and 53) of Algorithm 7
with palette `[κ]`. -/
noncomputable def primeStepSucceedsK [DecidableEq V] (G : EdgeGraph V E) (κ lam α β : ℕ)
    (st : PrimeState V E) (f : UFan V E) : Prop :=
  G.primeUFanCost κ st.coloring α β f ≤ G.primeCostCap lam ∧
  Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)

/-- **One iteration of the `while` loop in Algorithm 7 (`Prime-U-Fans`, Section 8.1; Appendix A
Lemma A.8)** for an arbitrary palette `[κ]` on a sampled u-fan `f ∈ st.ufans`, returning
`(nextState, succeeded, steps)`.

Step accounting (following Lemma 8.7 and Section 9):
* Traversal of `P_u, P_v, P_w` aborts as soon as the combined length exceeds `B = ⌊128 * m / lam0⌋`,
  costing `B + 5` steps on length abort (`B + 1` edge lookups plus `O(1)` setup).
* If `cost(f) ≤ B` and some vertex of `S ∪ {u, v, w}` lies in `Φ`, returns failure in `cost(f) + 11`
  steps (`cost(f)` lookups, `6` `inPhi` checks, `O(1)` setup).
* Otherwise flips `P_u`, `P_v`, and (if `P_v` does not end at `w`) `P_w`, removes `f`, damaged
  u-fans, and any u-fans conflicting with `(u, v, w, α', β')` from `U`, inserts `(u, v, w, α', β')`
  (preserving the same edge identities `f.edge₁, f.edge₂`) into `U` and `Φ`, and returns success in
  `2 * cost(f) + 26` steps.

Departure from the paper: Algorithm 7 (`color-ufans.tex:54-56`) has two bugs: (1) flipping both
`P_v` and `P_w` sequentially when `P_v` ends at `w` (`P_v = P_w`) cancels the flip and violates
Lemma 8.3; (2) when `|P_x| = 0` for `x ∈ {u, v, w}`, flipping the empty path does not damage an
existing `g ∈ U \ {f}` with `c_g(x) = c_{f'}(x)`, so Line 56 violates separability of `U`. This
model flips `P_w` only when `maxAltPathEnd(v) ≠ w` and deletes any `g ∈ U \ {f}` conflicting with
`f'` at `(u, α')`, `(v, β')`, or `(w, β')` (`≤ 3` extra `Find-Component` queries, keeping `O(1)`
work and net `|U|` loss `≤ 3`). See `corrections/paper.md`, "`Prime-U-Fans`". -/
noncomputable def primeUFansStepK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ lam0 α β : ℕ) (st : PrimeState V E) (f : UFan V E) :
    PrimeState V E × Bool × ℕ := by
  classical
  let cap := G.primeCostCap lam0
  let cost := G.primeUFanCost κ st.coloring α β f
  exact if cost ≤ cap then
    let touched := G.primeTouchedVertices κ st.coloring α β f
    if Disjoint touched (ufanVertices st.primed) then
      let ab := primeColorPair α β f.alpha f.beta
      let α' := ab.1
      let β' := ab.2
      let Pu := G.primeSlotPath κ st.coloring α β f ⟨0, by omega⟩
      let Pv := G.primeSlotPath κ st.coloring α β f ⟨1, by omega⟩
      let Pw := G.primeSlotPath κ st.coloring α β f ⟨2, by omega⟩
      let yv := G.primeSlotEnd κ st.coloring α β f ⟨1, by omega⟩
      let χ₁ := flipPath st.coloring α' f.alpha Pu
      let χ₂ := flipPath χ₁ β' f.beta Pv
      let χ' := if yv = f.leaf₂ then χ₂ else flipPath χ₂ β' f.beta Pw
      let f' : UFan V E := ⟨f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂, α', β'⟩
      let Uclean := st.ufans.filter fun g =>
        g ≠ f ∧ G.IsUFan κ χ' g ∧
        g.colorAt f.center ≠ some α' ∧
        g.colorAt f.leaf₁ ≠ some β' ∧
        g.colorAt f.leaf₂ ≠ some β'
      (⟨χ', insert f' Uclean, insert f' st.primed⟩, true, 2 * cost + 26)
    else
      (st, false, cost + 11)
  else
    (st, false, cap + 5)

/-- The `while` loop of Algorithm 7 (`Prime-U-Fans`, lines 42–59) with palette `[κ]` run on a list
of sampled u-fans `choices`, with fixed per-call `lam` and target `k`, stopping as soon as
`st.primed.card ≥ k` (or when `choices` is exhausted). Returns `(finalState, itersUsed, totalSteps)`. -/
noncomputable def primeUFansRunK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ lam α β k : ℕ) : PrimeState V E → List (UFan V E) → PrimeState V E × ℕ × ℕ
  | st, [] => (st, 0, 0)
  | st, f :: rest =>
    if st.primed.card < k then
      let r := G.primeUFansStepK κ lam α β st f
      let r' := G.primeUFansRunK κ lam α β k r.1 rest
      (r'.1, r'.2.1 + 1, r.2.2 + r'.2.2)
    else
      (st, 0, 0)

/-- **Algorithm 7 (`Prime-U-Fans(U, α, β)`, `color-ufans.tex:36-63`)** with degree parameter `Δ`
and palette `[κ]`: sets `Φ ← ∅` and `λ ← |U|` (Line 41) and executes the
`while |Φ| < λ / (48 * Δ)` loop (Line 42, target `primeTarget Δ U.card` and cap
`128 * m / U.card`) on the sampled u-fan list `choices`. Returns `(finalState, itersUsed, totalSteps)`. -/
noncomputable def primeUFansK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ α β : ℕ) (χ : E → Option ℕ) (U : Finset (UFan V E)) (choices : List (UFan V E)) :
    PrimeState V E × ℕ × ℕ :=
  G.primeUFansRunK κ U.card α β (primeTarget Δ U.card) ⟨χ, U, ∅⟩ choices

/-! ### Loop invariant of `Prime-U-Fans` -/

/-- Invariant maintained by `Prime-U-Fans` throughout its `while` loop for an arbitrary palette
`[κ]`. -/
def PrimeInvK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ α β : ℕ)
    (st : PrimeState V E) : Prop :=
  α ∈ Finset.Icc 1 κ ∧ β ∈ Finset.Icc 1 κ ∧ α ≠ β ∧
  G.IsPartialColoring κ st.coloring ∧
  G.IsSeparableUFans κ st.coloring st.ufans ∧
  IsPrimedDisjoint α β st.ufans st.primed ∧
  κ * (G.colorCount st.coloring α + G.colorCount st.coloring β) ≤ 2 * G.edges.card

/-- Helper: `primeUFansStepK` succeeds iff `primeStepSucceedsK` holds. -/
theorem primeUFansStepK_snd_eq_true_iff [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ lam0 α β : ℕ) (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStepK κ lam0 α β st f).2.1 = true ↔ G.primeStepSucceedsK κ lam0 α β st f := by
  classical
  unfold primeUFansStepK primeStepSucceedsK
  by_cases h1 : G.primeUFanCost κ st.coloring α β f ≤ G.primeCostCap lam0
  · simp only [h1, ↓reduceIte, true_and]
    by_cases h2 : Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-! ### Lemma 8.7 (Deterministic per-iteration step bound) -/

/-- **Lemma 8.7** (Section 8.1, `lem:bipartite:2`, general palette `[κ]`):
Each iteration of `Prime-U-Fans` runs in at most `2 * (128 * m / lam0) + 26` steps deterministically. -/
theorem lemma_8_7_raw_kappa [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ lam0 α β : ℕ)
    (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStepK κ lam0 α β st f).2.2 ≤ 2 * G.primeCostCap lam0 + 26 := by
  classical
  unfold primeUFansStepK
  by_cases h1 : G.primeUFanCost κ st.coloring α β f ≤ G.primeCostCap lam0
  · simp only [h1, ↓reduceIte]
    by_cases h2 : Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; omega

/-- **Lemma 8.7** (`O(m / λ)` form, general palette `[κ]`): when `2 * lam ≤ m` and `1 ≤ lam`,
each iteration takes at most `396 * (m / lam)` steps deterministically. -/
theorem lemma_8_7_kappa [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ lam α β : ℕ}
    (hm : 2 * lam ≤ G.edges.card) (hlam : 1 ≤ lam)
    (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStepK κ lam α β st f).2.2 ≤ 396 * (G.edges.card / lam) := by
  have hraw := lemma_8_7_raw_kappa G κ lam α β st f
  have h2 : 2 ≤ G.edges.card / lam := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcap : G.primeCostCap lam ≤ 128 * (G.edges.card / lam) + 127 := by
    unfold primeCostCap
    have hdiv := Nat.div_add_mod G.edges.card lam
    have hmod : G.edges.card % lam < lam := Nat.mod_lt _ (by omega)
    have hle : 128 * G.edges.card < lam * (128 * (G.edges.card / lam) + 128) := by
      have : 128 * G.edges.card = 128 * (lam * (G.edges.card / lam)) + 128 * (G.edges.card % lam) := by
        rw [← Nat.mul_add, hdiv]
      have h1 : 128 * (G.edges.card % lam) < 128 * lam := Nat.mul_lt_mul_of_pos_left hmod (by omega)
      have h2' : lam * (128 * (G.edges.card / lam) + 128) =
          128 * (lam * (G.edges.card / lam)) + 128 * lam := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm lam 128]
      omega
    have hlt : 128 * G.edges.card / lam < 128 * (G.edges.card / lam) + 128 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm _ lam]; exact hle)
    omega
  omega

/-- Corollary of Lemma 8.7 (general palette `[κ]`) when the per-call `lam` satisfies
`lam0 ≤ 2 * lam`: each iteration takes at most `780 * (m / lam0)` steps. -/
theorem lemma_8_7_of_half_kappa [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ lam0 lam α β : ℕ} (hm : 2 * lam0 ≤ G.edges.card) (hlam0 : 1 ≤ lam0)
    (hhalf : lam0 ≤ 2 * lam) (st : PrimeState V E) (f : UFan V E) :
    (G.primeUFansStepK κ lam α β st f).2.2 ≤ 780 * (G.edges.card / lam0) := by
  have hraw := lemma_8_7_raw_kappa G κ lam α β st f
  have h2 : 2 ≤ G.edges.card / lam0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcap1 : G.primeCostCap lam ≤ 256 * G.edges.card / lam0 := by
    unfold primeCostCap
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (128 * G.edges.card / lam) * lam0
        ≤ (128 * G.edges.card / lam) * (2 * lam) := Nat.mul_le_mul_left _ hhalf
      _ = 2 * ((128 * G.edges.card / lam) * lam) := by ring
      _ ≤ 2 * (128 * G.edges.card) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ = 256 * G.edges.card := by ring
  have hcap2 : 256 * G.edges.card / lam0 ≤ 256 * (G.edges.card / lam0) + 255 := by
    have hdiv := Nat.div_add_mod G.edges.card lam0
    have hmod : G.edges.card % lam0 < lam0 := Nat.mod_lt _ (by omega)
    have hle : 256 * G.edges.card < lam0 * (256 * (G.edges.card / lam0) + 256) := by
      have : 256 * G.edges.card =
          256 * (lam0 * (G.edges.card / lam0)) + 256 * (G.edges.card % lam0) := by
        rw [← Nat.mul_add, hdiv]
      have h1 : 256 * (G.edges.card % lam0) < 256 * lam0 :=
        Nat.mul_lt_mul_of_pos_left hmod (by omega)
      have h2' : lam0 * (256 * (G.edges.card / lam0) + 256) =
          256 * (lam0 * (G.edges.card / lam0)) + 256 * lam0 := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm lam0 256]
      omega
    have hlt : 256 * G.edges.card / lam0 < 256 * (G.edges.card / lam0) + 256 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm _ lam0]; exact hle)
    omega
  omega

/-! ### Single-step analysis: Claims 8.1, 8.2 and Lemma 8.3 (arbitrary palette `[κ]`) -/

/-- Complete single-step theorem for `primeUFansStepK` on any loopless multigraph and palette `[κ]`:
* If the step fails, the state is unchanged.
* If `f ∈ st.ufans` and the step succeeds:
  1. `PrimeInvK` is preserved (including Claim 8.1: `m_α` and `m_β` do not increase, Claim 8.2:
     `U'` is separable, and Lemma 8.3: `Φ'` is vertex-disjoint `{α, β}`-primed and `Φ' ⊆ U'`).
  2. `uncolored` edges are unchanged (`G.uncolored st'.coloring = G.uncolored st.coloring`).
  3. `st.ufans.card - 3 ≤ st'.ufans.card` and `st'.ufans.card ≤ st.ufans.card` (Claim 8.2).
  4. `st'.primed.card = st.primed.card + 1`. -/
theorem primeUFansStepK_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ lam0 α β : ℕ} {st : PrimeState V E}
    (hinv : G.PrimeInvK κ α β st) {f : UFan V E} (hfU : f ∈ st.ufans) :
    let res := G.primeUFansStepK κ lam0 α β st f
    G.PrimeInvK κ α β res.1 ∧
    G.uncolored res.1.coloring = G.uncolored st.coloring ∧
    G.colorCount res.1.coloring α ≤ G.colorCount st.coloring α ∧
    G.colorCount res.1.coloring β ≤ G.colorCount st.coloring β ∧
    (res.2.1 = false → res.1 = st) ∧
    (res.2.1 = true →
      st.ufans.card - 3 ≤ res.1.ufans.card ∧
      res.1.ufans.card ≤ st.ufans.card ∧
      res.1.primed.card = st.primed.card + 1) := by
  classical
  obtain ⟨hα, hβ, hαβ, hχ, hU, hΦ, hsmall⟩ := hinv
  unfold primeUFansStepK
  by_cases hcost : G.primeUFanCost κ st.coloring α β f ≤ G.primeCostCap lam0
  · simp only [hcost, ↓reduceIte]
    by_cases hdisjΦ : Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)
    · simp only [hdisjΦ, ↓reduceIte]
      set χ := st.coloring
      set ab := primeColorPair α β f.alpha f.beta
      set α' := ab.1
      set β' := ab.2
      set Pu := G.primeSlotPath κ χ α β f ⟨0, by omega⟩
      set Pv := G.primeSlotPath κ χ α β f ⟨1, by omega⟩
      set Pw := G.primeSlotPath κ χ α β f ⟨2, by omega⟩
      set yu := G.primeSlotEnd κ χ α β f ⟨0, by omega⟩
      set yv := G.primeSlotEnd κ χ α β f ⟨1, by omega⟩
      set yw := G.primeSlotEnd κ χ α β f ⟨2, by omega⟩
      set χ₁ := flipPath χ α' f.alpha Pu
      set χ₂ := flipPath χ₁ β' f.beta Pv
      set χ' := if yv = f.leaf₂ then χ₂ else flipPath χ₂ β' f.beta Pw
      set f' : UFan V E := ⟨f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂, α', β'⟩
      set Uclean := st.ufans.filter fun g =>
        g ≠ f ∧ G.IsUFan κ χ' g ∧
        g.colorAt f.center ≠ some α' ∧
        g.colorAt f.leaf₁ ≠ some β' ∧
        g.colorAt f.leaf₂ ≠ some β'
      -- Basic properties of `f`, `α'`, `β'`.
      have hf := hU.isUFan hfU
      have hα'_β'_cases := primeColorPair_cases α β f.alpha f.beta
      have hdisj_cols := primeColorPair_disjoint hαβ hf.2.2.2.1
      have hα'β' : α' ≠ β' := hdisj_cols.2.2.1
      have hγβ' : f.alpha ≠ β' := hdisj_cols.1
      have hδα' : f.beta ≠ α' := hdisj_cols.2.1
      have hα'_Icc : α' ∈ Finset.Icc 1 κ := by
        dsimp only [α', ab]
        rcases hα'_β'_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [rw [h1]; rw [h1]] <;> assumption
      have hβ'_Icc : β' ∈ Finset.Icc 1 κ := by
        dsimp only [β', ab]
        rcases hα'_β'_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [rw [h2]; rw [h2]] <;> assumption
      have hγ_Icc : f.alpha ∈ Finset.Icc 1 κ :=
        Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
      have hδ_Icc : f.beta ∈ Finset.Icc 1 κ :=
        Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
      -- Maximal alternating path specs in `χ`, `χ₁`, `χ₂`.
      have hPu : G.IsMaxAltPathFrom κ χ α' f.alpha f.center yu Pu :=
        maxAltPath_spec hχ hα'_Icc hγ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.1)
      have hPv : G.IsMaxAltPathFrom κ χ β' f.beta f.leaf₁ yv Pv :=
        maxAltPath_spec hχ hβ'_Icc hδ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1)
      have hPw : G.IsMaxAltPathFrom κ χ β' f.beta f.leaf₂ yw Pw :=
        maxAltPath_spec hχ hβ'_Icc hδ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.2)
      -- Step 1: `χ₁` is a partial coloring, and `Pv, Pw` stay maximal `{β', δ}`-paths in `χ₁`.
      have hχ₁ : G.IsPartialColoring κ χ₁ :=
        hPu.flipPath_isPartialColoring hχ hα'_Icc hγ_Icc
      have hPv₁ : G.IsMaxAltPathFrom κ χ₁ β' f.beta f.leaf₁ yv Pv :=
        hPv.flipPath_of_disjoint_colors hα'β'.symm hγβ'.symm hδα' hf.2.2.2.1.symm Pu
      have hPw₁ : G.IsMaxAltPathFrom κ χ₁ β' f.beta f.leaf₂ yw Pw :=
        hPw.flipPath_of_disjoint_colors hα'β'.symm hγβ'.symm hδα' hf.2.2.2.1.symm Pu
      -- Step 2: `χ₂` is a partial coloring.
      have hχ₂ : G.IsPartialColoring κ χ₂ :=
        hPv₁.flipPath_isPartialColoring hχ₁ hβ'_Icc hδ_Icc
      -- Step 3: `χ'` is a partial coloring, and when `yv ≠ f.leaf₂`, `Pw` stays maximal in `χ₂`.
      have hPw₂ : yv ≠ f.leaf₂ → G.IsMaxAltPathFrom κ χ₂ β' f.beta f.leaf₂ yw Pw := by
        intro hne
        exact hPv₁.flipPath_of_disjoint_path hχ₁ hPw₁ hf.2.2.1.symm hne.symm
      have hχ' : G.IsPartialColoring κ χ' := by
        dsimp only [χ']
        split_ifs with hyw
        · exact hχ₂
        · exact (hPw₂ hyw).flipPath_isPartialColoring hχ₂ hβ'_Icc hδ_Icc
      -- Uncolored edges are unchanged!
      have huncol : G.uncolored χ' = G.uncolored χ := by
        dsimp only [χ']
        split_ifs
        · simp [χ₂, χ₁]
        · simp [χ₂, χ₁]
      -- Color counts of `α'` and `β'` (hence `α` and `β`) do not increase (Claim 8.1)!
      have hcnt_α' : G.colorCount χ' α' ≤ G.colorCount χ α' := by
        have h1 : G.colorCount χ₁ α' ≤ G.colorCount χ α' :=
          hPu.colorCount_flipPath_le_of_miss_right hf.2.2.2.2.2.2.2.2.2.2.1
        have h2 : G.colorCount χ₂ α' = G.colorCount χ₁ α' :=
          colorCount_flipPath_of_ne G χ₁ hα'β' hδα'.symm Pv
        have h3 : G.colorCount χ' α' = G.colorCount χ₂ α' := by
          dsimp only [χ']
          split_ifs
          · rfl
          · exact colorCount_flipPath_of_ne G χ₂ hα'β' hδα'.symm Pw
        omega
      have hcnt_β' : G.colorCount χ' β' ≤ G.colorCount χ β' := by
        have h1 : G.colorCount χ₁ β' = G.colorCount χ β' :=
          colorCount_flipPath_of_ne G χ hα'β'.symm hγβ'.symm Pu
        have hδ_v₁ : f.beta ∈ G.miss κ χ₁ f.leaf₁ :=
          (mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₁).mpr
            hf.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : G.colorCount χ₂ β' ≤ G.colorCount χ₁ β' :=
          hPv₁.colorCount_flipPath_le_of_miss_right hδ_v₁
        have h3 : G.colorCount χ' β' ≤ G.colorCount χ₂ β' := by
          dsimp only [χ']
          split_ifs with hyw
          · exact le_rfl
          · have hδ_w₁ : f.beta ∈ G.miss κ χ₁ f.leaf₂ :=
              (mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₂).mpr
                hf.2.2.2.2.2.2.2.2.2.2.2.2
            have hδ_w₂ : f.beta ∈ G.miss κ χ₂ f.leaf₂ := by
              rw [hPv₁.miss_flipPath_of_ne hf.2.2.1.symm (Ne.symm hyw)]
              exact hδ_w₁
            exact (hPw₂ hyw).colorCount_flipPath_le_of_miss_right hδ_w₂
        omega
      have hcnt_αβ : G.colorCount χ' α ≤ G.colorCount χ α ∧
          G.colorCount χ' β ≤ G.colorCount χ β := by
        rcases hα'_β'_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hcnt_α', h2 ▸ hcnt_β'⟩
        · exact ⟨h2 ▸ hcnt_β', h1 ▸ hcnt_α'⟩
      have hsmall' : κ * (G.colorCount χ' α + G.colorCount χ' β) ≤ 2 * G.edges.card :=
        le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add hcnt_αβ.1 hcnt_αβ.2)) hsmall
      -- `f'` is a valid u-fan under `χ'`!
      have hf'_valid : G.IsUFan κ χ' f' := by
        have he1_none : χ' f.edge₁ = none := by
          have hmem : f.edge₁ ∈ G.uncolored χ := mem_uncolored.mpr ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩
          rw [← huncol] at hmem
          exact (mem_uncolored.mp hmem).2
        have he2_none : χ' f.edge₂ = none := by
          have hmem : f.edge₂ ∈ G.uncolored χ :=
            mem_uncolored.mpr ⟨hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩
          rw [← huncol] at hmem
          exact (mem_uncolored.mp hmem).2
        have hα'_u₁ : α' ∈ G.miss κ χ₁ f.center :=
          hPu.miss_flipPath_start_mem_left hχ hα'_Icc hf.2.2.2.2.2.2.2.2.2.2.1
        have hα'_u₂ : α' ∈ G.miss κ χ₂ f.center :=
          (mem_miss_flipPath_of_ne_colors hα'β' hδα'.symm Pv f.center).mpr hα'_u₁
        have hα'_u : α' ∈ G.miss κ χ' f.center := by
          dsimp only [χ']
          split_ifs
          · exact hα'_u₂
          · exact (mem_miss_flipPath_of_ne_colors hα'β' hδα'.symm Pw f.center).mpr hα'_u₂
        have hδ_v₁ : f.beta ∈ G.miss κ χ₁ f.leaf₁ :=
          (mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₁).mpr
            hf.2.2.2.2.2.2.2.2.2.2.2.1
        have hδ_w₁ : f.beta ∈ G.miss κ χ₁ f.leaf₂ :=
          (mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₂).mpr
            hf.2.2.2.2.2.2.2.2.2.2.2.2
        have hβ'_v₂ : β' ∈ G.miss κ χ₂ f.leaf₁ :=
          hPv₁.miss_flipPath_start_mem_left hχ₁ hβ'_Icc hδ_v₁
        have hβ'_vw : β' ∈ G.miss κ χ' f.leaf₁ ∧ β' ∈ G.miss κ χ' f.leaf₂ := by
          dsimp only [χ']
          split_ifs with hyw
          · -- `yv = f.leaf₂`: flipping `Pv` ONCE puts `β' ∈ miss(v) ∩ miss(w)`!
            refine ⟨hβ'_v₂, ?_⟩
            have hPv₁_rev : G.IsMaxAltPathFrom κ χ₁ β' f.beta f.leaf₂ f.leaf₁ Pv.reverse :=
              hyw ▸ hPv₁.reverse
            have hmem := hPv₁_rev.miss_flipPath_start_mem_left hχ₁ hβ'_Icc hδ_w₁
            rwa [flipPath_reverse] at hmem
          · -- `yv ≠ f.leaf₂`: `Pv` and `Pw` are vertex-disjoint!
            have hPw₂_spec := hPw₂ hyw
            have hdisj_vw := hPv₁.disjoint_of_ne_endpoints hχ₁ hPw₁ hf.2.2.1.symm (Ne.symm hyw)
            have hβ'_v' : β' ∈ G.miss κ (flipPath χ₂ β' f.beta Pw) f.leaf₁ := by
              rw [hPw₂_spec.miss_flipPath_of_ne hf.2.2.1 hdisj_vw.2.2.1.symm]
              exact hβ'_v₂
            have hδ_w₂ : f.beta ∈ G.miss κ χ₂ f.leaf₂ := by
              rw [hPv₁.miss_flipPath_of_ne hf.2.2.1.symm (Ne.symm hyw)]
              exact hδ_w₁
            have hβ'_w' : β' ∈ G.miss κ (flipPath χ₂ β' f.beta Pw) f.leaf₂ :=
              hPw₂_spec.miss_flipPath_start_mem_left hχ₂ hβ'_Icc hδ_w₂
            exact ⟨hβ'_v', hβ'_w'⟩
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hα'β',
          hf.2.2.2.2.1, hf.2.2.2.2.2.1, he1_none,
          hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, he2_none,
          hα'_u, hβ'_vw.1, hβ'_vw.2⟩
      -- `Uclean` is separable under `χ'`, and inserting `f'` keeps separability!
      have hUclean_sep : G.IsSeparableUFans κ χ' Uclean := by
        refine IsSeparableUFans.of_fields ?_ ?_ ?_
        · intro g hg; exact (Finset.mem_filter.mp hg).2.2.1
        · intro g₁ hg₁ g₂ hg₂ hne
          exact hU.disjoint_edges (Finset.mem_filter.mp hg₁).1 (Finset.mem_filter.mp hg₂).1 hne
        · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
          exact hU.eq_of_colorAt (Finset.mem_filter.mp hg₁).1 (Finset.mem_filter.mp hg₂).1 hc₁ hc₂
      have hU'_sep : G.IsSeparableUFans κ χ' (insert f' Uclean) := by
        refine hUclean_sep.insert hf'_valid ?_ ?_
        · intro g hg _
          have hgf := Finset.mem_filter.mp hg
          show Disjoint f.edges g.edges
          exact hU.disjoint_edges hfU hgf.1 hgf.2.1.symm
        · intro x c hfx g hg _ hgx
          have hgf := Finset.mem_filter.mp hg
          rw [hf'_valid.colorAt_some_iff] at hfx
          rcases hfx with ⟨rfl, rfl⟩ | ⟨(rfl | rfl), rfl⟩
          · exact hgf.2.2.2.1 hgx
          · exact hgf.2.2.2.2.1 hgx
          · exact hgf.2.2.2.2.2 hgx
      -- Every `g ∈ st.primed` survives in `Uclean` (Lemma 8.3)!
      have hΦ_sub_Uclean : st.primed ⊆ Uclean := by
        intro g hgΦ
        have hgU : g ∈ st.ufans := hΦ.1 hgΦ
        have hgv := hU.isUFan hgU
        have hdisj_g : Disjoint (G.primeTouchedVertices κ χ α β f) g.vertices := by
          rw [Finset.disjoint_left]
          intro z hz hzg
          exact Finset.disjoint_left.mp hdisjΦ hz (mem_ufanVertices.mpr ⟨g, hgΦ, hzg⟩)
        have hnot_mem : ∀ z ∈ G.primeTouchedVertices κ χ α β f, z ∉ g.vertices :=
          fun z hz => Finset.disjoint_left.mp hdisj_g hz
        have hnot_u : f.center ∉ g.vertices := hnot_mem f.center (by simp [primeTouchedVertices])
        have hnot_v : f.leaf₁ ∉ g.vertices := hnot_mem f.leaf₁ (by simp [primeTouchedVertices])
        have hnot_w : f.leaf₂ ∉ g.vertices := hnot_mem f.leaf₂ (by simp [primeTouchedVertices])
        have hnot_yu : yu ∉ g.vertices := hnot_mem yu (by simp [primeTouchedVertices, yu])
        have hnot_yv : yv ∉ g.vertices := hnot_mem yv (by simp [primeTouchedVertices, yv])
        have hnot_yw : yw ∉ g.vertices := hnot_mem yw (by simp [primeTouchedVertices, yw])
        have hmiss_eq : ∀ z ∈ g.vertices, G.miss κ χ' z = G.miss κ χ z := by
          intro z hz
          have hzu : z ≠ f.center := fun h => hnot_u (h ▸ hz)
          have hzv : z ≠ f.leaf₁ := fun h => hnot_v (h ▸ hz)
          have hzw : z ≠ f.leaf₂ := fun h => hnot_w (h ▸ hz)
          have hzyu : z ≠ yu := fun h => hnot_yu (h ▸ hz)
          have hzyv : z ≠ yv := fun h => hnot_yv (h ▸ hz)
          have hzyw : z ≠ yw := fun h => hnot_yw (h ▸ hz)
          have h1 : G.miss κ χ₁ z = G.miss κ χ z := hPu.miss_flipPath_of_ne hzu hzyu
          have h2 : G.miss κ χ₂ z = G.miss κ χ₁ z := hPv₁.miss_flipPath_of_ne hzv hzyv
          have h3 : G.miss κ χ' z = G.miss κ χ₂ z := by
            dsimp only [χ']
            split_ifs with hyw
            · rfl
            · exact (hPw₂ hyw).miss_flipPath_of_ne hzw hzyw
          rw [h3, h2, h1]
        have hg_valid' : G.IsUFan κ χ' g := by
          have he1 : χ' g.edge₁ = none := by
            have hmem : g.edge₁ ∈ G.uncolored χ := mem_uncolored.mpr ⟨hgv.2.2.2.2.1, hgv.2.2.2.2.2.2.1⟩
            rw [← huncol] at hmem; exact (mem_uncolored.mp hmem).2
          have he2 : χ' g.edge₂ = none := by
            have hmem : g.edge₂ ∈ G.uncolored χ :=
              mem_uncolored.mpr ⟨hgv.2.2.2.2.2.2.2.1, hgv.2.2.2.2.2.2.2.2.2.1⟩
            rw [← huncol] at hmem; exact (mem_uncolored.mp hmem).2
          exact ⟨hgv.1, hgv.2.1, hgv.2.2.1, hgv.2.2.2.1,
            hgv.2.2.2.2.1, hgv.2.2.2.2.2.1, he1,
            hgv.2.2.2.2.2.2.2.1, hgv.2.2.2.2.2.2.2.2.1, he2,
            by rw [hmiss_eq g.center (by simp [UFan.vertices])]; exact hgv.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hmiss_eq g.leaf₁ (by simp [UFan.vertices])]; exact hgv.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hmiss_eq g.leaf₂ (by simp [UFan.vertices])]; exact hgv.2.2.2.2.2.2.2.2.2.2.2.2⟩
        refine Finset.mem_filter.mpr ⟨hgU, ?_, hg_valid', ?_, ?_, ?_⟩
        · intro heq; subst heq; exact hnot_u (by simp [UFan.vertices])
        · intro hc; exact hnot_u (IsUFan.mem_vertices_of_colorAt hc)
        · intro hc; exact hnot_v (IsUFan.mem_vertices_of_colorAt hc)
        · intro hc; exact hnot_w (IsUFan.mem_vertices_of_colorAt hc)
      -- `IsPrimedDisjoint` for `insert f' st.primed` (Lemma 8.3).
      have hf'_not_primed : f' ∉ st.primed := by
        intro hmem
        have hu_in : f.center ∈ ufanVertices st.primed :=
          mem_ufanVertices.mpr ⟨f', hmem, by simp [f', UFan.vertices]⟩
        exact Finset.disjoint_left.mp hdisjΦ (by simp [primeTouchedVertices]) hu_in
      have hf'_primed : f'.IsPrimed α β := hα'_β'_cases
      have hΦ'_spec : IsPrimedDisjoint α β (insert f' Uclean) (insert f' st.primed) := by
        refine ⟨Finset.insert_subset_insert f' hΦ_sub_Uclean, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hgΦ
          · exact hf'_primed
          · exact hΦ.2.1 g hgΦ
        · intro g₁ hg₁ g₂ hg₂ hne
          have hdisj_f' : ∀ g ∈ st.primed, Disjoint f'.vertices g.vertices := by
            intro g hgΦ
            rw [Finset.disjoint_left]
            intro z hzf hzg
            have hzt : z ∈ G.primeTouchedVertices κ χ α β f := by
              simp only [f', UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hzf
              rcases hzf with rfl | rfl | rfl <;> simp [primeTouchedVertices]
            exact Finset.disjoint_left.mp hdisjΦ hzt (mem_ufanVertices.mpr ⟨g, hgΦ, hzg⟩)
          rcases Finset.mem_insert.mp hg₁ with rfl | hg₁Φ <;>
          rcases Finset.mem_insert.mp hg₂ with rfl | hg₂Φ
          · exact absurd rfl hne
          · exact hdisj_f' g₂ hg₂Φ
          · exact (hdisj_f' g₁ hg₁Φ).symm
          · exact hΦ.2.2 g₁ hg₁Φ g₂ hg₂Φ hne
      -- Cardinality bounds on `U'` (Claim 8.2): `|U| - 3 ≤ |U'| ≤ |U|`.
      have hf'_not_Uclean : f' ∉ Uclean := by
        intro hmem
        have h := (Finset.mem_filter.mp hmem).2.2.2.1
        exact h (IsUFan.colorAt_center f')
      have hcard_U' : (insert f' Uclean).card = Uclean.card + 1 :=
        Finset.card_insert_of_notMem hf'_not_Uclean
      have hUclean_le : Uclean.card ≤ st.ufans.card - 1 := by
        have hsub : Uclean ⊆ st.ufans.erase f := fun g hg =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hg).2.1, (Finset.mem_filter.mp hg).1⟩
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem hfU] at hle
      -- Bound `(st.ufans.erase f \ Uclean).card ≤ 3` by covering with `Bad_0 ∪ Bad_1 ∪ Bad_2`.
      let Urest := st.ufans.erase f
      let Bad₀ : Finset (UFan V E) :=
        if Pu = [] then Urest.filter fun g => g.colorAt f.center = some α'
        else Urest.filter fun g => ∃ c, g.colorAt yu = some c ∧ c ∉ G.miss κ χ₁ yu
      let Bad₁ : Finset (UFan V E) :=
        if Pv = [] then Urest.filter fun g => g.colorAt f.leaf₁ = some β'
        else Urest.filter fun g => ∃ c, g.colorAt yv = some c ∧
          c ∈ G.miss κ χ₁ yv ∧ c ∉ G.miss κ χ₂ yv
      let Bad₂ : Finset (UFan V E) :=
        if Pw = [] then Urest.filter fun g => g.colorAt f.leaf₂ = some β'
        else if yv = f.leaf₂ then ∅
        else Urest.filter fun g => ∃ c, g.colorAt yw = some c ∧
          c ∈ G.miss κ χ₂ yw ∧ c ∉ G.miss κ χ' yw
      have hBad₀_le : Bad₀.card ≤ 1 := by
        dsimp only [Bad₀]
        split_ifs with hnil
        · rw [Finset.card_le_one]
          intro g₁ hg₁ g₂ hg₂
          rw [Finset.mem_filter] at hg₁ hg₂
          exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
            hg₁.2 hg₂.2
        · rw [Finset.card_le_one]
          intro g₁ hg₁ g₂ hg₂
          rw [Finset.mem_filter] at hg₁ hg₂
          obtain ⟨c₁, hc₁, hnot₁⟩ := hg₁.2
          obtain ⟨c₂, hc₂, hnot₂⟩ := hg₂.2
          have hm₁ := IsUComponent.colorAt_mem_miss (g := .fan g₁) (hU.isUFan (Finset.mem_of_mem_erase hg₁.1)) hc₁
          have hm₂ := IsUComponent.colorAt_mem_miss (g := .fan g₂) (hU.isUFan (Finset.mem_of_mem_erase hg₂.1)) hc₂
          have hceq := hPu.eq_of_removed_miss_flipPath hχ hα'_Icc hγ_Icc hm₁ hnot₁ hm₂ hnot₂
          exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
            hc₁ (hceq ▸ hc₂)
      have hBad₁_le : Bad₁.card ≤ 1 := by
        dsimp only [Bad₁]
        split_ifs with hnil
        · rw [Finset.card_le_one]
          intro g₁ hg₁ g₂ hg₂
          rw [Finset.mem_filter] at hg₁ hg₂
          exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
            hg₁.2 hg₂.2
        · rw [Finset.card_le_one]
          intro g₁ hg₁ g₂ hg₂
          rw [Finset.mem_filter] at hg₁ hg₂
          obtain ⟨c₁, hc₁, hm₁, hnot₁⟩ := hg₁.2
          obtain ⟨c₂, hc₂, hm₂, hnot₂⟩ := hg₂.2
          have hceq := hPv₁.eq_of_removed_miss_flipPath hχ₁ hβ'_Icc hδ_Icc hm₁ hnot₁ hm₂ hnot₂
          exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
            hc₁ (hceq ▸ hc₂)
      have hBad₂_le : Bad₂.card ≤ 1 := by
        dsimp only [Bad₂]
        split_ifs with hnil hyw
        · rw [Finset.card_le_one]
          intro g₁ hg₁ g₂ hg₂
          rw [Finset.mem_filter] at hg₁ hg₂
          exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
            hg₁.2 hg₂.2
        · simp
        · rw [Finset.card_le_one]
          intro g₁ hg₁ g₂ hg₂
          rw [Finset.mem_filter] at hg₁ hg₂
          obtain ⟨c₁, hc₁, hm₁, hnot₁⟩ := hg₁.2
          obtain ⟨c₂, hc₂, hm₂, hnot₂⟩ := hg₂.2
          have hχ'_eq : χ' = flipPath χ₂ β' f.beta Pw := by simp only [χ', hyw, ↓reduceIte]
          rw [hχ'_eq] at hnot₁ hnot₂
          have hceq := (hPw₂ hyw).eq_of_removed_miss_flipPath hχ₂ hβ'_Icc hδ_Icc hm₁ hnot₁ hm₂ hnot₂
          exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
            hc₁ (hceq ▸ hc₂)
      -- Show `Urest \ Uclean ⊆ Bad₀ ∪ Bad₁ ∪ Bad₂`.
      have hcover : Urest \ Uclean ⊆ Bad₀ ∪ Bad₁ ∪ Bad₂ := by
        intro g hg
        rw [Finset.mem_sdiff] at hg
        obtain ⟨hgRest, hgNotClean⟩ := hg
        have hgne : g ≠ f := (Finset.mem_erase.mp hgRest).1
        have hgU : g ∈ st.ufans := (Finset.mem_erase.mp hgRest).2
        have hgv := hU.isUFan hgU
        -- Helper: if both colors of a maximal path are missing at the start vertex, the path is empty.
        have hnil_of_both_miss : ∀ {c₁ c₂ : ℕ} {x y : V} {P : List E},
            G.IsMaxAltPathFrom κ χ c₁ c₂ x y P →
            c₁ ∈ G.miss κ χ x → c₂ ∈ G.miss κ χ x → P = [] := by
          intro c₁ c₂ x y P hP hc₁ hc₂
          by_contra hneP
          have h1 := (hP.first_altColors_of_miss hc₁ hneP).1
          have hpos : 0 < P.length := List.length_pos_iff.mpr hneP
          obtain ⟨vs, hw, hh, _, _⟩ := hP.1.1
          have hx0 : vs[0]'(by rw [hw.1]; omega) = x := by
            cases vs with
            | nil => simp at hh
            | cons a t => simpa using hh
          have he0 := hw.2 0 hpos
          have hx_e0 : x ∈ G.ends P[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
          exact (mem_miss.mp hc₂).2 _ he0.1 hx_e0 (by simpa using h1 0 hpos)
        by_cases hc_u : g.colorAt f.center = some α'
        · have hα'_miss : α' ∈ G.miss κ χ f.center :=
            IsUComponent.colorAt_mem_miss (g := .fan g) hgv hc_u
          have hPunil : Pu = [] := hnil_of_both_miss hPu hα'_miss hf.2.2.2.2.2.2.2.2.2.2.1
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (by simp [Bad₀, hPunil, hgRest, hc_u]))
        · by_cases hc_v : g.colorAt f.leaf₁ = some β'
          · have hβ'_miss : β' ∈ G.miss κ χ f.leaf₁ :=
              IsUComponent.colorAt_mem_miss (g := .fan g) hgv hc_v
            have hPvnil : Pv = [] := hnil_of_both_miss hPv hβ'_miss hf.2.2.2.2.2.2.2.2.2.2.2.1
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp [Bad₁, hPvnil, hgRest, hc_v]))
          · by_cases hc_w : g.colorAt f.leaf₂ = some β'
            · have hβ'_miss : β' ∈ G.miss κ χ f.leaf₂ :=
                IsUComponent.colorAt_mem_miss (g := .fan g) hgv hc_w
              have hPwnil : Pw = [] := hnil_of_both_miss hPw hβ'_miss hf.2.2.2.2.2.2.2.2.2.2.2.2
              exact Finset.mem_union_right _ (by simp [Bad₂, hPwnil, hgRest, hc_w])
            · -- `g` does not conflict at `u, v, w`, so `g` must be damaged under `χ'`.
              have hdam : G.IsDamaged κ χ' (.fan g) := by
                intro hval'
                exact hgNotClean (Finset.mem_filter.mpr ⟨hgU, hgne, hval', hc_u, hc_v, hc_w⟩)
              rw [isDamaged_iff_of_valid (g := .fan g) hgv] at hdam
              rcases hdam with ⟨e, heg, hne_none⟩ | ⟨z, c, hgz, hnot_miss'⟩
              · -- Impossible: uncolored edges did not change!
                have he_none : χ e = none := by
                  simp only [UComponent.edges, UFan.edges, Finset.mem_insert,
                    Finset.mem_singleton] at heg
                  rcases heg with rfl | rfl
                  · exact hgv.2.2.2.2.2.2.1
                  · exact hgv.2.2.2.2.2.2.2.2.2.1
                have he_mem : e ∈ G.edges := hgv.edges_subset heg
                have hmem_uncol : e ∈ G.uncolored χ := mem_uncolored.mpr ⟨he_mem, he_none⟩
                rw [← huncol] at hmem_uncol
                exact absurd (mem_uncolored.mp hmem_uncol).2 hne_none
              · have hc_miss : c ∈ G.miss κ χ z :=
                  IsUComponent.colorAt_mem_miss (g := .fan g) hgv hgz
                by_cases hm1 : c ∉ G.miss κ χ₁ z
                · obtain ⟨hPunne, hz, _⟩ := hPu.mem_sdiff_miss_flipPath hχ hα'_Icc hγ_Icc hc_miss hm1
                  rcases hz with rfl | rfl
                  · -- At `z = f.center`, the only color removed by flipping `Pu` is `f.alpha`!
                    have hrm := hPu.miss_flipPath_start_of_miss_right hχ hα'_Icc hPunne
                      hf.2.2.2.2.2.2.2.2.2.2.1
                    have hceq : c = f.alpha := by
                      by_contra hne_c
                      exact hm1 (by rw [hrm]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_c, hc_miss⟩))
                    exact absurd (hU.eq_of_colorAt hgU hfU hgz (hceq ▸ IsUFan.colorAt_center f)) hgne
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (by simp only [Bad₀, hPunne, ↓reduceIte, Finset.mem_filter]; exact ⟨hgRest, c, hgz, hm1⟩))
                · push Not at hm1
                  by_cases hm2 : c ∉ G.miss κ χ₂ z
                  · obtain ⟨hPvnne, hz, _⟩ := hPv₁.mem_sdiff_miss_flipPath hχ₁ hβ'_Icc hδ_Icc hm1 hm2
                    rcases hz with rfl | rfl
                    · have hδ_v₁ : f.beta ∈ G.miss κ χ₁ f.leaf₁ :=
                        (mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₁).mpr
                          hf.2.2.2.2.2.2.2.2.2.2.2.1
                      have hrm := hPv₁.miss_flipPath_start_of_miss_right hχ₁ hβ'_Icc hPvnne hδ_v₁
                      have hceq : c = f.beta := by
                        by_contra hne_c
                        exact hm2 (by rw [hrm]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_c, hm1⟩))
                      exact absurd (hU.eq_of_colorAt hgU hfU hgz (hceq ▸ hf.colorAt_leaf₁)) hgne
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (by simp only [Bad₁, hPvnne, ↓reduceIte, Finset.mem_filter]; exact ⟨hgRest, c, hgz, hm1, hm2⟩))
                  · push Not at hm2
                    have hyw : yv ≠ f.leaf₂ := by
                      intro heq
                      have : χ' = χ₂ := by simp only [χ', heq, ↓reduceIte]
                      exact hnot_miss' (this ▸ hm2)
                    have hχ'_eq : χ' = flipPath χ₂ β' f.beta Pw := by simp only [χ', hyw, ↓reduceIte]
                    have hnot' : c ∉ G.miss κ (flipPath χ₂ β' f.beta Pw) z := hχ'_eq ▸ hnot_miss'
                    obtain ⟨hPwnne, hz, _⟩ := (hPw₂ hyw).mem_sdiff_miss_flipPath hχ₂ hβ'_Icc hδ_Icc hm2 hnot'
                    rcases hz with rfl | rfl
                    · have hδ_w₁ : f.beta ∈ G.miss κ χ₁ f.leaf₂ :=
                        (mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₂).mpr
                          hf.2.2.2.2.2.2.2.2.2.2.2.2
                      have hδ_w₂ : f.beta ∈ G.miss κ χ₂ f.leaf₂ := by
                        rw [hPv₁.miss_flipPath_of_ne hf.2.2.1.symm (Ne.symm hyw)]
                        exact hδ_w₁
                      have hrm := (hPw₂ hyw).miss_flipPath_start_of_miss_right hχ₂ hβ'_Icc hPwnne hδ_w₂
                      have hceq : c = f.beta := by
                        by_contra hne_c
                        exact hnot' (by rw [hrm]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_c, hm2⟩))
                      exact absurd (hU.eq_of_colorAt hgU hfU hgz (hceq ▸ hf.colorAt_leaf₂)) hgne
                    · exact Finset.mem_union_right _
                        (by simp only [Bad₂, hPwnne, hyw, ↓reduceIte, Finset.mem_filter]
                            exact ⟨hgRest, c, hgz, hm2, hnot_miss'⟩)
      have hsdiff_le : (Urest \ Uclean).card ≤ 3 :=
        calc (Urest \ Uclean).card
            ≤ (Bad₀ ∪ Bad₁ ∪ Bad₂).card := Finset.card_le_card hcover
          _ ≤ (Bad₀ ∪ Bad₁).card + Bad₂.card := Finset.card_union_le _ _
          _ ≤ Bad₀.card + Bad₁.card + Bad₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 1 + 1 + 1 := by omega
          _ = 3 := rfl
      have hUclean_sub_Urest : Uclean ⊆ Urest := fun g hg =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hg).2.1, (Finset.mem_filter.mp hg).1⟩
      have hUrest_card : Urest.card = st.ufans.card - 1 := Finset.card_erase_of_mem hfU
      have hUclean_ge : st.ufans.card - 4 ≤ Uclean.card := by
        have h := Finset.card_sdiff_add_card_eq_card hUclean_sub_Urest
        omega
      have hst_pos : 1 ≤ st.ufans.card := Finset.card_pos.mpr ⟨f, hfU⟩
      have hcard_Φ' : (insert f' st.primed).card = st.primed.card + 1 :=
        Finset.card_insert_of_notMem hf'_not_primed
      exact ⟨⟨hα, hβ, hαβ, hχ', hU'_sep, hΦ'_spec, hsmall'⟩, huncol, hcnt_αβ.1, hcnt_αβ.2,
        fun h => by simp at h, fun _ => ⟨by omega, by omega, hcard_Φ'⟩⟩
    · simp only [hdisjΦ, ↓reduceIte]
      exact ⟨⟨hα, hβ, hαβ, hχ, hU, hΦ, hsmall⟩, by simp, le_rfl, le_rfl, by simp⟩
  · simp only [hcost, ↓reduceIte]
    exact ⟨⟨hα, hβ, hαβ, hχ, hU, hΦ, hsmall⟩, by simp, le_rfl, le_rfl, by simp⟩

end EdgeGraph

end Vizing
