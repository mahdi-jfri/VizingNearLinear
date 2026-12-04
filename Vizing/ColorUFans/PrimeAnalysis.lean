module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.PrimeBadPhi
import Mathlib.Tactic.Ring

/-!
# Analysis of `Prime-U-Fans`: Claims 8.1, 8.2 and Lemmas 8.3, 8.5 (Section 8.1 & Appendix A)

This file completes the multi-step analysis of Algorithm 7 (`Prime-U-Fans`, `color-ufans.tex:76-168`,
Appendix A Lemma A.8) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and
T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), for both general palettes
`[κ]` on loopless multigraphs and the simple-graph palette `κ = Δ + 1`, and re-exports Lemma 8.5
from `Vizing/ColorUFans/PrimeBadPhi.lean`:

* `PrimeValidChoicesK` / `PrimeValidChoices`, `PrimeUFansValidChoicesK` / `PrimeUFansValidChoices`,
  `primeUFansRunK_spec` / `primeUFansRun_spec`, `primeUFansK_spec` / `primeUFans_spec`.
* **`claim_8_1_kappa`** / **`claim_8_1`** (Claim 8.1): `κ * (m_α + m_β) ≤ 2 * m` throughout
  `Prime-U-Fans`.
* **`claim_8_2_kappa`** / **`claim_8_2`** (Claim 8.2, with `48 * Δ ≤ |U|`) and
  **`claim_8_2_while_kappa`** / **`claim_8_2_while`** (during the `while` loop for all `1 ≤ |U|`).
* **`lemma_8_3_kappa`** / **`lemma_8_3`** (Lemma 8.3): `Φ ⊆ U` consists of vertex-disjoint
  `{α, β}`-primed u-fans throughout `Prime-U-Fans`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Multi-step execution of `Prime-U-Fans` (general palette `[κ]`) -/

/-- A sequence of sampled u-fans `choices` is valid for `primeUFansRunK` from state `st` with
palette `[κ]` and target `k` if each choice consumed while `|Φ| < k` belongs to the current `U`. -/
noncomputable def PrimeValidChoicesK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ lam0 α β k : ℕ) : PrimeState V E → List (UFan V E) → Prop
  | _, [] => True
  | st, f :: rest =>
    st.primed.card < k →
      f ∈ st.ufans ∧
      G.PrimeValidChoicesK κ lam0 α β k (G.primeUFansStepK κ lam0 α β st f).1 rest

/-- Multi-step specification of `primeUFansRunK` (combining `primeUFansStepK_spec` and
`lemma_8_7_kappa`). -/
theorem primeUFansRunK_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ lam0 α β k : ℕ}
    (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    {st : PrimeState V E} (hinv : G.PrimeInvK κ α β st)
    {choices : List (UFan V E)} (hval : G.PrimeValidChoicesK κ lam0 α β k st choices) :
    let res := G.primeUFansRunK κ lam0 α β k st choices
    G.PrimeInvK κ α β res.1 ∧
    G.uncolored res.1.coloring = G.uncolored st.coloring ∧
    G.colorCount res.1.coloring α ≤ G.colorCount st.coloring α ∧
    G.colorCount res.1.coloring β ≤ G.colorCount st.coloring β ∧
    st.primed.card ≤ res.1.primed.card ∧
    (st.primed.card ≤ k → res.1.primed.card ≤ k) ∧
    st.ufans.card - 3 * (res.1.primed.card - st.primed.card) ≤ res.1.ufans.card ∧
    res.1.ufans.card ≤ st.ufans.card ∧
    res.2.2 ≤ res.2.1 * (396 * (G.edges.card / lam0)) := by
  induction choices generalizing st with
  | nil =>
    simp only [primeUFansRunK]
    exact ⟨hinv, by simp, le_rfl, le_rfl, le_rfl, fun h => h, by simp, le_rfl, by simp⟩
  | cons f rest ih =>
    simp only [primeUFansRunK]
    by_cases hlt : st.primed.card < k
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hfU, hval_rest⟩ := hval hlt
      have hstep := primeUFansStepK_spec (lam0 := lam0) hinv hfU
      have hcost := lemma_8_7_kappa (κ := κ) (α := α) (β := β) hm hlam st f
      have hih := ih hstep.1 hval_rest
      set r := G.primeUFansStepK κ lam0 α β st f
      set r' := G.primeUFansRunK κ lam0 α β k r.1 rest
      refine ⟨hih.1, hih.2.1.trans hstep.2.1, le_trans hih.2.2.1 hstep.2.2.1,
        le_trans hih.2.2.2.1 hstep.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · cases hsucc : r.2.1
        · rw [hstep.2.2.2.2.1 hsucc] at hih; exact hih.2.2.2.2.1
        · have h1 := (hstep.2.2.2.2.2 hsucc).2.2
          have h2 := hih.2.2.2.2.1
          omega
      · intro _
        cases hsucc : r.2.1
        · rw [hstep.2.2.2.2.1 hsucc] at hih; exact hih.2.2.2.2.2.1 (by omega)
        · have h1 := (hstep.2.2.2.2.2 hsucc).2.2
          exact hih.2.2.2.2.2.1 (by omega)
      · cases hsucc : r.2.1
        · rw [hstep.2.2.2.2.1 hsucc] at hih; exact hih.2.2.2.2.2.2.1
        · obtain ⟨hdrop, hleU, hincΦ⟩ := hstep.2.2.2.2.2 hsucc
          have h1 := hih.2.2.2.2.1
          have h2 := hih.2.2.2.2.2.2.1
          omega
      · cases hsucc : r.2.1
        · rw [hstep.2.2.2.2.1 hsucc] at hih; exact hih.2.2.2.2.2.2.2.1
        · obtain ⟨_, hleU, _⟩ := hstep.2.2.2.2.2 hsucc
          exact le_trans hih.2.2.2.2.2.2.2.1 hleU
      · have h2 := hih.2.2.2.2.2.2.2.2
        have hmul : (r'.2.1 + 1) * (396 * (G.edges.card / lam0)) =
            r'.2.1 * (396 * (G.edges.card / lam0)) + 396 * (G.edges.card / lam0) := by ring
        omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨hinv, by simp, le_rfl, le_rfl, le_rfl, fun h => h, by simp, le_rfl, by simp⟩

/-- At entry to `Prime-U-Fans` (with `Φ = ∅` and two least common colors `α, β ∈ [κ]`),
`PrimeInvK` holds. -/
theorem primeInvK_init [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlc : G.IsTwoLeastCommon κ χ α β) :
    G.PrimeInvK κ α β ⟨χ, U, ∅⟩ :=
  ⟨hlc.1, hlc.2.1, hlc.2.2.1, hχ, hU,
   ⟨Finset.empty_subset U, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩,
   hlc.mul_add_le⟩

/-- Validity of a sequence of sampled u-fans for Algorithm 7 (`primeUFansK`) with degree parameter
`Δ` and palette `[κ]`. -/
abbrev PrimeUFansValidChoicesK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ α β : ℕ) (χ : E → Option ℕ) (U : Finset (UFan V E)) (choices : List (UFan V E)) : Prop :=
  G.PrimeValidChoicesK κ U.card α β (primeTarget Δ U.card) ⟨χ, U, ∅⟩ choices

/-- Multi-step specification of Algorithm 7 (`primeUFansK`) with per-call `λ = |U|`, target
`primeTarget Δ |U|`, and palette `[κ]`. -/
theorem primeUFansK_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlam : 1 ≤ U.card)
    (hlc : G.IsTwoLeastCommon κ χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoicesK Δ κ α β χ U choices) :
    let res := G.primeUFansK Δ κ α β χ U choices
    G.PrimeInvK κ α β res.1 ∧
    G.uncolored res.1.coloring = G.uncolored χ ∧
    G.colorCount res.1.coloring α ≤ G.colorCount χ α ∧
    G.colorCount res.1.coloring β ≤ G.colorCount χ β ∧
    res.1.primed.card ≤ primeTarget Δ U.card ∧
    U.card - 3 * res.1.primed.card ≤ res.1.ufans.card ∧
    res.1.ufans.card ≤ U.card ∧
    res.2.2 ≤ res.2.1 * (396 * (G.edges.card / U.card)) := by
  have hspec := primeUFansRunK_spec hU.two_mul_card_le hlam (primeInvK_init hχ hU hlc) hval
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
    hspec.2.2.2.2.2.1 (Nat.zero_le _), ?_, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2⟩
  simpa only [primeUFansK, Finset.card_empty, Nat.sub_zero] using hspec.2.2.2.2.2.2.1

/-! ### Claims 8.1, 8.2 and Lemma 8.3 (general palette `[κ]`) -/

/-- **Claim 8.1 (general palette `[κ]`)** (Section 8.1, `cl:small colors`; Appendix A, Lemma A.8):
Throughout the run of `Prime-U-Fans` starting from the two least common colors `α, β ∈ [κ]`,
the total number of edges colored `α` or `β` satisfies `κ * (m_α + m_β) ≤ 2 * m` (in fact
neither `m_α` nor `m_β` ever increases during `Prime-U-Fans`). For a multigraph with
`κ = Δ + μ`, this bound `(Δ + μ) * (m_α + m_β) ≤ 2 * m` is tighter than the simple-graph bound
by `(Δ + 1) / (Δ + μ)` and cancels `κ` in `claim_8_4_two_colors_kappa`. -/
theorem claim_8_1_kappa [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ κ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlam : 1 ≤ U.card) (hlc : G.IsTwoLeastCommon κ χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoicesK Δ κ α β χ U choices) :
    let st' := (G.primeUFansK Δ κ α β χ U choices).1
    κ * (G.colorCount st'.coloring α + G.colorCount st'.coloring β) ≤ 2 * G.edges.card :=
  (primeUFansK_spec hχ hU hlam hlc hval).1.2.2.2.2.2.2

/-- Arithmetic helper for Claim 8.2: if `6 * Δ * j ≤ lam` and `lam - 3 * j ≤ u`, then
`(2 * Δ - 1) * lam ≤ 2 * Δ * u` and `lam ≤ 2 * u`. -/
private theorem claim_8_2_arith {Δ lam j u : ℕ} (hΔ : 1 ≤ Δ)
    (h6 : 6 * Δ * j ≤ lam) (hdrop : lam - 3 * j ≤ u) :
    (2 * Δ - 1) * lam ≤ 2 * Δ * u ∧ lam ≤ 2 * u := by
  have hle : 3 * j ≤ lam := by
    have : 3 * j ≤ 6 * Δ * j := by
      calc 3 * j ≤ 6 * 1 * j := by omega
        _ ≤ 6 * Δ * j := Nat.mul_le_mul_right j (Nat.mul_le_mul_left 6 hΔ)
    omega
  have hmul1 : 2 * Δ * (lam - 3 * j) ≤ 2 * Δ * u := Nat.mul_le_mul_left (2 * Δ) hdrop
  have hsub : (2 * Δ - 1) * lam + lam = 2 * Δ * lam := by
    have : (2 * Δ - 1 + 1) * lam = 2 * Δ * lam := by congr 1; omega
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hmul2 : 2 * Δ * (lam - 3 * j) + 6 * Δ * j = 2 * Δ * lam := by
    have : 2 * Δ * (lam - 3 * j + 3 * j) = 2 * Δ * lam := by rw [Nat.sub_add_cancel hle]
    rw [Nat.mul_add] at this
    have h6eq : 2 * Δ * (3 * j) = 6 * Δ * j := by ring
    omega
  have h1 : (2 * Δ - 1) * lam ≤ 2 * Δ * u := by omega
  have h2 : lam ≤ 2 * u := by
    have hle1 : Δ * lam ≤ (2 * Δ - 1) * lam := Nat.mul_le_mul_right lam (by omega)
    have h2mul : Δ * lam ≤ Δ * (2 * u) := by
      have : 2 * Δ * u = Δ * (2 * u) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h2mul (by omega)
  exact ⟨h1, h2⟩

/-- **Claim 8.2 (general palette `[κ]`)** (Section 8.1, `cl:big U`; Appendix A, Lemma A.8):
Whenever `λ = |U| ≥ 48 * Δ` (with `1 ≤ Δ`), throughout the entire run of `Prime-U-Fans`
(including at termination), `U` loses at most `3 * ⌈λ / (48 * Δ)⌉` u-fans, and
`(2 * Δ - 1) * λ ≤ 2 * Δ * |U'|` (i.e., `|U'| ≥ (1 - 1 / (2 * Δ)) * λ`) and `λ ≤ 2 * |U'|`.

Departure from the paper: Claim 8.2 (`color-ufans.tex:85-93`) states `|U'| ≥ (1 - 1 / (2 * Δ)) * λ`
without the hypothesis `λ ≥ 48 * Δ`, which fails at termination when `λ < 48 * Δ`. Adding
`48 * Δ ≤ |U|` restores the paper's exact statement and proof (and `claim_8_2_while_kappa` shows
that during the `while` loop, before termination, the inequality holds for every `1 ≤ |U|`). See
`corrections/paper.md`, "Claim 8.2 and Lemma 8.8". -/
theorem claim_8_2_kappa [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ κ α β : ℕ}
    (hΔ : 1 ≤ Δ) {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (h48 : 48 * Δ ≤ U.card) (hlc : G.IsTwoLeastCommon κ χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoicesK Δ κ α β χ U choices) :
    let st' := (G.primeUFansK Δ κ α β χ U choices).1
    U.card - 3 * primeTarget Δ U.card ≤ st'.ufans.card ∧
    (2 * Δ - 1) * U.card ≤ 2 * Δ * st'.ufans.card ∧
    U.card ≤ 2 * st'.ufans.card := by
  have hspec := primeUFansK_spec hχ hU (by omega) hlc hval
  have hΦle := hspec.2.2.2.2.1
  have hdrop := hspec.2.2.2.2.2.1
  have hk_le : 24 * Δ * primeTarget Δ U.card ≤ U.card := mul_primeTarget_le hΔ h48
  have h6 : 6 * Δ * primeTarget Δ U.card ≤ U.card := by
    have : 6 * Δ * primeTarget Δ U.card ≤ 24 * Δ * primeTarget Δ U.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Δ (by omega))
    omega
  have hpart1 : U.card - 3 * primeTarget Δ U.card ≤
      (G.primeUFansK Δ κ α β χ U choices).1.ufans.card := by omega
  exact ⟨hpart1, claim_8_2_arith hΔ h6 hpart1⟩

/-- During the `while` loop of `Prime-U-Fans` (whenever `|Φ| < ⌈λ / (48 * Δ)⌉`, i.e., before the
loop terminates), `|U'| ≥ (1 - 1 / (2 * Δ)) * λ` and `λ ≤ 2 * |U'|` hold for *every* `1 ≤ λ`
and arbitrary palette `[κ]`. -/
theorem claim_8_2_while_kappa [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ κ α β : ℕ}
    (hΔ : 1 ≤ Δ) {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlam : 1 ≤ U.card) (hlc : G.IsTwoLeastCommon κ χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoicesK Δ κ α β χ U choices)
    (hlt : (G.primeUFansK Δ κ α β χ U choices).1.primed.card < primeTarget Δ U.card) :
    let st' := (G.primeUFansK Δ κ α β χ U choices).1
    (2 * Δ - 1) * U.card ≤ 2 * Δ * st'.ufans.card ∧
    U.card ≤ 2 * st'.ufans.card := by
  have hspec := primeUFansK_spec hχ hU hlam hlc hval
  have hdrop := hspec.2.2.2.2.2.1
  have h48lt : 48 * Δ * (G.primeUFansK Δ κ α β χ U choices).1.primed.card < U.card :=
    (lt_primeTarget_iff hΔ).mp hlt
  have h6 : 6 * Δ * (G.primeUFansK Δ κ α β χ U choices).1.primed.card ≤ U.card := by
    have : 6 * Δ * (G.primeUFansK Δ κ α β χ U choices).1.primed.card ≤
        48 * Δ * (G.primeUFansK Δ κ α β χ U choices).1.primed.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Δ (by omega))
    omega
  exact claim_8_2_arith hΔ h6 hdrop

/-- **Lemma 8.3 (general palette `[κ]`)** (Section 8.1, `lem:bipartite:0`; Appendix A, Lemma A.8):
Throughout the run of `Prime-U-Fans`, the u-fans in `Φ` are pairwise vertex-disjoint,
`{α, β}`-primed, and contained in `U`. -/
theorem lemma_8_3_kappa [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ κ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring κ χ) (hU : G.IsSeparableUFans κ χ U)
    (hlam : 1 ≤ U.card) (hlc : G.IsTwoLeastCommon κ χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoicesK Δ κ α β χ U choices) :
    let st' := (G.primeUFansK Δ κ α β χ U choices).1
    IsPrimedDisjoint α β st'.ufans st'.primed :=
  (primeUFansK_spec hχ hU hlam hlc hval).1.2.2.2.2.2.1

/-! ### Simple-graph (`κ = Δ + 1`) specializations -/

/-- Validity of a sequence of sampled u-fans for `primeUFansRun` at palette size `Δ + 1`. -/
abbrev PrimeValidChoices [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ lam0 α β k : ℕ) (st : PrimeState V E) (choices : List (UFan V E)) : Prop :=
  G.PrimeValidChoicesK (Δ + 1) lam0 α β k st choices

theorem primeUFansRun_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 α β k : ℕ}
    (hm : 2 * lam0 ≤ G.edges.card) (hlam : 1 ≤ lam0)
    {st : PrimeState V E} (hinv : G.PrimeInv Δ α β st)
    {choices : List (UFan V E)} (hval : G.PrimeValidChoices Δ lam0 α β k st choices) :
    let res := G.primeUFansRun Δ lam0 α β k st choices
    G.PrimeInv Δ α β res.1 ∧
    G.uncolored res.1.coloring = G.uncolored st.coloring ∧
    G.colorCount res.1.coloring α ≤ G.colorCount st.coloring α ∧
    G.colorCount res.1.coloring β ≤ G.colorCount st.coloring β ∧
    st.primed.card ≤ res.1.primed.card ∧
    (st.primed.card ≤ k → res.1.primed.card ≤ k) ∧
    st.ufans.card - 3 * (res.1.primed.card - st.primed.card) ≤ res.1.ufans.card ∧
    res.1.ufans.card ≤ st.ufans.card ∧
    res.2.2 ≤ res.2.1 * (396 * (G.edges.card / lam0)) :=
  primeUFansRunK_spec hm hlam hinv hval

theorem primeInv_init [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlc : G.IsTwoLeastCommon (Δ + 1) χ α β) :
    G.PrimeInv Δ α β ⟨χ, U, ∅⟩ :=
  primeInvK_init hχ hU hlc

/-- Validity of a sequence of sampled u-fans for Algorithm 7 (`primeUFans`) at palette `Δ + 1`. -/
abbrev PrimeUFansValidChoices [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ α β : ℕ) (χ : E → Option ℕ) (U : Finset (UFan V E)) (choices : List (UFan V E)) : Prop :=
  G.PrimeUFansValidChoicesK Δ (Δ + 1) α β χ U choices

theorem primeUFans_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlam : 1 ≤ U.card)
    (hlc : G.IsTwoLeastCommon (Δ + 1) χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoices Δ α β χ U choices) :
    let res := G.primeUFans Δ α β χ U choices
    G.PrimeInv Δ α β res.1 ∧
    G.uncolored res.1.coloring = G.uncolored χ ∧
    G.colorCount res.1.coloring α ≤ G.colorCount χ α ∧
    G.colorCount res.1.coloring β ≤ G.colorCount χ β ∧
    res.1.primed.card ≤ primeTarget Δ U.card ∧
    U.card - 3 * res.1.primed.card ≤ res.1.ufans.card ∧
    res.1.ufans.card ≤ U.card ∧
    res.2.2 ≤ res.2.1 * (396 * (G.edges.card / U.card)) :=
  primeUFansK_spec hχ hU hlam hlc hval

/-- **Claim 8.1** (Section 8.1, `cl:small colors`, palette `Δ + 1`):
Specialization of `claim_8_1_kappa` to `κ = Δ + 1`. -/
theorem claim_8_1 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlam : 1 ≤ U.card) (hlc : G.IsTwoLeastCommon (Δ + 1) χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoices Δ α β χ U choices) :
    let st' := (G.primeUFans Δ α β χ U choices).1
    (Δ + 1) * (G.colorCount st'.coloring α + G.colorCount st'.coloring β) ≤ 2 * G.edges.card :=
  claim_8_1_kappa hχ hU hlam hlc hval

/-- **Claim 8.2** (Section 8.1, `cl:big U`, palette `Δ + 1`):
Specialization of `claim_8_2_kappa` to `κ = Δ + 1`.

Departure from the paper: Claim 8.2 (`color-ufans.tex:85-93`) states `|U'| ≥ (1 - 1 / (2 * Δ)) * λ`
without the hypothesis `λ ≥ 48 * Δ`, which fails at termination when `λ < 48 * Δ`. Adding
`48 * Δ ≤ U.card` restores the paper's exact statement and proof (while `claim_8_2_while` holds
before termination for every `1 ≤ U.card`). See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8". -/
theorem claim_8_2 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ α β : ℕ}
    (hΔ : 1 ≤ Δ) {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (h48 : 48 * Δ ≤ U.card) (hlc : G.IsTwoLeastCommon (Δ + 1) χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoices Δ α β χ U choices) :
    let st' := (G.primeUFans Δ α β χ U choices).1
    U.card - 3 * primeTarget Δ U.card ≤ st'.ufans.card ∧
    (2 * Δ - 1) * U.card ≤ 2 * Δ * st'.ufans.card ∧
    U.card ≤ 2 * st'.ufans.card :=
  claim_8_2_kappa hΔ hχ hU h48 hlc hval

/-- During the `while` loop of `Prime-U-Fans` at palette size `Δ + 1` (specialization of
`claim_8_2_while_kappa`). -/
theorem claim_8_2_while [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ α β : ℕ}
    (hΔ : 1 ≤ Δ) {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlam : 1 ≤ U.card) (hlc : G.IsTwoLeastCommon (Δ + 1) χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoices Δ α β χ U choices)
    (hlt : (G.primeUFans Δ α β χ U choices).1.primed.card < primeTarget Δ U.card) :
    let st' := (G.primeUFans Δ α β χ U choices).1
    (2 * Δ - 1) * U.card ≤ 2 * Δ * st'.ufans.card ∧
    U.card ≤ 2 * st'.ufans.card :=
  claim_8_2_while_kappa hΔ hχ hU hlam hlc hval hlt

/-- **Lemma 8.3** (Section 8.1, `lem:bipartite:0`, palette `Δ + 1`):
Specialization of `lemma_8_3_kappa` to `κ = Δ + 1`. -/
theorem lemma_8_3 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ α β : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (Δ + 1) χ) (hU : G.IsSeparableUFans (Δ + 1) χ U)
    (hlam : 1 ≤ U.card) (hlc : G.IsTwoLeastCommon (Δ + 1) χ α β)
    {choices : List (UFan V E)} (hval : G.PrimeUFansValidChoices Δ α β χ U choices) :
    let st' := (G.primeUFans Δ α β χ U choices).1
    IsPrimedDisjoint α β st'.ufans st'.primed :=
  lemma_8_3_kappa hχ hU hlam hlc hval

end EdgeGraph

end Vizing
