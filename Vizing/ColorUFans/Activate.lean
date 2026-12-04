module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.ActivateStep

/-!
# Algorithm 8 (`Activate-U-Fans`), Lemmas 8.9, 8.10 and Claim 8.11 (Section 8.2 & Appendix A)

This file defines the full loop `activateUFansK` of Algorithm 8 (`Activate-U-Fans`,
`color-ufans.tex:185-232`, Appendix A Lemma A.8) of S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3),
for any loopless multigraph and arbitrary palette `[κ]`, together with the `κ = Δ + 1`
simple-graph specializations:

* **`lemma_8_9_kappa`** / **`lemma_8_9`** (Lemma 8.9, modified constant): `Activate-U-Fans`
  extends `χ` to at least `⌈μ / 3⌉` newly colored edges (`μ ≤ 3 * newlyColored`, and `ExtendsTo`).
* **`lemma_8_10_exact_kappa`** / **`lemma_8_10_exact`** (`≤ 2 * (m_α + m_β) + 14 * μ`) and
  **`lemma_8_10_kappa`** / **`lemma_8_10`** (Lemma 8.10: `≤ 20 * (m / Δ)` under Claim 8.1 with
  `Δ ≤ κ`, `1 ≤ Δ ≤ m`, `μ ≤ m / Δ`).
* **`claim_8_11_kappa`** / **`claim_8_11`** (Claim 8.11): `|U|` decreases by at most `2 * μ`
  throughout `Activate-U-Fans`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### General palette `[κ]` model and analysis of Algorithm 8 (`Activate-U-Fans`) -/

/-- **Algorithm 8 (`Activate-U-Fans`, Section 8.2; Appendix A Lemma A.8)** for an arbitrary palette
`[κ]`: repeatedly picks a u-fan `f ∈ Φ` (via any selector `pickFan` satisfying
`Φ.Nonempty → pickFan Φ ∈ Φ`) and runs `activateUFansStepK` until `Φ = ∅`.
Returns `(finalState, newlyColoredEdges, totalSteps)`. -/
noncomputable def activateUFansK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) (st : PrimeState V E) :
    PrimeState V E × Finset E × ℕ :=
  if hne : st.primed.Nonempty then
    let f := pickFan st.primed hne
    let r := G.activateUFansStepK κ st f
    have hlt : r.1.primed.card < st.primed.card := by
      have hfΦ : f ∈ st.primed := hpick st.primed hne
      have hsub : r.1.primed ⊆ st.primed.erase f := by
        intro g hg
        simp only [r, activateUFansStepK, Finset.mem_filter] at hg
        exact Finset.mem_erase.mpr ⟨hg.2.1, hg.1⟩
      calc r.1.primed.card ≤ (st.primed.erase f).card := Finset.card_le_card hsub
        _ = st.primed.card - 1 := Finset.card_erase_of_mem hfΦ
        _ < st.primed.card := Nat.sub_lt (Finset.card_pos.mpr hne) Nat.zero_lt_one
    let r' := G.activateUFansK κ pickFan hpick r.1
    (r'.1, insert r.2.1 r'.2.1, r.2.2 + r'.2.2)
  else
    (st, ∅, 0)
termination_by st.primed.card

/-- General inductive specification of `activateUFansK` starting from any dead edge set `D`. -/
theorem activateUFansK_spec_aux [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed)
    {D : Finset E} (hD : G.IsDeadABEdges st.coloring α β st.primed D) :
    let r := G.activateUFansK κ pickFan hpick st
    G.ExtendsTo κ st.coloring r.1.coloring r.2.1 ∧
    r.2.1 ⊆ G.uncolored st.coloring ∧
    G.IsSeparableUFans κ r.1.coloring r.1.ufans ∧
    r.1.primed = ∅ ∧
    st.primed.card ≤ 3 * r.2.1.card ∧
    r.2.1.card ≤ st.primed.card ∧
    st.ufans.card - 2 * st.primed.card ≤ r.1.ufans.card ∧
    r.1.ufans.card + r.2.1.card ≤ st.ufans.card ∧
    G.colorCount r.1.coloring α + G.colorCount r.1.coloring β =
      G.colorCount st.coloring α + G.colorCount st.coloring β + r.2.1.card ∧
    ∃ D' : Finset E, G.IsDeadABEdges r.1.coloring α β ∅ D' ∧
      D.card ≤ D'.card ∧ r.2.2 ≤ 2 * (D'.card - D.card) + 12 * r.2.1.card := by
  unfold activateUFansK
  by_cases hne : st.primed.Nonempty
  · simp only [hne, ↓reduceDIte]
    let f := pickFan st.primed hne
    have hfΦ : f ∈ st.primed := hpick st.primed hne
    have hstep := activateUFansStepK_spec hχ hU hΦ hD hfΦ
    obtain ⟨hext1, heuncol1, hU1, hΦ1, hUdrop1, hUle1, hΦdrop1, hΦlt1, hcnt1, D1, hD1, hDlt1, hst1⟩ :=
      hstep
    set r1 := G.activateUFansStepK κ st f
    have hih := activateUFansK_spec_aux pickFan hpick hext1.1 hU1 hΦ1 hD1
    set r' := G.activateUFansK κ pickFan hpick r1.1
    obtain ⟨hext2, hesub2, hU2, hΦ2, hcard_lo2, hcard_hi2, hUdrop2, hUle2, hcnt2, D2, hD2, hDle2, hst2⟩ :=
      hih
    have hnot_mem : r1.2.1 ∉ r'.2.1 := by
      intro hmem
      have huncol_r1 := mem_uncolored.mp (hesub2 hmem)
      exact hext1.2.1 r1.2.1 (Finset.mem_singleton_self _) huncol_r1.2
    have hcard_ins : (insert r1.2.1 r'.2.1).card = r'.2.1.card + 1 :=
      Finset.card_insert_of_notMem hnot_mem
    have hext_all : G.ExtendsTo κ st.coloring r'.1.coloring (insert r1.2.1 r'.2.1) := by
      rw [← Finset.singleton_union]
      exact hext1.trans (Finset.singleton_subset_iff.mpr (mem_uncolored.mp heuncol1).1) hext2
    have hsub_all : insert r1.2.1 r'.2.1 ⊆ G.uncolored st.coloring := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact heuncol1
      · have h1 := hext1.uncolored_subset (hesub2 he')
        exact (Finset.mem_sdiff.mp h1).1
    have hU_lt1 : r1.1.ufans.card + 1 ≤ st.ufans.card := by
      have hfU : f ∈ st.ufans := hΦ.1 hfΦ
      have hsub : r1.1.ufans ⊆ st.ufans.erase f := by
        intro g hg
        simp only [r1, activateUFansStepK, Finset.mem_filter] at hg
        exact Finset.mem_erase.mpr ⟨hg.2.1, hg.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hfU] at hle
      have hpos : 0 < st.ufans.card := Finset.card_pos.mpr ⟨f, hfU⟩
      omega
    refine ⟨hext_all, hsub_all, hU2, hΦ2, ?_, ?_, ?_, ?_, ?_, D2, hD2, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · simp only [hne, ↓reduceDIte]
    have hemp : st.primed = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hD' : G.IsDeadABEdges st.coloring α β ∅ D := hemp ▸ hD
    exact ⟨⟨hχ, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
      Finset.empty_subset _, hU, hemp, by simp [hemp], by simp, by simp, by simp, by simp,
      D, hD', le_rfl, by simp⟩
termination_by st.primed.card

/-- **Lemma 8.9 (Modified constant, general palette `[κ]`)** (Section 8.2, `lem:activation number`;
Appendix A, Lemma A.8):
`Activate-U-Fans` extends `χ` to a set `C` of previously uncolored edges with
`μ ≤ 3 * C.card` (i.e. at least `⌈μ / 3⌉` newly colored edges, where `μ = |Φ|`), while preserving
`IsPartialColoring` and `IsSeparableUFans`.

Departure from the paper: Lemma 8.9 (`color-ufans.tex:204-210`) states `μ / 2` for the unfixed
Algorithm 8, which fails Lemma 8.10's `O(m / Δ)` bound due to path merging. Under the
merge-blocking repair of Algorithm 8 (`activateUFansStepK`), up to `3` u-fans leave `Φ` per
iteration instead of `2`, so Lemma 8.9 gives `⌈μ / 3⌉` newly colored edges instead of the paper's
`μ / 2`, while restoring `O(m / Δ)` runtime (Lemma 8.10) and preserving Claim 8.11. See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_8_9_kappa [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    let r := G.activateUFansK κ pickFan hpick st
    G.ExtendsTo κ st.coloring r.1.coloring r.2.1 ∧
    r.2.1 ⊆ G.uncolored st.coloring ∧
    st.primed.card ≤ 3 * r.2.1.card ∧
    (G.uncolored r.1.coloring).card + r.2.1.card ≤ (G.uncolored st.coloring).card := by
  have hD0 : G.IsDeadABEdges st.coloring α β st.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hspec := activateUFansK_spec_aux pickFan hpick hχ hU hΦ hD0
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.2.2.1, ?_⟩
  have hsub := hspec.1.uncolored_subset
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_eq_card hspec.2.1
  omega

/-- **Lemma 8.10 (exact count form, general palette `[κ]`)** (Section 8.2, `lem:actUfanTime`;
Appendix A, Lemma A.8):
`Activate-U-Fans` runs in at most `2 * (m_α + m_β) + 14 * |Φ|` steps deterministically (valid even
on sparse recursive subgraphs where `Δ > m`).

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-223`) as written fails Lemma 8.10's
`O(m / Δ)` bound (`Ω(μ²)` runtime) because coloring `(u, chosen) ← α'` merges `P_u` and `P_chosen`,
contradicting `color-ufans.tex:219-220`. This theorem proves the exact step bound for the
merge-blocking repair in `activateUFansStepK`, which removes any u-fan in `Φ` containing the far
endpoint of `P_u` from `Φ` (weakening Lemma 8.9 from `μ / 2` to `⌈μ / 3⌉`). See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_8_10_exact_kappa [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    (G.activateUFansK κ pickFan hpick st).2.2 ≤
      2 * (G.colorCount st.coloring α + G.colorCount st.coloring β) + 14 * st.primed.card := by
  have hD0 : G.IsDeadABEdges st.coloring α β st.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hspec := activateUFansK_spec_aux pickFan hpick hχ hU hΦ hD0
  obtain ⟨_, _, _, _, _, hC_le, _, _, hcnt, D', hD', _, hsteps⟩ := hspec
  have hD'_le : D'.card ≤
      G.colorCount (G.activateUFansK κ pickFan hpick st).1.coloring α +
      G.colorCount (G.activateUFansK κ pickFan hpick st).1.coloring β := by
    have hsub : D' ⊆
        G.colorClass (G.activateUFansK κ pickFan hpick st).1.coloring α ∪
        G.colorClass (G.activateUFansK κ pickFan hpick st).1.coloring β := by
      intro e he
      have hab := hD'.1 e he
      rw [Finset.mem_union, mem_colorClass, mem_colorClass]
      rcases hab.2 with ha | hb
      · exact Or.inl ⟨hab.1, ha⟩
      · exact Or.inr ⟨hab.1, hb⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  simp only [Finset.card_empty, Nat.sub_zero] at hsteps
  omega

/-- **Lemma 8.10 (`O(m / Δ)` form, general palette `[κ]`)** (`color-ufans.tex:212-214`; Appendix A,
Lemma A.8): when `Δ ≤ κ`, `κ * (m_α + m_β) ≤ 2 * m` (Claim 8.1), `1 ≤ Δ ≤ m`, and `|Φ| ≤ m / Δ`,
`Activate-U-Fans` runs in at most `20 * (m / Δ)` steps deterministically.

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-223`) as written fails Lemma 8.10's
`O(m / Δ)` bound (`Ω(μ²)` runtime) because coloring `(u, chosen) ← α'` merges `P_u` and `P_chosen`,
contradicting `color-ufans.tex:219-220`. This theorem proves the `O(m / Δ)` bound for the
merge-blocking repair in `activateUFansStepK`, which removes any u-fan in `Φ` containing the far
endpoint of `P_u` from `Φ` (weakening Lemma 8.9 from `μ / 2` to `⌈μ / 3⌉`). See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_8_10_kappa [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ α β : ℕ} (hΔ : 1 ≤ Δ) (hΔκ : Δ ≤ κ) (hΔm : Δ ≤ G.edges.card)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed)
    (hsmall : κ * (G.colorCount st.coloring α + G.colorCount st.coloring β) ≤ 2 * G.edges.card)
    (hμ : st.primed.card ≤ G.edges.card / Δ) :
    (G.activateUFansK κ pickFan hpick st).2.2 ≤ 20 * (G.edges.card / Δ) := by
  have hexact := lemma_8_10_exact_kappa pickFan hpick hχ hU hΦ
  have hq1 : 1 ≤ G.edges.card / Δ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_ab : G.colorCount st.coloring α + G.colorCount st.coloring β ≤ 2 * (G.edges.card / Δ) + 1 := by
    have hmul : Δ * (G.colorCount st.coloring α + G.colorCount st.coloring β) ≤ 2 * G.edges.card :=
      le_trans (Nat.mul_le_mul_right _ hΔκ) hsmall
    have hdiv := Nat.div_add_mod G.edges.card Δ
    have hmod : G.edges.card % Δ < Δ := Nat.mod_lt _ (by omega)
    have hlt : Δ * (G.colorCount st.coloring α + G.colorCount st.coloring β) <
        Δ * (2 * (G.edges.card / Δ) + 2) := by
      have h1 : 2 * G.edges.card = 2 * (Δ * (G.edges.card / Δ)) + 2 * (G.edges.card % Δ) := by
        rw [← Nat.mul_add, hdiv]
      have h2 : Δ * (2 * (G.edges.card / Δ) + 2) = 2 * (Δ * (G.edges.card / Δ)) + 2 * Δ := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm Δ 2]
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  omega

/-- **Claim 8.11 (general palette `[κ]`)** (Section 8.2, `cl:big U 2`; Appendix A, Lemma A.8):
Throughout the run of `Activate-U-Fans` on `Φ`, `|U|` decreases by at most `2 * |Φ|` (and `U`
remains separable). -/
theorem claim_8_11_kappa [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    let st' := (G.activateUFansK κ pickFan hpick st).1
    G.IsSeparableUFans κ st'.coloring st'.ufans ∧
    st.ufans.card - 2 * st.primed.card ≤ st'.ufans.card ∧
    st'.ufans.card ≤ st.ufans.card := by
  have hD0 : G.IsDeadABEdges st.coloring α β st.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hspec := activateUFansK_spec_aux pickFan hpick hχ hU hΦ hD0
  exact ⟨hspec.2.2.1, hspec.2.2.2.2.2.2.1, by have := hspec.2.2.2.2.2.2.2.1; omega⟩

/-- Each edge newly colored by `Activate-U-Fans` removes its activated u-fan from `U`, so
`|U'| + |newlyColored| ≤ |U|`. -/
theorem activateUFansK_card_ufans_add_colored_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    let r := G.activateUFansK κ pickFan hpick st
    r.1.ufans.card + r.2.1.card ≤ st.ufans.card := by
  have hD0 : G.IsDeadABEdges st.coloring α β st.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  exact (activateUFansK_spec_aux pickFan hpick hχ hU hΦ hD0).2.2.2.2.2.2.2.1

/-! ### Simple-graph (`κ = Δ + 1`) specializations -/

/-- **Algorithm 8 (`Activate-U-Fans`, Section 8.2)** at palette size `Δ + 1` (specialization of
`activateUFansK`). -/
noncomputable def activateUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) (st : PrimeState V E) :
    PrimeState V E × Finset E × ℕ :=
  G.activateUFansK (Δ + 1) pickFan hpick st

theorem activateUFans_spec_aux [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed)
    {D : Finset E} (hD : G.IsDeadABEdges st.coloring α β st.primed D) :
    let r := G.activateUFans Δ pickFan hpick st
    G.ExtendsTo (Δ + 1) st.coloring r.1.coloring r.2.1 ∧
    r.2.1 ⊆ G.uncolored st.coloring ∧
    G.IsSeparableUFans (Δ + 1) r.1.coloring r.1.ufans ∧
    r.1.primed = ∅ ∧
    st.primed.card ≤ 3 * r.2.1.card ∧
    r.2.1.card ≤ st.primed.card ∧
    st.ufans.card - 2 * st.primed.card ≤ r.1.ufans.card ∧
    r.1.ufans.card + r.2.1.card ≤ st.ufans.card ∧
    G.colorCount r.1.coloring α + G.colorCount r.1.coloring β =
      G.colorCount st.coloring α + G.colorCount st.coloring β + r.2.1.card ∧
    ∃ D' : Finset E, G.IsDeadABEdges r.1.coloring α β ∅ D' ∧
      D.card ≤ D'.card ∧ r.2.2 ≤ 2 * (D'.card - D.card) + 12 * r.2.1.card :=
  activateUFansK_spec_aux pickFan hpick hχ hU hΦ hD

/-- **Lemma 8.9 (Modified constant, palette `Δ + 1`)**: specialization of `lemma_8_9_kappa`.

Departure from the paper: Lemma 8.9 (`color-ufans.tex:204-210`) states `μ / 2` newly colored edges
for the unfixed Algorithm 8, which fails Lemma 8.10's `O(m / Δ)` bound due to path merging. Under
the merge-blocking repair of Algorithm 8 (`activateUFansStep`), up to `3` u-fans leave `Φ` per
iteration instead of `2`, giving `⌈μ / 3⌉` newly colored edges instead of the paper's `μ / 2`. See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_8_9 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    let r := G.activateUFans Δ pickFan hpick st
    G.ExtendsTo (Δ + 1) st.coloring r.1.coloring r.2.1 ∧
    r.2.1 ⊆ G.uncolored st.coloring ∧
    st.primed.card ≤ 3 * r.2.1.card ∧
    (G.uncolored r.1.coloring).card + r.2.1.card ≤ (G.uncolored st.coloring).card :=
  lemma_8_9_kappa pickFan hpick hχ hU hΦ

/-- **Lemma 8.10 (exact count form, palette `Δ + 1`)**: specialization of `lemma_8_10_exact_kappa`.

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-223`) as written fails Lemma 8.10's
`O(m / Δ)` bound (`Ω(μ²)` runtime) because coloring `(u, chosen) ← α'` merges `P_u` and `P_chosen`,
contradicting `color-ufans.tex:219-220`. This theorem proves the exact step bound for the
merge-blocking repair in `activateUFansStep`, which removes any u-fan in `Φ` containing the far
endpoint of `P_u` from `Φ` (weakening Lemma 8.9 from `μ / 2` to `⌈μ / 3⌉`). See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_8_10_exact [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    (G.activateUFans Δ pickFan hpick st).2.2 ≤
      2 * (G.colorCount st.coloring α + G.colorCount st.coloring β) + 14 * st.primed.card :=
  lemma_8_10_exact_kappa pickFan hpick hχ hU hΦ

/-- **Lemma 8.10 (`O(m / Δ)` form, palette `Δ + 1`)**: specialization of `lemma_8_10_kappa`.

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-223`) as written fails Lemma 8.10's
`O(m / Δ)` bound (`Ω(μ²)` runtime) because coloring `(u, chosen) ← α'` merges `P_u` and `P_chosen`,
contradicting `color-ufans.tex:219-220`. This theorem proves the `O(m / Δ)` bound for the
merge-blocking repair in `activateUFansStep`, which removes any u-fan in `Φ` containing the far
endpoint of `P_u` from `Φ` (weakening Lemma 8.9 from `μ / 2` to `⌈μ / 3⌉`). See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_8_10 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ G.edges.card)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed)
    (hsmall : (Δ + 1) * (G.colorCount st.coloring α + G.colorCount st.coloring β) ≤ 2 * G.edges.card)
    (hμ : st.primed.card ≤ G.edges.card / Δ) :
    (G.activateUFans Δ pickFan hpick st).2.2 ≤ 20 * (G.edges.card / Δ) :=
  lemma_8_10_kappa hΔ (Nat.le_succ Δ) hΔm pickFan hpick hχ hU hΦ hsmall hμ

/-- **Claim 8.11 (palette `Δ + 1`)**: specialization of `claim_8_11_kappa`. -/
theorem claim_8_11 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    let st' := (G.activateUFans Δ pickFan hpick st).1
    G.IsSeparableUFans (Δ + 1) st'.coloring st'.ufans ∧
    st.ufans.card - 2 * st.primed.card ≤ st'.ufans.card ∧
    st'.ufans.card ≤ st.ufans.card :=
  claim_8_11_kappa pickFan hpick hχ hU hΦ

theorem activateUFans_card_ufans_add_colored_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed) :
    let r := G.activateUFans Δ pickFan hpick st
    r.1.ufans.card + r.2.1.card ≤ st.ufans.card :=
  activateUFansK_card_ufans_add_colored_le pickFan hpick hχ hU hΦ

end EdgeGraph

end Vizing
