module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lemma 8.5: bad-`Φ` counting and `≥ 1/4` success fraction for `Prime-U-Fans`

This file proves the `Φ`-disjointness failure bounds and Lemma 8.5 (`color-ufans.tex:118-159`,
Appendix A Lemma A.8) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and
T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* **`card_prime_bad_phi_le_multi`**: for any loopless multigraph `G` with `G.maxDeg ≤ Δ` and any
  palette size `κ ≤ 2 * Δ` (in particular `κ = Δ + μ` with `μ ≤ Δ`), at most `9 * Δ * |Φ|` u-fans
  in `U` fail the `Φ`-disjointness check (Line 53 of Algorithm 7).
* **`card_prime_bad_phi_le`**: for palette size `κ = Δ + 1`, at most `12 * Δ * |Φ|` u-fans in `U`
  fail the `Φ`-disjointness check (without requiring `G.maxDeg ≤ Δ`).
* **`lemma_8_5_of_bad_phi`**, **`lemma_8_5_multi`**, and **`lemma_8_5`**: at least a quarter of
  the u-fans in `U` succeed (`|U| ≤ 4 * |good|`) whenever `lam0 ≤ 2 * |U|` and
  `48 * Δ * |Φ| ≤ lam0`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Shared cover of `badPhi` by `badDirect ∪ badFar`. -/
private theorem badPhi_subset_direct_union_far [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ α β : ℕ) (st : PrimeState V E) :
    (st.ufans.filter fun f =>
      ¬ Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)) ⊆
    (st.ufans.filter fun f => ∃ z ∈ ufanVertices st.primed, z ∈ f.vertices) ∪
    (st.ufans.filter fun f =>
      ∃ i : Fin 3, G.primeSlotEnd κ st.coloring α β f i ∈ ufanVertices st.primed ∧
        G.primeSlotEnd κ st.coloring α β f i ≠ ufanVertex f i) := by
  intro f hf
  rw [Finset.mem_filter, Finset.not_disjoint_iff] at hf
  obtain ⟨hfU, z, hzt, hzΦ⟩ := hf
  rw [Finset.mem_union]
  simp only [primeTouchedVertices, Finset.mem_insert, Finset.mem_singleton] at hzt
  rcases hzt with rfl | rfl | rfl | h0 | h1 | h2
  · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, f.center, hzΦ, by simp [UFan.vertices]⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, f.leaf₁, hzΦ, by simp [UFan.vertices]⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, f.leaf₂, hzΦ, by simp [UFan.vertices]⟩)
  · by_cases heq : z = f.center
    · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, z, hzΦ, by rw [heq]; simp [UFan.vertices]⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hfU, ⟨0, by omega⟩, h0 ▸ hzΦ, h0 ▸ heq⟩)
  · by_cases heq : z = f.leaf₁
    · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, z, hzΦ, by rw [heq]; simp [UFan.vertices]⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hfU, ⟨1, by omega⟩, h1 ▸ hzΦ, h1 ▸ heq⟩)
  · by_cases heq : z = f.leaf₂
    · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, z, hzΦ, by rw [heq]; simp [UFan.vertices]⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hfU, ⟨2, by omega⟩, h2 ▸ hzΦ, h2 ▸ heq⟩)

/-- Helper: at an endpoint `z` of a non-empty maximal `{c, c'}`-alternating path, exactly one of
`c, c'` is missing at `z` (`c ∈ miss z ↔ c' ∉ miss z`). -/
private theorem IsMaxAltPathFrom.end_miss_iff_not_miss [DecidableEq V] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {c c' : ℕ} {x z : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ c c' x z P) (hne : P ≠ []) :
    c ∈ G.miss κ χ z ↔ c' ∉ G.miss κ χ z := by
  have hor : c ∈ G.miss κ χ z ∨ c' ∈ G.miss κ χ z := (hP.2.2 hne).2
  have hnotboth : ¬ (c ∈ G.miss κ χ z ∧ c' ∈ G.miss κ χ z) := by
    rintro ⟨hc, hc'⟩
    have hrev := hP.reverse
    have hrev_ne : P.reverse ≠ [] := by simp [hne]
    obtain ⟨vs, hw, hh, _, _⟩ := hrev.1.1
    have hpos : 0 < P.reverse.length := List.length_pos_iff.mpr hrev_ne
    have hz0 : vs[0]'(by rw [hw.1]; omega) = z := by
      cases vs with
      | nil => simp at hh
      | cons a t => simpa using hh
    have he0 := hw.2 0 hpos
    have hz_e0 : z ∈ G.ends P.reverse[0] := by rw [he0.2, hz0]; exact Sym2.mem_mk_left _ _
    rcases hrev.1.2 with ha | hb
    · exact (mem_miss.mp hc).2 _ he0.1 hz_e0 (by simpa using ha 0 hpos)
    · exact (mem_miss.mp hc').2 _ he0.1 hz_e0 (by simpa using hb 0 hpos)
  tauto

/-- **Multigraph bad-`Φ` bound** (Section 8.1 / Appendix A, Lemma A.8, Subcases A and B):
For any loopless multigraph `G` with `G.maxDeg ≤ Δ` and any palette size `κ ≤ 2 * Δ` (in
particular `κ = Δ + μ` with `μ ≤ Δ`), at most `9 * Δ * |Φ| ≤ 12 * Δ * |Φ|` u-fans in `U` fail the
`Φ`-disjointness check (Line 53 of Algorithm 7).

Why the simple-graph proof in `card_prime_bad_phi_le` does not carry over directly to `κ = Δ + μ`:
bounding `badDirect` by the palette size `κ` and `badFar` by `2 * (κ - 2)` would give up to
`6 * Δ` u-fans per vertex of `Φ` (`18 * Δ * |Φ|` total), exceeding `12 * Δ * |Φ|`. Instead:
* **Subcase A (`badDirect`):** each `f ∈ U` touching `z ∈ V(Φ)` owns an edge in `G.incident z`, and
  distinct u-fans in `U` are edge-disjoint, giving at most `deg(z) ≤ Δ` u-fans per `z ∈ V(Φ)`.
* **Subcase B (`badFar`):** every `z ∈ V(Φ)` belongs to an `{α, β}`-primed u-fan in `Φ`, so at
  least one of `α, β` lies in `miss_χ(z)`. For any non-empty maximal `{c, c'}`-path ending at `z`,
  `c ∈ miss_χ(z) ↔ c' ∉ miss_χ(z)`. If both `α, β ∈ miss_χ(z)`, then `c'` must be a color used at
  `z`, giving at most `2 * deg(z) ≤ 2 * Δ` pairs `(c, c')`. If exactly one of `α, β` lies in
  `miss_χ(z)`, then each `c' ∈ [κ] \ {α, β}` uniquely determines `c ∈ {α, β}`, giving at most
  `κ - 2 ≤ 2 * Δ` pairs `(c, c')`.
Combining both gives at most `3 * Δ` u-fans per `z ∈ V(Φ)`, i.e. `9 * Δ * |Φ| ≤ 12 * Δ * |Φ|`. -/
theorem card_prime_bad_phi_le_multi [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ α β : ℕ}
    (hdeg : G.maxDeg ≤ Δ) (hκ2Δ : κ ≤ 2 * Δ)
    {st : PrimeState V E} (hinv : G.PrimeInvK κ α β st) :
    (st.ufans.filter fun f =>
      ¬ Disjoint (G.primeTouchedVertices κ st.coloring α β f)
        (ufanVertices st.primed)).card ≤ 9 * Δ * st.primed.card := by
  classical
  obtain ⟨hα, hβ, hαβ, hχ, hU, hΦ, _⟩ := hinv
  let badPhi := st.ufans.filter fun f =>
    ¬ Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)
  let badDirect := st.ufans.filter fun f => ∃ z ∈ ufanVertices st.primed, z ∈ f.vertices
  let badFar := st.ufans.filter fun f =>
    ∃ i : Fin 3, G.primeSlotEnd κ st.coloring α β f i ∈ ufanVertices st.primed ∧
      G.primeSlotEnd κ st.coloring α β f i ≠ ufanVertex f i
  have hsub := badPhi_subset_direct_union_far G κ α β st
  -- Subcase A (`badDirect`): inject into `(ufanVertices st.primed).biUnion G.incident` via an edge of `f`.
  let incPhi : Finset E := (ufanVertices st.primed).biUnion G.incident
  have hdirect_le : badDirect.card ≤ (ufanVertices st.primed).card * Δ := by
    have hinc_card : incPhi.card ≤ (ufanVertices st.primed).card * Δ := by
      calc incPhi.card
          ≤ ∑ z ∈ ufanVertices st.primed, (G.incident z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ ufanVertices st.primed, Δ :=
            Finset.sum_le_sum fun z _ => le_trans (G.deg_le_maxDeg z) hdeg
        _ = (ufanVertices st.primed).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    have hex : ∀ f ∈ badDirect, ∃ e ∈ incPhi, e ∈ f.edges := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfU, z, hzΦ, hzf⟩ := hf
      have hfv := hU.isUFan hfU
      simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hzf
      rcases hzf with rfl | rfl | rfl
      · exact ⟨f.edge₁, Finset.mem_biUnion.mpr ⟨f.center, hzΦ,
          mem_incident.mpr ⟨hfv.2.2.2.2.1, by rw [hfv.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _⟩⟩,
          by simp [UFan.edges]⟩
      · exact ⟨f.edge₁, Finset.mem_biUnion.mpr ⟨f.leaf₁, hzΦ,
          mem_incident.mpr ⟨hfv.2.2.2.2.1, by rw [hfv.2.2.2.2.2.1]; exact Sym2.mem_mk_right _ _⟩⟩,
          by simp [UFan.edges]⟩
      · exact ⟨f.edge₂, Finset.mem_biUnion.mpr ⟨f.leaf₂, hzΦ,
          mem_incident.mpr ⟨hfv.2.2.2.2.2.2.2.1,
            by rw [hfv.2.2.2.2.2.2.2.2.1]; exact Sym2.mem_mk_right _ _⟩⟩,
          by simp [UFan.edges]⟩
    let pick (f : UFan V E) : E := if hf : f ∈ badDirect then (hex f hf).choose else f.edge₁
    have hinj : badDirect.card ≤ incPhi.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro f hf
        simp only [Finset.mem_coe] at hf ⊢
        simp only [pick, hf, ↓reduceDIte]
        exact (hex f hf).choose_spec.1
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_coe] at hf₁ hf₂
        simp only [pick, hf₁, hf₂, ↓reduceDIte] at heq
        have he₁ := (hex f₁ hf₁).choose_spec.2
        have he₂ := (hex f₂ hf₂).choose_spec.2
        rw [← heq] at he₂
        by_contra hne
        exact Finset.disjoint_left.mp
          (hU.disjoint_edges (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hne) he₁ he₂
    exact le_trans hinj hinc_card
  -- Subcase B (`badFar`): for each `z ∈ V(Φ)`, bound valid `(c, c')` pairs by `2 * Δ`.
  let restCols := ((Finset.Icc 1 κ).erase α).erase β
  let validAt (z : V) : Finset (ℕ × ℕ) :=
    (({α, β} : Finset ℕ) ×ˢ restCols).filter fun p =>
      (p.1 ∈ G.miss κ st.coloring z ↔ p.2 ∉ G.miss κ st.coloring z)
  have hvalidAt_le : ∀ z ∈ ufanVertices st.primed, (validAt z).card ≤ 2 * Δ := by
    intro z hzΦ
    obtain ⟨g, hgΦ, hzg⟩ := mem_ufanVertices.mp hzΦ
    have hgv := hU.isUFan (hΦ.1 hgΦ)
    have hgpr := hΦ.2.1 g hgΦ
    have hz_miss_ab : α ∈ G.miss κ st.coloring z ∨ β ∈ G.miss κ st.coloring z := by
      simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hzg
      rcases hzg with rfl | rfl | rfl
      · have hm := hgv.2.2.2.2.2.2.2.2.2.2.1
        rcases hgpr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl (h1 ▸ hm); exact Or.inr (h1 ▸ hm)]
      · have hm := hgv.2.2.2.2.2.2.2.2.2.2.2.1
        rcases hgpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 ▸ hm); exact Or.inl (h2 ▸ hm)]
      · have hm := hgv.2.2.2.2.2.2.2.2.2.2.2.2
        rcases hgpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 ▸ hm); exact Or.inl (h2 ▸ hm)]
    by_cases hboth : α ∈ G.miss κ st.coloring z ∧ β ∈ G.miss κ st.coloring z
    · -- Both `α, β ∈ miss(z)`: every `(c, c') ∈ validAt z` has `c' ∉ miss(z)`, i.e. used on an edge at `z`.
      let usedC := restCols.filter fun c' => c' ∉ G.miss κ st.coloring z
      have hsub_v : validAt z ⊆ ({α, β} : Finset ℕ) ×ˢ usedC := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        refine Finset.mem_product.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨hp.1.2, ?_⟩⟩
        have hc_miss : p.1 ∈ G.miss κ st.coloring z := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp.1.1 with h | h <;> rw [h] <;> [exact hboth.1; exact hboth.2]
        exact hp.2.mp hc_miss
      have hex_e : ∀ c' ∈ usedC, ∃ e ∈ G.incident z, st.coloring e = some c' := by
        intro c' hc'
        rw [Finset.mem_filter] at hc'
        have hc'_Icc : c' ∈ Finset.Icc 1 κ :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc'.1)
        obtain ⟨e, heG, hze, hce⟩ := exists_edge_of_not_mem_miss hc'_Icc hc'.2
        exact ⟨e, mem_incident.mpr ⟨heG, hze⟩, hce⟩
      have hused_le : usedC.card ≤ (G.incident z).card := by
        by_cases hne : usedC.Nonempty
        · obtain ⟨c₀, hc₀⟩ := hne
          let e₀ := (hex_e c₀ hc₀).choose
          let pickE (c' : ℕ) : E := if h : c' ∈ usedC then (hex_e c' h).choose else e₀
          refine Finset.card_le_card_of_injOn pickE ?_ ?_
          · intro c' hc'
            simp only [Finset.mem_coe] at hc' ⊢
            simp only [pickE, hc', ↓reduceDIte]
            exact (hex_e c' hc').choose_spec.1
          · intro c₁ hc₁ c₂ hc₂ heq
            simp only [Finset.mem_coe] at hc₁ hc₂
            simp only [pickE, hc₁, hc₂, ↓reduceDIte] at heq
            have h1 := (hex_e c₁ hc₁).choose_spec.2
            have h2 := (hex_e c₂ hc₂).choose_spec.2
            rw [heq] at h1
            exact Option.some.inj (h1.symm.trans h2)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      calc (validAt z).card
          ≤ (({α, β} : Finset ℕ) ×ˢ usedC).card := Finset.card_le_card hsub_v
        _ = 2 * usedC.card := by rw [Finset.card_product, Finset.card_pair hαβ]
        _ ≤ 2 * (G.incident z).card := Nat.mul_le_mul_left 2 hused_le
        _ ≤ 2 * Δ := Nat.mul_le_mul_left 2 (le_trans (G.deg_le_maxDeg z) hdeg)
    · -- Exactly one of `α, β` lies in `miss(z)`: `c'` uniquely determines `c ∈ {α, β}`!
      have hβ_in : β ∈ (Finset.Icc 1 κ).erase α := Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩
      have hrest_card : restCols.card = κ - 2 := by
        dsimp only [restCols]
        rw [Finset.card_erase_of_mem hβ_in, Finset.card_erase_of_mem hα]
        simp only [Nat.card_Icc]; omega
      have hinj_snd : (validAt z).card ≤ restCols.card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe] at hp ⊢
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe] at hp₁ hp₂
          rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          have hiff : p₁.1 ∈ G.miss κ st.coloring z ↔ p₂.1 ∈ G.miss κ st.coloring z := by
            rw [hp₁.2, heq, ← hp₂.2]
          have h1 : p₁.1 = α ∨ p₁.1 = β := by simpa using hp₁.1.1
          have h2 : p₂.1 = α ∨ p₂.1 = β := by simpa using hp₂.1.1
          have hfst : p₁.1 = p₂.1 := by
            rcases h1 with ha₁ | hb₁ <;> rcases h2 with ha₂ | hb₂
            · rw [ha₁, ha₂]
            · rw [ha₁, hb₂] at hiff; exfalso; rcases hz_miss_ab with ha | hb
              · exact hboth ⟨ha, hiff.mp ha⟩
              · exact hboth ⟨hiff.mpr hb, hb⟩
            · rw [hb₁, ha₂] at hiff; exfalso; rcases hz_miss_ab with ha | hb
              · exact hboth ⟨ha, hiff.mpr ha⟩
              · exact hboth ⟨hiff.mp hb, hb⟩
            · rw [hb₁, hb₂]
          exact Prod.ext hfst heq
      omega
  let targetSet : Finset (V × ℕ × ℕ) :=
    (ufanVertices st.primed).biUnion fun z => (validAt z).image fun p => (z, p)
  have hfar_le : badFar.card ≤ (ufanVertices st.primed).card * (2 * Δ) := by
    have hcard_target : targetSet.card ≤ (ufanVertices st.primed).card * (2 * Δ) := by
      calc targetSet.card
          ≤ ∑ z ∈ ufanVertices st.primed, ((validAt z).image fun p => (z, p)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ z ∈ ufanVertices st.primed, (validAt z).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _z ∈ ufanVertices st.primed, (2 * Δ) := Finset.sum_le_sum hvalidAt_le
        _ = (ufanVertices st.primed).card * (2 * Δ) := by rw [Finset.sum_const, smul_eq_mul]
    have hex : ∀ f ∈ badFar, ∃ q ∈ targetSet,
        f.colorAt (G.maxAltPathEnd κ st.coloring q.2.1 q.2.2 q.1) = some q.2.2 := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfU, i, hziΦ, hzne⟩ := hf
      have hfv := hU.isUFan hfU
      let c := primeTargetColor α β f i
      let c' := ufanSlotColor f i
      let z := G.primeSlotEnd κ st.coloring α β f i
      have hc_ab : c ∈ ({α, β} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact primeTargetColor_mem α β f i
      have hc_Icc : c ∈ Finset.Icc 1 κ := by
        dsimp only [c]
        rcases primeTargetColor_mem α β f i with h | h <;> rw [h] <;> assumption
      have hc'_miss : c' ∈ G.miss κ st.coloring (ufanVertex f i) := ufanSlotColor_mem_miss hfv i
      have hc'_Icc : c' ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hc'_miss).1
      have hP := maxAltPath_spec hχ hc_Icc hc'_Icc (Or.inr hc'_miss)
      have hPne : G.primeSlotPath κ st.coloring α β f i ≠ [] := by
        intro hnil
        have h1 : G.IsPathFrom (ufanVertex f i) z [] := hnil ▸ hP.1.1
        exact hzne h1.eq_of_nil.symm
      have hc_ne_c' : c ≠ c' := hP.ne_colors_of_ne_nil hPne
      have hc'_not_ab : c' ≠ α ∧ c' ≠ β := by
        have hnm := primeColorPair_not_mem_of_ne hαβ hfv.2.2.2.1
        fin_cases i
        · exact hnm.1 hc_ne_c'.symm
        · exact hnm.2 hc_ne_c'.symm
        · exact hnm.2 hc_ne_c'.symm
      have hc'_rest : c' ∈ restCols :=
        Finset.mem_erase.mpr ⟨hc'_not_ab.2, Finset.mem_erase.mpr ⟨hc'_not_ab.1, hc'_Icc⟩⟩
      have hmem_valid : (c, c') ∈ validAt z :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc_ab, hc'_rest⟩,
          hP.end_miss_iff_not_miss hPne⟩
      have hend_back : G.maxAltPathEnd κ st.coloring c c' z = ufanVertex f i :=
        (maxAltPath_eq_of_isMaxAltPathFrom hχ hP.reverse).2
      refine ⟨(z, (c, c')),
        Finset.mem_biUnion.mpr ⟨z, hziΦ, Finset.mem_image.mpr ⟨(c, c'), hmem_valid, rfl⟩⟩, ?_⟩
      dsimp only
      rw [hend_back]
      exact colorAt_ufanVertex hfv i
    let pick (f : UFan V E) : V × (ℕ × ℕ) :=
      if hf : f ∈ badFar then (hex f hf).choose else (f.center, (α, β))
    have hinj : badFar.card ≤ targetSet.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro f hf
        simp only [Finset.mem_coe] at hf ⊢
        simp only [pick, hf, ↓reduceDIte]
        exact (hex f hf).choose_spec.1
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_coe] at hf₁ hf₂
        simp only [pick, hf₁, hf₂, ↓reduceDIte] at heq
        have hc₁ := (hex f₁ hf₁).choose_spec.2
        have hc₂ := (hex f₂ hf₂).choose_spec.2
        rw [← heq] at hc₂
        exact hU.eq_of_colorAt (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hc₁ hc₂
    exact le_trans hinj hcard_target
  have hverts := card_ufanVertices_le st.primed
  calc badPhi.card
      ≤ (badDirect ∪ badFar).card := Finset.card_le_card hsub
    _ ≤ badDirect.card + badFar.card := Finset.card_union_le _ _
    _ ≤ (ufanVertices st.primed).card * Δ + (ufanVertices st.primed).card * (2 * Δ) :=
        Nat.add_le_add hdirect_le hfar_le
    _ = (ufanVertices st.primed).card * (3 * Δ) := by ring
    _ ≤ (3 * st.primed.card) * (3 * Δ) := Nat.mul_le_mul_right (3 * Δ) hverts
    _ = 9 * Δ * st.primed.card := by ring

/-- Shared Markov + union-bound proof of Lemma 8.5 (`color-ufans.tex:118-159`) for an arbitrary
palette `[κ]`, parameterized by the `12 * Δ * |Φ|` bad-`Φ` bound. -/
theorem lemma_8_5_of_bad_phi [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 α β : ℕ} (hlam : 1 ≤ lam0)
    {st : PrimeState V E} (hinv : G.PrimeInvK κ α β st)
    (hUbig : lam0 ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam0)
    (hbadPhi : (st.ufans.filter fun f =>
      ¬ Disjoint (G.primeTouchedVertices κ st.coloring α β f)
        (ufanVertices st.primed)).card ≤ 12 * Δ * st.primed.card) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true).card := by
  classical
  obtain ⟨hα, hβ, hαβ, hχ, hU, hΦ, hsmall⟩ := hinv
  let good := st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true
  let badCost := st.ufans.filter fun f =>
    G.primeCostCap lam0 < G.primeUFanCost κ st.coloring α β f
  let badPhi := st.ufans.filter fun f =>
    ¬ Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed)
  -- Step 1: `st.ufans \ good ⊆ badCost ∪ badPhi`.
  have hfail_sub : st.ufans \ good ⊆ badCost ∪ badPhi := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    obtain ⟨hfU, hfNotGood⟩ := hf
    rw [Finset.mem_union]
    by_cases hc : G.primeUFanCost κ st.coloring α β f ≤ G.primeCostCap lam0
    · right
      refine Finset.mem_filter.mpr ⟨hfU, fun hdisj => hfNotGood ?_⟩
      exact Finset.mem_filter.mpr ⟨hfU, (primeUFansStepK_snd_eq_true_iff ..).mpr ⟨hc, hdisj⟩⟩
    · left
      exact Finset.mem_filter.mpr ⟨hfU, Nat.lt_of_not_ge hc⟩
  -- Step 2: Markov bound `4 * badCost.card ≤ st.ufans.card`.
  have hcost_sum : ∑ f ∈ st.ufans, G.primeUFanCost κ st.coloring α β f ≤ 16 * G.edges.card :=
    sum_primeUFanCost_le_kappa hχ hU hα hβ hαβ hsmall
  have hbadCost_le : 4 * badCost.card ≤ st.ufans.card := by
    by_cases hbc0 : badCost.card = 0
    · omega
    · have hm_pos : 0 < G.edges.card := by
        have h2U := hU.two_mul_card_le
        omega
      have hterm : ∀ f ∈ badCost, 128 * G.edges.card + 1 ≤
          lam0 * G.primeUFanCost κ st.coloring α β f := by
        intro f hf
        have hlt : 128 * G.edges.card / lam0 < G.primeUFanCost κ st.coloring α β f :=
          (Finset.mem_filter.mp hf).2
        have hge : 128 * G.edges.card / lam0 + 1 ≤ G.primeUFanCost κ st.coloring α β f := hlt
        have hdiv := Nat.div_add_mod (128 * G.edges.card) lam0
        have hmod : (128 * G.edges.card) % lam0 < lam0 := Nat.mod_lt _ (by omega)
        have hmul := Nat.mul_le_mul_left lam0 hge
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      have hsum_bad : badCost.card * (128 * G.edges.card + 1) ≤
          lam0 * ∑ f ∈ st.ufans, G.primeUFanCost κ st.coloring α β f := by
        calc badCost.card * (128 * G.edges.card + 1)
            = ∑ _f ∈ badCost, (128 * G.edges.card + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ f ∈ badCost, lam0 * G.primeUFanCost κ st.coloring α β f :=
              Finset.sum_le_sum hterm
          _ = lam0 * ∑ f ∈ badCost, G.primeUFanCost κ st.coloring α β f :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ lam0 * ∑ f ∈ st.ufans, G.primeUFanCost κ st.coloring α β f :=
              Nat.mul_le_mul_left lam0 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hupper : lam0 * ∑ f ∈ st.ufans, G.primeUFanCost κ st.coloring α β f ≤
          st.ufans.card * (32 * G.edges.card) := by
        calc lam0 * ∑ f ∈ st.ufans, G.primeUFanCost κ st.coloring α β f
            ≤ lam0 * (16 * G.edges.card) := Nat.mul_le_mul_left lam0 hcost_sum
          _ ≤ (2 * st.ufans.card) * (16 * G.edges.card) := Nat.mul_le_mul_right _ hUbig
          _ = st.ufans.card * (32 * G.edges.card) := by ring
      have hstrict : (4 * badCost.card) * (32 * G.edges.card) <
          badCost.card * (128 * G.edges.card + 1) := by
        have hpos_bc : 0 < badCost.card := Nat.pos_of_ne_zero hbc0
        calc (4 * badCost.card) * (32 * G.edges.card)
            = badCost.card * (128 * G.edges.card) := by ring
          _ < badCost.card * (128 * G.edges.card + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos_bc
      have hlt_mul : (4 * badCost.card) * (32 * G.edges.card) <
          st.ufans.card * (32 * G.edges.card) := lt_of_lt_of_le hstrict (le_trans hsum_bad hupper)
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt_mul)
  -- Step 3: `Φ`-disjointness bound `4 * badPhi.card ≤ 2 * st.ufans.card`.
  have hbadPhi_le : 4 * badPhi.card ≤ 2 * st.ufans.card := by
    have h2 : 4 * badPhi.card ≤ 48 * Δ * st.primed.card := by
      calc 4 * badPhi.card ≤ 4 * (12 * Δ * st.primed.card) := Nat.mul_le_mul_left 4 hbadPhi
        _ = 48 * Δ * st.primed.card := by ring
    omega
  -- Step 4: Union bound `4 * (U \ good).card ≤ 3 * U.card`, hence `U.card ≤ 4 * good.card`.
  have hgood_sub : good ⊆ st.ufans := Finset.filter_subset _ _
  have hsplit : (st.ufans \ good).card + good.card = st.ufans.card :=
    Finset.card_sdiff_add_card_eq_card hgood_sub
  have hsdiff_le : (st.ufans \ good).card ≤ badCost.card + badPhi.card :=
    le_trans (Finset.card_le_card hfail_sub) (Finset.card_union_le _ _)
  change st.ufans.card ≤ 4 * good.card
  omega

/-- **Lemma 8.5 (multigraph form)** (Section 8.1, `lem:bipartite:1`; Appendix A, Lemma A.8):
For any loopless multigraph `G` with `G.maxDeg ≤ Δ` and any palette size `κ ≤ 2 * Δ` (e.g.
`κ = Δ + μ` with `μ ≤ Δ`), at the start of any `while`-loop iteration of `Prime-U-Fans` satisfying
`PrimeInvK`, `1 ≤ lam0`, `lam0 ≤ 2 * |U|`, and `48 * Δ * |Φ| ≤ lam0`, at least a quarter of the
u-fans in `U` succeed: `|U| ≤ 4 * |{f ∈ U | primeUFansStepK succeeds on f}|`. -/
theorem lemma_8_5_multi [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ lam0 α β : ℕ} (hlam : 1 ≤ lam0)
    (hdeg : G.maxDeg ≤ Δ) (hκ2Δ : κ ≤ 2 * Δ)
    {st : PrimeState V E} (hinv : G.PrimeInvK κ α β st)
    (hUbig : lam0 ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam0) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true).card := by
  have hbad := card_prime_bad_phi_le_multi hdeg hκ2Δ hinv
  exact lemma_8_5_of_bad_phi hlam hinv hUbig hΦsmall (le_trans hbad (by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Δ (by omega))))

/-- Upper bound on the number of u-fans in `U` failing the `Φ`-disjointness check (Line 53)
in Lemma 8.5 (`color-ufans.tex:146-149`) for palette size `Δ + 1` (without requiring
`G.maxDeg ≤ Δ`, since the palette itself has size `Δ + 1`):
`|{f ∈ U | ¬ Disjoint (S(f) ∪ V(f)) (V(Φ))}| ≤ 12 * Δ * |Φ|`.
For multigraphs with `κ = Δ + μ`, see `card_prime_bad_phi_le_multi`. -/
theorem card_prime_bad_phi_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} (hΔ : 1 ≤ Δ)
    {st : PrimeState V E} (hinv : G.PrimeInv Δ α β st) :
    (st.ufans.filter fun f =>
      ¬ Disjoint (G.primeTouchedVertices (Δ + 1) st.coloring α β f)
        (ufanVertices st.primed)).card ≤ 12 * Δ * st.primed.card := by
  classical
  obtain ⟨hα, hβ, hαβ, hχ, hU, hΦ, _⟩ := hinv
  let badPhi := st.ufans.filter fun f =>
    ¬ Disjoint (G.primeTouchedVertices (Δ + 1) st.coloring α β f) (ufanVertices st.primed)
  let badDirect := st.ufans.filter fun f => ∃ z ∈ ufanVertices st.primed, z ∈ f.vertices
  let badFar := st.ufans.filter fun f =>
    ∃ i : Fin 3, G.primeSlotEnd (Δ + 1) st.coloring α β f i ∈ ufanVertices st.primed ∧
      G.primeSlotEnd (Δ + 1) st.coloring α β f i ≠ ufanVertex f i
  have hsub := badPhi_subset_direct_union_far G (Δ + 1) α β st
  have hdirect_le : badDirect.card ≤ (ufanVertices st.primed).card * (Δ + 1) := by
    have hcard_prod : ((ufanVertices st.primed) ×ˢ Finset.Icc 1 (Δ + 1)).card =
        (ufanVertices st.primed).card * (Δ + 1) := by
      rw [Finset.card_product]; simp
    rw [← hcard_prod]
    have hex : ∀ f ∈ badDirect, ∃ p ∈ (ufanVertices st.primed) ×ˢ Finset.Icc 1 (Δ + 1),
        f.colorAt p.1 = some p.2 := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfU, z, hzΦ, hzf⟩ := hf
      have hfv := hU.isUFan hfU
      simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hzf
      rcases hzf with rfl | rfl | rfl
      · exact ⟨(f.center, f.alpha), Finset.mem_product.mpr ⟨hzΦ,
          Finset.mem_Icc.mpr (mem_miss.mp hfv.2.2.2.2.2.2.2.2.2.2.1).1⟩, IsUFan.colorAt_center f⟩
      · exact ⟨(f.leaf₁, f.beta), Finset.mem_product.mpr ⟨hzΦ,
          Finset.mem_Icc.mpr (mem_miss.mp hfv.2.2.2.2.2.2.2.2.2.2.2.1).1⟩, hfv.colorAt_leaf₁⟩
      · exact ⟨(f.leaf₂, f.beta), Finset.mem_product.mpr ⟨hzΦ,
          Finset.mem_Icc.mpr (mem_miss.mp hfv.2.2.2.2.2.2.2.2.2.2.2.2).1⟩, hfv.colorAt_leaf₂⟩
    let pick (f : UFan V E) : V × ℕ :=
      if hf : f ∈ badDirect then (hex f hf).choose else (f.center, 1)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro f hf
      simp only [Finset.mem_coe] at hf ⊢
      simp only [pick, hf, ↓reduceDIte]
      exact (hex f hf).choose_spec.1
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_coe] at hf₁ hf₂
      simp only [pick, hf₁, hf₂, ↓reduceDIte] at heq
      have hc₁ := (hex f₁ hf₁).choose_spec.2
      have hc₂ := (hex f₂ hf₂).choose_spec.2
      rw [← heq] at hc₂
      exact hU.eq_of_colorAt (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hc₁ hc₂
  let restCols := ((Finset.Icc 1 (Δ + 1)).erase α).erase β
  let targetSet := (ufanVertices st.primed) ×ˢ (({α, β} : Finset ℕ) ×ˢ restCols)
  have hfar_le : badFar.card ≤ (ufanVertices st.primed).card * (2 * (Δ - 1)) := by
    have hβ_in : β ∈ (Finset.Icc 1 (Δ + 1)).erase α := Finset.mem_erase.mpr ⟨hαβ.symm, hβ⟩
    have hrest_card : restCols.card = Δ - 1 := by
      dsimp only [restCols]
      rw [Finset.card_erase_of_mem hβ_in, Finset.card_erase_of_mem hα]
      simp
    have hcard_target : targetSet.card = (ufanVertices st.primed).card * (2 * (Δ - 1)) := by
      dsimp only [targetSet]
      rw [Finset.card_product, Finset.card_product, Finset.card_pair hαβ, hrest_card]
    rw [← hcard_target]
    have hex : ∀ f ∈ badFar, ∃ q ∈ targetSet,
        f.colorAt (G.maxAltPathEnd (Δ + 1) st.coloring q.2.1 q.2.2 q.1) = some q.2.2 := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfU, i, hziΦ, hzne⟩ := hf
      have hfv := hU.isUFan hfU
      let c := primeTargetColor α β f i
      let c' := ufanSlotColor f i
      let z := G.primeSlotEnd (Δ + 1) st.coloring α β f i
      have hc_ab : c ∈ ({α, β} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact primeTargetColor_mem α β f i
      have hc_Icc : c ∈ Finset.Icc 1 (Δ + 1) := by
        dsimp only [c]
        rcases primeTargetColor_mem α β f i with h | h <;> rw [h] <;> assumption
      have hc'_miss : c' ∈ G.miss (Δ + 1) st.coloring (ufanVertex f i) :=
        ufanSlotColor_mem_miss hfv i
      have hc'_Icc : c' ∈ Finset.Icc 1 (Δ + 1) := Finset.mem_Icc.mpr (mem_miss.mp hc'_miss).1
      have hP := maxAltPath_spec hχ hc_Icc hc'_Icc (Or.inr hc'_miss)
      have hPne : G.primeSlotPath (Δ + 1) st.coloring α β f i ≠ [] := by
        intro hnil
        have h1 : G.IsPathFrom (ufanVertex f i) z [] := hnil ▸ hP.1.1
        exact hzne h1.eq_of_nil.symm
      have hc_ne_c' : c ≠ c' := hP.ne_colors_of_ne_nil hPne
      have hc'_not_ab : c' ≠ α ∧ c' ≠ β := by
        have hnm := primeColorPair_not_mem_of_ne hαβ hfv.2.2.2.1
        fin_cases i
        · exact hnm.1 hc_ne_c'.symm
        · exact hnm.2 hc_ne_c'.symm
        · exact hnm.2 hc_ne_c'.symm
      have hc'_rest : c' ∈ restCols :=
        Finset.mem_erase.mpr ⟨hc'_not_ab.2, Finset.mem_erase.mpr ⟨hc'_not_ab.1, hc'_Icc⟩⟩
      have hend_back : G.maxAltPathEnd (Δ + 1) st.coloring c c' z = ufanVertex f i :=
        (maxAltPath_eq_of_isMaxAltPathFrom hχ hP.reverse).2
      refine ⟨(z, (c, c')), Finset.mem_product.mpr ⟨hziΦ, Finset.mem_product.mpr ⟨hc_ab, hc'_rest⟩⟩, ?_⟩
      dsimp only
      rw [hend_back]
      exact colorAt_ufanVertex hfv i
    let pick (f : UFan V E) : V × (ℕ × ℕ) :=
      if hf : f ∈ badFar then (hex f hf).choose else (f.center, (α, β))
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro f hf
      simp only [Finset.mem_coe] at hf ⊢
      simp only [pick, hf, ↓reduceDIte]
      exact (hex f hf).choose_spec.1
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_coe] at hf₁ hf₂
      simp only [pick, hf₁, hf₂, ↓reduceDIte] at heq
      have hc₁ := (hex f₁ hf₁).choose_spec.2
      have hc₂ := (hex f₂ hf₂).choose_spec.2
      rw [← heq] at hc₂
      exact hU.eq_of_colorAt (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hc₁ hc₂
  have hverts := card_ufanVertices_le st.primed
  have hcomb : badPhi.card ≤ (ufanVertices st.primed).card * (3 * Δ - 1) := by
    calc badPhi.card
        ≤ (badDirect ∪ badFar).card := Finset.card_le_card hsub
      _ ≤ badDirect.card + badFar.card := Finset.card_union_le _ _
      _ ≤ (ufanVertices st.primed).card * (Δ + 1) +
            (ufanVertices st.primed).card * (2 * (Δ - 1)) := Nat.add_le_add hdirect_le hfar_le
      _ = (ufanVertices st.primed).card * ((Δ + 1) + 2 * (Δ - 1)) := (Nat.mul_add _ _ _).symm
      _ = (ufanVertices st.primed).card * (3 * Δ - 1) := by congr 1; omega
  calc badPhi.card
      ≤ (ufanVertices st.primed).card * (3 * Δ - 1) := hcomb
    _ ≤ (3 * st.primed.card) * (4 * Δ) :=
        Nat.mul_le_mul hverts (by omega)
    _ = 12 * Δ * st.primed.card := by ring

/-- **Lemma 8.5** (Section 8.1, `lem:bipartite:1`, uniform-choice counting form at palette `Δ + 1`):
At the start of any `while`-loop iteration of `Prime-U-Fans` satisfying `PrimeInv`, `1 ≤ Δ`,
`1 ≤ lam0`, `lam0 ≤ 2 * |U|`, and `48 * Δ * |Φ| ≤ lam0`, at least a quarter of the u-fans in `U`
succeed: `|U| ≤ 4 * |{f ∈ U | primeUFansStep succeeds on f}|`. -/
theorem lemma_8_5 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ lam0 α β : ℕ} (hΔ : 1 ≤ Δ) (hlam : 1 ≤ lam0)
    {st : PrimeState V E} (hinv : G.PrimeInv Δ α β st)
    (hUbig : lam0 ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam0) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStep Δ lam0 α β st f).2.1 = true).card :=
  lemma_8_5_of_bad_phi hlam hinv hUbig hΦsmall (card_prime_bad_phi_le hΔ hinv)

end EdgeGraph

end Vizing
