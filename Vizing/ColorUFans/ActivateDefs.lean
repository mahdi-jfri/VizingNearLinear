module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.Prime

/-!
# Single-step definitions and dead-edge helpers for `Activate-U-Fans` (Section 8.2 & Appendix A)

This file defines `activateUFansStepK` (one iteration of Algorithm 8, `Activate-U-Fans`,
`color-ufans.tex:185-198`, with the merge-blocking fix needed for Lemma 8.10) for an arbitrary
palette `[κ]` on any loopless multigraph, together with its `κ = Δ + 1` specialization
`activateUFansStep`, the dead `{α, β}`-edge invariant `IsABEdge` / `IsDeadABEdges`, and the
alternating-path helpers used by `Vizing/ColorUFans/ActivateStep.lean`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Model of Algorithm 8 (`Activate-U-Fans`, with merge-blocking fix) -/

/-- **One iteration of the `while` loop in Algorithm 8 (`Activate-U-Fans`, Section 8.2; Appendix A
Lemma A.8)** for an arbitrary palette `[κ]` on a chosen `{α, β}`-primed u-fan `f ∈ st.primed`,
returning `(nextState, newlyColoredEdge, steps)`.

Procedure:
1. Traverse the maximal `{α, β}`-alternating path `P_u` starting at `u = f.center` to its far
   endpoint `z`.
2. Choose `chosen ∈ {v, w}` with `chosen ≠ z` (picking `v` when `z ≠ v`, and `w` when `z = v`),
   together with its specific edge identity `eChosen ∈ {f.edge₁, f.edge₂}`.
3. Traverse the maximal `{α, β}`-alternating path `P_chosen` starting at `chosen`, flip `P_chosen`,
   and set `χ(eChosen) ← f.alpha` (matching `G.activateUFan`). Because `f.alpha ∈ miss_χ(u)` and
   `f.beta ∈ miss_χ(chosen)`, no parallel edge between `u` and `chosen` can carry color `f.alpha`
   or `f.beta`, so `P_u` and `P_chosen` remain disjoint simple paths even in a multigraph.
4. Remove `f` and any damaged u-fan from `U` and `Φ`, and remove any u-fan in `Φ` containing `z`
   from `Φ` (leaving it untouched in `U`).

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-198`) and the proof of Lemma 8.10
(`color-ufans.tex:219-220`) falsely claim that `Activate-U-Fans` only flips `{α, β}`-paths and
leaves the path structure unchanged; setting `χ(u, chosen) ← f.alpha` merges `P_u` and `P_chosen`,
causing `Ω(μ²)` runtime on a chain of `μ` u-fans. Traversing `P_u` first and removing any u-fan in
`Φ` containing `z` from `Φ` (not from `U`) prevents any future iteration from re-traversing merged
paths, restoring true `O(m / Δ)` runtime (Lemma 8.10) and Claim 8.11 (`|U|` drops by `≤ 2 * μ`)
while weakening Lemma 8.9's constant slightly from `μ / 2` to `⌈μ / 3⌉`. See
`corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
noncomputable def activateUFansStepK [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : PrimeState V E) (f : UFan V E) : PrimeState V E × E × ℕ := by
  classical
  let Pu := G.maxAltPath κ st.coloring f.alpha f.beta f.center
  let z := G.maxAltPathEnd κ st.coloring f.alpha f.beta f.center
  let useLeaf1 := z ≠ f.leaf₁
  let chosen := if useLeaf1 then f.leaf₁ else f.leaf₂
  let eChosen := if useLeaf1 then f.edge₁ else f.edge₂
  let Pchosen := G.maxAltPath κ st.coloring f.alpha f.beta chosen
  let χ' := Function.update (flipPath st.coloring f.alpha f.beta Pchosen) eChosen (some f.alpha)
  let U' := st.ufans.filter fun g => g ≠ f ∧ G.IsUFan κ χ' g
  let Φ' := st.primed.filter fun g => g ≠ f ∧ G.IsUFan κ χ' g ∧ z ∉ g.vertices
  exact (⟨χ', U', Φ'⟩, eChosen, Pu.length + 2 * Pchosen.length + 14)

/-- Specialization of `activateUFansStepK` to palette size `Δ + 1`.

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-198`) and the proof of Lemma 8.10
(`color-ufans.tex:219-220`) falsely claim that `Activate-U-Fans` leaves the `{α, β}`-path structure
unchanged, whereas coloring `(u, chosen) ← f.alpha` merges `P_u` and `P_chosen` and causes `Ω(μ²)`
runtime. Traversing `P_u` first and removing any u-fan in `Φ` containing its far endpoint `z` from
`Φ` (not from `U`) restores `O(m / Δ)` runtime (Lemma 8.10) while weakening Lemma 8.9 from `μ / 2`
to `⌈μ / 3⌉`. See `corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
noncomputable def activateUFansStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (st : PrimeState V E) (f : UFan V E) : PrimeState V E × E × ℕ :=
  G.activateUFansStepK (Δ + 1) st f

/-! ### Dead `{α, β}`-edges invariant and helper lemmas -/

/-- `e` is an edge of `G` colored `α` or `β` under `χ`. -/
def IsABEdge (G : EdgeGraph V E) (χ : E → Option ℕ) (α β : ℕ) (e : E) : Prop :=
  e ∈ G.edges ∧ (χ e = some α ∨ χ e = some β)

/-- Untouched-components / dead `{α, β}`-edges invariant for Lemma 8.10:
`D` is a union of complete connected components of the `{α, β}`-subgraph `H_{α, β}` that share no
vertex with any remaining u-fan in `Φ`. -/
def IsDeadABEdges [DecidableEq V] (G : EdgeGraph V E) (χ : E → Option ℕ) (α β : ℕ)
    (Φ : Finset (UFan V E)) (D : Finset E) : Prop :=
  (∀ e ∈ D, G.IsABEdge χ α β e) ∧
  (∀ e ∈ D, ∀ x ∈ G.ends e, x ∉ ufanVertices Φ) ∧
  (∀ e₁ ∈ D, ∀ e₂, G.IsABEdge χ α β e₂ → (∃ x, x ∈ G.ends e₁ ∧ x ∈ G.ends e₂) → e₂ ∈ D)

/-- Every `{α, β}`-edge incident to a vertex on a maximal `{α, β}`-alternating path `P` already
belongs to `P`. -/
theorem IsMaxAltPathFrom.mem_of_mem_walkVertices_ab [DecidableEq V]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P)
    {vs : List V} (hw : G.WalkVertices P vs) (hh : vs.head? = some x) (hl : vs.getLast? = some y)
    {z : V} (hz : z ∈ vs) {e : E} (he : G.IsABEdge χ α β e) (hze : z ∈ G.ends e) : e ∈ P := by
  by_cases hnil : P = []
  · subst hnil
    have hvs : vs = [x] := WalkVertices.unique hw (WalkVertices.nil x) hh
    subst hvs
    simp only [List.mem_singleton] at hz; subst hz
    have hm := hP.2.1 rfl
    rcases he.2 with ha | hb
    · exact absurd ha ((mem_miss.mp hm.1).2 e he.1 hze)
    · exact absurd hb ((mem_miss.mp hm.2).2 e he.1 hze)
  · have hpos : 0 < P.length := List.length_pos_iff.mpr hnil
    have hvl := hw.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    by_cases hi0 : i = 0
    · subst hi0
      have hx0 : vs[0]'(by omega) = x := by
        cases vs with
        | nil => simp at hi
        | cons a t => simpa using hh
      have he0 := hw.2 0 hpos
      have hx_e0 : x ∈ G.ends P[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
      have heq : e = P[0] := by
        rcases (hP.2.2 hnil).1 with hαx | hβx
        · obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hαx hnil
          have hcb : χ e = some β := he.2.resolve_left fun ha =>
            (mem_miss.mp hαx).2 e he.1 (hx0 ▸ hze) ha
          exact hχ.eq_of_mem_ends_color he.1 he0.1 (hx0 ▸ hze) hx_e0 hcb (by simpa using halt 0 hpos)
        · obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hβx hnil
          have hca : χ e = some α := he.2.resolve_right fun hb =>
            (mem_miss.mp hβx).2 e he.1 (hx0 ▸ hze) hb
          exact hχ.eq_of_mem_ends_color he.1 he0.1 (hx0 ▸ hze) hx_e0 hca (by simpa using halt 0 hpos)
      rw [heq]; exact List.getElem_mem hpos
    · by_cases hiL : i = P.length
      · subst hiL
        have hvs_ne : vs ≠ [] := by intro h; simp [h] at hvl
        have hyL : vs[P.length]'(by omega) = y := by
          have hgl := List.getLast?_eq_some_getLast hvs_ne
          rw [hl] at hgl
          have htmp := Option.some.inj hgl.symm
          rw [List.getLast_eq_getElem] at htmp
          convert htmp using 2; omega
        have heL := hw.2 (P.length - 1) (by omega)
        have hidx : P.length - 1 + 1 = P.length := by omega
        have hy_eL : y ∈ G.ends P[P.length - 1] := by
          rw [heL.2]; simp only [hidx, hyL]; exact Sym2.mem_mk_right _ _
        have hrev := hP.reverse
        have hrev_ne : P.reverse ≠ [] := by simp [hnil]
        have hP0_rev : P.reverse[0]'(by simp; omega) = P[P.length - 1]'(by omega) := by
          simp [List.getElem_reverse]
        have heq : e = P[P.length - 1] := by
          rcases (hP.2.2 hnil).2 with hαy | hβy
          · obtain ⟨halt, _⟩ := hrev.first_altColors_of_miss hαy hrev_ne
            have hcb : χ e = some β := he.2.resolve_left fun ha =>
              (mem_miss.mp hαy).2 e he.1 (hyL ▸ hze) ha
            have hlc : χ P[P.length - 1] = some β := by
              have h0 := halt 0 (by simp; omega); simp only [Nat.zero_mod, ↓reduceIte, hP0_rev] at h0; exact h0
            exact hχ.eq_of_mem_ends_color he.1 heL.1 (hyL ▸ hze) hy_eL hcb hlc
          · obtain ⟨halt, _⟩ := hrev.symm.first_altColors_of_miss hβy hrev_ne
            have hca : χ e = some α := he.2.resolve_right fun hb =>
              (mem_miss.mp hβy).2 e he.1 (hyL ▸ hze) hb
            have hlc : χ P[P.length - 1] = some α := by
              have h0 := halt 0 (by simp; omega); simp only [Nat.zero_mod, ↓reduceIte, hP0_rev] at h0; exact h0
            exact hχ.eq_of_mem_ends_color he.1 heL.1 (hyL ▸ hze) hy_eL hca hlc
        rw [heq]; exact List.getElem_mem (by omega)
      · have hilt : i < P.length := by omega
        have he_prev := hw.2 (i - 1) (by omega)
        have he_curr := hw.2 i hilt
        have hidx : i - 1 + 1 = i := by omega
        have hz_prev : vs[i] ∈ G.ends P[i - 1] := by
          rw [he_prev.2]; simp only [hidx]; exact Sym2.mem_mk_right _ _
        have hz_curr : vs[i] ∈ G.ends P[i] := by
          rw [he_curr.2]; exact Sym2.mem_mk_left _ _
        have hsub : ∀ a b, AltColors χ a b P → (χ e = some a ∨ χ e = some b) →
            e = P[i - 1] ∨ e = P[i] := by
          intro a b hab hcab
          have hcp := hab (i - 1) (by omega)
          have hcc := hab i hilt
          by_cases hp : i % 2 = 0
          · have hp' : (i - 1) % 2 = 1 := by omega
            simp only [hp, ↓reduceIte] at hcc
            simp only [hp'] at hcp
            rcases hcab with ha | hb
            · exact Or.inr (hχ.eq_of_mem_ends_color he.1 he_curr.1 hze hz_curr ha hcc)
            · exact Or.inl (hχ.eq_of_mem_ends_color he.1 he_prev.1 hze hz_prev hb (by simpa using hcp))
          · have hp' : (i - 1) % 2 = 0 := by omega
            simp only [hp, ↓reduceIte] at hcc
            simp only [hp', ↓reduceIte] at hcp
            rcases hcab with ha | hb
            · exact Or.inl (hχ.eq_of_mem_ends_color he.1 he_prev.1 hze hz_prev ha hcp)
            · exact Or.inr (hχ.eq_of_mem_ends_color he.1 he_curr.1 hze hz_curr hb hcc)
        have hmatch : e = P[i - 1] ∨ e = P[i] := by
          rcases hP.1.2 with ha | hb
          · exact hsub α β ha he.2
          · exact hsub β α hb he.2.symm
        rcases hmatch with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem hilt

/-- No edge of a maximal `{α, β}`-alternating path starting at a vertex in `ufanVertices Φ` can
belong to a dead `{α, β}`-edge set `D`. -/
theorem IsMaxAltPathFrom.disjoint_dead [DecidableEq V]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {α β : ℕ}
    {Φ : Finset (UFan V E)} {D : Finset E} (hD : G.IsDeadABEdges χ α β Φ D)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P)
    (hx : x ∈ ufanVertices Φ) : ∀ e ∈ P, e ∉ D := by
  obtain ⟨vs, hw, hh, _, _⟩ := hP.1.1
  have hvl := hw.1
  have hnot_idx : ∀ i (hi : i < P.length), P[i] ∉ D := by
    intro i
    induction i with
    | zero =>
      intro h0 hmem
      have hx0 : vs[0]'(by omega) = x := by
        cases vs with
        | nil => simp at hvl
        | cons a t => simpa using hh
      have hx_e0 : x ∈ G.ends P[0] := by rw [(hw.2 0 h0).2, hx0]; exact Sym2.mem_mk_left _ _
      exact hD.2.1 P[0] hmem x hx_e0 hx
    | succ j ih =>
      intro hj1 hmem
      have hj : j < P.length := by omega
      have hPrev_ab : G.IsABEdge χ α β P[j] := by
        refine ⟨(hw.2 j hj).1, ?_⟩
        rcases hP.1.2 with ha | hb
        · have h := ha j hj; split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
        · have h := hb j hj; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
      have hshare : ∃ v, v ∈ G.ends P[j + 1] ∧ v ∈ G.ends P[j] := by
        refine ⟨vs[j + 1]'(by omega), ?_, ?_⟩
        · rw [(hw.2 (j + 1) hj1).2]; exact Sym2.mem_mk_left _ _
        · rw [(hw.2 j hj).2]; exact Sym2.mem_mk_right _ _
      exact ih hj (hD.2.2 P[j + 1] hmem P[j] hPrev_ab hshare)
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact hnot_idx i hi

end EdgeGraph

end Vizing
