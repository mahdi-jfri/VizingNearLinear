module

public import Vizing.Sec3Prog.BipColorDef
public import Vizing.Sec3Prog.Sec3Prob
public import Vizing.Bipartite.ForAndTotal

/-!
# Mathematical bridges for Algorithm 1 write-back and Lemma 3.2 progress

Provides pure lemmas shared by `Alg1ForLoop`, `Alg1ForView*`, and `Lemma32*`:

* **Two-pass `for`-loop write-back**:
  * `writeBackPass1` / `writeBackPass1_isPartial` / `writeBackPass1_apply`: uncoloring all `K`
    tracked edges in `PathUFMap` preserves `IsPartialColoring Δ` at every step.
  * `writeBackPass2` / `writeBackPass2_isPartial_and_full`: re-writing `fRes.χ (M.globE i)` for
    `i = 0 .. K-1` preserves `IsPartialColoring Δ` at every step and produces `fRes.χ` everywhere.
  * `forLoopRun_untracked_eq`: edges outside `ab ∪ Φ` keep their exact `stMid.χ` color.
* **Combined `while` + `for` progress**:
  * `whileStep_preserves_none_outside_U` / `while_for_extends_spec`: given `WhileInv` at
    termination (`|Φ| + |C| = whileTarget |U| Δ`) and `fRes = forLoopRun`, proves `fRes.χ` is a
    valid partial `Δ`-coloring extending `χ₀` to `S = stMid.C ∪ fRes.colored ⊆ U` with
    `|U| ≤ 20 * Δ * |S|`, `1 ≤ |S|`, exact membership `∀ e ∈ U, fRes.χ e ≠ none ↔ e ∈ S`, and
    uncolored edges outside `U` stay uncolored.
-/

@[expose] public section

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Two-pass write-back invariants for `Alg1ForLoop` -/

/-- Pass 1 of write-back: uncolor the first `i` tracked edges `M.globE 0, …, M.globE (i - 1)`. -/
def writeBackPass1 {n m : ℕ} (M : PathUFMap n m) (χ₀ : Fin m → Option ℕ) :
    ∀ i ≤ M.K, Fin m → Option ℕ
  | 0, _ => χ₀
  | i + 1, hi => Function.update (writeBackPass1 M χ₀ i (by omega)) (M.globE i (by omega)) none

theorem writeBackPass1_apply {n m : ℕ} (M : PathUFMap n m) (χ₀ : Fin m → Option ℕ) :
    ∀ (i : ℕ) (hi : i ≤ M.K) (e : Fin m),
      writeBackPass1 M χ₀ i hi e =
        if ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e then none else χ₀ e
  | 0, _, e => by simp [writeBackPass1]
  | i + 1, hi, e => by
    unfold writeBackPass1
    by_cases heq : e = M.globE i (by omega)
    · subst heq
      rw [Function.update_self]
      have hex : ∃ j : ℕ, ∃ hj : j < i + 1, M.globE j (by omega) = M.globE i (by omega) :=
        ⟨i, by omega, rfl⟩
      rw [ite_eq_left hex]
    · rw [Function.update_of_ne heq, writeBackPass1_apply M χ₀ i (by omega) e]
      have hiff : (∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e) ↔
          (∃ j : ℕ, ∃ hj : j < i + 1, M.globE j (by omega) = e) := by
        constructor
        · rintro ⟨j, hj, hje⟩; exact ⟨j, by omega, hje⟩
        · rintro ⟨j, hj, hje⟩
          by_cases hji : j = i
          · subst hji; exact absurd hje.symm heq
          · exact ⟨j, by omega, hje⟩
      by_cases hex : ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e
      · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
      · rw [ite_eq_right hex, ite_eq_right (mt hiff.mpr hex)]

/-- Uncoloring edges in Pass 1 always preserves `G.IsPartialColoring Δ`. -/
theorem writeBackPass1_isPartial {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (M : PathUFMap n m) {χ₀ : Fin m → Option ℕ} (hpart : G.IsPartialColoring Δ χ₀) :
    ∀ (i : ℕ) (hi : i ≤ M.K), G.IsPartialColoring Δ (writeBackPass1 M χ₀ i hi) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · intro e he c hc
    rw [writeBackPass1_apply] at hc
    by_cases hex : ∃ j, ∃ hj : j < i, M.globE j (by omega) = e
    · rw [ite_eq_left hex] at hc; simp at hc
    · rw [ite_eq_right hex] at hc; exact hpart.1 e he c hc
  · intro e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
    rw [writeBackPass1_apply] at hc₁ hc₂
    by_cases h1 : ∃ j, ∃ hj : j < i, M.globE j (by omega) = e₁
    · rw [ite_eq_left h1] at hc₁; simp at hc₁
    · by_cases h2 : ∃ j, ∃ hj : j < i, M.globE j (by omega) = e₂
      · rw [ite_eq_left h2] at hc₂; simp at hc₂
      · rw [ite_eq_right h1] at hc₁; rw [ite_eq_right h2] at hc₂
        exact hpart.2 e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂

/-- Pass 2 of write-back: starting from `χ_cleared`, write `χ_final (M.globE j)` for `j < i`. -/
def writeBackPass2 {n m : ℕ} (M : PathUFMap n m) (χ_cleared χ_final : Fin m → Option ℕ) :
    ∀ i ≤ M.K, Fin m → Option ℕ
  | 0, _ => χ_cleared
  | i + 1, hi =>
    let χ_prev := writeBackPass2 M χ_cleared χ_final i (by omega)
    let e := M.globE i (by omega)
    match χ_final e with
    | none => χ_prev
    | some c => Function.update χ_prev e (some c)

theorem writeBackPass2_apply {n m : ℕ} (M : PathUFMap n m) (χ_cleared χ_final : Fin m → Option ℕ)
    (hcleared : ∀ j (hj : j < M.K), χ_cleared (M.globE j hj) = none) :
    ∀ (i : ℕ) (hi : i ≤ M.K) (e : Fin m),
      writeBackPass2 M χ_cleared χ_final i hi e =
        if ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e then χ_final e else χ_cleared e
  | 0, _, e => by simp [writeBackPass2]
  | i + 1, hi, e => by
    unfold writeBackPass2
    dsimp only
    by_cases heq : e = M.globE i (by omega)
    · subst heq
      have hnot_lt : ¬ ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = M.globE i (by omega) := by
        rintro ⟨j, hj, hje⟩
        have := M.globE_inj (by omega) (by omega) hje
        omega
      have hex : ∃ j : ℕ, ∃ hj : j < i + 1, M.globE j (by omega) = M.globE i (by omega) :=
        ⟨i, by omega, rfl⟩
      rw [ite_eq_left hex]
      cases hval : χ_final (M.globE i (by omega)) with
      | none =>
        dsimp only
        rw [writeBackPass2_apply M χ_cleared χ_final hcleared i (by omega) (M.globE i (by omega)),
          ite_eq_right hnot_lt, hcleared i (by omega)]
      | some c =>
        dsimp only
        rw [Function.update_self]
    · have hiff : (∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e) ↔
          (∃ j : ℕ, ∃ hj : j < i + 1, M.globE j (by omega) = e) := by
        constructor
        · rintro ⟨j, hj, hje⟩; exact ⟨j, by omega, hje⟩
        · rintro ⟨j, hj, hje⟩
          by_cases hji : j = i
          · subst hji; exact absurd hje.symm heq
          · exact ⟨j, by omega, hje⟩
      cases hval : χ_final (M.globE i (by omega)) with
      | none =>
        dsimp only
        rw [writeBackPass2_apply M χ_cleared χ_final hcleared i (by omega) e]
        by_cases hex : ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e
        · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
        · rw [ite_eq_right hex, ite_eq_right (mt hiff.mpr hex)]
      | some c =>
        dsimp only
        rw [Function.update_of_ne heq,
          writeBackPass2_apply M χ_cleared χ_final hcleared i (by omega) e]
        by_cases hex : ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e
        · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
        · rw [ite_eq_right hex, ite_eq_right (mt hiff.mpr hex)]

/-- Every intermediate coloring of Pass 2 is a sub-coloring of `χ_final`, hence preserves
`G.IsPartialColoring Δ` at every step, and at `i = M.K` equals `χ_final` everywhere. -/
theorem writeBackPass2_isPartial_and_full {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (M : PathUFMap n m) {χ_mid χ_final : Fin m → Option ℕ}
    (hfinal : G.IsPartialColoring Δ χ_final)
    (hagree_untracked : ∀ e : Fin m,
      (¬ ∃ j : ℕ, ∃ hj : j < M.K, M.globE j hj = e) → χ_mid e = χ_final e) :
    let χ_cleared := writeBackPass1 M χ_mid M.K le_rfl
    (∀ (i : ℕ) (hi : i ≤ M.K), G.IsPartialColoring Δ (writeBackPass2 M χ_cleared χ_final i hi)) ∧
    writeBackPass2 M χ_cleared χ_final M.K le_rfl = χ_final := by
  intro χ_cleared
  have hcleared : ∀ j (hj : j < M.K), χ_cleared (M.globE j hj) = none := by
    intro j hj
    dsimp only [χ_cleared]
    rw [writeBackPass1_apply]
    exact ite_eq_left ⟨j, hj, rfl⟩
  have hsub_final : ∀ (i : ℕ) (hi : i ≤ M.K) (e : Fin m) (c : ℕ),
      writeBackPass2 M χ_cleared χ_final i hi e = some c → χ_final e = some c := by
    intro i hi e c hc
    rw [writeBackPass2_apply M χ_cleared χ_final hcleared i hi e] at hc
    by_cases h1 : ∃ j : ℕ, ∃ hj : j < i, M.globE j (by omega) = e
    · rwa [ite_eq_left h1] at hc
    · rw [ite_eq_right h1] at hc
      dsimp only [χ_cleared] at hc
      rw [writeBackPass1_apply] at hc
      by_cases h2 : ∃ j : ℕ, ∃ hj : j < M.K, M.globE j hj = e
      · rw [ite_eq_left h2] at hc; simp at hc
      · rw [ite_eq_right h2] at hc
        rw [← hagree_untracked e h2]; exact hc
  refine ⟨fun i hi => ⟨fun e he c hc => hfinal.1 e he c (hsub_final i hi e c hc),
    fun e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂ =>
      hfinal.2 e₁ he₁ e₂ he₂ hne hadj c (hsub_final i hi e₁ c hc₁) (hsub_final i hi e₂ c hc₂)⟩, ?_⟩
  funext e
  rw [writeBackPass2_apply M χ_cleared χ_final hcleared M.K le_rfl e]
  by_cases h : ∃ j : ℕ, ∃ hj : j < M.K, M.globE j hj = e
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    dsimp only [χ_cleared]
    rw [writeBackPass1_apply, ite_eq_right h]
    exact hagree_untracked e h

/-- In one `forLoopStep` on `e ∈ st.Φ'`, any edge `f ∉ st.Φ'` with color `∉ {α, β}` keeps its
exact color. -/
theorem forLoopStep_untracked_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} {st : ForLoopState E} {e f : E}
    (he : e ∈ st.Φ') (hf_not_Phi : f ∉ st.Φ')
    (hf_not_ab : st.χ f ≠ some α ∧ st.χ f ≠ some β) :
    (forLoopStep G Δ α β st e).χ f = st.χ f ∧ f ∉ (forLoopStep G Δ α β st e).Φ' := by
  classical
  have hfe : f ≠ e := fun h => hf_not_Phi (h ▸ he)
  unfold forLoopStep
  dsimp only
  split_ifs with hpop h1 h2 <;> dsimp only
  · refine ⟨Function.update_of_ne hfe _ _, fun h => hf_not_Phi (Finset.mem_of_mem_erase h)⟩
  · refine ⟨Function.update_of_ne hfe _ _, fun h => hf_not_Phi (Finset.mem_of_mem_erase h)⟩
  · refine ⟨?_, fun h => hf_not_Phi (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)⟩
    rw [Function.update_of_ne hfe]
    unfold flipPath
    split_ifs with hmem
    · unfold swapColor
      cases hc : st.χ f with
      | none => rfl
      | some c =>
        have hcα : c ≠ α := fun h => hf_not_ab.1 (by rw [hc, h])
        have hcβ : c ≠ β := fun h => hf_not_ab.2 (by rw [hc, h])
        simp only [hcα, hcβ, ↓reduceIte]
    · rfl
  · exact ⟨rfl, fun h => hf_not_Phi (Finset.mem_of_mem_erase h)⟩

/-- Across the entire `forLoopRun`, any edge `f ∉ st.Φ'` with `st.χ f ∉ {some α, some β}` keeps
its exact color. -/
theorem forLoopRun_untracked_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {α β : ℕ} {f : E} :
    ∀ (st : ForLoopState E), f ∉ st.Φ' → st.χ f ≠ some α ∧ st.χ f ≠ some β →
      (forLoopRun G Δ ch α β st).χ f = st.χ f := by
  intro st
  induction hk : st.Φ'.card using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    intro hf hnot
    by_cases hne : st.Φ'.Nonempty
    · rw [forLoopRun_nonempty G Δ ch α β hne]
      set e := ch.pickPhi st.Φ' hne
      have he : e ∈ st.Φ' := ch.pickPhi_mem st.Φ' hne
      have hlt : (forLoopStep G Δ α β st e).Φ'.card < k := by
        rw [← hk]; exact forLoopStep_card_lt G Δ α β st he
      obtain ⟨hcol, hnotPhi⟩ := forLoopStep_untracked_eq (G := G) (Δ := Δ) (α := α) (β := β) he hf hnot
      have hnot' : (forLoopStep G Δ α β st e).χ f ≠ some α ∧
          (forLoopStep G Δ α β st e).χ f ≠ some β := by
        rw [hcol]; exact hnot
      exact (ih _ hlt _ rfl hnotPhi hnot').trans hcol
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [forLoopRun_empty G Δ ch α β hne]

/-! ### Uncolored edges outside `U` stay uncolored through `while` and `for` -/

/-- One `whileStep` on `e ∈ U` never colors an uncolored edge `f ∉ U`. -/
theorem whileStep_preserves_none_outside {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {st : BipExtState E} {e f : E}
    (hne : f ≠ e) (hnone : st.χ f = none) :
    (whileStep G Δ ch st e).state.χ f = none := by
  classical
  unfold whileStep
  dsimp only
  split_ifs <;> dsimp only
  · exact hnone
  · rw [Function.update_of_ne hne]; exact hnone
  · exact hnone
  · rw [flipPath_eq_none_iff, flipPath_eq_none_iff]; exact hnone

/-- Across `whileRunGen` over a matching `U`, any uncolored edge `f ∉ U` stays `none`. -/
theorem whileRunGen_preserves_none_outside {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {U : Finset E} {σ : Type*}
    {stFn : σ → BipExtState E} {chFn : σ → BipExtChoices G Δ} {stepFn : σ → E → σ}
    (hstep_eq : ∀ s e, stFn (stepFn s e) = (whileStep G Δ (chFn s) (stFn s) e).state)
    {f : E} (hfU : f ∉ U) :
    ∀ (t : ℕ) (s : σ) (seq : Fin t → E), (∀ i, seq i ∈ U) →
      (stFn s).χ f = none → (stFn (whileRunGen G Δ U stFn chFn stepFn t s seq).1).χ f = none
  | 0, _, _, _, hnone => hnone
  | t + 1, s, seq, hseq, hnone => by
    unfold whileRunGen
    by_cases hcond : whileCond U Δ (stFn s)
    · rw [ite_eq_left hcond]
      have hne : f ≠ seq 0 := fun h => hfU (h ▸ hseq 0)
      have hnone' : (stFn (stepFn s (seq 0))).χ f = none := by
        rw [hstep_eq]
        exact whileStep_preserves_none_outside hne hnone
      exact whileRunGen_preserves_none_outside hstep_eq hfU t (stepFn s (seq 0))
        (fun i => seq i.succ) (fun i => hseq i.succ) hnone'
    · rw [ite_eq_right hcond]; exact hnone

/-- Combined postcondition of one successful Lemma 3.2 run (`while` terminated + `for` finished):
extends `χ₀` to `S = stMid.C ∪ fRes.colored ⊆ U` with `|U| ≤ 20 * Δ * |S|`, `1 ≤ |S|`,
`∀ e ∈ U, fRes.χ e ≠ none ↔ e ∈ S`, and every uncolored edge outside `U` stays uncolored. -/
theorem while_for_extends_spec {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ} {stMid : BipExtState E}
    (hbip : G.toSimpleGraph.IsBipartite) (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ)
    (hinv : WhileInv G Δ U χ₀ α β stMid)
    (hterm : ¬ whileCond U Δ stMid)
    (hnone_out : ∀ f, f ∉ U → χ₀ f = none → stMid.χ f = none) :
    let fRes := forLoopRun G Δ ch α β (initForLoopState stMid)
    let S := stMid.C ∪ fRes.colored
    G.IsPartialColoring Δ fRes.χ ∧
    G.ExtendsTo Δ χ₀ fRes.χ S ∧
    S ⊆ U ∧
    U.card ≤ 20 * Δ * S.card ∧
    1 ≤ S.card ∧
    (∀ e ∈ U, fRes.χ e ≠ none ↔ e ∈ S) ∧
    (∀ f, f ∉ U → χ₀ f = none → fRes.χ f = none) := by
  have h37 := lemma_3_7 (ch := ch) hbip hU hα hβ hinv
  rcases h37 with ⟨hpart, hext_mid, hcol_sub, hhalf, _⟩
  set fRes := forLoopRun G Δ ch α β (initForLoopState stMid)
  set S := stMid.C ∪ fRes.colored
  have hS_sub : S ⊆ U := Finset.union_subset hinv.C_sub (hcol_sub.trans hinv.Phi_sub)
  have hdisj_CS : Disjoint stMid.C fRes.colored :=
    Finset.disjoint_of_subset_right hcol_sub hinv.disjoint.symm
  have hS_card : S.card = stMid.C.card + fRes.colored.card :=
    Finset.card_union_of_disjoint hdisj_CS
  have hge_target : U.card ≤ 10 * Δ * (stMid.Φ.card + stMid.C.card) := by
    unfold whileCond at hterm; omega
  have h2S : stMid.Φ.card + stMid.C.card ≤ 2 * S.card := by omega
  have hprog : U.card ≤ 20 * Δ * S.card := by
    calc U.card ≤ 10 * Δ * (stMid.Φ.card + stMid.C.card) := hge_target
      _ ≤ 10 * Δ * (2 * S.card) := Nat.mul_le_mul_left _ h2S
      _ = 20 * Δ * S.card := by ring
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hS0 : S.card = 0 := by omega
    rw [hS0, Nat.mul_zero] at hprog
    omega
  have hext : G.ExtendsTo Δ χ₀ fRes.χ S := by
    refine ⟨hpart, ?_, ?_⟩
    · intro e heS
      rcases Finset.mem_union.mp heS with hC | hF
      · exact hext_mid.2.2 e (hU.1 (hinv.C_sub hC)) (hinv.extends_init.2.1 e hC)
      · exact hext_mid.2.1 e hF
    · intro e heE hne
      exact hext_mid.2.2 e heE (hinv.extends_init.2.2 e heE hne)
  have hmem_S : ∀ e ∈ U, fRes.χ e ≠ none ↔ e ∈ S := by
    intro e heU
    constructor
    · intro hne
      by_cases hC : e ∈ stMid.C
      · exact Finset.mem_union_left _ hC
      · by_cases hF : e ∈ fRes.colored
        · exact Finset.mem_union_right _ hF
        · exfalso
          by_cases hPhi : e ∈ stMid.Φ
          · -- e ∈ stMid.Φ \ fRes.colored: was uncolored at initForLoopState, never colored by forLoop!
            have hmid_none : stMid.χ e = none := by
              by_contra h; exact hC ((hinv.C_eq e heU).mp h)
            -- Use `ForInv` or check: if `e ∉ fRes.colored`, could `forLoopRun` have colored `e`?
            -- Let's show `forLoopRun` only colors edges in `fRes.colored`!
            have hstill_none : fRes.χ e = none := by
              -- We prove directly below via induction on `forLoopRun`
              have haux : ∀ (st : ForLoopState E), e ∉ st.colored → st.χ e = none →
                  e ∉ (forLoopRun G Δ ch α β st).colored → (forLoopRun G Δ ch α β st).χ e = none := by
                intro st
                induction hk : st.Φ'.card using Nat.strong_induction_on generalizing st with
                | ind k ih =>
                  intro hnotC hst0 hnotF
                  by_cases hne' : st.Φ'.Nonempty
                  · rw [forLoopRun_nonempty G Δ ch α β hne'] at hnotF ⊢
                    set e' := ch.pickPhi st.Φ' hne'
                    have he' : e' ∈ st.Φ' := ch.pickPhi_mem st.Φ' hne'
                    have hlt : (forLoopStep G Δ α β st e').Φ'.card < k := by
                      rw [← hk]; exact forLoopStep_card_lt G Δ α β st he'
                    -- First show `e ∉ (forLoopStep ...).colored` (since `colored` only grows)
                    have hmono : ∀ (s : ForLoopState E), s.colored ⊆ (forLoopRun G Δ ch α β s).colored := by
                      intro s
                      induction hm : s.Φ'.card using Nat.strong_induction_on generalizing s with
                      | ind m ihm =>
                        by_cases hms : s.Φ'.Nonempty
                        · rw [forLoopRun_nonempty G Δ ch α β hms]
                          set x := ch.pickPhi s.Φ' hms
                          have hx := ch.pickPhi_mem s.Φ' hms
                          have hlt' : (forLoopStep G Δ α β s x).Φ'.card < m := by
                            rw [← hm]; exact forLoopStep_card_lt G Δ α β s hx
                          have hsub1 : s.colored ⊆ (forLoopStep G Δ α β s x).colored := by
                            classical
                            unfold forLoopStep; dsimp only
                            split_ifs <;> simp [Finset.subset_insert]
                          exact hsub1.trans (ihm _ hlt' _ rfl)
                        · rw [Finset.not_nonempty_iff_eq_empty] at hms
                          rw [forLoopRun_empty G Δ ch α β hms]
                    have hnotC' : e ∉ (forLoopStep G Δ α β st e').colored :=
                      fun h => hnotF (hmono _ h)
                    have hst0' : (forLoopStep G Δ α β st e').χ e = none := by
                      classical
                      unfold forLoopStep at hnotC' ⊢; dsimp only at hnotC' ⊢
                      split_ifs at hnotC' ⊢ with hpop h1 h2 <;> dsimp only at hnotC' ⊢
                      · have hee' : e ≠ e' := fun h => hnotC' (by simp [h])
                        rw [Function.update_of_ne hee']; exact hst0
                      · have hee' : e ≠ e' := fun h => hnotC' (by simp [h])
                        rw [Function.update_of_ne hee']; exact hst0
                      · have hee' : e ≠ e' := fun h => hnotC' (by simp [h])
                        rw [Function.update_of_ne hee', flipPath_eq_none_iff]; exact hst0
                      · exact hst0
                    exact ih _ hlt _ rfl hnotC' hst0' hnotF
                  · rw [Finset.not_nonempty_iff_eq_empty] at hne'
                    rw [forLoopRun_empty G Δ ch α β hne']
                    exact hst0
              exact haux (initForLoopState stMid) (by simp [initForLoopState]) hmid_none hF
            exact hne hstill_none
          · have hmid_none : stMid.χ e = none := by
              by_contra h; exact hC ((hinv.C_eq e heU).mp h)
            have heq := forLoopRun_untracked_eq (ch := ch) (α := α) (β := β) (f := e)
              (initForLoopState stMid) hPhi
              ⟨by simp [initForLoopState, hmid_none], by simp [initForLoopState, hmid_none]⟩
            exact hne (heq.trans hmid_none)
    · exact hext.2.1 e
  have hnone_final : ∀ f, f ∉ U → χ₀ f = none → fRes.χ f = none := by
    intro f hfU h0
    have hmid : stMid.χ f = none := hnone_out f hfU h0
    have hfPhi : f ∉ stMid.Φ := fun h => hfU (hinv.Phi_sub h)
    have heq := forLoopRun_untracked_eq (ch := ch) (α := α) (β := β) (f := f)
      (initForLoopState stMid) hfPhi
      ⟨by simp [initForLoopState, hmid], by simp [initForLoopState, hmid]⟩
    exact heq.trans hmid
  exact ⟨hpart, hext, hS_sub, hprog, hS_pos, hmem_S, hnone_final⟩

end Sec3

end Vizing
