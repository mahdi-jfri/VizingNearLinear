module

public import Mathlib.Basic.Real.Basic
public import Vizing.Bipartite.WhileCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of the for loop and single run of Algorithm 1: Lemmas 3.7 and 3.8

This file proves **Lemma 3.7** (`lm:forloop:bipartite`) and **Lemma 3.8**
(`lem:bipartite-before-last`) of Section 3 (`bipartite.tex`):

* `ForInv` and `forLoopStep_preserves_inv`: each iteration of the **for** loop (Lines 109–125)
  extends `χ` to one edge `e ∈ Φ'` (relying on bipartiteness via `end_ne_of_isBipartite` on
  Line 119) and removes at most one other edge `e' ∈ Φ' \ {e}` (Line 123).
* `lemma_3_7` (**Lemma 3.7**): the **for** loop extends `χ` to a subset `S ⊆ Φ` of size at least
  `|Φ| / 2` (`|Φ| ≤ 2 * |S|`), in at most `|Φ|` path-data-structure steps.
* `lemma_3_8_whileExpCost`: exact induction on the horizon `t : ℕ` showing
  `whileExpCost t (initState χ₀ α β) ≤ 34 * (m / Δ)` uniformly for all `t`, handling both
  `λ ≥ 10Δ` and `1 ≤ λ < 10Δ` via Lemma 3.6's combined `min(m / λ, m / Δ)` bound.
* `lemma_3_8` (**Lemma 3.8**): a single run of Algorithm 1 has expected total step count at most
  `41 * (m / Δ)` (for every horizon `t`), and whenever the **while** loop terminates, it extends
  `χ₀` to a subset `newlyColored ⊆ U` of size `20 * Δ * |newlyColored| ≥ λ` (and `≥ 1` when
  `λ ≥ 1`).
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-! ### Lemma 3.7 (`lm:forloop:bipartite`): the for loop colors at least half of `Φ` -/

/-- Loop invariant for the **for** loop of Algorithm 1 (Lines 109–125). -/
structure ForInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (Φ₀ : Finset E) (χ_mid : E → Option ℕ) (α β : ℕ) (st : ForLoopState E) : Prop where
  isPartial : G.IsPartialColoring Δ st.χ
  extends_mid : G.ExtendsTo Δ χ_mid st.χ st.colored
  Phi'_sub : st.Φ' ⊆ Φ₀
  colored_sub : st.colored ⊆ Φ₀
  disjoint : Disjoint st.Φ' st.colored
  Phi'_uncolored : ∀ e ∈ st.Φ', st.χ e = none
  Phi'_popular : ∀ e ∈ st.Φ', Popular G Δ st.χ α β e
  progress : Φ₀.card ≤ st.Φ'.card + 2 * st.colored.card
  steps_le : st.steps ≤ st.colored.card

/-- `ForInv` holds at the entry to the **for** loop (`initForLoopState stMid`, Line 109). -/
theorem forInv_init [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ : ℕ}
    {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ} {stMid : BipExtState E}
    (hinv : WhileInv G Δ U χ₀ α β stMid) :
    ForInv G Δ stMid.Φ stMid.χ α β (initForLoopState stMid) where
  isPartial := hinv.isPartial
  extends_mid := ⟨hinv.isPartial, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩
  Phi'_sub := Finset.Subset.rfl
  colored_sub := Finset.empty_subset _
  disjoint := Finset.disjoint_empty_right _
  Phi'_uncolored := fun e he => by
    by_contra hne
    have hC := (hinv.C_eq e (hinv.Phi_sub he)).mp hne
    exact Finset.disjoint_left.mp hinv.disjoint he hC
  Phi'_popular := hinv.Phi_popular
  progress := by simp [initForLoopState]
  steps_le := by simp [initForLoopState]

/-- One iteration of the **for** loop preserves `ForInv`. Bipartiteness of `G` is used here (and
nowhere else in Section 3) to guarantee that `P*_u` does not end at `v` (Line 119). -/
theorem forLoopStep_preserves_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {Φ₀ : Finset E} {χ_mid : E → Option ℕ} {α β : ℕ}
    {st : ForLoopState E}
    (hbip : G.toSimpleGraph.IsBipartite) (hΦ₀ : G.IsMatching Φ₀)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ)
    (hinv : ForInv G Δ Φ₀ χ_mid α β st) {e : E} (he : e ∈ st.Φ') :
    ForInv G Δ Φ₀ χ_mid α β (forLoopStep G Δ α β st e) := by
  classical
  have hpop : Popular G Δ st.χ α β e := hinv.Phi'_popular e he
  have heΦ₀ : e ∈ Φ₀ := hinv.Phi'_sub he
  have heE : e ∈ G.edges := hΦ₀.1 heΦ₀
  have he_notCol : e ∉ st.colored := Finset.disjoint_left.mp hinv.disjoint he
  have herase_card : (st.Φ'.erase e).card + 1 = st.Φ'.card := Finset.card_erase_add_one he
  have hcol_card : (insert e st.colored).card = st.colored.card + 1 :=
    Finset.card_insert_of_notMem he_notCol
  unfold forLoopStep
  dsimp only
  simp only [hpop, ↓reduceDIte]
  set u := hpop.choose
  set v := hpop.choose_spec.choose
  have huv_spec : G.ends e = s(u, v) ∧ α ∈ G.miss Δ st.χ u ∧ β ∈ G.miss Δ st.χ v :=
    hpop.choose_spec.choose_spec
  obtain ⟨hends, hαu, hβv⟩ := huv_spec
  split_ifs with hαboth hβboth
  · -- Line 115 (color `α` missing at both `u` and `v`)
    have hpart' := hinv.isPartial.update_some heE hends hαboth.1 hαboth.2
    refine {
      isPartial := hpart'
      extends_mid := ?_
      Phi'_sub := (Finset.erase_subset e st.Φ').trans hinv.Phi'_sub
      colored_sub := Finset.insert_subset heΦ₀ hinv.colored_sub
      disjoint := Finset.disjoint_insert_right.mpr
        ⟨Finset.notMem_erase e st.Φ', Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hinv.disjoint⟩
      Phi'_uncolored := ?_
      Phi'_popular := ?_
      progress := by dsimp only; have := hinv.progress; omega
      steps_le := by dsimp only; have := hinv.steps_le; omega }
    · refine ⟨hpart', ?_, ?_⟩
      · intro f hf
        dsimp only at hf ⊢
        rw [Finset.mem_insert] at hf
        rcases hf with rfl | hf
        · simp
        · have hfe : f ≠ e := fun h => he_notCol (h ▸ hf)
          rw [Function.update_of_ne hfe]
          exact hinv.extends_mid.2.1 f hf
      · intro f hf hne
        dsimp only
        by_cases hfe : f = e
        · subst hfe; simp
        · rw [Function.update_of_ne hfe]
          exact hinv.extends_mid.2.2 f hf hne
    · intro f hf
      dsimp only at hf ⊢
      have hf' := Finset.mem_erase.mp hf
      rw [Function.update_of_ne hf'.1]
      exact hinv.Phi'_uncolored f hf'.2
    · intro f hf
      dsimp only at hf ⊢
      have hf' := Finset.mem_erase.mp hf
      obtain ⟨u', v', hf_ends, hu'α, hv'β⟩ := hinv.Phi'_popular f hf'.2
      have hu'_not : u' ∉ G.ends e :=
        hΦ₀.2 f (hinv.Phi'_sub hf'.2) e heΦ₀ hf'.1 u' (by rw [hf_ends]; exact Sym2.mem_mk_left _ _)
      have hv'_not : v' ∉ G.ends e :=
        hΦ₀.2 f (hinv.Phi'_sub hf'.2) e heΦ₀ hf'.1 v' (by rw [hf_ends]; exact Sym2.mem_mk_right _ _)
      exact ⟨u', v', hf_ends, by rwa [miss_update_of_not_mem hu'_not],
        by rwa [miss_update_of_not_mem hv'_not]⟩
  · -- Line 115 (color `β` missing at both `u` and `v`)
    have hpart' := hinv.isPartial.update_some heE hends hβboth.1 hβboth.2
    refine {
      isPartial := hpart'
      extends_mid := ?_
      Phi'_sub := (Finset.erase_subset e st.Φ').trans hinv.Phi'_sub
      colored_sub := Finset.insert_subset heΦ₀ hinv.colored_sub
      disjoint := Finset.disjoint_insert_right.mpr
        ⟨Finset.notMem_erase e st.Φ', Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hinv.disjoint⟩
      Phi'_uncolored := ?_
      Phi'_popular := ?_
      progress := by dsimp only; have := hinv.progress; omega
      steps_le := by dsimp only; have := hinv.steps_le; omega }
    · refine ⟨hpart', ?_, ?_⟩
      · intro f hf
        dsimp only at hf ⊢
        rw [Finset.mem_insert] at hf
        rcases hf with rfl | hf
        · simp
        · have hfe : f ≠ e := fun h => he_notCol (h ▸ hf)
          rw [Function.update_of_ne hfe]
          exact hinv.extends_mid.2.1 f hf
      · intro f hf hne
        dsimp only
        by_cases hfe : f = e
        · subst hfe; simp
        · rw [Function.update_of_ne hfe]
          exact hinv.extends_mid.2.2 f hf hne
    · intro f hf
      dsimp only at hf ⊢
      have hf' := Finset.mem_erase.mp hf
      rw [Function.update_of_ne hf'.1]
      exact hinv.Phi'_uncolored f hf'.2
    · intro f hf
      dsimp only at hf ⊢
      have hf' := Finset.mem_erase.mp hf
      obtain ⟨u', v', hf_ends, hu'α, hv'β⟩ := hinv.Phi'_popular f hf'.2
      have hu'_not : u' ∉ G.ends e :=
        hΦ₀.2 f (hinv.Phi'_sub hf'.2) e heΦ₀ hf'.1 u' (by rw [hf_ends]; exact Sym2.mem_mk_left _ _)
      have hv'_not : v' ∉ G.ends e :=
        hΦ₀.2 f (hinv.Phi'_sub hf'.2) e heΦ₀ hf'.1 v' (by rw [hf_ends]; exact Sym2.mem_mk_right _ _)
      exact ⟨u', v', hf_ends, by rwa [miss_update_of_not_mem hu'_not],
        by rwa [miss_update_of_not_mem hv'_not]⟩
  · -- Lines 118–124: flip `P*_u`, color `e` with `β`, remove at most one edge incident to `z`.
    set Pu := G.maxAltPath Δ st.χ α β u
    set z := G.maxAltPathEnd Δ st.χ α β u
    have hPu : G.IsMaxAltPathFrom Δ st.χ α β u z Pu :=
      G.maxAltPath_spec hinv.isPartial hα hβ (Or.inl hαu)
    -- Line 119: since `G` is bipartite, `P*_u` does not end at `v`.
    have hz_ne_v : z ≠ v := hPu.end_ne_of_isBipartite hbip heE hends hαu hβv
    have hu_ne_v : u ≠ v := G.ne_of_ends_eq heE hends
    set χ₁ := flipPath st.χ α β Pu
    have hpart₁ : G.IsPartialColoring Δ χ₁ := hPu.flipPath_isPartialColoring hinv.isPartial hα hβ
    have hβu₁ : β ∈ G.miss Δ χ₁ u := hPu.miss_flipPath_start_mem_right hinv.isPartial hβ hαu
    have hβv₁ : β ∈ G.miss Δ χ₁ v := by
      rw [hPu.miss_flipPath_of_ne hu_ne_v.symm hz_ne_v.symm]; exact hβv
    have hpart₂ : G.IsPartialColoring Δ (Function.update χ₁ e (some β)) :=
      hpart₁.update_some heE hends hβu₁ hβv₁
    -- At most one edge of `st.Φ'.erase e` is incident to `z` (since `Φ₀` is a matching).
    have hblocked_le : ((st.Φ'.erase e).filter fun e' => z ∈ G.ends e').card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      exact hΦ₀.eq_of_mem_ends (hinv.Phi'_sub (Finset.mem_of_mem_erase h1'.1))
        (hinv.Phi'_sub (Finset.mem_of_mem_erase h2'.1)) h1'.2 h2'.2
    have hfilter_sum : ((st.Φ'.erase e).filter fun e' => z ∈ G.ends e').card +
        ((st.Φ'.erase e).filter fun e' => z ∉ G.ends e').card = (st.Φ'.erase e).card :=
      Finset.card_filter_add_card_filter_not _
    refine {
      isPartial := hpart₂
      extends_mid := ?_
      Phi'_sub := ((Finset.filter_subset _ _).trans (Finset.erase_subset e st.Φ')).trans hinv.Phi'_sub
      colored_sub := Finset.insert_subset heΦ₀ hinv.colored_sub
      disjoint := Finset.disjoint_insert_right.mpr
        ⟨fun h => (Finset.notMem_erase e st.Φ') (Finset.mem_filter.mp h).1,
         Finset.disjoint_of_subset_left
           ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) hinv.disjoint⟩
      Phi'_uncolored := ?_
      Phi'_popular := ?_
      progress := by dsimp only; have := hinv.progress; omega
      steps_le := by dsimp only; have := hinv.steps_le; omega }
    · refine ⟨hpart₂, ?_, ?_⟩
      · intro f hf
        dsimp only at hf ⊢
        rw [Finset.mem_insert] at hf
        rcases hf with rfl | hf
        · simp
        · have hfe : f ≠ e := fun h => he_notCol (h ▸ hf)
          rw [Function.update_of_ne hfe, ne_eq, flipPath_eq_none_iff]
          exact hinv.extends_mid.2.1 f hf
      · intro f hf hne
        dsimp only
        by_cases hfe : f = e
        · subst hfe; simp
        · rw [Function.update_of_ne hfe, ne_eq, flipPath_eq_none_iff]
          exact hinv.extends_mid.2.2 f hf hne
    · intro f hf
      dsimp only at hf ⊢
      have hf_f := Finset.mem_filter.mp hf
      have hf_er := Finset.mem_erase.mp hf_f.1
      rw [Function.update_of_ne hf_er.1, flipPath_eq_none_iff]
      exact hinv.Phi'_uncolored f hf_er.2
    · intro f hf
      dsimp only at hf ⊢
      have hf_f := Finset.mem_filter.mp hf
      have hf_er := Finset.mem_erase.mp hf_f.1
      have hz_not : z ∉ G.ends f := hf_f.2
      obtain ⟨u', v', hf_ends, hu'α, hv'β⟩ := hinv.Phi'_popular f hf_er.2
      have hu'_mem_f : u' ∈ G.ends f := by rw [hf_ends]; exact Sym2.mem_mk_left _ _
      have hv'_mem_f : v' ∈ G.ends f := by rw [hf_ends]; exact Sym2.mem_mk_right _ _
      have hu_mem_e : u ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
      have hu'_not_e : u' ∉ G.ends e := hΦ₀.2 f (hinv.Phi'_sub hf_er.2) e heΦ₀ hf_er.1 u' hu'_mem_f
      have hv'_not_e : v' ∉ G.ends e := hΦ₀.2 f (hinv.Phi'_sub hf_er.2) e heΦ₀ hf_er.1 v' hv'_mem_f
      have hu'_ne_u : u' ≠ u := fun h => hu'_not_e (h ▸ hu_mem_e)
      have hv'_ne_u : v' ≠ u := fun h => hv'_not_e (h ▸ hu_mem_e)
      have hu'_ne_z : u' ≠ z := fun h => hz_not (h ▸ hu'_mem_f)
      have hv'_ne_z : v' ≠ z := fun h => hz_not (h ▸ hv'_mem_f)
      refine ⟨u', v', hf_ends, ?_, ?_⟩
      · rw [miss_update_of_not_mem hu'_not_e, hPu.miss_flipPath_of_ne hu'_ne_u hu'_ne_z]; exact hu'α
      · rw [miss_update_of_not_mem hv'_not_e, hPu.miss_flipPath_of_ne hv'_ne_u hv'_ne_z]; exact hv'β

/-- Strong-induction invariant preservation for `forLoopRun`. -/
private theorem forLoopRun_preserves_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {Φ₀ : Finset E}
    {χ_mid : E → Option ℕ} {α β : ℕ}
    (hbip : G.toSimpleGraph.IsBipartite) (hΦ₀ : G.IsMatching Φ₀)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) :
    ∀ (n : ℕ) (st : ForLoopState E), st.Φ'.card ≤ n →
      ForInv G Δ Φ₀ χ_mid α β st →
      let res := forLoopRun G Δ ch α β st
      ForInv G Δ Φ₀ χ_mid α β res ∧ res.Φ' = ∅
  | 0, st, hle, hinv => by
    have hempty : st.Φ' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have hnot : ¬ st.Φ'.Nonempty := by simp [hempty]
    unfold forLoopRun
    simp only [hnot, ↓reduceDIte]
    exact ⟨hinv, hempty⟩
  | n + 1, st, hle, hinv => by
    unfold forLoopRun
    by_cases hne : st.Φ'.Nonempty
    · simp only [hne, ↓reduceDIte]
      have he := ch.pickPhi_mem st.Φ' hne
      have hlt := forLoopStep_card_lt G Δ α β st he
      have hinv' := forLoopStep_preserves_inv hbip hΦ₀ hα hβ hinv he
      exact forLoopRun_preserves_inv hbip hΦ₀ hα hβ n (forLoopStep G Δ α β st (ch.pickPhi st.Φ' hne))
        (by omega) hinv'
    · simp only [hne, ↓reduceDIte]
      exact ⟨hinv, Finset.not_nonempty_iff_eq_empty.mp hne⟩

/-- **Lemma 3.7** (Section 3, `lm:forloop:bipartite`): the **for** loop in Lines 109–125 extends
the coloring `χ` to at least half of the edges in `Φ` (`|Φ| ≤ 2 * |colored|`), in at most `|Φ|`
path-data-structure steps. -/
theorem lemma_3_7 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ} {stMid : BipExtState E}
    (hbip : G.toSimpleGraph.IsBipartite) (hU : G.IsMatching U)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ)
    (hinv : WhileInv G Δ U χ₀ α β stMid) :
    let fRes := forLoopRun G Δ ch α β (initForLoopState stMid)
    G.IsPartialColoring Δ fRes.χ ∧
    G.ExtendsTo Δ stMid.χ fRes.χ fRes.colored ∧
    fRes.colored ⊆ stMid.Φ ∧
    stMid.Φ.card ≤ 2 * fRes.colored.card ∧
    fRes.steps ≤ stMid.Φ.card := by
  have hΦ₀ : G.IsMatching stMid.Φ := hU.subset hinv.Phi_sub
  obtain ⟨hfInv, hfEmpty⟩ := forLoopRun_preserves_inv (ch := ch) hbip hΦ₀ hα hβ
    stMid.Φ.card (initForLoopState stMid) le_rfl (forInv_init hinv)
  refine ⟨hfInv.isPartial, hfInv.extends_mid, hfInv.colored_sub, ?_, ?_⟩
  · have hp := hfInv.progress
    rw [hfEmpty, Finset.card_empty, zero_add] at hp
    exact hp
  · exact le_trans hfInv.steps_le (Finset.card_le_card hfInv.colored_sub)

/-! ### Lemma 3.8 (`lem:bipartite-before-last`): expected time and newly colored edges -/

/-- Inductive expected-time bound for the **while** loop of Algorithm 1 (Lemma 3.8, while-loop
recurrence): for every horizon `t : ℕ` and every valid state `st` with `k = |Φ| + |C|`,
`whileExpCost t st ≤ 2 * (K - k) * B_iter`, where `K = ⌈λ / (10Δ)⌉` and
`B_iter = 17 * min(m / λ, m / Δ)`. -/
theorem lemma_3_8_whileExpCost_state [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) :
    ∀ (t : ℕ) (st : BipExtState E),
      WhileInv G Δ U χ₀ α β st →
      whileExpCost G Δ ch U t st ≤
        2 * ((whileTarget U.card Δ - (st.Φ.card + st.C.card) : ℕ) : ℝ) *
          (17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)))
  | 0, st, _ => by
    simp only [whileExpCost]
    have hB : (0 : ℝ) ≤ 17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) := by
      have h1 : (0 : ℝ) ≤ (G.edges.card : ℝ) / (U.card : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (G.edges.card : ℝ) / (Δ : ℝ) := by positivity
      have hm : (0 : ℝ) ≤ min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) :=
        le_min h1 h2
      linarith
    positivity
  | t + 1, st, hinv => by
    set B : ℝ := 17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ))
    have hB_nonneg : 0 ≤ B := by
      have h1 : (0 : ℝ) ≤ (G.edges.card : ℝ) / (U.card : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (G.edges.card : ℝ) / (Δ : ℝ) := by positivity
      have hm := le_min h1 h2
      dsimp only [B]; linarith
    unfold whileExpCost
    by_cases hc : whileCond U Δ st
    · simp only [hc, ↓reduceIte]
      have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
      have hα := hlc.1
      have hβ := hlc.2.1
      have hαβ := hlc.2.2.1
      have h35 := lemma_3_5 (ch := ch) hΔ_pos hΔ hU hα hβ hαβ hinv hc
      have h36 := (lemma_3_6 (ch := ch) hΔ_pos hΔ hΔ_le_m hU hU_pos hlc hinv).2.2.2.2
      have hlt_K : st.Φ.card + st.C.card < whileTarget U.card Δ :=
        (whileCond_iff_lt_whileTarget hΔ_pos st).mp hc
      set R : ℕ := whileTarget U.card Δ - (st.Φ.card + st.C.card)
      have hR_pos : 1 ≤ R := by omega
      -- Split the sum over `U` into step cost + next-state expected cost (good vs bad edges).
      rw [Finset.sum_add_distrib, mul_add]
      have hstep_avg : (1 / (U.card : ℝ)) * ∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ) ≤ B := by
        rw [one_div_mul_eq_div]; exact h36
      have hnext_split :
          ∑ e ∈ U, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state =
          ∑ e ∈ goodEdges G Δ ch U st, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state +
          ∑ e ∈ badEdges G Δ ch U st, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state := by
        unfold goodEdges badEdges
        have h := Finset.sum_filter_add_sum_filter_not U
          (fun e => (whileStep G Δ ch st e).succeeded = true)
          (fun e => whileExpCost G Δ ch U t (whileStep G Δ ch st e).state)
        simpa only [Bool.not_eq_true] using h.symm
      have hgood_bound :
          ∑ e ∈ goodEdges G Δ ch U st, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state ≤
          ((goodEdges G Δ ch U st).card : ℝ) * (2 * ((R : ℝ) - 1) * B) := by
        calc ∑ e ∈ goodEdges G Δ ch U st, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state
            ≤ ∑ _e ∈ goodEdges G Δ ch U st, (2 * ((R : ℝ) - 1) * B) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hf := Finset.mem_filter.mp he
              have hstep := whileStep_preserves_inv (ch := ch) hΔ_pos hΔ hU hα hβ hαβ hinv hc hf.1
              have hih := lemma_3_8_whileExpCost_state (ch := ch) hΔ_pos hΔ hΔ_le_m hU hU_pos hlc
                t (whileStep G Δ ch st e).state hstep.1
              have hsz := hstep.2.1 hf.2
              have hsub_nat : whileTarget U.card Δ -
                  ((whileStep G Δ ch st e).state.Φ.card + (whileStep G Δ ch st e).state.C.card) =
                  R - 1 := by omega
              rw [hsub_nat, Nat.cast_sub hR_pos, Nat.cast_one] at hih
              exact hih
          _ = ((goodEdges G Δ ch U st).card : ℝ) * (2 * ((R : ℝ) - 1) * B) := by simp
      have hbad_bound :
          ∑ e ∈ badEdges G Δ ch U st, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state ≤
          ((badEdges G Δ ch U st).card : ℝ) * (2 * (R : ℝ) * B) := by
        calc ∑ e ∈ badEdges G Δ ch U st, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state
            ≤ ∑ _e ∈ badEdges G Δ ch U st, (2 * (R : ℝ) * B) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hf := Finset.mem_filter.mp he
              have hst_eq := whileStep_failed_state G Δ ch st e hf.2
              rw [hst_eq]
              exact lemma_3_8_whileExpCost_state (ch := ch) hΔ_pos hΔ hΔ_le_m hU hU_pos hlc
                t st hinv
          _ = ((badEdges G Δ ch U st).card : ℝ) * (2 * (R : ℝ) * B) := by simp
      have hpart_gb : ((goodEdges G Δ ch U st).card : ℝ) + ((badEdges G Δ ch U st).card : ℝ) =
          (U.card : ℝ) := by
        have hnat : (goodEdges G Δ ch U st).card + (badEdges G Δ ch U st).card = U.card := by
          unfold goodEdges badEdges
          have h := Finset.card_filter_add_card_filter_not (s := U)
            (p := fun e => (whileStep G Δ ch st e).succeeded = true)
          simpa only [Bool.not_eq_true] using h
        exact_mod_cast hnat
      have hgood_half : (U.card : ℝ) ≤ 2 * ((goodEdges G Δ ch U st).card : ℝ) := by
        exact_mod_cast h35.2.2
      have hnext_sum :
          ∑ e ∈ U, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state ≤
          (U.card : ℝ) * (2 * (R : ℝ) * B) - (U.card : ℝ) * B := by
        have h1 : ∑ e ∈ U, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state ≤
            ((goodEdges G Δ ch U st).card : ℝ) * (2 * ((R : ℝ) - 1) * B) +
            ((badEdges G Δ ch U st).card : ℝ) * (2 * (R : ℝ) * B) := by
          rw [hnext_split]; linarith
        have h2 : ((goodEdges G Δ ch U st).card : ℝ) * (2 * ((R : ℝ) - 1) * B) +
            ((badEdges G Δ ch U st).card : ℝ) * (2 * (R : ℝ) * B) =
            (U.card : ℝ) * (2 * (R : ℝ) * B) - (2 * ((goodEdges G Δ ch U st).card : ℝ)) * B := by
          rw [← hpart_gb]; ring
        have h3 : (U.card : ℝ) * B ≤ (2 * ((goodEdges G Δ ch U st).card : ℝ)) * B :=
          mul_le_mul_of_nonneg_right hgood_half hB_nonneg
        linarith
      have hnext_avg :
          (1 / (U.card : ℝ)) * ∑ e ∈ U, whileExpCost G Δ ch U t (whileStep G Δ ch st e).state ≤
          2 * (R : ℝ) * B - B := by
        have hmul := mul_le_mul_of_nonneg_left hnext_sum (by positivity : (0 : ℝ) ≤ 1 / (U.card : ℝ))
        have heq : (1 / (U.card : ℝ)) * ((U.card : ℝ) * (2 * (R : ℝ) * B) - (U.card : ℝ) * B) =
            2 * (R : ℝ) * B - B := by
          field_simp [ne_of_gt hUposR]
        linarith
      linarith
    · simp only [hc, ↓reduceIte]
      positivity

/-- Expected **while**-loop step count from `initState χ₀ α β` is at most `34 * (m / Δ)` for
every horizon `t : ℕ`, handling both `λ ≥ 10Δ` and `1 ≤ λ < 10Δ`.

Departure from the paper: For `1 ≤ λ < 10Δ`, the proof of Lemma 3.8 (`bipartite.tex:213-217`) writes
`T(0) ≤ (λ / (10Δ)) · Õ(m/λ) = Õ(m/Δ)` without the ceiling `⌈λ / (10Δ)⌉ = 1`, where Lemma 3.6's
`Õ(m/λ)` bound alone gives `Õ(m)`. We close this case using the deterministic `O(m/Δ)` per-iteration
bound from Claim 3.3 (proved in `lemma_3_6`), giving `17 · min(m/λ, m/Δ)` per iteration and at most
`34 * (m / Δ)` in total. See `corrections/paper.md`, "Lemma 3.8, the while loop when `λ < 10Δ`". -/
theorem lemma_3_8_whileExpCost [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) (t : ℕ) :
    whileExpCost G Δ ch U t (initState χ₀ α β) ≤ 34 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
  have hbound := lemma_3_8_whileExpCost_state (ch := ch) hΔ_pos hΔ hΔ_le_m hU hU_pos hlc
    t (initState χ₀ α β) (whileInv_init hχ₀ hU_uncol)
  have hPhi0 : (initState χ₀ α β).Φ.card + (initState χ₀ α β).C.card = 0 := by
    simp [initState]
  rw [hPhi0, Nat.sub_zero] at hbound
  have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
  have hΔposR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  have hm_nonneg : (0 : ℝ) ≤ (G.edges.card : ℝ) := Nat.cast_nonneg _
  by_cases hbig : 10 * Δ ≤ U.card
  · -- Regime `λ ≥ 10Δ`: `5 * Δ * K ≤ λ`, use the `m / λ` branch of `min`.
    have hK : (5 * Δ * whileTarget U.card Δ : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast mul_whileTarget_le hΔ_pos hbig
    have hmin_le : min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) ≤
        (G.edges.card : ℝ) / (U.card : ℝ) := min_le_left _ _
    have hK_le : (whileTarget U.card Δ : ℝ) ≤ (U.card : ℝ) / (5 * (Δ : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (Δ : ℝ))]
      linarith
    have h1 : 2 * (whileTarget U.card Δ : ℝ) * (17 * ((G.edges.card : ℝ) / (U.card : ℝ))) ≤
        (34 / 5 : ℝ) * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hK_le
        (by positivity : (0 : ℝ) ≤ 34 * ((G.edges.card : ℝ) / (U.card : ℝ)))
      have heq1 : (whileTarget U.card Δ : ℝ) * (34 * ((G.edges.card : ℝ) / (U.card : ℝ))) =
          2 * (whileTarget U.card Δ : ℝ) * (17 * ((G.edges.card : ℝ) / (U.card : ℝ))) := by ring
      have heq2 : ((U.card : ℝ) / (5 * (Δ : ℝ))) * (34 * ((G.edges.card : ℝ) / (U.card : ℝ))) =
          (34 / 5 : ℝ) * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
        field_simp [ne_of_gt hUposR, ne_of_gt hΔposR]
      linarith
    have h2 : 2 * (whileTarget U.card Δ : ℝ) *
        (17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ))) ≤
        2 * (whileTarget U.card Δ : ℝ) * (17 * ((G.edges.card : ℝ) / (U.card : ℝ))) := by
      have hnonneg : (0 : ℝ) ≤ 2 * (whileTarget U.card Δ : ℝ) * 17 := by positivity
      have := mul_le_mul_of_nonneg_left hmin_le hnonneg
      linarith
    have h3 : (34 / 5 : ℝ) * ((G.edges.card : ℝ) / (Δ : ℝ)) ≤ 34 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
      have : (0 : ℝ) ≤ (G.edges.card : ℝ) / (Δ : ℝ) := by positivity
      linarith
    linarith
  · -- Regime `1 ≤ λ < 10Δ`: `K = 1`, use the `m / Δ` branch of `min`.
    have hK1 : whileTarget U.card Δ = 1 := whileTarget_eq_one_of_lt hΔ_pos hU_pos (by omega)
    rw [hK1, Nat.cast_one] at hbound
    have hmin_le : min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) ≤
        (G.edges.card : ℝ) / (Δ : ℝ) := min_le_right _ _
    linarith

/-- **Lemma 3.8** (Section 3, `lem:bipartite-before-last`): Algorithm 1 (`bipartiteExtensionRun`):
1. For every sequence `seq : Fin t → U`, its **for**-loop phase takes at most `6 * m / Δ` steps
   (`Δ * forSteps ≤ 6 * m`);
2. Whenever the **while** loop terminates (`terminated = true`), Algorithm 1 produces a partial
   `Δ`-edge coloring extending `χ₀` to `newlyColored ⊆ U` with `U.card ≤ 20 * Δ * newlyColored.card`
   (and `1 ≤ newlyColored.card` since `1 ≤ U.card`);
3. Averaged over uniform draws `seq : Fin t → U`, the expected total step count of Algorithm 1 is
   at most `41 * (m / Δ)` for every horizon `t : ℕ`.

For the **for** loop (`bipartite.tex:219`), walking `P*_u` edge by edge can take `Θ((m / Δ)²)`
steps because Line 120 merges `{α, β}`-paths; the paper's "straightforward" `Õ(m / Δ)`
implementation needs a data structure that flips a whole `{α, β}`-path at once (such as balanced
search trees with lazy flip flags or a union-find storing path endpoints and flip parity). Here
`forSteps` counts `abSetup` plus one path-data-structure step per iteration.

Departure from the paper: For `1 ≤ λ < 10Δ`, the proof of Lemma 3.8 (`bipartite.tex:213-217`) writes
`T(0) ≤ (λ / (10Δ)) · Õ(m/λ) = Õ(m/Δ)` without rounding `⌈λ / (10Δ)⌉ = 1`; we close this case using
the deterministic `O(m/Δ)` bound on each iteration from Claim 3.3 (proved in `lemma_3_6`). See
`corrections/paper.md`, "Lemma 3.8, the while loop when `λ < 10Δ`". -/
theorem lemma_3_8 [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hbip : G.toSimpleGraph.IsBipartite)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) (t : ℕ) :
    -- (1) Deterministic for-loop step bound for every draw sequence
    (∀ seq : Fin t → U,
      Δ * (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).forSteps ≤
        6 * G.edges.card) ∧
    -- (2) Correctness and `Ω(λ / Δ)` extension count whenever the while loop terminates
    (∀ seq : Fin t → U,
      let out := bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)
      out.terminated = true →
        G.IsPartialColoring Δ out.χ ∧
        G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
        out.newlyColored ⊆ U ∧
        U.card ≤ 20 * Δ * out.newlyColored.card ∧
        1 ≤ out.newlyColored.card) ∧
    -- (3) Exact expected total step count `≤ 41 * (m / Δ)` over uniform `seq : Fin t → U`
    (∑ seq : Fin t → U,
      ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps : ℝ)) /
        (U.card : ℝ) ^ t ≤
      41 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
  have hα := hlc.1
  have hβ := hlc.2.1
  have hαβ := hlc.2.2.1
  -- Reusable bound `Δ * whileTarget U.card Δ ≤ 2 * m`
  have htarget_mul : Δ * whileTarget U.card Δ ≤ 2 * G.edges.card := by
    have hpos : 1 ≤ whileTarget U.card Δ := whileTarget_pos hΔ_pos hU_pos
    have hlt : 10 * Δ * (whileTarget U.card Δ - 1) < U.card :=
      (lt_whileTarget_iff hΔ_pos).mp (by omega)
    have hUle : U.card ≤ G.edges.card := hU.card_le_edges
    have hmul : Δ * whileTarget U.card Δ = Δ * (whileTarget U.card Δ - 1) + Δ := by
      have : whileTarget U.card Δ = (whileTarget U.card Δ - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
    have h10 : 10 * (Δ * (whileTarget U.card Δ - 1)) = 10 * Δ * (whileTarget U.card Δ - 1) := by
      ring
    omega
  -- (1) Deterministic for-loop step bound
  have hfor_bound : ∀ seq : Fin t → U,
      Δ * (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).forSteps ≤
        6 * G.edges.card := by
    intro seq
    have hw := whileRun_preserves_inv (ch := ch) hΔ_pos hΔ hU hα hβ hαβ t (initState χ₀ α β)
      (fun i => (seq i).1) (whileInv_init hχ₀ hU_uncol) (fun i => (seq i).2)
    have h33 := claim_3_3 hΔ_pos hΔ_le_m hU hlc hw.1
    have h37 := lemma_3_7 (ch := ch) hbip hU hα hβ hw.1
    have hPhi_le : (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).1.Φ.card ≤
        whileTarget U.card Δ := le_trans (Nat.le_add_right _ _) hw.1.size_le
    have hfsteps_le : (forLoopRun G Δ ch α β
        (initForLoopState (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).1)).steps ≤
        whileTarget U.card Δ := le_trans h37.2.2.2.2 hPhi_le
    have hmul_f : Δ * (forLoopRun G Δ ch α β
        (initForLoopState (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).1)).steps ≤
        2 * G.edges.card := le_trans (Nat.mul_le_mul_left Δ hfsteps_le) htarget_mul
    unfold bipartiteExtensionRun
    dsimp only
    rw [Nat.mul_add]
    omega
  -- (2) Correctness and `Ω(λ / Δ)` extension count on termination
  have hcorrect : ∀ seq : Fin t → U,
      let out := bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)
      out.terminated = true →
        G.IsPartialColoring Δ out.χ ∧
        G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
        out.newlyColored ⊆ U ∧
        U.card ≤ 20 * Δ * out.newlyColored.card ∧
        1 ≤ out.newlyColored.card := by
    intro seq out hterm
    have hw := whileRun_preserves_inv (ch := ch) hΔ_pos hΔ hU hα hβ hαβ t (initState χ₀ α β)
      (fun i => (seq i).1) (whileInv_init hχ₀ hU_uncol) (fun i => (seq i).2)
    set stMid := (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).1
    have hnot_cond : ¬ whileCond U Δ stMid := hw.2 hterm
    have h37 := lemma_3_7 (ch := ch) hbip hU hα hβ hw.1
    set fRes := forLoopRun G Δ ch α β (initForLoopState stMid)
    have hdisj : Disjoint stMid.C fRes.colored :=
      Finset.disjoint_of_subset_right h37.2.2.1 hw.1.disjoint.symm
    have hcard_new : (stMid.C ∪ fRes.colored).card = stMid.C.card + fRes.colored.card :=
      Finset.card_union_of_disjoint hdisj
    have hC_sub_E : stMid.C ⊆ G.edges := hw.1.C_sub.trans hU.1
    have hext : G.ExtendsTo Δ χ₀ fRes.χ (stMid.C ∪ fRes.colored) :=
      hw.1.extends_init.trans hC_sub_E h37.2.1
    have hsub_U : stMid.C ∪ fRes.colored ⊆ U :=
      Finset.union_subset hw.1.C_sub (h37.2.2.1.trans hw.1.Phi_sub)
    have hge_U : U.card ≤ 10 * Δ * (stMid.Φ.card + stMid.C.card) := by
      unfold whileCond at hnot_cond; omega
    have h20 : U.card ≤ 20 * Δ * (stMid.C ∪ fRes.colored).card := by
      have hhalf : stMid.Φ.card ≤ 2 * fRes.colored.card := h37.2.2.2.1
      have hsum_le : stMid.Φ.card + stMid.C.card ≤ 2 * (stMid.C ∪ fRes.colored).card := by omega
      calc U.card ≤ 10 * Δ * (stMid.Φ.card + stMid.C.card) := hge_U
        _ ≤ 10 * Δ * (2 * (stMid.C ∪ fRes.colored).card) := Nat.mul_le_mul_left _ hsum_le
        _ = 20 * Δ * (stMid.C ∪ fRes.colored).card := by ring
    have hpos_new : 1 ≤ (stMid.C ∪ fRes.colored).card := by
      by_contra h0
      have hzero : (stMid.C ∪ fRes.colored).card = 0 := by omega
      rw [hzero, Nat.mul_zero] at h20
      omega
    exact ⟨h37.1, hext, hsub_U, h20, hpos_new⟩
  -- (3) Expected total step count `≤ 41 * (m / Δ)`
  have hexp : (∑ seq : Fin t → U,
      ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps : ℝ)) /
        (U.card : ℝ) ^ t ≤
      41 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
    have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
    have hpow_pos : (0 : ℝ) < (U.card : ℝ) ^ t := pow_pos hUposR t
    have hΔposR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
    have h1_le : (1 : ℝ) ≤ (G.edges.card : ℝ) / (Δ : ℝ) := by
      rw [one_le_div hΔposR]; exact_mod_cast hΔ_le_m
    have hfor_real : ∀ seq : Fin t → U,
        ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).forSteps : ℝ) ≤
          6 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
      intro seq
      have hcast : (Δ : ℝ) * ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).forSteps : ℝ) ≤
          6 * (G.edges.card : ℝ) := by exact_mod_cast hfor_bound seq
      rw [mul_div_assoc', le_div_iff₀ hΔposR]; linarith
    have hsum_total :
        ∑ seq : Fin t → U,
          ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps : ℝ) ≤
        (∑ seq : Fin t → U,
          ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ)) +
        (U.card : ℝ) ^ t * (1 + 6 * ((G.edges.card : ℝ) / (Δ : ℝ))) := by
      have hterm_le : ∀ seq : Fin t → U,
          ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps : ℝ) ≤
          ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ) +
            (1 + 6 * ((G.edges.card : ℝ) / (Δ : ℝ))) := by
        intro seq
        have hf := hfor_real seq
        have hdef : (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps =
            1 + (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 +
              (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).forSteps := by
          unfold bipartiteExtensionRun; dsimp only; omega
        rw [hdef]; push_cast; linarith
      calc ∑ seq : Fin t → U,
              ((bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps : ℝ)
          ≤ ∑ seq : Fin t → U,
              (((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ) +
                (1 + 6 * ((G.edges.card : ℝ) / (Δ : ℝ)))) := Finset.sum_le_sum fun s _ => hterm_le s
        _ = (∑ seq : Fin t → U,
              ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ)) +
            (U.card : ℝ) ^ t * (1 + 6 * ((G.edges.card : ℝ) / (Δ : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
            push_cast; rfl
    have hwhile_sum := whileExpCost_mul_pow_eq_sum G Δ ch hU_pos t (initState χ₀ α β)
    have hwhile_le := lemma_3_8_whileExpCost (ch := ch) hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc t
    rw [div_le_iff₀ hpow_pos]
    have hmul_w : whileExpCost G Δ ch U t (initState χ₀ α β) * (U.card : ℝ) ^ t ≤
        (34 * ((G.edges.card : ℝ) / (Δ : ℝ))) * (U.card : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right hwhile_le (le_of_lt hpow_pos)
    have hmul_1 : (U.card : ℝ) ^ t * (1 + 6 * ((G.edges.card : ℝ) / (Δ : ℝ))) ≤
        (U.card : ℝ) ^ t * (7 * ((G.edges.card : ℝ) / (Δ : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpow_pos)
    linarith
  exact ⟨hfor_bound, hcorrect, hexp⟩

end Bipartite

end Vizing
