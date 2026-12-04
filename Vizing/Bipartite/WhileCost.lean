module

public import Mathlib.Basic.Real.Basic
public import Vizing.Bipartite.WhileAnalysis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected step count per while-loop iteration: Lemma 3.6

This file proves **Lemma 3.6** (`lem:bipartite:2:main`, Section 3 of `bipartite.tex`):

* Classifying `U` into Type I, Type II, and Type III edges (`λ₁ + λ₂ + λ₃ = λ`), the
  characteristic alternating paths of all Type III edges have total length at most
  `4Δ · (count(α) + count(β)) ≤ 16m`.
* Summing over all `e ∈ U` gives total step count at most `17m`, hence expected step count at
  most `17m / λ` per iteration.
* Pointwise for every `e ∈ U`, `Δ * steps(e) ≤ 9m`, giving the refined expected bound
  `17 · min(m / λ, m / Δ)` needed for the regime `λ < 10Δ` in Lemma 3.8.
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-- Helper: in a matching `U`, for a fixed color pair `(c, γ)`, any edge `f` appears in
`maxAltPath Δ χ c γ (start e)` for at most `2` edges `e` in any subset `S ⊆ U` whose starts
`start e` are endpoints of `e` missing `c`. -/
private theorem card_paths_containing_edge_le_two [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {U S : Finset E} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring Δ χ) (hU : G.IsMatching U) (hSU : S ⊆ U)
    {c γ : ℕ} (hc : c ∈ Finset.Icc 1 Δ) (hγ : γ ∈ Finset.Icc 1 Δ)
    (start : E → V)
    (hstart_mem : ∀ e ∈ S, start e ∈ G.ends e)
    (hstart_miss : ∀ e ∈ S, c ∈ G.miss Δ χ (start e))
    (f : E) :
    (S.filter fun e => f ∈ G.maxAltPath Δ χ c γ (start e)).card ≤ 2 := by
  set A := S.filter fun e => f ∈ G.maxAltPath Δ χ c γ (start e)
  by_cases hA : A.Nonempty
  · obtain ⟨e₀, he₀⟩ := hA
    have he₀_f := Finset.mem_filter.mp he₀
    have hP₀ := G.maxAltPath_spec hχ hc hγ (Or.inl (hstart_miss e₀ he₀_f.1))
    set x₀ := start e₀
    set y₀ := G.maxAltPathEnd Δ χ c γ x₀
    have hsub : A.image start ⊆ {x₀, y₀} := by
      intro w hw
      obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hw
      have he_f := Finset.mem_filter.mp heA
      have hPe := G.maxAltPath_spec hχ hc hγ (Or.inl (hstart_miss e he_f.1))
      have hor := hP₀.eq_or_reverse_of_mem hχ hPe he₀_f.2 he_f.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hor.imp And.left And.left
    have hinj : Set.InjOn start (A : Set E) := by
      intro e₁ h1 e₂ h2 heq
      have h1S := (Finset.mem_filter.mp h1).1
      have h2S := (Finset.mem_filter.mp h2).1
      exact hU.eq_of_mem_ends (hSU h1S) (hSU h2S) (hstart_mem e₁ h1S) (heq ▸ hstart_mem e₂ h2S)
    calc A.card
        = (A.image start).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({x₀, y₀} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [hA]

/-- Helper: summing `|maxAltPath Δ χ (col e) γ (start e)|` over a subset `S ⊆ U` of a matching
(where each `e ∈ S` has `col e ∈ miss(start e)`) is at most `4 * Δ * colorCount G χ γ`. -/
private theorem sum_length_charPaths_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {U S : Finset E} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring Δ χ) (hU : G.IsMatching U) (hSU : S ⊆ U)
    {γ : ℕ} (hγ : γ ∈ Finset.Icc 1 Δ)
    (start : E → V) (col : E → ℕ)
    (hstart_mem : ∀ e ∈ S, start e ∈ G.ends e)
    (hstart_miss : ∀ e ∈ S, col e ∈ G.miss Δ χ (start e)) :
    ∑ e ∈ S, (G.maxAltPath Δ χ (col e) γ (start e)).length ≤ 4 * Δ * G.colorCount χ γ := by
  have hmaps : ∀ e ∈ S, col e ∈ Finset.Icc 1 Δ := fun e he =>
    Finset.mem_Icc.mpr (mem_miss.mp (hstart_miss e he)).1
  have hgroup : ∑ e ∈ S, (G.maxAltPath Δ χ (col e) γ (start e)).length =
      ∑ c ∈ Finset.Icc 1 Δ,
        ∑ e ∈ S.filter (fun e => col e = c), (G.maxAltPath Δ χ c γ (start e)).length := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hgroup]
  have hper_c : ∀ c ∈ Finset.Icc 1 Δ,
      ∑ e ∈ S.filter (fun e => col e = c), (G.maxAltPath Δ χ c γ (start e)).length ≤
        4 * G.colorCount χ γ := by
    intro c hc
    set Sc := S.filter fun e => col e = c
    have hSc_sub : Sc ⊆ U := (Finset.filter_subset _ _).trans hSU
    have hlen_le : ∀ e ∈ Sc,
        (G.maxAltPath Δ χ c γ (start e)).length ≤
          2 * ((G.colorClass χ γ).filter fun f => f ∈ G.maxAltPath Δ χ c γ (start e)).card := by
      intro e he
      have heS := (Finset.mem_filter.mp he).1
      have hce := (Finset.mem_filter.mp he).2
      have hmiss_c : c ∈ G.miss Δ χ (start e) := hce ▸ hstart_miss e heS
      have hP := G.maxAltPath_spec hχ hc hγ (Or.inl hmiss_c)
      have hcard := (hP.card_path_color hmiss_c).1
      have hsub : ((G.maxAltPath Δ χ c γ (start e)).toFinset.filter fun f => χ f = some γ) ⊆
          (G.colorClass χ γ).filter fun f => f ∈ G.maxAltPath Δ χ c γ (start e) := by
        intro f hf
        rw [Finset.mem_filter, List.mem_toFinset] at hf
        exact Finset.mem_filter.mpr ⟨mem_colorClass.mpr ⟨hP.1.1.edges_mem hf.1, hf.2⟩, hf.1⟩
      have hle := Finset.card_le_card hsub
      omega
    have hdouble :
        ∑ e ∈ Sc, ((G.colorClass χ γ).filter fun f => f ∈ G.maxAltPath Δ χ c γ (start e)).card =
        ∑ f ∈ G.colorClass χ γ, (Sc.filter fun e => f ∈ G.maxAltPath Δ χ c γ (start e)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_f : ∑ f ∈ G.colorClass χ γ,
          (Sc.filter fun e => f ∈ G.maxAltPath Δ χ c γ (start e)).card ≤
        2 * G.colorCount χ γ := by
      calc ∑ f ∈ G.colorClass χ γ,
              (Sc.filter fun e => f ∈ G.maxAltPath Δ χ c γ (start e)).card
          ≤ ∑ _f ∈ G.colorClass χ γ, 2 := by
            refine Finset.sum_le_sum fun f _ =>
              card_paths_containing_edge_le_two hχ hU hSc_sub hc hγ start
                (fun e he => hstart_mem e (Finset.mem_filter.mp he).1)
                (fun e he => (Finset.mem_filter.mp he).2 ▸ hstart_miss e (Finset.mem_filter.mp he).1) f
        _ = 2 * G.colorCount χ γ := by simp [colorCount, Nat.mul_comm]
    calc ∑ e ∈ Sc, (G.maxAltPath Δ χ c γ (start e)).length
        ≤ ∑ e ∈ Sc, 2 * ((G.colorClass χ γ).filter fun f => f ∈ G.maxAltPath Δ χ c γ (start e)).card :=
          Finset.sum_le_sum hlen_le
      _ = 2 * ∑ e ∈ Sc, ((G.colorClass χ γ).filter fun f => f ∈ G.maxAltPath Δ χ c γ (start e)).card :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ f ∈ G.colorClass χ γ, (Sc.filter fun e => f ∈ G.maxAltPath Δ χ c γ (start e)).card := by
          rw [hdouble]
      _ ≤ 2 * (2 * G.colorCount χ γ) := Nat.mul_le_mul_left 2 hsum_f
      _ = 4 * G.colorCount χ γ := by ring
  calc ∑ c ∈ Finset.Icc 1 Δ,
          ∑ e ∈ S.filter (fun e => col e = c), (G.maxAltPath Δ χ c γ (start e)).length
      ≤ ∑ _c ∈ Finset.Icc 1 Δ, (4 * G.colorCount χ γ) := Finset.sum_le_sum hper_c
    _ = 4 * Δ * G.colorCount χ γ := by
        simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hsub : Δ + 1 - 1 = Δ := by omega
        rw [hsub]; ring

private theorem typeIII_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ : ℕ}
    {ch : BipExtChoices G Δ} {st : BipExtState E} {e : E}
    (hty : (whileStep G Δ ch st e).edgeType = .typeIII) :
    e ∉ st.Φ ∪ st.C ∧
    ch.pickMiss st.χ (ch.orient e).1 ≠ ch.pickMiss st.χ (ch.orient e).2 ∧
    (whileStep G Δ ch st e).steps =
      1 + (charPathU G Δ ch st e).length + (charPathV G Δ ch st e).length := by
  classical
  unfold whileStep at hty ⊢
  dsimp only at hty ⊢
  split_ifs at hty ⊢ with h1 h2 h3
  · exact ⟨h1, h2, rfl⟩
  · exact ⟨h1, h2, rfl⟩

private theorem steps_eq_one_of_ne_typeIII [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {Δ : ℕ} {ch : BipExtChoices G Δ} {st : BipExtState E} {e : E}
    (hty : (whileStep G Δ ch st e).edgeType ≠ .typeIII) :
    (whileStep G Δ ch st e).steps = 1 := by
  classical
  unfold whileStep at hty ⊢
  dsimp only at hty ⊢
  split_ifs at hty ⊢
  · rfl
  · rfl
  · exact absurd rfl hty
  · exact absurd rfl hty

/-- **Lemma 3.6** (Section 3, `lem:bipartite:2:main`): in any iteration of the **while** loop:
1. Type I, Type II, and Type III edges partition `U` (`λ₁ + λ₂ + λ₃ = λ`);
2. the total length of all characteristic alternating paths `𝒫₃` of Type III edges is at most
   `4Δ · (count(α) + count(β)) ≤ 16m`;
3. the total step count over all `e ∈ U` is at most `17m`, so the expected step count per
   iteration is at most `17m / λ`;
4. pointwise for every `e ∈ U`, `Δ * steps(e) ≤ 9m`, so the expected step count is also at most
   `17 · min(m / λ, m / Δ)` (used for `λ < 10Δ` in Lemma 3.8). -/
theorem lemma_3_6 [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ} {st : BipExtState E}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) (hinv : WhileInv G Δ U χ₀ α β st) :
    (edgesOfType G Δ ch U st .typeI).card +
      (edgesOfType G Δ ch U st .typeII).card +
      (edgesOfType G Δ ch U st .typeIII).card = U.card ∧
    ∑ e ∈ edgesOfType G Δ ch U st .typeIII,
      ((charPathU G Δ ch st e).length + (charPathV G Δ ch st e).length) ≤
        16 * G.edges.card ∧
    ∑ e ∈ U, (whileStep G Δ ch st e).steps ≤ 17 * G.edges.card ∧
    (∀ e ∈ U, Δ * (whileStep G Δ ch st e).steps ≤ 9 * G.edges.card) ∧
    (∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)) / (U.card : ℝ) ≤
      17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) := by
  have hα : α ∈ Finset.Icc 1 Δ := hlc.1
  have hβ : β ∈ Finset.Icc 1 Δ := hlc.2.1
  have hαβ : α ≠ β := hlc.2.2.1
  obtain ⟨hα_eq, hβ_eq⟩ := hinv.colors_eq
  -- (1) Type partition
  have hpart : (edgesOfType G Δ ch U st .typeI).card +
      (edgesOfType G Δ ch U st .typeII).card +
      (edgesOfType G Δ ch U st .typeIII).card = U.card := by
    unfold edgesOfType
    have h1 := Finset.card_filter_add_card_filter_not (s := U)
      (p := fun e => (whileStep G Δ ch st e).edgeType = .typeIII)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := U.filter fun e => ¬ (whileStep G Δ ch st e).edgeType = .typeIII)
      (p := fun e => (whileStep G Δ ch st e).edgeType = .typeI)
    have hf1 : ((U.filter fun e => ¬ (whileStep G Δ ch st e).edgeType = .typeIII).filter
        fun e => (whileStep G Δ ch st e).edgeType = .typeI) =
        U.filter fun e => (whileStep G Δ ch st e).edgeType = .typeI := by
      ext e; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨he, _⟩, h⟩; exact ⟨he, h⟩
      · rintro ⟨he, h⟩; exact ⟨⟨he, by rw [h]; decide⟩, h⟩
    have hf2 : ((U.filter fun e => ¬ (whileStep G Δ ch st e).edgeType = .typeIII).filter
        fun e => ¬ (whileStep G Δ ch st e).edgeType = .typeI) =
        U.filter fun e => (whileStep G Δ ch st e).edgeType = .typeII := by
      ext e; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨he, h3⟩, h1'⟩
        refine ⟨he, ?_⟩
        cases ht : (whileStep G Δ ch st e).edgeType <;> simp_all
      · rintro ⟨he, h2'⟩; exact ⟨⟨he, by rw [h2']; decide⟩, by rw [h2']; decide⟩
    rw [hf1, hf2] at h2
    omega
  -- (2) Total length of characteristic paths of Type III edges
  set U₃ := edgesOfType G Δ ch U st .typeIII
  have hU₃_sub : U₃ ⊆ U := Finset.filter_subset _ _
  have hU₃_spec : ∀ e ∈ U₃,
      let x := orientedAfterSwap G Δ ch st e
      G.ends e = s(x.1, x.2.1) ∧ x.2.2.1 ∈ G.miss Δ st.χ x.1 ∧ x.2.2.2 ∈ G.miss Δ st.χ x.2.1 := by
    intro e he
    have hf := Finset.mem_filter.mp he
    obtain ⟨hnot, hne, _⟩ := typeIII_spec hf.2
    obtain ⟨h1, h2, h3, _, _, _⟩ := orientedAfterSwap_spec hΔ hU hαβ hinv hf.1 hnot hne
    exact ⟨h1, h2, h3⟩
  have hsumU : ∑ e ∈ U₃, (charPathU G Δ ch st e).length ≤ 4 * Δ * G.colorCount st.χ α := by
    have h := sum_length_charPaths_le hinv.isPartial hU hU₃_sub hα
      (fun e => (orientedAfterSwap G Δ ch st e).1)
      (fun e => (orientedAfterSwap G Δ ch st e).2.2.1)
      (fun e he => by rw [(hU₃_spec e he).1]; exact Sym2.mem_mk_left _ _)
      (fun e he => (hU₃_spec e he).2.1)
    simpa only [charPathU, hα_eq] using h
  have hsumV : ∑ e ∈ U₃, (charPathV G Δ ch st e).length ≤ 4 * Δ * G.colorCount st.χ β := by
    have h := sum_length_charPaths_le hinv.isPartial hU hU₃_sub hβ
      (fun e => (orientedAfterSwap G Δ ch st e).2.1)
      (fun e => (orientedAfterSwap G Δ ch st e).2.2.2)
      (fun e he => by rw [(hU₃_spec e he).1]; exact Sym2.mem_mk_right _ _)
      (fun e he => (hU₃_spec e he).2.2)
    simpa only [charPathV, hβ_eq] using h
  have h33 : Δ * (G.colorCount st.χ α + G.colorCount st.χ β) ≤ 4 * G.edges.card :=
    claim_3_3 hΔ_pos hΔ_le_m hU hlc hinv
  have hP3_bound : ∑ e ∈ U₃, ((charPathU G Δ ch st e).length + (charPathV G Δ ch st e).length) ≤
      16 * G.edges.card := by
    rw [Finset.sum_add_distrib]
    have h4 : 4 * Δ * G.colorCount st.χ α + 4 * Δ * G.colorCount st.χ β =
        4 * (Δ * (G.colorCount st.χ α + G.colorCount st.χ β)) := by ring
    omega
  -- (3) Total step count over all `e ∈ U`
  have hsum_steps : ∑ e ∈ U, (whileStep G Δ ch st e).steps ≤ 17 * G.edges.card := by
    have hsplit : ∑ e ∈ U, (whileStep G Δ ch st e).steps =
        ∑ e ∈ U₃, (whileStep G Δ ch st e).steps +
        ∑ e ∈ U.filter (fun e => (whileStep G Δ ch st e).edgeType ≠ .typeIII),
          (whileStep G Δ ch st e).steps := by
      have h := Finset.sum_filter_add_sum_filter_not U
        (fun e => (whileStep G Δ ch st e).edgeType = .typeIII)
        (fun e => (whileStep G Δ ch st e).steps)
      exact h.symm
    have h3sum : ∑ e ∈ U₃, (whileStep G Δ ch st e).steps =
        U₃.card + ∑ e ∈ U₃, ((charPathU G Δ ch st e).length + (charPathV G Δ ch st e).length) := by
      have hcongr : ∑ e ∈ U₃, (whileStep G Δ ch st e).steps =
          ∑ e ∈ U₃, (1 + ((charPathU G Δ ch st e).length + (charPathV G Δ ch st e).length)) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have h := (typeIII_spec (Finset.mem_filter.mp he).2).2.2
        omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h12sum : ∑ e ∈ U.filter (fun e => (whileStep G Δ ch st e).edgeType ≠ .typeIII),
        (whileStep G Δ ch st e).steps =
        (U.filter fun e => (whileStep G Δ ch st e).edgeType ≠ .typeIII).card := by
      have hcongr : ∑ e ∈ U.filter (fun e => (whileStep G Δ ch st e).edgeType ≠ .typeIII),
          (whileStep G Δ ch st e).steps =
          ∑ _e ∈ U.filter (fun e => (whileStep G Δ ch st e).edgeType ≠ .typeIII), 1 :=
        Finset.sum_congr rfl fun e he => steps_eq_one_of_ne_typeIII (Finset.mem_filter.mp he).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_sum : U₃.card + (U.filter fun e => (whileStep G Δ ch st e).edgeType ≠ .typeIII).card =
        U.card := Finset.card_filter_add_card_filter_not (s := U)
          (p := fun e => (whileStep G Δ ch st e).edgeType = .typeIII)
    have hUle : U.card ≤ G.edges.card := hU.card_le_edges
    omega
  -- (4) Pointwise bound `Δ * steps(e) ≤ 9 * m` for every `e ∈ U`
  have hpointwise : ∀ e ∈ U, Δ * (whileStep G Δ ch st e).steps ≤ 9 * G.edges.card := by
    intro e heU
    by_cases hty : (whileStep G Δ ch st e).edgeType = .typeIII
    · have he₃ : e ∈ U₃ := Finset.mem_filter.mpr ⟨heU, hty⟩
      obtain ⟨_, hcu, hcv⟩ := hU₃_spec e he₃
      have hcu_Icc : (orientedAfterSwap G Δ ch st e).2.2.1 ∈ Finset.Icc 1 Δ :=
        Finset.mem_Icc.mpr (mem_miss.mp hcu).1
      have hcv_Icc : (orientedAfterSwap G Δ ch st e).2.2.2 ∈ Finset.Icc 1 Δ :=
        Finset.mem_Icc.mpr (mem_miss.mp hcv).1
      have hPu := G.maxAltPath_spec hinv.isPartial hcu_Icc hα (Or.inl hcu)
      have hPv := G.maxAltPath_spec hinv.isPartial hcv_Icc hβ (Or.inl hcv)
      have hlenU : (charPathU G Δ ch st e).length ≤ 2 * G.colorCount st.χ α := by
        simpa only [charPathU, hα_eq] using hPu.length_le_two_mul_colorCount hcu
      have hlenV : (charPathV G Δ ch st e).length ≤ 2 * G.colorCount st.χ β := by
        simpa only [charPathV, hβ_eq] using hPv.length_le_two_mul_colorCount hcv
      have hst_eq := (typeIII_spec hty).2.2
      have hsteps_le : (whileStep G Δ ch st e).steps ≤
          1 + 2 * (G.colorCount st.χ α + G.colorCount st.χ β) := by omega
      calc Δ * (whileStep G Δ ch st e).steps
          ≤ Δ * (1 + 2 * (G.colorCount st.χ α + G.colorCount st.χ β)) :=
            Nat.mul_le_mul_left Δ hsteps_le
        _ = Δ + 2 * (Δ * (G.colorCount st.χ α + G.colorCount st.χ β)) := by ring
        _ ≤ G.edges.card + 2 * (4 * G.edges.card) := by omega
        _ = 9 * G.edges.card := by ring
    · rw [steps_eq_one_of_ne_typeIII hty, Nat.mul_one]
      omega
  -- (5) Combined real average bound `≤ 17 * min(m / λ, m / Δ)`
  have havg : (∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)) / (U.card : ℝ) ≤
      17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) := by
    have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
    have hΔposR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 17)]
    refine le_min ?_ ?_
    · have hcast : (∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)) ≤ 17 * (G.edges.card : ℝ) := by
        exact_mod_cast hsum_steps
      rw [div_le_iff₀ hUposR]
      calc ∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)
          ≤ 17 * (G.edges.card : ℝ) := hcast
        _ = 17 * ((G.edges.card : ℝ) / (U.card : ℝ)) * (U.card : ℝ) := by field_simp
    · have hsum_pw : Δ * ∑ e ∈ U, (whileStep G Δ ch st e).steps ≤ U.card * (9 * G.edges.card) := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ U, Δ * (whileStep G Δ ch st e).steps
            ≤ ∑ _e ∈ U, (9 * G.edges.card) := Finset.sum_le_sum hpointwise
          _ = U.card * (9 * G.edges.card) := by simp
      have hcast : (Δ : ℝ) * (∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)) ≤
          (U.card : ℝ) * (9 * (G.edges.card : ℝ)) := by
        exact_mod_cast hsum_pw
      rw [div_le_iff₀ hUposR]
      have h9 : (∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)) ≤
          9 * ((G.edges.card : ℝ) / (Δ : ℝ)) * (U.card : ℝ) := by
        have hdiv : (∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)) ≤
            ((U.card : ℝ) * (9 * (G.edges.card : ℝ))) / (Δ : ℝ) :=
          (le_div_iff₀ hΔposR).mpr (by linarith)
        calc ∑ e ∈ U, ((whileStep G Δ ch st e).steps : ℝ)
            ≤ ((U.card : ℝ) * (9 * (G.edges.card : ℝ))) / (Δ : ℝ) := hdiv
          _ = 9 * ((G.edges.card : ℝ) / (Δ : ℝ)) * (U.card : ℝ) := by ring
      have hnonneg : (0 : ℝ) ≤ ((G.edges.card : ℝ) / (Δ : ℝ)) * (U.card : ℝ) := by positivity
      linarith
  exact ⟨hpart, hP3_bound, hsum_steps, hpointwise, havg⟩

end Bipartite

end Vizing
