module

public import Vizing.ConstructUFans.UpdatePathCase3

/-!
# Unified `vizingAt` step lemmas for Cases 1 and 2 of `Update-Path` (Section 7.2)

This file factors out the shared single-fan activation lemmas used in Cases 1 and 2 of
Algorithm 5 (`Update-Path`):

* `colorCount_update_none_exact`: uncoloring a `c`-colored edge reduces `EdgeGraph.colorCount · c` by `1`.
* `list_getD_eq_getElem`: `l.getD i d = l[i]` when `i < l.length`.
* `vizingAt_case1_step`: unified specification of `vizingAt G κ χ₁ F` when an even-indexed edge
  `P[m]` (`m = 0` or `m ≥ 2` even, color `F.lastColor`) of `P = Vizing-Path(F)` is uncolored.
* `vizingAt_case2_step`: specification of `vizingAt G κ χ₁ F` when a positive-indexed edge
  `P[m]` (`m ≥ 1`) of `P = Vizing-Path(F)` is uncolored.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem colorCount_update_none_exact [DecidableEq E] {G : EdgeGraph V E}
    {χ : E → Option ℕ} {e₀ : E} {c : ℕ} (he₀ : e₀ ∈ G.edges) (hc : χ e₀ = some c) (γ : ℕ) :
    EdgeGraph.colorCount G (Function.update χ e₀ none) γ + (if γ = c then 1 else 0) = EdgeGraph.colorCount G χ γ := by
  have heq : (G.edges.filter fun e => Function.update χ e₀ none e = some γ) =
      (G.edges.filter fun e => χ e = some γ).erase e₀ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨he, hupd⟩
      have hne : e ≠ e₀ := by intro h; subst h; simp at hupd
      rw [Function.update_of_ne hne] at hupd
      exact ⟨hne, he, hupd⟩
    · rintro ⟨hne, he, h⟩
      rw [Function.update_of_ne hne]
      exact ⟨he, h⟩
  rw [EdgeGraph.colorCount, EdgeGraph.colorClass, heq]
  by_cases hγc : γ = c
  · subst hγc
    simp only [↓reduceIte]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he₀, hc⟩)
  · simp only [hγc, ↓reduceIte, Nat.add_zero]
    rw [Finset.erase_eq_of_notMem]
    · rfl
    · intro hmem
      have hmem2 := (Finset.mem_filter.mp hmem).2
      rw [hc] at hmem2
      exact hγc (Option.some.inj hmem2).symm

/-- Unified specification of `vizingAt G κ χ₁ F` when an even-indexed edge `P[m]`
(`χ P[m] = some F.lastColor`) of `P = G.vizingPath κ χ F` has been uncolored in `χ₁` (covering
both `m = 0` and `m ≥ 2` even).

Departure from the paper: when Case 1 of `Update-Path` (`build-ufans.tex:156–158`) uncolors
`P[0] = (u', v'_{j'+1})`, `F'` loses condition 3 of Definition 4.1 so calling `Vizing(F')`
literally recolors `P[0]` and destroys the u-fan. The `m = 0` case verifies that `vizingAt` runs
`G.vizing` on the trivial prefix fan `F'_{≤ j'}` instead, keeping `P[0]` uncolored and
`α ∈ miss(u')`. See `corrections/paper.md`, "`Update-Path`, Case 1". -/
theorem vizingAt_case1_step [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {P : List E} {vs : List V} {y : V}
    (hP : G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center y P)
    (hw : G.WalkVertices P vs) (hh : vs.head? = some F.center) (hnodup : vs.Nodup)
    (hP_eq : P = G.vizingPath κ χ F)
    {m : ℕ} (hm : m < P.length) (hm_even : m % 2 = 0)
    (hχ₁_em : χ₁ P[m] = none)
    (hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = χ e)
    (hχ₁_F : ∀ e ∈ F.leafEdges, e ≠ P[m] → χ₁ e = χ e)
    (hmiss_c : F.prime ∈ G.miss κ χ₁ F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ₁ l.vertex)
    (hmiss_ck_z : F.lastColor ∈ G.miss κ χ₁ (vs[m]'(by rw [hw.1]; omega))) :
    let res := vizingAt G κ χ₁ F
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ G.deg F.center + m + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → e ∉ P.take m → res.1 e = χ₁ e) ∧
    res.1 P[m] = none ∧
    F.prime ∈ G.miss κ res.1 (vs[m]'(by rw [hw.1]; omega)) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∈ G.miss κ χ₁ z → c ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) ∨
      (z = F.center ∧ c = F.prime)) ∧
    (∀ v c, c ∈ G.miss κ χ₁ v → c ∉ G.miss κ res.1 v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ c = l.color) ∨
      (v = F.center ∧ (c = F.prime ∨ c = F.lastColor)) ∨
      v = vs[m]'(by rw [hw.1]; omega)) ∧
    (∀ γ, EdgeGraph.colorCount G res.1 γ ≤ EdgeGraph.colorCount G χ₁ γ + if γ = F.lastColor then 1 else 0) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hnt
  obtain ⟨_, hP_ne, hP0⟩ := EdgeGraph.vizingPath_spec hχ hF hnt
  have hvl := hw.1
  have hAlt := (hP.first_altColors_of_miss hF.prime_miss (by rw [hP_eq]; exact hP_ne)).1
  by_cases hm0 : m = 0
  · subst hm0
    have hP0' : P[0] = F.leaves[EdgeGraph.repeatIndex F + 1].edge := by
      simp only [hP_eq]; exact hP0
    have he0 : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge = none := by
      rw [← hP0']; exact hχ₁_em
    have hvs0 : vs[0]'(by omega) = F.center := by
      cases vs with | nil => simp at hvl | cons a t => simpa using hh
    have hck_u : F.lastColor ∈ G.miss κ χ₁ F.center := hvs0 ▸ hmiss_ck_z
    have hagree : ∀ r (hr : r ≤ EdgeGraph.repeatIndex F),
        χ₁ (F.leaves[r]'(by omega)).edge = χ (F.leaves[r]'(by omega)).edge := by
      intro r hr
      refine hχ₁_F _ (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩) ?_
      rw [hP0']
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
      have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using (by omega : r < F.leaves.length)⟩)
        (a₂ := ⟨EdgeGraph.repeatIndex F + 1, by simpa [VizingFan.leafEdges] using hj1⟩)
        (by simpa [VizingFan.leafEdges] using heq)
      have hval : r = EdgeGraph.repeatIndex F + 1 := by simpa using congrArg Fin.val hfin
      omega
    have hspec := vizingAt_spec_truncZero hχ hχ₁ hF hnt he0 hagree hmiss_l hmiss_c hck_u
    dsimp only at hspec ⊢
    refine ⟨hspec.2.2.2.1, by have := hspec.2.2.2.2.1; omega, hspec.2.2.2.2.2.1,
      fun e heF _ => hspec.2.2.2.2.2.2.1 e heF,
      by rw [hP0']; exact hspec.2.2.2.2.2.2.2.1,
      by rw [hvs0]; exact hspec.2.2.2.2.2.2.2.2.1,
      ?_, ?_, ?_⟩
    · intro z c hc hc₁ hc'
      rcases hspec.2.2.2.2.2.2.2.2.2 z c hc₁ hc' with ⟨rfl, rfl⟩ | hleaf
      · exact absurd hc hnt
      · exact Or.inl hleaf
    · intro v c hc₁ hc'
      rcases hspec.2.2.2.2.2.2.2.2.2 v c hc₁ hc' with ⟨rfl, rfl⟩ | hleaf
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Or.inl hleaf
    · intro γ
      rw [hspec.2.2.1]
      have htriv := hspec.2.1
      have hv : (G.vizing κ χ₁ ⟨F.center, F.prime, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩).1 =
          EdgeGraph.extendTrivialFan χ₁ ⟨F.center, F.prime, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ := by
        simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
      rw [hv]
      have hFpref := hspec.1
      have hpref_len : (⟨F.center, F.prime, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ :
          VizingFan V E).leaves.length = EdgeGraph.repeatIndex F + 1 := by
        simp [Nat.min_eq_left (by omega : EdgeGraph.repeatIndex F + 1 ≤ F.leaves.length)]
      have hpref_last : (⟨F.center, F.prime, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ :
          VizingFan V E).lastColor = F.lastColor := by
        rw [VizingFan.lastColor_eq_getElem hFpref.nonempty]
        simp only [hpref_len, Nat.add_sub_cancel, List.getElem_take]; exact hcj
      rw [← hpref_last]
      exact colorCount_extendTrivialFan hFpref γ
  · have hmpos : 0 < m := by omega
    have hcol_m : χ P[m] = some F.lastColor := by
      have := hAlt m hm; simp only [hm_even, ↓reduceIte] at this; exact this
    have hPm_not_F : P[m] ∉ F.leafEdges := by
      intro hmem
      rw [VizingFan.leafEdges, List.mem_map] at hmem
      obtain ⟨l, hl, heq⟩ := hmem
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      cases r with
      | zero => rw [← heq, hF.first_uncolored] at hcol_m; simp at hcol_m
      | succ s =>
        have hcs := hF.chain_color s hr
        rw [← heq, hcs] at hcol_m
        have hsj : s = EdgeGraph.repeatIndex F :=
          hF.init_color_inj hχ hr hj1 ((Option.some.inj hcol_m).trans hcj.symm)
        subst hsj
        have hP0' : P[0] = F.leaves[EdgeGraph.repeatIndex F + 1].edge := by
          simp only [hP_eq]; exact hP0
        have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
        have hfin := hinj (a₁ := ⟨m, hm⟩) (a₂ := ⟨0, by omega⟩) (heq.symm.trans hP0'.symm)
        have hval : m = 0 := by simpa using congrArg Fin.val hfin
        omega
    have hF_agree : ∀ e ∈ F.leafEdges, χ₁ e = χ e := fun e he =>
      hχ₁_F e he (fun h => hPm_not_F (h ▸ he))
    have hF₁ : G.IsVizingFan κ χ₁ F :=
      isVizingFan_of_agree_on_vertices hF hF_agree hmiss_c hmiss_l (fun h => absurd h hnt)
    have hnt₁ : ¬ F.IsTrivial G κ χ₁ := by
      intro htriv₁
      have hm_j1 := hF.leaf_edges_mem F.leaves[EdgeGraph.repeatIndex F + 1] (List.getElem_mem hj1)
      have hu_j1 : F.center ∈ G.ends F.leaves[EdgeGraph.repeatIndex F + 1].edge := by
        rw [hm_j1.2]; exact Sym2.mem_mk_left _ _
      exact (EdgeGraph.mem_miss.mp htriv₁).2 _ hm_j1.1 hu_j1
        (by rw [hF₁.chain_color (EdgeGraph.repeatIndex F) hj1, hcj])
    have hQ_path : G.IsPathFrom F.center (vs[m]'(by omega)) (P.take m) := by
      refine ⟨vs.take (m + 1), hw.take m (by omega), ?_, ?_, hnodup.sublist (List.take_sublist _ _)⟩
      · cases vs with | nil => simp at hvl | cons a t => simpa using hh
      · have hne : vs.take (m + 1) ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at this; omega
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        congr 1; simp only [List.getElem_take, List.length_take]; congr 1; omega
    have hQ_alt : EdgeGraph.AltColors χ₁ F.lastColor F.prime (P.take m) :=
      altColors_congr (altColors_take hAlt m) hχ₁_Q
    have hQ_max : G.IsMaxAltPathFrom κ χ₁ F.prime F.lastColor F.center (vs[m]'(by omega)) (P.take m) := by
      refine ⟨⟨hQ_path, Or.inr hQ_alt⟩, ?_, fun _ => ⟨Or.inl hmiss_c, Or.inr hmiss_ck_z⟩⟩
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this; omega
    obtain ⟨hP₁_spec, _, _⟩ := EdgeGraph.vizingPath_spec hχ₁ hF₁ hnt₁
    have huniq := EdgeGraph.IsMaxAltPathFrom.unique hχ₁ hP₁_spec hQ_max
    have hQ_eq : G.vizingPath κ χ₁ F = P.take m := huniq.1
    have hy₁ : G.vizingPathEnd κ χ₁ F = vs[m]'(by omega) := huniq.2
    have hspec := vizingAt_spec_truncPos hχ hχ₁ hF hnt hF₁ hnt₁ hP hw hmpos hm hQ_eq hy₁
    have hz_ne_vj : vs[m]'(by omega) ≠ F.leaves[EdgeGraph.repeatIndex F].vertex := by
      intro heq
      have hstep := hw.2 m hm
      have hv_mem : vs[m]'(by omega) ∈ G.ends P[m] := by rw [hstep.2]; exact Sym2.mem_mk_left _ _
      have hck_vj : F.lastColor ∈ G.miss κ χ (F.leaves[EdgeGraph.repeatIndex F].vertex) :=
        hcj ▸ hF.leaf_color_miss _ (List.getElem_mem (by omega))
      exact (EdgeGraph.mem_miss.mp hck_vj).2 P[m] hstep.1 (heq ▸ hv_mem) hcol_m
    have hα_miss_z : F.prime ∈ G.miss κ (vizingAt G κ χ₁ F).1 (vs[m]'(by omega)) := by
      rw [hspec.1]
      have hα_Icc : F.prime ∈ Finset.Icc 1 κ :=
        Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF₁.prime_miss).1
      have hα_flip : F.prime ∈ G.miss κ (flipPath χ₁ F.prime F.lastColor (P.take m)) (vs[m]'(by omega)) := by
        rw [← flipPath_reverse]
        exact hQ_max.reverse.miss_flipPath_start_mem_left hχ₁ hα_Icc hmiss_ck_z
      have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
      have hv : (G.vizing κ χ₁ F).1 = EdgeGraph.extendTrivialFan
          (flipPath χ₁ F.prime F.lastColor (P.take m))
          ⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ := by
        simp only [EdgeGraph.vizing, hnt₁, ↓reduceIte, hj_lt, ↓reduceDIte, hQ_eq, hy₁]
        exact congrArg Prod.fst (ite_eq_left_iff.mpr fun h => absurd hz_ne_vj h)
      rw [hv]
      have hFpref_not_α : ∀ e, EdgeGraph.extendTrivialFan
          (flipPath χ₁ F.prime F.lastColor (P.take m))
          ⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ e = some F.prime →
          flipPath χ₁ F.prime F.lastColor (P.take m) e = some F.prime := by
        intro e hc
        dsimp only [EdgeGraph.extendTrivialFan] at hc
        cases hidx : (⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ :
            VizingFan V E).leafEdges.idxOf? e with
        | none => rw [hidx] at hc; exact hc
        | some r =>
          rw [hidx] at hc
          by_cases hr : r < (F.leaves.take (EdgeGraph.repeatIndex F + 1)).length
          · simp only [hr, ↓reduceDIte, List.getElem_take, Option.some.injEq] at hc
            simp only [List.length_take] at hr
            exact absurd hc (hF.init_color_ne_prime (by omega))
          · simp only [hr, ↓reduceDIte] at hc; exact hc
      rw [EdgeGraph.mem_miss] at hα_flip ⊢
      exact ⟨hα_flip.1, fun e he hz hc => hα_flip.2 e he hz (hFpref_not_α e hc)⟩
    have hPm_not_Q : P[m] ∉ P.take m := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      simp only [List.length_take, List.getElem_take] at hi heq
      have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
      have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m, hm⟩) heq
      have hval : i = m := by simpa using congrArg Fin.val hfin
      omega
    have hQ_len_even : (G.vizingPath κ χ₁ F).length % 2 = 0 := by
      rw [hQ_eq, List.length_take, Nat.min_eq_left (by omega)]; exact hm_even
    dsimp only at hspec ⊢
    refine ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      by rw [hspec.2.2.2.2.1 P[m] hPm_not_F hPm_not_Q, hχ₁_em],
      hα_miss_z, hspec.2.2.2.2.2, ?_, ?_⟩
    · intro v c hc₁ hc'
      rw [hspec.1] at hc'
      rcases (EdgeGraph.vizing_spec hχ₁ hF₁).2.2.2 v c hc₁ hc' with
        hleaf | ⟨htr, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
      · exact Or.inl hleaf
      · exact absurd htr hnt₁
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · rw [hy₁]; exact Or.inr (Or.inr rfl)
    · intro γ
      rw [hspec.1]
      exact colorCount_vizing_even_le hχ₁ hF₁ hnt₁ hQ_len_even γ

/-- Specification of `vizingAt G κ χ₁ F` for Case 2 (`m > 0`, arbitrary parity, where `P[m]` was
uncolored in `χ₁`). -/
theorem vizingAt_case2_step [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {P : List E} {vs : List V} {y : V}
    (hP : G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center y P)
    (hw : G.WalkVertices P vs) (hh : vs.head? = some F.center) (hnodup : vs.Nodup)
    (hP_eq : P = G.vizingPath κ χ F)
    {m : ℕ} (hmpos : 0 < m) (hm : m < P.length)
    (hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = χ e)
    (hχ₁_F : ∀ e ∈ F.leafEdges, χ₁ e = χ e)
    (hmiss_c : F.prime ∈ G.miss κ χ₁ F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ₁ l.vertex)
    (hmiss_end : (if m % 2 = 0 then F.lastColor else F.prime) ∈
      G.miss κ χ₁ (vs[m]'(by rw [hw.1]; omega))) :
    let res := vizingAt G κ χ₁ F
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ G.deg F.center + m + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → e ∉ P.take m → res.1 e = χ₁ e) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∈ G.miss κ χ₁ z → c ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) ∨
      (z = F.center ∧ c = F.prime)) ∧
    (∀ v c, c ∈ G.miss κ χ₁ v → c ∉ G.miss κ res.1 v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ c = l.color) ∨
      (v = F.center ∧ c = F.prime) ∨
      v = vs[m]'(by rw [hw.1]; omega)) ∧
    (∀ γ, EdgeGraph.colorCount G res.1 γ ≤ EdgeGraph.colorCount G χ₁ γ + 1) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hnt
  obtain ⟨_, hP_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF hnt
  have hvl := hw.1
  have hAlt := (hP.first_altColors_of_miss hF.prime_miss (by rw [hP_eq]; exact hP_ne)).1
  have hF₁ : G.IsVizingFan κ χ₁ F :=
    isVizingFan_of_agree_on_vertices hF hχ₁_F hmiss_c hmiss_l (fun h => absurd h hnt)
  have hnt₁ : ¬ F.IsTrivial G κ χ₁ := by
    intro htriv₁
    have hm_j1 := hF.leaf_edges_mem F.leaves[EdgeGraph.repeatIndex F + 1] (List.getElem_mem hj1)
    have hu_j1 : F.center ∈ G.ends F.leaves[EdgeGraph.repeatIndex F + 1].edge := by
      rw [hm_j1.2]; exact Sym2.mem_mk_left _ _
    exact (EdgeGraph.mem_miss.mp htriv₁).2 _ hm_j1.1 hu_j1
      (by rw [hF₁.chain_color (EdgeGraph.repeatIndex F) hj1, hcj])
  have hQ_path : G.IsPathFrom F.center (vs[m]'(by omega)) (P.take m) := by
    refine ⟨vs.take (m + 1), hw.take m (by omega), ?_, ?_, hnodup.sublist (List.take_sublist _ _)⟩
    · cases vs with | nil => simp at hvl | cons a t => simpa using hh
    · have hne : vs.take (m + 1) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this; omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1; simp only [List.getElem_take, List.length_take]; congr 1; omega
  have hQ_alt : EdgeGraph.AltColors χ₁ F.lastColor F.prime (P.take m) :=
    altColors_congr (altColors_take hAlt m) hχ₁_Q
  have hQ_max : G.IsMaxAltPathFrom κ χ₁ F.prime F.lastColor F.center (vs[m]'(by omega)) (P.take m) := by
    refine ⟨⟨hQ_path, Or.inr hQ_alt⟩, ?_, fun _ => ⟨Or.inl hmiss_c, ?_⟩⟩
    · intro hnil; have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this; omega
    · split_ifs at hmiss_end
      · exact Or.inr hmiss_end
      · exact Or.inl hmiss_end
  obtain ⟨hP₁_spec, _, _⟩ := EdgeGraph.vizingPath_spec hχ₁ hF₁ hnt₁
  have huniq := EdgeGraph.IsMaxAltPathFrom.unique hχ₁ hP₁_spec hQ_max
  have hQ_eq : G.vizingPath κ χ₁ F = P.take m := huniq.1
  have hy₁ : G.vizingPathEnd κ χ₁ F = vs[m]'(by omega) := huniq.2
  have hspec := vizingAt_spec_truncPos hχ hχ₁ hF hnt hF₁ hnt₁ hP hw hmpos hm hQ_eq hy₁
  dsimp only at hspec ⊢
  refine ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2, ?_, ?_⟩
  · intro v c hc₁ hc'
    rw [hspec.1] at hc'
    rcases (EdgeGraph.vizing_spec hχ₁ hF₁).2.2.2 v c hc₁ hc' with
      hleaf | ⟨htr, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
    · exact Or.inl hleaf
    · exact absurd htr hnt₁
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [hy₁]; exact Or.inr (Or.inr rfl)
  · intro γ
    rw [hspec.1]
    have h := colorCount_vizing_le hχ₁ hF₁ γ
    split_ifs at h <;> omega

/-! ### Shared two-fan removal invariant helper (used by both Case 1 and Case 2) -/

theorem sdiff_union_eq_sdiff_sdiff [DecidableEq E] (s t u : Finset E) :
    s \ (t ∪ u) = (s \ t) \ u := by
  ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hs, hntu⟩; exact ⟨⟨hs, fun ht => hntu (Or.inl ht)⟩, fun hu => hntu (Or.inr hu)⟩
  · rintro ⟨⟨hs, hnt⟩, hnu⟩; exact ⟨hs, fun h => h.elim hnt hnu⟩

/-- Shared cleanup lemma for Cases 1 and 2 of `Update-Path`: when two fans `F ≠ F'` in `st.ℱ` are
removed and `st.χ` is updated to `χ₃` such that:
1. only edges in `F.leafEdges ∪ F'.leafEdges ∪ st.pref F ∪ st.pref F'` change color,
2. only leaf colors of `F, F'` and `(F.center, F.prime)`, `(F'.center, F'.prime)` are removed from
   `miss_{st.χ}`, and
3. only `F.firstEdge` and `F'.firstEdge` change from uncolored to colored,
then `U₁ = eraseFanUEdge (eraseFanUEdge st.U F) F'` is separable under `χ₃`, every `F'' ∈ ℱ₁`
remains a valid non-trivial `U₁`-avoiding Vizing fan whose prefix `st.pref F''` is still a prefix
of `G.vizingPath κ χ₃ F''`, `FansMatchUEdges U₁ α ℱ₁`, and `S₁ = ℱ₁.biUnion (pref ·)`. -/
theorem twoFan_cleanup_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st)
    {F F' : VizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    {χ₃ : E → Option ℕ} (hχ₃ : G.IsPartialColoring κ χ₃)
    (hedges : ∀ e, e ∉ F.leafEdges → e ∉ F'.leafEdges → e ∉ st.pref F → e ∉ st.pref F' →
      χ₃ e = st.χ e)
    (hmiss_rem : ∀ v c, c ∈ G.miss κ st.χ v → c ∉ G.miss κ χ₃ v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ c = l.color) ∨ (v = F.center ∧ c = F.prime) ∨
      (∃ l ∈ F'.leaves, v = l.vertex ∧ c = l.color) ∨ (v = F'.center ∧ c = F'.prime))
    (hunc_only : ∀ e ∈ G.uncolored st.χ, χ₃ e ≠ none →
      e = F.firstEdge (hinv.inv75.uAvoiding F hFmem).1.nonempty ∨
      e = F'.firstEdge (hinv.inv75.uAvoiding F' hF'mem).1.nonempty) :
    let ℱ₁ := (st.ℱ.erase F).erase F'
    let U₁ := eraseFanUEdge (eraseFanUEdge st.U F) F'
    let S₁ := st.S \ ((st.pref F).toFinset ∪ (st.pref F').toFinset)
    G.IsSeparable κ χ₃ U₁ ∧
    FansMatchUEdges U₁ α ℱ₁ ∧
    FansVertexDisjoint ℱ₁ ∧
    S₁ = ℱ₁.biUnion (fun G => (st.pref G).toFinset) ∧
    (∀ F'' ∈ ℱ₁,
      G.IsUAvoiding κ χ₃ U₁ F'' ∧
      ¬ F''.IsTrivial G κ χ₃ ∧
      ((st.pref F'').length ≤ (G.vizingPath κ χ₃ F'').length ∧
        st.pref F'' = (G.vizingPath κ χ₃ F'').take (st.pref F'').length)) := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem; have hF := hFA.1; have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem; have hF' := hFA'.1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  obtain ⟨hP_spec, _, _⟩ := EdgeGraph.vizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, _, _⟩ := EdgeGraph.vizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, _⟩ := hP'_spec.1.1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hvs_eq : walkVerticesFrom G F.center (st.pref F) = vsP.take ((st.pref F).length + 1) := by
    conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center (st.pref F') = vsP'.take ((st.pref F').length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  let ℱ₁ := (st.ℱ.erase F).erase F'
  let U₁ := eraseFanUEdge (eraseFanUEdge st.U F) F'
  have hU₁_eq : U₁ = (st.U.erase (.edge eF)).erase (.edge eF') := by
    simp only [U₁, eraseFanUEdge_eq_of_isVizingFanOfUEdge hFeF,
      eraseFanUEdge_eq_of_isVizingFanOfUEdge hFeF']
  have hU₁_sub : U₁ ⊆ st.U :=
    hU₁_eq ▸ Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hU₁_sep : G.IsSeparable κ χ₃ U₁ := by
    refine ⟨?_, fun g₁ h1 g₂ h2 => h75.isSeparable.2.1 g₁ (hU₁_sub h1) g₂ (hU₁_sub h2),
      fun v g₁ h1 g₂ h2 => h75.isSeparable.2.2 v g₁ (hU₁_sub h1) g₂ (hU₁_sub h2)⟩
    intro g hg
    have hgU := hU₁_sub hg
    have hval := h75.isSeparable.1 g hgU
    have hg_ne_eF : g ≠ .edge eF := by
      rw [hU₁_eq] at hg; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hg)).1
    have hg_ne_eF' : g ≠ .edge eF' := by rw [hU₁_eq] at hg; exact (Finset.mem_erase.mp hg).1
    by_contra hdam
    rw [← EdgeGraph.IsDamaged, EdgeGraph.isDamaged_iff_of_valid hval] at hdam
    rcases hdam with ⟨e, heg, hne⟩ | ⟨v, c, hcv, hnot⟩
    · have he_unc : e ∈ G.uncolored st.χ := by
        cases g with
        | fan g' =>
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
          rcases heg with rfl | rfl
          · exact EdgeGraph.mem_uncolored.mpr ⟨hval.2.2.2.2.1, hval.2.2.2.2.2.2.1⟩
          · exact EdgeGraph.mem_uncolored.mpr ⟨hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.2.1⟩
        | edge g' =>
          simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at heg
          subst heg; exact EdgeGraph.mem_uncolored.mpr ⟨hval.1, hval.2.2.1⟩
      rcases hunc_only e he_unc hne with h1 | h2
      · obtain ⟨_, _, _, _, hfe⟩ := hFeF
        exact Finset.disjoint_left.mp (h75.isSeparable.2.1 g hgU (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1 hg_ne_eF)
          heg (by simp [UComponent.edges, UEdge.edges, ← hfe, h1])
      · obtain ⟨_, _, _, _, hfe'⟩ := hFeF'
        exact Finset.disjoint_left.mp (h75.isSeparable.2.1 g hgU (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1 hg_ne_eF')
          heg (by simp [UComponent.edges, UEdge.edges, ← hfe', h2])
    · have hc_miss := hval.colorAt_mem_miss hcv
      rcases hmiss_rem v c hc_miss hnot with
        ⟨l, hl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_sdiff.mp (hFA.2 l hl)).2 (mem_assignedColors.mpr ⟨g, hgU, hcv⟩)
      · have he_col : (UComponent.edge eF).colorAt F.center = some F.prime := by
          simp [UComponent.colorAt, UEdge.colorAt, hFeF.1, hFeF.2.1]
        exact hg_ne_eF (h75.isSeparable.2.2 F.center g hgU (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1 F.prime hcv he_col)
      · exact (Finset.mem_sdiff.mp (hFA'.2 l hl)).2 (mem_assignedColors.mpr ⟨g, hgU, hcv⟩)
      · have he_col : (UComponent.edge eF').colorAt F'.center = some F'.prime := by
          simp [UComponent.colorAt, UEdge.colorAt, hFeF'.1, hFeF'.2.1]
        exact hg_ne_eF' (h75.isSeparable.2.2 F'.center g hgU (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1 F'.prime hcv he_col)
  have hvd_ℱ₁ : FansVertexDisjoint ℱ₁ := fun F₁ h1 F₂ h2 hne =>
    h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
      F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne
  have hmatch' : FansMatchUEdges U₁ α ℱ₁ := by
    refine ⟨?_, ?_⟩
    · intro F'' hF''
      obtain ⟨hne_F', hF''_eF⟩ := Finset.mem_erase.mp hF''
      obtain ⟨hne_F, hF''mem⟩ := Finset.mem_erase.mp hF''_eF
      obtain ⟨e'', he'', hFe''⟩ := hinv.matchesUEdges.1 F'' hF''mem
      have hne1 : UComponent.edge e'' ≠ UComponent.edge eF := by
        intro h; have hee := UComponent.edge.inj h; subst hee
        exact Finset.disjoint_left.mp (h75.vertexDisjoint.disjoint_vertexSet hF''mem hFmem hne_F)
          (by simp : F''.center ∈ F''.vertexSet) (by simp [hFe''.1.trans hFeF.1.symm])
      have hne2 : UComponent.edge e'' ≠ UComponent.edge eF' := by
        intro h; have hee := UComponent.edge.inj h; subst hee
        exact Finset.disjoint_left.mp (h75.vertexDisjoint.disjoint_vertexSet hF''mem hF'mem hne_F')
          (by simp : F''.center ∈ F''.vertexSet) (by simp [hFe''.1.trans hFeF'.1.symm])
      refine ⟨e'', EdgeGraph.mem_uEdgesOfColor.mpr ⟨?_, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩, hFe''⟩
      rw [hU₁_eq]
      exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, (EdgeGraph.mem_uEdgesOfColor.mp he'').1⟩⟩
    · intro e'' he''
      have he''_U₁ : UComponent.edge e'' ∈ U₁ := (EdgeGraph.mem_uEdgesOfColor.mp he'').1
      have he''_old : e'' ∈ EdgeGraph.uEdgesOfColor st.U α :=
        EdgeGraph.mem_uEdgesOfColor.mpr ⟨hU₁_sub he''_U₁, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩
      obtain ⟨F'', hF''mem, hFe''⟩ := hinv.matchesUEdges.2 e'' he''_old
      rw [hU₁_eq] at he''_U₁
      have hne1 : F'' ≠ F := by
        intro h; subst h
        have h1 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFe''
        have h2 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFeF
        rw [h1] at h2; have hee := Option.some.inj h2; subst hee
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase he''_U₁)).1 rfl
      have hne2 : F'' ≠ F' := by
        intro h; subst h
        have h1 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFe''
        have h2 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFeF'
        rw [h1] at h2; have hee := Option.some.inj h2; subst hee
        exact (Finset.mem_erase.mp he''_U₁).1 rfl
      exact ⟨F'', Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hF''mem⟩⟩, hFe''⟩
  have hS₁_eq : st.S \ ((st.pref F).toFinset ∪ (st.pref F').toFinset) =
      ℱ₁.biUnion fun G => (st.pref G).toFinset := by
    have hdisj_eF : ∀ F₁ ∈ st.ℱ.erase F, ∀ F₂ ∈ st.ℱ.erase F, F₁ ≠ F₂ →
        Disjoint (st.pref F₁).toFinset (st.pref F₂).toFinset := fun F₁ h1 F₂ h2 hne =>
      h75.pref_edge_disjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
    have hF'_eF : F' ∈ st.ℱ.erase F := Finset.mem_erase.mpr ⟨hFF'.symm, hF'mem⟩
    rw [biUnion_erase_eq_sdiff hdisj_eF hF'_eF,
        biUnion_erase_eq_sdiff h75.pref_edge_disjoint hFmem, ← h75.S_eq_union,
        sdiff_union_eq_sdiff_sdiff]
  refine ⟨hU₁_sep, hmatch', hvd_ℱ₁, hS₁_eq, ?_⟩
  intro F'' hF''
  obtain ⟨hne_F', hF''_eF⟩ := Finset.mem_erase.mp hF''
  obtain ⟨hne_F, hF''mem⟩ := Finset.mem_erase.mp hF''_eF
  have hvd1 := h75.vertexDisjoint.disjoint_vertexSet hF''mem hFmem hne_F
  have hvd2 := h75.vertexDisjoint.disjoint_vertexSet hF''mem hF'mem hne_F'
  have hFA'' := h75.uAvoiding F'' hF''mem; have hF''v := hFA''.1
  have hF''_nt := hinv.nonTrivial F'' hF''mem
  have hc''_not_F : F''.center ∉ F.vertexSet := Finset.disjoint_left.mp hvd1 (by simp : F''.center ∈ F''.vertexSet)
  have hc''_not_F' : F''.center ∉ F'.vertexSet := Finset.disjoint_left.mp hvd2 (by simp : F''.center ∈ F''.vertexSet)
  have hc''_not_vsP : F''.center ∉ vsP.take ((st.pref F).length + 1) := by
    rw [← hvs_eq]; exact hinv.centers_disjoint_prefs F hFmem F'' hF''mem hne_F.symm
  have hc''_not_vsP' : F''.center ∉ vsP'.take ((st.pref F').length + 1) := by
    rw [← hvs'_eq]; exact hinv.centers_disjoint_prefs F' hF'mem F'' hF''mem hne_F'.symm
  have hinc_c'' : ∀ e ∈ G.edges, F''.center ∈ G.ends e → χ₃ e = st.χ e := by
    intro e _ hc_e
    refine hedges e ?_ ?_ ?_ ?_
    · intro hm; rw [VizingFan.leafEdges, List.mem_map] at hm
      obtain ⟨l, hl, rfl⟩ := hm; rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hc_e
      rcases hc_e with hc | hc
      · exact hc''_not_F (by simp [hc])
      · exact hc''_not_F (by simp [hc, VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · intro hm; rw [VizingFan.leafEdges, List.mem_map] at hm
      obtain ⟨l, hl, rfl⟩ := hm; rw [(hF'.leaf_edges_mem l hl).2, Sym2.mem_iff] at hc_e
      rcases hc_e with hc | hc
      · exact hc''_not_F' (by simp [hc])
      · exact hc''_not_F' (by simp [hc, VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · intro hm
      exact edge_not_incident_of_not_mem_walkVertices (hwP.take _ hPF_le) hc''_not_vsP (hPF_eq ▸ hm) hc_e
    · intro hm
      exact edge_not_incident_of_not_mem_walkVertices (hwP'.take _ hPF'_le) hc''_not_vsP' (hPF'_eq ▸ hm) hc_e
  have hmiss_c''_eq : G.miss κ χ₃ F''.center = G.miss κ st.χ F''.center :=
    miss_eq_of_eq_on_incident hinc_c''
  have hedge_F'' : ∀ e ∈ F''.leafEdges, χ₃ e = st.χ e := by
    intro e he; rw [VizingFan.leafEdges, List.mem_map] at he; obtain ⟨l'', hl'', rfl⟩ := he
    exact hinc_c'' l''.edge (hF''v.leaf_edges_mem l'' hl'').1
      (by rw [(hF''v.leaf_edges_mem l'' hl'').2]; exact Sym2.mem_mk_left _ _)
  have hl_miss : ∀ l ∈ F''.leaves, l.color ∈ G.miss κ χ₃ l.vertex := by
    intro l hl; by_contra hnot
    have hlv1 : l.vertex ∉ F.vertexSet := Finset.disjoint_left.mp hvd1
      (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    have hlv2 : l.vertex ∉ F'.vertexSet := Finset.disjoint_left.mp hvd2
      (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    rcases hmiss_rem l.vertex l.color (hF''v.leaf_color_miss l hl) hnot with
      ⟨l', hl', hvv, _⟩ | ⟨hvc, _⟩ | ⟨l', hl', hvv, _⟩ | ⟨hvc, _⟩
    · exact hlv1 (by rw [hvv]; simp [VizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
    · exact hlv1 (by simp [hvc])
    · exact hlv2 (by rw [hvv]; simp [VizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
    · exact hlv2 (by simp [hvc])
  have hF''_new : G.IsVizingFan κ χ₃ F'' :=
    isVizingFan_of_agree_on_vertices hF''v hedge_F''
      (by rw [hmiss_c''_eq]; exact hF''v.prime_miss) hl_miss (fun h => by rw [hmiss_c''_eq]; exact h)
  have hF''_nt_new : ¬ F''.IsTrivial G κ χ₃ := by
    simp only [VizingFan.IsTrivial, hmiss_c''_eq]; exact hF''_nt
  have hF''_av : G.IsUAvoiding κ χ₃ U₁ F'' := by
    refine ⟨hF''_new, fun l hl => Finset.mem_sdiff.mpr ⟨hl_miss l hl, ?_⟩⟩
    intro hmem
    exact (Finset.mem_sdiff.mp (hFA''.2 l hl)).2 (assignedColors_subset_of_subset hU₁_sub _ hmem)
  obtain ⟨hP''_spec, hP''_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF''v hF''_nt
  obtain ⟨hP''_spec1, _, _⟩ := EdgeGraph.vizingPath_spec hχ₃ hF''_new hF''_nt_new
  obtain ⟨vs'', hw'', hh'', _, _⟩ := hP''_spec.1.1
  have hPF''_le := (h75.pref_is_prefix F'' hF''mem).1
  have hPF''_eq := (h75.pref_is_prefix F'' hF''mem).2
  have hwalk_eq : walkVerticesFrom G F''.center (st.pref F'') =
      vs''.take ((st.pref F'').length + 1) := by
    conv_lhs => rw [hPF''_eq]; exact walkVerticesFrom_take hw'' hh'' hPF''_le
  have hpref_agree : ∀ e ∈ st.pref F'', χ₃ e = st.χ e := by
    intro e he
    refine hedges e ?_ ?_ ?_ ?_
    · intro hm; rw [VizingFan.leafEdges, List.mem_map] at hm; obtain ⟨l, hl, rfl⟩ := hm
      have hnc := hinv.centers_disjoint_prefs F'' hF''mem F hFmem hne_F
      rw [hwalk_eq] at hnc
      exact edge_not_incident_of_not_mem_walkVertices (hw''.take _ hPF''_le) hnc (hPF''_eq ▸ he)
        (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
    · intro hm; rw [VizingFan.leafEdges, List.mem_map] at hm; obtain ⟨l, hl, rfl⟩ := hm
      have hnc' := hinv.centers_disjoint_prefs F'' hF''mem F' hF'mem hne_F'
      rw [hwalk_eq] at hnc'
      exact edge_not_incident_of_not_mem_walkVertices (hw''.take _ hPF''_le) hnc' (hPF''_eq ▸ he)
        (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
    · intro hm
      exact Finset.disjoint_left.mp (h75.pref_edge_disjoint F'' hF''mem F hFmem hne_F)
        (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hm)
    · intro hm
      exact Finset.disjoint_left.mp (h75.pref_edge_disjoint F'' hF''mem F' hF'mem hne_F')
        (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hm)
  obtain ⟨z'', hz''⟩ : ∃ z, G.IsPathFrom F''.center z (st.pref F'') := by
    rw [hPF''_eq]; exact hP''_spec.1.1.take _ hPF''_le
  have hAlt''_old : EdgeGraph.AltColors st.χ F''.lastColor F''.prime (st.pref F'') := by
    rw [hPF''_eq]; exact altColors_take (hP''_spec.first_altColors_of_miss hF''v.prime_miss hP''_ne).1 _
  exact ⟨hF''_av, hF''_nt_new,
    eq_take_of_isMaxAltPathFrom hχ₃ hP''_spec1 hF''_new.prime_miss hz''
      (altColors_congr hAlt''_old hpref_agree)⟩

end Vizing
