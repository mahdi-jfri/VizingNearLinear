module

public import Vizing.MultiConstruct.UpdatePathCase3
public import Vizing.ConstructUFans.UpdatePathStep

/-!
# Unified `multiVizingAt` step lemmas and shared two-fan cleanup (Appendix A.3, Section 7.2)

This file factors out the shared single-fan activation and two-fan cleanup lemmas reused by
Cases 1, 2, and **new Case 2'** of multigraph Algorithm 5 (`multiUpdatePath`), reusing
`list_getD_eq_getElem` and `colorCount_update_none_exact` from
`Vizing/ConstructUFans/UpdatePathStep.lean`:

* `multiVizingAt_case1_step`: unified specification of `multiVizingAt G κ χ₁ F` when an
  even-indexed edge `P[m]` (`m = 0` or `m ≥ 2` even, color `c = G.multiVizingColor κ χ F`) of
  `P = G.multiVizingPath κ χ F` is uncolored.
* `multiVizingAt_case2_step`: specification of `multiVizingAt G κ χ₁ F` (and `G.multiVizing`)
  when a positive-indexed edge `P[m]` (`m ≥ 1`) of `P = G.multiVizingPath κ χ F` is uncolored.
* `twoMultiFan_cleanup_inv`: shared cleanup lemma proving that after removing `F, F'` from `ℱ`,
  `e_F, e_{F'}` from `U`, and `P_F ∪ P_{F'}` from `S`, `U₁` stays separable and every remaining
  fan `F'' ∈ (st.ℱ.erase F).erase F'` stays valid, non-trivial, `U₁`-avoiding, with its prefix
  unchanged (serving Case 1, Case 2, AND Case 2' via Strengthened Invariant 7.5(2)).
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-- Helper: for any positive index `m > 0`, `P[m]` on a simple path `P` starting at `F.center`
cannot be an edge of `F.leafEdges` (since `vs.Nodup` prevents `F.center` from reappearing). -/
theorem path_getElem_not_mem_multiLeafEdges [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {P : List E} {vs : List V} (hw : G.WalkVertices P vs) (hh : vs.head? = some F.center)
    (hnodup : vs.Nodup) {m : ℕ} (hm0 : 0 < m) (hm : m < P.length) :
    P[m] ∉ F.leafEdges := by
  intro hmem
  rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
  obtain ⟨l, hl, heq⟩ := hmem
  have hvl := hw.1
  have hstep := (hw.2 m hm).2
  have hc_in : F.center ∈ G.ends P[m] := by
    rw [← heq, (hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _
  have hv0 : vs[0]'(by omega) = F.center := by
    cases vs with | nil => simp at hvl | cons a t => simpa using hh
  rw [hstep, Sym2.mem_iff] at hc_in
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  rcases hc_in with h1 | h2
  · have hfin := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨m, by omega⟩) (hv0.trans h1)
    have hval : 0 = m := by simpa using congrArg Fin.val hfin
    omega
  · have hfin := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨m + 1, by omega⟩) (hv0.trans h2)
    have hval : 0 = m + 1 := by simpa using congrArg Fin.val hfin
    omega

/-- Unified specification of `multiVizingAt G κ χ₁ F` when an even-indexed edge `P[m]`
(`χ P[m] = some (G.multiVizingColor κ χ F)`) of `P = G.multiVizingPath κ χ F` has been uncolored
in `χ₁` (covering both `m = 0` and `m ≥ 2` even).

Departure from the paper: when Case 1 of `Update-Path` (`build-ufans.tex:156–158`) uncolors
`P[0]`, `F'` can lose condition 3 of Definition A.2 so calling `multiVizing` literally recolors
`P[0]` and destroys the u-fan. The `m = 0` case verifies that `multiVizingAt` rotates `F'` directly
along `parentChain (multiRepeatIndex F')` and colors `e_j ← c`, keeping `P[0]` uncolored and
`α ∈ miss(u')`. See `corrections/paper.md`, "`Update-Path`, Case 1". -/
theorem multiVizingAt_case1_step [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {P : List E} {vs : List V} {y : V}
    (hP : G.IsMaxAltPathFrom κ χ F.prime (G.multiVizingColor κ χ F) F.center y P)
    (hw : G.WalkVertices P vs) (hh : vs.head? = some F.center) (hnodup : vs.Nodup)
    (hP_eq : P = G.multiVizingPath κ χ F)
    {m : ℕ} (hm : m < P.length) (hm_even : m % 2 = 0)
    (hχ₁_em : χ₁ P[m] = none)
    (hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = χ e)
    (hχ₁_F : ∀ e ∈ F.leafEdges, e ≠ P[m] → χ₁ e = χ e)
    (hmiss_c : F.prime ∈ G.miss κ χ₁ F.center)
    (hmiss_u_pos : 0 < m → G.miss κ χ₁ F.center = G.miss κ χ F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ₁ l.vertex)
    (hmiss_ck_z : G.multiVizingColor κ χ F ∈ G.miss κ χ₁ (vs[m]'(by rw [hw.1]; omega))) :
    let c := G.multiVizingColor κ χ F
    let res := multiVizingAt G κ χ₁ F
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ 2 * G.deg F.center + μ + m + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → e ∉ P.take m → res.1 e = χ₁ e) ∧
    res.1 P[m] = none ∧
    F.prime ∈ G.miss κ res.1 (vs[m]'(by rw [hw.1]; omega)) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∈ G.miss κ χ₁ z → d ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (z = F.center ∧ d = F.prime)) ∧
    (∀ v d, d ∈ G.miss κ χ₁ v → d ∉ G.miss κ res.1 v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨
      (v = F.center ∧ (d = F.prime ∨ d = c)) ∨
      v = vs[m]'(by rw [hw.1]; omega)) ∧
    (∀ γ, EdgeGraph.colorCount G res.1 γ ≤
      EdgeGraph.colorCount G χ₁ γ + if γ = c then 1 else 0) := by
  obtain ⟨hj1, hcj⟩ := G.multiVizingRepeatIndex_spec hF hnt
  obtain ⟨_, hP_ne, hc_not_u, hc_Icc, hα_Icc⟩ := G.multiVizingPath_spec hχ hF hnt
  set c := G.multiVizingColor κ χ F
  set j := G.multiVizingRepeatIndex κ χ F
  have hj : j < F.leaves.length := by omega
  have hvl := hw.1
  have hAlt := (hP.first_altColors_of_miss hF.prime_miss (by rw [hP_eq]; exact hP_ne)).1
  have hcol_m : χ P[m] = some c := by
    have := hAlt m hm; simp only [hm_even, ↓reduceIte] at this; exact this
  by_cases hm0 : m = 0
  · subst hm0
    have hvs0 : vs[0]'(by omega) = F.center := by
      cases vs with | nil => simp at hvl | cons a t => simpa using hh
    have hc_u : c ∈ G.miss κ χ₁ F.center := hvs0 ▸ hmiss_ck_z
    -- Every edge on `F.parentChainEdges j` has index `r ≤ j`, so its color is in `C_{p(r)}` with
    -- `p(r) < r ≤ j`, disjoint from `C_j ∋ c`; thus `e ≠ P[0]` and `χ₁ e = χ e`.
    have hagree_chain : ∀ e ∈ F.parentChainEdges j, χ₁ e = χ e := by
      intro e he
      obtain ⟨r, hrj, hr, rfl⟩ := hF.mem_parentChainEdges_exists hj he
      refine hχ₁_F _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩) ?_
      intro heq
      cases r with
      | zero =>
        have h0 := hF.first_uncolored
        rw [heq, hcol_m] at h0; simp at h0
      | succ s =>
        obtain ⟨hp_lt, d, hd_mem, hd_eq⟩ := hF.parent_spec (s + 1) hr (by omega)
        rw [heq, hcol_m] at hd_eq
        have hdc : c = d := Option.some.inj hd_eq
        subst hdc
        have hpeq := hF.init_index_unique (by omega) hj1 hd_mem hcj
        omega
    have hspec := multiVizingAt_spec_truncZero hχ hχ₁ hF hnt hcol_m hχ₁_em hagree_chain
      hmiss_l hmiss_c hc_u
    dsimp only at hspec ⊢
    refine ⟨hspec.1, by have := hspec.2.1; omega, hspec.2.2.1,
      fun e heF _ => hspec.2.2.2.1 e heF,
      hspec.2.2.2.2.1,
      by rw [hvs0]; exact hspec.2.2.2.2.2.1,
      ?_, ?_, hspec.2.2.2.2.2.2.1⟩
    · intro z d hd hd₁ hd'
      rcases hspec.2.2.2.2.2.2.2 z d hd₁ hd' with ⟨rfl, rfl⟩ | hleaf
      · exact absurd hd hc_not_u
      · exact Or.inl hleaf
    · intro v d hd₁ hd'
      rcases hspec.2.2.2.2.2.2.2 v d hd₁ hd' with ⟨rfl, rfl⟩ | hleaf
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Or.inl hleaf
  · have hmpos : 0 < m := by omega
    have hPm_not_F : P[m] ∉ F.leafEdges := path_getElem_not_mem_multiLeafEdges hF hw hh hnodup hmpos hm
    have hmiss_u_eq : G.miss κ χ₁ F.center = G.miss κ χ F.center := hmiss_u_pos hmpos
    have hF₁ : G.IsMultiVizingFan κ μ χ₁ F :=
      isMultiVizingFan_of_agree_on_vertices hF
        (fun e he => hχ₁_F e he (fun h => hPm_not_F (h ▸ he))) hmiss_u_eq hmiss_l
    have hnt₁ : ¬ F.IsTrivial G κ χ₁ := by
      simp only [MultiVizingFan.IsTrivial, hmiss_u_eq]; exact hnt
    have hcol₁_eq : G.multiVizingColor κ χ₁ F = c :=
      (multiRepeatColor_eq hnt₁).symm.trans (multiRepeatColor_eq hnt)
    have hQ_max : G.IsMaxAltPathFrom κ χ₁ F.prime c F.center (vs[m]'(by omega)) (P.take m) := by
      have hQ0 := isMaxAltPathFrom_take_update_none hχ hP hw hh hnodup hF.prime_miss hm
      refine ⟨⟨hQ0.1.1, Or.inr (altColors_congr (altColors_take hAlt m) hχ₁_Q)⟩, ?_, ?_⟩
      · intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this; omega
      · intro _; exact ⟨Or.inl hmiss_c, Or.inr hmiss_ck_z⟩
    obtain ⟨hP1_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ₁ hF₁ hnt₁
    rw [hcol₁_eq] at hP1_spec
    have hQ_uniq := hP1_spec.unique hχ₁ hQ_max
    have hQ_eq : G.multiVizingPath κ χ₁ F = P.take m := hQ_uniq.1
    have hy₁ : G.multiVizingPathEnd κ χ₁ F = vs[m]'(by omega) := hQ_uniq.2
    have hspec := multiVizingAt_spec_truncPos hχ₁ hF hnt hF₁ hnt₁ hP hw hmpos hm hQ_eq hy₁
    have hPm_not_Q : P[m] ∉ P.take m := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      simp only [List.length_take, List.getElem_take] at hi heq
      have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
      have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m, hm⟩) heq
      have hval : i = m := by simpa using congrArg Fin.val hfin
      omega
    have hα_flip_z : F.prime ∈ G.miss κ (flipPath χ₁ F.prime c (P.take m)) (vs[m]'(by omega)) := by
      rw [← flipPath_reverse]
      exact hQ_max.reverse.miss_flipPath_start_mem_left hχ₁ hα_Icc hmiss_ck_z
    have hα_res_z : F.prime ∈ G.miss κ (multiVizingAt G κ χ₁ F).1 (vs[m]'(by omega)) := by
      rw [hspec.1]
      have hne_α_leaf : ∀ l ∈ F.leaves, vs[m]'(by omega) = l.vertex → F.prime ∉ l.colors := by
        intro l hl hv_eq hαl
        have hstep_prev := hw.2 (m - 1) (by omega)
        have hodd : (m - 1) % 2 ≠ 0 := by omega
        have hcol_prev := hAlt (m - 1) (by omega)
        simp only [hodd, ↓reduceIte] at hcol_prev
        have hz_mem : vs[m]'(by omega) ∈ G.ends P[m - 1] := by
          rw [hstep_prev.2]
          have hidx : m - 1 + 1 = m := by omega
          simp only [hidx]; exact Sym2.mem_mk_right _ _
        have hα_not_z : F.prime ∉ G.miss κ χ (vs[m]'(by omega)) :=
          EdgeGraph.not_mem_miss_of_color hstep_prev.1 hz_mem hcol_prev
        exact hα_not_z (hv_eq ▸ hF.leaf_colors_miss l hl hαl)
      have hz_ne_u : vs[m]'(by omega) ≠ F.center := by
        intro heq
        have hv0 : vs[0]'(by omega) = F.center := by
          cases vs with | nil => simp at hvl | cons a t => simpa using hh
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hfin := hinj (a₁ := ⟨m, by omega⟩) (a₂ := ⟨0, by omega⟩) (heq.trans hv0.symm)
        have hval : m = 0 := by simpa using congrArg Fin.val hfin
        omega
      -- `multiVizing` applies `update (rotateMultiFan (flipPath ...) F target) ... (some c)`:
      -- since `z = vs[m] ≠ F.center` and `c ≠ F.prime` and `F.prime ∉ C_r` when `z = v_r`,
      -- `F.prime` stays in `miss` at `z`.
      have hne_cα : c ≠ F.prime := multiVizingColor_ne_prime hF hnt
      have hmiss_after_rot : ∀ (t : ℕ) (ht : t < F.leaves.length),
          F.prime ∈ G.miss κ
            (Function.update (EdgeGraph.rotateMultiFan (flipPath χ₁ F.prime c (P.take m)) F t)
              (F.leaves[t]'ht).edge (some c)) (vs[m]'(by omega)) := by
        intro t ht
        set χf := flipPath χ₁ F.prime c (P.take m)
        -- If `F.prime ∉ miss`, there is an `F.prime`-colored edge incident to `z` after update+rotate.
        by_contra hnot
        have hbounds : 1 ≤ F.prime ∧ F.prime ≤ κ := Finset.mem_Icc.mp hα_Icc
        obtain ⟨e, he, hze, hce⟩ := EdgeGraph.exists_edge_of_not_mem_miss hα_Icc hnot
        by_cases het : e = (F.leaves[t]'ht).edge
        · subst het; simp only [Function.update_self, Option.some.injEq] at hce
          exact hne_cα hce
        · rw [Function.update_of_ne het] at hce
          by_cases hch : e ∈ F.parentChainEdges t
          · obtain ⟨r, _, hr, rfl⟩ := hF.mem_parentChainEdges_exists ht hch
            have hvc_f := hF₁.parentChain_isValidRotationChain ht
            have hne_r : (F.leaves[r]'hr).edge ∈ F.parentChainEdges t := hch
            obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hne_r
            have hlt_s : s + 1 < (F.parentChainEdges t).length := by
              by_contra hnot_s
              have hseq : s = (F.parentChainEdges t).length - 1 := by omega
              subst hseq
              rw [← hget, EdgeGraph.rotateMultiFan,
                EdgeGraph.rotateChain_getElem_last χf hvc_f.es_nodup hvc_f.nonempty] at hce
              simp at hce
            rw [← hget, EdgeGraph.rotateMultiFan,
              EdgeGraph.rotateChain_getElem_lt χf hvc_f.es_nodup hlt_s] at hce
            have hp : ∀ (a : ℕ) (ha : a < F.leaves.length), 0 < a → F.leaves[a].parent < a :=
              fun a ha hpos => hF.parent_lt ha hpos
            have helen := F.parentChainEdges_length hp ht
            have hs' : s + 1 < (F.parentChain t).length := by rwa [helen] at hlt_s
            obtain ⟨hr1, hpos1, hpar⟩ := (F.parentChain_spec hp ht).2.2.2 s hs'
            rw [F.parentChainEdges_getElem hp ht hlt_s] at hce
            have hle_t : (F.parentChain t)[s + 1]'hs' < F.leaves.length := hr1
            -- If `e_next ∈ P.take m`, then `e_next` is incident to `F.center`, so `e_next = P[0]`,
            -- and `flipPath` turned `c` into `F.prime`; wait: then `z` is `F.leaves[r].vertex`
            -- where `r = (F.parentChain t)[s] = parent((F.parentChain t)[s+1]) = j`!
            -- Wait: can `z = F.leaves[j].vertex`? NO, because `c ∈ C_j ⊆ miss_χ(v_j)` while
            -- `χ P[m] = some c` is incident to `z = vs[m]`!
            have hstep_m := hw.2 m hm
            have hz_in_Pm : vs[m]'(by omega) ∈ G.ends P[m] := by
              rw [hstep_m.2]; exact Sym2.mem_mk_left _ _
            have hc_not_z : c ∉ G.miss κ χ (vs[m]'(by omega)) :=
              EdgeGraph.not_mem_miss_of_color hstep_m.1 hz_in_Pm hcol_m
            have hm_r := (hF.leaf_edges_mem _ (List.getElem_mem hr)).2
            rw [hm_r, Sym2.mem_iff] at hze
            have hz_vr : vs[m]'(by omega) = (F.leaves[r]'hr).vertex :=
              hze.resolve_left hz_ne_u
            set r1 := (F.parentChain t)[s + 1]'hs'
            have hr_eq_s : r = (F.parentChain t)[s]'(by omega) := by
              rw [F.parentChainEdges_getElem hp ht (by omega)] at hget
              have hs_lt : (F.parentChain t)[s]'(by omega) < F.leaves.length := by
                rw [← hpar]; exact lt_trans (hp _ hr1 hpos1) hr1
              exact hF.leafEdge_inj hr hs_lt hget.symm
            by_cases hmemQ : (F.leaves[r1]'hr1).edge ∈ P.take m
            · -- `e_{r1} ∈ P.take m`: since `e_{r1}` is incident to `F.center`, `e_{r1} = P[0]` (color `c`),
              -- so `parent(r1) = j`, hence `r = j`, so `z = v_j`, contradicting `c ∉ miss_χ(z)`!
              obtain ⟨_, d, hd_mem, hd_eq⟩ := hF.parent_spec r1 hr1 hpos1
              have he_r1_col : χ (F.leaves[r1]'hr1).edge = some c := by
                have hQ_col := hχ₁_Q _ hmemQ
                have hce' : swapColor F.prime c (χ₁ (F.leaves[r1]'hr1).edge) = some F.prime := by
                  have hce1 : flipPath χ₁ F.prime c (P.take m) (F.leaves[r1]'hr1).edge = some F.prime := hce
                  rwa [flipPath_of_mem _ _ _ hmemQ] at hce1
                rw [hQ_col, hd_eq] at hce'
                simp only [swapColor] at hce'
                split_ifs at hce' with h1 h2
                · exfalso
                  have hα_u := hF.prime_miss
                  have hmr1 := hF.leaf_edges_mem _ (List.getElem_mem hr1)
                  exact (EdgeGraph.mem_miss.mp hα_u).2 _ hmr1.1
                    (by rw [hmr1.2]; exact Sym2.mem_mk_left _ _) (h1 ▸ hd_eq)
                · rw [hd_eq, h2]
                · exact absurd (Option.some.inj hce') (fun h => h1 h)
              have hpar_j : (F.leaves[r1]'hr1).parent = j := hF.parent_unique hr1 hpos1 hj1 he_r1_col hcj
              have hr_j : r = j := by rw [hr_eq_s, ← hpar, hpar_j]
              subst hr_j
              exact hc_not_z (hz_vr ▸ hF.leaf_colors_miss _ (List.getElem_mem hr) hcj)
            · -- `e_{r1} ∉ P.take m`: `χf e_{r1} = χ₁ e_{r1} = χ e_{r1} ∈ C_r`, so `F.prime ∈ C_r`,
              -- contradicting `hne_α_leaf`!
              dsimp only [χf] at hce
              rw [flipPath_of_not_mem _ _ _ hmemQ] at hce
              have he_ne_Pm : (F.leaves[r1]'hr1).edge ≠ P[m] := fun h =>
                hPm_not_F (h ▸ by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr1, rfl⟩)
              rw [hχ₁_F _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr1, rfl⟩) he_ne_Pm] at hce
              obtain ⟨_, d, hd_mem, hd_eq⟩ := hF.parent_spec r1 hr1 hpos1
              rw [hce] at hd_eq
              have hdeq : F.prime = d := Option.some.inj hd_eq
              subst hdeq
              have hmem_r : F.prime ∈ (F.leaves[r]'hr).colors := by
                have hpar_r : (F.leaves[r1]'hr1).parent = r := hpar.trans hr_eq_s.symm
                simpa [hpar_r] using hd_mem
              exact hne_α_leaf _ (List.getElem_mem hr) hz_vr hmem_r
          · rw [EdgeGraph.rotateMultiFan, EdgeGraph.rotateChain_of_not_mem _ _ hch] at hce
            exact (EdgeGraph.mem_miss.mp hα_flip_z).2 e he hze hce
      have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
      have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
      have hj₁_eq : G.multiVizingRepeatIndex κ χ₁ F = j :=
        (multiRepeatIndex_eq hnt₁).symm.trans (multiRepeatIndex_eq hnt)
      dsimp only [EdgeGraph.multiVizing]
      simp only [hnt₁, ↓reduceIte, hcol₁_eq, hQ_eq, hj₁_eq, hj, ↓reduceDIte]
      by_cases hyj : G.multiVizingPathEnd κ χ₁ F ≠ (F.leaves[j]'hj).vertex
      · rw [ite_eq_left_iff.mpr fun h => absurd hyj h]; exact hmiss_after_rot j hj
      · rw [ite_eq_right_iff.mpr fun h => absurd h hyj, dite_eq_left_of_eq_true (eq_true hk1)]
        exact hmiss_after_rot (F.leaves.length - 1) hk1
    have hrem_χ₁ : ∀ v d, d ∈ G.miss κ χ₁ v → d ∉ G.miss κ (multiVizingAt G κ χ₁ F).1 v →
        (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨
        (v = F.center ∧ (d = F.prime ∨ d = c)) ∨
        v = vs[m]'(by omega) := by
      intro v d hd₁ hd'
      rw [hspec.1] at hd'
      rcases (G.multiVizing_spec hχ₁ hF₁).2.2.2 v d hd₁ hd' with
        hleaf | ⟨htriv₁, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
      · exact Or.inl hleaf
      · exact absurd htriv₁ hnt₁
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · rw [hy₁]; exact Or.inr (Or.inr rfl)
    have hcc : ∀ γ, EdgeGraph.colorCount G (multiVizingAt G κ χ₁ F).1 γ ≤
        EdgeGraph.colorCount G χ₁ γ + if γ = c then 1 else 0 := by
      intro γ
      rw [hspec.1]
      have hlen_even : (G.multiVizingPath κ χ₁ F).length % 2 = 0 := by
        rw [hQ_eq, List.length_take]; omega
      have h := colorCount_multiVizing_even_le hχ₁ hF₁ hnt₁ hlen_even γ
      rwa [hcol₁_eq] at h
    exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
      by rw [hspec.2.2.2.2.1 P[m] hPm_not_F hPm_not_Q, hχ₁_em],
      hα_res_z, hspec.2.2.2.2.2, hrem_χ₁, hcc⟩

/-- Specification of `multiVizingAt G κ χ₁ F` (and `G.multiVizing κ χ₁ F`) when a positive-indexed
edge `P[m]` (`0 < m < P.length`) of `P = G.multiVizingPath κ χ F` is uncolored in `χ₁`.
Used in Case 2 and Case 2' of multigraph `Update-Path`. -/
theorem multiVizingAt_case2_step [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {P : List E} {vs : List V} {y : V}
    (hP : G.IsMaxAltPathFrom κ χ F.prime (G.multiVizingColor κ χ F) F.center y P)
    (hw : G.WalkVertices P vs) (hh : vs.head? = some F.center) (hnodup : vs.Nodup)
    (hP_eq : P = G.multiVizingPath κ χ F)
    {m : ℕ} (hm0 : 0 < m) (hm : m < P.length)
    (hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = χ e)
    (hχ₁_F : ∀ e ∈ F.leafEdges, χ₁ e = χ e)
    (hmiss_u_eq : G.miss κ χ₁ F.center = G.miss κ χ F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ₁ l.vertex)
    (hmiss_end : (if m % 2 = 0 then G.multiVizingColor κ χ F else F.prime) ∈
      G.miss κ χ₁ (vs[m]'(by rw [hw.1]; omega))) :
    let c := G.multiVizingColor κ χ F
    let res := multiVizingAt G κ χ₁ F
    res = G.multiVizing κ χ₁ F ∧
    G.IsMultiVizingFan κ μ χ₁ F ∧
    ¬ F.IsTrivial G κ χ₁ ∧
    G.multiVizingPath κ χ₁ F = P.take m ∧
    G.multiVizingPathEnd κ χ₁ F = vs[m]'(by rw [hw.1]; omega) ∧
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ 2 * G.deg F.center + μ + m + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → e ∉ P.take m → res.1 e = χ₁ e) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∈ G.miss κ χ₁ z → d ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (z = F.center ∧ d = F.prime)) ∧
    (∀ v d, d ∈ G.miss κ χ₁ v → d ∉ G.miss κ res.1 v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨
      (v = F.center ∧ d = F.prime) ∨
      v = vs[m]'(by rw [hw.1]; omega)) ∧
    (∀ γ, EdgeGraph.colorCount G res.1 γ ≤
      EdgeGraph.colorCount G χ₁ γ + if γ = F.prime ∨ γ = c then 1 else 0) := by
  obtain ⟨_, hP_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF hnt
  set c := G.multiVizingColor κ χ F
  have hvl := hw.1
  have hAlt := (hP.first_altColors_of_miss hF.prime_miss (by rw [hP_eq]; exact hP_ne)).1
  have hF₁ : G.IsMultiVizingFan κ μ χ₁ F :=
    isMultiVizingFan_of_agree_on_vertices hF hχ₁_F hmiss_u_eq hmiss_l
  have hnt₁ : ¬ F.IsTrivial G κ χ₁ := by
    simp only [MultiVizingFan.IsTrivial, hmiss_u_eq]; exact hnt
  have hcol₁_eq : G.multiVizingColor κ χ₁ F = c :=
    (multiRepeatColor_eq hnt₁).symm.trans (multiRepeatColor_eq hnt)
  have hmiss_c : F.prime ∈ G.miss κ χ₁ F.center := hmiss_u_eq ▸ hF.prime_miss
  have hQ_max : G.IsMaxAltPathFrom κ χ₁ F.prime c F.center (vs[m]'(by omega)) (P.take m) := by
    have hQ0 := isMaxAltPathFrom_take_update_none hχ hP hw hh hnodup hF.prime_miss hm
    refine ⟨⟨hQ0.1.1, Or.inr (altColors_congr (altColors_take hAlt m) hχ₁_Q)⟩, ?_, ?_⟩
    · intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this; omega
    · intro _
      refine ⟨Or.inl hmiss_c, ?_⟩
      split_ifs at hmiss_end
      · exact Or.inr hmiss_end
      · exact Or.inl hmiss_end
  obtain ⟨hP1_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ₁ hF₁ hnt₁
  rw [hcol₁_eq] at hP1_spec
  have hQ_uniq := hP1_spec.unique hχ₁ hQ_max
  have hQ_eq : G.multiVizingPath κ χ₁ F = P.take m := hQ_uniq.1
  have hy₁ : G.multiVizingPathEnd κ χ₁ F = vs[m]'(by omega) := hQ_uniq.2
  have hspec := multiVizingAt_spec_truncPos hχ₁ hF hnt hF₁ hnt₁ hP hw hm0 hm hQ_eq hy₁
  refine ⟨hspec.1, hF₁, hnt₁, hQ_eq, hy₁, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
    hspec.2.2.2.2.1, hspec.2.2.2.2.2, ?_, ?_⟩
  · intro v d hd₁ hd'
    rw [hspec.1] at hd'
    rcases (G.multiVizing_spec hχ₁ hF₁).2.2.2 v d hd₁ hd' with
      hleaf | ⟨htriv₁, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
    · exact Or.inl hleaf
    · exact absurd htriv₁ hnt₁
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [hy₁]; exact Or.inr (Or.inr rfl)
  · intro γ
    rw [hspec.1]
    have h := colorCount_multiVizing_le hχ₁ hF₁ γ
    rwa [hcol₁_eq] at h

/-! ### Shared two-fan cleanup for Cases 1, 2, and 2' -/

/-- Shared cleanup lemma for Cases 1, 2, and **new Case 2'** of multigraph `Update-Path`:
after activating `F` and `F'` to produce `χ₃`, removing `F, F'` from `ℱ`, `e_F, e_{F'}` from `U`,
and `P_F ∪ P_{F'}` from `S`, proves:
* `U₁` is separable under `χ₃`,
* `MultiFansMatchUEdges U₁ α ℱ₁`, `MultiFansVertexDisjoint ℱ₁`, `S₁ = ℱ₁.biUnion pref`,
* every remaining fan `F'' ∈ ℱ₁` stays `U₁`-avoiding, non-trivial, with `st.pref F''` a prefix of
  `G.multiVizingPath κ χ₃ F''`.

Note: `hedges` allows `χ₃` to differ from `st.χ` on any edge parallel to an edge in `st.pref F'`
(such as `e_new` in Case 2'!), which is handled seamlessly by Strengthened Invariant 7.5(2)
(`pref_not_parallel`) and `centers_disjoint_prefs`! -/
theorem twoMultiFan_cleanup_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    {χ₃ : E → Option ℕ} (hχ₃ : G.IsPartialColoring κ χ₃)
    (hunc_only : ∀ e, e ∈ G.uncolored st.χ → χ₃ e ≠ none →
      e = F.firstEdge (hinv.inv75.uAvoiding F hFmem).1.nonempty ∨
      e = F'.firstEdge (hinv.inv75.uAvoiding F' hF'mem).1.nonempty)
    (hmiss_rem : ∀ v d, d ∈ G.miss κ st.χ v → d ∉ G.miss κ χ₃ v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨
      (v = F.center ∧ d = F.prime) ∨
      (∃ l ∈ F'.leaves, v = l.vertex ∧ d ∈ l.colors) ∨
      (v = F'.center ∧ d = F'.prime))
    (hedges : ∀ e, e ∉ F.leafEdges → e ∉ F'.leafEdges → e ∉ st.pref F →
      (∀ e' ∈ st.pref F', G.ends e ≠ G.ends e') → χ₃ e = st.χ e) :
    let ℱ₁ := (st.ℱ.erase F).erase F'
    let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
    let S₁ := st.S \ ((st.pref F).toFinset ∪ (st.pref F').toFinset)
    G.IsSeparable κ χ₃ U₁ ∧
    MultiFansMatchUEdges U₁ α ℱ₁ ∧
    MultiFansVertexDisjoint ℱ₁ ∧
    S₁ = ℱ₁.biUnion (fun G => (st.pref G).toFinset) ∧
    (∀ F'' ∈ ℱ₁,
      G.IsMultiUAvoiding κ μ χ₃ U₁ F'' ∧
      ¬ F''.IsTrivial G κ χ₃ ∧
      ((st.pref F'').length ≤ (G.multiVizingPath κ χ₃ F'').length ∧
       st.pref F'' = (G.multiVizingPath κ χ₃ F'').take (st.pref F'').length)) := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem; have hF := hFA.1; have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem; have hF' := hFA'.1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, _⟩ := hP'_spec.1.1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hvs_eq : walkVerticesFrom G F.center (st.pref F) = vsP.take ((st.pref F).length + 1) := by
    conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center (st.pref F') = vsP'.take ((st.pref F').length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  set ℱ₁ := (st.ℱ.erase F).erase F'
  set U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
  have hU₁_eq : U₁ = (st.U.erase (.edge eF)).erase (.edge eF') := by
    simp only [U₁, eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF,
      eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF']
  have hU₁_sub : U₁ ⊆ st.U :=
    hU₁_eq ▸ Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hU₁_sep : G.IsSeparable κ χ₃ U₁ := by
    refine ⟨?_, fun g₁ h1 g₂ h2 => h75.isSeparable.2.1 g₁ (hU₁_sub h1) g₂ (hU₁_sub h2),
      fun v g₁ h1 g₂ h2 => h75.isSeparable.2.2 v g₁ (hU₁_sub h1) g₂ (hU₁_sub h2)⟩
    intro g hg
    have hgU : g ∈ st.U := hU₁_sub hg
    have hg_ne_eF' : g ≠ .edge eF' := (Finset.mem_erase.mp (hU₁_eq ▸ hg)).1
    have hg_ne_eF : g ≠ .edge eF := (Finset.mem_erase.mp (Finset.mem_erase.mp (hU₁_eq ▸ hg)).2).1
    have hval := h75.isSeparable.1 g hgU
    by_contra hdam
    change G.IsDamaged κ χ₃ g at hdam
    rw [EdgeGraph.isDamaged_iff_of_valid hval] at hdam
    rcases hdam with ⟨e, heg, hne⟩ | ⟨v, d, hdv, hnot⟩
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
        exact Finset.disjoint_left.mp
          (h75.isSeparable.2.1 g hgU (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1 hg_ne_eF)
          heg (by simp [UComponent.edges, UEdge.edges, ← hfe, h1])
      · obtain ⟨_, _, _, _, hfe'⟩ := hFeF'
        exact Finset.disjoint_left.mp
          (h75.isSeparable.2.1 g hgU (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1 hg_ne_eF')
          heg (by simp [UComponent.edges, UEdge.edges, ← hfe', h2])
    · have hd_miss := hval.colorAt_mem_miss hdv
      rcases hmiss_rem v d hd_miss hnot with
        ⟨l, hl, rfl, hdl⟩ | ⟨rfl, rfl⟩ | ⟨l, hl, rfl, hdl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_sdiff.mp (hFA.2 l hl hdl)).2 (mem_assignedColors.mpr ⟨g, hgU, hdv⟩)
      · have he_col : (UComponent.edge eF).colorAt F.center = some F.prime := by
          simp [UComponent.colorAt, UEdge.colorAt, hFeF.1, hFeF.2.1]
        exact hg_ne_eF (h75.isSeparable.2.2 F.center g hgU (.edge eF)
          (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1 F.prime hdv he_col)
      · exact (Finset.mem_sdiff.mp (hFA'.2 l hl hdl)).2 (mem_assignedColors.mpr ⟨g, hgU, hdv⟩)
      · have he_col : (UComponent.edge eF').colorAt F'.center = some F'.prime := by
          simp [UComponent.colorAt, UEdge.colorAt, hFeF'.1, hFeF'.2.1]
        exact hg_ne_eF' (h75.isSeparable.2.2 F'.center g hgU (.edge eF')
          (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1 F'.prime hdv he_col)
  have hvd_ℱ₁ : MultiFansVertexDisjoint ℱ₁ := fun F₁ h1 F₂ h2 hne =>
    h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
      F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne
  have hmatch' : MultiFansMatchUEdges U₁ α ℱ₁ := by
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
        have h1 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe''
        have h2 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFeF
        rw [h1] at h2; have hee := Option.some.inj h2; subst hee
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase he''_U₁)).1 rfl
      have hne2 : F'' ≠ F' := by
        intro h; subst h
        have h1 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe''
        have h2 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFeF'
        rw [h1] at h2; have hee := Option.some.inj h2; subst hee
        exact (Finset.mem_erase.mp he''_U₁).1 rfl
      exact ⟨F'', Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hF''mem⟩⟩, hFe''⟩
  have hS₁_eq : st.S \ ((st.pref F).toFinset ∪ (st.pref F').toFinset) =
      ℱ₁.biUnion fun G => (st.pref G).toFinset := by
    have hdisj_eF : ∀ F₁ ∈ st.ℱ.erase F, ∀ F₂ ∈ st.ℱ.erase F, F₁ ≠ F₂ →
        Disjoint (st.pref F₁).toFinset (st.pref F₂).toFinset := fun F₁ h1 F₂ h2 hne =>
      h75.pref_edge_disjoint (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2) hne
    have hF'_eF : F' ∈ st.ℱ.erase F := Finset.mem_erase.mpr ⟨hFF'.symm, hF'mem⟩
    rw [multi_biUnion_erase_eq_sdiff hdisj_eF hF'_eF,
        multi_biUnion_erase_eq_sdiff (fun F₁ h1 F₂ h2 hne => h75.pref_edge_disjoint h1 h2 hne) hFmem,
        ← h75.S_eq_union, sdiff_union_eq_sdiff_sdiff]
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
    · intro hm; rw [MultiVizingFan.leafEdges, List.mem_map] at hm
      obtain ⟨l, hl, rfl⟩ := hm; rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hc_e
      rcases hc_e with hc | hc
      · exact hc''_not_F (by simp [hc])
      · exact hc''_not_F (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · intro hm; rw [MultiVizingFan.leafEdges, List.mem_map] at hm
      obtain ⟨l, hl, rfl⟩ := hm; rw [(hF'.leaf_edges_mem l hl).2, Sym2.mem_iff] at hc_e
      rcases hc_e with hc | hc
      · exact hc''_not_F' (by simp [hc])
      · exact hc''_not_F' (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · intro hm
      exact edge_not_incident_of_not_mem_walkVertices (hwP.take _ hPF_le) hc''_not_vsP (hPF_eq ▸ hm) hc_e
    · intro e' he' hends
      exact edge_not_incident_of_not_mem_walkVertices (hwP'.take _ hPF'_le) hc''_not_vsP'
        (hPF'_eq ▸ he') (hends ▸ hc_e)
  have hmiss_c''_eq : G.miss κ χ₃ F''.center = G.miss κ st.χ F''.center :=
    miss_eq_of_eq_on_incident hinc_c''
  have hedge_F'' : ∀ e ∈ F''.leafEdges, χ₃ e = st.χ e := by
    intro e he; rw [MultiVizingFan.leafEdges, List.mem_map] at he; obtain ⟨l'', hl'', rfl⟩ := he
    exact hinc_c'' l''.edge (hF''v.leaf_edges_mem l'' hl'').1
      (by rw [(hF''v.leaf_edges_mem l'' hl'').2]; exact Sym2.mem_mk_left _ _)
  have hl_miss : ∀ l ∈ F''.leaves, l.colors ⊆ G.miss κ χ₃ l.vertex := by
    intro l hl d hd; by_contra hnot
    have hlv1 : l.vertex ∉ F.vertexSet := Finset.disjoint_left.mp hvd1
      (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    have hlv2 : l.vertex ∉ F'.vertexSet := Finset.disjoint_left.mp hvd2
      (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    rcases hmiss_rem l.vertex d (hF''v.leaf_colors_miss l hl hd) hnot with
      ⟨l', hl', hvv, _⟩ | ⟨hvc, _⟩ | ⟨l', hl', hvv, _⟩ | ⟨hvc, _⟩
    · exact hlv1 (by rw [hvv]; simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
    · exact hlv1 (by simp [hvc])
    · exact hlv2 (by rw [hvv]; simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
    · exact hlv2 (by simp [hvc])
  have hF''_new : G.IsMultiVizingFan κ μ χ₃ F'' :=
    isMultiVizingFan_of_agree_on_vertices hF''v hedge_F'' hmiss_c''_eq hl_miss
  have hF''_nt_new : ¬ F''.IsTrivial G κ χ₃ := by
    simp only [MultiVizingFan.IsTrivial, hmiss_c''_eq]; exact hF''_nt
  have hF''_av : G.IsMultiUAvoiding κ μ χ₃ U₁ F'' := by
    refine ⟨hF''_new, fun l hl d hd => Finset.mem_sdiff.mpr ⟨hl_miss l hl hd, ?_⟩⟩
    intro hmem
    exact (Finset.mem_sdiff.mp (hFA''.2 l hl hd)).2 (assignedColors_subset_of_subset hU₁_sub _ hmem)
  obtain ⟨hP''_spec, hP''_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF''v hF''_nt
  obtain ⟨hP''_spec1, _, _, _, _⟩ := G.multiVizingPath_spec hχ₃ hF''_new hF''_nt_new
  obtain ⟨vs'', hw'', hh'', _, _⟩ := hP''_spec.1.1
  have hPF''_le := (h75.pref_is_prefix F'' hF''mem).1
  have hPF''_eq := (h75.pref_is_prefix F'' hF''mem).2
  have hwalk_eq : walkVerticesFrom G F''.center (st.pref F'') =
      vs''.take ((st.pref F'').length + 1) := by
    conv_lhs => rw [hPF''_eq]; exact walkVerticesFrom_take hw'' hh'' hPF''_le
  have hpref_agree : ∀ e ∈ st.pref F'', χ₃ e = st.χ e := by
    intro e he
    refine hedges e ?_ ?_ ?_ ?_
    · intro hm; rw [MultiVizingFan.leafEdges, List.mem_map] at hm; obtain ⟨l, hl, rfl⟩ := hm
      have hnc := hinv.centers_disjoint_prefs F'' hF''mem F hFmem hne_F
      rw [hwalk_eq] at hnc
      exact edge_not_incident_of_not_mem_walkVertices (hw''.take _ hPF''_le) hnc (hPF''_eq ▸ he)
        (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
    · intro hm; rw [MultiVizingFan.leafEdges, List.mem_map] at hm; obtain ⟨l, hl, rfl⟩ := hm
      have hnc' := hinv.centers_disjoint_prefs F'' hF''mem F' hF'mem hne_F'
      rw [hwalk_eq] at hnc'
      exact edge_not_incident_of_not_mem_walkVertices (hw''.take _ hPF''_le) hnc' (hPF''_eq ▸ he)
        (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
    · intro hm
      exact Finset.disjoint_left.mp (h75.pref_edge_disjoint hF''mem hFmem hne_F)
        (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hm)
    · intro e' he'
      exact h75.pref_not_parallel F'' hF''mem F' hF'mem hne_F' e he e' he'
  obtain ⟨z'', hz''⟩ : ∃ z, G.IsPathFrom F''.center z (st.pref F'') := by
    rw [hPF''_eq]; exact hP''_spec.1.1.take _ hPF''_le
  have hcol''_eq : G.multiVizingColor κ χ₃ F'' = G.multiVizingColor κ st.χ F'' :=
    (multiRepeatColor_eq hF''_nt_new).symm.trans (multiRepeatColor_eq hF''_nt)
  have hAlt''_old : EdgeGraph.AltColors st.χ (G.multiVizingColor κ χ₃ F'') F''.prime (st.pref F'') := by
    rw [hcol''_eq, hPF''_eq]
    exact altColors_take (hP''_spec.first_altColors_of_miss hF''v.prime_miss hP''_ne).1 _
  exact ⟨hF''_av, hF''_nt_new,
    eq_take_of_isMaxAltPathFrom hχ₃ hP''_spec1 hF''_new.prime_miss hz''
      (altColors_congr hAlt''_old hpref_agree)⟩

end Vizing
