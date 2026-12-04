module

public import Vizing.MultiConstruct.UpdatePathCase2Prime
import Vizing.ConstructUFans.UpdatePathInv

/-!
# Strengthened Invariant 7.5, Invariant 7.6, Lemmas 7.7 and 7.8, and termination of multigraph `Reduce-U-Edges` (Appendix A.3 / Section 7.2)

This file assembles the six branches of multigraph Algorithm 5 (`Update-Path`) into a single
specification (`multiUpdatePath_spec`), propagates `MultiReduceInv` and `MultiRoundInv` through
`multiReduceRoundList`, `multiReduceRound`, and `multiReduceLoop`, and proves:

* **Multigraph Lemma 7.7** (`multi_lemma_7_7`, Appendix A.3 `vizing-for-multi.tex:141–153`,
  `lem:invar` in `build-ufans.tex:190–255`): Strengthened Invariant 7.5 (requiring prefix paths to
  avoid parallel edges, not just shared edges) holds after trivial-fan activation, after every
  `Update-Path` call (including the new parallel-edge Case 2'), after every round, and at
  termination of `Reduce-U-Edges`.
* **Multigraph Lemma 7.8** (`multi_lemma_7_8`, `lem:invar2` in `build-ufans.tex:257–262`):
  Invariant 7.6 (`|P_F| = L` for all `F ∈ ℱ`) holds after trivial-fan activation, after every
  round, and at termination of `Reduce-U-Edges`.
* Termination end condition (`multiReduceUEdges_end_cond`): at termination of `multiReduceUEdges`,
  `|ℱ'| ≤ λ_α / 2` and `|E_α(U')| ≤ λ_α / 2`.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Unified post-step specification for multigraph `Update-Path` -/

/-- Unified post-step specification for one call `(st', cost) = multiUpdatePath G κ st F`.
Bundles invariant preservation (`MultiReduceInv`), prefix/fan updates, `removedAt` tracking,
step-cost bounds (Claim 7.10), `EdgeGraph.colorCount` bounds (Claim 7.12), and the Lemma 7.9
dichotomy so downstream modules (`ReducePotential`, `ReduceTime`) need not re-case-split
`multiUpdatePath`. -/
structure MultiUpdatePathStepSpec [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ μ α : ℕ) (st : MultiReduceState V E) (F : MultiVizingFan V E)
    (st' : MultiReduceState V E) (cost : ℕ) : Prop where
  inv' : MultiReduceInv G κ μ α st'
  L_eq : st'.L = st.L
  fans_sub : st'.ℱ ⊆ st.ℱ
  pref_other : ∀ F'' ∈ st'.ℱ, F'' ≠ F → st'.pref F'' = st.pref F''
  keep_or_remove :
    (F ∈ st'.ℱ ∧ st'.ℱ = st.ℱ ∧ st'.χ = st.χ ∧ st'.U = st.U ∧
      st'.removedAt = st.removedAt ∧ (st'.pref F).length = (st.pref F).length + 1 ∧
      cost = 4) ∨
    (F ∉ st'.ℱ ∧ st'.ℱ ⊆ st.ℱ.erase F ∧ (st.ℱ \ st'.ℱ).card ≤ 2 ∧
      EdgeGraph.uEdges st'.U ⊆ EdgeGraph.uEdges st.U ∧
      (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor st'.U α).card = (st.ℱ \ st'.ℱ).card ∧
      (∀ F₁ ∈ st.ℱ \ st'.ℱ, st'.removedAt F₁ = some st.L) ∧
      (∀ F₁ ∉ st.ℱ \ st'.ℱ, st'.removedAt F₁ = st.removedAt F₁) ∧
      EdgeGraph.colorCount G st'.χ α + st'.ℱ.card ≤ EdgeGraph.colorCount G st.χ α + st.ℱ.card ∧
      (∃ u₁ u₂ : V, cost ≤ 3 * G.deg u₁ + 3 * G.deg u₂ + 2 * μ + 4 * st.L + 16) ∧
      (((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧
          EdgeGraph.uFans st'.U ⊆ EdgeGraph.uFans st.U ∧
          (EdgeGraph.uFans st.U).card ≤ (EdgeGraph.uFans st'.U).card + 1 ∧
          (st.U \ st'.U).card ≤ (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor st'.U α).card + 1 ∧
          (∀ γ, EdgeGraph.colorCount G st'.χ γ ≤ EdgeGraph.colorCount G st.χ γ + 2)) ∨
       ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
          (EdgeGraph.uFans st'.U).card = (EdgeGraph.uFans st.U).card + 1 ∧
          (EdgeGraph.uEdges st.U).card ≤ (EdgeGraph.uEdges st'.U).card + 2 ∧
          (st.U \ st'.U).card = 2 ∧
          (∀ γ, EdgeGraph.colorCount G st'.χ γ ≤ EdgeGraph.colorCount G st.χ γ))))

/-! ### Extra accounting for `multiUpdatePathCase3` -/

/-- Extra cost, cardinality, and u-component accounting for `multiUpdatePathCase3`. -/
theorem multiUpdatePathCase3_extra [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E} {F : MultiVizingFan V E}
    (hχ : G.IsPartialColoring κ st.χ)
    (h75 : MultiInvariant7_5 G κ μ α st)
    (hmatch : MultiFansMatchUEdges st.U α st.ℱ)
    (hpref_le : ∀ F' ∈ st.ℱ, (st.pref F').length ≤ st.L)
    (hFmem : F ∈ st.ℱ)
    (hmax : st.pref F = G.multiVizingPath κ st.χ F) :
    let res := multiUpdatePathCase3 G κ st F
    let st' := res.1
    (st.ℱ \ st'.ℱ).card ≤ 2 ∧
    (EdgeGraph.uFans st.U).card ≤ (EdgeGraph.uFans st'.U).card + 1 ∧
    (st.U \ st'.U).card ≤ (st.ℱ \ st'.ℱ).card + 1 ∧
    (∃ u₁ u₂ : V, res.2 ≤ 3 * G.deg u₁ + 3 * G.deg u₂ + 2 * μ + 3 * st.L + 12) := by
  have hFA := h75.uAvoiding F hFmem
  have hF := hFA.1
  have hvspec := G.multiVizing_spec hχ hF
  have hv_steps : (G.multiVizing κ st.χ F).2 ≤ 2 * G.deg F.center + μ + (st.pref F).length + 1 := by
    rw [hmax]; exact hvspec.2.1
  have hF_len : F.leaves.length ≤ G.deg F.center := hF.length_le_deg
  have hPF_le_L : (st.pref F).length ≤ st.L := hpref_le F hFmem
  obtain ⟨eF, _, hFeF⟩ := hmatch.1 F hFmem
  have hU₁_eq : eraseMultiFanUEdge st.U F = st.U.erase (.edge eF) :=
    eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF
  have hvd_ℱ₁ : MultiFansVertexDisjoint (st.ℱ.erase F) := fun F₁ h1 F₂ h2 hne =>
    h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
  dsimp only [multiUpdatePathCase3]
  set U₁ := eraseMultiFanUEdge st.U F
  set q := G.multiVizingDamagedQuery κ st.χ F
  set U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  have hU₁_fans : (EdgeGraph.uFans st.U).card = (EdgeGraph.uFans U₁).card := by
    rw [show U₁ = st.U.erase (.edge eF) from hU₁_eq, card_uFans_erase_edge]
  have hU₂_fans : (EdgeGraph.uFans U₁).card ≤ (EdgeGraph.uFans U₂).card + 1 := by
    dsimp only [U₂]
    cases EdgeGraph.findComponent U₁ q.1 q.2 with
    | none => dsimp only; omega
    | some g => dsimp only; exact card_uFans_erase_le U₁ g
  have hU₂_card : st.U.card ≤ U₂.card + 2 := by
    have h1 : st.U.card ≤ U₁.card + 1 := by
      rw [show U₁ = st.U.erase (.edge eF) from hU₁_eq]
      by_cases hmem : UComponent.edge eF ∈ st.U
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    have h2 : U₁.card ≤ U₂.card + 1 := by
      dsimp only [U₂]
      cases EdgeGraph.findComponent U₁ q.1 q.2 with
      | none => dsimp only; omega
      | some g =>
        dsimp only
        by_cases hmem : g ∈ U₁
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
    omega
  have hU₂_sub : U₂ ⊆ st.U := by
    have h1 : U₁ ⊆ st.U := hU₁_eq ▸ Finset.erase_subset _ _
    dsimp only [U₂]
    cases EdgeGraph.findComponent U₁ q.1 q.2 with
    | none => exact h1
    | some g => exact Finset.Subset.trans (Finset.erase_subset _ _) h1
  rcases Option.eq_none_or_eq_some
      (findMultiFanOfVertex (st.ℱ.erase F) (G.multiVizingPathEnd κ st.χ F)) with
    hnone | ⟨F', hsome⟩
  · simp only [hnone]
    have hsdiff_ℱ : (st.ℱ \ st.ℱ.erase F).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.erase_subset F st.ℱ),
        Finset.card_erase_of_mem hFmem]
      have := Finset.card_pos.mpr ⟨F, hFmem⟩; omega
    have hsdiff_U : (st.U \ U₂).card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset hU₂_sub]; omega
    refine ⟨by omega,
      le_trans (le_of_eq hU₁_fans) hU₂_fans,
      le_trans hsdiff_U (by rw [hsdiff_ℱ]),
      F.center, F.center, ?_⟩
    omega
  · simp only [hsome]
    obtain ⟨hF'_ℱ₁, _⟩ := (findMultiFanOfVertex_eq_some_iff hvd_ℱ₁).mp hsome
    obtain ⟨_, hF'_mem⟩ := Finset.mem_erase.mp hF'_ℱ₁
    obtain ⟨eF', _, hFeF'⟩ := hmatch.1 F' hF'_mem
    have hF' := (h75.uAvoiding F' hF'_mem).1
    have hF'_len : F'.leaves.length ≤ G.deg F'.center := hF'.length_le_deg
    have hPF'_le_L : (st.pref F').length ≤ st.L := hpref_le F' hF'_mem
    have hU₃_eq : eraseMultiFanUEdge U₂ F' = U₂.erase (.edge eF') :=
      eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF'
    have hU₃_sub : eraseMultiFanUEdge U₂ F' ⊆ st.U :=
      Finset.Subset.trans (hU₃_eq ▸ Finset.erase_subset _ _) hU₂_sub
    have hU₃_fans : (EdgeGraph.uFans U₂).card = (EdgeGraph.uFans (eraseMultiFanUEdge U₂ F')).card := by
      rw [hU₃_eq, card_uFans_erase_edge]
    have hU₃_card : st.U.card ≤ (eraseMultiFanUEdge U₂ F').card + 3 := by
      have h3 : U₂.card ≤ (eraseMultiFanUEdge U₂ F').card + 1 := by
        rw [hU₃_eq]
        by_cases hmem : UComponent.edge eF' ∈ U₂
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      omega
    have hsdiff_ℱ : (st.ℱ \ (st.ℱ.erase F).erase F').card = 2 := by
      rw [Finset.card_sdiff_of_subset
          (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)),
        Finset.card_erase_of_mem hF'_ℱ₁, Finset.card_erase_of_mem hFmem]
      have h1 : 1 ≤ (st.ℱ.erase F).card := Finset.card_pos.mpr ⟨F', hF'_ℱ₁⟩
      have h2 := Finset.card_erase_add_one hFmem
      omega
    have hsdiff_U : (st.U \ eraseMultiFanUEdge U₂ F').card ≤ 3 := by
      rw [Finset.card_sdiff_of_subset hU₃_sub]; omega
    refine ⟨by omega,
      le_trans (le_of_eq hU₁_fans) (le_trans hU₂_fans (le_of_eq (congrArg (· + 1) hU₃_fans))),
      le_trans hsdiff_U (by rw [hsdiff_ℱ]),
      F.center, F'.center, ?_⟩
    omega

/-! ### Unified specification of multigraph Algorithm 5 (`Update-Path`) -/

/-- Full single-call specification for multigraph Algorithm 5 (`Update-Path(F)`): covers all six
branches (pre-maximal, Case 1, Case 2, new parallel-edge Case 2', Case 3, and non-maximal
extension).

Departure from the paper: lines 149–150 of `build-ufans.tex` assume `Vizing-Path(F)` always has
length `≥ L`, which can fail at `L ≥ 4` when an earlier call in the same round truncates
`Vizing-Path(F)` outside `F`; this theorem verifies the pre-maximal branch that runs
`multiUpdatePathCase3` directly. In Case 1 (`build-ufans.tex:156–158`), it also verifies
`multiVizingAt` when `P_{F'}[0]` is uncolored. See `corrections/paper.md`, "`Update-Path`, a path
that is already maximal" and "`Update-Path`, Case 1". -/
theorem multiUpdatePath_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ)
    (hL : 1 ≤ st.L)
    (hPF_len : (st.pref F).length = st.L - 1)
    (hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length) :
    MultiUpdatePathStepSpec G κ μ α st F (multiUpdatePath G κ st F).1 (multiUpdatePath G κ st F).2 := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem; have hF := hFA.1; have hF_nt := hinv.nonTrivial F hFmem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hPF_le := (h75.pref_is_prefix F hFmem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  dsimp only [multiUpdatePath]
  by_cases hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length
  · simp only [hnext, ↓reduceDIte]
    set P := G.multiVizingPath κ st.χ F
    set PF := st.pref F
    set e_new := P[PF.length]'hnext
    set PF_new := P.take (PF.length + 1)
    rcases Option.eq_none_or_eq_some (findParallelInS G st.ℱ st.pref e_new) with
      hpar_none | ⟨⟨F', e'⟩, hpar_some⟩
    · -- No edge in `S` is parallel to `e_new`: extend `PF` to `PF_new`.
      simp only [hpar_none]
      have hnone_spec : ∀ F₁ ∈ st.ℱ, ∀ e₁ ∈ st.pref F₁, G.ends e₁ ≠ G.ends e_new :=
        findParallelInS_eq_none_iff.mp hpar_none
      have hPF_new_eq : PF_new = PF ++ [e_new] := by
        dsimp only [PF_new, e_new]
        rw [List.take_succ_eq_append_getElem hnext, ← hPF_eq]
      have hPF_new_len : PF_new.length = PF.length + 1 := by
        rw [hPF_new_eq, List.length_append, List.length_singleton]
      have hPF_new_toFinset : PF_new.toFinset = insert e_new PF.toFinset := by
        ext e; simp [hPF_new_eq, or_comm]
      set st_ext : MultiReduceState V E :=
        { st with pref := Function.update st.pref F PF_new, S := insert e_new st.S }
      have h75_ext : MultiInvariant7_5 G κ μ α st_ext := by
        refine ⟨?_, ?_, ?_, h75.isSeparable, h75.card_eq, h75.uAvoiding, h75.vertexDisjoint⟩
        · intro F₁ hF₁
          by_cases h1 : F₁ = F
          · subst F₁
            simp only [st_ext, Function.update_self, hPF_new_len]
            exact ⟨by omega, rfl⟩
          · simp only [st_ext, Function.update_of_ne h1]
            exact h75.pref_is_prefix F₁ hF₁
        · intro F₁ h1 F₂ h2 hne e₁ he₁ e₂ he₂
          by_cases hF1 : F₁ = F
          · subst F₁
            simp only [st_ext, Function.update_self, Function.update_of_ne hne.symm] at he₁ he₂
            rw [hPF_new_eq, List.mem_append, List.mem_singleton] at he₁
            rcases he₁ with he₁_old | rfl
            · exact h75.pref_not_parallel F h1 F₂ h2 hne e₁ he₁_old e₂ he₂
            · exact (hnone_spec F₂ h2 e₂ he₂).symm
          · by_cases hF2 : F₂ = F
            · subst F₂
              simp only [st_ext, Function.update_of_ne hF1, Function.update_self] at he₁ he₂
              rw [hPF_new_eq, List.mem_append, List.mem_singleton] at he₂
              rcases he₂ with he₂_old | rfl
              · exact h75.pref_not_parallel F₁ h1 F h2 hne e₁ he₁ e₂ he₂_old
              · exact hnone_spec F₁ h1 e₁ he₁
            · simp only [st_ext, Function.update_of_ne hF1, Function.update_of_ne hF2] at he₁ he₂
              exact h75.pref_not_parallel F₁ h1 F₂ h2 hne e₁ he₁ e₂ he₂
        · ext e
          simp only [st_ext, Finset.mem_insert, h75.S_eq_union, Finset.mem_biUnion]
          constructor
          · rintro (rfl | ⟨F₁, hF₁, heF₁⟩)
            · exact ⟨F, hFmem, by rw [Function.update_self, hPF_new_toFinset]; exact Finset.mem_insert_self _ _⟩
            · by_cases h1 : F₁ = F
              · subst F₁
                exact ⟨F, hFmem, by rw [Function.update_self, hPF_new_toFinset]; exact Finset.mem_insert_of_mem heF₁⟩
              · exact ⟨F₁, hF₁, by rw [Function.update_of_ne h1]; exact heF₁⟩
          · rintro ⟨F₁, hF₁, heF₁⟩
            by_cases h1 : F₁ = F
            · subst F₁
              rw [Function.update_self, hPF_new_toFinset, Finset.mem_insert] at heF₁
              rcases heF₁ with rfl | hePF
              · exact Or.inl rfl
              · exact Or.inr ⟨F, hFmem, hePF⟩
            · rw [Function.update_of_ne h1] at heF₁
              exact Or.inr ⟨F₁, hF₁, heF₁⟩
      have hpref_le_ext : ∀ F' ∈ st_ext.ℱ, (st_ext.pref F').length ≤ st_ext.L := by
        intro F₁ hF₁
        by_cases h1 : F₁ = F
        · subst F₁; simp only [st_ext, Function.update_self, hPF_new_len]; omega
        · simp only [st_ext, Function.update_of_ne h1]; exact hinv.pref_le_L F₁ hF₁
      have hcenters_ext_erase : ∀ F₁ ∈ st_ext.ℱ.erase F, ∀ F₂ ∈ st_ext.ℱ, F₁ ≠ F₂ →
          F₂.center ∉ walkVerticesFrom G F₁.center (st_ext.pref F₁) := by
        intro F₁ h1 F₂ h2 hne
        obtain ⟨hF1_ne, hF1_mem⟩ := Finset.mem_erase.mp h1
        simp only [st_ext, Function.update_of_ne hF1_ne]
        exact hinv.centers_disjoint_prefs F₁ hF1_mem F₂ h2 hne
      split_ifs with hmax_new
      · -- Case 3: `PF_new` is maximal!
        have hmax_eq : st_ext.pref F = G.multiVizingPath κ st_ext.χ F := by
          simp only [st_ext, Function.update_self, PF_new]
          change (G.multiVizingPath κ st.χ F).take ((st.pref F).length + 1) =
            G.multiVizingPath κ st.χ F
          rw [hmax_new]
          exact List.take_length
        have hc3 := multiUpdatePathCase3_preserves (st := st_ext) hχ h75_ext hinv.matchesUEdges
          hinv.nonTrivial hcenters_ext_erase hpref_le_ext hFmem hmax_eq
        have hex3 := multiUpdatePathCase3_extra (st := st_ext) hχ h75_ext hinv.matchesUEdges
          hpref_le_ext hFmem hmax_eq
        dsimp only at hc3 hex3
        set res3 := multiUpdatePathCase3 G κ st_ext F
        have hprim_sub : EdgeGraph.uEdgesOfColor res3.1.U α ⊆ EdgeGraph.uEdgesOfColor st.U α :=
          primedUEdges_subset_of_subset hc3.2.2.1
        have hprim_sdiff : (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor res3.1.U α).card =
            (st.ℱ \ res3.1.ℱ).card := by
          rw [Finset.card_sdiff_of_subset hprim_sub, ← h75.card_eq, ← hc3.1.inv75.card_eq,
            Finset.card_sdiff_of_subset (Finset.Subset.trans hc3.2.1 (Finset.erase_subset _ _))]
        have hℱ_dec : res3.1.ℱ.card + 1 ≤ st.ℱ.card := by
          have h1 : res3.1.ℱ.card ≤ (st.ℱ.erase F).card := Finset.card_le_card hc3.2.1
          have h2 := Finset.card_erase_add_one hFmem
          omega
        obtain ⟨u₁, u₂, hcost3⟩ := hex3.2.2.2
        have hcost3' : res3.2 ≤ 3 * G.deg u₁ + 3 * G.deg u₂ + 2 * μ + 3 * st.L + 12 := hcost3
        have hcc3' : ∀ γ, EdgeGraph.colorCount G res3.1.χ γ ≤ EdgeGraph.colorCount G st.χ γ + 1 :=
          hc3.2.2.2.2.2.2.1
        dsimp only
        refine ⟨hc3.1, hc3.2.2.2.1, Finset.Subset.trans hc3.2.1 (Finset.erase_subset _ _),
          fun F'' _ hne => by rw [hc3.2.2.2.2.1]; simp [st_ext, Function.update_of_ne hne],
          Or.inr ⟨fun h => (Finset.mem_erase.mp (hc3.2.1 h)).1 rfl, hc3.2.1, hex3.1,
            uEdges_subset_of_subset hc3.2.2.1, hprim_sdiff, hc3.2.2.2.2.2.2.2.1,
            hc3.2.2.2.2.2.2.2.2, ?_, ⟨u₁, u₂, by omega⟩,
            Or.inl ⟨hc3.2.2.2.2.2.1, uFans_subset_of_subset hc3.2.2.1, hex3.2.1,
              by rw [hprim_sdiff]; exact hex3.2.2.1,
              fun γ => le_trans (hcc3' γ) (by omega)⟩⟩⟩
        have := hcc3' α; omega
      · -- Non-maximal extension (`PF.length + 1 < P.length`)
        have hlt_new : PF.length + 1 < P.length := by
          change (st.pref F).length + 1 < (G.multiVizingPath κ st.χ F).length
          omega
        obtain ⟨hP_spec, hP_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
        obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
        have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
        have hcenters_ext : ∀ F₁ ∈ st_ext.ℱ, ∀ F₂ ∈ st_ext.ℱ, F₁ ≠ F₂ →
            F₂.center ∉ walkVerticesFrom G F₁.center (st_ext.pref F₁) := by
          intro F₁ h1 F₂ h2 hne
          by_cases hF1 : F₁ = F
          · subst F₁
            simp only [st_ext, Function.update_self]
            have hvs_new : walkVerticesFrom G F.center PF_new = vsP.take (PF.length + 2) :=
              walkVerticesFrom_take hwP hhP (by omega)
            rw [hvs_new]
            intro hmem
            obtain ⟨i, hi, heq_v⟩ := List.getElem_of_mem hmem
            simp only [List.length_take, List.getElem_take] at hi heq_v
            by_cases hil : i < PF.length + 1
            · have hnc := hinv.centers_disjoint_prefs F h1 F₂ h2 hne
              have hvs_old : walkVerticesFrom G F.center PF = vsP.take (PF.length + 1) := by
                conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
              rw [hvs_old] at hnc
              exact hnc (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take, hwP.1]; omega,
                by rw [List.getElem_take, heq_v]⟩)
            · have hi_eq : i = PF.length + 1 := by omega
              have hv_eq : vsP[PF.length + 1]'(by rw [hwP.1]; omega) = F₂.center := by
                subst hi_eq; exact heq_v
              obtain ⟨eF₂, heF₂_prim, hFeF₂⟩ := hinv.matchesUEdges.1 F₂ h2
              have hF₂_prime : F₂.prime = α :=
                hFeF₂.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF₂_prim).2
              have hα_miss : α ∈ G.miss κ st.χ F₂.center :=
                hF₂_prime ▸ (h75.uAvoiding F₂ h2).1.prime_miss
              by_cases hpar : PF.length % 2 = 0
              · have hstep1 := hwP.2 (PF.length + 1) hlt_new
                have hcol1 := hAltP (PF.length + 1) hlt_new
                have hodd1 : (PF.length + 1) % 2 ≠ 0 := by omega
                simp only [hodd1, ↓reduceIte, hF_prime] at hcol1
                exact (EdgeGraph.mem_miss.mp hα_miss).2 _ hstep1.1
                  (by rw [hstep1.2, hv_eq]; exact Sym2.mem_mk_left _ _) hcol1
              · have hstep0 := hwP.2 PF.length hnext
                have hcol0 := hAltP PF.length hnext
                simp only [hpar, ↓reduceIte, hF_prime] at hcol0
                exact (EdgeGraph.mem_miss.mp hα_miss).2 _ hstep0.1
                  (by rw [hstep0.2, hv_eq]; exact Sym2.mem_mk_right _ _) hcol0
          · exact hcenters_ext_erase F₁ (Finset.mem_erase.mpr ⟨hF1, h1⟩) F₂ h2 hne
        refine ⟨⟨hχ, h75_ext, hinv.matchesUEdges, hinv.nonTrivial, hcenters_ext, hpref_le_ext⟩,
          rfl, Finset.Subset.refl _, fun F'' _ hne => by simp [st_ext, Function.update_of_ne hne],
          Or.inl ⟨hFmem, rfl, rfl, rfl, rfl, by simp [st_ext, hPF_new_len]; rfl, rfl⟩⟩
    · -- Collision: `e' ∈ st.pref F'` satisfies `G.ends e' = G.ends e_new`!
      simp only [hpar_some]
      obtain ⟨hF'mem, he'_in_PF', he'_par⟩ :=
        (findParallelInS_eq_some_iff h75.pref_not_parallel
          (fun F₁ hF₁ _ h1 _ h2 => hinv.pref_ends_inj hF₁ h1 h2)).mp hpar_some
      have hFF' : F ≠ F' := by
        intro heq; subst F'
        obtain ⟨i, hi, heq_e⟩ := List.getElem_of_mem he'_in_PF'
        have hi' : i < PF.length := hi
        have hPF_le' : PF.length ≤ P.length := hPF_le
        have hnext' : PF.length < P.length := hnext
        have hget : PF[i]'hi' = P[i]'(by omega) :=
          (List.getElem_of_eq hPF_eq hi').trans List.getElem_take
        obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
        have hpar_ik : G.ends (P[i]'(by omega)) = G.ends (P[PF.length]'hnext') := by
          rw [← hget, heq_e]; exact he'_par
        have hik := hP_spec.1.1.ends_inj (by omega) hnext' hpar_ik
        omega
      have hF' := (h75.uAvoiding F' hF'mem).1
      obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
      have hF_len : F.leaves.length ≤ G.deg F.center := hF.length_le_deg
      have hF'_len : F'.leaves.length ≤ G.deg F'.center := hF'.length_le_deg
      have hPF_le_L : PF.length ≤ st.L := hinv.pref_le_L F hFmem
      have hPF'_le_L : (st.pref F').length ≤ st.L := hinv.pref_le_L F' hF'mem
      have hF'_in_erase : F' ∈ st.ℱ.erase F := Finset.mem_erase.mpr ⟨hFF'.symm, hF'mem⟩
      have hcard_ℱ : (st.ℱ \ (st.ℱ.erase F).erase F').card = 2 := by
        rw [Finset.card_sdiff_of_subset
            (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)),
          Finset.card_erase_of_mem hF'_in_erase, Finset.card_erase_of_mem hFmem]
        have h1 : 1 ≤ (st.ℱ.erase F).card := Finset.card_pos.mpr ⟨F', hF'_in_erase⟩
        have h2 := Finset.card_erase_add_one hFmem
        omega
      have hℱ_card_sub : ((st.ℱ.erase F).erase F').card + 2 = st.ℱ.card := by
        have h1 := Finset.card_erase_add_one hF'_in_erase
        have h2 := Finset.card_erase_add_one hFmem
        omega
      have hU₁_eq : eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F' =
          (st.U.erase (.edge eF)).erase (.edge eF') := by
        rw [eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF,
          eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF']
      have heF_ne_eF' : UComponent.edge eF ≠ UComponent.edge eF' := by
        intro heq
        have hee := UComponent.edge.inj heq; subst hee
        exact Finset.disjoint_left.mp (h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF')
          (by simp : F.center ∈ F.vertexSet) (by simp [hFeF.1.trans hFeF'.1.symm])
      have hrem_in : ∀ F₁ ∈ st.ℱ \ (st.ℱ.erase F).erase F',
          Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L) F₁ =
            some st.L := by
        intro F₁ hF₁; rw [Finset.mem_sdiff] at hF₁
        by_cases h1 : F₁ = F'
        · subst h1; simp
        · have h2 : F₁ = F := by
            by_contra hne
            exact hF₁.2 (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨hne, hF₁.1⟩⟩)
          subst h2; simp [Function.update_of_ne h1]
      have hrem_out : ∀ F₁ ∉ st.ℱ \ (st.ℱ.erase F).erase F',
          Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L) F₁ =
            st.removedAt F₁ := by
        intro F₁ hF₁
        have h1 : F₁ ≠ F := by
          intro h; subst F₁; exact hF₁ (Finset.mem_sdiff.mpr
            ⟨hFmem, fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl⟩)
        have h2 : F₁ ≠ F' := by
          intro h; subst F₁; exact hF₁ (Finset.mem_sdiff.mpr
            ⟨hF'mem, Finset.notMem_erase F' (st.ℱ.erase F)⟩)
        simp [Function.update_of_ne h2, Function.update_of_ne h1]
      by_cases he'_eq : e' = e_new
      · simp only [he'_eq, ↓reduceIte]
        have he_in_PF' : e_new ∈ st.pref F' := he'_eq ▸ he'_in_PF'
        split_ifs with hsame
        · -- Case 1: exact edge, same orientation
          have hc1 := multiUpdatePathCase1_preserves hinv hFmem hF'mem hFF' hnext he_in_PF' hsame
          dsimp only at hc1
          set U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
          set f : UFan V E :=
            ⟨pathEnd G F.center PF,
              (walkVerticesFrom G F.center PF).getD (PF.length - 1) (pathEnd G F.center PF),
              (walkVerticesFrom G F'.center (st.pref F')).getD
                ((st.pref F').idxOf e_new - 1) (pathEnd G F.center PF),
              PF.getD (PF.length - 1) e_new,
              (st.pref F').getD ((st.pref F').idxOf e_new - 1) e_new,
              (st.χ (PF.getD (PF.length - 1) e_new)).getD 0,
              F.prime⟩
          set U₂ := insert (UComponent.fan f) U₁
          have hU₁_sub : U₁ ⊆ st.U :=
            hU₁_eq ▸ Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          have huEdges_eq : EdgeGraph.uEdges U₂ = EdgeGraph.uEdges U₁ := by
            ext e; simp [U₂, EdgeGraph.mem_uEdges]
          have huEdges_sub : EdgeGraph.uEdges U₂ ⊆ EdgeGraph.uEdges st.U :=
            huEdges_eq ▸ uEdges_subset_of_subset hU₁_sub
          have hprim_eq : EdgeGraph.uEdgesOfColor U₂ α = EdgeGraph.uEdgesOfColor U₁ α := by
            ext e; simp [U₂, EdgeGraph.mem_uEdgesOfColor]
          have hprim_sub : EdgeGraph.uEdgesOfColor U₂ α ⊆ EdgeGraph.uEdgesOfColor st.U α :=
            hprim_eq ▸ primedUEdges_subset_of_subset hU₁_sub
          have hprim_sdiff : (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor U₂ α).card =
              (st.ℱ \ (st.ℱ.erase F).erase F').card := by
            rw [Finset.card_sdiff_of_subset hprim_sub, ← h75.card_eq, ← hc1.1.inv75.card_eq,
              Finset.card_sdiff_of_subset
                (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
          have huFans_U₁ : EdgeGraph.uFans U₁ = EdgeGraph.uFans st.U := by
            rw [show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq,
              card_uFans_erase_edge, card_uFans_erase_edge]
          have huFans_U₂ : EdgeGraph.uFans U₂ = insert f (EdgeGraph.uFans U₁) := by
            ext g; simp [U₂, EdgeGraph.mem_uFans]
          have hf_not_uFans : f ∉ EdgeGraph.uFans U₁ := fun h => hc1.2.1 (EdgeGraph.mem_uFans.mp h)
          have hcard_uFans : (EdgeGraph.uFans U₂).card = (EdgeGraph.uFans st.U).card + 1 := by
            rw [huFans_U₂, Finset.card_insert_of_notMem hf_not_uFans, huFans_U₁]
          have hcard_uEdges : (EdgeGraph.uEdges st.U).card ≤ (EdgeGraph.uEdges U₂).card + 2 := by
            rw [huEdges_eq, show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq]
            have hsub : EdgeGraph.uEdges st.U ⊆
                insert eF (insert eF' (EdgeGraph.uEdges ((st.U.erase (.edge eF)).erase (.edge eF')))) := by
              intro e he
              rw [Finset.mem_insert, Finset.mem_insert, EdgeGraph.mem_uEdges, Finset.mem_erase,
                Finset.mem_erase]
              by_cases h1 : e = eF
              · exact Or.inl h1
              · by_cases h2 : e = eF'
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨fun h => h2 (UComponent.edge.inj h),
                    fun h => h1 (UComponent.edge.inj h), EdgeGraph.mem_uEdges.mp he⟩)
            calc (EdgeGraph.uEdges st.U).card
                ≤ (insert eF (insert eF' (EdgeGraph.uEdges ((st.U.erase (.edge eF)).erase (.edge eF'))))).card :=
                  Finset.card_le_card hsub
              _ ≤ (insert eF' (EdgeGraph.uEdges ((st.U.erase (.edge eF)).erase (.edge eF')))).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ (EdgeGraph.uEdges ((st.U.erase (.edge eF)).erase (.edge eF'))).card + 2 := by
                  have := Finset.card_insert_le eF' (EdgeGraph.uEdges ((st.U.erase (.edge eF)).erase (.edge eF')))
                  omega
          have hUsdiff : (st.U \ U₂).card = 2 := by
            have heq : st.U \ U₂ = {.edge eF, .edge eF'} := by
              ext g
              simp only [Finset.mem_sdiff, U₂, Finset.mem_insert, Finset.mem_singleton,
                show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq,
                Finset.mem_erase, not_or, not_and]
              constructor
              · rintro ⟨hgU, _, hnot⟩
                by_cases h1 : g = .edge eF
                · exact Or.inl h1
                · by_cases h2 : g = .edge eF'
                  · exact Or.inr h2
                  · exact absurd hgU (hnot h2 h1)
              · rintro (rfl | rfl)
                · exact ⟨(EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1, by simp, fun _ h => absurd rfl h⟩
                · exact ⟨(EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1, by simp, fun h => absurd rfl h⟩
            rw [heq, Finset.card_pair heF_ne_eF']
          dsimp only
          refine ⟨hc1.1, rfl,
            Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _),
            fun _ _ _ => rfl, Or.inr ⟨?_, Finset.erase_subset _ _, by dsimp only; omega, huEdges_sub,
              hprim_sdiff, hrem_in, hrem_out, ?_, ⟨F.center, F'.center, ?_⟩,
              Or.inr ⟨hc1.2.2.1, hcard_uFans, hcard_uEdges, hUsdiff, hc1.2.2.2.1⟩⟩⟩
          · intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          · dsimp only [e_new, PF, P]; have := hc1.2.2.2.1 α; omega
          · dsimp only [e_new, PF, P]; have h1 := hc1.2.2.2.2.1; have h2 := hc1.2.2.2.2.2
            have h3 : (st.pref F).length ≤ st.L := hinv.pref_le_L F hFmem; omega
        · -- Case 2: exact edge, opposite orientation
          have hc2 := multiUpdatePathCase2_preserves hinv hFmem hF'mem hFF' hnext
            (hPF_min F' hF'mem) he_in_PF' hsame
          dsimp only at hc2
          set U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
          have hU₁_sub : U₁ ⊆ st.U :=
            hU₁_eq ▸ Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          have hprim_sub : EdgeGraph.uEdgesOfColor U₁ α ⊆ EdgeGraph.uEdgesOfColor st.U α :=
            primedUEdges_subset_of_subset hU₁_sub
          have hprim_sdiff : (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor U₁ α).card =
              (st.ℱ \ (st.ℱ.erase F).erase F').card := by
            rw [Finset.card_sdiff_of_subset hprim_sub, ← h75.card_eq, ← hc2.1.inv75.card_eq,
              Finset.card_sdiff_of_subset
                (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
          have huFans_U₁ : EdgeGraph.uFans U₁ = EdgeGraph.uFans st.U := by
            rw [show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq,
              card_uFans_erase_edge, card_uFans_erase_edge]
          have hUsdiff : (st.U \ U₁).card ≤ 2 := by
            have hsub : st.U \ U₁ ⊆ {.edge eF, .edge eF'} := by
              intro g hg
              rw [Finset.mem_sdiff,
                show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq,
                Finset.mem_erase, Finset.mem_erase] at hg
              rw [Finset.mem_insert, Finset.mem_singleton]
              by_cases h1 : g = .edge eF
              · exact Or.inl h1
              · by_cases h2 : g = .edge eF'
                · exact Or.inr h2
                · exact absurd ⟨h2, h1, hg.1⟩ hg.2
            exact le_trans (Finset.card_le_card hsub) (by simp [Finset.card_pair heF_ne_eF'])
          dsimp only
          refine ⟨hc2.1, rfl,
            Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _),
            fun _ _ _ => rfl, Or.inr ⟨?_, Finset.erase_subset _ _, by dsimp only; omega,
              uEdges_subset_of_subset hU₁_sub, hprim_sdiff, hrem_in, hrem_out, ?_,
              ⟨F.center, F'.center, ?_⟩,
              Or.inl ⟨hc2.2.1, uFans_subset_of_subset hU₁_sub, by dsimp only; rw [huFans_U₁]; omega,
                by dsimp only; rw [hprim_sdiff]; omega, hc2.2.2.1⟩⟩⟩
          · intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          · dsimp only [e_new, PF, P]; have := hc2.2.2.1 α; omega
          · dsimp only [e_new, PF, P]; have h1 := hc2.2.2.2.1; have h2 := hc2.2.2.2.2
            have h3 : (st.pref F).length ≤ st.L := hinv.pref_le_L F hFmem; omega
      · -- NEW Case 2': distinct parallel edge `e' ≠ e_new`, `G.ends e' = G.ends e_new`!
        simp only [he'_eq, ↓reduceIte]
        have hc2' := multiUpdatePathCase2'_preserves hinv hFmem hF'mem hnext
          (by have h1 : (st.pref F).length = st.L - 1 := hPF_len; omega)
          (hPF_min F' hF'mem) he'_in_PF' he'_eq he'_par
        dsimp only at hc2'
        set U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
        have hU₁_sub : U₁ ⊆ st.U :=
          hU₁_eq ▸ Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hprim_sub : EdgeGraph.uEdgesOfColor U₁ α ⊆ EdgeGraph.uEdgesOfColor st.U α :=
          primedUEdges_subset_of_subset hU₁_sub
        have hprim_sdiff : (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor U₁ α).card =
            (st.ℱ \ (st.ℱ.erase F).erase F').card := by
          rw [Finset.card_sdiff_of_subset hprim_sub, ← h75.card_eq, ← hc2'.2.1.inv75.card_eq,
            Finset.card_sdiff_of_subset
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
        have huFans_U₁ : EdgeGraph.uFans U₁ = EdgeGraph.uFans st.U := by
          rw [show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq,
            card_uFans_erase_edge, card_uFans_erase_edge]
        have hUsdiff : (st.U \ U₁).card ≤ 2 := by
          have hsub : st.U \ U₁ ⊆ {.edge eF, .edge eF'} := by
            intro g hg
            rw [Finset.mem_sdiff,
              show U₁ = (st.U.erase (.edge eF)).erase (.edge eF') from hU₁_eq,
              Finset.mem_erase, Finset.mem_erase] at hg
            rw [Finset.mem_insert, Finset.mem_singleton]
            by_cases h1 : g = .edge eF
            · exact Or.inl h1
            · by_cases h2 : g = .edge eF'
              · exact Or.inr h2
              · exact absurd ⟨h2, h1, hg.1⟩ hg.2
          exact le_trans (Finset.card_le_card hsub) (by simp [Finset.card_pair heF_ne_eF'])
        refine ⟨hc2'.2.1, rfl,
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _),
          fun _ _ _ => rfl, Or.inr ⟨?_, Finset.erase_subset _ _, by dsimp only; omega,
            uEdges_subset_of_subset hU₁_sub, hprim_sdiff, hrem_in, hrem_out, ?_,
            ⟨F.center, F'.center, ?_⟩,
            Or.inl ⟨hc2'.2.2.1, uFans_subset_of_subset hU₁_sub, by dsimp only; rw [huFans_U₁]; omega,
              by dsimp only; rw [hprim_sdiff]; omega, fun γ => by
                dsimp only [e_new, PF, P]; have := hc2'.2.2.2.1 γ; split_ifs at this <;> omega⟩⟩⟩
        · intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        · dsimp only [e_new, PF, P]; have := hc2'.2.2.2.1 α; split_ifs at this <;> omega
        · dsimp only [e_new, PF, P]; have h1 := hc2'.2.2.2.2.1; have h2 := hc2'.2.2.2.2.2
          have h3 : (st.pref F).length ≤ st.L := hinv.pref_le_L F hFmem; omega
  · -- Pre-maximal branch (`PF.length ≥ P.length`, so `PF = P`).
    simp only [hnext, ↓reduceDIte]
    have hmax_eq : st.pref F = G.multiVizingPath κ st.χ F := by
      have hlen : (st.pref F).length = (G.multiVizingPath κ st.χ F).length := by omega
      conv_lhs => rw [hPF_eq, hlen]
      exact List.take_length
    have hcenters_erase : ∀ F₁ ∈ st.ℱ.erase F, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
        F₂.center ∉ walkVerticesFrom G F₁.center (st.pref F₁) := fun F₁ h1 F₂ h2 hne =>
      hinv.centers_disjoint_prefs F₁ (Finset.mem_of_mem_erase h1) F₂ h2 hne
    have hc3 := multiUpdatePathCase3_preserves hχ h75 hinv.matchesUEdges hinv.nonTrivial
      hcenters_erase hinv.pref_le_L hFmem hmax_eq
    have hex3 := multiUpdatePathCase3_extra hχ h75 hinv.matchesUEdges
      hinv.pref_le_L hFmem hmax_eq
    dsimp only at hc3 hex3
    set res3 := multiUpdatePathCase3 G κ st F
    have hprim_sub : EdgeGraph.uEdgesOfColor res3.1.U α ⊆ EdgeGraph.uEdgesOfColor st.U α :=
      primedUEdges_subset_of_subset hc3.2.2.1
    have hprim_sdiff : (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor res3.1.U α).card =
        (st.ℱ \ res3.1.ℱ).card := by
      rw [Finset.card_sdiff_of_subset hprim_sub, ← h75.card_eq, ← hc3.1.inv75.card_eq,
        Finset.card_sdiff_of_subset (Finset.Subset.trans hc3.2.1 (Finset.erase_subset _ _))]
    have hℱ_dec : res3.1.ℱ.card + 1 ≤ st.ℱ.card := by
      have h1 : res3.1.ℱ.card ≤ (st.ℱ.erase F).card := Finset.card_le_card hc3.2.1
      have h2 := Finset.card_erase_add_one hFmem
      omega
    obtain ⟨u₁, u₂, hcost3⟩ := hex3.2.2.2
    refine ⟨hc3.1, hc3.2.2.2.1, Finset.Subset.trans hc3.2.1 (Finset.erase_subset _ _),
      fun _ _ _ => by rw [hc3.2.2.2.2.1],
      Or.inr ⟨fun h => (Finset.mem_erase.mp (hc3.2.1 h)).1 rfl, hc3.2.1, hex3.1,
        uEdges_subset_of_subset hc3.2.2.1, hprim_sdiff, hc3.2.2.2.2.2.2.2.1,
        hc3.2.2.2.2.2.2.2.2, ?_, ⟨u₁, u₂, by omega⟩,
        Or.inl ⟨hc3.2.2.2.2.2.1, uFans_subset_of_subset hc3.2.2.1, hex3.2.1,
          by rw [hprim_sdiff]; exact hex3.2.2.1,
          fun γ => le_trans (hc3.2.2.2.2.2.2.1 γ) (by omega)⟩⟩⟩
    have := hc3.2.2.2.2.2.2.1 α; omega

/-! ### Round, loop, and whole-run invariants (Multigraph Lemmas 7.7 and 7.8) -/

/-- Scanning `rest` in `multiReduceRoundList` preserves `MultiReduceInv`, establishes
`MultiInvariant7_6` (`|P_F| = L` for all surviving `F ∈ ℱ`), shrinks `ℱ`, keeps `L` fixed, and
updates `removedAt` only on removed fans. -/
theorem multiReduceRoundList_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} (rest : List (MultiVizingFan V E)) :
    ∀ {st : MultiReduceState V E},
      rest.Nodup →
      MultiReduceInv G κ μ α st →
      MultiRoundInv st rest →
      let st' := (multiReduceRoundList G κ st rest).1
      MultiReduceInv G κ μ α st' ∧
      MultiInvariant7_6 st' ∧
      st'.L = st.L ∧
      st'.ℱ ⊆ st.ℱ ∧
      (∀ F ∈ st.ℱ \ st'.ℱ, st'.removedAt F = some st.L) ∧
      (∀ F ∉ st.ℱ \ st'.ℱ, st'.removedAt F = st.removedAt F) := by
  induction rest with
  | nil =>
    intro st _ hinv hrnd
    dsimp only [multiReduceRoundList]
    refine ⟨hinv, fun F hF => hrnd.2.2 F hF List.not_mem_nil, rfl, Finset.Subset.refl _,
      fun F hF => by simp at hF, fun _ _ => rfl⟩
  | cons F tl ih =>
    intro st hnodup hinv hrnd
    rw [List.nodup_cons] at hnodup
    dsimp only [multiReduceRoundList]
    by_cases hFmem : F ∈ st.ℱ
    · simp only [hFmem, ↓reduceIte]
      have hPF_len : (st.pref F).length = st.L - 1 := hrnd.2.1 F hFmem List.mem_cons_self
      have hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length := by
        intro F' hF'
        by_cases hmem : F' ∈ F :: tl
        · have := hrnd.2.1 F' hF' hmem; omega
        · have := hrnd.2.2 F' hF' hmem; omega
      have hstep := multiUpdatePath_spec hinv hFmem hrnd.1 hPF_len hPF_min
      set st₁ := (multiUpdatePath G κ st F).1
      have hrnd₁ : MultiRoundInv st₁ tl := by
        refine ⟨by rw [hstep.L_eq]; exact hrnd.1, ?_, ?_⟩
        · intro F' hF' htl
          have hne : F' ≠ F := fun h => hnodup.1 (h ▸ htl)
          rw [hstep.pref_other F' hF' hne, hstep.L_eq]
          exact hrnd.2.1 F' (hstep.fans_sub hF') (List.mem_cons_of_mem F htl)
        · intro F' hF' hnot_tl
          by_cases h1 : F' = F
          · subst h1
            rcases hstep.keep_or_remove with hkeep | hrem
            · rw [hkeep.2.2.2.2.2.1, hstep.L_eq, hPF_len]; have := hrnd.1; omega
            · exact absurd hF' hrem.1
          · rw [hstep.pref_other F' hF' h1, hstep.L_eq]
            exact hrnd.2.2 F' (hstep.fans_sub hF') (fun hm =>
              (List.mem_cons.mp hm).elim h1 hnot_tl)
      have hrest := ih hnodup.2 hstep.inv' hrnd₁
      set st₂ := (multiReduceRoundList G κ st₁ tl).1
      have hsub : st₂.ℱ ⊆ st.ℱ := Finset.Subset.trans hrest.2.2.2.1 hstep.fans_sub
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1.trans hstep.L_eq, hsub, ?_, ?_⟩
      · intro F₁ hF₁
        rw [Finset.mem_sdiff] at hF₁
        by_cases h1 : F₁ ∈ st₁.ℱ
        · rw [hrest.2.2.2.2.1 F₁ (Finset.mem_sdiff.mpr ⟨h1, hF₁.2⟩), hstep.L_eq]
        · rw [hrest.2.2.2.2.2 F₁ (fun hm => h1 (Finset.mem_sdiff.mp hm).1)]
          rcases hstep.keep_or_remove with hkeep | hrem
          · exact absurd (hkeep.2.1.symm ▸ hF₁.1) h1
          · exact hrem.2.2.2.2.2.1 F₁ (Finset.mem_sdiff.mpr ⟨hF₁.1, h1⟩)
      · intro F₁ hF₁
        have hnot1 : F₁ ∉ st₁.ℱ \ st₂.ℱ := fun hm =>
          hF₁ (Finset.mem_sdiff.mpr ⟨hstep.fans_sub (Finset.mem_sdiff.mp hm).1,
            (Finset.mem_sdiff.mp hm).2⟩)
        rw [hrest.2.2.2.2.2 F₁ hnot1]
        rcases hstep.keep_or_remove with hkeep | hrem
        · rw [hkeep.2.2.2.2.1]
        · exact hrem.2.2.2.2.2.2.1 F₁ (fun hm =>
            hF₁ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1,
              fun h2 => (Finset.mem_sdiff.mp hm).2 (hrest.2.2.2.1 h2)⟩))
    · simp only [hFmem, ↓reduceIte]
      have hrnd' : MultiRoundInv st tl := by
        refine ⟨hrnd.1, fun F' hF' htl => hrnd.2.1 F' hF' (List.mem_cons_of_mem F htl),
          fun F' hF' hnot_tl => hrnd.2.2 F' hF' (fun hm =>
            (List.mem_cons.mp hm).elim (fun heq => hFmem (heq ▸ hF')) hnot_tl)⟩
      exact ih hnodup.2 hinv hrnd'

/-- One full round `multiReduceRound` preserves `MultiReduceInv` and `MultiInvariant7_6`,
increments `L` by `1`, and shrinks `ℱ`. -/
theorem multiReduceRound_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st) (h76 : MultiInvariant7_6 st) :
    let st' := (multiReduceRound G κ st).1
    MultiReduceInv G κ μ α st' ∧
    MultiInvariant7_6 st' ∧
    st'.L = st.L + 1 ∧
    st'.ℱ ⊆ st.ℱ ∧
    (∀ F ∈ st.ℱ \ st'.ℱ, st'.removedAt F = some (st.L + 1)) ∧
    (∀ F ∉ st.ℱ \ st'.ℱ, st'.removedAt F = st.removedAt F) := by
  dsimp only [multiReduceRound]
  set st_inc : MultiReduceState V E := { st with L := st.L + 1 }
  have hinv_inc : MultiReduceInv G κ μ α st_inc :=
    ⟨hinv.isPartial,
      ⟨hinv.inv75.pref_is_prefix, hinv.inv75.pref_not_parallel, hinv.inv75.S_eq_union,
        hinv.inv75.isSeparable, hinv.inv75.card_eq, hinv.inv75.uAvoiding, hinv.inv75.vertexDisjoint⟩,
      hinv.matchesUEdges, hinv.nonTrivial,
      hinv.centers_disjoint_prefs,
      fun F hF => by dsimp only [st_inc]; have := hinv.pref_le_L F hF; omega⟩
  have hrnd_inc : MultiRoundInv st_inc st_inc.ℱ.toList :=
    ⟨by dsimp only [st_inc]; omega,
     fun F hF _ => by dsimp only [st_inc]; rw [h76 F hF]; omega,
     fun F hF hnot => absurd (Finset.mem_toList.mpr hF) hnot⟩
  exact multiReduceRoundList_inv st_inc.ℱ.toList (Finset.nodup_toList _) hinv_inc hrnd_inc

/-- `multiReduceLoop` preserves `MultiReduceInv` and `MultiInvariant7_6` and either reaches
`|ℱ| ≤ lam0 / 2` or runs all `fuel` rounds (`st'.L = st.L + fuel`). -/
theorem multiReduceLoop_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α lam0 : ℕ} (fuel : ℕ) :
    ∀ {st : MultiReduceState V E},
      MultiReduceInv G κ μ α st →
      MultiInvariant7_6 st →
      let st' := (multiReduceLoop G κ lam0 st fuel).1
      MultiReduceInv G κ μ α st' ∧
      MultiInvariant7_6 st' ∧
      st'.ℱ ⊆ st.ℱ ∧
      st.L ≤ st'.L ∧
      (st'.ℱ.card ≤ lam0 / 2 ∨ st'.L = st.L + fuel) := by
  induction fuel with
  | zero =>
    intro st hinv h76
    dsimp only [multiReduceLoop]
    exact ⟨hinv, h76, Finset.Subset.refl _, le_rfl, Or.inr (by simp)⟩
  | succ fuel ih =>
    intro st hinv h76
    dsimp only [multiReduceLoop]
    split_ifs with hstop
    · exact ⟨hinv, h76, Finset.Subset.refl _, le_rfl, Or.inl hstop⟩
    · have h1 := multiReduceRound_inv hinv h76
      have h2 := ih h1.1 h1.2.1
      dsimp only
      refine ⟨h2.1, h2.2.1, Finset.Subset.trans h2.2.2.1 h1.2.2.2.1, by omega, ?_⟩
      rcases h2.2.2.2.2 with hcard | hL
      · exact Or.inl hcard
      · exact Or.inr (by omega)

/-- With fuel `G.edges.card + 1` starting at `L = 0`, `multiReduceLoop` always terminates with
`st'.ℱ.card ≤ lam0 / 2` (since no simple path can have length `G.edges.card + 1`). -/
theorem multiReduceLoop_card_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α lam0 : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st) (h76 : MultiInvariant7_6 st) (hL0 : st.L = 0) :
    (multiReduceLoop G κ lam0 st (G.edges.card + 1)).1.ℱ.card ≤ lam0 / 2 := by
  have h := multiReduceLoop_inv (lam0 := lam0) (G.edges.card + 1) hinv h76
  rcases h.2.2.2.2 with hle | hL
  · exact hle
  · by_contra hgt
    have hpos : 0 < (multiReduceLoop G κ lam0 st (G.edges.card + 1)).1.ℱ.card := by omega
    obtain ⟨F, hFmem⟩ := Finset.card_pos.mp hpos
    set st' := (multiReduceLoop G κ lam0 st (G.edges.card + 1)).1
    have hlen : (st'.pref F).length = G.edges.card + 1 := by
      rw [h.2.1 F hFmem, hL, hL0, Nat.zero_add]
    have hle_P := (h.1.inv75.pref_is_prefix F hFmem).1
    obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec h.1.isPartial
      (h.1.inv75.uAvoiding F hFmem).1 (h.1.nonTrivial F hFmem)
    have hP_le := hP_spec.1.1.length_le_card_edges
    omega

/-! ### Paper's numbered lemmas: Multigraph Lemma 7.7, Lemma 7.8, and end condition -/

/-- **Multigraph Lemma 7.7** (`vizing-for-multi.tex:141–153`, `lem:invar` in `build-ufans.tex:190–255`):
Strengthened Invariant 7.5 holds after trivial-fan activation, after every call to `Update-Path`
within a round (including the new parallel-edge Case 2'), after every round, and at termination
of `Reduce-U-Edges`. -/
theorem multi_lemma_7_7 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    let res := multiReduceUEdges G κ χ U ℱ
    MultiInvariant7_5 G κ μ α res.state ∧ MultiReduceInv G κ μ α res.state := by
  dsimp only [multiReduceUEdges]
  have h1 := activateTrivialMultiFans_inv hinp
  have h2 := multiReduceLoop_inv (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1
  exact ⟨h2.1.inv75, h2.1⟩

/-- **Multigraph Lemma 7.8** (`lem:invar2`, `build-ufans.tex:257–262`):
Invariant 7.6 (`|P_F| = L` for all `F ∈ ℱ`) holds after trivial-fan activation, after every round,
and at termination of `Reduce-U-Edges`. -/
theorem multi_lemma_7_8 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    MultiInvariant7_6 (multiReduceUEdges G κ χ U ℱ).state := by
  dsimp only [multiReduceUEdges]
  have h1 := activateTrivialMultiFans_inv hinp
  exact (multiReduceLoop_inv (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1).2.1

/-- Termination end condition of multigraph `Reduce-U-Edges` (`build-ufans.tex:141`): upon
termination, `|ℱ'| ≤ λ_α / 2` and `|E_α(U')| ≤ λ_α / 2`. -/
theorem multiReduceUEdges_end_cond [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    let res := multiReduceUEdges G κ χ U ℱ
    res.state.ℱ.card ≤ ℱ.card / 2 ∧
    (EdgeGraph.uEdgesOfColor res.state.U α).card ≤ (EdgeGraph.uEdgesOfColor U α).card / 2 := by
  dsimp only [multiReduceUEdges]
  have h1 := activateTrivialMultiFans_inv hinp
  have hcard := multiReduceLoop_card_le (lam0 := ℱ.card) h1.1 h1.2.1 h1.2.2.1
  have hinv := (multi_lemma_7_7 hinp).1
  dsimp only [multiReduceUEdges] at hinv
  refine ⟨hcard, ?_⟩
  rw [← hinv.card_eq, ← hinp.matchesUEdges.card_eq hinp.vertexDisjoint]
  exact hcard

end Vizing
