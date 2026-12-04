module

public import Vizing.Bipartite.Algorithm1
import Mathlib.Tactic.Ring

/-!
# While-loop invariants and success fraction: Claim 3.3 and Lemmas 3.4–3.5

This file proves the invariants and success-fraction bound for the **while** loop of Algorithm 1
(`BipartiteExtension`, `bipartite.tex` Lines 84–108):

* `WhileInv`: the loop invariant bundle maintained by `whileStep` and `whileRun`.
* `claim_3_3` (**Claim 3.3**): throughout the **while** loop, at most `4m / Δ` edges receive
  color `α` or `β` (`Δ * (count α + count β) ≤ 4 * m`).
* `lemma_3_4` (**Lemma 3.4**): throughout the **while** loop, (i) `C` consists of all edges of `U`
  colored under `χ`, and (ii) every edge in `Φ` is popular (`α ∈ miss(u)` and `β ∈ miss(v)`).
* `lemma_3_5` (**Lemma 3.5**): when `|Φ| + |C| < λ / (10Δ)`, at most `(|Φ| + |C|) + 4Δ|Φ| < λ/2`
  edges of `U` are bad, so at least half of the edges of `U` succeed (increasing `|Φ| + |C|` by
  `1`, while bad edges leave the state unchanged).
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-! ### While-loop invariant (Claim 3.3 and Lemma 3.4) -/

/-- Loop invariant for the **while** loop of Algorithm 1 (`BipartiteExtension`). -/
structure WhileInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (U : Finset E) (χ₀ : E → Option ℕ) (α β : ℕ) (st : BipExtState E) : Prop where
  isPartial : G.IsPartialColoring Δ st.χ
  colors_eq : st.α = α ∧ st.β = β
  Phi_sub : st.Φ ⊆ U
  C_sub : st.C ⊆ U
  disjoint : Disjoint st.Φ st.C
  extends_init : G.ExtendsTo Δ χ₀ st.χ st.C
  C_eq : ∀ e ∈ U, st.χ e ≠ none ↔ e ∈ st.C
  Phi_popular : ∀ e ∈ st.Φ, Popular G Δ st.χ α β e
  ab_count : G.colorCount st.χ α + G.colorCount st.χ β ≤
    G.colorCount χ₀ α + G.colorCount χ₀ β + st.C.card
  size_le : st.Φ.card + st.C.card ≤ whileTarget U.card Δ

/-- The invariant holds at the start of the **while** loop (`initState χ₀ α β`, Line 83). -/
theorem whileInv_init [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {Δ : ℕ}
    {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ}
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none) :
    WhileInv G Δ U χ₀ α β (initState χ₀ α β) where
  isPartial := hχ₀
  colors_eq := ⟨rfl, rfl⟩
  Phi_sub := Finset.empty_subset U
  C_sub := Finset.empty_subset U
  disjoint := Finset.disjoint_empty_left _
  extends_init := ⟨hχ₀, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩
  C_eq := fun e he => by simp [initState, hU_uncol e he]
  Phi_popular := fun _ h => absurd h (Finset.notMem_empty _)
  ab_count := by simp [initState]
  size_le := by simp [initState]

/-- Properties of `orientedAfterSwap` for a Type III edge `e ∈ U \ (Φ ∪ C)` with `cu₀ ≠ cv₀`. -/
theorem orientedAfterSwap_spec [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ} {st : BipExtState E}
    (hΔ : G.maxDeg ≤ Δ) (hU : G.IsMatching U) (hαβ : α ≠ β)
    (hinv : WhileInv G Δ U χ₀ α β st)
    {e : E} (heU : e ∈ U) (he_not : e ∉ st.Φ ∪ st.C)
    (hne_c : ch.pickMiss st.χ (ch.orient e).1 ≠ ch.pickMiss st.χ (ch.orient e).2) :
    let x := orientedAfterSwap G Δ ch st e
    G.ends e = s(x.1, x.2.1) ∧
    x.2.2.1 ∈ G.miss Δ st.χ x.1 ∧
    x.2.2.2 ∈ G.miss Δ st.χ x.2.1 ∧
    x.2.2.1 ≠ x.2.2.2 ∧
    x.2.2.1 ≠ β ∧
    x.2.2.2 ≠ α := by
  have heE : e ∈ G.edges := hU.1 heU
  have he_notC : e ∉ st.C := fun h => he_not (Finset.mem_union_right _ h)
  have he_uncol : st.χ e = none := by
    by_contra h
    exact he_notC ((hinv.C_eq e heU).mp h)
  have hends₀ : G.ends e = s((ch.orient e).1, (ch.orient e).2) := ch.orient_spec e heE
  have hu₀_mem : (ch.orient e).1 ∈ G.ends e := by rw [hends₀]; exact Sym2.mem_mk_left _ _
  have hv₀_mem : (ch.orient e).2 ∈ G.ends e := by rw [hends₀]; exact Sym2.mem_mk_right _ _
  have hcu₀ : ch.pickMiss st.χ (ch.orient e).1 ∈ G.miss Δ st.χ (ch.orient e).1 :=
    ch.pickMiss_mem st.χ _ (miss_nonempty_of_uncolored hinv.isPartial heE hu₀_mem he_uncol
      (le_trans (G.deg_le_maxDeg _) hΔ))
  have hcv₀ : ch.pickMiss st.χ (ch.orient e).2 ∈ G.miss Δ st.χ (ch.orient e).2 :=
    ch.pickMiss_mem st.χ _ (miss_nonempty_of_uncolored hinv.isPartial heE hv₀_mem he_uncol
      (le_trans (G.deg_le_maxDeg _) hΔ))
  obtain ⟨hα_eq, hβ_eq⟩ := hinv.colors_eq
  unfold orientedAfterSwap
  dsimp only
  split_ifs with hswap
  · refine ⟨hends₀.trans Sym2.eq_swap, hcv₀, hcu₀, hne_c.symm, ?_, ?_⟩
    · rcases hswap with h1 | h2
      · rw [hβ_eq] at h1; intro h; exact hne_c (h1.trans h.symm)
      · rw [hα_eq] at h2; rw [h2]; exact hαβ
    · rcases hswap with h1 | h2
      · rw [hβ_eq] at h1; rw [h1]; exact hαβ.symm
      · rw [hα_eq] at h2; intro h; exact hne_c (h.trans h2.symm)
  · push Not at hswap
    rw [hα_eq, hβ_eq] at hswap
    exact ⟨hends₀, hcu₀, hcv₀, hne_c, hswap.1, hswap.2⟩

/-- One iteration of the **while** loop preserves `WhileInv` and advances `|Φ| + |C|` by `1` on
success (keeping `st` unchanged on failure). -/
theorem whileStep_preserves_inv [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ} {st : BipExtState E}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hU : G.IsMatching U)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) (hαβ : α ≠ β)
    (hinv : WhileInv G Δ U χ₀ α β st) (hcond : whileCond U Δ st)
    {e : E} (heU : e ∈ U) :
    let out := whileStep G Δ ch st e
    WhileInv G Δ U χ₀ α β out.state ∧
    (out.succeeded = true → out.state.Φ.card + out.state.C.card = st.Φ.card + st.C.card + 1) ∧
    (out.succeeded = false → out.state = st) := by
  classical
  have hlt_target : st.Φ.card + st.C.card < whileTarget U.card Δ :=
    (whileCond_iff_lt_whileTarget hΔ_pos st).mp hcond
  have heE : e ∈ G.edges := hU.1 heU
  obtain ⟨hα_eq, hβ_eq⟩ := hinv.colors_eq
  unfold whileStep
  dsimp only
  split_ifs with he_in hceq hfail
  · -- Type I: failed
    exact ⟨hinv, fun h => by simp at h, fun _ => rfl⟩
  · -- Type II: `c_u = c_v`, color `e` with `c_u` and add `e` to `C`.
    dsimp only
    have he_notPhi : e ∉ st.Φ := fun h => he_in (Finset.mem_union_left _ h)
    have he_notC : e ∉ st.C := fun h => he_in (Finset.mem_union_right _ h)
    have he_uncol : st.χ e = none := by
      by_contra h; exact he_notC ((hinv.C_eq e heU).mp h)
    have hends : G.ends e = s((ch.orient e).1, (ch.orient e).2) := ch.orient_spec e heE
    have hu_mem : (ch.orient e).1 ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
    have hv_mem : (ch.orient e).2 ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_right _ _
    have hcu : ch.pickMiss st.χ (ch.orient e).1 ∈ G.miss Δ st.χ (ch.orient e).1 :=
      ch.pickMiss_mem st.χ _ (miss_nonempty_of_uncolored hinv.isPartial heE hu_mem he_uncol
        (le_trans (G.deg_le_maxDeg _) hΔ))
    have hcv : ch.pickMiss st.χ (ch.orient e).1 ∈ G.miss Δ st.χ (ch.orient e).2 := by
      rw [hceq]
      exact ch.pickMiss_mem st.χ _ (miss_nonempty_of_uncolored hinv.isPartial heE hv_mem he_uncol
        (le_trans (G.deg_le_maxDeg _) hΔ))
    have hpart' : G.IsPartialColoring Δ (Function.update st.χ e (some (ch.pickMiss st.χ (ch.orient e).1))) :=
      hinv.isPartial.update_some heE hends hcu hcv
    refine ⟨?_, ?_, fun h => by simp at h⟩
    · refine {
        isPartial := hpart'
        colors_eq := ⟨hα_eq, hβ_eq⟩
        Phi_sub := hinv.Phi_sub
        C_sub := Finset.insert_subset heU hinv.C_sub
        disjoint := Finset.disjoint_insert_right.mpr ⟨he_notPhi, hinv.disjoint⟩
        extends_init := ?_
        C_eq := ?_
        Phi_popular := ?_
        ab_count := ?_
        size_le := ?_ }
      · refine ⟨hpart', ?_, ?_⟩
        · intro f hf
          dsimp only at hf ⊢
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · simp
          · have hne : f ≠ e := fun h => he_notC (h ▸ hf)
            rw [Function.update_of_ne hne]
            exact hinv.extends_init.2.1 f hf
        · intro f hf hne0
          dsimp only
          by_cases hfe : f = e
          · subst hfe; simp
          · rw [Function.update_of_ne hfe]
            exact hinv.extends_init.2.2 f hf hne0
      · intro f hfU
        dsimp only
        by_cases hfe : f = e
        · subst hfe; simp
        · rw [Function.update_of_ne hfe, Finset.mem_insert]
          simp [hfe, hinv.C_eq f hfU]
      · intro f hfPhi
        obtain ⟨u', v', hf_ends, hu'α, hv'β⟩ := hinv.Phi_popular f hfPhi
        have hfne : f ≠ e := fun h => he_notPhi (h ▸ hfPhi)
        have hu'_not : u' ∉ G.ends e :=
          hU.2 f (hinv.Phi_sub hfPhi) e heU hfne u' (by rw [hf_ends]; exact Sym2.mem_mk_left _ _)
        have hv'_not : v' ∉ G.ends e :=
          hU.2 f (hinv.Phi_sub hfPhi) e heU hfne v' (by rw [hf_ends]; exact Sym2.mem_mk_right _ _)
        refine ⟨u', v', hf_ends, ?_, ?_⟩
        · rwa [miss_update_of_not_mem hu'_not]
        · rwa [miss_update_of_not_mem hv'_not]
      · dsimp only
        have hcα := colorCount_update_some_le (G := G) (χ := st.χ) (e₀ := e)
          (c₀ := ch.pickMiss st.χ (ch.orient e).1) (c := α)
        have hcβ := colorCount_update_some_le (G := G) (χ := st.χ) (e₀ := e)
          (c₀ := ch.pickMiss st.χ (ch.orient e).1) (c := β)
        have hCcard : (insert e st.C).card = st.C.card + 1 := Finset.card_insert_of_notMem he_notC
        have hab := hinv.ab_count
        have h10 : (if α = ch.pickMiss st.χ (ch.orient e).1 then 1 else 0) +
            (if β = ch.pickMiss st.χ (ch.orient e).1 then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hαβ
          · omega
          · omega
          · omega
        omega
      · dsimp only; rw [Finset.card_insert_of_notMem he_notC]; omega
    · intro _
      rw [Finset.card_insert_of_notMem he_notC]; omega
  · -- Type III: failed (Line 100–103)
    exact ⟨hinv, fun h => by simp at h, fun _ => rfl⟩
  · -- Type III: succeeded (Line 104–107), flip `P_u` and `P_v` and add `e` to `Φ`.
    dsimp only
    have he_notPhi : e ∉ st.Φ := fun h => he_in (Finset.mem_union_left _ h)
    have he_notC : e ∉ st.C := fun h => he_in (Finset.mem_union_right _ h)
    obtain ⟨hends, hcu, hcv, hcu_ne_cv, hcu_ne_β, hcv_ne_α⟩ :=
      orientedAfterSwap_spec hΔ hU hαβ hinv heU he_in hceq
    set x := orientedAfterSwap G Δ ch st e
    set u := x.1
    set v := x.2.1
    set cu := x.2.2.1
    set cv := x.2.2.2
    set Pu := charPathU G Δ ch st e
    set endU := charEndU G Δ ch st e
    set Pv := charPathV G Δ ch st e
    set endV := charEndV G Δ ch st e
    have hcu_Icc : cu ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr (mem_miss.mp hcu).1
    have hcv_Icc : cv ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr (mem_miss.mp hcv).1
    have hPu : G.IsMaxAltPathFrom Δ st.χ cu α u endU Pu := by
      have h := G.maxAltPath_spec hinv.isPartial hcu_Icc hα (Or.inl hcu)
      simpa only [Pu, endU, charPathU, charEndU, x, u, cu, hα_eq] using h
    have hPv : G.IsMaxAltPathFrom Δ st.χ cv β v endV Pv := by
      have h := G.maxAltPath_spec hinv.isPartial hcv_Icc hβ (Or.inl hcv)
      simpa only [Pv, endV, charPathV, charEndV, x, v, cv, hβ_eq] using h
    set χ₁ := flipPath st.χ cu α Pu
    set χ₂ := flipPath χ₁ cv β Pv
    have hpart₁ : G.IsPartialColoring Δ χ₁ := hPu.flipPath_isPartialColoring hinv.isPartial hcu_Icc hα
    have hPv₁ : G.IsMaxAltPathFrom Δ χ₁ cv β v endV Pv :=
      hPv.of_flipPath_disjoint_colors hcu_ne_cv.symm hcv_ne_α hcu_ne_β.symm hαβ.symm Pu
    have hpart₂ : G.IsPartialColoring Δ χ₂ := hPv₁.flipPath_isPartialColoring hpart₁ hcv_Icc hβ
    -- Show `α ∈ miss_{χ₂}(u)` and `β ∈ miss_{χ₂}(v)`.
    have hα_miss_u₁ : α ∈ G.miss Δ χ₁ u := hPu.miss_flipPath_start_mem_right hinv.isPartial hα hcu
    have hα_miss_u₂ : α ∈ G.miss Δ χ₂ u :=
      (mem_miss_flipPath_of_ne hcv_ne_α.symm hαβ Pv u).mpr hα_miss_u₁
    have hcv_miss_v₁ : cv ∈ G.miss Δ χ₁ v :=
      (mem_miss_flipPath_of_ne hcu_ne_cv.symm hcv_ne_α Pu v).mpr hcv
    have hβ_miss_v₂ : β ∈ G.miss Δ χ₂ v := hPv₁.miss_flipPath_start_mem_right hpart₁ hβ hcv_miss_v₁
    -- Neither `endU` nor `endV` is incident to any edge in `st.Φ` (using `¬ hfail` and `e ∉ st.Φ`).
    push Not at hfail
    have hPhi_er : st.Φ.erase e = st.Φ := Finset.erase_eq_of_notMem he_notPhi
    rw [hPhi_er] at hfail
    -- Uncolored edges are unchanged by both flips.
    have hnone_iff : ∀ f, χ₂ f = none ↔ st.χ f = none := fun f =>
      (flipPath_eq_none_iff χ₁ cv β Pv f).trans (flipPath_eq_none_iff st.χ cu α Pu f)
    -- Color counts of `α` and `β` do not increase!
    have hcnt_α : G.colorCount χ₂ α ≤ G.colorCount st.χ α := by
      calc G.colorCount χ₂ α
          = G.colorCount χ₁ α := colorCount_flipPath_of_ne G χ₁ hcv_ne_α.symm hαβ Pv
        _ ≤ G.colorCount st.χ α := hPu.colorCount_flipPath_le hcu
    have hcnt_β : G.colorCount χ₂ β ≤ G.colorCount st.χ β := by
      calc G.colorCount χ₂ β
          ≤ G.colorCount χ₁ β := hPv₁.colorCount_flipPath_le hcv_miss_v₁
        _ = G.colorCount st.χ β := colorCount_flipPath_of_ne G st.χ hcu_ne_β.symm hαβ.symm Pu
    refine ⟨?_, ?_, fun h => by simp at h⟩
    · refine {
        isPartial := by simpa only [χ₂, χ₁, hα_eq, hβ_eq] using hpart₂
        colors_eq := ⟨hα_eq, hβ_eq⟩
        Phi_sub := Finset.insert_subset heU hinv.Phi_sub
        C_sub := hinv.C_sub
        disjoint := Finset.disjoint_insert_left.mpr ⟨he_notC, hinv.disjoint⟩
        extends_init := ?_
        C_eq := ?_
        Phi_popular := ?_
        ab_count := ?_
        size_le := ?_ }
      · refine ⟨by simpa only [χ₂, χ₁, hα_eq, hβ_eq] using hpart₂, ?_, ?_⟩
        · intro f hf
          have hne := hinv.extends_init.2.1 f hf
          simpa only [χ₂, χ₁, hα_eq, hβ_eq, ne_eq, hnone_iff] using hne
        · intro f hf hne
          have hne' := hinv.extends_init.2.2 f hf hne
          simpa only [χ₂, χ₁, hα_eq, hβ_eq, ne_eq, hnone_iff] using hne'
      · intro f hfU
        simpa only [χ₂, χ₁, hα_eq, hβ_eq, ne_eq, hnone_iff] using hinv.C_eq f hfU
      · intro f hf
        rw [Finset.mem_insert] at hf
        rcases hf with rfl | hfPhi
        · refine ⟨u, v, hends, ?_, ?_⟩
          · simpa only [χ₂, χ₁, hα_eq, hβ_eq] using hα_miss_u₂
          · simpa only [χ₂, χ₁, hα_eq, hβ_eq] using hβ_miss_v₂
        · obtain ⟨u', v', hf_ends, hu'α, hv'β⟩ := hinv.Phi_popular f hfPhi
          have hfne : f ≠ e := fun h => he_notPhi (h ▸ hfPhi)
          have hu'_mem_f : u' ∈ G.ends f := by rw [hf_ends]; exact Sym2.mem_mk_left _ _
          have hv'_mem_f : v' ∈ G.ends f := by rw [hf_ends]; exact Sym2.mem_mk_right _ _
          have hu_mem_e : u ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
          have hv_mem_e : v ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_right _ _
          have hu'_ne_u : u' ≠ u := fun h => hU.2 f (hinv.Phi_sub hfPhi) e heU hfne u' hu'_mem_f (h ▸ hu_mem_e)
          have hu'_ne_v : u' ≠ v := fun h => hU.2 f (hinv.Phi_sub hfPhi) e heU hfne u' hu'_mem_f (h ▸ hv_mem_e)
          have hv'_ne_u : v' ≠ u := fun h => hU.2 f (hinv.Phi_sub hfPhi) e heU hfne v' hv'_mem_f (h ▸ hu_mem_e)
          have hv'_ne_v : v' ≠ v := fun h => hU.2 f (hinv.Phi_sub hfPhi) e heU hfne v' hv'_mem_f (h ▸ hv_mem_e)
          have hu'_ne_endU : u' ≠ endU := fun h => hfail.1 f hfPhi (h ▸ hu'_mem_f)
          have hu'_ne_endV : u' ≠ endV := fun h => hfail.2 f hfPhi (h ▸ hu'_mem_f)
          have hv'_ne_endU : v' ≠ endU := fun h => hfail.1 f hfPhi (h ▸ hv'_mem_f)
          have hv'_ne_endV : v' ≠ endV := fun h => hfail.2 f hfPhi (h ▸ hv'_mem_f)
          refine ⟨u', v', hf_ends, ?_, ?_⟩
          · have h1 : G.miss Δ χ₂ u' = G.miss Δ st.χ u' :=
              (hPv₁.miss_flipPath_of_ne hu'_ne_v hu'_ne_endV).trans
                (hPu.miss_flipPath_of_ne hu'_ne_u hu'_ne_endU)
            simpa only [χ₂, χ₁, hα_eq, hβ_eq, h1] using hu'α
          · have h1 : G.miss Δ χ₂ v' = G.miss Δ st.χ v' :=
              (hPv₁.miss_flipPath_of_ne hv'_ne_v hv'_ne_endV).trans
                (hPu.miss_flipPath_of_ne hv'_ne_u hv'_ne_endU)
            simpa only [χ₂, χ₁, hα_eq, hβ_eq, h1] using hv'β
      · have hab := hinv.ab_count
        have hsum : G.colorCount χ₂ α + G.colorCount χ₂ β ≤
            G.colorCount χ₀ α + G.colorCount χ₀ β + st.C.card := by omega
        simpa only [χ₂, χ₁, hα_eq, hβ_eq] using hsum
      · dsimp only; rw [Finset.card_insert_of_notMem he_notPhi]; omega
    · intro _
      rw [Finset.card_insert_of_notMem he_notPhi]; omega

/-- Multi-step preservation of `WhileInv` by `whileRun`, together with the termination condition
`¬ whileCond` when `terminated = true`. -/
theorem whileRun_preserves_inv [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hU : G.IsMatching U)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) (hαβ : α ≠ β) :
    ∀ (t : ℕ) (st : BipExtState E) (seq : Fin t → E),
      WhileInv G Δ U χ₀ α β st →
      (∀ i, seq i ∈ U) →
      let res := whileRun G Δ ch U t st seq
      WhileInv G Δ U χ₀ α β res.1 ∧ (res.2.2 = true → ¬ whileCond U Δ res.1)
  | 0, st, _, hinv, _ => by
    refine ⟨hinv, fun ht => ?_⟩
    simpa [whileRun] using ht
  | t + 1, st, seq, hinv, hseq => by
    unfold whileRun
    by_cases hc : whileCond U Δ st
    · have hstep := (whileStep_preserves_inv (ch := ch) hΔ_pos hΔ hU hα hβ hαβ hinv hc (hseq 0)).1
      simpa only [hc, ↓reduceIte] using
        whileRun_preserves_inv (ch := ch) hΔ_pos hΔ hU hα hβ hαβ t
          (whileStep G Δ ch st (seq 0)).state (fun i => seq i.succ) hstep (fun i => hseq i.succ)
    · have hrun : (if whileCond U Δ st then
          let out := whileStep G Δ ch st (seq 0)
          let res := whileRun G Δ ch U t out.state (fun i => seq i.succ)
          (res.1, out.steps + res.2.1, res.2.2)
        else (st, 0, true)) = (st, 0, true) := ite_eq_right (fun h => absurd h hc)
      rw [hrun]
      exact ⟨hinv, fun _ => hc⟩

/-! ### Claim 3.3 (`cl:small colors:bipartite`) and Lemma 3.4 (`lem:bipartite:0:main`) -/

/-- **Claim 3.3** (Section 3, `cl:small colors:bipartite`): throughout the **while** loop of
Algorithm 1, the number of edges of `G` with color `α` or `β` is `O(m / Δ)`; specifically,
`Δ * (count(α) + count(β)) ≤ 4 * m`. -/
theorem claim_3_3 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ}
    {st : BipExtState E}
    (hΔ_pos : 1 ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card) (hU : G.IsMatching U)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) (hinv : WhileInv G Δ U χ₀ α β st) :
    Δ * (G.colorCount st.χ α + G.colorCount st.χ β) ≤ 4 * G.edges.card := by
  have hinit : Δ * (G.colorCount χ₀ α + G.colorCount χ₀ β) ≤ 2 * G.edges.card := hlc.mul_sum_le
  have hC_le : st.C.card ≤ whileTarget U.card Δ := le_trans (Nat.le_add_left _ _) hinv.size_le
  have htarget_le : Δ * whileTarget U.card Δ ≤ 2 * G.edges.card := by
    by_cases hU0 : U.card = 0
    · have ht0 : whileTarget 0 Δ = 0 := by
        unfold whileTarget; exact Nat.div_eq_of_lt (by omega)
      rw [hU0, ht0]; simp
    · have hpos : 1 ≤ whileTarget U.card Δ := whileTarget_pos hΔ_pos (by omega)
      have hlt : 10 * Δ * (whileTarget U.card Δ - 1) < U.card :=
        (lt_whileTarget_iff hΔ_pos).mp (by omega)
      have hUle : U.card ≤ G.edges.card := hU.card_le_edges
      have hmul : Δ * whileTarget U.card Δ = Δ * (whileTarget U.card Δ - 1) + Δ := by
        have : whileTarget U.card Δ = (whileTarget U.card Δ - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
      have h10 : 10 * (Δ * (whileTarget U.card Δ - 1)) = 10 * Δ * (whileTarget U.card Δ - 1) := by
        ring
      omega
  have hstep : Δ * (G.colorCount st.χ α + G.colorCount st.χ β) ≤
      Δ * (G.colorCount χ₀ α + G.colorCount χ₀ β) + Δ * st.C.card := by
    calc Δ * (G.colorCount st.χ α + G.colorCount st.χ β)
        ≤ Δ * (G.colorCount χ₀ α + G.colorCount χ₀ β + st.C.card) :=
          Nat.mul_le_mul_left Δ hinv.ab_count
      _ = Δ * (G.colorCount χ₀ α + G.colorCount χ₀ β) + Δ * st.C.card := Nat.mul_add _ _ _
  have hCmul : Δ * st.C.card ≤ Δ * whileTarget U.card Δ := Nat.mul_le_mul_left Δ hC_le
  omega

/-- **Lemma 3.4** (Section 3, `lem:bipartite:0:main`): throughout the execution of the **while**
loop of Algorithm 1, (i) `C` consists of all edges in `U` colored under `χ`, and (ii) every edge
in `Φ` is popular (`α ∈ miss_χ(u)` and `β ∈ miss_χ(v)`). -/
theorem lemma_3_4 [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hU : G.IsMatching U)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) (hαβ : α ≠ β)
    (t : ℕ) (seq : Fin t → E) (hseq : ∀ i, seq i ∈ U) :
    let st := (whileRun G Δ ch U t (initState χ₀ α β) seq).1
    st.C = U.filter (fun e => st.χ e ≠ none) ∧
    (∀ e ∈ st.Φ, Popular G Δ st.χ α β e) ∧
    G.IsPartialColoring Δ st.χ ∧
    G.ExtendsTo Δ χ₀ st.χ st.C := by
  have hinv := (whileRun_preserves_inv (ch := ch) hΔ_pos hΔ hU hα hβ hαβ t (initState χ₀ α β) seq
    (whileInv_init hχ₀ hU_uncol) hseq).1
  refine ⟨?_, hinv.Phi_popular, hinv.isPartial, hinv.extends_init⟩
  ext e
  simp only [Finset.mem_filter]
  constructor
  · intro hC
    exact ⟨hinv.C_sub hC, (hinv.C_eq e (hinv.C_sub hC)).mpr hC⟩
  · rintro ⟨heU, hne⟩
    exact (hinv.C_eq e heU).mp hne

/-! ### Lemma 3.5 (`lem:bipartite:1:main`): success fraction per iteration -/

/-- **Lemma 3.5** (Section 3, `lem:bipartite:1:main`): in any iteration of the **while** loop
(with `|Φ| + |C| < λ / (10Δ)`), the number of bad edges is at most `(|Φ| + |C|) + 4Δ|Φ| < λ/2`.
Hence at least half of the edges in `U` are good (`2 * |good| ≥ |U|`), each good edge increases
`|Φ| + |C|` by `1`, and each bad edge leaves `|Φ| + |C|` unchanged. -/
theorem lemma_3_5 [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ} {st : BipExtState E}
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hU : G.IsMatching U)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) (hαβ : α ≠ β)
    (hinv : WhileInv G Δ U χ₀ α β st) (hcond : whileCond U Δ st) :
    (badEdges G Δ ch U st).card ≤ (st.Φ.card + st.C.card) + 4 * Δ * st.Φ.card ∧
    2 * (badEdges G Δ ch U st).card < U.card ∧
    U.card ≤ 2 * (goodEdges G Δ ch U st).card := by
  classical
  obtain ⟨hα_eq, hβ_eq⟩ := hinv.colors_eq
  -- Split `badEdges` into Line 87 failures (`bad₁ ⊆ Φ ∪ C`) and Line 102 failures (`bad₂`).
  let bad₁ := (badEdges G Δ ch U st).filter fun e => e ∈ st.Φ ∪ st.C
  let bad₂ := (badEdges G Δ ch U st).filter fun e => e ∉ st.Φ ∪ st.C
  have hbad_split : (badEdges G Δ ch U st).card = bad₁.card + bad₂.card :=
    (Finset.card_filter_add_card_filter_not (s := badEdges G Δ ch U st)
      (p := fun e => e ∈ st.Φ ∪ st.C)).symm
  have hbad₁_le : bad₁.card ≤ st.Φ.card + st.C.card := by
    calc bad₁.card
        ≤ (st.Φ ∪ st.C).card := Finset.card_le_card (fun e he => (Finset.mem_filter.mp he).2)
      _ = st.Φ.card + st.C.card := Finset.card_union_of_disjoint hinv.disjoint
  -- Bound `bad₂.card ≤ 4 * Δ * st.Φ.card` by injecting `bad₂` into `st.Φ × Bool × Bool × Icc 1 Δ`:
  -- `(e', endChoice, colorChoice, c)` where `endChoice` picks one of the two ends `w` of `e'`,
  -- `colorChoice` picks `α` vs `β`, and `c ∈ [Δ]` is the other alternating color.
  have hbad₂_witness : ∀ e ∈ bad₂,
      ∃ p : E × Bool × Bool × ℕ,
        p.1 ∈ st.Φ ∧ p.2.2.2 ∈ Finset.Icc 1 Δ ∧
        let w := if p.2.1 then (ch.orient p.1).1 else (ch.orient p.1).2
        let γ := if p.2.2.1 then α else β
        G.maxAltPathEnd Δ st.χ p.2.2.2 γ w ∈ G.ends e := by
    intro e he
    have he_mem := Finset.mem_filter.mp he
    have he_bad := Finset.mem_filter.mp he_mem.1
    have heU : e ∈ U := he_bad.1
    have hfail : (whileStep G Δ ch st e).succeeded = false := he_bad.2
    have he_not : e ∉ st.Φ ∪ st.C := he_mem.2
    unfold whileStep at hfail
    dsimp only at hfail
    simp only [he_not, ↓reduceIte] at hfail
    have hceq : ch.pickMiss st.χ (ch.orient e).1 ≠ ch.pickMiss st.χ (ch.orient e).2 := by
      intro h; simp only [h, ↓reduceIte] at hfail; exact absurd hfail (by decide)
    simp only [hceq, ↓reduceIte] at hfail
    have hhit : (∃ e' ∈ st.Φ.erase e, charEndU G Δ ch st e ∈ G.ends e') ∨
        (∃ e' ∈ st.Φ.erase e, charEndV G Δ ch st e ∈ G.ends e') := by
      by_contra hn
      simp only [hn, ↓reduceIte] at hfail
      exact absurd hfail (by decide)
    obtain ⟨hends, hcu, hcv, _, _, _⟩ := orientedAfterSwap_spec hΔ hU hαβ hinv heU he_not hceq
    set x := orientedAfterSwap G Δ ch st e
    set u := x.1
    set v := x.2.1
    set cu := x.2.2.1
    set cv := x.2.2.2
    have hcu_Icc : cu ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr (mem_miss.mp hcu).1
    have hcv_Icc : cv ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr (mem_miss.mp hcv).1
    rcases hhit with ⟨e', he'_er, hw⟩ | ⟨e', he'_er, hw⟩
    · have he'Phi : e' ∈ st.Φ := Finset.mem_of_mem_erase he'_er
      have he'ends : G.ends e' = s((ch.orient e').1, (ch.orient e').2) :=
        ch.orient_spec e' (hU.1 (hinv.Phi_sub he'Phi))
      rw [he'ends, Sym2.mem_iff] at hw
      have hPu : G.IsMaxAltPathFrom Δ st.χ cu α u (charEndU G Δ ch st e) (charPathU G Δ ch st e) := by
        simpa only [charPathU, charEndU, x, u, cu, hα_eq] using
          G.maxAltPath_spec hinv.isPartial hcu_Icc hα (Or.inl hcu)
      have hrev := hPu.reverse
      have hend_back : G.maxAltPathEnd Δ st.χ cu α (charEndU G Δ ch st e) = u :=
        (G.maxAltPath_eq_of_isMaxAltPathFrom hinv.isPartial hrev).2
      have hu_mem : u ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
      rcases hw with hw1 | hw2
      · refine ⟨(e', true, true, cu), he'Phi, hcu_Icc, ?_⟩
        simp only [↓reduceIte]; rw [← hw1, hend_back]; exact hu_mem
      · refine ⟨(e', false, true, cu), he'Phi, hcu_Icc, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hw2, hend_back]; exact hu_mem
    · have he'Phi : e' ∈ st.Φ := Finset.mem_of_mem_erase he'_er
      have he'ends : G.ends e' = s((ch.orient e').1, (ch.orient e').2) :=
        ch.orient_spec e' (hU.1 (hinv.Phi_sub he'Phi))
      rw [he'ends, Sym2.mem_iff] at hw
      have hPv : G.IsMaxAltPathFrom Δ st.χ cv β v (charEndV G Δ ch st e) (charPathV G Δ ch st e) := by
        simpa only [charPathV, charEndV, x, v, cv, hβ_eq] using
          G.maxAltPath_spec hinv.isPartial hcv_Icc hβ (Or.inl hcv)
      have hrev := hPv.reverse
      have hend_back : G.maxAltPathEnd Δ st.χ cv β (charEndV G Δ ch st e) = v :=
        (G.maxAltPath_eq_of_isMaxAltPathFrom hinv.isPartial hrev).2
      have hv_mem : v ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_right _ _
      rcases hw with hw1 | hw2
      · refine ⟨(e', true, false, cv), he'Phi, hcv_Icc, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hw1, hend_back]; exact hv_mem
      · refine ⟨(e', false, false, cv), he'Phi, hcv_Icc, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hw2, hend_back]; exact hv_mem
  let T : Finset (E × Bool × Bool × ℕ) :=
    st.Φ ×ˢ ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 Δ))
  have hT_card : T.card = 4 * Δ * st.Φ.card := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
    have hsub : Δ + 1 - 1 = Δ := by omega
    rw [hsub]; ring
  have hbad₂_le : bad₂.card ≤ 4 * Δ * st.Φ.card := by
    rw [← hT_card]
    let f : E → E × Bool × Bool × ℕ := fun e =>
      if h : e ∈ bad₂ then (hbad₂_witness e h).choose else (e, false, false, 0)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      have he' : e ∈ bad₂ := Finset.mem_coe.mp he
      rw [Finset.mem_coe]
      simp only [f, he', ↓reduceDIte, T, Finset.mem_product, Finset.mem_univ, true_and]
      have hspec := (hbad₂_witness e he').choose_spec
      exact ⟨hspec.1, hspec.2.1⟩
    · intro e₁ h1 e₂ h2 heq
      have h1' : e₁ ∈ bad₂ := Finset.mem_coe.mp h1
      have h2' : e₂ ∈ bad₂ := Finset.mem_coe.mp h2
      simp only [f, h1', h2', ↓reduceDIte] at heq
      have hs1 := (hbad₂_witness e₁ h1').choose_spec.2.2
      have hs2 := (hbad₂_witness e₂ h2').choose_spec.2.2
      rw [heq] at hs1
      have h1U : e₁ ∈ U := (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1
      have h2U : e₂ ∈ U := (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1
      exact hU.eq_of_mem_ends h1U h2U hs1 hs2
  have hbad_le : (badEdges G Δ ch U st).card ≤ (st.Φ.card + st.C.card) + 4 * Δ * st.Φ.card := by
    omega
  have htwo_bad : 2 * (badEdges G Δ ch U st).card < U.card := by
    have h4 : 4 * Δ * st.Φ.card ≤ 4 * Δ * (st.Φ.card + st.C.card) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have h1 : st.Φ.card + st.C.card ≤ Δ * (st.Φ.card + st.C.card) :=
      Nat.le_mul_of_pos_left _ hΔ_pos
    have h5 : 2 * ((st.Φ.card + st.C.card) + 4 * Δ * st.Φ.card) ≤
        10 * Δ * (st.Φ.card + st.C.card) := by
      have : 2 * (Δ * (st.Φ.card + st.C.card) + 4 * Δ * (st.Φ.card + st.C.card)) =
          10 * Δ * (st.Φ.card + st.C.card) := by ring
      omega
    have hc : 10 * Δ * (st.Φ.card + st.C.card) < U.card := hcond
    omega
  have hpart_good_bad : (goodEdges G Δ ch U st).card + (badEdges G Δ ch U st).card = U.card := by
    unfold goodEdges badEdges
    have h := Finset.card_filter_add_card_filter_not (s := U)
      (p := fun e => (whileStep G Δ ch st e).succeeded = true)
    simpa only [Bool.not_eq_true] using h
  exact ⟨hbad_le, htwo_bad, by omega⟩

end Bipartite

end Vizing
