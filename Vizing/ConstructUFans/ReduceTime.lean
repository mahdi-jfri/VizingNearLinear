module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Vizing.ConstructUFans.ReducePotential

/-!
# Running time of `Reduce-U-Edges`: Claims 7.10, 7.11, 7.12, and Lemma 7.13 (Section 7.2)

This file proves the running-time bounds for `Reduce-U-Edges` and Algorithm 5 (`Update-Path`)
from Section 7.2 (`build-ufans.tex:254–308`):

* **Claim 7.10** (`claim_7_10`, `claim:UpdatePathTime`): each call to `Update-Path(F)` that does
  not remove `F` from `ℱ` takes `≤ 4` (`O(1)`) steps; otherwise it takes `≤ 4 · Δ + 4 · L + 16`
  (`O(Δ + L)`) steps.
* **Claim 7.11** (`claim_7_11`, `claim:UPtime bound`): total time in `Update-Path` calls, with
  surviving fans included (`build-ufans.tex:273–283`). See `corrections/paper.md`, "Claim 7.11".
* **Claim 7.12** (`claim_7_12`, `claim:path packing`): path-packing bound on `L_end` and `L_F`
  (`λ_α · L_end ≤ 6 · m_α + 7 · λ_α`, i.e., `L_F ≤ O(m_α / λ_α + 1)`; `build-ufans.tex:288–298`).
  See `corrections/paper.md`, "Claim 7.12".
* **Lemma 7.13** (`lemma_7_13`, `lem:new running time reduce`): `Reduce-U-Edges` runs in
  `≤ 93 · (m_α + Δ · λ_α)` (`O(m_α + Δ λ_α)`) steps and terminates with `|E_α(U')| ≤ λ_α / 2`.
* Non-vacuity example (`reduceInput_empty`) showing `ReduceInput` is satisfiable.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Claim 7.10: single-call running time of `Update-Path` -/

/-- **Claim 7.10** (`claim:UpdatePathTime`, Section 7.2, `build-ufans.tex:257–267`):
each call to `Update-Path(F)` for `F ∈ st.ℱ` that does not remove `F` from `ℱ` takes at most `4`
(`O(1)`) steps; otherwise it takes at most `4 · Δ + 4 · L + 16` (`O(Δ + L)`) steps. -/
theorem claim_7_10 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ)
    (hL : 1 ≤ st.L)
    (hPF_len : (st.pref F).length = st.L - 1)
    (hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length) :
    let res := updatePath G κ st F
    (F ∈ res.1.ℱ → res.2 ≤ 4) ∧
    (F ∉ res.1.ℱ → res.2 ≤ 4 * G.maxDeg + 4 * st.L + 16) := by
  have hspec := updatePath_spec hsimp hinv hFmem hL hPF_len hPF_min
  rcases hspec.keep_or_remove with hkeep | hrem
  · exact ⟨fun _ => by omega, fun hnot => absurd hkeep.1 hnot⟩
  · refine ⟨fun hmem => absurd hmem hrem.1, fun _ => ?_⟩
    obtain ⟨u₁, u₂, hcost⟩ := hrem.2.2.2.2.2.2.2.2.1
    have hd1 := G.deg_le_maxDeg u₁
    have hd2 := G.deg_le_maxDeg u₂
    omega

/-! ### Step 1 cost: activating trivial Vizing fans -/

/-- Activating a single trivial Vizing fan takes at most `2 · Δ + 5` steps. -/
theorem activateTrivialFan_steps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E}
    (hinp : ReduceInput G κ st.χ α st.U st.ℱ)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    (activateTrivialFan G κ st F).2 ≤ 2 * G.maxDeg + 5 := by
  have hF := (hinp.uAvoiding F hFmem).1
  have hlen : F.leaves.length ≤ G.maxDeg := hF.length_le_maxDeg
  have hv : (G.vizing κ st.χ F).2 = F.leaves.length + 1 := by
    simp [EdgeGraph.vizing, htriv]
  dsimp only [activateTrivialFan]
  omega

/-- Scanning `l` in `activateTrivialFansList` takes at most `(2 · Δ + 6) · l.length` steps. -/
theorem activateTrivialFansList_steps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} (l : List (VizingFan V E)) :
    ∀ {st : ReduceState V E},
      ReduceInput G κ st.χ α st.U st.ℱ →
      (activateTrivialFansList G κ st l).2 ≤ (2 * G.maxDeg + 6) * l.length := by
  induction l with
  | nil => intro st _; simp [activateTrivialFansList]
  | cons F rest ih =>
    intro st hinp
    dsimp only [activateTrivialFansList]
    split_ifs with hcond
    · have h1 := activateTrivialFan_steps_le hinp hcond.1 hcond.2
      have hpres := activateTrivialFan_preserves hinp hcond.1 hcond.2
      have h2 := ih hpres.1
      simp only [List.length_cons]
      have : (2 * G.maxDeg + 6) * (rest.length + 1) =
          (2 * G.maxDeg + 6) * rest.length + (2 * G.maxDeg + 6) := Nat.mul_succ _ _
      omega
    · have h2 := ih hinp
      simp only [List.length_cons]
      have : (2 * G.maxDeg + 6) * (rest.length + 1) =
          (2 * G.maxDeg + 6) * rest.length + (2 * G.maxDeg + 6) := Nat.mul_succ _ _
      omega

/-- Step 1 (`activateTrivialFans`) takes at most `(2 · Δ + 6) · |ℱ|` steps. -/
theorem activateTrivialFans_steps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    (activateTrivialFans G κ (initReduceState χ U ℱ)).2 ≤ (2 * G.maxDeg + 6) * ℱ.card := by
  dsimp only [activateTrivialFans]
  have h := activateTrivialFansList_steps_le (st := initReduceState χ U ℱ)
    (initReduceState χ U ℱ).ℱ.toList hinp
  simpa [initReduceState] using h

/-! ### Claim 7.11: total time in `Update-Path` calls -/

/-- Per-round step bound for `reduceRoundList`: each entry of `rest` contributes at most `4`
steps for non-removing or skip work, and each fan removed during the list contributes at most
`4 · Δ + 4 · L + 16` steps. -/
theorem reduceRoundList_steps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} (rest : List (VizingFan V E)) :
    ∀ {st : ReduceState V E},
      rest.Nodup →
      ReduceInv G κ α st →
      RoundInv st rest →
      let res := reduceRoundList G κ st rest
      res.2 ≤ 4 * rest.length +
        (4 * G.maxDeg + 4 * st.L + 16) * (st.ℱ \ res.1.ℱ).card := by
  induction rest with
  | nil => intro st _ _ _; simp [reduceRoundList]
  | cons F tl ih =>
    intro st hnodup hinv hrnd
    rw [List.nodup_cons] at hnodup
    dsimp only [reduceRoundList]
    split_ifs with hFmem
    · have hPF_len : (st.pref F).length = st.L - 1 := hrnd.2.1 F hFmem List.mem_cons_self
      have hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length := by
        intro F' hF'
        by_cases hmem : F' ∈ F :: tl
        · have := hrnd.2.1 F' hF' hmem; omega
        · have := hrnd.2.2 F' hF' hmem; omega
      have hstep := updatePath_spec hsimp hinv hFmem hrnd.1 hPF_len hPF_min
      have h710 := claim_7_10 hsimp hinv hFmem hrnd.1 hPF_len hPF_min
      set st₁ := (updatePath G κ st F).1
      have hrnd₁ : RoundInv st₁ tl := by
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
      have hrest_inv := reduceRoundList_inv hsimp tl hnodup.2 hstep.inv' hrnd₁
      set st₂ := (reduceRoundList G κ st₁ tl).1
      have hrest' : (reduceRoundList G κ st₁ tl).2 ≤
          4 * tl.length +
          (4 * G.maxDeg + 4 * st.L + 16) * (st₁.ℱ \ st₂.ℱ).card := by
        rw [← hstep.L_eq]; exact hrest
      rcases hstep.keep_or_remove with hkeep | hrem
      · have hs1 : (updatePath G κ st F).2 ≤ 4 := h710.1 hkeep.1
        have hst₁_ℱ : st₁.ℱ = st.ℱ := hkeep.2.1
        rw [hst₁_ℱ] at hrest'
        dsimp only
        simp only [List.length_cons]
        omega
      · have hs1 : (updatePath G κ st F).2 ≤ 4 * G.maxDeg + 4 * st.L + 16 := h710.2 hrem.1
        have hF_in_sdiff : F ∈ st.ℱ \ st₂.ℱ :=
          Finset.mem_sdiff.mpr ⟨hFmem, fun h => hrem.1 (hrest_inv.2.2.2.1 h)⟩
        have hsdiff_sub : st₁.ℱ \ st₂.ℱ ⊆ (st.ℱ \ st₂.ℱ).erase F := by
          intro G' hG'
          rw [Finset.mem_sdiff] at hG'
          refine Finset.mem_erase.mpr ⟨fun heq => hrem.1 (heq ▸ hG'.1),
            Finset.mem_sdiff.mpr ⟨hstep.fans_sub hG'.1, hG'.2⟩⟩
        have hsdiff_lt : (st₁.ℱ \ st₂.ℱ).card + 1 ≤ (st.ℱ \ st₂.ℱ).card := by
          have h1 := Finset.card_le_card hsdiff_sub
          have h2 := Finset.card_erase_add_one hF_in_sdiff
          omega
        set B := 4 * G.maxDeg + 4 * st.L + 16
        have hmul : B + B * (st₁.ℱ \ st₂.ℱ).card ≤ B * (st.ℱ \ st₂.ℱ).card := by
          calc B + B * (st₁.ℱ \ st₂.ℱ).card
              = B * ((st₁.ℱ \ st₂.ℱ).card + 1) := by rw [Nat.mul_succ, Nat.add_comm]
            _ ≤ B * (st.ℱ \ st₂.ℱ).card := Nat.mul_le_mul_left B hsdiff_lt
        dsimp only
        simp only [List.length_cons]
        omega
    · have hrnd' : RoundInv st tl :=
        ⟨hrnd.1, fun F' hF' htl => hrnd.2.1 F' hF' (List.mem_cons_of_mem F htl),
         fun F' hF' hnot_tl => hrnd.2.2 F' hF' (fun hm =>
           (List.mem_cons.mp hm).elim (fun heq => hFmem (heq ▸ hF')) hnot_tl)⟩
      have hrest := ih hnodup.2 hinv hrnd'
      dsimp only
      simp only [List.length_cons]
      omega

/-- Per-round step bound for `reduceRound`. -/
theorem reduceRound_steps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st) (h76 : Invariant7_6 st) :
    let res := reduceRound G κ st
    res.2 ≤ 4 * st.ℱ.card + (4 * G.maxDeg + 4 * (st.L + 1) + 16) * (st.ℱ \ res.1.ℱ).card := by
  dsimp only [reduceRound]
  set st_inc : ReduceState V E := { st with L := st.L + 1 }
  have hinv_inc : ReduceInv G κ α st_inc :=
    ⟨hinv.isPartial,
      ⟨hinv.inv75.pref_is_prefix, hinv.inv75.pref_edge_disjoint, hinv.inv75.S_eq_union,
        hinv.inv75.isSeparable, hinv.inv75.card_eq, hinv.inv75.uAvoiding, hinv.inv75.vertexDisjoint⟩,
      hinv.matchesUEdges, hinv.nonTrivial,
      hinv.centers_disjoint_prefs, fun F hF => by dsimp only [st_inc]; have := hinv.pref_le_L F hF; omega⟩
  have hrnd_inc : RoundInv st_inc st_inc.ℱ.toList :=
    ⟨by dsimp only [st_inc]; omega,
     fun F hF _ => by dsimp only [st_inc]; rw [h76 F hF]; omega,
     fun F hF hnot => absurd (Finset.mem_toList.mpr hF) hnot⟩
  have h := reduceRoundList_steps_le hsimp st_inc.ℱ.toList (Finset.nodup_toList _) hinv_inc hrnd_inc
  rw [Finset.length_toList] at h
  exact h

/-- `removedAt` accounting across `reduceLoop`: every fan removed during `reduceLoop` has
`st_end.removedAt F = some r` with `st.L + 1 ≤ r ≤ st_end.L`, and `removedAt` is unchanged
outside `st.ℱ \ st_end.ℱ`. -/
theorem reduceLoop_removedAt [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α lam0 : ℕ} (fuel : ℕ) :
    ∀ {st : ReduceState V E},
      ReduceInv G κ α st →
      Invariant7_6 st →
      let st_end := (reduceLoop G κ lam0 st fuel).1
      (∀ F ∈ st.ℱ \ st_end.ℱ, ∃ r, st_end.removedAt F = some r ∧ st.L + 1 ≤ r ∧ r ≤ st_end.L) ∧
      (∀ F ∉ st.ℱ \ st_end.ℱ, st_end.removedAt F = st.removedAt F) := by
  induction fuel with
  | zero =>
    intro st _ _
    dsimp only [reduceLoop]
    exact ⟨fun F hF => by simp at hF, fun _ _ => rfl⟩
  | succ fuel ih =>
    intro st hinv h76
    dsimp only [reduceLoop]
    split_ifs with hstop
    · exact ⟨fun F hF => by simp at hF, fun _ _ => rfl⟩
    · have h1 := reduceRound_inv hsimp hinv h76
      have h2 := reduceLoop_inv hsimp (lam0 := lam0) fuel h1.1 h1.2.1
      have hrem2 := ih h1.1 h1.2.1
      set st₁ := (reduceRound G κ st).1
      set st_end := (reduceLoop G κ lam0 st₁ fuel).1
      refine ⟨?_, ?_⟩
      · intro F hF
        rw [Finset.mem_sdiff] at hF
        by_cases hmem1 : F ∈ st₁.ℱ
        · obtain ⟨r, hr_eq, hr_lo, hr_hi⟩ := hrem2.1 F (Finset.mem_sdiff.mpr ⟨hmem1, hF.2⟩)
          exact ⟨r, hr_eq, by omega, hr_hi⟩
        · have hnot2 : F ∉ st₁.ℱ \ st_end.ℱ := fun hm => hmem1 (Finset.mem_sdiff.mp hm).1
          rw [hrem2.2 F hnot2, h1.2.2.2.2.1 F (Finset.mem_sdiff.mpr ⟨hF.1, hmem1⟩)]
          exact ⟨st.L + 1, rfl, le_rfl, by omega⟩
      · intro F hF
        have hnot2 : F ∉ st₁.ℱ \ st_end.ℱ := fun hm =>
          hF (Finset.mem_sdiff.mpr ⟨h1.2.2.2.1 (Finset.mem_sdiff.mp hm).1,
            (Finset.mem_sdiff.mp hm).2⟩)
        have hnot1 : F ∉ st.ℱ \ st₁.ℱ := fun hm =>
          hF (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1,
            fun hmem => (Finset.mem_sdiff.mp hm).2 (h2.2.2.1 hmem)⟩)
        rw [hrem2.2 F hnot2, h1.2.2.2.2.2 F hnot1]

/-- Inductive step bound for `reduceLoop` tracking both removed fans (via `removedAt`) and
surviving fans. -/
theorem reduceLoop_steps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α lam0 : ℕ} (fuel : ℕ) :
    ∀ {st : ReduceState V E},
      ReduceInv G κ α st →
      Invariant7_6 st →
      let res := reduceLoop G κ lam0 st fuel
      let st_end := res.1
      res.2 ≤
        (4 * G.maxDeg + 16) * (st.ℱ \ st_end.ℱ).card +
        4 * (∑ F ∈ st.ℱ \ st_end.ℱ, (st_end.removedAt F).getD 0) +
        4 * (∑ F ∈ st.ℱ \ st_end.ℱ, ((st_end.removedAt F).getD 0 - st.L)) +
        4 * st_end.ℱ.card * (st_end.L - st.L) := by
  induction fuel with
  | zero =>
    intro st _ _
    simp [reduceLoop]
  | succ fuel ih =>
    intro st hinv h76
    dsimp only [reduceLoop]
    split_ifs with hstop
    · simp
    · have h1 := reduceRound_inv hsimp hinv h76
      have hs1 := reduceRound_steps_le hsimp hinv h76
      have h2 := reduceLoop_inv hsimp (lam0 := lam0) fuel h1.1 h1.2.1
      have hrem2 := reduceLoop_removedAt hsimp (lam0 := lam0) fuel h1.1 h1.2.1
      have hs2 := ih h1.1 h1.2.1
      set st₁ := (reduceRound G κ st).1
      set st_end := (reduceLoop G κ lam0 st₁ fuel).1
      have hsub1 : st₁.ℱ ⊆ st.ℱ := h1.2.2.2.1
      have hsub2 : st_end.ℱ ⊆ st₁.ℱ := h2.2.2.1
      have hdisj : Disjoint (st.ℱ \ st₁.ℱ) (st₁.ℱ \ st_end.ℱ) := by
        rw [Finset.disjoint_left]; intro F hA hB
        exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
      have hunion : st.ℱ \ st_end.ℱ = (st.ℱ \ st₁.ℱ) ∪ (st₁.ℱ \ st_end.ℱ) := by
        ext F; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hF, hnot⟩
          by_cases h1m : F ∈ st₁.ℱ
          · exact Or.inr ⟨h1m, hnot⟩
          · exact Or.inl ⟨hF, h1m⟩
        · rintro (⟨hF, hnot1⟩ | ⟨hF1, hnot⟩)
          · exact ⟨hF, fun h => hnot1 (hsub2 h)⟩
          · exact ⟨hsub1 hF1, hnot⟩
      have hcard_union : (st.ℱ \ st_end.ℱ).card =
          (st.ℱ \ st₁.ℱ).card + (st₁.ℱ \ st_end.ℱ).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hcard_st : st.ℱ.card =
          (st.ℱ \ st₁.ℱ).card + (st₁.ℱ \ st_end.ℱ).card + st_end.ℱ.card := by
        have hc1 := Finset.card_sdiff_add_card_eq_card hsub1
        have hc2 := Finset.card_sdiff_add_card_eq_card hsub2
        omega
      -- Evaluate `removedAt` on `st.ℱ \ st₁.ℱ` and `st₁.ℱ \ st_end.ℱ`.
      have hrem_on_1 : ∀ F ∈ st.ℱ \ st₁.ℱ, (st_end.removedAt F).getD 0 = st.L + 1 := by
        intro F hF
        have hnot2 : F ∉ st₁.ℱ \ st_end.ℱ := fun hm =>
          (Finset.mem_sdiff.mp hF).2 (Finset.mem_sdiff.mp hm).1
        rw [hrem2.2 F hnot2, h1.2.2.2.2.1 F hF]; rfl
      have hsum1_L : ∑ F ∈ st.ℱ \ st₁.ℱ, (st_end.removedAt F).getD 0 =
          (st.ℱ \ st₁.ℱ).card * (st.L + 1) := by
        rw [Finset.sum_congr rfl (fun F hF => hrem_on_1 F hF), Finset.sum_const, smul_eq_mul]
      have hsum1_diff : ∑ F ∈ st.ℱ \ st₁.ℱ, ((st_end.removedAt F).getD 0 - st.L) =
          (st.ℱ \ st₁.ℱ).card := by
        have h1eq : ∀ F ∈ st.ℱ \ st₁.ℱ, (st_end.removedAt F).getD 0 - st.L = 1 := fun F hF => by
          rw [hrem_on_1 F hF]; omega
        rw [Finset.sum_congr rfl h1eq, Finset.sum_const, smul_eq_mul, mul_one]
      have hsum2_diff : ∑ F ∈ st₁.ℱ \ st_end.ℱ, ((st_end.removedAt F).getD 0 - st.L) =
          (∑ F ∈ st₁.ℱ \ st_end.ℱ, ((st_end.removedAt F).getD 0 - st₁.L)) +
            (st₁.ℱ \ st_end.ℱ).card := by
        have hpt : ∀ F ∈ st₁.ℱ \ st_end.ℱ,
            (st_end.removedAt F).getD 0 - st.L =
              ((st_end.removedAt F).getD 0 - st₁.L) + 1 := by
          intro F hF
          obtain ⟨r, hr_eq, hr_lo, _⟩ := hrem2.1 F hF
          rw [hr_eq]; dsimp only [Option.getD]; have := h1.2.2.1; omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
          smul_eq_mul, mul_one]
      have hsum_L_union : ∑ F ∈ st.ℱ \ st_end.ℱ, (st_end.removedAt F).getD 0 =
          (st.ℱ \ st₁.ℱ).card * (st.L + 1) +
            ∑ F ∈ st₁.ℱ \ st_end.ℱ, (st_end.removedAt F).getD 0 := by
        rw [hunion, Finset.sum_union hdisj, hsum1_L]
      have hsum_diff_union : ∑ F ∈ st.ℱ \ st_end.ℱ, ((st_end.removedAt F).getD 0 - st.L) =
          (st.ℱ \ st₁.ℱ).card +
            (∑ F ∈ st₁.ℱ \ st_end.ℱ, ((st_end.removedAt F).getD 0 - st₁.L)) +
            (st₁.ℱ \ st_end.ℱ).card := by
        rw [hunion, Finset.sum_union hdisj, hsum1_diff, hsum2_diff]; omega
      have hsurv : 4 * st_end.ℱ.card + 4 * st_end.ℱ.card * (st_end.L - st₁.L) =
          4 * st_end.ℱ.card * (st_end.L - st.L) := by
        have hL_rel : st_end.L - st.L = (st_end.L - st₁.L) + 1 := by
          have := h1.2.2.1; have := h2.2.2.2.1; omega
        rw [hL_rel, Nat.mul_succ, Nat.add_comm]
      have hs1_expand : (4 * G.maxDeg + 4 * (st.L + 1) + 16) * (st.ℱ \ st₁.ℱ).card =
          (4 * G.maxDeg + 16) * (st.ℱ \ st₁.ℱ).card + 4 * ((st.ℱ \ st₁.ℱ).card * (st.L + 1)) := by
        ring
      have hcard_mul : (4 * G.maxDeg + 16) * (st.ℱ \ st_end.ℱ).card =
          (4 * G.maxDeg + 16) * (st.ℱ \ st₁.ℱ).card +
            (4 * G.maxDeg + 16) * (st₁.ℱ \ st_end.ℱ).card := by
        rw [hcard_union, Nat.mul_add]
      have hs1' : (reduceRound G κ st).2 ≤
          4 * st.ℱ.card + (4 * G.maxDeg + 4 * (st.L + 1) + 16) * (st.ℱ \ st₁.ℱ).card := hs1
      have hs2' : (reduceLoop G κ lam0 st₁ fuel).2 ≤
          (4 * G.maxDeg + 16) * (st₁.ℱ \ st_end.ℱ).card +
          4 * (∑ F ∈ st₁.ℱ \ st_end.ℱ, (st_end.removedAt F).getD 0) +
          4 * (∑ F ∈ st₁.ℱ \ st_end.ℱ, ((st_end.removedAt F).getD 0 - st₁.L)) +
          4 * st_end.ℱ.card * (st_end.L - st₁.L) := hs2
      dsimp only
      rw [hcard_mul, hsum_L_union, hsum_diff_union]
      omega

/-- **Claim 7.11** (`claim:UPtime bound`, Section 7.2, `build-ufans.tex:273–283`):
total time spent handling calls to `Update-Path` in `Reduce-U-Edges`.

Departure from the paper: Claim 7.11 in `build-ufans.tex:273–283` bounds total `Update-Path`
time by `O(Δ λ_α) + O(1) · ∑_{F ∈ ℱ*} L_F`, omitting the `O(L_end)` cost spent on each surviving
fan `F ∈ ℱ \ ℱ*` (a counterexample has `k` fans surviving `L_max ≫ k` rounds while `ℱ*` has
`∑_{F ∈ ℱ*} L_F = O(k)`). Including the surviving fans gives
`res.updateSteps ≤ (4 · Δ + 16) · |ℱ*| + 8 · ∑_{F ∈ ℱ*} L_F + 4 · |ℱ_rem| · L_end`,
and hence `res.updateSteps ≤ (4 · Δ + 16) · λ_α + 8 · λ_α · L_end`, from which Lemma 7.13
still follows verbatim. See `corrections/paper.md`, "Claim 7.11". -/
theorem claim_7_11 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let res := reduceUEdges G κ χ U ℱ
    let st₁ := (activateTrivialFans G κ (initReduceState χ U ℱ)).1
    let ℱ_star := st₁.ℱ \ res.state.ℱ
    res.updateSteps ≤
      (4 * G.maxDeg + 16) * ℱ_star.card +
      8 * (∑ F ∈ ℱ_star, (res.state.removedAt F).getD 0) +
      4 * res.state.ℱ.card * res.state.L ∧
    res.updateSteps ≤ (4 * G.maxDeg + 16) * ℱ.card + 8 * (ℱ.card * res.state.L) := by
  dsimp only [reduceUEdges]
  have h1 := activateTrivialFans_inv hinp
  set st₁ := (activateTrivialFans G κ (initReduceState χ U ℱ)).1
  have hL0 : st₁.L = 0 := h1.2.2.1
  have hs := reduceLoop_steps_le hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1
  have hrem := reduceLoop_removedAt hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1
  have hinv_end := reduceLoop_inv hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1
  set res_loop := reduceLoop G κ ℱ.card st₁ (G.edges.card + 1)
  have hbound1 : res_loop.2 ≤
      (4 * G.maxDeg + 16) * (st₁.ℱ \ res_loop.1.ℱ).card +
      8 * (∑ F ∈ st₁.ℱ \ res_loop.1.ℱ, (res_loop.1.removedAt F).getD 0) +
      4 * res_loop.1.ℱ.card * res_loop.1.L := by
    rw [hL0] at hs
    simp only [Nat.sub_zero] at hs
    omega
  refine ⟨hbound1, ?_⟩
  have hsum_le : ∑ F ∈ st₁.ℱ \ res_loop.1.ℱ, (res_loop.1.removedAt F).getD 0 ≤
      (st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L := by
    calc ∑ F ∈ st₁.ℱ \ res_loop.1.ℱ, (res_loop.1.removedAt F).getD 0
        ≤ ∑ _F ∈ st₁.ℱ \ res_loop.1.ℱ, res_loop.1.L := by
          refine Finset.sum_le_sum fun F hF => ?_
          obtain ⟨r, hr_eq, _, hr_hi⟩ := hrem.1 F hF
          rw [hr_eq]; exact hr_hi
      _ = (st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcard_le1 : (st₁.ℱ \ res_loop.1.ℱ).card + res_loop.1.ℱ.card = st₁.ℱ.card :=
    Finset.card_sdiff_add_card_eq_card hinv_end.2.2.1
  have hcard_st1 : st₁.ℱ.card ≤ ℱ.card := Finset.card_le_card h1.2.2.2
  have hmul1 : (4 * G.maxDeg + 16) * (st₁.ℱ \ res_loop.1.ℱ).card ≤
      (4 * G.maxDeg + 16) * ℱ.card :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul2 : 8 * ((st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L) +
      4 * res_loop.1.ℱ.card * res_loop.1.L ≤ 8 * (ℱ.card * res_loop.1.L) := by
    have hstep : 8 * ((st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L) +
        4 * res_loop.1.ℱ.card * res_loop.1.L ≤
        8 * (((st₁.ℱ \ res_loop.1.ℱ).card + res_loop.1.ℱ.card) * res_loop.1.L) := by
      have h4le8 : 4 * (res_loop.1.ℱ.card * res_loop.1.L) ≤
          8 * (res_loop.1.ℱ.card * res_loop.1.L) := Nat.mul_le_mul_right _ (by omega)
      calc 8 * ((st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L) +
            4 * res_loop.1.ℱ.card * res_loop.1.L
          = 8 * ((st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L) +
              4 * (res_loop.1.ℱ.card * res_loop.1.L) := by rw [Nat.mul_assoc]
        _ ≤ 8 * ((st₁.ℱ \ res_loop.1.ℱ).card * res_loop.1.L) +
              8 * (res_loop.1.ℱ.card * res_loop.1.L) := Nat.add_le_add_left h4le8 _
        _ = 8 * (((st₁.ℱ \ res_loop.1.ℱ).card + res_loop.1.ℱ.card) * res_loop.1.L) := by ring
    exact le_trans hstep (Nat.mul_le_mul_left 8
      (Nat.mul_le_mul_right _ (by omega)))
  omega

/-! ### Claim 7.12: path packing bound -/

/-- If `reduceLoop` runs at least one round (`st.L < st_end.L`), there exists a state `st_pre` at
the start of the final round satisfying `ReduceInv`, `Invariant7_6`, `st_pre.L + 1 = st_end.L`,
`lam0 / 2 < st_pre.ℱ.card`, and `ReduceDelta G α st st_pre`. -/
theorem reduceLoop_last_round [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α lam0 : ℕ} (fuel : ℕ) :
    ∀ {st : ReduceState V E},
      ReduceInv G κ α st →
      Invariant7_6 st →
      st.L < (reduceLoop G κ lam0 st fuel).1.L →
      ∃ st_pre : ReduceState V E,
        ReduceInv G κ α st_pre ∧
        Invariant7_6 st_pre ∧
        st_pre.L + 1 = (reduceLoop G κ lam0 st fuel).1.L ∧
        lam0 / 2 < st_pre.ℱ.card ∧
        ReduceDelta G α st st_pre := by
  induction fuel with
  | zero =>
    intro st _ _ hlt
    simp [reduceLoop] at hlt
  | succ fuel ih =>
    intro st hinv h76 hlt
    dsimp only [reduceLoop] at hlt ⊢
    split_ifs at hlt ⊢ with hstop
    · dsimp only at hlt; omega
    · have h1 := reduceRound_inv hsimp hinv h76
      have h2 := reduceLoop_inv hsimp (lam0 := lam0) fuel h1.1 h1.2.1
      set st₁ := (reduceRound G κ st).1
      by_cases heq : st₁.L = (reduceLoop G κ lam0 st₁ fuel).1.L
      · refine ⟨st, hinv, h76, ?_, by omega, ReduceDelta.refl G α st⟩
        dsimp only
        rw [← heq, h1.2.2.1]
      · have hlt' : st₁.L < (reduceLoop G κ lam0 st₁ fuel).1.L := by
          have := h2.2.2.2.1; omega
        obtain ⟨st_pre, hinv_p, h76_p, hL_p, hcard_p, hd_p⟩ := ih h1.1 h1.2.1 hlt'
        exact ⟨st_pre, hinv_p, h76_p, hL_p, hcard_p,
          (reduceRound_delta hsimp hinv h76).trans hd_p⟩

/-- Edge-disjoint `{α, ·}`-alternating prefixes of length `L` pack at least `|ℱ| · (L / 2)`
`α`-colored edges in `G`. -/
theorem path_packing_alpha_edges [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st) (h76 : Invariant7_6 st) :
    st.ℱ.card * (st.L / 2) ≤ EdgeGraph.colorCount G st.χ α := by
  let A : VizingFan V E → Finset E := fun F =>
    (st.pref F).toFinset.filter (fun e => e ∈ G.edges ∧ st.χ e = some α)
  have hA_sub : ∀ F ∈ st.ℱ, A F ⊆ G.edges.filter (fun e => st.χ e = some α) := by
    intro F _ e he
    simp only [A, Finset.mem_filter] at he ⊢
    exact he.2
  have hA_disj : Set.PairwiseDisjoint (st.ℱ : Set (VizingFan V E)) A := by
    intro F₁ h1 F₂ h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact Finset.disjoint_left.mp (hinv.inv75.pref_edge_disjoint F₁ h1 F₂ h2 hne)
      (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1
  have hA_card : ∀ F ∈ st.ℱ, st.L / 2 ≤ (A F).card := by
    intro F hFmem
    have hF := (hinv.inv75.uAvoiding F hFmem).1
    have hF_nt := hinv.nonTrivial F hFmem
    obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
    have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
    obtain ⟨hP_spec, hP_ne, _⟩ := EdgeGraph.vizingPath_spec hinv.isPartial hF hF_nt
    have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
    have hPF_le := (hinv.inv75.pref_is_prefix F hFmem).1
    have hPF_eq := (hinv.inv75.pref_is_prefix F hFmem).2
    have hPF_len : (st.pref F).length = st.L := h76 F hFmem
    have hPF_nodup : (st.pref F).Nodup := by
      rw [hPF_eq]; exact hP_spec.1.1.nodup.sublist (List.take_sublist _ _)
    let f : Fin (st.L / 2) → E := fun i =>
      (st.pref F)[2 * i.val + 1]'(by omega)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hfin := (List.nodup_iff_injective_getElem.mp hPF_nodup)
        (a₁ := ⟨2 * i.val + 1, by omega⟩) (a₂ := ⟨2 * j.val + 1, by omega⟩) hij
      have hval : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val hfin
      exact Fin.ext (by omega)
    have hf_mem : ∀ i : Fin (st.L / 2), f i ∈ A F := by
      intro i
      simp only [A, Finset.mem_filter, List.mem_toFinset]
      have hi_lt_PF : 2 * i.val + 1 < (st.pref F).length := by omega
      have hi_lt_P : 2 * i.val + 1 < (G.vizingPath κ st.χ F).length := by omega
      have hget : f i = (G.vizingPath κ st.χ F)[2 * i.val + 1]'hi_lt_P :=
        (List.getElem_of_eq hPF_eq hi_lt_PF).trans List.getElem_take
      refine ⟨List.getElem_mem hi_lt_PF, ?_, ?_⟩
      · rw [hget]; exact hP_spec.1.1.edges_mem (List.getElem_mem hi_lt_P)
      · rw [hget]
        have hc := hAltP (2 * i.val + 1) hi_lt_P
        have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hc
        exact hc
    calc st.L / 2 = (Finset.univ : Finset (Fin (st.L / 2))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (A F).card := Finset.card_le_card (by
          intro e he; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hf_mem i)
  calc st.ℱ.card * (st.L / 2)
      = ∑ _F ∈ st.ℱ, (st.L / 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ F ∈ st.ℱ, (A F).card := Finset.sum_le_sum hA_card
    _ = (st.ℱ.biUnion A).card := (Finset.card_biUnion hA_disj).symm
    _ ≤ (G.edges.filter (fun e => st.χ e = some α)).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr hA_sub)

/-- **Claim 7.12** (`claim:path packing`, Section 7.2, `build-ufans.tex:288–297`):
packing bound on the final round number `L_end` (and hence every removal round `L_F`).

Claim 7.12 (`build-ufans.tex:288–297`) writes `L_F ≤ O(m_α / λ_α)`, which fails when `m_α = 0`
(or `m_α ≪ λ_α`) and `L_F ≥ 1`; its proof also uses `⌊k / 2⌋ ≥ k / 3` at `k = 1` and bounds `L_max`
(the round before the final increment) rather than `L_end = L_max + 1`. We prove
`λ_α · L_end ≤ 6 · m_α + 7 · λ_α`, that is `L_F ≤ L_end = O(m_α / λ_α + 1)` when `λ_α > 0`, which
is what Lemma 7.13 needs (`λ_α ≥ 1` gives `Δ ≥ 1`). See `corrections/paper.md`, "Claim 7.12". -/
theorem claim_7_12 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let res := reduceUEdges G κ χ U ℱ
    ℱ.card * res.state.L ≤ 6 * EdgeGraph.colorCount G χ α + 7 * ℱ.card ∧
    (0 < ℱ.card → res.state.L ≤ 6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) ∧
    (∀ F ∈ ℱ \ res.state.ℱ, 0 < ℱ.card →
      (res.state.removedAt F).getD 0 ≤ 6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) := by
  dsimp only [reduceUEdges]
  have h1 := activateTrivialFans_inv hinp
  have hd1 := activateTrivialFansList_delta (st := initReduceState χ U ℱ)
    (initReduceState χ U ℱ).ℱ.toList hinp
  set st₁ := (activateTrivialFans G κ (initReduceState χ U ℱ)).1
  set st_end := (reduceLoop G κ ℱ.card st₁ (G.edges.card + 1)).1
  have hL_bound : ℱ.card * st_end.L ≤ 6 * EdgeGraph.colorCount G χ α + 7 * ℱ.card := by
    by_cases hle2 : st_end.L ≤ 2
    · calc ℱ.card * st_end.L ≤ ℱ.card * 2 := Nat.mul_le_mul_left _ hle2
        _ ≤ 6 * EdgeGraph.colorCount G χ α + 7 * ℱ.card := by omega
    · have hlt0 : st₁.L < st_end.L := by have := h1.2.2.1; omega
      obtain ⟨st_pre, hinv_p, h76_p, hL_p, hcard_p, hd_p⟩ :=
        reduceLoop_last_round hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1 hlt0
      have hL_p' : st_pre.L + 1 = st_end.L := hL_p
      have hLmax_ge2 : 2 ≤ st_pre.L := by omega
      have hpack := path_packing_alpha_edges hinv_p h76_p
      have hd_tot := hd1.trans hd_p
      have hα_le : EdgeGraph.colorCount G st_pre.χ α ≤ EdgeGraph.colorCount G χ α + ℱ.card := by
        have := hd_tot.alpha_plus_fans_le
        dsimp only [initReduceState] at this
        omega
      have h2card : ℱ.card ≤ 2 * st_pre.ℱ.card := by omega
      have h3half : st_pre.L ≤ 3 * (st_pre.L / 2) := by omega
      have hmul : ℱ.card * st_pre.L ≤ 6 * EdgeGraph.colorCount G χ α + 6 * ℱ.card := by
        calc ℱ.card * st_pre.L
            ≤ (2 * st_pre.ℱ.card) * (3 * (st_pre.L / 2)) := Nat.mul_le_mul h2card h3half
          _ = 6 * (st_pre.ℱ.card * (st_pre.L / 2)) := by ring
          _ ≤ 6 * EdgeGraph.colorCount G st_pre.χ α := Nat.mul_le_mul_left 6 hpack
          _ ≤ 6 * (EdgeGraph.colorCount G χ α + ℱ.card) := Nat.mul_le_mul_left 6 hα_le
          _ = 6 * EdgeGraph.colorCount G χ α + 6 * ℱ.card := by ring
      have : ℱ.card * st_end.L = ℱ.card * st_pre.L + ℱ.card := by
        rw [← hL_p, Nat.mul_succ]
      omega
  have hdiv : 0 < ℱ.card → st_end.L ≤ 6 * EdgeGraph.colorCount G χ α / ℱ.card + 7 := by
    intro hpos
    have hq : ℱ.card * st_end.L ≤ ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) +
        6 * EdgeGraph.colorCount G χ α % ℱ.card := by
      have hmod := Nat.div_add_mod (6 * EdgeGraph.colorCount G χ α) ℱ.card
      have : ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) + 6 * EdgeGraph.colorCount G χ α % ℱ.card =
          6 * EdgeGraph.colorCount G χ α + 7 * ℱ.card := by
        calc ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) + 6 * EdgeGraph.colorCount G χ α % ℱ.card
            = (ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card) + 6 * EdgeGraph.colorCount G χ α % ℱ.card) +
                7 * ℱ.card := by ring
          _ = 6 * EdgeGraph.colorCount G χ α + 7 * ℱ.card := by rw [hmod]
      omega
    have hmod_lt : 6 * EdgeGraph.colorCount G χ α % ℱ.card < ℱ.card := Nat.mod_lt _ hpos
    by_contra hgt
    have hge : 6 * EdgeGraph.colorCount G χ α / ℱ.card + 8 ≤ st_end.L := by omega
    have : ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) + ℱ.card ≤ ℱ.card * st_end.L := by
      calc ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card + 7) + ℱ.card
          = ℱ.card * (6 * EdgeGraph.colorCount G χ α / ℱ.card + 8) := by ring
        _ ≤ ℱ.card * st_end.L := Nat.mul_le_mul_left _ hge
    omega
  refine ⟨hL_bound, hdiv, fun F hF hpos => ?_⟩
  have hrem := reduceLoop_removedAt hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1
  have hrem_triv : ∀ F' ∈ ℱ \ st₁.ℱ, st₁.removedAt F' = some 0 := by
    -- Any fan removed during `activateTrivialFans` has `removedAt = some 0`.
    have htriv_rem : ∀ (l : List (VizingFan V E)) (st : ReduceState V E),
        st.L = 0 →
        ∀ F' ∈ st.ℱ \ (activateTrivialFansList G κ st l).1.ℱ,
          (activateTrivialFansList G κ st l).1.removedAt F' = some 0 := by
      intro l
      induction l with
      | nil => intro st _ F' hF'; simp [activateTrivialFansList] at hF'
      | cons G₁ tl ih =>
        intro st hL0 F' hF'
        dsimp only [activateTrivialFansList] at hF' ⊢
        split_ifs at hF' ⊢ with hcond
        · set st_a := (activateTrivialFan G κ st G₁).1
          by_cases hmem_a : F' ∈ st_a.ℱ
          · exact ih st_a hL0 F' (Finset.mem_sdiff.mpr ⟨hmem_a, (Finset.mem_sdiff.mp hF').2⟩)
          · have hnot_sdiff : F' ∉ st_a.ℱ \ (activateTrivialFansList G κ st_a tl).1.ℱ :=
              fun hm => hmem_a (Finset.mem_sdiff.mp hm).1
            have heq_G₁ : F' = G₁ := by
              by_contra hne
              exact hmem_a (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hF').1⟩)
            -- `activateTrivialFansList` only overwrites `removedAt` on fans in `st_a.ℱ`.
            have hkeep : ∀ (l' : List (VizingFan V E)) (s : ReduceState V E),
                F' ∉ s.ℱ → (activateTrivialFansList G κ s l').1.removedAt F' = s.removedAt F' := by
              intro l'; induction l' with
              | nil => intro s _; rfl
              | cons G₂ tl' ih' =>
                intro s hns
                dsimp only [activateTrivialFansList]
                split_ifs with hc
                · have hne2 : F' ≠ G₂ := fun h => hns (h ▸ hc.1)
                  rw [ih' (activateTrivialFan G κ s G₂).1 (fun hm => hns (Finset.mem_of_mem_erase hm))]
                  simp [activateTrivialFan, Function.update_of_ne hne2]
                · exact ih' s hns
            rw [hkeep tl st_a hmem_a]
            subst heq_G₁; simp [st_a, activateTrivialFan, hL0]
        · exact ih st hL0 F' hF'
    exact htriv_rem (initReduceState χ U ℱ).ℱ.toList (initReduceState χ U ℱ) rfl
  rw [Finset.mem_sdiff] at hF
  by_cases hmem1 : F ∈ st₁.ℱ
  · obtain ⟨r, hr_eq, _, hr_hi⟩ := hrem.1 F (Finset.mem_sdiff.mpr ⟨hmem1, hF.2⟩)
    rw [hr_eq]; exact le_trans hr_hi (hdiv hpos)
  · have hnot2 : F ∉ st₁.ℱ \ st_end.ℱ := fun hm => hmem1 (Finset.mem_sdiff.mp hm).1
    rw [hrem.2 F hnot2, hrem_triv F (Finset.mem_sdiff.mpr ⟨hF.1, hmem1⟩)]
    simp

/-! ### Final cleanup cost and Lemma 7.13: total running time and end condition -/

/-- Final cleanup of `S` and vertex owners of surviving fans in `reduceUEdges` takes at most
`(Δ + 1) · |ℱ| + |ℱ| · L_end` steps. -/
theorem reduceUEdges_cleanupSteps_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let res := reduceUEdges G κ χ U ℱ
    res.cleanupSteps ≤ (G.maxDeg + 1) * ℱ.card + ℱ.card * res.state.L := by
  have h1 := activateTrivialFans_inv hinp
  have hloop := reduceLoop_inv hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1
  set st₁ := (activateTrivialFans G κ (initReduceState χ U ℱ)).1
  set st₂ := (reduceLoop G κ ℱ.card st₁ (G.edges.card + 1)).1
  have hcard_le : st₂.ℱ.card ≤ ℱ.card :=
    Finset.card_le_card (Finset.Subset.trans hloop.2.2.1 h1.2.2.2)
  have hS_le : st₂.S.card ≤ ℱ.card * st₂.L := by
    calc st₂.S.card
        = (st₂.ℱ.biUnion fun F => (st₂.pref F).toFinset).card := by rw [hloop.1.inv75.S_eq_union]
      _ ≤ ∑ F ∈ st₂.ℱ, (st₂.pref F).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ F ∈ st₂.ℱ, (st₂.pref F).length := Finset.sum_le_sum fun F _ => List.toFinset_card_le _
      _ = ∑ _F ∈ st₂.ℱ, st₂.L := Finset.sum_congr rfl fun F hF => hloop.2.1 F hF
      _ = st₂.ℱ.card * st₂.L := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ℱ.card * st₂.L := Nat.mul_le_mul_right _ hcard_le
  have howners_le : ∑ F ∈ st₂.ℱ, (F.leaves.length + 1) ≤ (G.maxDeg + 1) * ℱ.card := by
    calc ∑ F ∈ st₂.ℱ, (F.leaves.length + 1)
        ≤ ∑ _F ∈ st₂.ℱ, (G.maxDeg + 1) := by
          refine Finset.sum_le_sum fun F hF => ?_
          have := (hloop.1.inv75.uAvoiding F hF).1.length_le_maxDeg
          omega
      _ = st₂.ℱ.card * (G.maxDeg + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (G.maxDeg + 1) * st₂.ℱ.card := Nat.mul_comm _ _
      _ ≤ (G.maxDeg + 1) * ℱ.card := Nat.mul_le_mul_left _ hcard_le
  show st₂.S.card + ∑ F ∈ st₂.ℱ, (F.leaves.length + 1) ≤ (G.maxDeg + 1) * ℱ.card + ℱ.card * st₂.L
  omega

/-- **Lemma 7.13** (`lem:new running time reduce`, Section 7.2, `build-ufans.tex:299–308`):
`Reduce-U-Edges` runs in `O(m_α + Δ λ_α)` steps (explicitly, at most
`93 · (m_α + Δ · λ_α)` steps) and terminates with `|E_α(U')| ≤ λ_α / 2`. -/
theorem lemma_7_13 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let res := reduceUEdges G κ χ U ℱ
    res.steps ≤ 93 * (EdgeGraph.colorCount G χ α + G.maxDeg * (EdgeGraph.uEdgesOfColor U α).card) ∧
    (EdgeGraph.uEdgesOfColor res.state.U α).card ≤ (EdgeGraph.uEdgesOfColor U α).card / 2 := by
  have htriv := activateTrivialFans_steps_le hinp
  have h711 := (claim_7_11 hsimp hinp).2
  have hclean := reduceUEdges_cleanupSteps_le hsimp hinp
  have h712 := (claim_7_12 hsimp hinp).1
  have hend := (reduceUEdges_end_cond hsimp hinp).2
  have hcard_eq : ℱ.card = (EdgeGraph.uEdgesOfColor U α).card :=
    hinp.matchesUEdges.card_eq hinp.vertexDisjoint
  refine ⟨?_, hend⟩
  have htot : (reduceUEdges G κ χ U ℱ).steps ≤
      54 * EdgeGraph.colorCount G χ α + (7 * G.maxDeg + 86) * ℱ.card := by
    have htriv' : (reduceUEdges G κ χ U ℱ).trivialSteps ≤ (2 * G.maxDeg + 6) * ℱ.card := htriv
    have hupd' : (reduceUEdges G κ χ U ℱ).updateSteps ≤
        (4 * G.maxDeg + 16) * ℱ.card + 8 * (ℱ.card * (reduceUEdges G κ χ U ℱ).state.L) := h711
    have hclean' : (reduceUEdges G κ χ U ℱ).cleanupSteps ≤
        (G.maxDeg + 1) * ℱ.card + ℱ.card * (reduceUEdges G κ χ U ℱ).state.L := hclean
    have hsteps_eq : (reduceUEdges G κ χ U ℱ).steps =
        (reduceUEdges G κ χ U ℱ).trivialSteps + (reduceUEdges G κ χ U ℱ).updateSteps +
        (reduceUEdges G κ χ U ℱ).cleanupSteps := rfl
    have hmul : (2 * G.maxDeg + 6) * ℱ.card + (4 * G.maxDeg + 16) * ℱ.card +
        (G.maxDeg + 1) * ℱ.card + 63 * ℱ.card =
        (7 * G.maxDeg + 86) * ℱ.card := by ring
    omega
  rw [← hcard_eq]
  by_cases h0 : ℱ.card = 0
  · rw [h0] at htot ⊢; simp at htot ⊢; omega
  · have hpos : 0 < ℱ.card := Nat.pos_of_ne_zero h0
    obtain ⟨F, hFmem⟩ := Finset.card_pos.mp hpos
    have hF := (hinp.uAvoiding F hFmem).1
    have hΔpos : 1 ≤ G.maxDeg :=
      le_trans (List.length_pos_iff.mpr hF.nonempty) hF.length_le_maxDeg
    have h86 : 86 * ℱ.card ≤ 86 * (G.maxDeg * ℱ.card) := by
      have : 1 * ℱ.card ≤ G.maxDeg * ℱ.card := Nat.mul_le_mul_right ℱ.card hΔpos
      omega
    have hexp : (7 * G.maxDeg + 86) * ℱ.card = 7 * (G.maxDeg * ℱ.card) + 86 * ℱ.card := by ring
    omega

/-! ### Non-vacuity of `ReduceInput` -/

/-- `ReduceInput` is satisfiable: on any graph `G`, the empty coloring with `U = ∅` and `ℱ = ∅`
satisfies `ReduceInput`. -/
theorem reduceInput_empty [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ α : ℕ) :
    ReduceInput G κ (fun _ => none) α ∅ ∅ := by
  refine ⟨⟨fun _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h _ => (by cases h)⟩,
    ⟨fun _ h => (by simp at h), fun _ h => (by simp at h), fun _ _ h => (by simp at h)⟩,
    ⟨fun _ h => (by simp at h), fun _ h => (by simp at h),
     ⟨fun _ h => (by simp at h), fun _ h => (by simp [EdgeGraph.uEdgesOfColor] at h)⟩⟩⟩

end Vizing
