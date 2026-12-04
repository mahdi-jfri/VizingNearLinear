module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Vizing.MSVA.StepAnalysis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Compression Counting: Lemmas 6.3, 6.4, 6.5, and Theorem 6.1

This file formalizes the core entropy-compression counting argument of **Section 6 of
[BernshteynD23]** (`arxiv.tex:3057-3226`) in the loopless multigraph form of **[Dhawan24]**
(Appendix A and Section 4.3, with `κ = Δ + μ ≤ 2 Δ`):

* `lemma_6_3` (**Lemma 6.3 of [BernshteynD23]**, multigraph form):
  `|(runningInputsWith G κ φ ℓ t D f u)| ≤ wt Δ ℓ D` for `Δ ≥ 2`, `κ ≤ 2 Δ`, `ℓ ≥ max 3 Δ`.
  Note on [Dhawan24], Appendix A: in a multigraph, picking the edge `End(P_k) ∈ G.incident v_k`
  (and `Start(F_k) ∈ G.incident v'`) in place of a vertex pair preserves the exact same `O(Δ⁴)`
  Claim bound (`≤ 2 Δ⁴` for `κ ≤ 2 Δ`), matching [Dhawan24, Claim 4.8.1] up to a constant factor.
* `lemma_6_4_sq` and `lemma_6_4` (**Lemma 6.4 of [BernshteynD23]**, multigraph form):
  for `D ∈ 𝒟_s^(t)` and `ℓ ≥ 5 Δ³`,
  `wt(D) ≤ (560 Δ¹⁵ ℓ)^{t/2} (140 Δ⁷ ℓ)^{-s/2}`.
* `lemma_6_5` (**Lemma 6.5 of [BernshteynD23]** / `[GKM13, Theorem 1]`):
  `|(recordsWithSum G κ φ ℓ t s)| ≤ 4 ^ t`, proved directly via the binary-string injection
  `encodeRecord` without appealing to Catalan numbers.
* `theorem_6_1_count` and `theorem_6_1` (**Theorem 6.1 of [BernshteynD23]**, multigraph form):
  `|(runningInputs G κ φ ℓ t)| ≤ 4 m (8960 Δ¹⁵ ℓ)^{t/2}` for `ℓ ≥ 5 Δ³` and `Δ ≥ 2`.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Arithmetic bounds for Lemma 6.3 constants (`κ ≤ 2 Δ`, `ℓ ≥ Δ ≥ 2`) -/

private theorem vtxHit_arith {κ Δ : ℕ} (hκ : κ ≤ 2 * Δ) (hΔ : 2 ≤ Δ) :
    (Δ ^ 3 + 1) + 2 * (Δ + 1) * κ ^ 2 * Δ ^ 2 ≤ 13 * Δ ^ 5 := by
  have hκ2 : κ ^ 2 ≤ 4 * Δ ^ 2 := by
    calc κ ^ 2 = κ * κ := sq κ
      _ ≤ (2 * Δ) * (2 * Δ) := Nat.mul_le_mul hκ hκ
      _ = 4 * Δ ^ 2 := by ring
  have hterm : 2 * (Δ + 1) * κ ^ 2 * Δ ^ 2 ≤ 2 * (Δ + 1) * (4 * Δ ^ 2) * Δ ^ 2 := by
    have h1 := Nat.mul_le_mul_left (2 * (Δ + 1)) hκ2
    exact Nat.mul_le_mul_right (Δ ^ 2) h1
  have h2 : Δ ^ 3 + 1 ≤ Δ ^ 4 := by
    have h8 : Δ ^ 3 * 2 ≤ Δ ^ 3 * Δ := Nat.mul_le_mul_left (Δ ^ 3) hΔ
    have hpos : 1 ≤ Δ ^ 3 := Nat.one_le_pow 3 Δ (by omega)
    have hpow : Δ ^ 4 = Δ ^ 3 * Δ := by ring
    omega
  have h3 : 9 * Δ ^ 4 ≤ 5 * Δ ^ 5 := by
    have hmul : Δ ^ 4 * 2 ≤ Δ ^ 4 * Δ := Nat.mul_le_mul_left (Δ ^ 4) hΔ
    have hpow : Δ ^ 5 = Δ ^ 4 * Δ := by ring
    omega
  have hexp : 2 * (Δ + 1) * (4 * Δ ^ 2) * Δ ^ 2 = 8 * Δ ^ 5 + 8 * Δ ^ 4 := by ring
  omega

private theorem edgeHit_arith {κ Δ ℓ : ℕ} (hκ : κ ≤ 2 * Δ) (hΔ : 2 ≤ Δ) (hℓ : Δ ≤ ℓ) :
    13 * Δ ^ 5 + (2 * ℓ * Δ ^ 2 * κ ^ 2 + 4 * ℓ * Δ ^ 3 * κ ^ 4) ≤ 70 * ℓ * Δ ^ 7 := by
  have hκ2 : κ ^ 2 ≤ 4 * Δ ^ 2 := by
    calc κ ^ 2 = κ * κ := sq κ
      _ ≤ (2 * Δ) * (2 * Δ) := Nat.mul_le_mul hκ hκ
      _ = 4 * Δ ^ 2 := by ring
  have hκ4 : κ ^ 4 ≤ 16 * Δ ^ 4 := by
    calc κ ^ 4 = κ ^ 2 * κ ^ 2 := by ring
      _ ≤ (4 * Δ ^ 2) * (4 * Δ ^ 2) := Nat.mul_le_mul hκ2 hκ2
      _ = 16 * Δ ^ 4 := by ring
  have h1 : 2 * ℓ * Δ ^ 2 * κ ^ 2 ≤ 8 * ℓ * Δ ^ 4 := by
    calc 2 * ℓ * Δ ^ 2 * κ ^ 2 ≤ 2 * ℓ * Δ ^ 2 * (4 * Δ ^ 2) := Nat.mul_le_mul_left _ hκ2
      _ = 8 * ℓ * Δ ^ 4 := by ring
  have h2 : 4 * ℓ * Δ ^ 3 * κ ^ 4 ≤ 64 * ℓ * Δ ^ 7 := by
    calc 4 * ℓ * Δ ^ 3 * κ ^ 4 ≤ 4 * ℓ * Δ ^ 3 * (16 * Δ ^ 4) := Nat.mul_le_mul_left _ hκ4
      _ = 64 * ℓ * Δ ^ 7 := by ring
  have h3 : 13 * Δ ^ 5 ≤ 13 * ℓ * Δ ^ 4 := by
    calc 13 * Δ ^ 5 = 13 * Δ * Δ ^ 4 := by ring
      _ ≤ 13 * ℓ * Δ ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 13 hℓ)
  have h4 : 21 * ℓ * Δ ^ 4 ≤ 6 * ℓ * Δ ^ 7 := by
    have h8 : 8 ≤ Δ ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ Δ ^ 3 := Nat.pow_le_pow_left hΔ 3
    calc 21 * ℓ * Δ ^ 4 ≤ 48 * ℓ * Δ ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 21 ≤ 48))
      _ = 6 * ℓ * Δ ^ 4 * 8 := by ring
      _ ≤ 6 * ℓ * Δ ^ 4 * Δ ^ 3 := Nat.mul_le_mul_left _ h8
      _ = 6 * ℓ * Δ ^ 7 := by ring
  have h21 : 13 * ℓ * Δ ^ 4 + 8 * ℓ * Δ ^ 4 = 21 * ℓ * Δ ^ 4 := by ring
  have h70 : 6 * ℓ * Δ ^ 7 + 64 * ℓ * Δ ^ 7 = 70 * ℓ * Δ ^ 7 := by ring
  omega

/-! ### Lemma 6.3 (`|ℐ^(t)(D, f, u)| ≤ wt(D)`, multigraph form) -/

/-- **Lemma 6.3 of [BernshteynD23]** (`arxiv.tex:3057-3126`, multigraph form of
[Dhawan24, Appendix A] with `κ ≤ 2 Δ`):
for every record `D`, edge `f`, and vertex `u`, the number of input sequences in `ℐ^(t)` with
record `D` and terminus `(f, u)` is at most `wt Δ ℓ D`, provided `Δ ≥ 2`, `κ ≤ 2 Δ`, `ℓ ≥ 3`,
and `ℓ ≥ Δ`.

In a multigraph, the Claim picks the edges `End(P_k) ∈ G.incident v_k`,
`End(F_k) ∈ G.incident y_k`, and `Start(F_k) ∈ G.incident v'` directly instead of vertex pairs
(as in [Dhawan24, Claim 4.8.1]), preserving the same `O(Δ⁴)` count (`≤ 2 Δ⁴`) with `κ ≤ 2 Δ`
colors. See `corrections/cited.md`, "[Dhawan24], Appendix A, Lemma 6.3 for multigraphs". -/
theorem lemma_6_3 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓΔ : Δ ≤ ℓ) :
    ∀ (t : ℕ) (D : List ℤ) (f : E) (u : V),
      (runningInputsWith G κ φ ℓ t D f u).card ≤ wt Δ ℓ D := by
  intro t
  induction t with
  | zero =>
    intro D f u
    rcases (runningInputsWith G κ φ ℓ 0 D f u).eq_empty_or_nonempty with hemp | ⟨I₀, hI₀⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · -- Any element at `t = 0` has `D = []`, `I.1 = (f, G.otherEnd hu)`, `I.2 = Fin.elim0`.
      have hcard1 : (runningInputsWith G κ φ ℓ 0 D f u).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun I₁ hI₁ I₂ hI₂ => ?_
        simp only [runningInputsWith, Finset.mem_filter] at hI₁ hI₂
        obtain ⟨he₁, hnone₁, hx₁, _, st₁, ds₁, hrun₁⟩ := mem_runningInputs.mp hI₁.1
        obtain ⟨he₂, hnone₂, hx₂, _, st₂, ds₂, hrun₂⟩ := mem_runningInputs.mp hI₂.1
        have hnil₁ : List.ofFn I₁.2 = [] := rfl
        have hnil₂ : List.ofFn I₂.2 = [] := rfl
        rw [hnil₁] at hrun₁; rw [hnil₂] at hrun₂
        simp only [msvaRun, msvaLoop, List.reverse_nil, MSVARunResult.running.injEq] at hrun₁ hrun₂
        obtain ⟨hst₁, _⟩ := hrun₁
        obtain ⟨hst₂, _⟩ := hrun₂
        have ht₁ := hI₁.2.2
        have ht₂ := hI₂.2.2
        rw [terminusOf_eq_of_running (by rw [hnil₁]; simp [msvaRun, msvaLoop] :
          msvaRun G κ φ I₁.1.1 I₁.1.2 hx₁ ℓ (List.ofFn I₁.2) = .running (msvaInit G κ φ I₁.1.1 I₁.1.2 hx₁ ℓ) [])] at ht₁
        rw [terminusOf_eq_of_running (by rw [hnil₂]; simp [msvaRun, msvaLoop] :
          msvaRun G κ φ I₂.1.1 I₂.1.2 hx₂ ℓ (List.ofFn I₂.2) = .running (msvaInit G κ φ I₂.1.1 I₂.1.2 hx₂ ℓ) [])] at ht₂
        rw [terminus_msvaInit hφ hκ hμ he₁ hnone₁ hx₁ (by omega)] at ht₁
        rw [terminus_msvaInit hφ hκ hμ he₂ hnone₂ hx₂ (by omega)] at ht₂
        have hf₁ : I₁.1.1 = f := (Prod.mk.inj ht₁).1
        have hf₂ : I₂.1.1 = f := (Prod.mk.inj ht₂).1
        have hu₁ : G.otherEnd hx₁ = u := (Prod.mk.inj ht₁).2
        have hu₂ : G.otherEnd hx₂ = u := (Prod.mk.inj ht₂).2
        have he_eq : I₁.1.1 = I₂.1.1 := hf₁.trans hf₂.symm
        have hx_eq : I₁.1.2 = I₂.1.2 := by
          have hs₁ : G.ends I₁.1.1 = s(I₁.1.2, u) := by rw [← hu₁]; exact (G.otherEnd_spec hx₁).symm
          have hs₂ : G.ends I₁.1.1 = s(I₂.1.2, u) := by rw [he_eq, ← hu₂]; exact (G.otherEnd_spec hx₂).symm
          have hs := hs₁.symm.trans hs₂
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h, _⟩ | ⟨h1, h2⟩
          · exact h
          · exact h1.trans h2
        have hfn_eq : I₁.2 = I₂.2 := funext fun i => i.elim0
        exact Prod.ext (Prod.ext he_eq hx_eq) hfn_eq
      simp only [runningInputsWith, Finset.mem_filter] at hI₀
      obtain ⟨_, _, hx₀, _, st₀, ds₀, hrun₀⟩ := mem_runningInputs.mp hI₀.1
      have hD_nil : D = [] := by
        have hrec := hI₀.2.1
        rw [recordOf_eq_of_running hrun₀] at hrec
        have hlen := (msvaRun_running_record_props hrun₀).1
        simp only [List.length_ofFn] at hlen
        rw [← hrec]; exact List.eq_nil_of_length_eq_zero hlen
      rw [hD_nil, wt_nil]
      rwa [hD_nil] at hcard1
  | succ t ih =>
    intro D f u
    rcases (runningInputsWith G κ φ ℓ (t + 1) D f u).eq_empty_or_nonempty with hemp | ⟨I₀, hI₀⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · -- Extract `D = D' ++ [d_last]` and `v = otherEnd u f` from the witness `I₀`.
      simp only [runningInputsWith, Finset.mem_filter] at hI₀
      obtain ⟨he₀, hnone₀, hx₀, hls₀, st₀, ds₀, hrun₀⟩ := mem_runningInputs.mp hI₀.1
      have hD_eq : ds₀ = D := (recordOf_eq_of_running hrun₀).symm.trans hI₀.2.1
      have hinv₀_match := lemma_5_6_run hφ hκ hμ he₀ hnone₀ hx₀ hℓ3 (ls := List.ofFn I₀.2) (by
        intro a ha; rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact hls₀ i)
      rw [hrun₀] at hinv₀_match
      have hterm₀ : terminus G st₀ = (f, u) := (terminusOf_eq_of_running hrun₀).symm.trans hI₀.2.2
      obtain ⟨_, _, hf_edge, hu_mem, _⟩ := terminus_eq_of_inv hinv₀_match
      rw [hterm₀] at hf_edge hu_mem
      have hD_len : D.length = t + 1 := by
        rw [← hD_eq, (msvaRun_running_record_props hrun₀).1, List.length_ofFn]
      have hD_ne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
      set D' := D.dropLast
      set d_t := D.getLast hD_ne
      have hD_split : D = D' ++ [d_t] := (List.dropLast_append_getLast hD_ne).symm
      set v := G.otherEnd hu_mem
      -- Define the candidate set `vkSet` for `v_k = stepEndVert G st_prev ℓ_last` depending on `d_t`.
      let vkSet : Finset V :=
        if d_t = 1 then {u}
        else if d_t = 0 then vtxHitCandidates G κ φ v
        else vtxHitCandidates G κ φ v ∪ edgeHitCandidates G κ φ ℓ v
      have hvkSet_card : vkSet.card * (Δ ^ 3 * κ) ≤ val Δ ℓ d_t := by
        dsimp only [vkSet, val]
        split_ifs with h1 h0
        · simp only [Finset.card_singleton, one_mul]
          calc Δ ^ 3 * κ ≤ Δ ^ 3 * (2 * Δ) := Nat.mul_le_mul_left _ hκ_le
            _ = 2 * Δ ^ 4 := by ring
        · have hv := le_trans (card_vtxHitCandidates_le hΔ φ v) (vtxHit_arith hκ_le hΔ2)
          calc (vtxHitCandidates G κ φ v).card * (Δ ^ 3 * κ)
              ≤ (13 * Δ ^ 5) * (Δ ^ 3 * (2 * Δ)) := Nat.mul_le_mul hv (Nat.mul_le_mul_left _ hκ_le)
            _ = 26 * Δ ^ 9 := by ring
        · have hv := le_trans (card_vtxHitCandidates_le hΔ φ v) (vtxHit_arith hκ_le hΔ2)
          have he := card_edgeHitCandidates_le (κ := κ) (ℓ := ℓ) hΔ φ v
          have hun : (vtxHitCandidates G κ φ v ∪ edgeHitCandidates G κ φ ℓ v).card ≤ 70 * ℓ * Δ ^ 7 :=
            le_trans (Finset.card_union_le _ _)
              (le_trans (Nat.add_le_add hv he) (edgeHit_arith hκ_le hΔ2 hℓΔ))
          calc (vtxHitCandidates G κ φ v ∪ edgeHitCandidates G κ φ ℓ v).card * (Δ ^ 3 * κ)
              ≤ (70 * ℓ * Δ ^ 7) * (Δ ^ 3 * (2 * Δ)) :=
                Nat.mul_le_mul hun (Nat.mul_le_mul_left _ hκ_le)
            _ = 140 * ℓ * Δ ^ 11 := by ring
      -- Candidate set of `(f', u', ℓ_last)` triples.
      let prevTriples : Finset (E × V × ℕ) := vkSet.biUnion (claimCandidates G κ φ)
      have hprevTriples_card : prevTriples.card ≤ val Δ ℓ d_t := by
        calc prevTriples.card
            ≤ ∑ _vk ∈ vkSet, (Δ ^ 3 * κ) :=
              le_trans Finset.card_biUnion_le
                (Finset.sum_le_sum fun vk _ => card_claimCandidates_le hΔ φ vk)
          _ = vkSet.card * (Δ ^ 3 * κ) := by simp
          _ ≤ val Δ ℓ d_t := hvkSet_card
      -- Inject `runningInputsWith G κ φ ℓ (t + 1) D f u` into
      -- `prevTriples.sigma (fun q => runningInputsWith G κ φ ℓ t D' q.1 q.2.1)`.
      let target := prevTriples.sigma fun q => runningInputsWith G κ φ ℓ t D' q.1 q.2.1
      let phiMap : ((E × V) × (Fin (t + 1) → ℕ)) → Σ _ : E × V × ℕ, (E × V) × (Fin t → ℕ) :=
        fun I =>
          let I' : (E × V) × (Fin t → ℕ) := (I.1, Fin.init I.2)
          let τ' := terminusOf G κ φ ℓ t I'
          ⟨(τ'.1, τ'.2, I.2 (Fin.last t)), I'⟩
      have hmaps : ∀ I ∈ runningInputsWith G κ φ ℓ (t + 1) D f u, phiMap I ∈ target := by
        intro I hI
        simp only [runningInputsWith, Finset.mem_filter] at hI
        obtain ⟨heI, hnoneI, hxI, hlsI, st_after, ds_after, hrun_after⟩ := mem_runningInputs.mp hI.1
        have hds_eq : ds_after = D := (recordOf_eq_of_running hrun_after).symm.trans hI.2.1
        have hterm_after : terminus G st_after = (f, u) :=
          (terminusOf_eq_of_running hrun_after).symm.trans hI.2.2
        have hofFn_split : List.ofFn I.2 = List.ofFn (Fin.init I.2) ++ [I.2 (Fin.last t)] := by
          rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [hofFn_split, msvaRun_append_singleton_running_iff] at hrun_after
        obtain ⟨st_prev, ds_prev, d_step, hit, hrun_prev, hstep, hds_split⟩ := hrun_after
        have hD'_eq : ds_prev = D' ∧ d_step = d_t := by
          have h1 : ds_prev ++ [d_step] = D' ++ [d_t] := hds_split.symm.trans (hds_eq.trans hD_split)
          exact ⟨List.append_inj_left' h1 rfl, List.singleton_inj.mp (List.append_inj_right' h1 rfl)⟩
        obtain ⟨rfl, rfl⟩ := hD'_eq
        have hls_prev : ∀ i : Fin t, ℓ ≤ Fin.init I.2 i ∧ Fin.init I.2 i < 2 * ℓ :=
          fun i => hlsI (Fin.castSucc i)
        have hinv_prev := lemma_5_6_run hφ hκ hμ heI hnoneI hxI hℓ3 (ls := List.ofFn (Fin.init I.2))
          (by intro a ha; rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact hls_prev i)
        rw [hrun_prev] at hinv_prev
        have hinv_after := lemma_5_6_step hκ hμ hinv_prev hℓ3 (hlsI (Fin.last t)).1
          (hlsI (Fin.last t)).2 hstep
        have hge : ¬ st_prev.candP.length < 2 * ℓ := by
          intro hlt
          unfold msvaStep at hstep
          rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep; simp at hstep
        -- Check `st_after.candPivot = v`!
        have hpiv_after : st_after.candPivot = v := by
          obtain ⟨_, _, _, _, hends_after⟩ := terminus_eq_of_inv hinv_after
          rw [hterm_after] at hends_after
          refine (G.otherEnd_eq_of_ends_eq hu_mem ?_).symm
          rw [hends_after, Sym2.eq_swap]
        -- Apply `step_vk_mem_candidates` and `claim_prev_mem_candidates`!
        have hstep_vk := step_vk_mem_candidates hφ hκ hμ hinv_prev hℓ3 (hlsI (Fin.last t)).1
          (hlsI (Fin.last t)).2 hstep
        have hclaim := claim_prev_mem_candidates hφ hinv_prev hℓ3 (hlsI (Fin.last t)).1
          (hlsI (Fin.last t)).2 hge
        have hvk_in : stepEndVert G st_prev (I.2 (Fin.last t)) ∈ vkSet := by
          have hd_le1 : d_t ≤ 1 := (msvaStep_cont_delta_le_one hstep).1
          dsimp only [vkSet]
          split_ifs with h1 h0
          · rw [Finset.mem_singleton, hstep_vk.1 h1, hterm_after]
          · rw [← hpiv_after]; exact hstep_vk.2.1 h0
          · rw [← hpiv_after]; exact hstep_vk.2.2 (by omega)
        have hI'_run : (I.1, Fin.init I.2) ∈ runningInputs G κ φ ℓ t :=
          mem_runningInputs.mpr ⟨heI, hnoneI, hxI, hls_prev, st_prev, D', hrun_prev⟩
        have hI'_term : terminusOf G κ φ ℓ t (I.1, Fin.init I.2) = terminus G st_prev :=
          terminusOf_eq_of_running hrun_prev
        have hI'_rec : recordOf G κ φ ℓ t (I.1, Fin.init I.2) = D' :=
          recordOf_eq_of_running hrun_prev
        dsimp only [target, phiMap]
        rw [Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · dsimp only [prevTriples]
          rw [Finset.mem_biUnion]
          refine ⟨stepEndVert G st_prev (I.2 (Fin.last t)), hvk_in, ?_⟩
          rw [hI'_term]; exact hclaim
        · simp [runningInputsWith, hI'_run, hI'_rec]
      have hinj : Set.InjOn phiMap (runningInputsWith G κ φ ℓ (t + 1) D f u : Set _) := by
        intro I₁ _ I₂ _ heq
        dsimp only [phiMap] at heq
        have hfst : (terminusOf G κ φ ℓ t (I₁.1, Fin.init I₁.2), I₁.2 (Fin.last t)) =
            (terminusOf G κ φ ℓ t (I₂.1, Fin.init I₂.2), I₂.2 (Fin.last t)) := by
          have h1 := congrArg Sigma.fst heq
          dsimp only at h1
          exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj (Prod.mk.inj h1).2).1)
            (Prod.mk.inj (Prod.mk.inj h1).2).2
        have hsnd : (I₁.1, Fin.init I₁.2) = (I₂.1, Fin.init I₂.2) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have h1_eq : I₁.1 = I₂.1 := (Prod.mk.inj hsnd).1
        have hinit_eq : Fin.init I₁.2 = Fin.init I₂.2 := (Prod.mk.inj hsnd).2
        have hlast_eq : I₁.2 (Fin.last t) = I₂.2 (Fin.last t) := (Prod.mk.inj hfst).2
        have h2_eq : I₁.2 = I₂.2 := by
          rw [← Fin.snoc_init_self I₁.2, ← Fin.snoc_init_self I₂.2, hinit_eq, hlast_eq]
        exact Prod.ext h1_eq h2_eq
      calc (runningInputsWith G κ φ ℓ (t + 1) D f u).card
          ≤ target.card := Finset.card_le_card_of_injOn phiMap hmaps hinj
        _ = ∑ q ∈ prevTriples, (runningInputsWith G κ φ ℓ t D' q.1 q.2.1).card :=
            Finset.card_sigma _ _
        _ ≤ ∑ _q ∈ prevTriples, wt Δ ℓ D' := Finset.sum_le_sum fun q _ => ih D' q.1 q.2.1
        _ = prevTriples.card * wt Δ ℓ D' := by simp
        _ ≤ val Δ ℓ d_t * wt Δ ℓ D' := Nat.mul_le_mul_right _ hprevTriples_card
        _ = wt Δ ℓ D := by rw [hD_split, wt_append_singleton, mul_comm]

/-! ### Lemma 6.4 (weight bound) -/

/-- Pure `ℕ` squared form of **Lemma 6.4 of [BernshteynD23]** (multigraph constants):
for any `D : List ℤ` of length `t` with `∀ d ∈ D, d ≤ 1` and `D.sum = s`, if `ℓ ≥ 5 Δ³` and
`Δ ≥ 1`, then `wt(D)² · (140 Δ⁷ ℓ)^s ≤ (560 Δ¹⁵ ℓ)^t`. -/
theorem lemma_6_4_sq {Δ ℓ t s : ℕ} (hΔ : 1 ≤ Δ) (hℓ : 5 * Δ ^ 3 ≤ ℓ)
    {D : List ℤ} (hlen : D.length = t) (hle1 : ∀ d ∈ D, d ≤ 1) (hsum : D.sum = (s : ℤ)) :
    wt Δ ℓ D ^ 2 * (140 * Δ ^ 7 * ℓ) ^ s ≤ (560 * Δ ^ 15 * ℓ) ^ t := by
  -- Count `I = #{d = 1}`, `J = #{d = 0}`, `K = #{d < 0}` by induction on `D`.
  have hcount : ∀ (L : List ℤ), (∀ d ∈ L, d ≤ 1) →
      ∃ I J K : ℕ, I + J + K = L.length ∧ L.sum ≤ (I : ℤ) - (K : ℤ) ∧
        wt Δ ℓ L = 2 ^ I * 26 ^ J * 140 ^ K * ℓ ^ K * Δ ^ (4 * I + 9 * J + 11 * K) := by
    intro L hL
    induction L with
    | nil => exact ⟨0, 0, 0, by simp, by simp, by simp⟩
    | cons d rest ih =>
      obtain ⟨I, J, K, hlen', hsum', hwt'⟩ := ih fun a ha => hL a (List.mem_cons_of_mem _ ha)
      have hd : d ≤ 1 := hL d List.mem_cons_self
      by_cases h1 : d = 1
      · refine ⟨I + 1, J, K, by simp; omega, ?_, ?_⟩
        · simp only [List.sum_cons, h1]; omega
        · rw [wt_cons, hwt', val, h1]; simp; ring
      · by_cases h0 : d = 0
        · refine ⟨I, J + 1, K, by simp; omega, ?_, ?_⟩
          · simp only [List.sum_cons, h0]; omega
          · rw [wt_cons, hwt', val, h0]; simp; ring
        · refine ⟨I, J, K + 1, by simp; omega, ?_, ?_⟩
          · simp only [List.sum_cons]; omega
          · rw [wt_cons, hwt', val]; simp [h1, h0]; ring
  obtain ⟨I, J, K, hIJK, hsum_le, hwt_eq⟩ := hcount D hle1
  rw [hlen] at hIJK
  rw [hsum] at hsum_le
  have h2KJs : 2 * K + J + s ≤ t := by omega
  have hI_le_t : I ≤ t := by omega
  have h676 : 676 * Δ ^ 3 ≤ 140 * ℓ := by
    have : 140 * (5 * Δ ^ 3) ≤ 140 * ℓ := Nat.mul_le_mul_left 140 hℓ
    omega
  have hΔ_pos : 1 ≤ Δ := hΔ
  have h140ℓ_pos : 1 ≤ 140 * ℓ := by
    have : 1 ≤ Δ ^ 3 := Nat.one_le_pow 3 Δ hΔ
    omega
  have hexp_lhs : wt Δ ℓ D ^ 2 * (140 * Δ ^ 7 * ℓ) ^ s =
      4 ^ I * (676 * Δ ^ 3) ^ J * (140 * ℓ) ^ (2 * K + s) * Δ ^ (8 * t + 7 * (2 * K + J + s)) := by
    rw [hwt_eq]
    have hpow_Δ : 2 * (4 * I + 9 * J + 11 * K) + 7 * s = 3 * J + (8 * t + 7 * (2 * K + J + s)) := by
      omega
    calc (2 ^ I * 26 ^ J * 140 ^ K * ℓ ^ K * Δ ^ (4 * I + 9 * J + 11 * K)) ^ 2 *
          (140 * Δ ^ 7 * ℓ) ^ s
        = ((2 ^ 2) ^ I * (26 ^ 2) ^ J * ((140 * ℓ) ^ K) ^ 2 * (Δ ^ (4 * I + 9 * J + 11 * K)) ^ 2) *
          ((140 * ℓ) ^ s * (Δ ^ 7) ^ s) := by
            have hK2 : K * 2 = 2 * K := by omega
            simp only [mul_pow, ← pow_mul, hK2]
            ring
      _ = 4 ^ I * 676 ^ J * ((140 * ℓ) ^ (2 * K) * (140 * ℓ) ^ s) *
          (Δ ^ (2 * (4 * I + 9 * J + 11 * K)) * Δ ^ (7 * s)) := by
            have h2k : ((140 * ℓ) ^ K) ^ 2 = (140 * ℓ) ^ (2 * K) := by rw [← pow_mul, mul_comm K 2]
            have hΔ1 : (Δ ^ (4 * I + 9 * J + 11 * K)) ^ 2 = Δ ^ (2 * (4 * I + 9 * J + 11 * K)) := by
              rw [← pow_mul, mul_comm]
            have hΔ2 : (Δ ^ 7) ^ s = Δ ^ (7 * s) := (pow_mul Δ 7 s).symm
            rw [h2k, hΔ1, hΔ2]; norm_num; ring
      _ = 4 ^ I * 676 ^ J * (140 * ℓ) ^ (2 * K + s) *
          Δ ^ (2 * (4 * I + 9 * J + 11 * K) + 7 * s) := by rw [← pow_add, ← pow_add]
      _ = 4 ^ I * 676 ^ J * (140 * ℓ) ^ (2 * K + s) *
          Δ ^ (3 * J + (8 * t + 7 * (2 * K + J + s))) := by rw [hpow_Δ]
      _ = 4 ^ I * (676 ^ J * (Δ ^ 3) ^ J) * (140 * ℓ) ^ (2 * K + s) *
          Δ ^ (8 * t + 7 * (2 * K + J + s)) := by
            rw [pow_add, ← pow_mul]; ring
      _ = 4 ^ I * (676 * Δ ^ 3) ^ J * (140 * ℓ) ^ (2 * K + s) *
          Δ ^ (8 * t + 7 * (2 * K + J + s)) := by rw [← mul_pow]
  rw [hexp_lhs]
  calc 4 ^ I * (676 * Δ ^ 3) ^ J * (140 * ℓ) ^ (2 * K + s) * Δ ^ (8 * t + 7 * (2 * K + J + s))
      ≤ 4 ^ t * (140 * ℓ) ^ J * (140 * ℓ) ^ (2 * K + s) * Δ ^ (8 * t + 7 * t) := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hΔ_pos (by omega))
        refine Nat.mul_le_mul_right _ ?_
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hI_le_t)
          (Nat.pow_le_pow_left h676 J)
    _ = 4 ^ t * (140 * ℓ) ^ (2 * K + J + s) * Δ ^ (15 * t) := by
        have hadd : J + (2 * K + s) = 2 * K + J + s := by omega
        calc 4 ^ t * (140 * ℓ) ^ J * (140 * ℓ) ^ (2 * K + s) * Δ ^ (8 * t + 7 * t)
            = 4 ^ t * ((140 * ℓ) ^ J * (140 * ℓ) ^ (2 * K + s)) * Δ ^ (15 * t) := by ring
          _ = 4 ^ t * (140 * ℓ) ^ (J + (2 * K + s)) * Δ ^ (15 * t) := by rw [← pow_add]
          _ = 4 ^ t * (140 * ℓ) ^ (2 * K + J + s) * Δ ^ (15 * t) := by rw [hadd]
    _ ≤ 4 ^ t * (140 * ℓ) ^ t * Δ ^ (15 * t) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h140ℓ_pos h2KJs))
    _ = (560 * Δ ^ 15 * ℓ) ^ t := by
        have h1 : 4 ^ t * (140 * ℓ) ^ t * Δ ^ (15 * t) = (4 * (140 * ℓ) * Δ ^ 15) ^ t := by
          rw [← mul_pow, pow_mul, ← mul_pow]
        rw [h1]; congr 1; ring

/-- **Lemma 6.4 of [BernshteynD23]** (`arxiv.tex:3132-3158`, multigraph form):
for `D` of length `t` with `∀ d ∈ D, d ≤ 1` and `D.sum = s`, if `ℓ ≥ 5 Δ³` and `Δ ≥ 1`, then
`wt(D) ≤ (560 Δ¹⁵ ℓ)^{t/2} (140 Δ⁷ ℓ)^{-s/2}`. -/
theorem lemma_6_4 {Δ ℓ t s : ℕ} (hΔ : 1 ≤ Δ) (hℓ : 5 * Δ ^ 3 ≤ ℓ)
    {D : List ℤ} (hlen : D.length = t) (hle1 : ∀ d ∈ D, d ≤ 1) (hsum : D.sum = (s : ℤ)) :
    (wt Δ ℓ D : ℝ) ≤
      (560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
      (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : 0 < 5 * Δ ^ 3 := by positivity
    exact Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pos : (0 : ℝ) < 560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < 140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ) := by positivity
  have hsq : ((wt Δ ℓ D : ℝ) * (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ ((s : ℝ) / 2)) ^ 2 ≤
      ((560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2)) ^ 2 := by
    have h1 := lemma_6_4_sq hΔ hℓ hlen hle1 hsum
    have h1R : ((wt Δ ℓ D : ℝ) ^ 2) * (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ s ≤
        (560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ t := by exact_mod_cast h1
    have hpowB : ((140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ ((s : ℝ) / 2)) ^ 2 =
        (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ s := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB_pos.le]
      have : ((s : ℝ) / 2) * ((2 : ℕ) : ℝ) = (s : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hpowA : ((560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2)) ^ 2 =
        (560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ t := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_pos.le]
      have : ((t : ℝ) / 2) * ((2 : ℕ) : ℝ) = (t : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [mul_pow, hpowB, hpowA]
    exact h1R
  have hmul_le : (wt Δ ℓ D : ℝ) * (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ ((s : ℝ) / 2) ≤
      (560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
    have hnn1 : 0 ≤ (wt Δ ℓ D : ℝ) * (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ ((s : ℝ) / 2) := by positivity
    have hnn2 : 0 ≤ (560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by positivity
    nlinarith
  have hinv_pos : 0 < (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2) := by positivity
  have hmul_inv := mul_le_mul_of_nonneg_right hmul_le hinv_pos.le
  have hcancel : (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ ((s : ℝ) / 2) *
      (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hB_pos]
    have : (s : ℝ) / 2 + -(s : ℝ) / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  rw [mul_assoc, hcancel, mul_one] at hmul_inv
  exact hmul_inv

/-! ### Lemma 6.5 (`|𝒟_s^(t)| ≤ 4^t`, direct binary-string injection) -/

/-- Binary encoding of a record `D = [d₁, …, dₜ]` with `dᵢ ≤ 1`: emit `true` followed by
`(1 - dᵢ)` copies of `false` for each entry `dᵢ`. -/
def encodeRecord : List ℤ → List Bool
  | [] => []
  | d :: rest => true :: List.replicate (1 - d).toNat false ++ encodeRecord rest

theorem encodeRecord_length {D : List ℤ} (hle1 : ∀ d ∈ D, d ≤ 1) {s : ℕ} (hsum : D.sum = (s : ℤ)) :
    (encodeRecord D).length = 2 * D.length - s := by
  have hgen : ∀ L : List ℤ, (∀ d ∈ L, d ≤ 1) → ((encodeRecord L).length : ℤ) = 2 * L.length - L.sum := by
    intro L hL
    induction L with
    | nil => simp [encodeRecord]
    | cons d rest ih =>
      have hd : d ≤ 1 := hL d List.mem_cons_self
      have hrest := ih fun a ha => hL a (List.mem_cons_of_mem _ ha)
      simp only [encodeRecord, List.cons_append, List.length_cons, List.length_append,
        List.length_replicate, List.sum_cons]
      have htoNat : ((1 - d).toNat : ℤ) = 1 - d := Int.toNat_of_nonneg (by omega)
      omega
  have h := hgen D hle1
  rw [hsum] at h
  omega

private theorem encodeRecord_head_ne_false (L : List ℤ) :
    (encodeRecord L).head? ≠ some false := by
  cases L with
  | nil => simp [encodeRecord]
  | cons d rest => simp [encodeRecord]

private theorem replicate_false_append_inj {k₁ k₂ : ℕ} {L₁ L₂ : List ℤ}
    (heq : List.replicate k₁ false ++ encodeRecord L₁ = List.replicate k₂ false ++ encodeRecord L₂) :
    k₁ = k₂ ∧ encodeRecord L₁ = encodeRecord L₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => simpa using heq
    | succ k₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      have hhead := congrArg List.head? heq
      exact absurd hhead (encodeRecord_head_ne_false L₁)
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      have hhead := congrArg List.head? heq
      exact absurd hhead.symm (encodeRecord_head_ne_false L₂)
    | succ k₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨hk, hl⟩ := ih heq
      exact ⟨by omega, hl⟩

theorem encodeRecord_injective {D₁ D₂ : List ℤ}
    (h1 : ∀ d ∈ D₁, d ≤ 1) (h2 : ∀ d ∈ D₂, d ≤ 1)
    (heq : encodeRecord D₁ = encodeRecord D₂) : D₁ = D₂ := by
  induction D₁ generalizing D₂ with
  | nil =>
    cases D₂ with
    | nil => rfl
    | cons _ _ => simp [encodeRecord] at heq
  | cons d₁ r₁ ih =>
    cases D₂ with
    | nil => simp [encodeRecord] at heq
    | cons d₂ r₂ =>
      simp only [encodeRecord, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨hk, hrest⟩ := replicate_false_append_inj heq
      have hd₁ : d₁ ≤ 1 := h1 d₁ List.mem_cons_self
      have hd₂ : d₂ ≤ 1 := h2 d₂ List.mem_cons_self
      have hd_eq : d₁ = d₂ := by omega
      have hr_eq : r₁ = r₂ := ih (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
        (fun a ha => h2 a (List.mem_cons_of_mem _ ha)) hrest
      rw [hd_eq, hr_eq]

/-- **Lemma 6.5 of [BernshteynD23]** (`arxiv.tex:3162-3179`, supplying the proof of the cited
bound `[GKM13, Theorem 1]`): `|𝒟_s^(t)| ≤ 4^t`, proved directly by injecting `𝒟_s^(t)` into
bitstrings of length `2 t - s` via `encodeRecord`. -/
theorem lemma_6_5 [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t s : ℕ) :
    (recordsWithSum G κ φ ℓ t s).card ≤ 4 ^ t := by
  let f : List ℤ → (Fin (2 * t - s) → Bool) := fun D i => (encodeRecord D).getD i.val false
  have hinj : Set.InjOn f (recordsWithSum G κ φ ℓ t s : Set (List ℤ)) := by
    intro D₁ hD₁ D₂ hD₂ hfeq
    obtain ⟨hlen₁, hle₁, hsum₁, _⟩ := mem_recordsWithSum_props hD₁
    obtain ⟨hlen₂, hle₂, hsum₂, _⟩ := mem_recordsWithSum_props hD₂
    have heLen₁ : (encodeRecord D₁).length = 2 * t - s := by
      rw [encodeRecord_length hle₁ hsum₁, hlen₁]
    have heLen₂ : (encodeRecord D₂).length = 2 * t - s := by
      rw [encodeRecord_length hle₂ hsum₂, hlen₂]
    have heq : encodeRecord D₁ = encodeRecord D₂ := by
      refine List.ext_getElem (heLen₁.trans heLen₂.symm) fun i hi₁ hi₂ => ?_
      have hi : i < 2 * t - s := by omega
      have h := congrFun hfeq ⟨i, hi⟩
      dsimp only [f] at h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some] at h
      exact h
    exact encodeRecord_injective hle₁ hle₂ heq
  calc (recordsWithSum G κ φ ℓ t s).card
      ≤ (Finset.univ : Finset (Fin (2 * t - s) → Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = 2 ^ (2 * t - s) := by simp [Fintype.card_pi]
    _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    _ = 4 ^ t := by rw [pow_mul]; norm_num

/-! ### Theorem 6.1 (total count of bad input sequences `|ℐ^(t)|`) -/

private theorem geom_sum_half_le_two (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), ((1 / 2 : ℝ) ^ s) ≤ 2 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hsum : ∑ s ∈ Finset.range (t + 1 + 1), ((1 / 2 : ℝ) ^ s) =
        1 + (1 / 2 : ℝ) * ∑ s ∈ Finset.range (t + 1), ((1 / 2 : ℝ) ^ s) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, add_comm (1 : ℝ)]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_succ']
    rw [hsum]
    linarith

/-- **Theorem 6.1 of [BernshteynD23] (counting form, multigraph constants)**:
for `Δ ≥ 2`, `κ ≤ 2 Δ`, and `ℓ ≥ 5 Δ³`,
`|ℐ^(t)| ≤ 4 m (8960 Δ¹⁵ ℓ)^{t/2}`. -/
theorem theorem_6_1_count [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    {ℓ : ℕ} (hℓ : 5 * Δ ^ 3 ≤ ℓ) (t : ℕ) :
    ((runningInputs G κ φ ℓ t).card : ℝ) ≤
      4 * (G.edges.card : ℝ) * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
  have hℓ3 : 3 ≤ ℓ := by
    have : 5 * 2 ^ 3 ≤ 5 * Δ ^ 3 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hΔ2 3)
    omega
  have hℓΔ : Δ ≤ ℓ := by
    have : Δ ≤ Δ ^ 3 := Nat.le_self_pow (by omega) Δ
    omega
  -- Partition `runningInputs` by `(terminus, s, D)`.
  let idxSet := (orientedEdges G) ×ˢ ((Finset.range (t + 1)).sigma (recordsWithSum G κ φ ℓ t))
  have hsub : runningInputs G κ φ ℓ t ⊆
      idxSet.biUnion fun p => runningInputsWith G κ φ ℓ t p.2.2 p.1.1 p.1.2 := by
    intro I hI
    obtain ⟨s, hs, hD, hterm⟩ := runningInputs_record_and_terminus hφ hκ hμ hℓ3 hI
    rw [Finset.mem_biUnion]
    refine ⟨(terminusOf G κ φ ℓ t I, ⟨s, recordOf G κ φ ℓ t I⟩), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hterm, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs), hD⟩⟩
    · simp [runningInputsWith, hI]
  have hcard_nat : (runningInputs G κ φ ℓ t).card ≤
      ∑ p ∈ orientedEdges G, ∑ s ∈ Finset.range (t + 1),
        ∑ D ∈ recordsWithSum G κ φ ℓ t s, wt Δ ℓ D := by
    calc (runningInputs G κ φ ℓ t).card
        ≤ (idxSet.biUnion fun p => runningInputsWith G κ φ ℓ t p.2.2 p.1.1 p.1.2).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ idxSet, (runningInputsWith G κ φ ℓ t p.2.2 p.1.1 p.1.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ idxSet, wt Δ ℓ p.2.2 :=
          Finset.sum_le_sum fun p _ => lemma_6_3 hφ hκ hμ hΔ hκ_le hΔ2 hℓ3 hℓΔ t p.2.2 p.1.1 p.1.2
      _ = ∑ p ∈ orientedEdges G, ∑ q ∈ (Finset.range (t + 1)).sigma (recordsWithSum G κ φ ℓ t),
            wt Δ ℓ q.2 := Finset.sum_product _ _ _
      _ = ∑ p ∈ orientedEdges G, ∑ s ∈ Finset.range (t + 1),
            ∑ D ∈ recordsWithSum G κ φ ℓ t s, wt Δ ℓ D := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_sigma _ _ _
  have hcard_real : ((runningInputs G κ φ ℓ t).card : ℝ) ≤
      (2 * G.edges.card : ℝ) * ∑ s ∈ Finset.range (t + 1),
        ∑ D ∈ recordsWithSum G κ φ ℓ t s, (wt Δ ℓ D : ℝ) := by
    have h1 : ((runningInputs G κ φ ℓ t).card : ℝ) ≤
        ∑ _p ∈ orientedEdges G, ∑ s ∈ Finset.range (t + 1),
          ∑ D ∈ recordsWithSum G κ φ ℓ t s, (wt Δ ℓ D : ℝ) := by exact_mod_cast hcard_nat
    rw [Finset.sum_const, nsmul_eq_mul, card_orientedEdges, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1
  -- Bound the inner double sum using Lemmas 6.4 and 6.5.
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h560_pos : (0 : ℝ) < 560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ) := by positivity
  have h140_pos : (0 : ℝ) < 140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ) := by positivity
  have h4_pow : (4 : ℝ) ^ t * (560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) =
      (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
    have h16 : (4 : ℝ) ^ t = (16 : ℝ) ^ ((t : ℝ) / 2) := by
      have h4_eq : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4_eq, ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      have : ((2 : ℕ) : ℝ) * ((t : ℝ) / 2) = (t : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [h16, ← Real.mul_rpow (by norm_num) h560_pos.le]
    congr 1; ring
  have hbase_le : (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 1 / 2 := by
    have hge4 : (4 : ℝ) ≤ 140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ) := by
      have h1 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
      have h2 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      have h3 : (1 : ℝ) ≤ (Δ : ℝ) ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    have hinv_le : (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ))⁻¹ ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hge4
    have hsq : ((140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) ^ 2 =
        (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h140_pos.le]
      have : (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 := by push_cast; ring
      rw [this, Real.rpow_neg_one]
    have hnn : 0 ≤ (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by positivity
    nlinarith
  have hinner : ∑ s ∈ Finset.range (t + 1), ∑ D ∈ recordsWithSum G κ φ ℓ t s, (wt Δ ℓ D : ℝ) ≤
      2 * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
    calc ∑ s ∈ Finset.range (t + 1), ∑ D ∈ recordsWithSum G κ φ ℓ t s, (wt Δ ℓ D : ℝ)
        ≤ ∑ s ∈ Finset.range (t + 1),
            (4 : ℝ) ^ t * ((560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
              (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc ∑ D ∈ recordsWithSum G κ φ ℓ t s, (wt Δ ℓ D : ℝ)
              ≤ ∑ _D ∈ recordsWithSum G κ φ ℓ t s,
                  ((560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
                    (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2)) := by
                refine Finset.sum_le_sum fun D hD => ?_
                obtain ⟨hlen, hle1, hsum, _⟩ := mem_recordsWithSum_props hD
                exact lemma_6_4 (by omega) hℓ hlen hle1 hsum
            _ = ((recordsWithSum G κ φ ℓ t s).card : ℝ) *
                  ((560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
                    (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 : ℝ) ^ t * ((560 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
                    (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast lemma_6_5 G κ φ ℓ t s
      _ = (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
            ∑ s ∈ Finset.range (t + 1), (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, h4_pow]
      _ ≤ (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
            ∑ s ∈ Finset.range (t + 1), ((1 / 2 : ℝ) ^ s) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
          have hpow : (140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(s : ℝ) / 2) =
              ((140 * (Δ : ℝ) ^ 7 * (ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) ^ s := by
            rw [← Real.rpow_natCast _ s, ← Real.rpow_mul h140_pos.le]
            congr 1; ring
          rw [hpow]
          exact pow_le_pow_left₀ (by positivity) hbase_le s
      _ ≤ (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) * 2 :=
          mul_le_mul_of_nonneg_left (geom_sum_half_le_two t) (by positivity)
      _ = 2 * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := mul_comm _ _
  calc ((runningInputs G κ φ ℓ t).card : ℝ)
      ≤ (2 * G.edges.card : ℝ) *
          (2 * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2)) :=
        le_trans hcard_real (mul_le_mul_of_nonneg_left hinner (by positivity))
    _ = 4 * (G.edges.card : ℝ) * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by ring

/-- **Theorem 6.1 of [BernshteynD23] (fixed starting `(e, x)` tail bound, multigraph form)**:
for any fixed uncolored edge `e` and endpoint `x ∈ G.ends e`, the fraction of length-`t`
truncation-length tuples `ls ∈ [ℓ, 2ℓ)^t` on which MSVA does not terminate within `t` iterations
is at most `4 m (8960 Δ¹⁵ / ℓ)^{t/2}`. -/
theorem theorem_6_1 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    {ℓ : ℕ} (hℓ : 5 * Δ ^ 3 ≤ ℓ) (t : ℕ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e) :
    let bad := @Finset.filter (Fin t → ℕ)
      (fun ls => ∃ st ds, msvaRun G κ φ e x hx ℓ (List.ofFn ls) = .running st ds)
      (Classical.decPred _)
      (Fintype.piFinset fun _ : Fin t => Finset.Ico ℓ (2 * ℓ))
    (bad.card : ℝ) / ((ℓ : ℝ) ^ t) ≤
      4 * (G.edges.card : ℝ) * (8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
  intro bad
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : 0 < 5 * Δ ^ 3 := by positivity
    exact Nat.cast_pos.mpr (by omega)
  have hcard_le : bad.card ≤ (runningInputs G κ φ ℓ t).card := by
    refine Finset.card_le_card_of_injOn (fun ls => ((e, x), ls)) (fun ls hls => ?_)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
    simp only [Finset.mem_coe] at hls ⊢
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hls
    refine mem_runningInputs.mpr ⟨he, hnone, hx, fun i => ?_, hls.2⟩
    exact Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hls.1 i)
  have hbound := le_trans (by exact_mod_cast hcard_le : (bad.card : ℝ) ≤ _)
    (theorem_6_1_count hφ hκ hμ hΔ hκ_le hΔ2 hℓ t)
  rw [div_le_iff₀ (pow_pos hℓ_pos t)]
  have hmul : (8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ)) ^ ((t : ℝ) / 2) * (ℓ : ℝ) ^ t =
      (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
    have hℓ_split : (ℓ : ℝ) ^ t = (ℓ : ℝ) ^ ((t : ℝ) / 2) * (ℓ : ℝ) ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_add hℓ_pos, add_halves, Real.rpow_natCast]
    rw [hℓ_split, ← mul_assoc, ← Real.mul_rpow (by positivity) hℓ_pos.le,
      div_mul_cancel₀ _ hℓ_pos.ne', ← Real.mul_rpow (by positivity) hℓ_pos.le]
  calc (bad.card : ℝ)
      ≤ 4 * (G.edges.card : ℝ) * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := hbound
    _ = 4 * (G.edges.card : ℝ) * (8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ)) ^ ((t : ℝ) / 2) * (ℓ : ℝ) ^ t := by
        rw [mul_assoc (4 * (G.edges.card : ℝ)), hmul]

end Vizing.MSVA
