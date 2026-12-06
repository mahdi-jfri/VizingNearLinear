module

public import Vizing.Final.MultiExtendTo
public import Vizing.Final.EulerColor
public import Vizing.SmallDelta.Compose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph `Euler-Color` and Lemma A.10 (Appendix A & Section 10)

This file formalizes the multigraph form of `Euler-Color` and **Lemma A.10**
(`vizing-for-multi.tex:106-116`, `logn.tex:112-148`, `small-delta.tex:109`) of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), operating on any loopless multigraph
`G` with `G.maxDeg + G.maxMult` colors and parameterized by `MultiEulerPartitionAlgo`,
`MultiConstructUFansAlgo`, and `MultiColorUFansAlgo`:

* `multiEulerColorRec`, `multiEulerColor`: recursive model of multigraph `Euler-Color(H)` using
  each subproblem's own `H.maxDeg` and `H.maxMult` (`H.maxDeg + H.maxMult` colors), stopping at
  `H.maxDeg ≤ 2` with the greedy `baseCaseColorK`, combining child colorings (`combineColorings`),
  uncoloring the `s ≤ 3` smallest color classes (`uncolorAndRelabel`), and running `multiExtendTo`
  down to `λ₀(H) = ⌈m(H) / Δ(H)⌉`. (Reuses `EulerSubproblem`, `EulerColorResult`,
  `subproblemsAlphaSum`, `subproblemsRatioSum` from `Vizing/Final/EulerColor.lean`.)
* `lemma_A_10_model`: proves correctness (proper partial `(G.maxDeg + G.maxMult)`-edge coloring
  leaving at most `⌈m / Δ⌉` uncolored edges, and `0` when `Δ ≤ 2`), recursion depth
  `D = eulerExactDepth Δ ≤ ⌈log₂ Δ⌉`, level edge-count sums `≤ m`, level subproblem counts
  `≤ 2 ^ d`, deterministic overhead `O(D · m)`, and the `S_α`, `S_ratio`, and
  `min β_H / (2 α_H)` bounds for Proposition 10.3.
* `lemma_A_10_tail`: tail bound `Pr[T_det + ∑ X_i ≥ (1 + δ) · 2 T₀] ≤ exp(-δ m log₂ Δ / (200 Δ))`
  via stochastic domination and independent Proposition 10.3 (`lemma_10_4_tail` →
  `Vizing.proposition_10_3_of_condTail`).
* `lemma_A_10_whp_arith` and `lemma_A_10_whp_ennreal`: high-probability `O(d · m · (log₂ Δ + 1) + 1)`
  bounds for all loopless multigraphs without isolated vertices (`n ≤ 2 m`, including `n = 2, 3`),
  ready for Corollary C.1, part 2.
* `lemma_A_10_ofEdgeList`: bridge to `EdgeGraph.ofEdgeList es hloop`, matching
  `multiMaxDegree es + maxEdgeMultiplicity es`.

**For WordRAM program proofs:** `lemma_A_10_tail` and `lemma_A_10_whp_ennreal` accept arbitrary
program constants `(C_eul, C4)` for `ℝ`-valued costs; for `ℝ≥0∞`-valued program runtimes `costOf`
(infinite on a null set), use `lemma_A_10_tail_ennreal` and `lemma_A_10_whp_ennreal_cost` in
`Vizing/Final/ProgramCompositions.lean` (do not use `ClosedModels.lean`).

Departure from the paper:
1. `vizing-for-multi.tex:107-108` claims a plain Euler partition gives `Δ(Gᵢ) ≤ ⌈Δ/2⌉` and
   `μ(Gᵢ) ≤ ⌈μ/2⌉` with `2 · (⌈Δ/2⌉ + ⌈μ/2⌉) = Δ + μ + O(1)` colors; a plain Euler tour need not
   halve multiplicities and no edge partition of `K₃` achieves `⌈Δ/2⌉`. Pairing parallel edges
   first (`Vizing.eulerPartitionModel_spec`) gives `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` and `μ(Gᵢ) ≤ ⌈μ/2⌉`,
   yielding `2 · (⌊Δ/2⌋ + 1 + ⌈μ/2⌉) ≤ Δ + μ + 3` colors, so we stop at `Δ(H) ≤ 2` and uncolor the
   `s ≤ 3` smallest color classes. See `corrections/paper.md`, "The Euler partition, the degree
   bound" and "The Euler partition of a multigraph".
2. As in Lemma 10.4 (`logn.tex:112-148`), the paper's `O(m log Δ)` w.h.p. claim requires `n ≤ 2 m`
   (no isolated vertices) and stochastic domination before Proposition 10.3. See
   `corrections/paper.md`, "Lemma 10.4, small `m`" and "Lemma 10.4, independence". (The paper's
   "(exactly) `m / Δ`" uncolored edges is formalized as at most `⌈m / Δ⌉`.)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Recursive model of multigraph `Euler-Color` (Lemma A.10) -/

section MultiEulerColorModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Recursive model of multigraph `Euler-Color(H)` (Lemma A.10, `vizing-for-multi.tex:106-116`).**

Each subproblem `H` uses its own `H.maxDeg` and `H.maxMult`, coloring with `H.maxDeg + H.maxMult`
colors. Terminates by strong recursion on `H.maxDeg` since for `H.maxDeg ≥ 3` each half `Hᵢ`
satisfies `Hᵢ.maxDeg ≤ H.maxDeg / 2 + 1 < H.maxDeg`. -/
noncomputable def multiEulerColorRec (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : List Bool → ℕ → col.Choice)
    (depth : ℕ) (path : List Bool) (H : EdgeGraph V E) : EulerColorResult E :=
  if hbase : H.maxDeg ≤ 2 then
    let bc := baseCaseColorK H (H.maxDeg + H.maxMult)
    ⟨bc.1, bc.2, []⟩
  else
    let sp := ep.split H
    let E₁ := sp.1
    let E₂ := sp.2.1
    let sSplit := sp.2.2
    let hspec := ep.spec H
    have h₁ : E₁ ⊆ H.edges := by
      rw [← hspec.2.1]; exact Finset.subset_union_left
    have h₂ : E₂ ⊆ H.edges := by
      rw [← hspec.2.1]; exact Finset.subset_union_right
    let H₁ := H.restrict E₁ h₁
    let H₂ := H.restrict E₂ h₂
    have _hdec₁ : H₁.maxDeg < H.maxDeg := by
      have hle : H₁.maxDeg ≤ H.maxDeg / 2 + 1 := hspec.2.2.2.2.1 h₁
      omega
    have _hdec₂ : H₂.maxDeg < H.maxDeg := by
      have hle : H₂.maxDeg ≤ H.maxDeg / 2 + 1 := hspec.2.2.2.2.2.1 h₂
      omega
    let res₁ := multiEulerColorRec ep cuf col choices (depth + 1) (false :: path) H₁
    let res₂ := multiEulerColorRec ep cuf col choices (depth + 1) (true :: path) H₂
    let κ₁ := H₁.maxDeg + H₁.maxMult
    let κ₂ := H₂.maxDeg + H₂.maxMult
    let χComb := combineColorings E₁ κ₁ res₁.coloring res₂.coloring
    let K := κ₁ + κ₂
    let target := H.maxDeg + H.maxMult
    let s := K - target
    let χDrop := uncolorAndRelabel H χComb K s
    let mH := H.edges.card
    let lamBefore := (H.uncolored χDrop).card
    let lam0 := ceilDiv mH H.maxDeg
    let sCombOverhead := 12 * mH + 1
    let nodeDet := sSplit + sCombOverhead
    let ext :=
      if lamBefore > lam0 then
        let eRes := multiExtendTo cuf col (choices path) H χDrop lam0
        (eRes.coloring, eRes.totalSteps, eRes.detSteps, eRes.randSteps, eRes.numIters)
      else
        (χDrop, 0, 0, 0, 0)
    let sub : EulerSubproblem :=
      ⟨depth, mH, H.maxDeg, lamBefore, lam0, ext.2.1, ext.2.2.1, ext.2.2.2.1, ext.2.2.2.2⟩
    ⟨ext.1, nodeDet + res₁.eulerDetSteps + res₂.eulerDetSteps,
      res₁.subproblems ++ res₂.subproblems ++ [sub]⟩
termination_by H.maxDeg

/-- Top-level multigraph `Euler-Color(G)` starting at depth `0` and root path `[]`.

Departure from the paper: `vizing-for-multi.tex:107-108` claims a plain Euler partition achieves
`Δ(Gᵢ) ≤ ⌈Δ/2⌉` and `μ(Gᵢ) ≤ ⌈μ/2⌉`; we instead use `MultiEulerPartitionAlgo` (pairing parallel
edges first to get `μ(Gᵢ) ≤ ⌈μ/2⌉`, with `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1`), stop at `Δ(H) ≤ 2`, and uncolor the
`s ≤ 3` smallest color classes. See `corrections/paper.md`, "The Euler partition, the degree bound"
and "The Euler partition of a multigraph". -/
noncomputable def multiEulerColor (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : List Bool → ℕ → col.Choice) (G : EdgeGraph V E) : EulerColorResult E :=
  multiEulerColorRec ep cuf col choices 0 [] G

/-- Strong-induction invariant for `multiEulerColorRec`, parameterized by an analysis-only degree
upper bound `B ≥ H.maxDeg`. -/
private theorem multiEulerColorRec_spec (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : List Bool → ℕ → col.Choice) (C4 : ℕ) (hC4 : 1 ≤ C4) :
    ∀ (B : ℕ) (depth : ℕ) (path : List Bool) (H : EdgeGraph V E),
      H.maxDeg ≤ B →
      let res := multiEulerColorRec ep cuf col choices depth path H
      let k := eulerExactDepth B
      let mH := H.edges.card
      let Cnode := eulerNodeConst ep.constEuler
      let D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
      H.IsPartialColoring (H.maxDeg + H.maxMult) res.coloring ∧
      (H.uncolored res.coloring).card ≤ ceilDiv mH H.maxDeg ∧
      (H.maxDeg ≤ 2 → (H.uncolored res.coloring).card = 0) ∧
      res.eulerDetSteps ≤ Cnode * ((k + 1) * mH + (2 ^ (k + 1) - 1)) ∧
      (∀ sub ∈ res.subproblems,
        depth ≤ sub.depth ∧ sub.depth < depth + k ∧
        3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ B ∧
        sub.lam0H = ceilDiv sub.mH sub.ΔH ∧
        sub.lamBefore ≤ 7 * sub.lam0H ∧
        sub.extendSteps = sub.extendDetSteps + sub.extendRandSteps ∧
        (sub.lamBefore ≤ sub.lam0H → sub.extendSteps = 0) ∧
        (sub.lam0H < sub.lamBefore →
          (sub.extendDetSteps : ℝ) ≤
            extendToDetBound D_dec cuf.constCuf sub.mH sub.ΔH sub.lamBefore sub.lam0H)) ∧
      (∀ j < k,
        ((res.subproblems.filter (fun s => s.depth == depth + j)).map (·.mH)).sum ≤ mH ∧
        (res.subproblems.filter (fun s => s.depth == depth + j)).length ≤ 2 ^ j) ∧
      subproblemsAlphaSum C4 res.subproblems ≤ (C4 : ℝ) * (k : ℝ) * (mH : ℝ) ∧
      subproblemsRatioSum C4 res.subproblems ≤
        400 * (C4 : ℝ) * ((∑ j ∈ Finset.range k, 2 ^ j * deltaHat B j : ℕ) : ℝ) := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro depth path H hB
    unfold multiEulerColorRec
    by_cases hbase : H.maxDeg ≤ 2
    · -- Base case: `H.maxDeg ≤ 2`
      rw [dite_eq_left_of_eq_true (eq_true hbase)]
      dsimp only
      have hκ_base : H.edges.Nonempty → H.maxDeg + 1 ≤ H.maxDeg + H.maxMult := fun hne =>
        Nat.add_le_add_left (H.one_le_maxMult_of_nonempty hne) H.maxDeg
      have hbc := baseCaseColorK_spec hbase hκ_base
      set k := eulerExactDepth B
      set mH := H.edges.card
      set Cnode := eulerNodeConst ep.constEuler
      have hdet : (baseCaseColorK H (H.maxDeg + H.maxMult)).2 ≤
          Cnode * ((k + 1) * mH + (2 ^ (k + 1) - 1)) := by
        have h2pow : 1 ≤ 2 ^ (k + 1) - 1 := by
          have : 2 ≤ 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
            simpa using this
          omega
        have hCnode : 10 ≤ Cnode := by unfold Cnode eulerNodeConst; omega
        have hCnode1 : 1 ≤ Cnode := by omega
        have hm_le : mH ≤ (k + 1) * mH := by
          simpa using Nat.mul_le_mul_right mH (by omega : 1 ≤ k + 1)
        have hmul1 : 10 * mH ≤ Cnode * ((k + 1) * mH) := Nat.mul_le_mul hCnode hm_le
        have hmul2 : 1 ≤ Cnode * (2 ^ (k + 1) - 1) := Nat.mul_pos hCnode1 h2pow
        have hdist : Cnode * ((k + 1) * mH + (2 ^ (k + 1) - 1)) =
            Cnode * ((k + 1) * mH) + Cnode * (2 ^ (k + 1) - 1) := Nat.mul_add _ _ _
        omega
      refine ⟨hbc.1.1, by omega, fun _ => hbc.2.1, hdet,
        fun _ h => by simp at h, ?_, ?_, ?_⟩
      · intro j _
        simp
      · simp only [subproblemsAlphaSum, List.map_nil, List.sum_nil]
        positivity
      · simp only [subproblemsRatioSum, List.map_nil, List.sum_nil, mul_zero]
        positivity
    · -- Recursive step: `3 ≤ H.maxDeg ≤ B`
      rw [dite_eq_right_of_eq_false (eq_false hbase)]
      dsimp only
      have hΔ3 : 3 ≤ H.maxDeg := by omega
      have hB3 : 3 ≤ B := by omega
      have hΔm : H.maxDeg ≤ H.edges.card := H.maxDeg_le_card_edges
      have hm_pos : 1 ≤ H.edges.card := by omega
      set B' := B / 2 + 1
      have hB'_lt : B' < B := by omega
      set sp := ep.split H
      set E₁ := sp.1
      set E₂ := sp.2.1
      set sSplit := sp.2.2
      have hsp := ep.spec H
      have hdisj : Disjoint E₁ E₂ := hsp.1
      have hunion : E₁ ∪ E₂ = H.edges := hsp.2.1
      have h₁ : E₁ ⊆ H.edges := by rw [← hunion]; exact Finset.subset_union_left
      have h₂ : E₂ ⊆ H.edges := by rw [← hunion]; exact Finset.subset_union_right
      set H₁ := H.restrict E₁ h₁
      set H₂ := H.restrict E₂ h₂
      have hm_sum : H₁.edges.card + H₂.edges.card = H.edges.card := by
        change E₁.card + E₂.card = H.edges.card
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hΔ₁_H : H₁.maxDeg ≤ H.maxDeg / 2 + 1 := hsp.2.2.2.2.1 h₁
      have hΔ₂_H : H₂.maxDeg ≤ H.maxDeg / 2 + 1 := hsp.2.2.2.2.2.1 h₂
      have hμ₁_H : H₁.maxMult ≤ (H.maxMult + 1) / 2 := hsp.2.2.2.2.2.2.1 h₁
      have hμ₂_H : H₂.maxMult ≤ (H.maxMult + 1) / 2 := hsp.2.2.2.2.2.2.2.1 h₂
      have hΔ_sum : H.maxDeg ≤ H₁.maxDeg + H₂.maxDeg :=
        EdgeGraph.maxDeg_le_add_of_partition hdisj hunion h₁ h₂
      have hμ_sum : H.maxMult ≤ H₁.maxMult + H₂.maxMult :=
        EdgeGraph.maxMult_le_add_of_partition hdisj hunion h₁ h₂
      have hB₁ : H₁.maxDeg ≤ B' :=
        le_trans hΔ₁_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hB₂ : H₂.maxDeg ≤ B' :=
        le_trans hΔ₂_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hih₁ := ih B' hB'_lt (depth + 1) (false :: path) H₁ hB₁
      have hih₂ := ih B' hB'_lt (depth + 1) (true :: path) H₂ hB₂
      set res₁ := multiEulerColorRec ep cuf col choices (depth + 1) (false :: path) H₁
      set res₂ := multiEulerColorRec ep cuf col choices (depth + 1) (true :: path) H₂
      -- Combine & uncolor the `s ≤ 3` smallest color classes
      set κ₁ := H₁.maxDeg + H₁.maxMult
      set κ₂ := H₂.maxDeg + H₂.maxMult
      set χComb := combineColorings E₁ κ₁ res₁.coloring res₂.coloring
      have hcomb := combineColorings_spec hdisj hunion h₁ h₂ hih₁.1 hih₂.1
      set K := κ₁ + κ₂
      set target := H.maxDeg + H.maxMult
      set s := K - target
      have htarget_le_K : target ≤ K := by unfold target K κ₁ κ₂; omega
      have hs_le_K : s ≤ K := by omega
      have hs_le_3 : s ≤ 3 := by unfold s K κ₁ κ₂ target; omega
      have hΔ_le_K : H.maxDeg ≤ K := by unfold K κ₁ κ₂; omega
      have hK_sub_s : K - s = target := by omega
      set χDrop := uncolorAndRelabel H χComb K s
      have hdrop := uncolorAndRelabel_spec hcomb.1 hs_le_K
      have hχDrop_col : H.IsPartialColoring (H.maxDeg + H.maxMult) χDrop := by
        change H.IsPartialColoring target χDrop
        rw [← hK_sub_s]; exact hdrop.1
      set mH := H.edges.card
      set lamBefore := (H.uncolored χDrop).card
      set lam0 := ceilDiv mH H.maxDeg
      have hlam0_pos : 1 ≤ lam0 := ceilDiv_pos hm_pos (by omega)
      have hlamBefore_le : lamBefore ≤ 7 * lam0 := by
        set u_drop := ∑ c ∈ pickSmallest (fun c => (H.colorClass χComb c).card) s (Finset.Icc 1 K),
          (H.colorClass χComb c).card
        have hdrop_le : K * u_drop ≤ (K - target) * mH := hdrop.2.2
        have heb := euler_uncolored_bound_of_palette (K := K) (target := target)
          hm_pos hΔ3 hm_sum hΔ_sum hΔ₁_H hΔ₂_H hΔ_le_K hs_le_3
          hih₁.2.2.1 (fun _ => hih₁.2.1) hih₂.2.2.1 (fun _ => hih₂.2.1) hdrop_le
        have hcomb_unc : (H.uncolored χComb).card =
            (H₁.uncolored res₁.coloring).card + (H₂.uncolored res₂.coloring).card := hcomb.2
        have hdrop_unc : lamBefore = (H.uncolored χComb).card + u_drop := hdrop.2.1
        omega
      -- Extend-To branch
      set ext :=
        if lamBefore > lam0 then
          let eRes := multiExtendTo cuf col (choices path) H χDrop lam0
          (eRes.coloring, eRes.totalSteps, eRes.detSteps, eRes.randSteps, eRes.numIters)
        else
          (χDrop, 0, 0, 0, 0)
      set D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
      have hext_col : H.IsPartialColoring (H.maxDeg + H.maxMult) ext.1 ∧
          (H.uncolored ext.1).card ≤ lam0 ∧
          ext.2.1 = ext.2.2.1 + ext.2.2.2.1 ∧
          (lamBefore ≤ lam0 → ext.2.1 = 0) ∧
          (lam0 < lamBefore →
            (ext.2.2.1 : ℝ) ≤
              extendToDetBound D_dec cuf.constCuf mH H.maxDeg lamBefore lam0) := by
        unfold ext
        split_ifs with hgt
        · have hm102 := lemma_10_2_multi_model cuf col (choices path) hχDrop_col hlam0_pos
          refine ⟨hm102.1, hm102.2.1, rfl, fun hle => by omega, fun _ => hm102.2.2.2.2.2.1 hgt⟩
        · exact ⟨hχDrop_col, Nat.le_of_not_lt hgt, rfl, fun _ => rfl, fun hlt => absurd hlt hgt⟩
      -- Analysis depth step: `k = k' + 1`
      set k := eulerExactDepth B
      set k' := eulerExactDepth B'
      have hk_eq : k' + 1 = k := eulerExactDepth_step hB3
      -- Deterministic overhead bound
      set Cnode := eulerNodeConst ep.constEuler
      have hnode_det : sSplit + (12 * mH + 1) ≤ Cnode * (mH + 1) := by
        have hsp_steps : sSplit ≤ ep.constEuler * (mH + 1) := hsp.2.2.2.2.2.2.2.2
        have hdist : Cnode * (mH + 1) = ep.constEuler * (mH + 1) + 12 * mH + 12 := by
          unfold Cnode eulerNodeConst; ring
        omega
      have hdet_total : (sSplit + (12 * mH + 1)) + res₁.eulerDetSteps + res₂.eulerDetSteps ≤
          Cnode * ((k + 1) * mH + (2 ^ (k + 1) - 1)) := by
        have h1 := hih₁.2.2.2.1
        have h2 := hih₂.2.2.2.1
        have hpow_ge : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
        have hpow_eq : (k + 1) * mH + (2 ^ (k + 1) - 1) =
            (mH + 1) + ((k' + 1) * H₁.edges.card + (2 ^ (k' + 1) - 1)) +
              ((k' + 1) * H₂.edges.card + (2 ^ (k' + 1) - 1)) := by
          have hk1 : k + 1 = (k' + 1) + 1 := by omega
          rw [hk1, pow_succ]
          have h1' : ((k' + 1) + 1) * mH = mH + (k' + 1) * H₁.edges.card + (k' + 1) * H₂.edges.card := by
            rw [← hm_sum]; ring
          omega
        rw [hpow_eq, Nat.mul_add, Nat.mul_add]
        omega
      -- Subproblem list properties
      set sub : EulerSubproblem :=
        ⟨depth, mH, H.maxDeg, lamBefore, lam0, ext.2.1, ext.2.2.1, ext.2.2.2.1, ext.2.2.2.2⟩
      set subs := res₁.subproblems ++ res₂.subproblems ++ [sub]
      have hsubs_mem : ∀ s' ∈ subs,
          depth ≤ s'.depth ∧ s'.depth < depth + k ∧
          3 ≤ s'.ΔH ∧ s'.ΔH ≤ s'.mH ∧ s'.ΔH ≤ B ∧
          s'.lam0H = ceilDiv s'.mH s'.ΔH ∧
          s'.lamBefore ≤ 7 * s'.lam0H ∧
          s'.extendSteps = s'.extendDetSteps + s'.extendRandSteps ∧
          (s'.lamBefore ≤ s'.lam0H → s'.extendSteps = 0) ∧
          (s'.lam0H < s'.lamBefore →
            (s'.extendDetSteps : ℝ) ≤
              extendToDetBound D_dec cuf.constCuf s'.mH s'.ΔH s'.lamBefore s'.lam0H) := by
        intro s' hs'
        simp only [subs, List.mem_append, List.mem_singleton] at hs'
        rcases hs' with (h1 | h2) | rfl
        · have hp := hih₁.2.2.2.2.1 s' h1
          exact ⟨by omega, by omega, hp.2.2.1, hp.2.2.2.1, le_trans hp.2.2.2.2.1 hB'_lt.le,
            hp.2.2.2.2.2⟩
        · have hp := hih₂.2.2.2.2.1 s' h2
          exact ⟨by omega, by omega, hp.2.2.1, hp.2.2.2.1, le_trans hp.2.2.2.2.1 hB'_lt.le,
            hp.2.2.2.2.2⟩
        · exact ⟨le_rfl, by dsimp only [sub]; omega, hΔ3, hΔm, hB, rfl, hlamBefore_le,
            hext_col.2.2.1, hext_col.2.2.2.1, hext_col.2.2.2.2⟩
      -- Level sums and counts
      have hlevels : ∀ j < k,
          ((subs.filter (fun s' => s'.depth == depth + j)).map (·.mH)).sum ≤ mH ∧
          (subs.filter (fun s' => s'.depth == depth + j)).length ≤ 2 ^ j := by
        intro j hj
        cases j with
        | zero =>
          have hf1 : res₁.subproblems.filter (fun s' => s'.depth == depth) = [] := by
            rw [List.filter_eq_nil_iff]
            intro s' hs'
            have hp := (hih₁.2.2.2.2.1 s' hs').1
            simp only [beq_iff_eq]; omega
          have hf2 : res₂.subproblems.filter (fun s' => s'.depth == depth) = [] := by
            rw [List.filter_eq_nil_iff]
            intro s' hs'
            have hp := (hih₂.2.2.2.2.1 s' hs').1
            simp only [beq_iff_eq]; omega
          simp only [Nat.add_zero, subs, List.filter_append, hf1, hf2, List.nil_append,
            List.filter_cons, List.filter_nil, sub, beq_self_eq_true, ↓reduceIte,
            List.map_singleton, List.sum_singleton, List.length_singleton, pow_zero, le_refl,
            and_self]
        | succ j' =>
          have hj' : j' < k' := by omega
          have hdj : depth + (j' + 1) = (depth + 1) + j' := by omega
          rw [hdj]
          have hsub_ne : (sub.depth == (depth + 1) + j') = false := by
            simp only [sub, beq_eq_false_iff_ne]; omega
          have hl1 := hih₁.2.2.2.2.2.1 j' hj'
          have hl2 := hih₂.2.2.2.2.2.1 j' hj'
          have hfilt : subs.filter (fun s' => s'.depth == (depth + 1) + j') =
              res₁.subproblems.filter (fun s' => s'.depth == (depth + 1) + j') ++
              res₂.subproblems.filter (fun s' => s'.depth == (depth + 1) + j') := by
            simp [subs, List.filter_append, hsub_ne]
          rw [hfilt, List.map_append, List.sum_append, List.length_append]
          refine ⟨by omega, ?_⟩
          rw [pow_succ, Nat.mul_two]
          omega
      -- `S_α` and `S_ratio` tree-sum induction
      have hrange_shift : (∑ j ∈ Finset.range k, 2 ^ j * deltaHat B j) =
          B + 2 * (∑ j ∈ Finset.range k', 2 ^ j * deltaHat B' j) := by
        rw [← hk_eq, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, deltaHat_zero]
        rw [add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← deltaHat_shift B j, pow_succ']
        ring
      have hα_split : subproblemsAlphaSum C4 subs =
          subproblemsAlphaSum C4 res₁.subproblems + subproblemsAlphaSum C4 res₂.subproblems +
            eulerAlpha C4 mH := by
        simp only [subproblemsAlphaSum, subs, sub, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
      have hα_hi : subproblemsAlphaSum C4 subs ≤ (C4 : ℝ) * (k : ℝ) * (mH : ℝ) := by
        rw [hα_split]
        have h1 := hih₁.2.2.2.2.2.2.1
        have h2 := hih₂.2.2.2.2.2.2.1
        have hkR : (k : ℝ) = (k' : ℝ) + 1 := by exact_mod_cast hk_eq.symm
        have hmR : (H₁.edges.card : ℝ) + (H₂.edges.card : ℝ) = (mH : ℝ) := by
          exact_mod_cast hm_sum
        unfold eulerAlpha
        have heq : (C4 : ℝ) * (k : ℝ) * (mH : ℝ) =
            (C4 : ℝ) * (k' : ℝ) * (H₁.edges.card : ℝ) +
            (C4 : ℝ) * (k' : ℝ) * (H₂.edges.card : ℝ) + (C4 : ℝ) * (mH : ℝ) := by
          rw [hkR, ← hmR]; ring
        linarith
      have hratio_split : subproblemsRatioSum C4 subs =
          subproblemsRatioSum C4 res₁.subproblems + subproblemsRatioSum C4 res₂.subproblems +
            2 * (eulerAlpha C4 mH / eulerBeta mH H.maxDeg) := by
        simp only [subproblemsRatioSum, subs, sub, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
        ring
      have hratio_hi : subproblemsRatioSum C4 subs ≤
          400 * (C4 : ℝ) * ((∑ j ∈ Finset.range k, 2 ^ j * deltaHat B j : ℕ) : ℝ) := by
        rw [hratio_split, hrange_shift]
        have h1 := hih₁.2.2.2.2.2.2.2
        have h2 := hih₂.2.2.2.2.2.2.2
        have hroot := (euler_ratio_bounds hC4 hm_pos (by omega : 1 ≤ H.maxDeg) hB).2
        have hBR : (H.maxDeg : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have hC4_nn : (0 : ℝ) ≤ (C4 : ℝ) := Nat.cast_nonneg _
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith
      exact ⟨hext_col.1, hext_col.2.1, fun h => absurd h hbase, hdet_total, hsubs_mem, hlevels,
        hα_hi, hratio_hi⟩

/-- **Lemma A.10 (`multiEulerColor`, `vizing-for-multi.tex:113-116`) — Full model specification.**

Given any loopless multigraph `G` with `m = G.edges.card` edges, `Δ = G.maxDeg`, and
`μ = G.maxMult`:
1. **Correctness:** `res.coloring` is a proper partial `(Δ + μ)`-edge coloring leaving at most
   `⌈m / Δ⌉` uncolored edges (and `0` uncolored edges if `Δ ≤ 2`, which includes `m = 0`).
2. **Base case (`Δ ≤ 2`):** `res.subproblems = []` and
   `res.totalSteps = res.eulerDetSteps ≤ 10 * m + 1`.
3. **Recursive case (`Δ ≥ 3`, whence `Δ ≤ m` automatically):**
   With analysis depth bound `D = eulerExactDepth Δ` (`1 ≤ D ≤ ⌈log₂ Δ⌉`),
   `D_dec = multiExtendDecayDenom cuf.cufDenom col.colorDenom`, and
   `C₄ = eulerConstC4Gen cuf.cufDenom D_dec cuf.constCuf (colorUFansConstUf col.constAct col.constIter col.constSucc)`:
   - `res.subproblems` is nonempty;
   - Every internal subproblem `sub ∈ res.subproblems` has `sub.depth < D`, `3 ≤ sub.ΔH ≤ sub.mH`,
     `sub.ΔH ≤ Δ`, `sub.lam0H = ⌈sub.mH / sub.ΔH⌉`, `sub.lamBefore ≤ 7 * sub.lam0H`, and
     `1 / (400 C₄ Δ) ≤ β_H / (2 α_H)`;
   - For every level `d < D`: total edges across level `d` is `≤ m`, and at most `2 ^ d`
     subproblems exist at level `d`;
   - Deterministic overhead: `res.eulerDetSteps ≤ 6 * eulerNodeConst ep.constEuler * D * m`;
   - Tree sums for Proposition 10.3 (`lemma_A_10_tail`):
     `S_α ≤ C₄ · D · m` and `S_ratio ≤ 1200 · C₄ · D · m`.

Departure from the paper: `vizing-for-multi.tex:107-108` claims a plain Euler partition achieves
`Δ(Gᵢ) ≤ ⌈Δ/2⌉` and `μ(Gᵢ) ≤ ⌈μ/2⌉`; using `MultiEulerPartitionAlgo` (pairing parallel edges first
to get `μ(Gᵢ) ≤ ⌈μ/2⌉`, with `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1`), `multiEulerColor` stops at `Δ(H) ≤ 2` and
uncolors the `s ≤ 3` smallest classes. See `corrections/paper.md`, "The Euler partition, the
degree bound" and "The Euler partition of a multigraph". -/
theorem lemma_A_10_model (ep : MultiEulerPartitionAlgo V E) (cuf : MultiConstructUFansAlgo V E)
    (col : MultiColorUFansAlgo V E) (choices : List Bool → ℕ → col.Choice) (G : EdgeGraph V E) :
    let res := multiEulerColor ep cuf col choices G
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let D := eulerExactDepth Δ
    let D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
    let C4 := eulerConstC4Gen cuf.cufDenom D_dec cuf.constCuf
      (colorUFansConstUf col.constAct col.constIter col.constSucc)
    let Cnode := eulerNodeConst ep.constEuler
    G.IsPartialColoring (Δ + μ) res.coloring ∧
    (G.uncolored res.coloring).card ≤ ceilDiv m Δ ∧
    (Δ ≤ 2 →
      (G.uncolored res.coloring).card = 0 ∧
      res.subproblems = [] ∧
      res.totalSteps ≤ 10 * m + 1) ∧
    (3 ≤ Δ →
      1 ≤ D ∧ D ≤ Nat.clog 2 Δ ∧
      res.subproblems ≠ [] ∧
      (∀ sub ∈ res.subproblems,
        sub.depth < D ∧ 3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
        sub.lam0H = ceilDiv sub.mH sub.ΔH ∧
        sub.lamBefore ≤ 7 * sub.lam0H ∧
        1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤
          eulerBeta sub.mH sub.ΔH / (2 * eulerAlpha C4 sub.mH)) ∧
      (∀ d < D,
        ((res.subproblems.filter (fun s => s.depth == d)).map (·.mH)).sum ≤ m ∧
        (res.subproblems.filter (fun s => s.depth == d)).length ≤ 2 ^ d) ∧
      res.eulerDetSteps ≤ 6 * Cnode * D * m ∧
      subproblemsAlphaSum C4 res.subproblems ≤ (C4 : ℝ) * (D : ℝ) * (m : ℝ) ∧
      subproblemsRatioSum C4 res.subproblems ≤ 1200 * (C4 : ℝ) * (D : ℝ) * (m : ℝ)) := by
  set res := multiEulerColor ep cuf col choices G
  set m := G.edges.card
  set Δ := G.maxDeg
  set μ := G.maxMult
  set D := eulerExactDepth Δ
  set D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
  have hD_dec : 2 ≤ D_dec := two_le_multiExtendDecayDenom cuf.cufDenom col.colorDenom
  set C4 := eulerConstC4Gen cuf.cufDenom D_dec cuf.constCuf
    (colorUFansConstUf col.constAct col.constIter col.constSucc)
  set Cnode := eulerNodeConst ep.constEuler
  have hC4_pos : 1 ≤ C4 := eulerConstC4Gen_pos hD_dec
  have hrec := multiEulerColorRec_spec ep cuf col choices C4 hC4_pos Δ 0 [] G le_rfl
  dsimp only at hrec
  change G.IsPartialColoring (Δ + μ) res.coloring ∧
    (G.uncolored res.coloring).card ≤ ceilDiv m Δ ∧
    (Δ ≤ 2 → (G.uncolored res.coloring).card = 0) ∧
    res.eulerDetSteps ≤ Cnode * ((D + 1) * m + (2 ^ (D + 1) - 1)) ∧
    (∀ sub ∈ res.subproblems,
      0 ≤ sub.depth ∧ sub.depth < 0 + D ∧
      3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
      sub.lam0H = ceilDiv sub.mH sub.ΔH ∧
      sub.lamBefore ≤ 7 * sub.lam0H ∧
      sub.extendSteps = sub.extendDetSteps + sub.extendRandSteps ∧
      (sub.lamBefore ≤ sub.lam0H → sub.extendSteps = 0) ∧
      (sub.lam0H < sub.lamBefore →
        (sub.extendDetSteps : ℝ) ≤
          extendToDetBound D_dec cuf.constCuf sub.mH sub.ΔH sub.lamBefore sub.lam0H)) ∧
    (∀ j < D,
      ((res.subproblems.filter (fun s => s.depth == 0 + j)).map (·.mH)).sum ≤ m ∧
      (res.subproblems.filter (fun s => s.depth == 0 + j)).length ≤ 2 ^ j) ∧
    subproblemsAlphaSum C4 res.subproblems ≤ (C4 : ℝ) * (D : ℝ) * (m : ℝ) ∧
    subproblemsRatioSum C4 res.subproblems ≤
      400 * (C4 : ℝ) * ((∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j : ℕ) : ℝ) at hrec
  refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
  · -- Base case `Δ ≤ 2`
    intro hbase
    have hres_eq : res = ⟨(baseCaseColorK G (G.maxDeg + G.maxMult)).1,
        (baseCaseColorK G (G.maxDeg + G.maxMult)).2, []⟩ := by
      unfold res multiEulerColor multiEulerColorRec
      exact dite_eq_left_of_eq_true (eq_true hbase)
    have hκ_base : G.edges.Nonempty → G.maxDeg + 1 ≤ G.maxDeg + G.maxMult := fun hne =>
      Nat.add_le_add_left (G.one_le_maxMult_of_nonempty hne) G.maxDeg
    have hbc := baseCaseColorK_spec hbase hκ_base
    rw [hres_eq]
    refine ⟨hbc.2.1, rfl, ?_⟩
    simp only [EulerColorResult.totalSteps, EulerColorResult.totalExtendSteps, List.map_nil,
      List.sum_nil, Nat.add_zero]
    exact hbc.2.2
  · -- Recursive case `3 ≤ Δ`
    intro hΔ3
    have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
    have hD_pos : 1 ≤ D := eulerExactDepth_pos hΔ3
    have hD_clog : D ≤ Nat.clog 2 Δ := eulerExactDepth_le_clog hΔ3
    have hsum_lvl : ∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j ≤ 3 * D * Δ :=
      sum_level_deltaHat_le hΔ3
    have hsum_lvl_m : ∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j ≤ 3 * D * m :=
      le_trans hsum_lvl (Nat.mul_le_mul_left (3 * D) hΔm)
    have hsubs_ne : res.subproblems ≠ [] := by
      have hnot : ¬ (G.maxDeg ≤ 2) := by omega
      unfold res multiEulerColor multiEulerColorRec
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      dsimp only
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hdet : res.eulerDetSteps ≤ 6 * Cnode * D * m := by
      have hdet0 := hrec.2.2.2.1
      have h2pow : 2 ^ (D + 1) - 1 ≤ 4 * m := by
        have h2D : 2 ^ D ≤ 2 * (Δ - 2) := two_pow_eulerExactDepth_le hΔ3
        rw [pow_succ]
        omega
      have hinner : (D + 1) * m + (2 ^ (D + 1) - 1) ≤ 6 * D * m := by
        have h1 : (D + 1) * m = D * m + m := Nat.succ_mul D m
        have h2 : m ≤ D * m := by simpa using Nat.mul_le_mul_right m hD_pos
        have h3 : 4 * m ≤ 4 * (D * m) := Nat.mul_le_mul_left 4 h2
        have h4 : 6 * D * m = D * m + D * m + 4 * (D * m) := by ring
        omega
      calc res.eulerDetSteps ≤ Cnode * ((D + 1) * m + (2 ^ (D + 1) - 1)) := hdet0
        _ ≤ Cnode * (6 * D * m) := Nat.mul_le_mul_left Cnode hinner
        _ = 6 * Cnode * D * m := by ring
    have hratio_hi : subproblemsRatioSum C4 res.subproblems ≤
        1200 * (C4 : ℝ) * (D : ℝ) * (m : ℝ) := by
      have h1 := hrec.2.2.2.2.2.2.2
      have h2 : ((∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j : ℕ) : ℝ) ≤
          3 * (D : ℝ) * (m : ℝ) := by exact_mod_cast hsum_lvl_m
      have hC4_nn : (0 : ℝ) ≤ (C4 : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨hD_pos, hD_clog, hsubs_ne, ?_, ?_, hdet, hrec.2.2.2.2.2.2.1, hratio_hi⟩
    · intro sub hsub
      have hp := hrec.2.2.2.2.1 sub hsub
      have hm_sub : 1 ≤ sub.mH := by omega
      have hrat := (euler_ratio_bounds hC4_pos hm_sub (by omega : 1 ≤ sub.ΔH) hp.2.2.2.2.1).1
      exact ⟨by simpa using hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hrat⟩
    · intro d hd
      simpa using hrec.2.2.2.2.2.1 d hd

/-- Bridge on `EdgeGraph.ofEdgeList es hloop`: `multiEulerColor` yields a partial
`(multiMaxDegree es + maxEdgeMultiplicity es)`-edge coloring leaving at most
`⌈es.length / multiMaxDegree es⌉` uncolored edges (matching `SmallDegreeMultigraphEdgeColoringStatement`). -/
theorem lemma_A_10_ofEdgeList {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (ep : MultiEulerPartitionAlgo (Fin n) (Fin es.length))
    (cuf : MultiConstructUFansAlgo (Fin n) (Fin es.length))
    (col : MultiColorUFansAlgo (Fin n) (Fin es.length))
    (choices : List Bool → ℕ → col.Choice) :
    let G := EdgeGraph.ofEdgeList es hloop
    let res := multiEulerColor ep cuf col choices G
    G.IsPartialColoring (multiMaxDegree es + maxEdgeMultiplicity es) res.coloring ∧
    (G.uncolored res.coloring).card ≤ ceilDiv es.length (multiMaxDegree es) := by
  intro G res
  have h := lemma_A_10_model ep cuf col choices G
  have hΔ : G.maxDeg = multiMaxDegree es := EdgeGraph.maxDeg_ofEdgeList es hloop
  have hμ : G.maxMult = maxEdgeMultiplicity es := EdgeGraph.maxMult_ofEdgeList es hloop
  have hm : G.edges.card = es.length := by simp [G, EdgeGraph.ofEdgeList]
  refine ⟨?_, ?_⟩
  · rw [← hΔ, ← hμ]; exact h.1
  · have h2 : (G.uncolored res.coloring).card ≤ ceilDiv G.edges.card G.maxDeg := h.2.1
    rwa [hm, hΔ] at h2

end MultiEulerColorModel

/-! ### Lemma A.10 tail bound and w.h.p. arithmetic (for Corollary C.1, part 2) -/

/-- Explicit time constant for multigraph `Euler-Color` (`C_eul := 6 * C_node + 2402 * C₄`) such
that `eulerT0 ≤ C_eul · m · (log₂ Δ + 1)`. -/
def multiEulerTotalConst (cufDenom D_dec constEuler constCuf constAct constIter constSucc : ℕ) : ℕ :=
  6 * eulerNodeConst constEuler +
    2402 * eulerConstC4Gen cufDenom D_dec constCuf (colorUFansConstUf constAct constIter constSucc)

theorem multiEulerT0_le_const_mul_log2
    {cufDenom D_dec constEuler constCuf constAct constIter constSucc m Δ : ℕ}
    (hΔ : 3 ≤ Δ) {Tdet Sα Sratio : ℝ}
    (hTdet : Tdet ≤ (6 * eulerNodeConst constEuler : ℕ) * (eulerExactDepth Δ : ℝ) * (m : ℝ))
    (hSα : Sα ≤
      (eulerConstC4Gen cufDenom D_dec constCuf
        (colorUFansConstUf constAct constIter constSucc) : ℝ) *
        (eulerExactDepth Δ : ℝ) * (m : ℝ))
    (hSratio : Sratio ≤
      1200 * (eulerConstC4Gen cufDenom D_dec constCuf
        (colorUFansConstUf constAct constIter constSucc) : ℝ) *
        (eulerExactDepth Δ : ℝ) * (m : ℝ)) :
    eulerT0 (eulerConstC4Gen cufDenom D_dec constCuf
        (colorUFansConstUf constAct constIter constSucc))
        m Δ Tdet Sα Sratio ≤
      (multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc : ℝ) *
        (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) :=
  eulerT0_le hΔ hTdet hSα hSratio

/-- **Lemma A.10 tail bound (`vizing-for-multi.tex:113-116`) via stochastic domination and
Proposition 10.3 (`Vizing.proposition_10_3_of_condTail`).**

Departure from the paper:
1. As in Lemma 10.4 (`logn.tex:125-135`), subproblem runtimes are dependent, so we dominate their
   sum by independent variables before applying Proposition 10.3 via
   `Vizing.proposition_10_3_of_condTail`. See `corrections/paper.md`, "Lemma 10.4, independence".
2. The paper claims `O(m log Δ)` w.h.p. unconditionally, which fails when `m` is small next to `n`;
   exposing this parameterized tail bound yields `O(d m log Δ)` w.h.p. when `n ≤ 2 m`. See
   `corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_A_10_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C4 m Δ : ℕ} (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α i ≤ X i ω}) ≤ μ.real A * Real.exp (-δ' * β i))
    {δ : ℝ} (hδ : 0 < δ) :
    let Sα := ∑ i, α i
    let Sratio := 2 * ∑ i, α i / β i
    let T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
    μ.real {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω} ≤
      Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) :=
  lemma_10_4_tail ℱ hC4 hΔ hTdet hX_meas hα hβ hratio htail hδ

/-- **Lemma A.10 high-probability arithmetic (for all loopless multigraphs without isolated
vertices `n ≤ 2 m`, including `n = 2, 3`, for Corollary C.1, part 2):**
setting `δ := 800 * (d + 2)` yields failure probability at most `((max n 2) ^ (d + 2))⁻¹` within
`3204 · C_eul · (d + 2) · (m · (Nat.log 2 Δ + 1) + 1)` steps.

Departure from the paper: The paper's `O(m log Δ)` w.h.p. claim (`logn.tex:112-115, 145-146`;
`vizing-for-multi.tex:113-116`) fails when `m` is small next to `n`; this lemma requires the
no-isolated-vertex bound `n ≤ 2 m` so that the exponent `m log₂ Δ / Δ` yields `((max n 2)^(d+2))⁻¹`.
See `corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_A_10_whp_arith {C_eul n m Δ d : ℕ}
    (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m)
    {T₀ : ℝ} (hT₀ : T₀ ≤ (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    let δ := (800 * (d + 2) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    (1 + δ) * (2 * T₀) ≤
      ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) :=
  lemma_10_4_no_isolated_whp_arith_all hΔ hΔm hnm hT₀

/-- **Lemma A.10 high-probability bound in `ℝ≥0∞` (Corollary C.1, part 2 shape):**
combines `lemma_A_10_tail` (domination + independent Proposition 10.3) and `lemma_A_10_whp_arith`
for any loopless multigraph with no isolated vertices (`n ≤ 2 m`, `3 ≤ Δ ≤ m`) and any `d : ℕ`,
yielding `1 - (max n 2)^{-(d + 2)} ≤ μ {ω | T_det + ∑ X_i ≤ K · (m · (log₂ Δ + 1) + 1)}`
with `K = 3204 · C_eul · (d + 2)`.

Departure from the paper:
1. Obtaining `O(d m log Δ)` w.h.p. requires the no-isolated-vertex hypothesis `n ≤ 2 m`, since the
   paper's unconditional `O(m log Δ)` w.h.p. claim fails when `m ≪ n`. See `corrections/paper.md`,
   "Lemma 10.4, small `m`".
2. Subproblem runtimes are dependent, so `lemma_A_10_tail` applies stochastic domination before
   independent Proposition 10.3. See `corrections/paper.md`, "Lemma 10.4, independence". -/
theorem lemma_A_10_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C_eul C4 n m Δ d : ℕ}
    (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α i ≤ X i ω}) ≤ μ.real A * Real.exp (-δ' * β i))
    (hT₀ : eulerT0 C4 m Δ Tdet (∑ i, α i) (2 * ∑ i, α i / β i) ≤
      (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | Tdet + ∑ i, X i ω ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} := by
  set Sα := ∑ i, α i
  set Sratio := 2 * ∑ i, α i / β i
  set T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
  have harith := lemma_A_10_whp_arith (C_eul := C_eul) (d := d) hΔ hΔm hnm hT₀
  set δ := (800 * (d + 2) : ℝ)
  have htail_bound := lemma_A_10_tail ℱ (m := m) hC4 hΔ hTdet hX_meas hα hβ hratio htail harith.1
  have hbad_real : μ.real {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω} ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
    htail_bound.trans harith.2.1
  have hsub : ({ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω})ᶜ ⊆
      {ω | Tdet + ∑ i, X i ω ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact le_trans hω.le harith.2.2
  exact prob_ge_one_sub_of_measureReal_compl_le (μ := μ) (n := n) (d := d + 2)
    ((measureReal_mono (Set.compl_subset_compl.mpr hsub) (measure_ne_top μ _)).trans
      (by simpa [compl_compl] using hbad_real))

end Vizing
