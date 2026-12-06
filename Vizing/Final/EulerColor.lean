module

public import Vizing.Final.ExtendTo
public import Vizing.Final.EulerColorArith
public import Vizing.Final.EulerHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model of `Euler-Color` (Lemma 10.4, Section 10)

This file formalizes the recursive Euler-partition algorithm `Euler-Color(H)` of Lemma 10.4
(`logn.tex:112-148`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and
T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3) as a Lean model parameterized
by `EulerPartitionAlgo`, `ConstructUFansAlgo`, and `ColorUFansAlgo`:

* `EulerSubproblem`, `EulerColorResult`, `eulerColorRec`, `eulerColor`: line-by-line recursive
  model of `Euler-Color(H)` using each subproblem's own `H.maxDeg` and `H.maxDeg + 1` colors
  (no degree-bound parameter in the algorithm), stopping at `H.maxDeg ≤ 2` with the greedy
  coloring, combining child colorings, uncoloring the `s ≤ 3` smallest classes, and running
  `Extend-To` down to `λ₀(H) = ⌈m(H) / Δ(H)⌉`. Subproblems are recorded in post-order (children
  before parent), matching execution order.
* `lemma_10_4_model`: proves correctness (proper `(G.maxDeg + 1)`-edge coloring leaving at most
  `⌈m / Δ⌉` uncolored edges, and `0` when `Δ ≤ 2`), recursion depth bounded by
  `D = eulerExactDepth Δ ≤ ⌈log₂ Δ⌉` (using `deltaHat` only in the analysis), level edge-count
  sums `≤ m`, level subproblem counts `≤ 2 ^ d`, deterministic overhead `O(D · m)`, and the
  exact `S_α`, `S_ratio`, and `min β_H / (2 α_H)` bounds required by `lemma_10_4_tail`.
  (The paper's "(exactly) `m / Δ`" uncolored edges at `logn.tex:113` is formalized as at most
  `⌈m / Δ⌉`.)

Departure from the paper: `logn.tex:118-120` claims Euler partition gives `Δ(Gᵢ) ≤ ⌈Δ / 2⌉` and
uncolors two classes; standard Euler partition gives `Δ(Gᵢ) ≤ ⌊Δ / 2⌋ + 1`, so we stop at
`Δ(H) ≤ 2` (greedy `(Δ(H) + 1)`-coloring) and uncolor the `s ≤ 3` smallest color classes, with
`Δ̂_d` used only in the depth and level-sum analysis. See `corrections/paper.md`, "The Euler
partition, the degree bound".
-/

@[expose] public section

open Real Finset
open scoped BigOperators

namespace Vizing

/-! ### Full recursive model `Euler-Color` (Lemma 10.4) -/

/-- Execution record of one internal subproblem `H` (`H.maxDeg ≥ 3`) in `Euler-Color`. -/
structure EulerSubproblem where
  depth : ℕ
  mH : ℕ
  ΔH : ℕ
  lamBefore : ℕ
  lam0H : ℕ
  extendSteps : ℕ
  extendDetSteps : ℕ
  extendRandSteps : ℕ
  extendIters : ℕ

/-- Result of running `Euler-Color(H)`. -/
structure EulerColorResult (E : Type*) where
  coloring : E → Option ℕ
  eulerDetSteps : ℕ
  subproblems : List EulerSubproblem

namespace EulerColorResult

variable {E : Type*}

/-- Total `Extend-To` steps across all internal subproblems. -/
def totalExtendSteps (r : EulerColorResult E) : ℕ :=
  (r.subproblems.map (·.extendSteps)).sum

/-- Total model steps of `Euler-Color` (`T_det + ∑ X_H`). -/
def totalSteps (r : EulerColorResult E) : ℕ :=
  r.eulerDetSteps + r.totalExtendSteps

end EulerColorResult

section EulerColorModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Per-node deterministic overhead constant `C_node := ep.constEuler + 12` covering Euler
partition (`≤ ep.constEuler * (m + 1)`), base case (`≤ 10 * m + 1`), or combine + uncolor +
relabel + DS init/cleanup (`≤ 12 * m + 1`). -/
def eulerNodeConst (constEuler : ℕ) : ℕ := constEuler + 12

/-- **Recursive model of `Euler-Color(H)` (Lemma 10.4, `logn.tex:117-122`).**

Each subproblem `H` uses its own maximum degree `H.maxDeg` and `H.maxDeg + 1` colors.
Terminates by strong recursion on `H.maxDeg`, since for `H.maxDeg ≥ 3` each half `Hᵢ` satisfies
`Hᵢ.maxDeg ≤ H.maxDeg / 2 + 1 < H.maxDeg`. Random choices are indexed by `(path : List Bool)`
(the root-to-node path in the binary recursion tree) and iteration index `ℕ`. Subproblems are
recorded in post-order (children before parent), matching execution order. -/
noncomputable def eulerColorRec (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E) (choices : List Bool → ℕ → col.Choice)
    (depth : ℕ) (path : List Bool) (H : EdgeGraph V E) : EulerColorResult E :=
  if hbase : H.maxDeg ≤ 2 then
    let bc := baseCaseColor H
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
      have hle : H₁.maxDeg ≤ H.maxDeg / 2 + 1 := hspec.2.2.1 h₁
      omega
    have _hdec₂ : H₂.maxDeg < H.maxDeg := by
      have hle : H₂.maxDeg ≤ H.maxDeg / 2 + 1 := hspec.2.2.2.1 h₂
      omega
    let res₁ := eulerColorRec ep cuf col choices (depth + 1) (false :: path) H₁
    let res₂ := eulerColorRec ep cuf col choices (depth + 1) (true :: path) H₂
    let χComb := combineColorings E₁ (H₁.maxDeg + 1) res₁.coloring res₂.coloring
    let K := (H₁.maxDeg + 1) + (H₂.maxDeg + 1)
    let s := K - (H.maxDeg + 1)
    let χDrop := uncolorAndRelabel H χComb K s
    let mH := H.edges.card
    let lamBefore := (H.uncolored χDrop).card
    let lam0 := ceilDiv mH H.maxDeg
    let sCombOverhead := 12 * mH + 1
    let nodeDet := sSplit + sCombOverhead
    let ext :=
      if lamBefore > lam0 then
        let eRes := extendTo cuf col (choices path) H χDrop lam0
        (eRes.coloring, eRes.totalSteps, eRes.detSteps, eRes.randSteps, eRes.numIters)
      else
        (χDrop, 0, 0, 0, 0)
    let sub : EulerSubproblem :=
      ⟨depth, mH, H.maxDeg, lamBefore, lam0, ext.2.1, ext.2.2.1, ext.2.2.2.1, ext.2.2.2.2⟩
    ⟨ext.1, nodeDet + res₁.eulerDetSteps + res₂.eulerDetSteps,
      res₁.subproblems ++ res₂.subproblems ++ [sub]⟩
termination_by H.maxDeg

/-- Top-level `Euler-Color(G)` starting at depth `0` and root path `[]`.

Departure from the paper: `logn.tex:118-120` assumes Euler partition gives `Δ(Gᵢ) ≤ ⌈Δ / 2⌉` and
uncolors two color classes, which fails on odd-edge even-degree graphs such as `K₃`; because Euler
partition gives `Δ(Gᵢ) ≤ ⌊Δ / 2⌋ + 1`, `eulerColor` stops at `Δ(H) ≤ 2` (greedy coloring) and
uncolors the `s ≤ 3` smallest color classes. See `corrections/paper.md`, "The Euler partition,
the degree bound". -/
noncomputable def eulerColor (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E) (choices : List Bool → ℕ → col.Choice)
    (G : EdgeGraph V E) : EulerColorResult E :=
  eulerColorRec ep cuf col choices 0 [] G

/-! ### Tree sums over `List EulerSubproblem` -/

/-- Total `α_H = C₄ · m(H)` across a list of subproblems. -/
def subproblemsAlphaSum (C4 : ℕ) (subs : List EulerSubproblem) : ℝ :=
  (subs.map fun s => eulerAlpha C4 s.mH).sum

/-- Total `2 * (α_H / β_H)` across a list of subproblems. -/
noncomputable def subproblemsRatioSum (C4 : ℕ) (subs : List EulerSubproblem) : ℝ :=
  2 * (subs.map fun s => eulerAlpha C4 s.mH / eulerBeta s.mH s.ΔH).sum

/-- Strong-induction invariant for `eulerColorRec`, parameterized by an analysis-only degree
upper bound `B ≥ H.maxDeg` (`deltaHat B j` bounds node degrees at relative depth `j`). -/
private theorem eulerColorRec_spec (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E) (choices : List Bool → ℕ → col.Choice) (C4 : ℕ) (hC4 : 1 ≤ C4) :
    ∀ (B : ℕ) (depth : ℕ) (path : List Bool) (H : EdgeGraph V E),
      H.IsSimple →
      H.maxDeg ≤ B →
      let res := eulerColorRec ep cuf col choices depth path H
      let k := eulerExactDepth B
      let mH := H.edges.card
      let Cnode := eulerNodeConst ep.constEuler
      let D_dec := 18 * col.colorDenom
      H.IsPartialColoring (H.maxDeg + 1) res.coloring ∧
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
    intro depth path H hsimp hB
    unfold eulerColorRec
    by_cases hbase : H.maxDeg ≤ 2
    · -- Base case: `H.maxDeg ≤ 2`
      rw [dite_eq_left_of_eq_true (eq_true hbase)]
      dsimp only
      have hbc := baseCaseColor_spec hbase
      set k := eulerExactDepth B
      set mH := H.edges.card
      set Cnode := eulerNodeConst ep.constEuler
      have hdet : (baseCaseColor H).2 ≤ Cnode * ((k + 1) * mH + (2 ^ (k + 1) - 1)) := by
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
      have hΔ₁_H : H₁.maxDeg ≤ H.maxDeg / 2 + 1 := hsp.2.2.1 h₁
      have hΔ₂_H : H₂.maxDeg ≤ H.maxDeg / 2 + 1 := hsp.2.2.2.1 h₂
      have hΔ_sum : H.maxDeg ≤ H₁.maxDeg + H₂.maxDeg :=
        EdgeGraph.maxDeg_le_add_of_partition hdisj hunion h₁ h₂
      have hB₁ : H₁.maxDeg ≤ B' :=
        le_trans hΔ₁_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hB₂ : H₂.maxDeg ≤ B' :=
        le_trans hΔ₂_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hih₁ := ih B' hB'_lt (depth + 1) (false :: path) H₁ (hsimp.restrict E₁ h₁) hB₁
      have hih₂ := ih B' hB'_lt (depth + 1) (true :: path) H₂ (hsimp.restrict E₂ h₂) hB₂
      set res₁ := eulerColorRec ep cuf col choices (depth + 1) (false :: path) H₁
      set res₂ := eulerColorRec ep cuf col choices (depth + 1) (true :: path) H₂
      -- Combine & uncolor
      set χComb := combineColorings E₁ (H₁.maxDeg + 1) res₁.coloring res₂.coloring
      have hcomb := combineColorings_spec hdisj hunion h₁ h₂ hih₁.1 hih₂.1
      set K := (H₁.maxDeg + 1) + (H₂.maxDeg + 1)
      set s := K - (H.maxDeg + 1)
      have hK_eq : K = H₁.maxDeg + H₂.maxDeg + 2 := by unfold K; omega
      have hs_le_K : s ≤ K := by omega
      have hK_sub_s : K - s = H.maxDeg + 1 := by omega
      set χDrop := uncolorAndRelabel H χComb K s
      have hdrop := uncolorAndRelabel_spec hcomb.1 hs_le_K
      have hχDrop_col : H.IsPartialColoring (H.maxDeg + 1) χDrop := by
        rw [← hK_sub_s]; exact hdrop.1
      set mH := H.edges.card
      set lamBefore := (H.uncolored χDrop).card
      set lam0 := ceilDiv mH H.maxDeg
      have hlam0_pos : 1 ≤ lam0 := ceilDiv_pos hm_pos (by omega)
      have hlamBefore_le : lamBefore ≤ 7 * lam0 := by
        set u_drop := ∑ c ∈ pickSmallest (fun c => (H.colorClass χComb c).card) s (Finset.Icc 1 K),
          (H.colorClass χComb c).card
        have hdrop' : (H₁.maxDeg + H₂.maxDeg + 2) * u_drop ≤
            (H₁.maxDeg + H₂.maxDeg + 2 - (H.maxDeg + 1)) * mH := by
          have := hdrop.2.2
          rwa [← hK_eq]
        have heb := euler_uncolored_bound hm_pos hΔ3 hm_sum hΔ_sum hΔ₁_H hΔ₂_H
          hih₁.2.2.1 (fun _ => hih₁.2.1) hih₂.2.2.1 (fun _ => hih₂.2.1) hdrop'
        have hcomb_unc : (H.uncolored χComb).card =
            (H₁.uncolored res₁.coloring).card + (H₂.uncolored res₂.coloring).card := hcomb.2
        have hdrop_unc : lamBefore = (H.uncolored χComb).card + u_drop := hdrop.2.1
        omega
      -- Extend-To branch
      set ext :=
        if lamBefore > lam0 then
          let eRes := extendTo cuf col (choices path) H χDrop lam0
          (eRes.coloring, eRes.totalSteps, eRes.detSteps, eRes.randSteps, eRes.numIters)
        else
          (χDrop, 0, 0, 0, 0)
      have hext_col : H.IsPartialColoring (H.maxDeg + 1) ext.1 ∧
          (H.uncolored ext.1).card ≤ lam0 ∧
          ext.2.1 = ext.2.2.1 + ext.2.2.2.1 ∧
          (lamBefore ≤ lam0 → ext.2.1 = 0) ∧
          (lam0 < lamBefore →
            (ext.2.2.1 : ℝ) ≤
              extendToDetBound (18 * col.colorDenom) cuf.constCuf mH H.maxDeg lamBefore lam0) := by
        unfold ext
        split_ifs with hgt
        · have hm102 := lemma_10_2_model cuf col (choices path) hsimp hχDrop_col hlam0_pos
          refine ⟨hm102.1, hm102.2.1, rfl, fun hle => by omega, fun _ => hm102.2.2.2.2.2.1 hgt⟩
        · exact ⟨hχDrop_col, Nat.le_of_not_lt hgt, rfl, fun _ => rfl, fun hlt => absurd hlt hgt⟩
      -- Analysis depth step: `k = k' + 1`
      set k := eulerExactDepth B
      set k' := eulerExactDepth B'
      have hk_eq : k' + 1 = k := eulerExactDepth_step hB3
      -- Deterministic overhead bound
      set Cnode := eulerNodeConst ep.constEuler
      have hnode_det : sSplit + (12 * mH + 1) ≤ Cnode * (mH + 1) := by
        have hsp_steps : sSplit ≤ ep.constEuler * (mH + 1) := hsp.2.2.2.2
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
              extendToDetBound (18 * col.colorDenom) cuf.constCuf s'.mH s'.ΔH s'.lamBefore s'.lam0H) := by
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

/-- **Lemma 10.4 (`Euler-Color`, `logn.tex:112-148`) — Full model specification.**

Given a simple graph `G` with `m = G.edges.card` edges and `Δ = G.maxDeg`:
1. **Correctness:** `res.coloring` is a proper partial `(Δ + 1)`-edge coloring leaving at most
   `⌈m / Δ⌉` uncolored edges (and `0` uncolored edges if `Δ ≤ 2`, which includes `m = 0`).
2. **Base case (`Δ ≤ 2`):** `res.subproblems = []` and
   `res.totalSteps = res.eulerDetSteps ≤ 10 * m + 1`.
3. **Recursive case (`Δ ≥ 3`, whence `Δ ≤ m` automatically):**
   With analysis depth bound `D = eulerExactDepth Δ` (`1 ≤ D ≤ ⌈log₂ Δ⌉`),
   `D_dec = 18 * col.colorDenom`, and
   `C₄ = eulerConstC4 D_dec cuf.constCuf (colorUFansConstUf col.constAct col.constIter col.constSucc)`:
   - `res.subproblems` is nonempty (contains the root subproblem);
   - Every internal subproblem `sub ∈ res.subproblems` has `sub.depth < D`, `3 ≤ sub.ΔH ≤ sub.mH`,
     `sub.ΔH ≤ Δ`, `sub.lam0H = ⌈sub.mH / sub.ΔH⌉`, `sub.lamBefore ≤ 7 * sub.lam0H`, and
     `1 / (400 C₄ Δ) ≤ β_H / (2 α_H)`;
   - For every level `d < D`: total edges across level `d` is `≤ m`, and at most `2 ^ d`
     subproblems exist at level `d`;
   - Deterministic overhead: `res.eulerDetSteps ≤ 6 * eulerNodeConst ep.constEuler * D * m`;
   - Tree sums for Proposition 10.3 (`lemma_10_4_tail`):
     `S_α ≤ C₄ · D · m` and `S_ratio ≤ 1200 · C₄ · D · m`.

Departure from the paper: `logn.tex:118-120` claims Euler partition gives `Δ(Gᵢ) ≤ ⌈Δ / 2⌉` and
uncolors two color classes, which is impossible on graphs such as `K₃`; using `Δ(Gᵢ) ≤ ⌊Δ / 2⌋ + 1`,
`eulerColor` stops at `Δ(H) ≤ 2` and uncolors the `s ≤ 3` smallest classes, with `Δ̂_d` used only
in the depth and level-sum analysis. See `corrections/paper.md`, "The Euler partition, the
degree bound". -/
theorem lemma_10_4_model (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E) (choices : List Bool → ℕ → col.Choice)
    {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    let res := eulerColor ep cuf col choices G
    let m := G.edges.card
    let Δ := G.maxDeg
    let D := eulerExactDepth Δ
    let D_dec := 18 * col.colorDenom
    let C4 := eulerConstC4 D_dec cuf.constCuf
      (colorUFansConstUf col.constAct col.constIter col.constSucc)
    let Cnode := eulerNodeConst ep.constEuler
    G.IsPartialColoring (Δ + 1) res.coloring ∧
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
  set res := eulerColor ep cuf col choices G
  set m := G.edges.card
  set Δ := G.maxDeg
  set D := eulerExactDepth Δ
  set D_dec := 18 * col.colorDenom
  have hD_dec : 2 ≤ D_dec := by have := col.colorDenom_pos; unfold D_dec; omega
  set C4 := eulerConstC4 D_dec cuf.constCuf
    (colorUFansConstUf col.constAct col.constIter col.constSucc)
  set Cnode := eulerNodeConst ep.constEuler
  have hC4_pos : 1 ≤ C4 := eulerConstC4_pos hD_dec
  have hrec := eulerColorRec_spec ep cuf col choices C4 hC4_pos Δ 0 [] G hsimp le_rfl
  dsimp only at hrec
  change G.IsPartialColoring (Δ + 1) res.coloring ∧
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
    have hres_eq : res = ⟨(baseCaseColor G).1, (baseCaseColor G).2, []⟩ := by
      unfold res eulerColor eulerColorRec
      exact dite_eq_left_of_eq_true (eq_true hbase)
    have hbc := baseCaseColor_spec hbase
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
      unfold res eulerColor eulerColorRec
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

end EulerColorModel

end Vizing
