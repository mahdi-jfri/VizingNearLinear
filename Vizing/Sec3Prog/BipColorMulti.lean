module

public import Vizing.Sec3Prog.BipColorViewCommit

/-!
# Multi-view management for parallel copies of Lemma 3.2 and `bipColorMod`

Manages `r` independent `BipView` overlays laid out sequentially on top of a single frozen
`bipBaseFrozen`, supporting the `r` parallel copies of Lemma 3.2 (`bipartiteExtensionCopies` in
`Vizing/Bipartite/Lemma32.lean`):

* `bipViewsRange` / `bipViews`: separation-logic assertion owning `r` sequential views at
  `baseV + j * bipViewSpace cfg.n cfg.m cfg.Δ cap` (`0 ≤ j < r`), with zero-cost focus lemma
  `bipViews_split` to operate on any single view `j < r` while framing the other `r - 1` views.
* `bipViewsInitAll`: initializes all `r` views from `Assn.free baseV (bipMultiViewSpace ...)` in
  `O(r + 1)` steps.
* `bipViewsDiscardRange`: discards any contiguous range of `len` views back to `Assn.free` in
  `O(len + sumViewChanges numSets lo len + 1)` steps.
* `bipViewsCommitWinner`: discards all `j ≠ win`, unfreezes `bipBaseFrozen` to `bipBase`, commits
  the winning view `win` into `bipBase`, and returns all `r` views completely zeroed (`Assn.free`)
  in `O(r + sumViewChanges numSets 0 r + 1)` steps.
* `bipColorMod`: non-recursive module bundling all `BipBase`, `BipView`, and `BipViews` procedures
  (callers precede callees, calling `dsMods`), with `bipColorMod_noRand` and `bipColorMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Sequential multi-view assertions (`bipViewsRange`, `bipViews`) -/

/-- Base address of view `j` in a sequential array of views starting at `baseV`. -/
def bipViewAddr (baseV n m Δ cap j : ℕ) : ℕ :=
  baseV + j * bipViewSpace n m Δ cap

/-- Exact total scratch-memory size (in words) of `r` parallel views. -/
def bipMultiViewSpace (n m Δ cap r : ℕ) : ℕ :=
  r * bipViewSpace n m Δ cap

theorem bipViewSeq_withDims (vh n m Δ cap : ℕ) :
    (BipViewCfg.sequential vh n m Δ cap).withDims n m Δ =
      BipViewCfg.sequential vh n m Δ cap := rfl

private theorem free_split_bipView_seq (vh n m Δ cap : ℕ) :
    Assn.free vh (bipViewSpace n m Δ cap) =
      Assn.free vh 18 *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).ovPhiBase
        (BipViewCfg.sequential vh n m Δ cap).m *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).modEdgesBase
        (BipViewCfg.sequential vh n m Δ cap).cap *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).ovIncBase
        ((BipViewCfg.sequential vh n m Δ cap).n * (BipViewCfg.sequential vh n m Δ cap).Δ) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).modIncBase
        (4 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).cursorBase
        (BipViewCfg.sequential vh n m Δ cap).n *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).modCurBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedHeadBase
        (BipViewCfg.sequential vh n m Δ cap).n *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedColBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedNextBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedVertBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) :=
  free_split_bipView vh n m Δ cap

private theorem free_split_bipView_seq_commit (vh n m Δ cap : ℕ) :
    Assn.free vh (bipViewSpace n m Δ cap) =
      Assn.free vh 18 *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).ovPhiBase m *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).modEdgesBase
        (BipViewCfg.sequential vh n m Δ cap).cap *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).ovIncBase (n * Δ) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).modIncBase
        (4 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).cursorBase n *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).modCurBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedHeadBase n *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedColBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedNextBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) *
      Assn.free (BipViewCfg.sequential vh n m Δ cap).freedVertBase
        (2 * (BipViewCfg.sequential vh n m Δ cap).cap) :=
  free_split_bipView vh n m Δ cap

/-- Ownership of a contiguous range of `len` views `lo, lo + 1, …, lo + len - 1` on top of frozen
base `(χ_base, missL0)`. -/
noncomputable def bipViewsRange (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (lo : ℕ) : ℕ → Assn
  | 0 => 1
  | len + 1 =>
      bipView (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap lo)
        (BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap lo) cfg.n cfg.m cfg.Δ cap)
        G χ_base (χs lo) missL0 (numSets lo) *
      bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (lo + 1) len

/-- Ownership of `r` parallel views `0, …, r - 1` starting at `baseV`. -/
noncomputable def bipViews (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (r : ℕ) : Assn :=
  bipViewsRange baseV cfg cap G χ_base missL0 χs numSets 0 r

theorem bipViewsRange_add (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (lo a b : ℕ) :
    bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo (a + b) =
      bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo a *
      bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [bipViewsRange]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega, bipViewsRange, bipViewsRange,
      ih (lo + 1), show lo + 1 + k = lo + (k + 1) by omega, mul_assoc]

theorem bipViewsRange_snoc (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (lo a : ℕ) :
    bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo (a + 1) =
      bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo a *
      bipView (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + a))
        (BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + a)) cfg.n cfg.m cfg.Δ cap)
        G χ_base (χs (lo + a)) missL0 (numSets (lo + a)) := by
  rw [bipViewsRange_add, bipViewsRange, bipViewsRange, mul_one]

/-- Zero-cost focus lemma: split `bipViews` around any view index `j < r` so any single-view
operation can run on view `j` while framing the other `r - 1` views. -/
theorem bipViews_split (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    {r j : ℕ} (hj : j < r) :
    bipViews baseV cfg cap G χ_base missL0 χs numSets r =
      bipViewsRange baseV cfg cap G χ_base missL0 χs numSets 0 j *
      bipView (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap j)
        (BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap j) cfg.n cfg.m cfg.Δ cap)
        G χ_base (χs j) missL0 (numSets j) *
      bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (j + 1) (r - j - 1) := by
  unfold bipViews
  have hr : r = j + (1 + (r - j - 1)) := by omega
  conv_lhs => rw [hr]
  rw [bipViewsRange_add, zero_add, bipViewsRange_add, bipViewsRange, bipViewsRange, mul_one, mul_assoc]

theorem noDebt_bipViewsRange (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (lo len : ℕ) :
    Assn.NoDebt (bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len) := by
  induction len generalizing lo with
  | zero => exact Assn.noDebt_one
  | succ k ih => exact (noDebt_bipView _ _ _ _ _ _ _).mul (ih _)

instance Affine.bipViewsRange {baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs : ℕ → Fin cfg.m → Option ℕ} {numSets : ℕ → ℕ}
    {lo len : ℕ} :
    Affine (bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len) :=
  ⟨noDebt_bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len⟩

instance Affine.bipViews {baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs : ℕ → Fin cfg.m → Option ℕ} {numSets : ℕ → ℕ}
    {r : ℕ} :
    Affine (bipViews baseV cfg cap G χ_base missL0 χs numSets r) :=
  ⟨noDebt_bipViewsRange baseV cfg cap G χ_base missL0 χs numSets 0 r⟩

/-- WordFact for a single sequential `bipView`: when `1 ≤ cap`, the entire `bipViewSpace` block
ends at `≤ 2 ^ w` because `freedVert` (length `2 * cap > 0`) sits at the end of the block! -/
theorem WordFact.bipView_seq_end {w : ℕ} (vh n m Δ cap : ℕ)
    (G : EdgeGraph (Fin n) (Fin m)) (χ_base χ_view : Fin m → Option ℕ)
    (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    WordFact w (Vizing.Sec3.bipView vh (BipViewCfg.sequential vh n m Δ cap) G χ_base χ_view missL0 numSets)
      (1 ≤ cap → vh + bipViewSpace n m Δ cap ≤ 2 ^ w) := by
  unfold Vizing.Sec3.bipView
  refine WordFact.iSup fun A => ?_
  have h0 : WordFact w
      (⌜BipViewInv (BipViewCfg.sequential vh n m Δ cap) G χ_base χ_view missL0 numSets A⌝ *
        $ (bipViewPot (BipViewCfg.sequential vh n m Δ cap) G χ_view missL0 A : ℤ) *
        Vizing.Sec3.bipViewHeader vh (BipViewCfg.sequential vh n m Δ cap) A)
      (BipViewInv (BipViewCfg.sequential vh n m Δ cap) G χ_base χ_view missL0 numSets A) :=
    ((WordFact.pure _).mul_right _).mul_right _
  refine (((((((((((h0.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul (WordFact.list _ _))).mono ?_
  rintro ⟨hI, hfv, -⟩ hcap
  have hne : A.freedVert ≠ [] := List.ne_nil_of_length_pos (by have := hI.freedVert_len; dsimp [BipViewCfg.sequential] at this; omega)
  have h1 := hfv hne
  have hL := hI.freedVert_len
  dsimp only [BipViewCfg.sequential] at h1 hL
  unfold bipViewSpace
  omega

theorem WordFact.bipViewsRange_end {w : ℕ} (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (lo len : ℕ) :
    WordFact w (bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len)
      (0 < len → 1 ≤ cap → baseV + (lo + len) * bipViewSpace cfg.n cfg.m cfg.Δ cap ≤ 2 ^ w) := by
  induction len generalizing lo with
  | zero => exact WordFact.of_true (fun h _ => by omega)
  | succ k ih =>
    simp only [bipViewsRange]
    refine ((WordFact.bipView_seq_end _ cfg.n cfg.m cfg.Δ cap G χ_base (χs lo) missL0 (numSets lo)).mul
      (ih (lo + 1))).mono ?_
    rintro ⟨h0, hk⟩ _ hcap
    cases k with
    | zero =>
      have := h0 hcap
      unfold bipViewAddr at this
      rw [Nat.add_mul, Nat.one_mul]; omega
    | succ k' =>
      have := hk (by omega) hcap
      simpa only [show lo + 1 + (k' + 1) = lo + (k' + 1 + 1) by omega] using this

instance AtomWords.bipViewsRange {w baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs : ℕ → Fin cfg.m → Option ℕ} {numSets : ℕ → ℕ}
    {lo len : ℕ} :
    AtomWords w (bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len)
      (0 < len → 1 ≤ cap → baseV + (lo + len) * bipViewSpace cfg.n cfg.m cfg.Δ cap ≤ 2 ^ w) :=
  ⟨WordFact.bipViewsRange_end baseV cfg cap G χ_base missL0 χs numSets lo len⟩

instance AtomWords.bipViews {w baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs : ℕ → Fin cfg.m → Option ℕ} {numSets : ℕ → ℕ}
    {r : ℕ} :
    AtomWords w (bipViews baseV cfg cap G χ_base missL0 χs numSets r)
      (0 < r → 1 ≤ cap → baseV + r * bipViewSpace cfg.n cfg.m cfg.Δ cap ≤ 2 ^ w) :=
  ⟨by unfold Vizing.Sec3.bipViews; simpa only [zero_add] using WordFact.bipViewsRange_end baseV cfg cap G χ_base missL0 χs numSets 0 r⟩

/-! ### Sum of changes across a view range -/

/-- Total number of recorded updates across views `lo, …, lo + len - 1`. -/
def sumViewChanges (numSets : ℕ → ℕ) (lo len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, numSets (lo + i)

@[simp] theorem sumViewChanges_zero (numSets : ℕ → ℕ) (lo : ℕ) :
    sumViewChanges numSets lo 0 = 0 := by simp [sumViewChanges]

theorem sumViewChanges_succ_left (numSets : ℕ → ℕ) (lo len : ℕ) :
    sumViewChanges numSets lo (len + 1) = numSets lo + sumViewChanges numSets (lo + 1) len := by
  unfold sumViewChanges
  rw [Finset.sum_range_succ']
  simp only [add_zero, Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; omega

theorem sumViewChanges_split (numSets : ℕ → ℕ) {r win : ℕ} (hwin : win < r) :
    sumViewChanges numSets 0 win + numSets win + sumViewChanges numSets (win + 1) (r - win - 1) =
      sumViewChanges numSets 0 r := by
  have h1 : ∀ a b, sumViewChanges numSets 0 (a + b) =
      sumViewChanges numSets 0 a + sumViewChanges numSets a b := by
    intro a b; unfold sumViewChanges; rw [Finset.sum_range_add]; simp
  have hr : r = (win + 1) + (r - win - 1) := by omega
  conv_rhs => rw [hr]
  rw [h1 (win + 1) (r - win - 1), h1 win 1]
  simp [sumViewChanges]

/-! ### `O(r + 1)` initialization of all `r` views (`bipViewsInitAll`) -/

wram_def bipViewsInitAll (fViewInit : ℕ) (baseV, r, n, m, Δ, cap) {
  if 0 < r {
    stride := n * Δ + 2 * n + m + 13 * cap + 18
    for j in 0 .. r {
      vh := baseV + j * stride
      ovPhi := vh + 18
      modE := ovPhi + m
      ovInc := modE + cap
      modI := ovInc + n * Δ
      cur := modI + 4 * cap
      modC := cur + n
      fh := modC + 2 * cap
      fc := fh + n
      fn := fc + 2 * cap
      fv := fn + 2 * cap
      tmp := fViewInit(vh, n, m, Δ, cap, ovPhi, modE, ovInc, modI, cur, modC, fh, fc, fn, fv)
    }
  }
  return 0
}

/-- Specification of `bipViewsInitAll`: initializes all `r` parallel views from a single contiguous
`Assn.free baseV (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r)` in `O(r + 1)` steps (requiring
`0 < baseV` and `1 ≤ cap`). -/
def bipViewsInitAllSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun ⟨cfg, G, χ_base, missL0, cap, r⟩ args => ⨆ (baseV : ℕ),
    ⌜args = [baseV, r, cfg.n, cfg.m, cfg.Δ, cap] ∧
      0 < baseV ∧ 1 ≤ cap ∧ 1 ≤ cfg.Δ ∧ G.IsPartialColoring cfg.Δ χ_base ∧
      (∀ u : Fin cfg.n, 0 < G.deg u →
        (missL0 u.1).Nodup ∧
        (missL0 u.1).toFinset = shiftDown (G.miss cfg.Δ χ_base u ∩ Finset.Icc 1 (G.deg u)))⌝ *
    Assn.free baseV (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r)
  post := fun ⟨cfg, G, χ_base, missL0, cap, r⟩ args v => ⨆ (baseV : ℕ),
    ⌜args = [baseV, r, cfg.n, cfg.m, cfg.Δ, cap] ∧ v = 0⌝ *
    bipViews baseV cfg cap G χ_base missL0 (fun _ => χ_base) (fun _ => 0) r

theorem bipViewsInitAll_meets {w : ℕ} {p : Program} {f fViewInit : ℕ} {FInit : ℕ}
    (hp : p.procs[f]? = some (bipViewsInitAll fViewInit))
    (hInit : Meets w p fViewInit (bipViewInitSpec.withCost fun _ _ => FInit)) :
    Meets w p f (bipViewsInitAllSpec.withCost fun x _ => x.2.2.2.2.2 * (FInit + 110) + 55) := by
  sep_enter ⟨cfg, G, χ_base, missL0, cap, r⟩ with hbaseV hcap hΔ hpart hL
  sep_words
  set stride := bipViewSpace cfg.n cfg.m cfg.Δ cap
  sep_step
  · have hstride_pos : 0 < stride := by unfold stride bipViewSpace; omega
    have htot_pos : 0 < bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r := Nat.mul_pos hcond hstride_pos
    apply SE.words; intro _ hW
    rw [List.prod_cons, List.prod_nil, mul_one] at hW
    have hend : baseV + r * stride ≤ 2 ^ w := by
      have hne : List.replicate (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r) 0 ≠ [] :=
        List.ne_nil_of_length_pos (by simp [htot_pos])
      have := (hW _ (WordFact.list baseV (List.replicate (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r) 0))).1 hne
      simpa [bipMultiViewSpace, stride] using this
    have hstride_le : stride ≤ r * stride := by
      have : 1 * stride ≤ r * stride := Nat.mul_le_mul_right stride hcond
      simpa using this
    have hstride_lt : stride < 2 ^ w := by omega
    have hstride_w : cfg.n * cfg.Δ + 2 * cfg.n + cfg.m + 13 * cap + 18 < 2 ^ w := hstride_lt
    sep_step; sep_step
    have hstr_eq : stride_1 = stride := hstride_1
    clear hstride_1; subst stride_1
    sep_for (fun j (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[baseV, r, cfg.n, cfg.m, cfg.Δ, cap, stride, j,
        s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
        s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2],
       j ≤ r,
       (r - j) * (FInit + 100) + 12,
       [bipViews baseV cfg cap G χ_base missL0 (fun _ => χ_base) (fun _ => 0) j,
        Assn.free (baseV + j * stride) ((r - j) * stride)]⟩)
      with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    · have hj1_le : (j + 1) * stride ≤ r * stride := Nat.mul_le_mul_right stride hhi
      rw [Nat.add_mul, Nat.one_mul] at hj1_le
      have hrem : (r - j) * stride = stride + (r - (j + 1)) * stride := by
        rw [show r - j = 1 + (r - (j + 1)) by omega, Nat.add_mul, Nat.one_mul]
      have hsplit_top : Assn.free (baseV + j * stride) ((r - j) * stride) =
          Assn.free (baseV + j * stride) stride *
          Assn.free (baseV + (j + 1) * stride) ((r - (j + 1)) * stride) := by
        rw [hrem, Assn.free_add', Nat.add_assoc, show j * stride + stride = (j + 1) * stride by
          rw [Nat.add_mul, Nat.one_mul]]
      sep_apply hsplit_top
      set vh := baseV + j * stride
      sep_apply free_split_bipView_seq vh cfg.n cfg.m cfg.Δ cap
      have hvh_end : vh + stride ≤ 2 ^ w := by omega
      have hΔ_seq : 1 ≤ (BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap).Δ := hΔ
      have hphi2 : 2 ≤ (BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap).ovPhiBase := by
        dsimp [BipViewCfg.sequential]; omega
      have hinc2 : 2 ≤ (BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap).ovIncBase := by
        dsimp [BipViewCfg.sequential]; omega
      have hfv_lt : vh + 18 + cfg.m + cap + cfg.n * cfg.Δ + 4 * cap + cfg.n + 2 * cap + cfg.n + 4 * cap < 2 ^ w := by
        unfold stride bipViewSpace at hvh_end; omega
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hvh_eq : vh_1 = vh := hvh_1
      clear hvh_1; subst vh_1
      subst modE modI cur modC fh fc fn fv
      sep_step from ⟨BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap, G, χ_base, missL0⟩
      · dsimp [BipViewCfg.sequential]; omega
      · have hsnoc : bipViews baseV cfg cap G χ_base missL0 (fun _ => χ_base) (fun _ => 0) (j + 1) =
            bipViews baseV cfg cap G χ_base missL0 (fun _ => χ_base) (fun _ => 0) j *
            bipView vh (BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap) G χ_base χ_base missL0 0 := by
          unfold bipViews
          rw [bipViewsRange_snoc]
          have haddr : bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (0 + j) = vh := by
            simp [bipViewAddr, vh, stride]
          rw [haddr]
        rw [hsnoc]
        sep_entail
    · simp only [Nat.sub_self, Nat.zero_mul, Assn.free_zero]
      sep_run
    · simp only [Nat.zero_mul, add_zero, Nat.sub_zero, bipViews, bipViewsRange, bipMultiViewSpace]
      sep_entail
  · have hr0 : r = 0 := by omega
    subst hr0
    sep_run
    simp [bipMultiViewSpace, bipViews, bipViewsRange, Assn.free]
    exact Assn.credits_le_gc (by omega)

theorem bipViewsInitAll_meetsO {w : ℕ} {p : Program} {f fViewInit : ℕ}
    (hp : p.procs[f]? = some (bipViewsInitAll fViewInit))
    (hInit : MeetsO w p fViewInit bipViewInitSpec fun _ _ => 1) :
    MeetsO w p f bipViewsInitAllSpec fun x _ => x.2.2.2.2.2 + 1 := by
  obtain ⟨K, hK⟩ := hInit
  exact MeetsO.of_meets (bipViewsInitAll_meets (FInit := K * 1) hp hK)
    ⟨K + 165, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### `O(len + ∑ numSets + 1)` range discard (`bipViewsDiscardRange`) -/

wram_def bipViewsDiscardRange (fViewDiscard : ℕ) (baseV, lo, len, n, m, Δ, cap) {
  if 0 < len {
    stride := n * Δ + 2 * n + m + 13 * cap + 18
    for k in 0 .. len {
      vh := baseV + (lo + k) * stride
      tmp := fViewDiscard(vh)
    }
  }
  return 0
}

/-- Specification of `bipViewsDiscardRange`: discards `len` consecutive views starting at index
`lo` back to `Assn.free` in `O(len + sumViewChanges numSets lo len + 1)` steps. -/
def bipViewsDiscardRangeSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      (ℕ → List ℕ) × (ℕ → Fin cfg.m → Option ℕ) × (ℕ → ℕ) × ℕ × ℕ × ℕ) where
  pre := fun ⟨cfg, G, χ_base, missL0, χs, numSets, cap, lo, len⟩ args => ⨆ (baseV : ℕ),
    ⌜args = [baseV, lo, len, cfg.n, cfg.m, cfg.Δ, cap] ∧ 0 < baseV ∧ 1 ≤ cap⌝ *
    bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len
  post := fun ⟨cfg, _, _, _, _, _, cap, lo, len⟩ args v => ⨆ (baseV : ℕ),
    ⌜args = [baseV, lo, len, cfg.n, cfg.m, cfg.Δ, cap] ∧ v = 0⌝ *
    Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap lo) (len * bipViewSpace cfg.n cfg.m cfg.Δ cap)

theorem bipViewsDiscardRange_meets {w : ℕ} {p : Program} {f fViewDiscard : ℕ} {KDis : ℕ}
    (hp : p.procs[f]? = some (bipViewsDiscardRange fViewDiscard))
    (hDis : Meets w p fViewDiscard (bipViewDiscardSpec.withCost fun x _ => KDis * (x.2.2.2.2.2 + 1))) :
    Meets w p f (bipViewsDiscardRangeSpec.withCost fun x _ =>
      (KDis + 45) * x.2.2.2.2.2.2.2.2 +
      KDis * sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 55) := by
  sep_enter ⟨cfg, G, χ_base, missL0, χs, numSets, cap, lo, len⟩ with hbaseV hcap
  sep_words
  set stride := bipViewSpace cfg.n cfg.m cfg.Δ cap
  sep_step
  · have hend : baseV + (lo + len) * stride ≤ 2 ^ w :=
      ‹0 < len → 1 ≤ cap → baseV + (lo + len) * bipViewSpace cfg.n cfg.m cfg.Δ cap ≤ 2 ^ w› hcond hcap
    have hstride_le : stride ≤ (lo + len) * stride := by
      have : 1 * stride ≤ (lo + len) * stride := Nat.mul_le_mul_right stride (by omega)
      simpa using this
    have hstride_lt : stride < 2 ^ w := by omega
    have hstride_w : cfg.n * cfg.Δ + 2 * cfg.n + cfg.m + 13 * cap + 18 < 2 ^ w := hstride_lt
    sep_step; sep_step
    have hstr_eq : stride_1 = stride := hstride_1
    clear hstride_1; subst stride_1
    sep_for (fun k (s : ℕ × ℕ) =>
      ⟨[baseV, lo, len, cfg.n, cfg.m, cfg.Δ, cap, stride, k, s.1, s.2],
       k ≤ len,
       (len - k) * (KDis + 35) + KDis * sumViewChanges numSets (lo + k) (len - k) + 12,
       [Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap lo) (k * stride),
        bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (lo + k) (len - k)]⟩)
      with ⟨vhC, tmpC⟩
    · have hrem : len - k = (len - (k + 1)) + 1 := by omega
      have hsplit_v : bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (lo + k) (len - k) =
          bipView (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + k))
            (BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + k)) cfg.n cfg.m cfg.Δ cap)
            G χ_base (χs (lo + k)) missL0 (numSets (lo + k)) *
          bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (lo + (k + 1)) (len - (k + 1)) := by
        rw [hrem, bipViewsRange, show lo + k + 1 = lo + (k + 1) by omega]
      have hsum_step : sumViewChanges numSets (lo + k) (len - k) =
          numSets (lo + k) + sumViewChanges numSets (lo + (k + 1)) (len - (k + 1)) := by
        rw [hrem, sumViewChanges_succ_left, show lo + k + 1 = lo + (k + 1) by omega]
      have hvh_lt : baseV + (lo + k) * stride < 2 ^ w := by
        have h1 : (lo + k + 1) * stride ≤ (lo + len) * stride := Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have : 0 < stride := by unfold stride bipViewSpace; omega
        omega
      have hlok_lt : lo + k < 2 ^ w := by
        have h1 : 1 ≤ stride := by unfold stride bipViewSpace; omega
        have h2 : (lo + k) * 1 ≤ (lo + k) * stride := Nat.mul_le_mul_left _ h1
        omega
      sep_apply hsplit_v
      sep_step
      have hvh_eq : vh = bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + k) := hvh
      clear hvh; subst vh
      sep_step from ⟨BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + k)) cfg.n cfg.m cfg.Δ cap,
        G, χ_base, χs (lo + k), missL0, numSets (lo + k)⟩
      have hjoin : Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap lo) (k * stride) *
          Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + k)) stride =
          Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap lo) ((k + 1) * stride) := by
        rw [show (k + 1) * stride = k * stride + stride by rw [Nat.add_mul, Nat.one_mul],
          Assn.free_add']
        congr 1; unfold bipViewAddr; rw [Nat.add_mul, Nat.add_assoc]
      sep_apply (free_split_bipView_seq (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (lo + k)) cfg.n cfg.m cfg.Δ cap).symm
      sep_apply hjoin
      sep_entail
      rw [hsum_step]; push_cast; nlinarith only [hhi]
    · simp only [Nat.sub_self, bipViewsRange]
      sep_run
    · simp only [add_zero, Nat.sub_zero, Nat.zero_mul, Assn.free_zero]
      rw [one_mul]
      exact Assn.credits_le_gc (by push_cast; nlinarith only [hcond])
  · have hlen0 : len = 0 := by omega
    subst hlen0
    sep_run
    simp [bipViewsRange, Assn.free]
    exact Assn.credits_le_gc (by omega)

theorem bipViewsDiscardRange_meetsO {w : ℕ} {p : Program} {f fViewDiscard : ℕ}
    (hp : p.procs[f]? = some (bipViewsDiscardRange fViewDiscard))
    (hDis : MeetsO w p fViewDiscard bipViewDiscardSpec fun x _ => x.2.2.2.2.2 + 1) :
    MeetsO w p f bipViewsDiscardRangeSpec fun x _ =>
      x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1 := by
  obtain ⟨K, hK⟩ := hDis
  exact MeetsO.of_meets (bipViewsDiscardRange_meets (KDis := K) hp hK)
    ⟨K + 55, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### `O(r + ∑ numSets + 1)` winner commit (`bipViewsCommitWinner`) -/

wram_def bipViewsCommitWinner (fDiscardRange fViewCommit : ℕ) (bh, baseV, r, win, n, m, Δ, cap) {
  stride := n * Δ + 2 * n + m + 13 * cap + 18
  tmp := fDiscardRange(baseV, 0, win, n, m, Δ, cap)
  tmp := fDiscardRange(baseV, win + 1, r - win - 1, n, m, Δ, cap)
  tmp := fViewCommit(bh, baseV + win * stride)
  return 0
}

/-- Specification of `bipViewsCommitWinner`: given `bipBaseFrozen` and `r` parallel views with
winning index `win < r`, discards all `r - 1` losing views, unfreezes the base coloring, commits
view `win` into `bipBase`, and returns `bipBase bh cfg G (χs win)` plus all `r` views completely
zeroed (`Assn.free baseV (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r)`), in
`O(r + sumViewChanges numSets 0 r + 1)` steps! -/
def bipViewsCommitWinnerSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      (ℕ → List ℕ) × (ℕ → Fin cfg.m → Option ℕ) × (ℕ → ℕ) × ℕ × ℕ × ℕ) where
  pre := fun ⟨cfg, G, χ_base, missL0, χs, numSets, cap, r, win⟩ args =>
    ⨆ (bh : ℕ) (baseV : ℕ),
      ⌜args = [bh, baseV, r, win, cfg.n, cfg.m, cfg.Δ, cap] ∧
        0 < baseV ∧ 1 ≤ cap ∧ win < r⌝ *
      bipBaseFrozen bh cfg G χ_base missL0 *
      bipViews baseV cfg cap G χ_base missL0 χs numSets r
  post := fun ⟨cfg, G, _, _, χs, _, cap, r, win⟩ args v =>
    ⨆ (bh : ℕ) (baseV : ℕ),
      ⌜args = [bh, baseV, r, win, cfg.n, cfg.m, cfg.Δ, cap] ∧ v = 0⌝ *
      bipBase bh cfg G (χs win) *
      Assn.free baseV (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r)

theorem bipViewsCommitWinner_meets {w : ℕ} {p : Program} {f fDiscardRange fViewCommit : ℕ}
    {KDR KCom : ℕ}
    (hp : p.procs[f]? = some (bipViewsCommitWinner fDiscardRange fViewCommit))
    (hDR : Meets w p fDiscardRange (bipViewsDiscardRangeSpec.withCost fun x _ =>
      KDR * (x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1)))
    (hCom : Meets w p fViewCommit (bipViewCommitSpec.withCost fun x _ =>
      KCom * (x.2.2.2.2.2.2 + 1))) :
    Meets w p f (bipViewsCommitWinnerSpec.withCost fun x _ =>
      (KDR + KCom) * (x.2.2.2.2.2.2.2.1 + sumViewChanges x.2.2.2.2.2.1 0 x.2.2.2.2.2.2.2.1) +
      2 * KDR + KCom + 90) := by
  sep_enter ⟨cfg, G, χ_base, missL0, χs, numSets, cap, r, win⟩ with hbaseV hcap hwin
  sep_words
  set stride := bipViewSpace cfg.n cfg.m cfg.Δ cap
  have hr_pos : 0 < r := by omega
  have hend : baseV + r * stride ≤ 2 ^ w :=
    ‹0 < r → 1 ≤ cap → baseV + r * bipViewSpace cfg.n cfg.m cfg.Δ cap ≤ 2 ^ w› hr_pos hcap
  have hstride_le : stride ≤ r * stride := by
    have : 1 * stride ≤ r * stride := Nat.mul_le_mul_right stride hr_pos
    simpa using this
  have hstride_lt : stride < 2 ^ w := by omega
  have hstride_w : cfg.n * cfg.Δ + 2 * cfg.n + cfg.m + 13 * cap + 18 < 2 ^ w := hstride_lt
  have hwin1_w : win + 1 < 2 ^ w := by
    have hr_w : r < 2 ^ w := by wr_omega
    omega
  have hvh_win_w : baseV + win * stride < 2 ^ w := by
    have h1 : (win + 1) * stride ≤ r * stride := Nat.mul_le_mul_right stride hwin
    rw [Nat.add_mul, Nat.one_mul] at h1
    have : 0 < stride := by unfold stride bipViewSpace; omega
    omega
  sep_apply bipViews_split baseV cfg cap G χ_base missL0 χs numSets hwin
  sep_apply bipBase_unfreeze bh cfg G χ_base missL0
  have hsum_all := sumViewChanges_split numSets hwin
  sep_step
  have hstr_eq : stride_1 = stride := hstride_1
  clear hstride_1; subst stride_1
  sep_step from ⟨cfg, G, χ_base, missL0, χs, numSets, cap, 0, win⟩
  sep_step from ⟨cfg, G, χ_base, missL0, χs, numSets, cap, win + 1, r - win - 1⟩
  have hbv_eq : bipView (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap win)
      (BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap win) cfg.n cfg.m cfg.Δ cap)
      G χ_base (χs win) missL0 (numSets win) =
      bipView (baseV + win * stride)
      ((BipViewCfg.sequential (baseV + win * stride) cfg.n cfg.m cfg.Δ cap).withDims cfg.n cfg.m cfg.Δ)
      G χ_base (χs win) missL0 (numSets win) := rfl
  sep_apply hbv_eq
  sep_step from ⟨cfg, BipViewCfg.sequential (baseV + win * stride) cfg.n cfg.m cfg.Δ cap,
    G, χ_base, χs win, missL0, numSets win⟩
  sep_apply (free_split_bipView_seq_commit (baseV + win * stride) cfg.n cfg.m cfg.Δ cap).symm
  have hjoin : Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap 0) (win * stride) *
      Assn.free (baseV + win * stride) stride *
      Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (win + 1)) ((r - win - 1) * stride) =
      Assn.free baseV (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r) := by
    unfold bipViewAddr bipMultiViewSpace
    simp only [Nat.zero_mul, add_zero]
    rw [← Assn.free_add',
      show win * stride + stride = (win + 1) * stride by rw [Nat.add_mul, Nat.one_mul]]
    change Assn.free baseV ((win + 1) * stride) *
      Assn.free (baseV + (win + 1) * stride) ((r - win - 1) * stride) =
      Assn.free baseV (r * stride)
    rw [← Assn.free_add']
    congr 1
    rw [← Nat.add_mul, show win + 1 + (r - win - 1) = r by omega]
  have hjoin' : Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap 0) (win * stride) *
      Assn.free (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap (win + 1)) ((r - win - 1) * stride) *
      Assn.free (baseV + win * stride) stride =
      Assn.free baseV (bipMultiViewSpace cfg.n cfg.m cfg.Δ cap r) := by
    rw [← hjoin]; ac_rfl
  sep_apply hjoin'
  sep_run
  have hcost : KDR * (win + sumViewChanges numSets 0 win + 1) +
      KDR * (r - win - 1 + sumViewChanges numSets (win + 1) (r - win - 1) + 1) +
      KCom * (numSets win + 1) ≤
      (KDR + KCom) * (r + sumViewChanges numSets 0 r) + 2 * KDR + KCom := by
    have h1 : win + (r - win - 1) ≤ r := by omega
    have h2 : sumViewChanges numSets 0 win + sumViewChanges numSets (win + 1) (r - win - 1) ≤
        sumViewChanges numSets 0 r := by omega
    have h3 : numSets win ≤ sumViewChanges numSets 0 r := by omega
    nlinarith only [h1, h2, h3]
  omega

theorem bipViewsCommitWinner_meetsO {w : ℕ} {p : Program} {f fDiscardRange fViewCommit : ℕ}
    (hp : p.procs[f]? = some (bipViewsCommitWinner fDiscardRange fViewCommit))
    (hDR : MeetsO w p fDiscardRange bipViewsDiscardRangeSpec fun x _ =>
      x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1)
    (hCom : MeetsO w p fViewCommit bipViewCommitSpec fun x _ => x.2.2.2.2.2.2 + 1) :
    MeetsO w p f bipViewsCommitWinnerSpec fun x _ =>
      x.2.2.2.2.2.2.2.1 + sumViewChanges x.2.2.2.2.2.1 0 x.2.2.2.2.2.2.2.1 + 1 := by
  obtain ⟨K1, hK1⟩ := hDR
  obtain ⟨K2, hK2⟩ := hCom
  exact MeetsO.of_meets (bipViewsCommitWinner_meets (KDR := K1) (KCom := K2) hp hK1 hK2)
    ⟨2 * K1 + K2 + 90, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### Non-recursive module bundle (`bipColorMod`) -/

/-- Non-recursive module bundling all `BipBase`, `BipView`, and `BipViews` procedures in strict
topological order (callers precede callees, calling `dsMods`). -/
def bipColorMod : Module String :=
  ⟨[("bipViewsCommitWinner", fun idx =>
      bipViewsCommitWinner (idx "bipViewsDiscardRange") (idx "bipViewCommit")),
    ("bipViewsDiscardRange", fun idx => bipViewsDiscardRange (idx "bipViewDiscard")),
    ("bipViewsInitAll", fun idx => bipViewsInitAll (idx "bipViewInit")),
    ("bipViewCommit", fun idx =>
      bipViewCommit (idx "bipViewZeroLogged") (idx "bipViewZeroFreed") (idx "bipViewZeroHeader")
        (idx "bipViewCommitPass1") (idx "bipViewCommitPass2")),
    ("bipViewCommitPass1", fun idx => bipViewCommitPass1 (idx "bipBaseUncolor")),
    ("bipViewCommitPass2", fun idx => bipViewCommitPass2 (idx "bipBaseSetColor")),
    ("bipViewDiscard", fun idx =>
      bipViewDiscard (idx "bipViewZeroLogged") (idx "bipViewZeroFreed") (idx "bipViewZeroHeader")),
    ("bipViewZeroLogged", fun _ => bipViewZeroLogged),
    ("bipViewZeroFreed", fun _ => bipViewZeroFreed),
    ("bipViewZeroHeader", fun _ => bipViewZeroHeader),
    ("bipViewMissingColor", fun idx =>
      bipViewMissingColor (idx "bipViewScanFreed") (idx "bipViewScanCur")),
    ("bipViewScanCur", fun idx =>
      bipViewScanCur (idx "bipViewPeekCur") (idx "bipViewAdvCur")
        (idx "bipBaseFrozenMissLen") (idx "bipBaseFrozenMissAt") (idx "bipViewEdgeOfColor")),
    ("bipViewScanFreed", fun idx =>
      bipViewScanFreed (idx "bipViewPeekFreed") (idx "bipViewPopFreed") (idx "bipViewEdgeOfColor")),
    ("bipViewAdvCur", fun idx => bipViewAdvCur (idx "bipViewWriteSlot")),
    ("bipViewPeekCur", fun _ => bipViewPeekCur),
    ("bipViewPopFreed", fun _ => bipViewPopFreed),
    ("bipViewPeekFreed", fun _ => bipViewPeekFreed),
    ("bipViewSetColor", fun idx =>
      bipViewSetColor (idx "bipBaseGetEnds") (idx "bipViewGetColor")
        (idx "bipViewUncolor") (idx "bipViewColor")),
    ("bipViewUncolor", fun idx =>
      bipViewUncolor (idx "bipViewWriteSlot") (idx "bipViewPushFreed")),
    ("bipViewColor", fun idx => bipViewColor (idx "bipViewWriteSlot")),
    ("bipViewPushFreed", fun _ => bipViewPushFreed),
    ("bipViewWriteSlot", fun _ => bipViewWriteSlot),
    ("bipViewEdgeOfColor", fun idx => bipViewEdgeOfColor (idx "bipBaseEdgeOfColor")),
    ("bipViewGetColor", fun idx => bipViewGetColor (idx "bipBaseGetColor")),
    ("bipViewInit", fun _ => bipViewInit),
    ("bipBaseClear", fun idx =>
      bipBaseClear (idx "bipBaseUncolor") (idx "colorCountClear") (idx "vsetsClear")),
    ("bipBaseInit", fun idx =>
      bipBaseInit (idx "colorCountInitZero") (idx "vsetsInit") (idx "bipBaseCountDegs")
        (idx "bipBaseTouchAll")),
    ("bipBaseTouchAll", fun idx => bipBaseTouchAll (idx "bipBaseTouchVert")),
    ("bipBaseCountDegs", fun _ => bipBaseCountDegs),
    ("bipBaseTouchVert", fun idx =>
      bipBaseTouchVert (idx "vsetsTouch") (idx "vsetsFillAll")),
    ("bipBaseInitHeader", fun _ => bipBaseInitHeader),
    ("bipBaseSetColor", fun idx =>
      bipBaseSetColor (idx "bipBaseUncolor") (idx "bipBaseColor")),
    ("bipBaseColor", fun idx =>
      bipBaseColor (idx "dllInsert") (idx "colorCountInc") (idx "vsetsDelete")),
    ("bipBaseUncolor", fun idx =>
      bipBaseUncolor (idx "dllRemove") (idx "colorCountDec") (idx "vsetsInsert")),
    ("dllInsert", fun _ => dllInsert),
    ("dllRemove", fun _ => dllRemove),
    ("bipBaseColorClassCopy", fun _ => bipBaseColorClassCopy),
    ("bipBaseTwoLeastCommon", fun idx => bipBaseTwoLeastCommon (idx "colorCountLeast")),
    ("bipBaseMissingColor", fun idx => bipBaseMissingColor (idx "vsetsAny")),
    ("bipBaseFrozenMissAt", fun _ => bipBaseFrozenMissAt),
    ("bipBaseFrozenMissLen", fun _ => bipBaseFrozenMissLen),
    ("bipBaseGetEnds", fun _ => bipBaseGetEnds),
    ("bipBaseEdgeOfColor", fun _ => bipBaseEdgeOfColor),
    ("bipBaseGetColor", fun _ => bipBaseGetColor)]⟩

theorem bipColorMod_noRand : bipColorMod.NoRand := by
  unfold bipColorMod; wram_no_rand

/-- Every top-level procedure of `bipColorMod` meets its `O`-specification whenever `bipColorMod`,
`vsetsMod`, `idxSetMod`, and `colorCountMod` are placed in `p`. -/
theorem bipColorMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hpB : bipColorMod.Placed p idx) (hpVS : vsetsMod.Placed p idx)
    (hpIS : idxSetMod.Placed p idx) (hpCC : colorCountMod.Placed p idx) :
    -- Base operations
    MeetsO w p (idx "bipBaseInitHeader") bipBaseInitHeaderSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipBaseInit") bipBaseInitSpec (fun x _ => x.1.m + x.1.Δ + 1) ∧
    MeetsO w p (idx "bipBaseClear") bipBaseClearSpec (fun x _ => x.1.m + x.1.Δ + 1) ∧
    MeetsO w p (idx "bipBaseGetColor") bipBaseGetColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipBaseEdgeOfColor") bipBaseEdgeOfColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipBaseMissingColor") bipBaseMissingColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipBaseTwoLeastCommon") bipBaseTwoLeastCommonSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipBaseColorClassCopy") bipBaseColorClassCopySpec
      (fun x _ => x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1) ∧
    MeetsO w p (idx "bipBaseSetColor") bipBaseSetColorSpec (fun _ _ => 1) ∧
    -- Single-view operations
    MeetsO w p (idx "bipViewInit") bipViewInitSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipViewGetColor") bipViewGetColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipViewEdgeOfColor") bipViewEdgeOfColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipViewSetColor") bipViewSetColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipViewMissingColor") bipViewMissingColorSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bipViewDiscard") bipViewDiscardSpec (fun x _ => x.2.2.2.2.2 + 1) ∧
    MeetsO w p (idx "bipViewCommit") bipViewCommitSpec (fun x _ => x.2.2.2.2.2.2 + 1) ∧
    -- Multi-view operations
    MeetsO w p (idx "bipViewsInitAll") bipViewsInitAllSpec (fun x _ => x.2.2.2.2.2 + 1) ∧
    MeetsO w p (idx "bipViewsDiscardRange") bipViewsDiscardRangeSpec
      (fun x _ => x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1) ∧
    MeetsO w p (idx "bipViewsCommitWinner") bipViewsCommitWinnerSpec
      (fun x _ => x.2.2.2.2.2.2.2.1 + sumViewChanges x.2.2.2.2.2.1 0 x.2.2.2.2.2.2.2.1 + 1) := by
  obtain ⟨_, _, hCCLeast, hCCInc, hCCDec, hCCInit0, hCCClear, _⟩ := colorCountMod_meetsO (w := w) hpCC
  obtain ⟨hVSInit, hVSTouch, hVSIns, hVSDel, _, _, hVSAny, hVSFill, hVSClear⟩ := vsetsMod_meetsO (w := w) hpIS hpVS
  -- Base queries (active and frozen)
  have hBGet := bipBaseGetColor_meetsO (w := w)
    (hpB.get (n := "bipBaseGetColor") (b := fun _ => bipBaseGetColor) (by simp [bipColorMod]))
  have hBGetF := bipBaseGetColor_frozen_meetsO (w := w)
    (hpB.get (n := "bipBaseGetColor") (b := fun _ => bipBaseGetColor) (by simp [bipColorMod]))
  have hBEOC := bipBaseEdgeOfColor_meetsO (w := w)
    (hpB.get (n := "bipBaseEdgeOfColor") (b := fun _ => bipBaseEdgeOfColor) (by simp [bipColorMod]))
  have hBEOCF := bipBaseEdgeOfColor_frozen_meetsO (w := w)
    (hpB.get (n := "bipBaseEdgeOfColor") (b := fun _ => bipBaseEdgeOfColor) (by simp [bipColorMod]))
  have hBEOCF_c := bipBaseEdgeOfColor_frozen_meets (w := w)
    (hpB.get (n := "bipBaseEdgeOfColor") (b := fun _ => bipBaseEdgeOfColor) (by simp [bipColorMod]))
  have hBEnds := bipBaseGetEnds_meetsO (w := w)
    (hpB.get (n := "bipBaseGetEnds") (b := fun _ => bipBaseGetEnds) (by simp [bipColorMod]))
  have hBMLen_c := bipBaseFrozenMissLen_meets (w := w)
    (hpB.get (n := "bipBaseFrozenMissLen") (b := fun _ => bipBaseFrozenMissLen) (by simp [bipColorMod]))
  have hBMAt_c := bipBaseFrozenMissAt_meets (w := w)
    (hpB.get (n := "bipBaseFrozenMissAt") (b := fun _ => bipBaseFrozenMissAt) (by simp [bipColorMod]))
  have hBMiss := bipBaseMissingColor_meetsO
    (hpB.get (n := "bipBaseMissingColor") (b := fun idx => bipBaseMissingColor (idx "vsetsAny")) (by simp [bipColorMod])) hVSAny
  have hBTLC := bipBaseTwoLeastCommon_meetsO
    (hpB.get (n := "bipBaseTwoLeastCommon") (b := fun idx => bipBaseTwoLeastCommon (idx "colorCountLeast")) (by simp [bipColorMod])) hCCLeast
  have hBCCC := bipBaseColorClassCopy_meetsO (w := w)
    (hpB.get (n := "bipBaseColorClassCopy") (b := fun _ => bipBaseColorClassCopy) (by simp [bipColorMod]))
  -- Base updates & init/clear
  have hDLLIns := dllInsert_meetsO (w := w)
    (hpB.get (n := "dllInsert") (b := fun _ => dllInsert) (by simp [bipColorMod]))
  have hDLLRem := dllRemove_meetsO (w := w)
    (hpB.get (n := "dllRemove") (b := fun _ => dllRemove) (by simp [bipColorMod]))
  have hBUn := bipBaseUncolor_meetsO
    (hpB.get (n := "bipBaseUncolor") (b := fun idx => bipBaseUncolor (idx "dllRemove") (idx "colorCountDec") (idx "vsetsInsert")) (by simp [bipColorMod]))
    hDLLRem hCCDec hVSIns
  have hBCol := bipBaseColor_meetsO
    (hpB.get (n := "bipBaseColor") (b := fun idx => bipBaseColor (idx "dllInsert") (idx "colorCountInc") (idx "vsetsDelete")) (by simp [bipColorMod]))
    hDLLIns hCCInc hVSDel
  have hBSet := bipBaseSetColor_meetsO
    (hpB.get (n := "bipBaseSetColor") (b := fun idx => bipBaseSetColor (idx "bipBaseUncolor") (idx "bipBaseColor")) (by simp [bipColorMod]))
    hBUn hBCol
  have hBHdr := bipBaseInitHeader_meetsO (w := w)
    (hpB.get (n := "bipBaseInitHeader") (b := fun _ => bipBaseInitHeader) (by simp [bipColorMod]))
  have hBTV : ∃ KFill C0, Meets w p (idx "bipBaseTouchVert")
      (bipBaseTouchVertSpec.withCost fun x _ => KFill * x.2.2.2.1.getD x.2.2.2.2 0 + C0) := by
    obtain ⟨KT, hKT⟩ := hVSTouch
    obtain ⟨KF, hKF⟩ := hVSFill
    exact ⟨KF, KT * 1 + KF + 50, bipBaseTouchVert_meets
      (hpB.get (n := "bipBaseTouchVert") (b := fun idx => bipBaseTouchVert (idx "vsetsTouch") (idx "vsetsFillAll")) (by simp [bipColorMod]))
      hKT hKF⟩
  have hBCnt := bipBaseCountDegs_meetsO hw
    (hpB.get (n := "bipBaseCountDegs") (b := fun _ => bipBaseCountDegs) (by simp [bipColorMod]))
  have hBTA := bipBaseTouchAll_meetsO
    (hpB.get (n := "bipBaseTouchAll") (b := fun idx => bipBaseTouchAll (idx "bipBaseTouchVert")) (by simp [bipColorMod]))
    hBTV
  have hBInit := bipBaseInit_meetsO
    (hpB.get (n := "bipBaseInit") (b := fun idx => bipBaseInit (idx "colorCountInitZero") (idx "vsetsInit") (idx "bipBaseCountDegs") (idx "bipBaseTouchAll")) (by simp [bipColorMod]))
    hCCInit0 hVSInit hBCnt hBTA
  have hBClear := bipBaseClear_meetsO
    (hpB.get (n := "bipBaseClear") (b := fun idx => bipBaseClear (idx "bipBaseUncolor") (idx "colorCountClear") (idx "vsetsClear")) (by simp [bipColorMod]))
    hBUn hCCClear hVSClear
  -- Single-view operations
  have hVInit := bipViewInit_meetsO (w := w)
    (hpB.get (n := "bipViewInit") (b := fun _ => bipViewInit) (by simp [bipColorMod]))
  have hVGet := bipViewGetColor_meetsO
    (hpB.get (n := "bipViewGetColor") (b := fun idx => bipViewGetColor (idx "bipBaseGetColor")) (by simp [bipColorMod])) hBGetF
  have hVEOC := bipViewEdgeOfColor_meetsO
    (hpB.get (n := "bipViewEdgeOfColor") (b := fun idx => bipViewEdgeOfColor (idx "bipBaseEdgeOfColor")) (by simp [bipColorMod])) hBEOCF
  have hVEOCWith_c : Meets w p (idx "bipViewEdgeOfColor") (bipViewEdgeOfColorWithSpec.withCost fun _ _ => 85) :=
    bipViewEdgeOfColor_with_meets
      (hpB.get (n := "bipViewEdgeOfColor") (b := fun idx => bipViewEdgeOfColor (idx "bipBaseEdgeOfColor")) (by simp [bipColorMod])) hBEOCF_c
  have hVWrite := bipViewWriteSlot_meetsO (w := w)
    (hpB.get (n := "bipViewWriteSlot") (b := fun _ => bipViewWriteSlot) (by simp [bipColorMod]))
  have hVWrite_c := bipViewWriteSlot_meets (w := w)
    (hpB.get (n := "bipViewWriteSlot") (b := fun _ => bipViewWriteSlot) (by simp [bipColorMod]))
  have hVPush := bipViewPushFreed_meetsO (w := w)
    (hpB.get (n := "bipViewPushFreed") (b := fun _ => bipViewPushFreed) (by simp [bipColorMod]))
  have hVUn := bipViewUncolor_meetsO
    (hpB.get (n := "bipViewUncolor") (b := fun idx => bipViewUncolor (idx "bipViewWriteSlot") (idx "bipViewPushFreed")) (by simp [bipColorMod]))
    hVWrite hVPush
  have hVCol := bipViewColor_meetsO
    (hpB.get (n := "bipViewColor") (b := fun idx => bipViewColor (idx "bipViewWriteSlot")) (by simp [bipColorMod])) hVWrite
  have hVSet := bipViewSetColor_meetsO
    (hpB.get (n := "bipViewSetColor") (b := fun idx => bipViewSetColor (idx "bipBaseGetEnds") (idx "bipViewGetColor") (idx "bipViewUncolor") (idx "bipViewColor")) (by simp [bipColorMod]))
    hBEnds hVGet hVUn hVCol
  have hVPeekF_c := bipViewPeekFreed_meets (w := w)
    (hpB.get (n := "bipViewPeekFreed") (b := fun _ => bipViewPeekFreed) (by simp [bipColorMod]))
  have hVPopF_c := bipViewPopFreed_meets (w := w)
    (hpB.get (n := "bipViewPopFreed") (b := fun _ => bipViewPopFreed) (by simp [bipColorMod]))
  have hVScanF : MeetsO w p (idx "bipViewScanFreed") bipViewScanFreedSpec fun _ _ => 1 :=
    MeetsO.of_meets (bipViewScanFreed_meets
      (hpB.get (n := "bipViewScanFreed") (b := fun idx => bipViewScanFreed (idx "bipViewPeekFreed") (idx "bipViewPopFreed") (idx "bipViewEdgeOfColor")) (by simp [bipColorMod]))
      hVPeekF_c hVPopF_c hVEOCWith_c) ⟨310, fun _ => by simp⟩
  have hVPeekC_c := bipViewPeekCur_meets (w := w)
    (hpB.get (n := "bipViewPeekCur") (b := fun _ => bipViewPeekCur) (by simp [bipColorMod]))
  have hVAdvC_c : Meets w p (idx "bipViewAdvCur") (bipViewAdvCurSpec.withCost fun _ _ => 105) :=
    bipViewAdvCur_meets
      (hpB.get (n := "bipViewAdvCur") (b := fun idx => bipViewAdvCur (idx "bipViewWriteSlot")) (by simp [bipColorMod])) hVWrite_c
  have hVScanC : MeetsO w p (idx "bipViewScanCur") bipViewScanCurSpec fun _ _ => 1 :=
    MeetsO.of_meets (bipViewScanCur_meets
      (hpB.get (n := "bipViewScanCur") (b := fun idx => bipViewScanCur (idx "bipViewPeekCur") (idx "bipViewAdvCur") (idx "bipBaseFrozenMissLen") (idx "bipBaseFrozenMissAt") (idx "bipViewEdgeOfColor")) (by simp [bipColorMod]))
      hVPeekC_c hVAdvC_c hBMLen_c hBMAt_c hVEOCWith_c) ⟨430, fun _ => by simp⟩
  have hVMiss := bipViewMissingColor_meetsO
    (hpB.get (n := "bipViewMissingColor") (b := fun idx => bipViewMissingColor (idx "bipViewScanFreed") (idx "bipViewScanCur")) (by simp [bipColorMod]))
    hVScanF hVScanC
  have hVZLog := bipViewZeroLogged_meetsO hw
    (hpB.get (n := "bipViewZeroLogged") (b := fun _ => bipViewZeroLogged) (by simp [bipColorMod]))
  have hVZFr := bipViewZeroFreed_meetsO hw
    (hpB.get (n := "bipViewZeroFreed") (b := fun _ => bipViewZeroFreed) (by simp [bipColorMod]))
  have hVZHdr := bipViewZeroHeader_meetsO (w := w)
    (hpB.get (n := "bipViewZeroHeader") (b := fun _ => bipViewZeroHeader) (by simp [bipColorMod]))
  have hVDis := bipViewDiscard_meetsO
    (hpB.get (n := "bipViewDiscard") (b := fun idx => bipViewDiscard (idx "bipViewZeroLogged") (idx "bipViewZeroFreed") (idx "bipViewZeroHeader")) (by simp [bipColorMod]))
    hVZLog hVZFr hVZHdr
  have hVP1 := bipViewCommitPass1_meetsO
    (hpB.get (n := "bipViewCommitPass1") (b := fun idx => bipViewCommitPass1 (idx "bipBaseUncolor")) (by simp [bipColorMod]))
    hBUn
  have hVP2 := bipViewCommitPass2_meetsO
    (hpB.get (n := "bipViewCommitPass2") (b := fun idx => bipViewCommitPass2 (idx "bipBaseSetColor")) (by simp [bipColorMod]))
    hBSet
  have hVCom := bipViewCommit_meetsO
    (hpB.get (n := "bipViewCommit") (b := fun idx => bipViewCommit (idx "bipViewZeroLogged") (idx "bipViewZeroFreed") (idx "bipViewZeroHeader") (idx "bipViewCommitPass1") (idx "bipViewCommitPass2")) (by simp [bipColorMod]))
    hVZLog hVZFr hVZHdr hVP1 hVP2
  -- Multi-view operations
  have hMVInit := bipViewsInitAll_meetsO
    (hpB.get (n := "bipViewsInitAll") (b := fun idx => bipViewsInitAll (idx "bipViewInit")) (by simp [bipColorMod])) hVInit
  have hMVDis := bipViewsDiscardRange_meetsO
    (hpB.get (n := "bipViewsDiscardRange") (b := fun idx => bipViewsDiscardRange (idx "bipViewDiscard")) (by simp [bipColorMod])) hVDis
  have hMVCom := bipViewsCommitWinner_meetsO
    (hpB.get (n := "bipViewsCommitWinner") (b := fun idx => bipViewsCommitWinner (idx "bipViewsDiscardRange") (idx "bipViewCommit")) (by simp [bipColorMod]))
    hMVDis hVCom
  exact ⟨hBHdr, hBInit, hBClear, hBGet, hBEOC, hBMiss, hBTLC, hBCCC, hBSet,
    hVInit, hVGet, hVEOC, hVSet, hVMiss, hVDis, hVCom, hMVInit, hMVDis, hMVCom⟩

end Sec3

end Vizing
