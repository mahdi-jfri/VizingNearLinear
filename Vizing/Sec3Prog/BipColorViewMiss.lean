module

public import Vizing.Sec3Prog.BipColorViewOps

/-!
# Parallel views: amortized `O(1)` missing-color query (`bipViewMissingColor`)

Implements and verifies `bipViewMissingColor` on top of `bipBaseFrozen` and `bipView`
(`Vizing/Sec3Prog/BipColorViewDef.lean`):

* `bipViewWith P`: refines `bipView` with a pure predicate `P : BipViewArrays → Prop`.
* `bipViewEdgeOfColor_with_meets`: `bipViewEdgeOfColor` preserves any pure predicate `P` on `A`.
* `bipViewPeekFreed`, `bipViewPopFreed`, `bipViewScanFreed`: drains stale entries from vertex
  `u`'s `freed` list, paying each pop with `bipViewFreeCred` credits released from `bipViewPot`.
* `bipViewPeekCur`, `bipViewAdvCur`, `bipViewScanCur`: advances `cursor[u]` past occupied
  base-missing colors, paying each step with `bipViewCurCred` credits released from `bipViewPot`,
  and guaranteed to find a missing color by `freed_complete` and `cursor_complete`.
* `bipViewMissingColor`: combines `bipViewScanFreed` and `bipViewScanCur` to return a certified
  color `c ∈ G.miss cfg.Δ χ_view u` in `O(1)` amortized time whenever
  `(G.miss cfg.Δ χ_view u ∩ Finset.Icc 1 (G.deg u)).Nonempty`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### `bipViewWith P`: refining `bipView` with a pure predicate on `BipViewArrays` -/

/-- `bipView` refined by a pure predicate `P` on the underlying `BipViewArrays`. -/
noncomputable def bipViewWith (P : BipViewArrays → Prop) (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) : Assn :=
  ⨆ (A : BipViewArrays),
    ⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A ∧ P A⌝ *
    $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
    bipViewHeader vh vcfg A *
    Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
    Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
    Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
    Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
    Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert

theorem bipViewWith_eq (P : BipViewArrays → Prop) (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    bipViewWith P vh vcfg G χ_base χ_view missL0 numSets =
      ⨆ (A : BipViewArrays),
        ⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A ∧ P A⌝ *
        $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
        (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
        (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
        (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
        (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
        (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
        (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
        (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
        (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
        Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
        Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
        Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
        Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
        Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert := by
  simp only [bipViewWith, bipViewHeader, mul_assoc]

theorem bipViewWith_intro {P : BipViewArrays → Prop} {vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    {A : BipViewArrays} (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A) (hP : P A) :
    $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
      (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
      (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
      (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
      (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
      (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
      (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
      (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
      (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
      Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
      Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
      Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
      Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
      Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert ≤
    bipViewWith P vh vcfg G χ_base χ_view missL0 numSets * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  rw [bipViewWith_eq]
  refine le_trans ?_ (Assn.le_iSup_of A le_rfl)
  rw [Assn.pure_of_holds ⟨hI, hP⟩, one_mul]

theorem bipViewWith_intro_nocred {P : BipViewArrays → Prop} {vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    {A : BipViewArrays} (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A) (hP : P A) :
    (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
      (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
      (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
      (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
      (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
      (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
      (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
      (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
      Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
      Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
      Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
      Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
      Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert ≤
    $ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) *
      bipViewWith P vh vcfg G χ_base χ_view missL0 numSets * Assn.gc := by
  have h0 := bipViewWith_intro (vh := vh) hI hP
  have h1 : $ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) *
      ($ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
        ((vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
          (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
          (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
          (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
          (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
          (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
          (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
          (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
          Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
          Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
          Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
          Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
          Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert)) ≤
      $ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) *
        (bipViewWith P vh vcfg G χ_base χ_view missL0 numSets * Assn.gc) :=
    Assn.mul_le_mul_of_le le_rfl (by simpa only [mul_assoc] using h0)
  rw [← mul_assoc, Assn.credits_mul_credits, neg_add_cancel, Assn.credits_zero, one_mul,
    ← mul_assoc] at h1
  simpa only [mul_assoc] using h1

theorem bipViewWith_mono {P Q : BipViewArrays → Prop} {vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    (hPQ : ∀ A, BipViewInv vcfg G χ_base χ_view missL0 numSets A → P A → Q A) :
    bipViewWith P vh vcfg G χ_base χ_view missL0 numSets ≤
      bipViewWith Q vh vcfg G χ_base χ_view missL0 numSets := by
  refine iSup_le fun A => Assn.le_iSup_of A ?_
  simp only [mul_assoc]
  exact Assn.pure_mul_le.mpr fun ⟨hI, hP⟩ => Assn.le_pure_mul ⟨hI, hPQ A hI hP⟩ le_rfl

theorem bipViewWith_le_bipView (P : BipViewArrays → Prop) (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    bipViewWith P vh vcfg G χ_base χ_view missL0 numSets ≤
      bipView vh vcfg G χ_base χ_view missL0 numSets := by
  refine iSup_le fun A => Assn.le_iSup_of A ?_
  simp only [mul_assoc]
  exact Assn.pure_mul_le.mpr fun ⟨hI, _⟩ => Assn.le_pure_mul hI le_rfl

theorem noDebt_bipViewWith (P : BipViewArrays → Prop) (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    Assn.NoDebt (bipViewWith P vh vcfg G χ_base χ_view missL0 numSets) :=
  Assn.noDebt_iSup fun A => by
    have h0 : Assn.NoDebt (⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A ∧ P A⌝ *
        $ (bipViewPot vcfg G χ_view missL0 A : ℤ) * bipViewHeader vh vcfg A) :=
      ((Assn.noDebt_pure _).mul (Assn.noDebt_credits (Int.natCast_nonneg _))).mul
        (noDebt_bipViewHeader _ _ _)
    exact ((((((((((h0.mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _))

instance Affine.bipViewWith {P : BipViewArrays → Prop} {vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ} :
    Affine (bipViewWith P vh vcfg G χ_base χ_view missL0 numSets) :=
  ⟨noDebt_bipViewWith P vh vcfg G χ_base χ_view missL0 numSets⟩

theorem WordFact.bipViewWith {w : ℕ} (P : BipViewArrays → Prop) (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    WordFact w (bipViewWith P vh vcfg G χ_base χ_view missL0 numSets)
      (1 ≤ vcfg.Δ ∧ numSets ≤ vcfg.cap ∧ G.IsPartialColoring vcfg.Δ χ_view ∧
        vh + 18 ≤ 2 ^ w ∧ 17 < 2 ^ w ∧ vcfg.n < 2 ^ w ∧ vcfg.m < 2 ^ w ∧
        vcfg.Δ < 2 ^ w ∧ vcfg.cap < 2 ^ w) :=
  (WordFact.bipView vh vcfg G χ_base χ_view missL0 numSets).of_le
    (bipViewWith_le_bipView P vh vcfg G χ_base χ_view missL0 numSets)

instance AtomWords.bipViewWith {w vh : ℕ} {P : BipViewArrays → Prop} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ} :
    AtomWords w (bipViewWith P vh vcfg G χ_base χ_view missL0 numSets)
      (1 ≤ vcfg.Δ ∧ numSets ≤ vcfg.cap ∧ G.IsPartialColoring vcfg.Δ χ_view ∧
        vh + 18 ≤ 2 ^ w ∧ 17 < 2 ^ w ∧ vcfg.n < 2 ^ w ∧ vcfg.m < 2 ^ w ∧
        vcfg.Δ < 2 ^ w ∧ vcfg.cap < 2 ^ w) :=
  ⟨WordFact.bipViewWith P vh vcfg G χ_base χ_view missL0 numSets⟩

/-- `bipViewEdgeOfColor` preserves any pure predicate `P : BipViewArrays → Prop`. -/
def bipViewEdgeOfColorWithSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ ×
      (BipViewArrays → Prop)) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets, P⟩ args =>
    ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ) (c : ℕ),
      ⌜args = [bh, vh, u, c] ∧ u < cfg.n ∧ 1 ≤ c ∧ c ≤ cfg.Δ⌝ *
      bipBaseFrozen bh cfg G χ_base missL0 *
      bipViewWith P vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets, P⟩ args v =>
    ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ) (c : ℕ),
      ⌜args = [bh, vh, u, c] ∧ ∀ hu : u < cfg.n, EdgeOfColorSpec G χ_view ⟨u, hu⟩ c v⌝ *
      bipBaseFrozen bh cfg G χ_base missL0 *
      bipViewWith P vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets

theorem bipViewEdgeOfColor_with_meets {w : ℕ} {p : Program} {f fBaseEOC : ℕ} {FBase : ℕ}
    (hp : p.procs[f]? = some (bipViewEdgeOfColor fBaseEOC))
    (hBase : Meets w p fBaseEOC (bipBaseFrozenEdgeOfColorSpec.withCost fun _ _ => FBase)) :
    Meets w p f (bipViewEdgeOfColorWithSpec.withCost fun _ _ => FBase + 50) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets, P⟩ with hu hc1 hc2
  sep_apply bipViewWith_eq P vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  sep_words
  have hI : BipViewInv (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets A := h
  have hP : P A := h_1
  have hovL : A.ovInc.length = cfg.n * cfg.Δ := hI.ovInc_len
  have hslot : u * cfg.Δ + (c - 1) < cfg.n * cfg.Δ := by
    have h1 : (u + 1) * cfg.Δ ≤ cfg.n * cfg.Δ := Nat.mul_le_mul_right cfg.Δ hu
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hinc_w : cfg.n * cfg.Δ ≤ 2 ^ w := by
    have hpos : 0 < cfg.n * cfg.Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hslot
    have hne : A.ovInc ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have := ‹A.ovInc ≠ [] → (vcfg.withDims cfg.n cfg.m cfg.Δ).ovIncBase + A.ovInc.length ≤ 2 ^ w› hne
    wr_omega
  sep_step; sep_step
  dsimp only [BipViewCfg.withDims] at hΔ
  subst Δ
  subst ovIncBase
  sep_step; sep_step
  · have hov_s : ov = A.ovInc[u * cfg.Δ + (c - 1)]'(by wr_omega) := by simpa using hov
    have hov_pos : 0 < A.ovInc.getD (u * cfg.Δ + (c - 1)) 0 := by
      rw [List.getD_eq_getElem A.ovInc 0 (by wr_omega), ← hov_s]; exact hcond
    sep_run
    · sep_apply bipViewWith_intro_nocred hI hP
      sep_entail
    · intro hu'
      have h1 := (hI.ovInc_spec ⟨u, hu'⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)).2 hov_pos
      dsimp only [BipViewCfg.withDims] at h1
      rwa [List.getD_eq_getElem A.ovInc 0 (by wr_omega), ← hov_s] at h1
  · have hov_s : ov = A.ovInc[u * cfg.Δ + (c - 1)]'(by wr_omega) := by simpa using hov
    have hov0 : A.ovInc.getD (u * cfg.Δ + (c - 1)) 0 = 0 := by
      rw [List.getD_eq_getElem A.ovInc 0 (by wr_omega), ← hov_s]; omega
    sep_step
    sep_step from ⟨cfg, G, χ_base, missL0⟩ with hbase_res
    sep_run
    · sep_apply bipViewWith_intro_nocred hI hP
      sep_entail
    · intro hu'
      exact (hI.ovInc_spec ⟨u, hu'⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)).1 hov0 _ (hbase_res hu')

/-! ### Freed-list peek, pop-and-peek, and scan (`bipViewScanFreed`) -/

/-- Pure predicate recording the head color `c` and remaining chain length `rem` of vertex `u`'s
freed list. -/
def FreedHeadPred (Δ u c rem : ℕ) (A : BipViewArrays) : Prop :=
  (c = 0 ↔ A.freedHead.getD u 0 = 0) ∧
  (0 < c → ∃ nd, A.freedHead.getD u 0 = nd + 1 ∧ A.freedCol.getD nd 0 = c ∧ c ∈ Finset.Icc 1 Δ) ∧
  (freedChain A.freedCol A.freedNext (A.freedHead.getD u 0)).length = rem

wram_def bipViewPeekFreed (vh, u) {
  fhBase := mem[vh + 14]
  hd := mem[fhBase + u]
  if hd == 0 {
    return 0
  }
  fcBase := mem[vh + 15]
  return mem[fcBase + (hd - 1)]
}

def bipViewPeekFreedSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (vh : ℕ) (u : ℕ),
    ⌜args = [vh, u] ∧ u < vcfg.n⌝ *
    bipView vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args c =>
    ⨆ (vh : ℕ) (u : ℕ) (rem : ℕ),
      ⌜args = [vh, u] ∧ (0 < c → 1 ≤ c ∧ c ≤ vcfg.Δ)⌝ *
      bipViewWith (FreedHeadPred vcfg.Δ u c rem) vh vcfg G χ_base χ_view missL0 numSets

theorem bipViewPeekFreed_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewPeekFreed) :
    Meets w p f (bipViewPeekFreedSpec.withCost fun _ _ => 50) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hu
  sep_apply bipView_eq vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have hfhL := h.freedHead_len
  have hfcL := h.freedCol_len
  have hhd_eq : A.freedHead[u]'(by wr_omega) = A.freedHead.getD u 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; sep_step; sep_step
  · have hhd0 : A.freedHead.getD u 0 = 0 := by rw [← hhd_eq, ← hhd]; exact hcond
    sep_run
    sep_apply bipViewWith_intro_nocred (P := FreedHeadPred vcfg.Δ u 0 0) h
      ⟨by rw [hhd0], by omega, by rw [hhd0, freedChain_zero]; rfl⟩
    sep_entail
  · have hhd_pos : 0 < A.freedHead.getD u 0 := by rw [← hhd_eq, ← hhd]; omega
    subst hd
    set nd := A.freedHead[u]'(by wr_omega) - 1
    have hnd_lt : nd < A.freedUsed := by have := h.freedHead_le u hu; omega
    have hnd_cap : nd < 2 * vcfg.cap := by have := h.freedUsed_le; have := h.numSets_le; omega
    have hspec := h.freedNode_spec nd hnd_lt
    have hc_eq : A.freedCol[nd]'(by wr_omega) = A.freedCol.getD nd 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hc1 : 1 ≤ A.freedCol.getD nd 0 := (Finset.mem_Icc.mp hspec.2.1).1
    have hc2 : A.freedCol.getD nd 0 ≤ vcfg.Δ := (Finset.mem_Icc.mp hspec.2.1).2
    have hF : FreedHeadPred vcfg.Δ u (A.freedCol[nd]'(by wr_omega))
        (freedChain A.freedCol A.freedNext (A.freedHead.getD u 0)).length A :=
      ⟨by rw [hc_eq]; constructor <;> omega,
       fun _ => ⟨nd, by omega, hc_eq.symm, by rw [hc_eq]; exact hspec.2.1⟩, rfl⟩
    sep_run
    sep_apply bipViewWith_intro_nocred h hF
    sep_entail
    intro _; rw [hc_eq]; exact ⟨hc1, hc2⟩

wram_def bipViewPopFreed (vh, u) {
  fhBase := mem[vh + 14]
  fnBase := mem[vh + 16]
  hd := mem[fhBase + u]
  nxt := mem[fnBase + (hd - 1)]
  mem[fhBase + u] := nxt
  if nxt == 0 {
    return 0
  }
  fcBase := mem[vh + 15]
  return mem[fcBase + (nxt - 1)]
}

/-- Pop the head node of vertex `u`'s freed list (when its color `c` is NOT missing under `χ_view`)
and return the new head color `c'` (`0` if empty), releasing `bipViewFreeCred` credits from
`bipViewPot` and decreasing `rem` by `1`. -/
def bipViewPopFreedSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets, c, rem⟩ args => ⨆ (vh : ℕ) (u : ℕ),
    ⌜args = [vh, u] ∧ 0 < c ∧ ∃ hu : u < vcfg.n, c ∉ G.miss vcfg.Δ χ_view ⟨u, hu⟩⌝ *
    bipViewWith (FreedHeadPred vcfg.Δ u c rem) vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets, _, rem⟩ args c' => ⨆ (vh : ℕ) (u : ℕ),
    ⌜args = [vh, u] ∧ 0 < rem ∧ (0 < c' → 1 ≤ c' ∧ c' ≤ vcfg.Δ)⌝ *
    $ (bipViewFreeCred : ℤ) *
    bipViewWith (FreedHeadPred vcfg.Δ u c' (rem - 1)) vh vcfg G χ_base χ_view missL0 numSets

private theorem bipViewInv_popFreed {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)} {χ_base χ_view : Fin vcfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {numSets u c nd : ℕ} {A : BipViewArrays}
    (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A)
    (hu : u < vcfg.n) (hnot_miss : c ∉ G.miss vcfg.Δ χ_view ⟨u, hu⟩)
    (hhd_nd : A.freedHead.getD u 0 = nd + 1) (hcol_nd : A.freedCol.getD nd 0 = c) :
    let A' : BipViewArrays := { A with freedHead := A.freedHead.set u (A.freedNext.getD nd 0) }
    BipViewInv vcfg G χ_base χ_view missL0 numSets A' ∧
    bipViewPot vcfg G χ_view missL0 A' + bipViewFreeCred = bipViewPot vcfg G χ_view missL0 A ∧
    freedChain A.freedCol A.freedNext (A.freedHead.getD u 0) =
      c :: freedChain A.freedCol A.freedNext (A.freedNext.getD nd 0) := by
  have hfhL := hI.freedHead_len
  have hnd_lt : nd < A.freedUsed := by have := hI.freedHead_le u hu; omega
  have hspec := hI.freedNode_spec nd hnd_lt
  have hchain_old : freedChain A.freedCol A.freedNext (A.freedHead.getD u 0) =
      c :: freedChain A.freedCol A.freedNext (A.freedNext.getD nd 0) := by
    rw [hhd_nd, freedChain_succ hspec.1, hcol_nd]
  let A' : BipViewArrays := { A with freedHead := A.freedHead.set u (A.freedNext.getD nd 0) }
  have hphiFree_drop : phiFree vcfg.n A'.freedHead A'.freedCol A'.freedNext + 1 =
      phiFree vcfg.n A.freedHead A.freedCol A.freedNext :=
    phiFree_pop hfhL ⟨u, hu⟩ hhd_nd hspec.1
  have hpot_drop : bipViewPot vcfg G χ_view missL0 A' + bipViewFreeCred =
      bipViewPot vcfg G χ_view missL0 A := by
    unfold bipViewPot; dsimp only [A']; rw [← hphiFree_drop]; ring
  have hI' : BipViewInv vcfg G χ_base χ_view missL0 numSets A' := {
    delta_pos := hI.delta_pos
    ovPhiBase_ge := hI.ovPhiBase_ge
    ovIncBase_ge := hI.ovIncBase_ge
    numSets_le := hI.numSets_le
    isPartial_view := hI.isPartial_view
    ovPhi_len := hI.ovPhi_len
    modEdges_len := hI.modEdges_len
    numModEdges_le := hI.numModEdges_le
    ovPhi_eq := hI.ovPhi_eq
    modEdges_nodup := hI.modEdges_nodup
    modEdges_active := hI.modEdges_active
    modEdges_complete := hI.modEdges_complete
    modEdges_tail_zero := hI.modEdges_tail_zero
    ovInc_len := hI.ovInc_len
    modInc_len := hI.modInc_len
    numModInc_le := hI.numModInc_le
    ovInc_spec := hI.ovInc_spec
    modInc_nodup := hI.modInc_nodup
    modInc_active := hI.modInc_active
    modInc_complete := hI.modInc_complete
    modInc_tail_zero := hI.modInc_tail_zero
    cursor_len := hI.cursor_len
    modCur_len := hI.modCur_len
    numModCur_pot_le := hI.numModCur_pot_le
    cursor_le := hI.cursor_le
    modCur_nodup := hI.modCur_nodup
    modCur_active := hI.modCur_active
    modCur_complete := hI.modCur_complete
    modCur_tail_zero := hI.modCur_tail_zero
    freedHead_len := by simp [A', hfhL]
    freedCol_len := hI.freedCol_len
    freedNext_len := hI.freedNext_len
    freedVert_len := hI.freedVert_len
    freedUsed_le := hI.freedUsed_le
    freedHead_le := fun w hw => by
      dsimp only [A']; rw [puf_getD_set, hfhL]
      split_ifs
      · omega
      · exact hI.freedHead_le w hw
    freedNode_spec := hI.freedNode_spec
    freedHead_in_vert := fun w hw hpos => by
      by_cases hwu : w = u
      · subst hwu; exact hI.freedHead_in_vert w hw (by omega)
      · dsimp only [A'] at hpos; rw [puf_getD_set, hfhL] at hpos
        simp only [hwu, false_and, ↓reduceIte] at hpos
        exact hI.freedHead_in_vert w hw hpos
    freed_tail_zero := hI.freed_tail_zero
    freed_complete := fun w c' hc'_view hc'_deg hc'_notbase => by
      dsimp only [A']; rw [puf_getD_set, hfhL]
      by_cases hwu : w.1 = u
      · have hw_eq : w = ⟨u, hu⟩ := Fin.ext hwu; subst hw_eq
        simp only [hu, and_self, ↓reduceIte]
        have hm := hI.freed_complete ⟨u, hu⟩ c' hc'_view hc'_deg hc'_notbase
        rw [hchain_old, List.mem_cons] at hm
        exact hm.resolve_left (fun heq => hnot_miss (heq ▸ hc'_view))
      · simp only [hwu, false_and, ↓reduceIte]
        exact hI.freed_complete w c' hc'_view hc'_deg hc'_notbase
    cursor_complete := fun w hdeg i hi hc'_view => by
      dsimp only [A']; rw [puf_getD_set, hfhL]
      by_cases hwu : w.1 = u
      · have hw_eq : w = ⟨u, hu⟩ := Fin.ext hwu; subst hw_eq
        simp only [hu, and_self, ↓reduceIte]
        have hm := hI.cursor_complete ⟨u, hu⟩ hdeg i hi hc'_view
        rw [hchain_old, List.mem_cons] at hm
        exact hm.resolve_left (fun heq => hnot_miss (heq ▸ hc'_view))
      · simp only [hwu, false_and, ↓reduceIte]
        exact hI.cursor_complete w hdeg i hi hc'_view
  }
  exact ⟨hI', hpot_drop, hchain_old⟩

theorem bipViewPopFreed_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewPopFreed) :
    Meets w p f (bipViewPopFreedSpec.withCost fun _ _ => 75) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets, c, rem⟩ with hc_pos hpre
  obtain ⟨hu, hnot_miss⟩ := hpre
  sep_apply bipViewWith_eq (FreedHeadPred vcfg.Δ u c rem) vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A := h
  obtain ⟨_, hhd_ex, hrem_eq⟩ := h_1
  obtain ⟨nd, hhd_nd, hcol_nd, _⟩ := hhd_ex hc_pos
  have hfhL := hI.freedHead_len
  have hfcL := hI.freedCol_len
  have hfnL := hI.freedNext_len
  have hhd_eq : A.freedHead[u]'(by wr_omega) = nd + 1 := by
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hhd_nd
  have hnd_lt : nd < A.freedUsed := by have := hI.freedHead_le u hu; omega
  have hnd_cap : nd < 2 * vcfg.cap := by have := hI.freedUsed_le; have := hI.numSets_le; omega
  have hspec := hI.freedNode_spec nd hnd_lt
  have hnxt_eq : A.freedNext[nd]'(by wr_omega) = A.freedNext.getD nd 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  obtain ⟨hI', hpot_drop, hchain_old⟩ := bipViewInv_popFreed hI hu hnot_miss hhd_nd hcol_nd
  set A' : BipViewArrays := { A with freedHead := A.freedHead.set u (A.freedNext.getD nd 0) }
  have hrem_pos : 0 < rem := by rw [← hrem_eq, hchain_old]; simp
  have hrem' : (freedChain A'.freedCol A'.freedNext (A'.freedHead.getD u 0)).length = rem - 1 := by
    dsimp only [A']; rw [puf_getD_set, hfhL]; simp only [hu, and_self, ↓reduceIte]
    rw [← hrem_eq, hchain_old, List.length_cons, Nat.add_sub_cancel]
  sep_step; sep_step; sep_step
  have hhd_val : hd = nd + 1 := by rw [hhd, hhd_eq]
  clear hhd; subst hd
  sep_step
  have hnxt_val : nxt = A.freedNext.getD nd 0 := by rw [hnxt]; exact hnxt_eq
  clear hnxt; subst nxt
  sep_step; sep_step
  · -- `nxt = 0`
    have hfh'_u : A'.freedHead.getD u 0 = 0 := by
      dsimp only [A']; rw [puf_getD_set, hfhL]; simp only [hu, and_self, ↓reduceIte]; exact hcond
    have hF' : FreedHeadPred vcfg.Δ u 0 (rem - 1) A' :=
      ⟨by rw [hfh'_u], by omega, hrem'⟩
    sep_run
    sep_apply bipViewWith_intro_nocred hI' hF'
    sep_entail
  · -- `0 < nxt`
    set nd' := A.freedNext.getD nd 0 - 1
    have hnd'_lt : nd' < A.freedUsed := by have := hspec.1; omega
    have hnd'_cap : nd' < 2 * vcfg.cap := by have := hI.freedUsed_le; have := hI.numSets_le; omega
    have hspec' := hI.freedNode_spec nd' hnd'_lt
    have hc'_eq : A.freedCol[nd']'(by wr_omega) = A.freedCol.getD nd' 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hc'1 : 1 ≤ A.freedCol.getD nd' 0 := (Finset.mem_Icc.mp hspec'.2.1).1
    have hc'2 : A.freedCol.getD nd' 0 ≤ vcfg.Δ := (Finset.mem_Icc.mp hspec'.2.1).2
    have hfh'_u : A'.freedHead.getD u 0 = nd' + 1 := by
      dsimp only [A']; rw [puf_getD_set, hfhL]; simp only [hu, and_self, ↓reduceIte]; omega
    have hF' : FreedHeadPred vcfg.Δ u (A.freedCol[nd']'(by wr_omega)) (rem - 1) A' :=
      ⟨by rw [hc'_eq, hfh'_u]; constructor <;> omega,
       fun _ => ⟨nd', hfh'_u, hc'_eq.symm, by rw [hc'_eq]; exact hspec'.2.1⟩, hrem'⟩
    sep_run
    sep_apply bipViewWith_intro_nocred hI' hF'
    sep_entail
    intro _; rw [hc'_eq]; exact ⟨hc'1, hc'2⟩

wram_def bipViewScanFreed (fPeekF fPopF fEdgeOfColor : ℕ) (bh, vh, u) {
  c := fPeekF(vh, u)
  while 0 < c {
    occ := fEdgeOfColor(bh, vh, u, c)
    if occ == 0 {
      return c
    }
    c := fPopF(vh, u)
  }
  return 0
}

/-- Scan vertex `u`'s freed list in `O(1)` amortized time: returns either `c > 0` certified
`c ∈ G.miss cfg.Δ χ_view u`, or `0` with `A.freedHead[u] = 0`. -/
def bipViewScanFreedSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ),
    ⌜args = [bh, vh, u] ∧ u < cfg.n⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args c =>
    ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ),
      ⌜args = [bh, vh, u] ∧
        (0 < c → ∀ hu : u < cfg.n, c ∈ G.miss cfg.Δ χ_view ⟨u, hu⟩)⌝ *
      bipBaseFrozen bh cfg G χ_base missL0 *
      bipViewWith (fun A => c = 0 → A.freedHead.getD u 0 = 0)
        vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets

theorem bipViewScanFreed_meets {w : ℕ} {p : Program} {f fPeekF fPopF fEdgeOfColor : ℕ}
    (hp : p.procs[f]? = some (bipViewScanFreed fPeekF fPopF fEdgeOfColor))
    (hPeek : Meets w p fPeekF (bipViewPeekFreedSpec.withCost fun _ _ => 50))
    (hPop : Meets w p fPopF (bipViewPopFreedSpec.withCost fun _ _ => 75))
    (hEOC : Meets w p fEdgeOfColor (bipViewEdgeOfColorWithSpec.withCost fun _ _ => 85)) :
    Meets w p f (bipViewScanFreedSpec.withCost fun _ _ => 310) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hu
  sep_words
  have huniv : G.edges = Finset.univ := ‹G.edges = Finset.univ›
  sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view, missL0, numSets⟩ with hc_bnd
  · sep_while (fun (s : ℕ × ℕ × ℕ) =>
      ⟨[bh, vh, u, s.1, s.2.2],
       0 < s.1 → 1 ≤ s.1 ∧ s.1 ≤ cfg.Δ,
       230,
       [bipBaseFrozen bh cfg G χ_base missL0,
        bipViewWith (FreedHeadPred (vcfg.withDims cfg.n cfg.m cfg.Δ).Δ u s.1 s.2.1)
          vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets]⟩)
      (fun s => s.2.1)
      with ⟨cCur, remCur, occCur⟩
    · -- Loop body: `0 < cCur`
      obtain ⟨hc1, hc2⟩ := hinv hcond
      sep_step from ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets,
        FreedHeadPred (vcfg.withDims cfg.n cfg.m cfg.Δ).Δ u cCur remCur⟩ with heoc_res
      sep_step
      · -- `occ = 0`: found missing color `cCur`!
        have hmiss : cCur ∈ G.miss cfg.Δ χ_view ⟨u, hu⟩ :=
          (heoc_res hu).eq_zero_iff_miss huniv (Finset.mem_Icc.mpr ⟨hc1, hc2⟩) |>.mp hcond_1
        sep_apply bipViewWith_mono (vh := vh) (vcfg := vcfg.withDims cfg.n cfg.m cfg.Δ)
          (G := G) (χ_base := χ_base) (χ_view := χ_view) (missL0 := missL0) (numSets := numSets)
          (P := FreedHeadPred (vcfg.withDims cfg.n cfg.m cfg.Δ).Δ u cCur remCur)
          (Q := fun A => cCur = 0 → A.freedHead.getD u 0 = 0)
          (fun A _ hF => fun hc0 => hF.1.mp hc0)
        sep_run
      · -- `occ ≠ 0`: pop (releasing `bipViewFreeCred = 300` credits!) and continue with `remCur - 1 < remCur`!
        have hnot_miss : cCur ∉ G.miss cfg.Δ χ_view ⟨u, hu⟩ := fun hm =>
          hcond_1 ((heoc_res hu).eq_zero_iff_miss huniv (Finset.mem_Icc.mpr ⟨hc1, hc2⟩) |>.mpr hm)
        sep_step
        sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view, missL0, numSets, cCur, remCur⟩
        · exact ⟨hu, hnot_miss⟩
        · unfold bipViewFreeCred; wr_omega
    · -- Loop exit: `cCur = 0`, so `A.freedHead[u] = 0`!
      sep_apply bipViewWith_mono (vh := vh) (vcfg := vcfg.withDims cfg.n cfg.m cfg.Δ)
        (G := G) (χ_base := χ_base) (χ_view := χ_view) (missL0 := missL0) (numSets := numSets)
        (P := FreedHeadPred (vcfg.withDims cfg.n cfg.m cfg.Δ).Δ u cCur remCur)
        (Q := fun A => 0 = 0 → A.freedHead.getD u 0 = 0)
        (fun A _ hF => fun _ => hF.1.mp (by omega))
      sep_run
  · exact hu

/-! ### Cursor peek, advance (releasing `bipViewCurCred`), and scan (`bipViewScanCur`) -/

wram_def bipViewPeekCur (vh, u) {
  curBase := mem[vh + 12]
  return mem[curBase + u]
}

def bipViewPeekCurSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (vh : ℕ) (u : ℕ),
    ⌜args = [vh, u] ∧ u < vcfg.n⌝ *
    bipViewWith (fun A => A.freedHead.getD u 0 = 0) vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args cur => ⨆ (vh : ℕ) (u : ℕ),
    ⌜args = [vh, u] ∧ ∀ hu : u < vcfg.n, cur ≤ if 0 < G.deg ⟨u, hu⟩ then (missL0 u).length else 0⌝ *
    bipViewWith (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = cur)
      vh vcfg G χ_base χ_view missL0 numSets

theorem bipViewPeekCur_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewPeekCur) :
    Meets w p f (bipViewPeekCurSpec.withCost fun _ _ => 35) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hu
  sep_apply bipViewWith_eq (fun A => A.freedHead.getD u 0 = 0) vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A := h
  have hfh0 : A.freedHead.getD u 0 = 0 := h_1
  have hcurL := hI.cursor_len
  have hcur_eq : A.cursor[u]'(by wr_omega) = A.cursor.getD u 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_run
  · sep_apply bipViewWith_intro_nocred
      (P := fun B => B.freedHead.getD u 0 = 0 ∧ B.cursor.getD u 0 = A.cursor[u]'(by wr_omega))
      hI ⟨hfh0, hcur_eq.symm⟩
    sep_entail
  · intro hu'; rw [hcur_eq]; exact hI.cursor_le ⟨u, hu'⟩

wram_def bipViewAdvCur (fWriteSlot : ℕ) (vh, u, cur) {
  curBase := mem[vh + 12]
  modCurBase := mem[vh + 13]
  r := fWriteSlot(curBase, modCurBase, vh + 6, u, cur + 1)
  return cur + 1
}

/-- Advance `cursor[u]` from `cur` to `cur + 1` when `(missL0 u)[cur] + 1 ∉ G.miss Δ χ_view u`,
logging `u` in `modCur` if `cur = 0` and releasing `bipViewCurCred` credits from `bipViewPot`! -/
def bipViewAdvCurSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (vh : ℕ) (u : ℕ) (cur : ℕ),
    ⌜args = [vh, u, cur] ∧ cur < vcfg.Δ ∧
      ∃ hu : u < vcfg.n, 0 < G.deg ⟨u, hu⟩ ∧ cur < (missL0 u).length ∧
        (missL0 u).getD cur 0 + 1 ∉ G.miss vcfg.Δ χ_view ⟨u, hu⟩⌝ *
    bipViewWith (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = cur)
      vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args cur' => ⨆ (vh : ℕ) (u : ℕ) (cur : ℕ),
    ⌜args = [vh, u, cur] ∧ cur' = cur + 1⌝ *
    $ (bipViewCurCred : ℤ) *
    bipViewWith (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = cur + 1)
      vh vcfg G χ_base χ_view missL0 numSets

private theorem bipViewInv_advCur {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)} {χ_base χ_view : Fin vcfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {numSets u cur cnt' : ℕ} {A : BipViewArrays} {log' : List ℕ}
    (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A)
    (hu : u < vcfg.n) (hdeg : 0 < G.deg ⟨u, hu⟩) (hcur_lt : cur < (missL0 u).length)
    (hocc : (missL0 u).getD cur 0 + 1 ∉ G.miss vcfg.Δ χ_view ⟨u, hu⟩)
    (hcur_eq : A.cursor.getD u 0 = cur)
    (hlog' : LoggedOverlayInv vcfg.n (2 * vcfg.cap) cnt' (A.cursor.set u (cur + 1)) log')
    (hcnt'_le : cnt' ≤ A.numModCur + 1) :
    let A' : BipViewArrays := { A with numModCur := cnt', cursor := A.cursor.set u (cur + 1), modCur := log' }
    BipViewInv vcfg G χ_base χ_view missL0 numSets A' ∧
    bipViewPot vcfg G χ_view missL0 A' + bipViewCurCred = bipViewPot vcfg G χ_view missL0 A := by
  have hcurL := hI.cursor_len
  have hphiCur_drop : phiCur G vcfg.Δ χ_view missL0 (A.cursor.set u (cur + 1)) + 1 =
      phiCur G vcfg.Δ χ_view missL0 A.cursor := by
    have h0 := phiCur_advance (u := ⟨u, hu⟩) hcurL hdeg
      (by rw [hcur_eq]; exact hcur_lt) (by rw [hcur_eq]; exact hocc)
    rwa [hcur_eq] at h0
  let A' : BipViewArrays := { A with numModCur := cnt', cursor := A.cursor.set u (cur + 1), modCur := log' }
  have hpot_drop : bipViewPot vcfg G χ_view missL0 A' + bipViewCurCred =
      bipViewPot vcfg G χ_view missL0 A := by
    unfold bipViewPot; dsimp only [A']; rw [← hphiCur_drop]; ring
  have hI' : BipViewInv vcfg G χ_base χ_view missL0 numSets A' := {
    delta_pos := hI.delta_pos
    ovPhiBase_ge := hI.ovPhiBase_ge
    ovIncBase_ge := hI.ovIncBase_ge
    numSets_le := hI.numSets_le
    isPartial_view := hI.isPartial_view
    ovPhi_len := hI.ovPhi_len
    modEdges_len := hI.modEdges_len
    numModEdges_le := hI.numModEdges_le
    ovPhi_eq := hI.ovPhi_eq
    modEdges_nodup := hI.modEdges_nodup
    modEdges_active := hI.modEdges_active
    modEdges_complete := hI.modEdges_complete
    modEdges_tail_zero := hI.modEdges_tail_zero
    ovInc_len := hI.ovInc_len
    modInc_len := hI.modInc_len
    numModInc_le := hI.numModInc_le
    ovInc_spec := hI.ovInc_spec
    modInc_nodup := hI.modInc_nodup
    modInc_active := hI.modInc_active
    modInc_complete := hI.modInc_complete
    modInc_tail_zero := hI.modInc_tail_zero
    cursor_len := hlog'.arr_len
    modCur_len := hlog'.log_len
    numModCur_pot_le := by dsimp only [A']; have := hI.numModCur_pot_le; omega
    cursor_le := fun z => by
      dsimp only [A']; rw [puf_getD_set, hcurL]
      by_cases hzu : z.1 = u
      · have hz_eq : z = ⟨u, hu⟩ := Fin.ext hzu; subst hz_eq
        simp [hu, hdeg]; omega
      · simp only [hzu, false_and, ↓reduceIte]; exact hI.cursor_le z
    modCur_nodup := hlog'.nodup
    modCur_active := hlog'.active
    modCur_complete := hlog'.complete
    modCur_tail_zero := hlog'.tail_zero
    freedHead_len := hI.freedHead_len
    freedCol_len := hI.freedCol_len
    freedNext_len := hI.freedNext_len
    freedVert_len := hI.freedVert_len
    freedUsed_le := hI.freedUsed_le
    freedHead_le := hI.freedHead_le
    freedNode_spec := hI.freedNode_spec
    freedHead_in_vert := hI.freedHead_in_vert
    freed_tail_zero := hI.freed_tail_zero
    freed_complete := hI.freed_complete
    cursor_complete := fun z hz_deg i hi hc_miss => by
      dsimp only [A'] at hi ⊢
      rw [puf_getD_set, hcurL] at hi
      by_cases hzu : z.1 = u
      · have hz_eq : z = ⟨u, hu⟩ := Fin.ext hzu; subst hz_eq
        simp only [hu, and_self, ↓reduceIte] at hi
        by_cases hic : i = cur
        · subst hic; exact absurd hc_miss hocc
        · exact hI.cursor_complete ⟨u, hu⟩ hz_deg i (by dsimp only; omega) hc_miss
      · simp only [hzu, false_and, ↓reduceIte] at hi
        exact hI.cursor_complete z hz_deg i hi hc_miss
  }
  exact ⟨hI', hpot_drop⟩

theorem bipViewAdvCur_meets {w : ℕ} {p : Program} {f fWriteSlot : ℕ} {FWrite : ℕ}
    (hp : p.procs[f]? = some (bipViewAdvCur fWriteSlot))
    (hWrite : Meets w p fWriteSlot (bipViewWriteSlotSpec.withCost fun _ _ => FWrite)) :
    Meets w p f (bipViewAdvCurSpec.withCost fun _ _ => FWrite + 55) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hcurΔ hpre
  obtain ⟨hu, hdeg, hcur_lt, hocc⟩ := hpre
  sep_apply bipViewWith_eq (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = cur)
    vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A := h
  have hfh0 : A.freedHead.getD u 0 = 0 := h_1
  have hcur_eq : A.cursor.getD u 0 = cur := h_2
  have hcurL := hI.cursor_len
  have hmcL := hI.modCur_len
  have hLogCur : LoggedOverlayInv vcfg.n (2 * vcfg.cap) A.numModCur A.cursor A.modCur :=
    ⟨by have := hI.numModCur_pot_le; have := hI.numSets_le; omega,
     hI.cursor_len, hI.modCur_len, hI.modCur_nodup, hI.modCur_active,
     hI.modCur_complete, hI.modCur_tail_zero⟩
  have hphi_pos : 0 < phiCur G vcfg.Δ χ_view missL0 A.cursor := by
    have h0 := phiCur_advance (u := ⟨u, hu⟩) hcurL hdeg
      (by rw [hcur_eq]; exact hcur_lt) (by rw [hcur_eq]; exact hocc)
    omega
  have hroomCur : A.cursor.getD u 0 = 0 → A.numModCur < 2 * vcfg.cap := fun _ => by
    have := hI.numModCur_pot_le; have := hI.numSets_le; omega
  have hcur1_w : cur + 1 < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step
  obtain ⟨hI', hpot_drop⟩ := bipViewInv_advCur hI hu hdeg hcur_lt hocc hcur_eq
    ‹LoggedOverlayInv vcfg.n (2 * vcfg.cap) cnt' (A.cursor.set u (cur + 1)) log'› (by omega)
  set A' : BipViewArrays := { A with numModCur := cnt', cursor := A.cursor.set u (cur + 1), modCur := log' }
  have hcur'_u : A'.cursor.getD u 0 = cur + 1 := by
    dsimp only [A']; rw [puf_getD_set, hcurL]; simp [hu]
  sep_run
  sep_apply bipViewWith_intro_nocred (P := fun B => B.freedHead.getD u 0 = 0 ∧ B.cursor.getD u 0 = cur + 1)
    hI' ⟨hfh0, hcur'_u⟩
  sep_entail

wram_def bipViewScanCur (fPeekC fAdvC fMissLen fMissAt fEdgeOfColor : ℕ) (bh, vh, u) {
  cur := fPeekC(vh, u)
  len := fMissLen(bh, u)
  while cur < len {
    c := fMissAt(bh, u, cur)
    occ := fEdgeOfColor(bh, vh, u, c)
    if occ == 0 {
      return c
    }
    cur := fAdvC(vh, u, cur)
  }
  return 0
}

/-- Scan from `cursor[u]` up to `(missL0 u).length` given `freedHead[u] = 0` and
`(G.miss cfg.Δ χ_view u ∩ Finset.Icc 1 (G.deg u)).Nonempty`. By `freed_complete` and
`cursor_complete`, a valid missing color is GUARANTEED to be found in `O(1)` amortized time! -/
def bipViewScanCurSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ),
    ⌜args = [bh, vh, u] ∧
      ∃ hu : u < cfg.n, (G.miss cfg.Δ χ_view ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩)).Nonempty⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipViewWith (fun A => A.freedHead.getD u 0 = 0)
      vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args c => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ),
    ⌜args = [bh, vh, u] ∧ ∀ hu : u < cfg.n, c ∈ G.miss cfg.Δ χ_view ⟨u, hu⟩⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets

theorem bipViewScanCur_meets {w : ℕ} {p : Program}
    {f fPeekC fAdvC fMissLen fMissAt fEdgeOfColor : ℕ}
    (hp : p.procs[f]? = some (bipViewScanCur fPeekC fAdvC fMissLen fMissAt fEdgeOfColor))
    (hPeekC : Meets w p fPeekC (bipViewPeekCurSpec.withCost fun _ _ => 35))
    (hAdvC : Meets w p fAdvC (bipViewAdvCurSpec.withCost fun _ _ => 105))
    (hLen : Meets w p fMissLen (bipBaseFrozenMissLenSpec.withCost fun _ _ => 55))
    (hAt : Meets w p fMissAt (bipBaseFrozenMissAtSpec.withCost fun _ _ => 55))
    (hEOC : Meets w p fEdgeOfColor (bipViewEdgeOfColorWithSpec.withCost fun _ _ => 85)) :
    Meets w p f (bipViewScanCurSpec.withCost fun _ _ => 430) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hne
  obtain ⟨hu, hne_miss⟩ := hne
  sep_words
  -- `G.deg u > 0` because `Icc 1 (G.deg u)` is nonempty!
  obtain ⟨c0, hc0⟩ := hne_miss
  obtain ⟨hc0_miss, hc0_deg⟩ := Finset.mem_inter.mp hc0
  have hdeg_pos : 0 < G.deg ⟨u, hu⟩ := by
    have := Finset.mem_Icc.mp hc0_deg; omega
  have huniv : G.edges = Finset.univ := ‹G.edges = Finset.univ›
  have hL_spec := (‹∀ u : Fin cfg.n, 0 < G.deg u → (missL0 u.1).Nodup ∧ _› ⟨u, hu⟩ hdeg_pos)
  have hlen_le_Δ : (missL0 u).length ≤ cfg.Δ := by
    have h1 : (missL0 u).length = (G.miss cfg.Δ χ_base ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩)).card := by
      rw [← List.toFinset_card_of_nodup hL_spec.1, hL_spec.2]
      exact card_shiftDown fun c hc => (Finset.mem_Icc.mp (Finset.mem_inter.mp hc).2).1
    have h2 : (G.miss cfg.Δ χ_base ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩)).card ≤ G.deg ⟨u, hu⟩ := by
      calc _ ≤ (Finset.Icc 1 (G.deg ⟨u, hu⟩)).card := Finset.card_le_card Finset.inter_subset_right
        _ = G.deg ⟨u, hu⟩ := by rw [Nat.card_Icc]; omega
    have h3 := G.deg_le_maxDeg ⟨u, hu⟩
    omega
  sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view, missL0, numSets⟩ with hcur0_le
  · sep_step from ⟨cfg, G, χ_base, missL0⟩ with hlen_all
    have hlen_eq : len = (missL0 u).length := by simpa [hdeg_pos] using hlen_all hu
    sep_while (fun (s : ℕ × ℕ × ℕ) =>
      ⟨[bh, vh, u, s.1, len, s.2.1, s.2.2],
       s.1 ≤ (missL0 u).length,
       310,
       [bipBaseFrozen bh cfg G χ_base missL0,
        bipViewWith (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = s.1)
          vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets]⟩)
      (fun s => (missL0 u).length - s.1)
      with ⟨curC, cC, occC⟩
    · -- Loop body: `curC < len = (missL0 u).length`
      have hcur_lt : curC < (missL0 u).length := by omega
      have hcur_Δ : curC < cfg.Δ := by omega
      sep_step from ⟨cfg, G, χ_base, missL0⟩ with hc_all
      · have hc_eq : c = (missL0 u)[curC]'hcur_lt + 1 := hc_all hcur_lt
        have hc_Icc : c ∈ Finset.Icc 1 cfg.Δ := by
          have hm : (missL0 u)[curC]'hcur_lt ∈ (missL0 u).toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem hcur_lt)
          rw [hL_spec.2] at hm
          have hpos : ∀ y ∈ G.miss cfg.Δ χ_base ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩), 1 ≤ y :=
            fun y hy => (Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2).1
          have hmissB := (Finset.mem_inter.mp ((mem_shiftDown_iff hpos).mp hm)).1
          rw [hc_eq]; exact Finset.mem_Icc.mpr (mem_miss.mp hmissB).1
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_Icc).1
        have hc2 : c ≤ cfg.Δ := (Finset.mem_Icc.mp hc_Icc).2
        sep_step from ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets,
          fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = curC⟩ with heoc_all
        sep_step
        · -- `occ = 0`: found missing color `c`!
          have hmiss : c ∈ G.miss cfg.Δ χ_view ⟨u, hu⟩ :=
            (heoc_all hu).eq_zero_iff_miss huniv hc_Icc |>.mp hcond_1
          sep_apply bipViewWith_le_bipView (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = curC)
            vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
          sep_run
          intro _; exact hmiss
        · -- `occ ≠ 0`: advance `cursor[u]` (releasing `bipViewCurCred = 350` credits!)
          have hnot_miss : (missL0 u).getD curC 0 + 1 ∉ G.miss cfg.Δ χ_view ⟨u, hu⟩ := by
            rw [List.getD_eq_getElem _ _ hcur_lt, ← hc_eq]
            intro hm
            exact hcond_1 ((heoc_all hu).eq_zero_iff_miss huniv hc_Icc |>.mpr hm)
          sep_step
          sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view, missL0, numSets⟩
          · dsimp only [BipViewCfg.withDims]; omega
          · exact ⟨hu, hdeg_pos, hcur_lt, hnot_miss⟩
          · unfold bipViewCurCred; wr_omega
      · exact ⟨hu, hdeg_pos⟩
    · -- Loop exit: `curC = (missL0 u).length`, IMPOSSIBLE by `freed_complete` + `cursor_complete`!
      sep_apply bipViewWith_eq (fun A => A.freedHead.getD u 0 = 0 ∧ A.cursor.getD u 0 = curC)
        vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
      have hI : BipViewInv (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets A := h
      have hfh0 : A.freedHead.getD u 0 = 0 := h_1
      have hcur_A : A.cursor.getD u 0 = curC := h_2
      exfalso
      have hc0_base : c0 ∈ G.miss cfg.Δ χ_base ⟨u, hu⟩ := by
        by_contra hnot
        have hm := hI.freed_complete ⟨u, hu⟩ c0 hc0_miss hc0_deg hnot
        rw [hfh0, freedChain_zero] at hm
        exact List.not_mem_nil hm
      have hc0_shift : c0 - 1 ∈ (missL0 u).toFinset := by
        rw [hL_spec.2, mem_shiftDown_sub_iff (fun y hy => (Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2).1)
          (Finset.mem_Icc.mp hc0_deg).1]
        exact Finset.mem_inter.mpr ⟨hc0_base, hc0_deg⟩
      obtain ⟨i0, hi0, hget0⟩ := List.getElem_of_mem (List.mem_toFinset.mp hc0_shift)
      have hcur_eq_len : curC = (missL0 u).length := by omega
      have hi0_lt_cur : i0 < A.cursor.getD u 0 := by omega
      have hval0 : (missL0 u).getD i0 0 + 1 = c0 := by
        rw [List.getD_eq_getElem _ _ hi0, hget0]; have := (Finset.mem_Icc.mp hc0_deg).1; omega
      have hmem_chain := hI.cursor_complete ⟨u, hu⟩ hdeg_pos i0 hi0_lt_cur (by rw [hval0]; exact hc0_miss)
      rw [hfh0, freedChain_zero] at hmem_chain
      exact List.not_mem_nil hmem_chain
    · have hcur0 : cur ≤ if 0 < G.deg ⟨u, hu⟩ then (missL0 u).length else 0 := hcur0_le hu
      simp only [hdeg_pos, ↓reduceIte] at hcur0; exact hcur0
  · exact hu

/-! ### Top-level amortized `O(1)` missing-color query (`bipViewMissingColor`) -/

wram_def bipViewMissingColor (fScanFreed fScanCur : ℕ) (bh, vh, u) {
  c := fScanFreed(bh, vh, u)
  if 0 < c {
    return c
  }
  c := fScanCur(bh, vh, u)
  return c
}

/-- Specification of `bipViewMissingColor`: returns a certified missing color
`c ∈ G.miss cfg.Δ χ_view u` in `O(1)` amortized time whenever
`(G.miss cfg.Δ χ_view u ∩ Finset.Icc 1 (G.deg u)).Nonempty` (e.g., whenever `u` has an uncolored
incident edge, by `exists_miss_le_deg_of_uncolored`). -/
def bipViewMissingColorSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ),
    ⌜args = [bh, vh, u] ∧
      ∃ hu : u < cfg.n, (G.miss cfg.Δ χ_view ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩)).Nonempty⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args c => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ),
    ⌜args = [bh, vh, u] ∧ ∀ hu : u < cfg.n, c ∈ G.miss cfg.Δ χ_view ⟨u, hu⟩⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets

theorem bipViewMissingColor_meets {w : ℕ} {p : Program} {f fScanFreed fScanCur : ℕ}
    {F1 F2 : ℕ}
    (hp : p.procs[f]? = some (bipViewMissingColor fScanFreed fScanCur))
    (h1 : Meets w p fScanFreed (bipViewScanFreedSpec.withCost fun _ _ => F1))
    (h2 : Meets w p fScanCur (bipViewScanCurSpec.withCost fun _ _ => F2)) :
    Meets w p f (bipViewMissingColorSpec.withCost fun _ _ => F1 + F2 + 40) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hne
  obtain ⟨hu, hne_miss⟩ := hne
  sep_words
  sep_step from ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hscan1
  sep_step
  · sep_apply bipViewWith_le_bipView (fun A => c = 0 → A.freedHead.getD u 0 = 0)
      vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
    sep_run
  · sep_apply bipViewWith_mono (vh := vh) (vcfg := vcfg.withDims cfg.n cfg.m cfg.Δ)
      (G := G) (χ_base := χ_base) (χ_view := χ_view) (missL0 := missL0) (numSets := numSets)
      (P := fun A => c = 0 → A.freedHead.getD u 0 = 0)
      (Q := fun A => A.freedHead.getD u 0 = 0) (fun A _ hF => hF (by omega))
    sep_step
    sep_step from ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hscan2
    · sep_run
    · exact ⟨hu, hne_miss⟩

theorem bipViewMissingColor_meetsO {w : ℕ} {p : Program} {f fScanFreed fScanCur : ℕ}
    (hp : p.procs[f]? = some (bipViewMissingColor fScanFreed fScanCur))
    (h1 : MeetsO w p fScanFreed bipViewScanFreedSpec fun _ _ => 1)
    (h2 : MeetsO w p fScanCur bipViewScanCurSpec fun _ _ => 1) :
    MeetsO w p f bipViewMissingColorSpec fun _ _ => 1 := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  exact MeetsO.of_meets (bipViewMissingColor_meets (F1 := K1 * 1) (F2 := K2 * 1) hp hK1 hK2)
    ⟨K1 + K2 + 40, fun _ => by dsimp only; wr_omega⟩

end Sec3

end Vizing
