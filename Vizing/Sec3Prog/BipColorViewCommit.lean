module

public import Vizing.Sec3Prog.BipColorViewMiss

/-!
# Parallel views: `O(numSets + 1)` discard and commit back to `Assn.free`

Implements and verifies teardown and committing of a single `BipView`
(`Vizing/Sec3Prog/BipColorViewDef.lean`):

* `bipViewZeroLogged`: zeroes a logged overlay array and its modification log in `O(cnt + 1)` steps.
* `bipViewZeroFreed`: zeroes the freed-color head table and pool arrays in `O(used + 1)` steps.
* `bipViewZeroHeader`: zeroes the 18-word view header in `O(1)` steps.
* `bipViewDiscard`: discards a view in `O(numSets + 1)` steps, returning all 11 regions completely
  zeroed (`Assn.free`).
* `bipViewCommit`: after unfreezing `bipBase`, commits a winning view's coloring `χ_view` into
  `bipBase` via two passes over `modEdges` (Pass 1 uncolors all modified edges, Pass 2 applies
  the new colors so `IsPartialColoring` holds at every intermediate step) and returns all 11
  view regions completely zeroed (`Assn.free`), in `O(numSets + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Logged-array and freed-pool zeroing helpers -/

wram_def bipViewZeroLogged (arrBase, logBase, cnt) {
  for i in 0 .. cnt {
    slot := mem[logBase + i]
    mem[arrBase + slot] := 0
    mem[logBase + i] := 0
  }
  return 0
}

/-- Zero a logged overlay array `arr[0..M-1]` and its modification log `log[0..cap-1]` in
`O(cnt + 1)` steps, returning `Assn.free arrBase M * Assn.free logBase cap`. -/
def bipViewZeroLoggedSpec : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (M, cap, cnt, arr, log) args => ⨆ (arrBase : ℕ) (logBase : ℕ),
    ⌜args = [arrBase, logBase, cnt] ∧ LoggedOverlayInv M cap cnt arr log⌝ *
    Assn.list arrBase arr * Assn.list logBase log
  post := fun (M, cap, cnt, _, _) args v => ⨆ (arrBase : ℕ) (logBase : ℕ),
    ⌜args = [arrBase, logBase, cnt] ∧ v = 0⌝ *
    Assn.free arrBase M * Assn.free logBase cap

theorem bipViewZeroLogged_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some bipViewZeroLogged) :
    Meets w p f (bipViewZeroLoggedSpec.withCost fun x _ => 40 * x.2.2.1 + 25) := by
  sep_enter ⟨M, cap, cnt, arr, log⟩ with hI
  sep_words
  have harrL := hI.arr_len
  have hlogL := hI.log_len
  have hcnt_le := hI.cnt_le
  sep_for (fun i (s : List ℕ × List ℕ × ℕ) =>
    ⟨[arrBase, logBase, cnt, i, s.2.2],
     i ≤ cnt ∧ s.1.length = M ∧ s.2.1.length = cap ∧
       (∀ j < cap, (j < i ∨ cnt ≤ j) → s.2.1.getD j 0 = 0) ∧
       (∀ j, i ≤ j → j < cnt → s.2.1.getD j 0 = log.getD j 0) ∧
       (∀ x < M, (∀ j, i ≤ j → j < cnt → log.getD j 0 ≠ x) → s.1.getD x 0 = 0),
     (cnt - i) * 30 + 12,
     [Assn.list arrBase s.1, Assn.list logBase s.2.1]⟩)
    with ⟨arrCur, logCur, slotCur⟩
  · have hsl_eq : logCur[i]'(by wr_omega) = log.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hinv_4 i le_rfl hhi
    have hsl_lt : logCur[i]'(by wr_omega) < M := by rw [hsl_eq]; exact (hI.active i hhi).1
    sep_run
    · intro j hj hrange
      rw [puf_getD_set, hinv_2]
      by_cases hji : j = i
      · subst j; simp [show i < cap by omega]
      · simp only [hji, false_and, ↓reduceIte]; exact hinv_3 j hj (by omega)
    · intro j hj1 hj2
      rw [puf_getD_set, hinv_2]
      simp only [show j ≠ i by omega, false_and, ↓reduceIte]
      exact hinv_4 j (by omega) hj2
    · intro x hx hnot
      rw [puf_getD_set, hinv_1]
      by_cases hxs : x = logCur[i]'(by wr_omega)
      · subst hxs; simp [hsl_lt]
      · simp only [hxs, false_and, ↓reduceIte]
        refine hinv_5 x hx fun j hj1 hj2 => ?_
        by_cases hji : j = i
        · subst j; rw [← hsl_eq]; exact Ne.symm hxs
        · exact hnot j (by omega) hj2
  · have harr0 : arrCur = List.replicate M 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hx]
        exact hinv_5 x (by omega) (fun j hj1 hj2 => by omega)⟩
    have hlog0 : logCur = List.replicate cap 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_2, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]
        exact hinv_3 j (by omega) (by omega)⟩
    rw [harr0, hlog0]
    dsimp only [Assn.free]
    sep_run
  · intro j hj hr; exact hI.tail_zero j (by omega) hj
  · intro x hx hnot
    by_contra hne
    have hm := hI.complete x hx (by omega)
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
    have hjc : j < cnt := by rwa [hI.take_len] at hj
    have hget : log.getD j 0 = x := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simpa [List.getElem_take] using hjx
    exact hnot j (Nat.zero_le _) hjc hget

theorem bipViewZeroLogged_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some bipViewZeroLogged) :
    MeetsO w p f bipViewZeroLoggedSpec fun x _ => x.2.2.1 + 1 :=
  MeetsO.of_meets (bipViewZeroLogged_meets hw hp) ⟨40, fun _ => by dsimp only; wr_omega⟩

wram_def bipViewZeroFreed (fhBase, fcBase, fnBase, fvBase, used) {
  for i in 0 .. used {
    u := mem[fvBase + i]
    mem[fhBase + u] := 0
    mem[fcBase + i] := 0
    mem[fnBase + i] := 0
    mem[fvBase + i] := 0
  }
  return 0
}

/-- Zero the freed-color head table and pool arrays in `O(used + 1)` steps, returning `Assn.free`
for all four regions. -/
def bipViewZeroFreedSpec : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, cap2, used, fh, fc, fn, fv) args =>
    ⨆ (fhBase : ℕ) (fcBase : ℕ) (fnBase : ℕ) (fvBase : ℕ),
      ⌜args = [fhBase, fcBase, fnBase, fvBase, used] ∧ used ≤ cap2 ∧
        fh.length = n ∧ fc.length = cap2 ∧ fn.length = cap2 ∧ fv.length = cap2 ∧
        (∀ nd < used, fv.getD nd 0 < n) ∧
        (∀ u < n, 0 < fh.getD u 0 → ∃ nd < used, fv.getD nd 0 = u) ∧
        (∀ nd, used ≤ nd → nd < cap2 → fc.getD nd 0 = 0 ∧ fn.getD nd 0 = 0 ∧ fv.getD nd 0 = 0)⌝ *
      Assn.list fhBase fh * Assn.list fcBase fc * Assn.list fnBase fn * Assn.list fvBase fv
  post := fun (n, cap2, used, _, _, _, _) args v =>
    ⨆ (fhBase : ℕ) (fcBase : ℕ) (fnBase : ℕ) (fvBase : ℕ),
      ⌜args = [fhBase, fcBase, fnBase, fvBase, used] ∧ v = 0⌝ *
      Assn.free fhBase n * Assn.free fcBase cap2 * Assn.free fnBase cap2 * Assn.free fvBase cap2

theorem bipViewZeroFreed_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some bipViewZeroFreed) :
    Meets w p f (bipViewZeroFreedSpec.withCost fun x _ => 55 * x.2.2.1 + 25) := by
  sep_enter ⟨n, cap2, used, fh, fc, fn, fv⟩ with hle hfhL hfcL hfnL hfvL hfv_lt hfh_in htail
  sep_words
  sep_for (fun i (s : List ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
    ⟨[fhBase, fcBase, fnBase, fvBase, used, i, s.2.2.2.2],
     i ≤ used ∧ s.1.length = n ∧ s.2.1.length = cap2 ∧ s.2.2.1.length = cap2 ∧ s.2.2.2.1.length = cap2 ∧
       (∀ j < cap2, (j < i ∨ used ≤ j) →
         s.2.1.getD j 0 = 0 ∧ s.2.2.1.getD j 0 = 0 ∧ s.2.2.2.1.getD j 0 = 0) ∧
       (∀ j, i ≤ j → j < used → s.2.2.2.1.getD j 0 = fv.getD j 0) ∧
       (∀ u < n, (∀ j, i ≤ j → j < used → fv.getD j 0 ≠ u) → s.1.getD u 0 = 0),
     (used - i) * 45 + 12,
     [Assn.list fhBase s.1, Assn.list fcBase s.2.1, Assn.list fnBase s.2.2.1, Assn.list fvBase s.2.2.2.1]⟩)
    with ⟨fhC, fcC, fnC, fvC, uC⟩
  · have hu_eq : fvC[i]'(by wr_omega) = fv.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hinv_6 i le_rfl hhi
    have hu_lt : fvC[i]'(by wr_omega) < n := by rw [hu_eq]; exact hfv_lt i hhi
    sep_run
    · intro j hj hr
      rw [puf_getD_set, hinv_2, puf_getD_set, hinv_3, puf_getD_set, hinv_4]
      by_cases hji : j = i
      · subst j; simp [show i < cap2 by omega]
      · simp only [hji, false_and, ↓reduceIte]; exact hinv_5 j hj (by omega)
    · intro j hj1 hj2
      rw [puf_getD_set, hinv_4]
      simp only [show j ≠ i by omega, false_and, ↓reduceIte]
      exact hinv_6 j (by omega) hj2
    · intro u hu hnot
      rw [puf_getD_set, hinv_1]
      by_cases hu_i : u = fvC[i]'(by wr_omega)
      · subst hu_i; simp [hu_lt]
      · simp only [hu_i, false_and, ↓reduceIte]
        refine hinv_7 u hu fun j hj1 hj2 => ?_
        by_cases hji : j = i
        · subst j; rw [← hu_eq]; exact Ne.symm hu_i
        · exact hnot j (by omega) hj2
  · have hfh0 : fhC = List.replicate n 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hu]
        exact hinv_7 u (by omega) (fun j hj1 hj2 => by omega)⟩
    have hfc0 : fcC = List.replicate cap2 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_2, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]; exact (hinv_5 j (by omega) (by omega)).1⟩
    have hfn0 : fnC = List.replicate cap2 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_3, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]; exact (hinv_5 j (by omega) (by omega)).2.1⟩
    have hfv0 : fvC = List.replicate cap2 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_4, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]; exact (hinv_5 j (by omega) (by omega)).2.2⟩
    rw [hfh0, hfc0, hfn0, hfv0]
    dsimp only [Assn.free]
    sep_run
  · intro j hj hr; exact htail j (by omega) hj
  · intro u hu hnot
    by_contra hne
    obtain ⟨nd, hnd, hndu⟩ := hfh_in u hu (by omega)
    exact hnot nd (Nat.zero_le _) hnd hndu

theorem bipViewZeroFreed_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some bipViewZeroFreed) :
    MeetsO w p f bipViewZeroFreedSpec fun x _ => x.2.2.1 + 1 :=
  MeetsO.of_meets (bipViewZeroFreed_meets hw hp) ⟨55, fun _ => by dsimp only; wr_omega⟩

wram_def bipViewZeroHeader (vh) {
  for i in 0 .. 18 {
    mem[vh + i] := 0
  }
  return 0
}

/-- Zero the 18-word `bipViewHeader` in `O(1)` steps, returning `Assn.free vh 18`. -/
def bipViewZeroHeaderSpec : Spec (BipViewCfg × BipViewArrays) where
  pre := fun (vcfg, A) args => ⨆ (vh : ℕ), ⌜args = [vh]⌝ * bipViewHeader vh vcfg A
  post := fun _ args v => ⨆ (vh : ℕ), ⌜args = [vh] ∧ v = 0⌝ * Assn.free vh 18

theorem bipViewZeroHeader_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewZeroHeader) :
    Meets w p f (bipViewZeroHeaderSpec.withCost fun _ _ => 480) := by
  sep_enter ⟨vcfg, A⟩
  sep_words
  -- Pack the 18 header cells into `Assn.list vh L` of length 18
  set L : List ℕ :=
    [vcfg.n, vcfg.m, vcfg.Δ, vcfg.cap, A.numModEdges, A.numModInc, A.numModCur, A.freedUsed,
     vcfg.ovPhiBase, vcfg.modEdgesBase, vcfg.ovIncBase, vcfg.modIncBase,
     vcfg.cursorBase, vcfg.modCurBase, vcfg.freedHeadBase, vcfg.freedColBase,
     vcfg.freedNextBase, vcfg.freedVertBase]
  have hpack : bipViewHeader vh vcfg A = Assn.list vh L := by
    unfold bipViewHeader
    simp only [L, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    ac_rfl
  sep_apply hpack
  sep_words
  have h18_le : 18 ≤ 2 ^ w := by
    have hLne : L ≠ [] := by simp [L]
    have h1 := ‹L ≠ [] → vh + L.length ≤ 2 ^ w› hLne
    have hlen : L.length = 18 := rfl
    omega
  have h18_w : 18 < 2 ^ w := by
    have hw5 : 5 ≤ w := by
      by_contra hlt
      have : w ≤ 4 := by omega
      interval_cases w <;> norm_num at h18_le
    have : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw5
    omega
  sep_for (fun i (cur : List ℕ) =>
    ⟨[vh, i], i ≤ 18 ∧ cur.length = 18 ∧ (∀ j < i, cur.getD j 0 = 0),
     (18 - i) * 16 + 10,
     [Assn.list vh cur]⟩)
    with cur
  · sep_run
    intro j hj
    rw [puf_getD_set, hinv_1]
    by_cases hji : j = i
    · subst j; simp [hhi]
    · simp only [hji, false_and, ↓reduceIte]; exact hinv_2 j (by omega)
  · have hcur0 : cur = List.replicate 18 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]; exact hinv_2 j (by omega)⟩
    rw [hcur0]
    dsimp only [Assn.free]
    sep_run

theorem bipViewZeroHeader_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewZeroHeader) :
    MeetsO w p f bipViewZeroHeaderSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipViewZeroHeader_meets hp) ⟨480, fun _ => by simp⟩

/-! ### `O(numSets + 1)` view discard (`bipViewDiscard`) -/

wram_def bipViewDiscard (fZeroLog fZeroFreed fZeroHdr : ℕ) (vh) {
  nPhi := mem[vh + 4]
  nInc := mem[vh + 5]
  nCur := mem[vh + 6]
  nFr := mem[vh + 7]
  ovPhiBase := mem[vh + 8]
  modEdgesBase := mem[vh + 9]
  ovIncBase := mem[vh + 10]
  modIncBase := mem[vh + 11]
  cursorBase := mem[vh + 12]
  modCurBase := mem[vh + 13]
  fhBase := mem[vh + 14]
  fcBase := mem[vh + 15]
  fnBase := mem[vh + 16]
  fvBase := mem[vh + 17]
  r := fZeroLog(ovPhiBase, modEdgesBase, nPhi)
  r := fZeroLog(ovIncBase, modIncBase, nInc)
  r := fZeroLog(cursorBase, modCurBase, nCur)
  r := fZeroFreed(fhBase, fcBase, fnBase, fvBase, nFr)
  r := fZeroHdr(vh)
  return 0
}

/-- Specification of `bipViewDiscard`: discards a view in `O(numSets + 1)` steps, returning all 11
regions of `bipView` completely zeroed (`Assn.free`). -/
def bipViewDiscardSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (vh : ℕ),
    ⌜args = [vh]⌝ * bipView vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, _, _, _, _, _⟩ args v => ⨆ (vh : ℕ),
    ⌜args = [vh] ∧ v = 0⌝ *
    Assn.free vh 18 *
    Assn.free vcfg.ovPhiBase vcfg.m * Assn.free vcfg.modEdgesBase vcfg.cap *
    Assn.free vcfg.ovIncBase (vcfg.n * vcfg.Δ) * Assn.free vcfg.modIncBase (4 * vcfg.cap) *
    Assn.free vcfg.cursorBase vcfg.n * Assn.free vcfg.modCurBase (2 * vcfg.cap) *
    Assn.free vcfg.freedHeadBase vcfg.n * Assn.free vcfg.freedColBase (2 * vcfg.cap) *
    Assn.free vcfg.freedNextBase (2 * vcfg.cap) * Assn.free vcfg.freedVertBase (2 * vcfg.cap)

theorem bipViewDiscard_meets {w : ℕ} {p : Program} {f fZeroLog fZeroFreed fZeroHdr : ℕ}
    {KLog KFr FHdr : ℕ}
    (hp : p.procs[f]? = some (bipViewDiscard fZeroLog fZeroFreed fZeroHdr))
    (hLog : Meets w p fZeroLog (bipViewZeroLoggedSpec.withCost fun x _ => KLog * (x.2.2.1 + 1)))
    (hFr : Meets w p fZeroFreed (bipViewZeroFreedSpec.withCost fun x _ => KFr * (x.2.2.1 + 1)))
    (hHdr : Meets w p fZeroHdr (bipViewZeroHeaderSpec.withCost fun _ _ => FHdr)) :
    Meets w p f (bipViewDiscardSpec.withCost fun x _ =>
      (7 * KLog + 2 * KFr) * x.2.2.2.2.2 + 3 * KLog + KFr + FHdr + 160) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩
  sep_apply bipView_eq vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have hLogPhi : LoggedOverlayInv vcfg.m vcfg.cap A.numModEdges A.ovPhi A.modEdges :=
    ⟨by have := h.numModEdges_le; have := h.numSets_le; omega, h.ovPhi_len, h.modEdges_len,
     h.modEdges_nodup, h.modEdges_active, h.modEdges_complete, h.modEdges_tail_zero⟩
  have hLogInc : LoggedOverlayInv (vcfg.n * vcfg.Δ) (4 * vcfg.cap) A.numModInc A.ovInc A.modInc :=
    ⟨by have := h.numModInc_le; have := h.numSets_le; omega, h.ovInc_len, h.modInc_len,
     h.modInc_nodup, h.modInc_active, h.modInc_complete, h.modInc_tail_zero⟩
  have hLogCur : LoggedOverlayInv vcfg.n (2 * vcfg.cap) A.numModCur A.cursor A.modCur :=
    ⟨by have := h.numModCur_pot_le; have := h.numSets_le; omega, h.cursor_len, h.modCur_len,
     h.modCur_nodup, h.modCur_active, h.modCur_complete, h.modCur_tail_zero⟩
  have hcnt1 : A.numModEdges ≤ numSets := h.numModEdges_le
  have hcnt2 : A.numModInc ≤ 4 * numSets := h.numModInc_le
  have hcnt3 : A.numModCur ≤ 2 * numSets := by have := h.numModCur_pot_le; omega
  have hcnt4 : A.freedUsed ≤ 2 * numSets := h.freedUsed_le
  have hfhL : A.freedHead.length = vcfg.n := h.freedHead_len
  have hfcL : A.freedCol.length = 2 * vcfg.cap := h.freedCol_len
  have hfnL : A.freedNext.length = 2 * vcfg.cap := h.freedNext_len
  have hfvL : A.freedVert.length = 2 * vcfg.cap := h.freedVert_len
  have hfu_le : A.freedUsed ≤ 2 * vcfg.cap := by have := h.numSets_le; omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  sep_step from (vcfg.n, 2 * vcfg.cap, A.freedUsed, A.freedHead, A.freedCol, A.freedNext, A.freedVert)
  · have hhdr : (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
        (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
        (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
        (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
        (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
        (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
        (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
        (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) =
        bipViewHeader vh vcfg A := by
      unfold bipViewHeader; ac_rfl
    sep_apply hhdr
    sep_run
    have h1 : KLog * (A.numModEdges + 1) ≤ KLog * (numSets + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : KLog * (A.numModInc + 1) ≤ KLog * (4 * numSets + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : KLog * (A.numModCur + 1) ≤ KLog * (2 * numSets + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : KFr * (A.freedUsed + 1) ≤ KFr * (2 * numSets + 1) := Nat.mul_le_mul_left _ (by omega)
    have hsum : KLog * (A.numModEdges + 1) + KLog * (A.numModInc + 1) + KLog * (A.numModCur + 1) +
        KFr * (A.freedUsed + 1) ≤ (7 * KLog + 2 * KFr) * numSets + 3 * KLog + KFr := by
      nlinarith only [h1, h2, h3, h4]
    omega
  · exact fun nd hnd => (h.freedNode_spec nd hnd).2.2
  · exact h.freedHead_in_vert
  · exact h.freed_tail_zero

theorem bipViewDiscard_meetsO {w : ℕ} {p : Program} {f fZeroLog fZeroFreed fZeroHdr : ℕ}
    (hp : p.procs[f]? = some (bipViewDiscard fZeroLog fZeroFreed fZeroHdr))
    (hLog : MeetsO w p fZeroLog bipViewZeroLoggedSpec fun x _ => x.2.2.1 + 1)
    (hFr : MeetsO w p fZeroFreed bipViewZeroFreedSpec fun x _ => x.2.2.1 + 1)
    (hHdr : MeetsO w p fZeroHdr bipViewZeroHeaderSpec fun _ _ => 1) :
    MeetsO w p f bipViewDiscardSpec fun x _ => x.2.2.2.2.2 + 1 := by
  obtain ⟨K1, hK1⟩ := hLog
  obtain ⟨K2, hK2⟩ := hFr
  obtain ⟨K3, hK3⟩ := hHdr
  exact MeetsO.of_meets (bipViewDiscard_meets (KLog := K1) (KFr := K2) (FHdr := K3 * 1) hp hK1 hK2 hK3)
    ⟨7 * K1 + 2 * K2 + K3 + 160, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### `O(numSets + 1)` view commit into `bipBase` (`bipViewCommit`) -/

/-- Coloring during Pass 1 of `bipViewCommit`: uncolors `modEdges[0 .. i - 1]` from `χ_base`. -/
def commitPass1Chi {m : ℕ} (χ_base : Fin m → Option ℕ) (modEdges : List ℕ) (i : ℕ)
    (e : Fin m) : Option ℕ :=
  if e.1 ∈ modEdges.take i then none else χ_base e

/-- Coloring during Pass 2 of `bipViewCommit`: keeps `modEdges[i .. cnt - 1]` uncolored and
sets every other edge to `χ_view`. -/
def commitPass2Chi {m : ℕ} (χ_view : Fin m → Option ℕ) (modEdges : List ℕ) (cnt i : ℕ)
    (e : Fin m) : Option ℕ :=
  if e.1 ∈ (modEdges.take cnt).drop i then none else χ_view e

private theorem commitPass1Chi_zero {m : ℕ} (χ_base : Fin m → Option ℕ) (modEdges : List ℕ) :
    commitPass1Chi χ_base modEdges 0 = χ_base := by
  funext e; simp [commitPass1Chi]

private theorem commitPass1Chi_succ {m : ℕ} (χ_base : Fin m → Option ℕ) {modEdges : List ℕ}
    {i : ℕ} (hi : i < modEdges.length) (he : modEdges.getD i 0 < m) :
    Function.update (commitPass1Chi χ_base modEdges i) ⟨modEdges.getD i 0, he⟩ none =
      commitPass1Chi χ_base modEdges (i + 1) := by
  have htake : modEdges.take (i + 1) = modEdges.take i ++ [modEdges.getD i 0] := by
    rw [List.getD_eq_getElem _ _ hi, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  funext f
  by_cases hfe : f = ⟨modEdges.getD i 0, he⟩
  · subst hfe
    rw [Function.update_self]
    simp [commitPass1Chi, htake]
  · have hne : f.1 ≠ modEdges.getD i 0 := fun h => hfe (Fin.ext h)
    rw [Function.update_of_ne hfe]
    simp only [commitPass1Chi, htake, List.mem_append, List.mem_singleton, hne, or_false]

private theorem commitPass1_eq_pass2_zero {m : ℕ} {χ_base χ_view : Fin m → Option ℕ}
    {ovPhi modEdges : List ℕ} {cnt : ℕ}
    (hov : ∀ e : Fin m, ovPhi.getD e.1 0 = 0 → χ_view e = χ_base e)
    (hcomp : ∀ e < m, 0 < ovPhi.getD e 0 → e ∈ modEdges.take cnt) :
    commitPass1Chi χ_base modEdges cnt = commitPass2Chi χ_view modEdges cnt 0 := by
  funext e
  simp only [commitPass1Chi, commitPass2Chi, List.drop_zero]
  split_ifs with hm
  · rfl
  · have h0 : ovPhi.getD e.1 0 = 0 := by
      by_contra hne; exact hm (hcomp e.1 e.2 (by omega))
    exact (hov e h0).symm

private theorem commitPass2Chi_full {m : ℕ} (χ_view : Fin m → Option ℕ) {modEdges : List ℕ}
    {cnt : ℕ} (hcnt : cnt ≤ modEdges.length) :
    commitPass2Chi χ_view modEdges cnt cnt = χ_view := by
  funext e
  have hlen : (modEdges.take cnt).length = cnt := by rw [List.length_take]; exact Nat.min_eq_left hcnt
  simp [commitPass2Chi, List.drop_eq_nil_of_le (le_of_eq hlen)]

private theorem commitPass2Chi_succ {m : ℕ} (χ_view : Fin m → Option ℕ) {modEdges : List ℕ}
    {cnt i : ℕ} (hi : i < cnt) (hcnt : cnt ≤ modEdges.length)
    (hnd : (modEdges.take cnt).Nodup) (he : modEdges.getD i 0 < m) :
    Function.update (commitPass2Chi χ_view modEdges cnt i) ⟨modEdges.getD i 0, he⟩
        (χ_view ⟨modEdges.getD i 0, he⟩) =
      commitPass2Chi χ_view modEdges cnt (i + 1) := by
  have hlen : (modEdges.take cnt).length = cnt := by rw [List.length_take]; exact Nat.min_eq_left hcnt
  have hdrop : (modEdges.take cnt).drop i = modEdges.getD i 0 :: (modEdges.take cnt).drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    have h1 : (modEdges.take cnt)[i]'(by omega) = modEdges[i]'(by omega) := List.getElem_take
    rw [← h1, List.cons_getElem_drop_succ]
  have hnd_drop : ((modEdges.take cnt).drop i).Nodup := hnd.sublist (List.drop_sublist i _)
  rw [hdrop] at hnd_drop
  have hnot_tail : modEdges.getD i 0 ∉ (modEdges.take cnt).drop (i + 1) := (List.nodup_cons.mp hnd_drop).1
  funext f
  by_cases hfe : f = ⟨modEdges.getD i 0, he⟩
  · subst hfe
    rw [Function.update_self]
    simp only [commitPass2Chi, hnot_tail, ↓reduceIte]
  · have hne : f.1 ≠ modEdges.getD i 0 := fun h => hfe (Fin.ext h)
    rw [Function.update_of_ne hfe]
    simp only [commitPass2Chi, hdrop, List.mem_cons, hne, false_or]

wram_def bipViewCommitPass1 (fBaseUncolor : ℕ) (bh, modEdgesBase, nPhi) {
  for i in 0 .. nPhi {
    e := mem[modEdgesBase + i]
    r := fBaseUncolor(bh, e)
  }
  return 0
}

/-- Specification of `bipViewCommitPass1`: uncolors `modEdges[0 .. nPhi - 1]` in `bipBase` in
`O(nPhi + 1)` steps. -/
def bipViewCommitPass1Spec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      List ℕ × ℕ) where
  pre := fun ⟨cfg, G, χ_base, modEdges, nPhi⟩ args => ⨆ (bh : ℕ) (modEdgesBase : ℕ),
    ⌜args = [bh, modEdgesBase, nPhi] ∧ nPhi ≤ modEdges.length ∧
      ∀ j < nPhi, modEdges.getD j 0 < cfg.m⌝ *
    bipBase bh cfg G χ_base * Assn.list modEdgesBase modEdges
  post := fun ⟨cfg, G, χ_base, modEdges, nPhi⟩ args v => ⨆ (bh : ℕ) (modEdgesBase : ℕ),
    ⌜args = [bh, modEdgesBase, nPhi] ∧ v = 0⌝ *
    bipBase bh cfg G (commitPass1Chi χ_base modEdges nPhi) * Assn.list modEdgesBase modEdges

theorem bipViewCommitPass1_meets {w : ℕ} {p : Program} {f fBaseUncolor : ℕ} {FUn : ℕ}
    (hp : p.procs[f]? = some (bipViewCommitPass1 fBaseUncolor))
    (hUn : Meets w p fBaseUncolor (bipBaseUncolorSpec.withCost fun _ _ => FUn)) :
    Meets w p f (bipViewCommitPass1Spec.withCost fun x _ => (FUn + 40) * x.2.2.2.2 + 25) := by
  sep_enter ⟨cfg, G, χ_base, modEdges, nPhi⟩ with hnPhi hmod_lt
  sep_words
  rw [← commitPass1Chi_zero χ_base modEdges]
  sep_for (fun i (s : ℕ × ℕ) =>
    ⟨[bh, modEdgesBase, nPhi, i, s.1, s.2],
     i ≤ nPhi,
     (nPhi - i) * (FUn + 30) + 12,
     [bipBase bh cfg G (commitPass1Chi χ_base modEdges i), Assn.list modEdgesBase modEdges]⟩)
    with ⟨eCur, rCur⟩
  · have he_eq : modEdges[i]'(by wr_omega) = modEdges.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have he_lt : modEdges[i]'(by wr_omega) < cfg.m := by rw [he_eq]; exact hmod_lt i hhi
    sep_step
    sep_step from ⟨cfg, G, commitPass1Chi χ_base modEdges i⟩
    have hupd : Function.update (commitPass1Chi χ_base modEdges i) ⟨modEdges[i]'(by wr_omega), he_lt⟩ none =
        commitPass1Chi χ_base modEdges (i + 1) := by
      have hfin : (⟨modEdges[i]'(by wr_omega), he_lt⟩ : Fin cfg.m) =
          ⟨modEdges.getD i 0, by rw [← he_eq]; exact he_lt⟩ := Fin.ext he_eq
      rw [hfin]; exact commitPass1Chi_succ χ_base (by omega) _
    rw [h_1 he_lt, hupd]
  · sep_run

theorem bipViewCommitPass1_meetsO {w : ℕ} {p : Program} {f fBaseUncolor : ℕ}
    (hp : p.procs[f]? = some (bipViewCommitPass1 fBaseUncolor))
    (hUn : MeetsO w p fBaseUncolor bipBaseUncolorSpec fun _ _ => 1) :
    MeetsO w p f bipViewCommitPass1Spec fun x _ => x.2.2.2.2 + 1 := by
  obtain ⟨K, hK⟩ := hUn
  exact MeetsO.of_meets (bipViewCommitPass1_meets (FUn := K * 1) hp hK)
    ⟨K + 40, fun _ => by dsimp only; wr_nlinarith⟩

wram_def bipViewCommitPass2 (fBaseSet : ℕ) (bh, ovPhiBase, modEdgesBase, nPhi) {
  for i in 0 .. nPhi {
    e := mem[modEdgesBase + i]
    c := mem[ovPhiBase + e] - 1
    r := fBaseSet(bh, e, c)
    mem[ovPhiBase + e] := 0
    mem[modEdgesBase + i] := 0
  }
  return 0
}

/-- Specification of `bipViewCommitPass2`: applies the new colors for `modEdges[0 .. nPhi - 1]`
into `bipBase` and zeroes `ovPhi` and `modEdges` in `O(nPhi + 1)` steps. -/
def bipViewCommitPass2Spec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun ⟨cfg, G, χ_view, cap, nPhi, ovPhi, modEdges⟩ args =>
    ⨆ (bh : ℕ) (ovPhiBase : ℕ) (modEdgesBase : ℕ),
      ⌜args = [bh, ovPhiBase, modEdgesBase, nPhi] ∧
        LoggedOverlayInv cfg.m cap nPhi ovPhi modEdges ∧
        G.IsPartialColoring cfg.Δ χ_view ∧
        (∀ e : Fin cfg.m, 0 < ovPhi.getD e.1 0 →
          ovPhi.getD e.1 0 - 1 = optColorWord (χ_view e))⌝ *
      bipBase bh cfg G (commitPass2Chi χ_view modEdges nPhi 0) *
      Assn.list ovPhiBase ovPhi * Assn.list modEdgesBase modEdges
  post := fun ⟨cfg, G, χ_view, cap, nPhi, _, _⟩ args v =>
    ⨆ (bh : ℕ) (ovPhiBase : ℕ) (modEdgesBase : ℕ),
      ⌜args = [bh, ovPhiBase, modEdgesBase, nPhi] ∧ v = 0⌝ *
      bipBase bh cfg G χ_view *
      Assn.free ovPhiBase cfg.m * Assn.free modEdgesBase cap

theorem bipViewCommitPass2_meets {w : ℕ} {p : Program} {f fBaseSet : ℕ} {FSet : ℕ}
    (hp : p.procs[f]? = some (bipViewCommitPass2 fBaseSet))
    (hSet : Meets w p fBaseSet (bipBaseSetColorSpec.withCost fun _ _ => FSet)) :
    Meets w p f (bipViewCommitPass2Spec.withCost fun x _ => (FSet + 65) * x.2.2.2.2.1 + 25) := by
  sep_enter ⟨cfg, G, χ_view, cap, nPhi, ovPhi, modEdges⟩ with hLog hpart hov_eq
  sep_words
  have huniv : G.edges = Finset.univ := ‹G.edges = Finset.univ›
  have hovL : ovPhi.length = cfg.m := hLog.arr_len
  have hmeL : modEdges.length = cap := hLog.log_len
  have hcnt_le : nPhi ≤ cap := hLog.cnt_le
  sep_for (fun i (s : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[bh, ovPhiBase, modEdgesBase, nPhi, i, s.2.2.1, s.2.2.2.1, s.2.2.2.2],
     i ≤ nPhi ∧ s.1.length = cfg.m ∧ s.2.1.length = cap ∧
       (∀ j < cap, (j < i ∨ nPhi ≤ j) → s.2.1.getD j 0 = 0) ∧
       (∀ j, i ≤ j → j < nPhi → s.2.1.getD j 0 = modEdges.getD j 0) ∧
       (∀ x < cfg.m, (∀ j, i ≤ j → j < nPhi → modEdges.getD j 0 ≠ x) → s.1.getD x 0 = 0) ∧
       (∀ j, i ≤ j → j < nPhi → s.1.getD (modEdges.getD j 0) 0 = ovPhi.getD (modEdges.getD j 0) 0),
     (nPhi - i) * (FSet + 55) + 12,
     [bipBase bh cfg G (commitPass2Chi χ_view modEdges nPhi i),
      Assn.list ovPhiBase s.1, Assn.list modEdgesBase s.2.1]⟩)
    with ⟨ovCur, meCur, eCur, cCur, rCur⟩
  · have he_eq : meCur[i]'(by wr_omega) = modEdges.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hinv_4 i le_rfl hhi
    have he_lt : meCur[i]'(by wr_omega) < cfg.m := by rw [he_eq]; exact (hLog.active i hhi).1
    have hov_cur : ovCur[meCur[i]'(by wr_omega)]'(by wr_omega) = ovPhi.getD (modEdges.getD i 0) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega), he_eq]; exact hinv_6 i le_rfl hhi
    have hov_pos : 0 < ovPhi.getD (modEdges.getD i 0) 0 := (hLog.active i hhi).2
    have hcol_word : ovCur[meCur[i]'(by wr_omega)]'(by wr_omega) - 1 =
        optColorWord (χ_view ⟨meCur[i]'(by wr_omega), he_lt⟩) := by
      rw [hov_cur]
      have h1 := hov_eq ⟨modEdges.getD i 0, by rw [← he_eq]; exact he_lt⟩ hov_pos
      convert h1 using 3; exact Fin.ext he_eq
    set cVal := ovCur[meCur[i]'(by wr_omega)]'(by wr_omega) - 1
    have hc_le : cVal ≤ cfg.Δ := by
      cases hxv : χ_view ⟨meCur[i]'(by wr_omega), he_lt⟩ with
      | none => rw [hxv, optColorWord_none] at hcol_word; omega
      | some c =>
        rw [hxv, optColorWord_some] at hcol_word
        have hIcc := hpart.1 _ (by rw [huniv]; exact Finset.mem_univ _) c hxv
        omega
    have hmiss_pre : 0 < cVal → ∀ w ∈ G.ends ⟨meCur[i]'(by wr_omega), he_lt⟩,
        cVal ∈ G.miss cfg.Δ (Function.update (commitPass2Chi χ_view modEdges nPhi i)
          ⟨meCur[i]'(by wr_omega), he_lt⟩ none) w := by
      intro hcpos w hw
      have hxv : χ_view ⟨meCur[i]'(by wr_omega), he_lt⟩ = some cVal := by
        cases hval : χ_view ⟨meCur[i]'(by wr_omega), he_lt⟩ with
        | none => rw [hval, optColorWord_none] at hcol_word; omega
        | some c => rw [hval, optColorWord_some] at hcol_word; rw [hcol_word]
      have hIcc := hpart.1 _ (by rw [huniv]; exact Finset.mem_univ _) cVal hxv
      rw [mem_miss]
      refine ⟨hIcc, fun f hf hfw hfc => ?_⟩
      have hne_e : f ≠ ⟨meCur[i]'(by wr_omega), he_lt⟩ := fun h => by
        subst h; rw [Function.update_self] at hfc; simp at hfc
      rw [Function.update_of_ne hne_e] at hfc
      have hfv : χ_view f = some cVal := by
        unfold commitPass2Chi at hfc
        split_ifs at hfc
        exact hfc
      exact hpart.2 f hf ⟨meCur[i]'(by wr_omega), he_lt⟩
        (by rw [huniv]; exact Finset.mem_univ _) hne_e ⟨w, hfw, hw⟩ cVal hfv hxv
    have hχ_next : Function.update (commitPass2Chi χ_view modEdges nPhi i)
        ⟨meCur[i]'(by wr_omega), he_lt⟩ (if cVal = 0 then none else some cVal) =
        commitPass2Chi χ_view modEdges nPhi (i + 1) := by
      have hopt : (if cVal = 0 then none else some cVal) = χ_view ⟨meCur[i]'(by wr_omega), he_lt⟩ := by
        cases hval : χ_view ⟨meCur[i]'(by wr_omega), he_lt⟩ with
        | none => rw [hval, optColorWord_none] at hcol_word; simp [cVal, hcol_word]
        | some c =>
          rw [hval, optColorWord_some] at hcol_word
          have hc1 := (hpart.1 _ (by rw [huniv]; exact Finset.mem_univ _) c hval).1
          have hc_eq : cVal = c := hcol_word
          rw [hc_eq]; simp [show c ≠ 0 by omega]
      rw [hopt]
      have hfin : (⟨meCur[i]'(by wr_omega), he_lt⟩ : Fin cfg.m) =
          ⟨modEdges.getD i 0, by rw [← he_eq]; exact he_lt⟩ := Fin.ext he_eq
      rw [hfin]
      exact commitPass2Chi_succ χ_view hhi (by omega) hLog.nodup _
    sep_step; sep_step; subst c
    sep_step from ⟨cfg, G, commitPass2Chi χ_view modEdges nPhi i⟩ with hχ_all
    · rw [hχ_all he_lt, hχ_next]
      sep_run
      · intro j hj hr
        rw [puf_getD_set, hinv_2]
        by_cases hji : j = i
        · subst j; simp [show i < cap by omega]
        · simp only [hji, false_and, ↓reduceIte]; exact hinv_3 j hj (by omega)
      · intro j hj1 hj2
        rw [puf_getD_set, hinv_2]
        simp only [show j ≠ i by omega, false_and, ↓reduceIte]; exact hinv_4 j (by omega) hj2
      · intro x hx hnot
        rw [puf_getD_set, hinv_1]
        by_cases hxe : x = meCur[i]'(by wr_omega)
        · subst hxe; simp [he_lt]
        · simp only [hxe, false_and, ↓reduceIte]
          refine hinv_5 x hx fun j hj1 hj2 => ?_
          by_cases hji : j = i
          · subst j; rw [← he_eq]; exact Ne.symm hxe
          · exact hnot j (by omega) hj2
      · intro j hj1 hj2
        rw [puf_getD_set, hinv_1]
        have hne : modEdges.getD j 0 ≠ meCur[i]'(by wr_omega) := by
          rw [he_eq]
          intro heq
          have h1 : (modEdges.take nPhi)[j]'(by rw [List.length_take, hmeL]; omega) =
              (modEdges.take nPhi)[i]'(by rw [List.length_take, hmeL]; omega) := by
            simp only [List.getElem_take]
            rw [← List.getD_eq_getElem modEdges 0 (by omega),
              ← List.getD_eq_getElem modEdges 0 (by omega), heq]
          have := (List.Nodup.getElem_inj_iff hLog.nodup).mp h1
          omega
        simp only [hne, false_and, ↓reduceIte]; exact hinv_6 j (by omega) hj2
    · exact ⟨he_lt, hmiss_pre⟩
  · rw [commitPass2Chi_full χ_view (by omega)]
    have hov0 : ovCur = List.replicate cfg.m 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hx]
        exact hinv_5 x (by omega) (fun j hj1 hj2 => by omega)⟩
    have hme0 : meCur = List.replicate cap 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_2, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]
        exact hinv_3 j (by omega) (by omega)⟩
    rw [hov0, hme0]
    dsimp only [Assn.free]
    sep_run
  · intro j hj hr; exact hLog.tail_zero j (by omega) hj
  · intro x hx hnot
    by_contra hne
    have hm := hLog.complete x hx (by omega)
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
    have hjc : j < nPhi := by rw [List.length_take, hmeL] at hj; omega
    have hget : modEdges.getD j 0 = x := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simpa [List.getElem_take] using hjx
    exact hnot j (Nat.zero_le _) hjc hget

theorem bipViewCommitPass2_meetsO {w : ℕ} {p : Program} {f fBaseSet : ℕ}
    (hp : p.procs[f]? = some (bipViewCommitPass2 fBaseSet))
    (hSet : MeetsO w p fBaseSet bipBaseSetColorSpec fun _ _ => 1) :
    MeetsO w p f bipViewCommitPass2Spec fun x _ => x.2.2.2.2.1 + 1 := by
  obtain ⟨K, hK⟩ := hSet
  exact MeetsO.of_meets (bipViewCommitPass2_meets (FSet := K * 1) hp hK)
    ⟨K + 65, fun _ => by dsimp only; wr_nlinarith⟩

wram_def bipViewCommit (fZeroLog fZeroFreed fZeroHdr fPass1 fPass2 : ℕ) (bh, vh) {
  nPhi := mem[vh + 4]
  nInc := mem[vh + 5]
  nCur := mem[vh + 6]
  nFr := mem[vh + 7]
  ovPhiBase := mem[vh + 8]
  modEdgesBase := mem[vh + 9]
  ovIncBase := mem[vh + 10]
  modIncBase := mem[vh + 11]
  cursorBase := mem[vh + 12]
  modCurBase := mem[vh + 13]
  fhBase := mem[vh + 14]
  fcBase := mem[vh + 15]
  fnBase := mem[vh + 16]
  fvBase := mem[vh + 17]
  r := fZeroLog(ovIncBase, modIncBase, nInc)
  r := fZeroLog(cursorBase, modCurBase, nCur)
  r := fZeroFreed(fhBase, fcBase, fnBase, fvBase, nFr)
  r := fPass1(bh, modEdgesBase, nPhi)
  r := fPass2(bh, ovPhiBase, modEdgesBase, nPhi)
  r := fZeroHdr(vh)
  return 0
}

/-- Specification of `bipViewCommit`: commits a winning view's coloring `χ_view` into the unfrozen
base `bipBase`, returning `bipBase bh cfg G χ_view` and all 11 view regions completely zeroed
(`Assn.free`), in `O(numSets + 1)` steps. -/
def bipViewCommitSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (bh : ℕ) (vh : ℕ),
    ⌜args = [bh, vh]⌝ *
    bipBase bh cfg G χ_base *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, _, χ_view, _, _⟩ args v => ⨆ (bh : ℕ) (vh : ℕ),
    ⌜args = [bh, vh] ∧ v = 0⌝ *
    bipBase bh cfg G χ_view *
    Assn.free vh 18 *
    Assn.free vcfg.ovPhiBase cfg.m * Assn.free vcfg.modEdgesBase vcfg.cap *
    Assn.free vcfg.ovIncBase (cfg.n * cfg.Δ) * Assn.free vcfg.modIncBase (4 * vcfg.cap) *
    Assn.free vcfg.cursorBase cfg.n * Assn.free vcfg.modCurBase (2 * vcfg.cap) *
    Assn.free vcfg.freedHeadBase cfg.n * Assn.free vcfg.freedColBase (2 * vcfg.cap) *
    Assn.free vcfg.freedNextBase (2 * vcfg.cap) * Assn.free vcfg.freedVertBase (2 * vcfg.cap)

theorem bipViewCommit_meets {w : ℕ} {p : Program}
    {f fZeroLog fZeroFreed fZeroHdr fPass1 fPass2 : ℕ}
    {KLog KFr FHdr KP1 KP2 : ℕ}
    (hp : p.procs[f]? = some (bipViewCommit fZeroLog fZeroFreed fZeroHdr fPass1 fPass2))
    (hLog : Meets w p fZeroLog (bipViewZeroLoggedSpec.withCost fun x _ => KLog * (x.2.2.1 + 1)))
    (hFr : Meets w p fZeroFreed (bipViewZeroFreedSpec.withCost fun x _ => KFr * (x.2.2.1 + 1)))
    (hHdr : Meets w p fZeroHdr (bipViewZeroHeaderSpec.withCost fun _ _ => FHdr))
    (hP1 : Meets w p fPass1 (bipViewCommitPass1Spec.withCost fun x _ => KP1 * (x.2.2.2.2 + 1)))
    (hP2 : Meets w p fPass2 (bipViewCommitPass2Spec.withCost fun x _ => KP2 * (x.2.2.2.2.1 + 1))) :
    Meets w p f (bipViewCommitSpec.withCost fun x _ =>
      (6 * KLog + 2 * KFr + KP1 + KP2) * x.2.2.2.2.2.2 +
      2 * KLog + KFr + KP1 + KP2 + FHdr + 180) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩
  sep_apply bipView_eq vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  sep_words
  have hns_le : numSets ≤ vcfg.cap := h.numSets_le
  have hLogPhi : LoggedOverlayInv cfg.m vcfg.cap A.numModEdges A.ovPhi A.modEdges :=
    ⟨by have := h.numModEdges_le; omega, h.ovPhi_len, h.modEdges_len,
     h.modEdges_nodup, h.modEdges_active, h.modEdges_complete, h.modEdges_tail_zero⟩
  have hLogInc : LoggedOverlayInv (cfg.n * cfg.Δ) (4 * vcfg.cap) A.numModInc A.ovInc A.modInc :=
    ⟨by have := h.numModInc_le; omega, h.ovInc_len, h.modInc_len,
     h.modInc_nodup, h.modInc_active, h.modInc_complete, h.modInc_tail_zero⟩
  have hLogCur : LoggedOverlayInv cfg.n (2 * vcfg.cap) A.numModCur A.cursor A.modCur :=
    ⟨by have := h.numModCur_pot_le; omega, h.cursor_len, h.modCur_len,
     h.modCur_nodup, h.modCur_active, h.modCur_complete, h.modCur_tail_zero⟩
  have hcnt1 : A.numModEdges ≤ numSets := h.numModEdges_le
  have hcnt2 : A.numModInc ≤ 4 * numSets := h.numModInc_le
  have hcnt3 : A.numModCur ≤ 2 * numSets := by have := h.numModCur_pot_le; omega
  have hcnt4 : A.freedUsed ≤ 2 * numSets := h.freedUsed_le
  have hfhL : A.freedHead.length = cfg.n := h.freedHead_len
  have hfcL : A.freedCol.length = 2 * vcfg.cap := h.freedCol_len
  have hfnL : A.freedNext.length = 2 * vcfg.cap := h.freedNext_len
  have hfvL : A.freedVert.length = 2 * vcfg.cap := h.freedVert_len
  have hfu_le : A.freedUsed ≤ 2 * vcfg.cap := by omega
  have hmeL : A.modEdges.length = vcfg.cap := h.modEdges_len
  have hcnt1_cap : A.numModEdges ≤ vcfg.cap := by omega
  have hbridge : commitPass1Chi χ_base A.modEdges A.numModEdges =
      commitPass2Chi χ_view A.modEdges A.numModEdges 0 :=
    commitPass1_eq_pass2_zero (fun e h0 => (h.ovPhi_eq e).1 h0) h.modEdges_complete
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [BipViewCfg.withDims] at hovPhiBase hmodEdgesBase hovIncBase hmodIncBase hcursorBase hmodCurBase hfhBase hfcBase hfnBase hfvBase ⊢
  subst ovPhiBase modEdgesBase ovIncBase modIncBase cursorBase modCurBase fhBase fcBase fnBase fvBase
  sep_step; sep_step
  sep_step from (cfg.n, 2 * vcfg.cap, A.freedUsed, A.freedHead, A.freedCol, A.freedNext, A.freedVert)
  · sep_step from ⟨cfg, G, χ_base, A.modEdges, A.numModEdges⟩
    · rw [hbridge]
      sep_step from ⟨cfg, G, χ_view, vcfg.cap, A.numModEdges, A.ovPhi, A.modEdges⟩
      · have hhdr : (vh ↦ cfg.n) * (vh + 1 ↦ cfg.m) * (vh + 2 ↦ cfg.Δ) * (vh + 3 ↦ vcfg.cap) *
            (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
            (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
            (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
            (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
            (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
            (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
            (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) =
            bipViewHeader vh (vcfg.withDims cfg.n cfg.m cfg.Δ) A := by
          unfold bipViewHeader; rfl
        sep_apply hhdr
        sep_run
        have h1 : KLog * (A.numModInc + 1) ≤ KLog * (4 * numSets + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : KLog * (A.numModCur + 1) ≤ KLog * (2 * numSets + 1) := Nat.mul_le_mul_left _ (by omega)
        have h3 : KFr * (A.freedUsed + 1) ≤ KFr * (2 * numSets + 1) := Nat.mul_le_mul_left _ (by omega)
        have h4 : KP1 * (A.numModEdges + 1) ≤ KP1 * (numSets + 1) := Nat.mul_le_mul_left _ (by omega)
        have h5 : KP2 * (A.numModEdges + 1) ≤ KP2 * (numSets + 1) := Nat.mul_le_mul_left _ (by omega)
        have hsum : KLog * (A.numModInc + 1) + KLog * (A.numModCur + 1) + KFr * (A.freedUsed + 1) +
            KP1 * (A.numModEdges + 1) + KP2 * (A.numModEdges + 1) ≤
            (6 * KLog + 2 * KFr + KP1 + KP2) * numSets + 2 * KLog + KFr + KP1 + KP2 := by
          nlinarith only [h1, h2, h3, h4, h5]
        omega
      · exact h.isPartial_view
      · exact fun e hpos => (h.ovPhi_eq e).2 hpos
    · exact fun j hj => (h.modEdges_active j hj).1
  · exact fun nd hnd => (h.freedNode_spec nd hnd).2.2
  · exact h.freedHead_in_vert
  · exact h.freed_tail_zero

theorem bipViewCommit_meetsO {w : ℕ} {p : Program}
    {f fZeroLog fZeroFreed fZeroHdr fPass1 fPass2 : ℕ}
    (hp : p.procs[f]? = some (bipViewCommit fZeroLog fZeroFreed fZeroHdr fPass1 fPass2))
    (hLog : MeetsO w p fZeroLog bipViewZeroLoggedSpec fun x _ => x.2.2.1 + 1)
    (hFr : MeetsO w p fZeroFreed bipViewZeroFreedSpec fun x _ => x.2.2.1 + 1)
    (hHdr : MeetsO w p fZeroHdr bipViewZeroHeaderSpec fun _ _ => 1)
    (hP1 : MeetsO w p fPass1 bipViewCommitPass1Spec fun x _ => x.2.2.2.2 + 1)
    (hP2 : MeetsO w p fPass2 bipViewCommitPass2Spec fun x _ => x.2.2.2.2.1 + 1) :
    MeetsO w p f bipViewCommitSpec fun x _ => x.2.2.2.2.2.2 + 1 := by
  obtain ⟨K1, hK1⟩ := hLog
  obtain ⟨K2, hK2⟩ := hFr
  obtain ⟨K3, hK3⟩ := hHdr
  obtain ⟨K4, hK4⟩ := hP1
  obtain ⟨K5, hK5⟩ := hP2
  exact MeetsO.of_meets (bipViewCommit_meets (KLog := K1) (KFr := K2) (FHdr := K3 * 1)
      (KP1 := K4) (KP2 := K5) hp hK1 hK2 hK3 hK4 hK5)
    ⟨6 * K1 + 2 * K2 + K3 + K4 + K5 + 180, fun _ => by dsimp only; wr_nlinarith⟩

end Sec3

end Vizing
