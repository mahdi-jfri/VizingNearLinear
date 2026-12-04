module

public import Vizing.Sec3Prog.PathUFOps
public import WordRAM.Module

/-!
# Merging components in `PathUF` and core module bundle

Implements and verifies union-by-size linking and edge-addition path merging on `pathUF a V st`
(`Vizing/Sec3Prog/PathUFDef.lean`, `Vizing/Sec3Prog/PathUFOps.lean`):

* `pathUFLink (a, V, rx, ry, e1, m1, e2, m2)`: merges two distinct root components `rx ≠ ry` by
  size in `O(1)` steps, preserving `st.par z` for every `z < V` and storing endpoints `(e1, e2)`
  and missing-color bits `(m1, m2)` at the winning root.
* `pathUFMerge (fRoot, fLink) (a, V, u, v, cBit)`: adds an edge `(u, v)` of color bit `cBit ∈ {0, 1}`.
  If `u` and `v` are already in the same component (closing an even `{α, β}`-cycle during
  initialization), leaves the `PathUF` unchanged; otherwise computes the surviving path endpoints
  away from `u` and `v` and links the two components by size in `O(log V + 1)` steps.
* `pathUFCoreMod`: non-recursive `Module String` bundling all core `PathUF` procedures, with
  `pathUFCoreMod_noRand` and `pathUFCoreMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

/-! ### Surviving endpoint and link/merge relations -/

/-- The surviving endpoint `(e, m)` of vertex `x`'s path component after attaching an edge of color
bit `cBit ∈ {0, 1}` at `x`:
* if `x`'s component is a singleton `{x}`, `x` itself survives with missing color `flipBit cBit`;
* otherwise the other endpoint of `x`'s component survives with its existing missing-color bit. -/
def pufSurvivingEnd (V : ℕ) (st : PathUFState) (x cBit : ℕ) : ℕ × ℕ :=
  let r := st.S x
  if pufClassSize V st.S r = 1 then (x, flipBit cBit)
  else if (st.ep r).1 = x then ((st.ep r).2, (st.ms r).2)
  else ((st.ep r).1, (st.ms r).1)

theorem pufSurvivingEnd_bounds {V : ℕ} {arr : PathUFArrays} {st : PathUFState} {d : ℕ → ℕ}
    (hI : PathUFInv V arr st d) {x cBit : ℕ} (hx : x < V) :
    (pufSurvivingEnd V st x cBit).1 < V ∧ (pufSurvivingEnd V st x cBit).2 < 2 := by
  unfold pufSurvivingEnd
  dsimp only
  have hr := hI.rep_lt x hx
  have hSr := hI.rep_rep x hx
  have hep := hI.ep_lt (st.S x) hr hSr
  have hms := hI.ms_lt (st.S x) hr hSr
  split_ifs
  · exact ⟨hx, flipBit_lt⟩
  · exact ⟨hep.2, hms.2⟩
  · exact ⟨hep.1, hms.1⟩

/-- `st'` is the result of linking distinct roots `rx ≠ ry` with new endpoints `newEp` and missing
bits `newMs`, returning the surviving root `r ∈ {rx, ry}`. -/
def IsPathUFLink (st : PathUFState) (rx ry : ℕ) (newEp newMs : ℕ × ℕ) (r : ℕ)
    (st' : PathUFState) : Prop :=
  (r = rx ∧ st' = pathUFLinkState st rx ry newEp newMs) ∨
  (r = ry ∧ st' = pathUFLinkState st ry rx newEp newMs)

/-- `st'` is the result of merging the components of `u` and `v` via an edge of color bit `cBit`,
returning the resulting root `r`. If `st.S u = st.S v` (cycle-closing edge), `st' = st`. -/
def IsPathUFMerge (V : ℕ) (st : PathUFState) (u v cBit r : ℕ) (st' : PathUFState) : Prop :=
  if st.S u = st.S v then
    r = st.S u ∧ st' = st
  else
    let p1 := pufSurvivingEnd V st u cBit
    let p2 := pufSurvivingEnd V st v cBit
    IsPathUFLink st (st.S u) (st.S v) (p1.1, p2.1) (p1.2, p2.2) r st'

theorem IsPathUFLink.par_eq {st : PathUFState} {rx ry : ℕ} {newEp newMs : ℕ × ℕ} {r : ℕ}
    {st' : PathUFState} (h : IsPathUFLink st rx ry newEp newMs r st') :
    st'.par = st.par := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem IsPathUFMerge.par_eq {V : ℕ} {st : PathUFState} {u v cBit r : ℕ} {st' : PathUFState}
    (h : IsPathUFMerge V st u v cBit r st') : st'.par = st.par := by
  unfold IsPathUFMerge at h
  split_ifs at h
  · exact h.2 ▸ rfl
  · exact h.par_eq

/-! ### Link two distinct roots (`pathUFLink`) -/

wram_def pathUFLink (a, V, rx, ry, e1, m1, e2, m2) {
  sx := mem[a + V + rx]
  sy := mem[a + V + ry]
  if sx < sy {
    tmp := rx
    rx := ry
    ry := tmp
  }
  mem[a + ry] := rx
  mem[a + V + rx] := sx + sy
  mem[a + 2 * V + ry] := (mem[a + 2 * V + ry] + mem[a + 2 * V + rx]) % 2
  mem[a + 3 * V + rx] := e1
  mem[a + 4 * V + rx] := e2
  mem[a + 5 * V + rx] := m1
  mem[a + 6 * V + rx] := m2
  return rx
}

/-- Link two distinct root components `rx ≠ ry` by size in `O(1)` steps, storing new endpoints
`(e1, e2)` and missing bits `(m1, m2)` at the winning root. -/
def pathUFLinkSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (rx : ℕ) (ry : ℕ) (e1 : ℕ) (m1 : ℕ) (e2 : ℕ) (m2 : ℕ),
    ⌜args = [a, V, rx, ry, e1, m1, e2, m2] ∧
      rx < V ∧ ry < V ∧ st.S rx = rx ∧ st.S ry = ry ∧ rx ≠ ry ∧
      e1 < V ∧ e2 < V ∧ m1 < 2 ∧ m2 < 2⌝ * pathUF a V st
  post := fun (V, st) args v =>
    ⨆ (a : ℕ) (rx : ℕ) (ry : ℕ) (e1 : ℕ) (m1 : ℕ) (e2 : ℕ) (m2 : ℕ) (st' : PathUFState),
    ⌜args = [a, V, rx, ry, e1, m1, e2, m2] ∧
      IsPathUFLink st rx ry (e1, e2) (m1, m2) v st'⌝ * pathUF a V st'

theorem pathUFLink_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFLink) :
    Meets w p f (pathUFLinkSpec.withCost fun _ _ => 140) := by
  sep_enter ⟨V, st⟩ with hrx hry hSx hSy hne he1 he2 hm1 hm2
  sep_words
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hpl := h.parent_len
  have hsl := h.size_len
  have hrl := h.relFlip_len
  have he1l := h.end1_len
  have he2l := h.end2_len
  have hm1l := h.miss1_len
  have hm2l := h.miss2_len
  have hcsx : arr.size[rx]'(by wr_omega) = pufClassSize V st.S rx := by
    have := (h.root rx hrx hSx).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hcsy : arr.size[ry]'(by wr_omega) = pufClassSize V st.S ry := by
    have := (h.root ry hry hSy).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hrfx_lt : arr.relFlip[rx]'(by wr_omega) < 2 := by
    have := h.relFlip_lt rx hrx; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hrfy_lt : arr.relFlip[ry]'(by wr_omega) < 2 := by
    have := h.relFlip_lt ry hry; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hsum_le : pufClassSize V st.S rx + pufClassSize V st.S ry ≤ V :=
    pufClassSize_add_le V st.S hne
  have hV_lt : V < 2 ^ w := by have := hwords (by wr_omega); wr_omega
  sep_step; sep_step; sep_step
  · -- `sx < sy`: swap so `ry` is the new root and `rx` is linked below `ry`
    have hI' := h.link (newEp := (e1, e2)) (newMs := (m1, m2)) hry hrx hSy hSx (Ne.symm hne)
      (by wr_omega) ⟨he1, he2⟩ ⟨hm1, hm2⟩
    dsimp only at hI'
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hI'
    have hcomm : pufClassSize V st.S ry + pufClassSize V st.S rx =
        arr.size[rx]'(by wr_omega) + arr.size[ry]'(by wr_omega) := by rw [hcsx, hcsy]; wr_omega
    rw [hcomm] at hI'
    dsimp only [xorBit] at hI'
    sep_run
    sep_apply pathUF_intro hI'
    sep_entail
  · -- `sy ≤ sx`: `rx` stays root and `ry` is linked below `rx`
    have hI' := h.link (newEp := (e1, e2)) (newMs := (m1, m2)) hrx hry hSx hSy hne
      (by wr_omega) ⟨he1, he2⟩ ⟨hm1, hm2⟩
    dsimp only at hI'
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hI'
    rw [← hcsx, ← hcsy] at hI'
    dsimp only [xorBit] at hI'
    sep_run
    sep_apply pathUF_intro hI'
    sep_entail

theorem pathUFLink_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFLink) :
    MeetsO w p f pathUFLinkSpec fun _ _ => 1 :=
  MeetsO.of_meets (pathUFLink_meets hw hp) ⟨140, fun _ => by dsimp only; wr_omega⟩

/-! ### Helper: compute surviving endpoint of a component (`pathUFSurvEnd`, `pathUFSurvMiss`) -/

/-- Helper procedure computing the surviving endpoint vertex of root `r`'s component away from `x`. -/
wram_def pathUFSurvEnd (a, V, r, x) {
  if mem[a + V + r] == 1 {
    return x
  }
  if mem[a + 3 * V + r] == x {
    return mem[a + 4 * V + r]
  }
  return mem[a + 3 * V + r]
}

/-- Helper procedure computing the surviving missing-color bit of root `r`'s component away from `x`
when attaching an edge of color bit `cBit`. -/
wram_def pathUFSurvMiss (a, V, r, x, cBit) {
  if mem[a + V + r] == 1 {
    return 1 - cBit
  }
  if mem[a + 3 * V + r] == x {
    return mem[a + 6 * V + r]
  }
  return mem[a + 5 * V + r]
}

def pathUFSurvEndSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, V, st.S x, x] ∧ x < V⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, V, st.S x, x] ∧ v = (pufSurvivingEnd V st x 0).1 ∧ v < V⌝ * pathUF a V st

def pathUFSurvMissSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ) (cBit : ℕ),
    ⌜args = [a, V, st.S x, x, cBit] ∧ x < V ∧ cBit < 2⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ) (cBit : ℕ),
    ⌜args = [a, V, st.S x, x, cBit] ∧ v = (pufSurvivingEnd V st x cBit).2 ∧ v < 2⌝ * pathUF a V st

theorem pufSurvivingEnd_fst_indep (V : ℕ) (st : PathUFState) (x cBit : ℕ) :
    (pufSurvivingEnd V st x cBit).1 = (pufSurvivingEnd V st x 0).1 := by
  unfold pufSurvivingEnd; dsimp only; split_ifs <;> rfl

theorem pathUFSurvEnd_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFSurvEnd) :
    Meets w p f (pathUFSurvEndSpec.withCost fun _ _ => 50) := by
  sep_enter ⟨V, st⟩ with hx
  sep_words
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hr := h.rep_lt x hx
  have hSr := h.rep_rep x hx
  have hsl := h.size_len
  have he1l := h.end1_len
  have he2l := h.end2_len
  have hep := h.ep_lt _ hr hSr
  have hsz_eq : arr.size[st.S x]'(by wr_omega) = pufClassSize V st.S (st.S x) := by
    have := (h.root _ hr hSr).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he1_eq : arr.end1[st.S x]'(by wr_omega) = (st.ep (st.S x)).1 := by
    have := (h.root _ hr hSr).2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he2_eq : arr.end2[st.S x]'(by wr_omega) = (st.ep (st.S x)).2 := by
    have := (h.root _ hr hSr).2.2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  sep_run
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufSurvivingEnd; dsimp only; rw [← hsz_eq]; simp [hcond]
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufSurvivingEnd; dsimp only; rw [← hsz_eq, ← he1_eq, ← he2_eq]; simp [hcond, hcond_1]
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufSurvivingEnd; dsimp only; rw [← hsz_eq, ← he1_eq]; simp [hcond, hcond_1]

theorem pathUFSurvMiss_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFSurvMiss) :
    Meets w p f (pathUFSurvMissSpec.withCost fun _ _ => 55) := by
  sep_enter ⟨V, st⟩ with hx hcBit
  sep_words
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hr := h.rep_lt x hx
  have hSr := h.rep_rep x hx
  have hsl := h.size_len
  have he1l := h.end1_len
  have hm1l := h.miss1_len
  have hm2l := h.miss2_len
  have hms := h.ms_lt _ hr hSr
  have hsz_eq : arr.size[st.S x]'(by wr_omega) = pufClassSize V st.S (st.S x) := by
    have := (h.root _ hr hSr).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he1_eq : arr.end1[st.S x]'(by wr_omega) = (st.ep (st.S x)).1 := by
    have := (h.root _ hr hSr).2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hm1_eq : arr.miss1[st.S x]'(by wr_omega) = (st.ms (st.S x)).1 := by
    have := (h.root _ hr hSr).2.2.2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hm2_eq : arr.miss2[st.S x]'(by wr_omega) = (st.ms (st.S x)).2 := by
    have := (h.root _ hr hSr).2.2.2.2.2.2.2; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  sep_run
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufSurvivingEnd flipBit; dsimp only; rw [← hsz_eq]; simp [hcond]
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufSurvivingEnd; dsimp only; rw [← hsz_eq, ← he1_eq, ← hm2_eq]; simp [hcond, hcond_1]
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufSurvivingEnd; dsimp only; rw [← hsz_eq, ← he1_eq, ← hm1_eq]; simp [hcond, hcond_1]

/-! ### Path merge (`pathUFMerge`) -/

wram_def pathUFMerge (fRoot fSurvE fSurvM fLink : ℕ) (a, V, u, v, cBit) {
  ru := fRoot(a, u)
  rv := fRoot(a, v)
  if ru == rv {
    return ru
  }
  e1 := fSurvE(a, V, ru, u)
  m1 := fSurvM(a, V, ru, u, cBit)
  e2 := fSurvE(a, V, rv, v)
  m2 := fSurvM(a, V, rv, v, cBit)
  r := fLink(a, V, ru, rv, e1, m1, e2, m2)
  return r
}

/-- Merge the path components of `u` and `v` via an edge of color bit `cBit ∈ {0, 1}` in
`O(log V + 1)` steps. No-op when `st.S u = st.S v` (even cycle). -/
def pathUFMergeSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (u : ℕ) (v : ℕ) (cBit : ℕ),
    ⌜args = [a, V, u, v, cBit] ∧ u < V ∧ v < V ∧ cBit < 2⌝ * pathUF a V st
  post := fun (V, st) args res => ⨆ (a : ℕ) (u : ℕ) (v : ℕ) (cBit : ℕ) (st' : PathUFState),
    ⌜args = [a, V, u, v, cBit] ∧ IsPathUFMerge V st u v cBit res st'⌝ * pathUF a V st'

theorem pathUFMerge_meets {w : ℕ} {p : Program} {f fRoot fSurvE fSurvM fLink : ℕ} {F : ℕ → ℕ}
    (hp : p.procs[f]? = some (pathUFMerge fRoot fSurvE fSurvM fLink))
    (hRoot : Meets w p fRoot (pathUFFindRootSpec.withCost fun x _ => F x.1))
    (hSurvE : Meets w p fSurvE (pathUFSurvEndSpec.withCost fun _ _ => 50))
    (hSurvM : Meets w p fSurvM (pathUFSurvMissSpec.withCost fun _ _ => 55))
    (hLink : Meets w p fLink (pathUFLinkSpec.withCost fun _ _ => 140)) :
    Meets w p f (pathUFMergeSpec.withCost fun x _ => 2 * F x.1 + 420) := by
  sep_enter ⟨V, st⟩ with hu hv hcBit
  sep_words
  have hru_lt : st.S u < V := hwords_1 u hu
  have hrv_lt : st.S v < V := hwords_1 v hv
  have hSru : st.S (st.S u) = st.S u := hwords_2 u hu
  have hSrv : st.S (st.S v) = st.S v := hwords_2 v hv
  sep_step; sep_step; sep_step
  · sep_run
  · sep_run
    unfold IsPathUFMerge
    simp only [hcond, ↓reduceIte, pufSurvivingEnd_fst_indep V st u cBit,
      pufSurvivingEnd_fst_indep V st v cBit]
    rwa [← he1, ← he2, ← hm1, ← hm2]

theorem pathUFMerge_meetsO {w : ℕ} {p : Program} {f fRoot fSurvE fSurvM fLink : ℕ}
    (hp : p.procs[f]? = some (pathUFMerge fRoot fSurvE fSurvM fLink))
    (hRoot : MeetsO w p fRoot pathUFFindRootSpec fun x _ => Nat.log 2 x.1 + 1)
    (hSurvE : Meets w p fSurvE (pathUFSurvEndSpec.withCost fun _ _ => 50))
    (hSurvM : Meets w p fSurvM (pathUFSurvMissSpec.withCost fun _ _ => 55))
    (hLink : Meets w p fLink (pathUFLinkSpec.withCost fun _ _ => 140)) :
    MeetsO w p f pathUFMergeSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_callee hRoot fun K hK =>
    ⟨_, pathUFMerge_meets (F := fun V => K * (Nat.log 2 V + 1)) hp hK hSurvE hSurvM hLink,
      ⟨2 * K + 420, fun _ => by dsimp only; wr_nlinarith⟩⟩

/-! ### Core module bundle (`pathUFCoreMod`) -/

/-- Non-recursive module bundling all core `PathUF` procedures (callers precede callees). -/
def pathUFCoreMod : Module String :=
  ⟨[("pathUFMerge", fun idx =>
      pathUFMerge (idx "pathUFFindRoot") (idx "pathUFSurvEnd")
        (idx "pathUFSurvMiss") (idx "pathUFLink")),
    ("pathUFFlip", fun idx => pathUFFlip (idx "pathUFFindRoot") (idx "pathUFFlipRoot")),
    ("pathUFOtherEnd", fun idx => pathUFOtherEnd (idx "pathUFFindRoot")),
    ("pathUFIsMiss", fun idx => pathUFIsMiss (idx "pathUFFindRoot")),
    ("pathUFInit", fun _ => pathUFInit),
    ("pathUFClear", fun _ => pathUFClear),
    ("pathUFFindRoot", fun _ => pathUFFindRoot),
    ("pathUFFindParity", fun _ => pathUFFindParity),
    ("pathUFFlipRoot", fun _ => pathUFFlipRoot),
    ("pathUFSurvEnd", fun _ => pathUFSurvEnd),
    ("pathUFSurvMiss", fun _ => pathUFSurvMiss),
    ("pathUFLink", fun _ => pathUFLink)]⟩

theorem pathUFCoreMod_noRand : pathUFCoreMod.NoRand := by
  unfold pathUFCoreMod; wram_no_rand

/-- Every procedure of `pathUFCoreMod` meets its `O`-specification in any program placing it. -/
theorem pathUFCoreMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 6 < 2 ^ w)
    (hp : pathUFCoreMod.Placed p idx) :
    MeetsO w p (idx "pathUFInit") pathUFInitSpec (fun V _ => V + 1) ∧
    MeetsO w p (idx "pathUFClear") pathUFClearSpec (fun x _ => x.1 + 1) ∧
    MeetsO w p (idx "pathUFFindRoot") pathUFFindRootSpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "pathUFFindParity") pathUFFindParitySpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "pathUFFlipRoot") pathUFFlipRootSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "pathUFFlip") pathUFFlipSpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "pathUFOtherEnd") pathUFOtherEndSpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "pathUFIsMiss") pathUFIsMissSpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "pathUFLink") pathUFLinkSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "pathUFMerge") pathUFMergeSpec (fun x _ => Nat.log 2 x.1 + 1) := by
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hRoot := pathUFFindRoot_meetsO (w := w)
    (hp.get (n := "pathUFFindRoot") (b := fun _ => pathUFFindRoot) (by simp [pathUFCoreMod]))
  have hFlipR := pathUFFlipRoot_meets (w := w) hw
    (hp.get (n := "pathUFFlipRoot") (b := fun _ => pathUFFlipRoot) (by simp [pathUFCoreMod]))
  have hSurvE := pathUFSurvEnd_meets (w := w) hw4
    (hp.get (n := "pathUFSurvEnd") (b := fun _ => pathUFSurvEnd) (by simp [pathUFCoreMod]))
  have hSurvM := pathUFSurvMiss_meets (w := w) hw
    (hp.get (n := "pathUFSurvMiss") (b := fun _ => pathUFSurvMiss) (by simp [pathUFCoreMod]))
  have hLink := pathUFLink_meets (w := w) hw
    (hp.get (n := "pathUFLink") (b := fun _ => pathUFLink) (by simp [pathUFCoreMod]))
  exact
    ⟨pathUFInit_meetsO hw4 (hp.get (n := "pathUFInit") (b := fun _ => pathUFInit) (by simp [pathUFCoreMod])),
     pathUFClear_meetsO hw (hp.get (n := "pathUFClear") (b := fun _ => pathUFClear) (by simp [pathUFCoreMod])),
     hRoot,
     pathUFFindParity_meetsO hw2 (hp.get (n := "pathUFFindParity") (b := fun _ => pathUFFindParity) (by simp [pathUFCoreMod])),
     pathUFFlipRoot_meetsO hw (hp.get (n := "pathUFFlipRoot") (b := fun _ => pathUFFlipRoot) (by simp [pathUFCoreMod])),
     pathUFFlip_meetsO (hp.get (n := "pathUFFlip") (b := fun idx => pathUFFlip (idx "pathUFFindRoot") (idx "pathUFFlipRoot")) (by simp [pathUFCoreMod])) hRoot hFlipR,
     pathUFOtherEnd_meetsO hw4 (hp.get (n := "pathUFOtherEnd") (b := fun idx => pathUFOtherEnd (idx "pathUFFindRoot")) (by simp [pathUFCoreMod])) hRoot,
     pathUFIsMiss_meetsO hw (hp.get (n := "pathUFIsMiss") (b := fun idx => pathUFIsMiss (idx "pathUFFindRoot")) (by simp [pathUFCoreMod])) hRoot,
     pathUFLink_meetsO hw (hp.get (n := "pathUFLink") (b := fun _ => pathUFLink) (by simp [pathUFCoreMod])),
     pathUFMerge_meetsO (hp.get (n := "pathUFMerge") (b := fun idx => pathUFMerge (idx "pathUFFindRoot") (idx "pathUFSurvEnd") (idx "pathUFSurvMiss") (idx "pathUFLink")) (by simp [pathUFCoreMod])) hRoot hSurvE hSurvM hLink⟩

end Sec3

end Vizing
