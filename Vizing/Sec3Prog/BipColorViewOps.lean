module

public import Vizing.Sec3Prog.BipColorViewDef

/-!
# Parallel views on a frozen base coloring: init, queries, and amortized `O(1)` updates

Implements and verifies on top of `bipBaseFrozen` (`Vizing/Sec3Prog/BipColorDef.lean`) and
`bipView` (`Vizing/Sec3Prog/BipColorViewDef.lean`):

* `bipViewInit`: initializes a view from `Assn.free` in `O(1)` time (no scan of `n`, `m`, `n * Δ`,
  or `cap`).
* `bipViewGetColor`: edge color query `optColorWord (χ_view ⟨e, he⟩)` in `O(1)` time.
* `bipViewEdgeOfColor`: edge-of-color query satisfying `EdgeOfColorSpec G χ_view u c val` in
  `O(1)` time.
* `bipViewWriteSlot`, `bipViewPushFreed`, `bipViewUncolor`, `bipViewColor`, and `bipViewSetColor`:
  edge color update in `O(1)` amortized time (depositing credits into `bipViewPot` to pay for
  future `bipViewMissingColor` scans).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Credit-generalized `bipView_intro_nocred` helper -/

theorem bipView_intro_nocred {vh : ℕ} {vcfg : BipViewCfg} {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    {A : BipViewArrays} (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A) :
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
      bipView vh vcfg G χ_base χ_view missL0 numSets * Assn.gc := by
  set P : Assn :=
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
      Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert
  have h1 : ($ (bipViewPot vcfg G χ_view missL0 A : ℤ)) * P ≤
      bipView vh vcfg G χ_base χ_view missL0 numSets * Assn.gc := by
    simpa only [P, mul_assoc] using bipView_intro (vh := vh) hI
  calc P = 1 * P := (one_mul P).symm
    _ = ($ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) * $ (bipViewPot vcfg G χ_view missL0 A : ℤ)) * P := by
        rw [Assn.credits_mul_credits, neg_add_cancel, Assn.credits_zero]
    _ = $ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) * ($ (bipViewPot vcfg G χ_view missL0 A : ℤ) * P) :=
        mul_assoc _ _ _
    _ ≤ $ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) *
        (bipView vh vcfg G χ_base χ_view missL0 numSets * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl h1
    _ = $ (-(bipViewPot vcfg G χ_view missL0 A : ℤ)) *
        bipView vh vcfg G χ_base χ_view missL0 numSets * Assn.gc := (mul_assoc _ _ _).symm

/-! ### Logged overlay array helper (`bipViewWriteSlot`) -/

/-- Generic invariant for a logged overlay array `arr[0..M-1]` (`0` = untouched, `> 0` = modified)
backed by a duplicate-free modification log `log[0..cap-1]` with `cnt` active entries. -/
structure LoggedOverlayInv (M cap cnt : ℕ) (arr log : List ℕ) : Prop where
  cnt_le : cnt ≤ cap
  arr_len : arr.length = M
  log_len : log.length = cap
  nodup : (log.take cnt).Nodup
  active : ∀ i < cnt, log.getD i 0 < M ∧ 0 < arr.getD (log.getD i 0) 0
  complete : ∀ x < M, 0 < arr.getD x 0 → x ∈ log.take cnt
  tail_zero : ∀ i, cnt ≤ i → i < cap → log.getD i 0 = 0

theorem LoggedOverlayInv.take_len {M cap cnt : ℕ} {arr log : List ℕ}
    (hI : LoggedOverlayInv M cap cnt arr log) : (log.take cnt).length = cnt := by
  rw [List.length_take, hI.log_len]; exact Nat.min_eq_left hI.cnt_le

theorem LoggedOverlayInv.write_pos {M cap cnt : ℕ} {arr log : List ℕ}
    (hI : LoggedOverlayInv M cap cnt arr log) {slot val : ℕ}
    (hslot : slot < M) (hval : 0 < val) (hpos : 0 < arr.getD slot 0) :
    LoggedOverlayInv M cap cnt (arr.set slot val) log where
  cnt_le := hI.cnt_le
  arr_len := by simp [hI.arr_len]
  log_len := hI.log_len
  nodup := hI.nodup
  active i hi := by
    obtain ⟨h1, h2⟩ := hI.active i hi
    refine ⟨h1, ?_⟩
    rw [puf_getD_set, hI.arr_len]
    split_ifs <;> omega
  complete x hx hxp := by
    rw [puf_getD_set, hI.arr_len] at hxp
    by_cases hxs : x = slot
    · subst hxs; exact hI.complete x hx hpos
    · simp only [hxs, false_and, ↓reduceIte] at hxp
      exact hI.complete x hx hxp
  tail_zero := hI.tail_zero

theorem LoggedOverlayInv.write_zero {M cap cnt : ℕ} {arr log : List ℕ}
    (hI : LoggedOverlayInv M cap cnt arr log) {slot val : ℕ}
    (hslot : slot < M) (hval : 0 < val) (hzero : arr.getD slot 0 = 0) (hroom : cnt < cap) :
    LoggedOverlayInv M cap (cnt + 1) (arr.set slot val) (log.set cnt slot) := by
  have hnot : slot ∉ log.take cnt := fun hm => by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    have hi' : i < cnt := by rwa [hI.take_len] at hi
    have hget : log.getD i 0 = slot := by
      rw [List.getD_eq_getElem _ _ (by have := hI.log_len; omega)]
      simpa [List.getElem_take] using heq
    have := (hI.active i hi').2
    rw [hget] at this; omega
  have htake : (log.set cnt slot).take (cnt + 1) = log.take cnt ++ [slot] := by
    refine List.ext_getElem (by
      rw [List.length_take, List.length_set, hI.log_len, List.length_append, hI.take_len]
      simp; omega) fun i hi₁ hi₂ => ?_
    rw [List.length_take, List.length_set, hI.log_len] at hi₁
    have hi_lt : i < cnt + 1 := (Nat.lt_min.mp hi₁).1
    rw [List.getElem_take, List.getElem_set]
    by_cases hci : cnt = i
    · subst hci
      simp [List.getElem_append_right (by rw [hI.take_len]), hI.take_len]
    · simp only [hci, ↓reduceIte]
      rw [List.getElem_append_left (by rw [hI.take_len]; omega), List.getElem_take]
  refine {
    cnt_le := by omega
    arr_len := by simp [hI.arr_len]
    log_len := by simp [hI.log_len]
    nodup := by
      rw [htake, List.nodup_append]
      exact ⟨hI.nodup, List.nodup_singleton slot, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩
    active := fun i hi => by
      rw [puf_getD_set, hI.log_len, puf_getD_set, hI.arr_len]
      by_cases hic : i = cnt
      · subst hic; simp [hroom, hslot, hval]
      · simp only [hic, false_and, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hI.active i (by omega)
        refine ⟨h1, ?_⟩
        split_ifs <;> omega
    complete := fun x hx hxp => by
      rw [htake, List.mem_append, List.mem_singleton]
      rw [puf_getD_set, hI.arr_len] at hxp
      by_cases hxs : x = slot
      · exact Or.inr hxs
      · simp only [hxs, false_and, ↓reduceIte] at hxp
        exact Or.inl (hI.complete x hx hxp)
    tail_zero := fun i hi1 hi2 => by
      rw [puf_getD_set, hI.log_len]
      simp only [show i ≠ cnt by omega, false_and, ↓reduceIte]
      exact hI.tail_zero i (by omega) hi2
  }

wram_def bipViewWriteSlot (arrBase, logBase, cntAddr, slot, val) {
  old := mem[arrBase + slot]
  if old == 0 {
    k := mem[cntAddr]
    mem[logBase + k] := slot
    mem[cntAddr] := k + 1
  }
  mem[arrBase + slot] := val
  return 0
}

def bipViewWriteSlotSpec : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (M, cap, cnt, arr, log, slot, val) args =>
    ⨆ (arrBase : ℕ) (logBase : ℕ) (cntAddr : ℕ),
      ⌜args = [arrBase, logBase, cntAddr, slot, val] ∧
        LoggedOverlayInv M cap cnt arr log ∧
        slot < M ∧ 0 < val ∧ (arr.getD slot 0 = 0 → cnt < cap)⌝ *
      Assn.list arrBase arr * Assn.list logBase log * (cntAddr ↦ cnt)
  post := fun (M, cap, cnt, arr, _, slot, val) args v =>
    ⨆ (arrBase : ℕ) (logBase : ℕ) (cntAddr : ℕ) (cnt' : ℕ) (log' : List ℕ),
      ⌜args = [arrBase, logBase, cntAddr, slot, val] ∧ v = 0 ∧
        cnt' ≤ cnt + 1 ∧ LoggedOverlayInv M cap cnt' (arr.set slot val) log'⌝ *
      Assn.list arrBase (arr.set slot val) * Assn.list logBase log' * (cntAddr ↦ cnt')

private theorem view_wordFact_list_mul_lt {w a b : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length) :
    WordFact w (Assn.list a l₁ * Assn.list b l₂) (l₂.length < 2 ^ w) := by
  rintro h c ⟨h1, h2, c1, c2, hd, rfl, rfl, hl1, hl2⟩ hok _ _ _
  rw [Assn.list_eq_cells] at hl1 hl2
  obtain ⟨rfl, -⟩ := hl1
  obtain ⟨rfl, -⟩ := hl2
  have ha : a < 2 ^ w :=
    (Heap.addrOk_union.mp hok).1 a _ (Heap.restrict_apply_of_mem ⟨le_rfl, by omega⟩)
  have hb_end : b + l₂.length - 1 < 2 ^ w :=
    (Heap.addrOk_union.mp hok).2 (b + l₂.length - 1) _
      (Heap.restrict_apply_of_mem ⟨by omega, by omega⟩)
  have hdisj := hd a
  have ha_mem : a ∈ Set.Ico a (a + l₁.length) := ⟨le_rfl, by omega⟩
  rw [Heap.restrict_apply_of_mem ha_mem] at hdisj
  rcases hdisj with hne | hnone
  · simp at hne
  · rw [Heap.restrict_eq_none, Set.mem_Ico] at hnone
    omega

theorem bipViewWriteSlot_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewWriteSlot) :
    Meets w p f (bipViewWriteSlotSpec.withCost fun _ _ => 50) := by
  sep_enter ⟨M, cap, cnt, arr, log, slot, val⟩ with hI hslot hval hroom
  sep_words
  have harrL := hI.arr_len
  have hlogL := hI.log_len
  apply SE.words; intro _ hW
  sep_step; sep_step
  · have h0 : arr.getD slot 0 = 0 := by rwa [List.getD_eq_getElem arr 0 (by wr_omega)]
    have hlt : cnt < cap := hroom h0
    have hcap_lt_w : log.length < 2 ^ w := by
      have hwf := WordFact.mul_right
        (view_wordFact_list_mul_lt (w := w) (a := arrBase) (b := logBase)
          (l₁ := arr) (l₂ := log) (by omega) (by omega)) (cntAddr ↦ cnt)
      exact hW _ (by simpa [List.prod_cons, mul_one, mul_assoc] using hwf)
    have hcnt1_w : cnt + 1 < 2 ^ w := by omega
    have h1w : 1 < 2 ^ w := by omega
    sep_run
    exact hI.write_zero hslot hval h0 hlt
  · have hpos : 0 < arr.getD slot 0 := by rw [List.getD_eq_getElem arr 0 (by wr_omega)]; omega
    sep_run
    exact hI.write_pos hslot hval hpos

theorem bipViewWriteSlot_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewWriteSlot) :
    MeetsO w p f bipViewWriteSlotSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipViewWriteSlot_meets hp) ⟨50, fun _ => by simp⟩

/-! ### `O(1)` view initialization (`bipViewInit`) -/

wram_def bipViewInit (vh, n, m, Δ, cap, ovPhiBase, modEdgesBase, ovIncBase, modIncBase,
    cursorBase, modCurBase, freedHeadBase, freedColBase, freedNextBase, freedVertBase) {
  mem[vh] := n
  mem[vh + 1] := m
  mem[vh + 2] := Δ
  mem[vh + 3] := cap
  mem[vh + 8] := ovPhiBase
  mem[vh + 9] := modEdgesBase
  mem[vh + 10] := ovIncBase
  mem[vh + 11] := modIncBase
  mem[vh + 12] := cursorBase
  mem[vh + 13] := modCurBase
  mem[vh + 14] := freedHeadBase
  mem[vh + 15] := freedColBase
  mem[vh + 16] := freedNextBase
  mem[vh + 17] := freedVertBase
  return 0
}

/-- Specification of `bipViewInit`: initializes a `BipView` at `vh` on top of a frozen base
coloring in `O(1)` time from `Assn.free` regions (never scanning `n`, `m`, `n * Δ`, or `cap`). -/
def bipViewInitSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) × (Fin vcfg.m → Option ℕ) ×
      (ℕ → List ℕ)) where
  pre := fun ⟨vcfg, G, χ_base, missL0⟩ args => ⨆ (vh : ℕ),
    ⌜args = [vh, vcfg.n, vcfg.m, vcfg.Δ, vcfg.cap, vcfg.ovPhiBase, vcfg.modEdgesBase,
      vcfg.ovIncBase, vcfg.modIncBase, vcfg.cursorBase, vcfg.modCurBase,
      vcfg.freedHeadBase, vcfg.freedColBase, vcfg.freedNextBase, vcfg.freedVertBase] ∧
      1 ≤ vcfg.Δ ∧ 2 ≤ vcfg.ovPhiBase ∧ 2 ≤ vcfg.ovIncBase ∧
      G.IsPartialColoring vcfg.Δ χ_base ∧
      (∀ u : Fin vcfg.n, 0 < G.deg u →
        (missL0 u.1).Nodup ∧
        (missL0 u.1).toFinset = shiftDown (G.miss vcfg.Δ χ_base u ∩ Finset.Icc 1 (G.deg u)))⌝ *
    Assn.free vh 18 *
    Assn.free vcfg.ovPhiBase vcfg.m * Assn.free vcfg.modEdgesBase vcfg.cap *
    Assn.free vcfg.ovIncBase (vcfg.n * vcfg.Δ) * Assn.free vcfg.modIncBase (4 * vcfg.cap) *
    Assn.free vcfg.cursorBase vcfg.n * Assn.free vcfg.modCurBase (2 * vcfg.cap) *
    Assn.free vcfg.freedHeadBase vcfg.n * Assn.free vcfg.freedColBase (2 * vcfg.cap) *
    Assn.free vcfg.freedNextBase (2 * vcfg.cap) * Assn.free vcfg.freedVertBase (2 * vcfg.cap)
  post := fun ⟨vcfg, G, χ_base, missL0⟩ args v => ⨆ (vh : ℕ),
    ⌜args = [vh, vcfg.n, vcfg.m, vcfg.Δ, vcfg.cap, vcfg.ovPhiBase, vcfg.modEdgesBase,
      vcfg.ovIncBase, vcfg.modIncBase, vcfg.cursorBase, vcfg.modCurBase,
      vcfg.freedHeadBase, vcfg.freedColBase, vcfg.freedNextBase, vcfg.freedVertBase] ∧
      v = 0⌝ *
    bipView vh vcfg G χ_base χ_base missL0 0

theorem bipViewInit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewInit) :
    Meets w p f (bipViewInitSpec.withCost fun _ _ => 90) := by
  sep_enter ⟨vcfg, G, χ_base, missL0⟩ with hΔ hphi2 hinc2 hpart hL
  sep_apply free_split_bipViewHeader vh
  have hpot0 : bipViewPot vcfg G χ_base missL0 (BipViewArrays.empty vcfg) = 0 := by
    unfold bipViewPot BipViewArrays.empty
    rw [phiFree_zero, phiCur_init hL]; simp
  sep_run
  have h0cred : ($ (bipViewPot vcfg G χ_base missL0 (BipViewArrays.empty vcfg) : ℤ)) = (1 : Assn) := by
    rw [hpot0]; exact Assn.credits_zero
  have hI0 := bipViewInv_init (vcfg := vcfg) hΔ hphi2 hinc2 hpart hL
  have hint := bipView_intro (vh := vh) hI0
  rw [h0cred, one_mul] at hint
  simp only [BipViewArrays.empty] at hint
  dsimp only [Assn.free]
  sep_apply hint
  sep_entail

theorem bipViewInit_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewInit) :
    MeetsO w p f bipViewInitSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipViewInit_meets hp) ⟨90, fun _ => by simp⟩

/-! ### `O(1)` view queries (`bipViewGetColor`, `bipViewEdgeOfColor`) -/

wram_def bipViewGetColor (fBaseGet : ℕ) (bh, vh, e) {
  ovPhiBase := mem[vh + 8]
  ov := mem[ovPhiBase + e]
  if 0 < ov {
    return ov - 1
  }
  c := fBaseGet(bh, e)
  return c
}

/-- Rewrite a `BipViewCfg` to use dimensions `(n, m, Δ)` directly without dependent casts. -/
def BipViewCfg.withDims (vcfg : BipViewCfg) (n m Δ : ℕ) : BipViewCfg :=
  { vcfg with n := n, m := m, Δ := Δ }

/-- Specification of `bipViewGetColor`: returns `optColorWord (χ_view ⟨e, he⟩)` in `O(1)` time,
reading `ovPhi` first and falling back to `bipBaseFrozen`. -/
def bipViewGetColorSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (bh : ℕ) (vh : ℕ) (e : ℕ),
    ⌜args = [bh, vh, e] ∧ e < cfg.m⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args v => ⨆ (bh : ℕ) (vh : ℕ) (e : ℕ),
    ⌜args = [bh, vh, e] ∧ ∀ he : e < cfg.m, v = optColorWord (χ_view ⟨e, he⟩)⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets

theorem bipViewGetColor_meets {w : ℕ} {p : Program} {f fBaseGet : ℕ} {FBase : ℕ}
    (hp : p.procs[f]? = some (bipViewGetColor fBaseGet))
    (hBase : Meets w p fBaseGet (bipBaseFrozenGetColorSpec.withCost fun _ _ => FBase)) :
    Meets w p f (bipViewGetColorSpec.withCost fun _ _ => FBase + 45) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with he
  sep_apply bipView_eq vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  sep_words
  have hovL : A.ovPhi.length = cfg.m := h.ovPhi_len
  sep_step; sep_step; sep_step
  · -- `0 < ov`: view overrode `e`
    have hov_e : ov = A.ovPhi[e]'(by wr_omega) := by simpa [hovPhiBase] using hov
    have hov_pos : 0 < A.ovPhi.getD e 0 := by rw [List.getD_eq_getElem A.ovPhi 0 (by wr_omega), ← hov_e]; exact hcond
    sep_run
    · sep_apply bipView_intro_nocred h
      sep_entail
    · intro he'
      have h1 := (h.ovPhi_eq ⟨e, he'⟩).2 hov_pos
      dsimp only at h1
      rwa [List.getD_eq_getElem A.ovPhi 0 (by wr_omega), ← hov_e] at h1
  · -- `ov = 0`: fall back to `bipBaseFrozen`
    have hov_e : ov = A.ovPhi[e]'(by wr_omega) := by simpa [hovPhiBase] using hov
    have hov0 : A.ovPhi.getD e 0 = 0 := by rw [List.getD_eq_getElem A.ovPhi 0 (by wr_omega), ← hov_e]; omega
    sep_step
    sep_step from ⟨cfg, G, χ_base, missL0⟩ with hbase_res
    sep_run
    · sep_apply bipView_intro_nocred h
      sep_entail
    · intro he'
      have h1 : χ_view ⟨e, he'⟩ = χ_base ⟨e, he'⟩ := (h.ovPhi_eq ⟨e, he'⟩).1 hov0
      rw [h1]
      exact hbase_res he'

theorem bipViewGetColor_meetsO {w : ℕ} {p : Program} {f fBaseGet : ℕ}
    (hp : p.procs[f]? = some (bipViewGetColor fBaseGet))
    (hBase : MeetsO w p fBaseGet bipBaseFrozenGetColorSpec fun _ _ => 1) :
    MeetsO w p f bipViewGetColorSpec fun _ _ => 1 := by
  obtain ⟨K, hK⟩ := hBase
  exact MeetsO.of_meets (bipViewGetColor_meets (FBase := K * 1) hp hK)
    ⟨K + 45, fun _ => by dsimp only; wr_omega⟩

wram_def bipViewEdgeOfColor (fBaseEOC : ℕ) (bh, vh, u, c) {
  Δ := mem[vh + 2]
  ovIncBase := mem[vh + 10]
  ov := mem[ovIncBase + (u * Δ + (c - 1))]
  if 0 < ov {
    return ov - 1
  }
  r := fBaseEOC(bh, u, c)
  return r
}

/-- Specification of `bipViewEdgeOfColor`: returns `val` satisfying `EdgeOfColorSpec G χ_view u c val`
in `O(1)` time. -/
def bipViewEdgeOfColorSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [bh, vh, u, c] ∧ u < cfg.n ∧ 1 ≤ c ∧ c ≤ cfg.Δ⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args v => ⨆ (bh : ℕ) (vh : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [bh, vh, u, c] ∧ ∀ hu : u < cfg.n, EdgeOfColorSpec G χ_view ⟨u, hu⟩ c v⌝ *
    bipBaseFrozen bh cfg G χ_base missL0 *
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets

theorem bipViewEdgeOfColor_meets {w : ℕ} {p : Program} {f fBaseEOC : ℕ} {FBase : ℕ}
    (hp : p.procs[f]? = some (bipViewEdgeOfColor fBaseEOC))
    (hBase : Meets w p fBaseEOC (bipBaseFrozenEdgeOfColorSpec.withCost fun _ _ => FBase)) :
    Meets w p f (bipViewEdgeOfColorSpec.withCost fun _ _ => FBase + 50) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hu hc1 hc2
  sep_apply bipView_eq vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets
  sep_words
  have hovL : A.ovInc.length = cfg.n * cfg.Δ := h.ovInc_len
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
    · sep_apply bipView_intro_nocred h
      sep_entail
    · intro hu'
      have h1 := (h.ovInc_spec ⟨u, hu'⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)).2 hov_pos
      dsimp only [BipViewCfg.withDims] at h1
      rwa [List.getD_eq_getElem A.ovInc 0 (by wr_omega), ← hov_s] at h1
  · have hov_s : ov = A.ovInc[u * cfg.Δ + (c - 1)]'(by wr_omega) := by simpa using hov
    have hov0 : A.ovInc.getD (u * cfg.Δ + (c - 1)) 0 = 0 := by
      rw [List.getD_eq_getElem A.ovInc 0 (by wr_omega), ← hov_s]; omega
    sep_step
    sep_step from ⟨cfg, G, χ_base, missL0⟩ with hbase_res
    sep_run
    · sep_apply bipView_intro_nocred h
      sep_entail
    · intro hu'
      exact (h.ovInc_spec ⟨u, hu'⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)).1 hov0 _ (hbase_res hu')

theorem bipViewEdgeOfColor_meetsO {w : ℕ} {p : Program} {f fBaseEOC : ℕ}
    (hp : p.procs[f]? = some (bipViewEdgeOfColor fBaseEOC))
    (hBase : MeetsO w p fBaseEOC bipBaseFrozenEdgeOfColorSpec fun _ _ => 1) :
    MeetsO w p f bipViewEdgeOfColorSpec fun _ _ => 1 := by
  obtain ⟨K, hK⟩ := hBase
  exact MeetsO.of_meets (bipViewEdgeOfColor_meets (FBase := K * 1) hp hK)
    ⟨K + 50, fun _ => by dsimp only; wr_omega⟩

/-! ### Freed-color push helper (`bipViewPushFreed`) -/

wram_def bipViewPushFreed (vh, u, c) {
  fhBase := mem[vh + 14]
  fcBase := mem[vh + 15]
  fnBase := mem[vh + 16]
  fvBase := mem[vh + 17]
  k := mem[vh + 7]
  oldH := mem[fhBase + u]
  mem[fcBase + k] := c
  mem[fnBase + k] := oldH
  mem[fvBase + k] := u
  mem[fhBase + u] := k + 1
  mem[vh + 7] := k + 1
  return 0
}

/-! ### Uncolor and color helpers on `bipView` (`bipViewUncolor`, `bipViewColor`) -/

wram_def bipViewUncolor (fWriteSlot fPushFreed : ℕ) (vh, e, u, v, oldC) {
  Δ := mem[vh + 2]
  ovPhiBase := mem[vh + 8]
  modEdgesBase := mem[vh + 9]
  ovIncBase := mem[vh + 10]
  modIncBase := mem[vh + 11]
  r := fWriteSlot(ovPhiBase, modEdgesBase, vh + 4, e, 1)
  r := fWriteSlot(ovIncBase, modIncBase, vh + 5, u * Δ + (oldC - 1), 1)
  r := fWriteSlot(ovIncBase, modIncBase, vh + 5, v * Δ + (oldC - 1), 1)
  r := fPushFreed(vh, u, oldC)
  r := fPushFreed(vh, v, oldC)
  return 0
}

wram_def bipViewColor (fWriteSlot : ℕ) (vh, e, u, v, newC) {
  Δ := mem[vh + 2]
  ovPhiBase := mem[vh + 8]
  modEdgesBase := mem[vh + 9]
  ovIncBase := mem[vh + 10]
  modIncBase := mem[vh + 11]
  r := fWriteSlot(ovPhiBase, modEdgesBase, vh + 4, e, newC + 1)
  r := fWriteSlot(ovIncBase, modIncBase, vh + 5, u * Δ + (newC - 1), e + 2)
  r := fWriteSlot(ovIncBase, modIncBase, vh + 5, v * Δ + (newC - 1), e + 2)
  return 0
}

/-- Specification of `bipViewPushFreed`: pushes one freed color `c` onto vertex `u`'s freed list
(updating `freedHead, freedCol, freedNext, freedVert, freedUsed`) in `O(1)` time. -/
def bipViewPushFreedSpec :
    Spec (BipViewCfg × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (vcfg, k, fh, fc, fn, fv, u, c) args => ⨆ (vh : ℕ),
    ⌜args = [vh, u, c] ∧ u < vcfg.n ∧ k < 2 * vcfg.cap ∧
      fh.length = vcfg.n ∧ fc.length = 2 * vcfg.cap ∧
      fn.length = 2 * vcfg.cap ∧ fv.length = 2 * vcfg.cap⌝ *
    (vh + 7 ↦ k) * (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
    (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
    Assn.list vcfg.freedHeadBase fh * Assn.list vcfg.freedColBase fc *
    Assn.list vcfg.freedNextBase fn * Assn.list vcfg.freedVertBase fv
  post := fun (vcfg, k, fh, fc, fn, fv, u, c) args v => ⨆ (vh : ℕ),
    ⌜args = [vh, u, c] ∧ v = 0⌝ *
    (vh + 7 ↦ k + 1) * (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
    (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
    Assn.list vcfg.freedHeadBase (fh.set u (k + 1)) * Assn.list vcfg.freedColBase (fc.set k c) *
    Assn.list vcfg.freedNextBase (fn.set k (fh.getD u 0)) * Assn.list vcfg.freedVertBase (fv.set k u)

theorem bipViewPushFreed_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewPushFreed) :
    Meets w p f (bipViewPushFreedSpec.withCost fun _ _ => 80) := by
  sep_enter ⟨vcfg, k, fh, fc, fn, fv, u, c⟩ with hu hk hfhL hfcL hfnL hfvL
  sep_words
  apply SE.words; intro _ hW
  have hfc_lt_w : fc.length < 2 ^ w := by
    have hwf0 := view_wordFact_list_mul_lt (w := w) (a := vcfg.freedHeadBase) (b := vcfg.freedColBase)
      (l₁ := fh) (l₂ := fc) (by omega) (by omega)
    have hwf1 := WordFact.mul_right (WordFact.mul_right hwf0 (Assn.list vcfg.freedNextBase fn))
      (Assn.list vcfg.freedVertBase fv)
    have hwf2 := WordFact.mul_left hwf1
      ((vh + 7 ↦ k) * (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
        (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase))
    exact hW _ (by simpa [List.prod_cons, mul_one, mul_assoc] using hwf2)
  have hk1_w : k + 1 < 2 ^ w := by omega
  sep_run

theorem bipViewPushFreed_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipViewPushFreed) :
    MeetsO w p f bipViewPushFreedSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipViewPushFreed_meets hp) ⟨80, fun _ => by simp⟩

/-- Helper lemma: updating `ovInc` at `(u, oldC)` and `(v, oldC)` to `1` preserves `ovInc_spec`
after uncoloring edge `e` (`G.ends e = s(u, v)`, `χ_view e = some oldC`). -/
private theorem ovInc_spec_after_uncolor {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)} {χ_base χ_view : Fin vcfg.m → Option ℕ}
    {ovInc : List ℕ} (huniv : G.edges = Finset.univ) (hΔ : 1 ≤ vcfg.Δ)
    (hpart : G.IsPartialColoring vcfg.Δ χ_view) (hL : ovInc.length = vcfg.n * vcfg.Δ)
    (hspec : ∀ (w : Fin vcfg.n) (c : ℕ), c ∈ Finset.Icc 1 vcfg.Δ →
      (ovInc.getD (w.1 * vcfg.Δ + (c - 1)) 0 = 0 →
        ∀ val, EdgeOfColorSpec G χ_base w c val → EdgeOfColorSpec G χ_view w c val) ∧
      (0 < ovInc.getD (w.1 * vcfg.Δ + (c - 1)) 0 →
        EdgeOfColorSpec G χ_view w c (ovInc.getD (w.1 * vcfg.Δ + (c - 1)) 0 - 1)))
    {e : Fin vcfg.m} {u v : Fin vcfg.n} {oldC : ℕ}
    (hends : G.ends e = s(u, v)) (holdC : oldC ∈ Finset.Icc 1 vcfg.Δ) (hxe : χ_view e = some oldC) :
    let ovInc' := (ovInc.set (u.1 * vcfg.Δ + (oldC - 1)) 1).set (v.1 * vcfg.Δ + (oldC - 1)) 1
    ∀ (w : Fin vcfg.n) (c : ℕ), c ∈ Finset.Icc 1 vcfg.Δ →
      (ovInc'.getD (w.1 * vcfg.Δ + (c - 1)) 0 = 0 →
        ∀ val, EdgeOfColorSpec G χ_base w c val → EdgeOfColorSpec G (Function.update χ_view e none) w c val) ∧
      (0 < ovInc'.getD (w.1 * vcfg.Δ + (c - 1)) 0 →
        EdgeOfColorSpec G (Function.update χ_view e none) w c (ovInc'.getD (w.1 * vcfg.Δ + (c - 1)) 0 - 1)) := by
  intro ovInc' w c hc
  have hc1 := (Finset.mem_Icc.mp hc).1; have hc2 := (Finset.mem_Icc.mp hc).2
  have ho1 := (Finset.mem_Icc.mp holdC).1; have ho2 := (Finset.mem_Icc.mp holdC).2
  have hslot_inj : ∀ a b : ℕ, (a * vcfg.Δ + (c - 1) = b * vcfg.Δ + (oldC - 1) ↔ a = b ∧ c = oldC) := fun a b => by
    constructor
    · intro h
      have hdiv : (vcfg.Δ * a + (c - 1)) / vcfg.Δ = (vcfg.Δ * b + (oldC - 1)) / vcfg.Δ := by
        rw [Nat.mul_comm vcfg.Δ a, Nat.mul_comm vcfg.Δ b, h]
      have hmod : (vcfg.Δ * a + (c - 1)) % vcfg.Δ = (vcfg.Δ * b + (oldC - 1)) % vcfg.Δ := by
        rw [Nat.mul_comm vcfg.Δ a, Nat.mul_comm vcfg.Δ b, h]
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  have hslotU : u.1 * vcfg.Δ + (oldC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (u.1 + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ u.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslotV : v.1 * vcfg.Δ + (oldC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (v.1 + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ v.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  dsimp only [ovInc']
  rw [puf_getD_set, List.length_set, hL, puf_getD_set, hL]
  by_cases hV : w.1 * vcfg.Δ + (c - 1) = v.1 * vcfg.Δ + (oldC - 1)
  · have ⟨hwv, hcc⟩ := (hslot_inj w.1 v.1).mp hV; subst c
    have hw_eq : w = v := Fin.ext hwv; subst hw_eq
    simp only [hslotV, and_self, ↓reduceIte, Nat.sub_self]
    refine ⟨fun h => by omega, fun _ => ⟨fun _ f hfw hfc => ?_, fun _ h => by omega⟩⟩
    have hfe : f ≠ e := fun h => by subst h; rw [Function.update_self] at hfc; simp at hfc
    rw [Function.update_of_ne hfe] at hfc
    exact hpart.2 f (by rw [huniv]; exact Finset.mem_univ _) e (by rw [huniv]; exact Finset.mem_univ _)
      hfe ⟨w, hfw, by rw [hends]; exact Sym2.mem_mk_right _ _⟩ oldC hfc hxe
  · simp only [hV, false_and, ↓reduceIte]
    by_cases hU : w.1 * vcfg.Δ + (c - 1) = u.1 * vcfg.Δ + (oldC - 1)
    · have ⟨hwu, hcc⟩ := (hslot_inj w.1 u.1).mp hU; subst c
      have hw_eq : w = u := Fin.ext hwu; subst hw_eq
      simp only [hslotU, and_self, ↓reduceIte, Nat.sub_self]
      refine ⟨fun h => by omega, fun _ => ⟨fun _ f hfw hfc => ?_, fun _ h => by omega⟩⟩
      have hfe : f ≠ e := fun h => by subst h; rw [Function.update_self] at hfc; simp at hfc
      rw [Function.update_of_ne hfe] at hfc
      exact hpart.2 f (by rw [huniv]; exact Finset.mem_univ _) e (by rw [huniv]; exact Finset.mem_univ _)
        hfe ⟨w, hfw, by rw [hends]; exact Sym2.mem_mk_left _ _⟩ oldC hfc hxe
    · simp only [hU, false_and, ↓reduceIte]
      have hnot_pair : ¬ (w ∈ G.ends e ∧ c = oldC) := by
        rintro ⟨hwe, rfl⟩
        rw [hends, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hU rfl
        · exact hV rfl
      have hbridge : ∀ val, EdgeOfColorSpec G χ_view w c val →
          EdgeOfColorSpec G (Function.update χ_view e none) w c val := fun val hs => by
        refine ⟨fun h0 f hfw hfc => ?_, fun g hg => ?_⟩
        · by_cases hfe : f = e
          · subst hfe; rw [Function.update_self] at hfc; simp at hfc
          · rw [Function.update_of_ne hfe] at hfc; exact hs.1 h0 f hfw hfc
        · obtain ⟨hg_lt, hgw, hgc⟩ := hs.2 g hg
          have hne_e : (⟨g, hg_lt⟩ : Fin vcfg.m) ≠ e := fun h => by
            subst h; rw [hxe] at hgc; exact hnot_pair ⟨hgw, Option.some.inj hgc.symm⟩
          exact ⟨hg_lt, hgw, by rwa [Function.update_of_ne hne_e]⟩
      exact ⟨fun h0 val hb => hbridge val ((hspec w c hc).1 h0 val hb),
             fun hpos => hbridge _ ((hspec w c hc).2 hpos)⟩

/-- Helper lemma: updating `ovInc` at `(u, newC)` and `(v, newC)` to `e + 2` preserves `ovInc_spec`
after coloring uncolored edge `e` (`G.ends e = s(u, v)`, `χ_view e = none`). -/
private theorem ovInc_spec_after_color {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)} {χ_base χ_view : Fin vcfg.m → Option ℕ}
    {ovInc : List ℕ} (hΔ : 1 ≤ vcfg.Δ) (hL : ovInc.length = vcfg.n * vcfg.Δ)
    (hspec : ∀ (w : Fin vcfg.n) (c : ℕ), c ∈ Finset.Icc 1 vcfg.Δ →
      (ovInc.getD (w.1 * vcfg.Δ + (c - 1)) 0 = 0 →
        ∀ val, EdgeOfColorSpec G χ_base w c val → EdgeOfColorSpec G χ_view w c val) ∧
      (0 < ovInc.getD (w.1 * vcfg.Δ + (c - 1)) 0 →
        EdgeOfColorSpec G χ_view w c (ovInc.getD (w.1 * vcfg.Δ + (c - 1)) 0 - 1)))
    {e : Fin vcfg.m} {u v : Fin vcfg.n} {newC : ℕ}
    (hends : G.ends e = s(u, v)) (hnewC : newC ∈ Finset.Icc 1 vcfg.Δ) (huncol : χ_view e = none) :
    let ovInc' := (ovInc.set (u.1 * vcfg.Δ + (newC - 1)) (e.1 + 2)).set (v.1 * vcfg.Δ + (newC - 1)) (e.1 + 2)
    ∀ (w : Fin vcfg.n) (c : ℕ), c ∈ Finset.Icc 1 vcfg.Δ →
      (ovInc'.getD (w.1 * vcfg.Δ + (c - 1)) 0 = 0 →
        ∀ val, EdgeOfColorSpec G χ_base w c val → EdgeOfColorSpec G (Function.update χ_view e (some newC)) w c val) ∧
      (0 < ovInc'.getD (w.1 * vcfg.Δ + (c - 1)) 0 →
        EdgeOfColorSpec G (Function.update χ_view e (some newC)) w c (ovInc'.getD (w.1 * vcfg.Δ + (c - 1)) 0 - 1)) := by
  intro ovInc' w c hc
  have hc1 := (Finset.mem_Icc.mp hc).1; have hc2 := (Finset.mem_Icc.mp hc).2
  have hn1 := (Finset.mem_Icc.mp hnewC).1; have hn2 := (Finset.mem_Icc.mp hnewC).2
  have hslot_inj : ∀ a b : ℕ, (a * vcfg.Δ + (c - 1) = b * vcfg.Δ + (newC - 1) ↔ a = b ∧ c = newC) := fun a b => by
    constructor
    · intro h
      have hdiv : (vcfg.Δ * a + (c - 1)) / vcfg.Δ = (vcfg.Δ * b + (newC - 1)) / vcfg.Δ := by
        rw [Nat.mul_comm vcfg.Δ a, Nat.mul_comm vcfg.Δ b, h]
      have hmod : (vcfg.Δ * a + (c - 1)) % vcfg.Δ = (vcfg.Δ * b + (newC - 1)) % vcfg.Δ := by
        rw [Nat.mul_comm vcfg.Δ a, Nat.mul_comm vcfg.Δ b, h]
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  have hslotU : u.1 * vcfg.Δ + (newC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (u.1 + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ u.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslotV : v.1 * vcfg.Δ + (newC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (v.1 + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ v.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  dsimp only [ovInc']
  rw [puf_getD_set, List.length_set, hL, puf_getD_set, hL]
  by_cases hV : w.1 * vcfg.Δ + (c - 1) = v.1 * vcfg.Δ + (newC - 1)
  · have ⟨hwv, hcc⟩ := (hslot_inj w.1 v.1).mp hV; subst c
    have hw_eq : w = v := Fin.ext hwv; subst hw_eq
    simp only [hslotV, and_self, ↓reduceIte]
    refine ⟨fun h => by omega, fun _ => ⟨fun h => by omega, fun g hg => ?_⟩⟩
    have hge : g = e.1 := by omega
    subst hge
    exact ⟨e.2, by rw [hends]; exact Sym2.mem_mk_right _ _, by rw [Fin.eta, Function.update_self]⟩
  · simp only [hV, false_and, ↓reduceIte]
    by_cases hU : w.1 * vcfg.Δ + (c - 1) = u.1 * vcfg.Δ + (newC - 1)
    · have ⟨hwu, hcc⟩ := (hslot_inj w.1 u.1).mp hU; subst c
      have hw_eq : w = u := Fin.ext hwu; subst hw_eq
      simp only [hslotU, and_self, ↓reduceIte]
      refine ⟨fun h => by omega, fun _ => ⟨fun h => by omega, fun g hg => ?_⟩⟩
      have hge : g = e.1 := by omega
      subst hge
      exact ⟨e.2, by rw [hends]; exact Sym2.mem_mk_left _ _, by rw [Fin.eta, Function.update_self]⟩
    · simp only [hU, false_and, ↓reduceIte]
      have hnot_pair : ¬ (w ∈ G.ends e ∧ c = newC) := by
        rintro ⟨hwe, rfl⟩
        rw [hends, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hU rfl
        · exact hV rfl
      have hbridge : ∀ val, EdgeOfColorSpec G χ_view w c val →
          EdgeOfColorSpec G (Function.update χ_view e (some newC)) w c val := fun val hs => by
        refine ⟨fun h0 f hfw hfc => ?_, fun g hg => ?_⟩
        · by_cases hfe : f = e
          · subst hfe; rw [Function.update_self] at hfc; exact hnot_pair ⟨hfw, Option.some.inj hfc.symm⟩
          · rw [Function.update_of_ne hfe] at hfc; exact hs.1 h0 f hfw hfc
        · obtain ⟨hg_lt, hgw, hgc⟩ := hs.2 g hg
          have hne_e : (⟨g, hg_lt⟩ : Fin vcfg.m) ≠ e := fun h => by subst h; rw [huncol] at hgc; simp at hgc
          exact ⟨hg_lt, hgw, by rwa [Function.update_of_ne hne_e]⟩
      exact ⟨fun h0 val hb => hbridge val ((hspec w c hc).1 h0 val hb),
             fun hpos => hbridge _ ((hspec w c hc).2 hpos)⟩

/-- Specification of `bipViewUncolor`: uncolors edge `e` (having `χ_view e = some oldC`,
`G.ends e = s(u, v)`) in `O(1)` amortized time, advancing `numSets → numSets + 1`. -/
def bipViewUncolorSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args =>
    ⨆ (vh : ℕ) (e : ℕ) (u : ℕ) (v : ℕ) (oldC : ℕ),
      ⌜args = [vh, e, u, v, oldC] ∧ G.edges = Finset.univ ∧ numSets < vcfg.cap ∧
        oldC ∈ Finset.Icc 1 vcfg.Δ ∧
        (∀ w : Fin vcfg.n, 0 < G.deg w → (missL0 w.1).Nodup) ∧
        ∃ (he : e < vcfg.m) (hu : u < vcfg.n) (hv : v < vcfg.n),
          G.ends ⟨e, he⟩ = s(⟨u, hu⟩, ⟨v, hv⟩) ∧ χ_view ⟨e, he⟩ = some oldC⌝ *
      bipView vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args ret =>
    ⨆ (vh : ℕ) (e : ℕ) (u : ℕ) (v : ℕ) (oldC : ℕ) (χ_view' : Fin vcfg.m → Option ℕ),
      ⌜args = [vh, e, u, v, oldC] ∧ ret = 0 ∧
        ∀ he : e < vcfg.m, χ_view' = Function.update χ_view ⟨e, he⟩ none⌝ *
      bipView vh vcfg G χ_base χ_view' missL0 (numSets + 1)

private theorem bipViewInv_uncolor {vcfg : BipViewCfg} {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    {A : BipViewArrays} (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A)
    (huniv : G.edges = Finset.univ) (hcap : numSets < vcfg.cap)
    (hnd : ∀ w : Fin vcfg.n, 0 < G.deg w → (missL0 w.1).Nodup)
    {e u v oldC : ℕ} (he : e < vcfg.m) (hu : u < vcfg.n) (hv : v < vcfg.n)
    (hends : G.ends ⟨e, he⟩ = s(⟨u, hu⟩, ⟨v, hv⟩))
    (holdC : oldC ∈ Finset.Icc 1 vcfg.Δ) (hxe : χ_view ⟨e, he⟩ = some oldC)
    {cnt' cnt'_2 : ℕ} {log' log'_2 : List ℕ}
    (hcnt' : cnt' ≤ A.numModEdges + 1)
    (hlogPhi' : LoggedOverlayInv vcfg.m vcfg.cap cnt' (A.ovPhi.set e 1) log')
    (hcnt'_2 : cnt'_2 ≤ A.numModInc + 2)
    (hlogInc' : LoggedOverlayInv (vcfg.n * vcfg.Δ) (4 * vcfg.cap) cnt'_2
      ((A.ovInc.set (u * vcfg.Δ + (oldC - 1)) 1).set (v * vcfg.Δ + (oldC - 1)) 1) log'_2) :
    let χ' := Function.update χ_view ⟨e, he⟩ none
    let fh1 := A.freedHead.set u (A.freedUsed + 1)
    let fc1 := A.freedCol.set A.freedUsed oldC
    let fn1 := A.freedNext.set A.freedUsed (A.freedHead.getD u 0)
    let fv1 := A.freedVert.set A.freedUsed u
    let A' : BipViewArrays :=
      { numModEdges := cnt'
        numModInc := cnt'_2
        numModCur := A.numModCur
        freedUsed := A.freedUsed + 2
        ovPhi := A.ovPhi.set e 1
        modEdges := log'
        ovInc := (A.ovInc.set (u * vcfg.Δ + (oldC - 1)) 1).set (v * vcfg.Δ + (oldC - 1)) 1
        modInc := log'_2
        cursor := A.cursor
        modCur := A.modCur
        freedHead := fh1.set v (A.freedUsed + 2)
        freedCol := fc1.set (A.freedUsed + 1) oldC
        freedNext := fn1.set (A.freedUsed + 1) (fh1.getD v 0)
        freedVert := fv1.set (A.freedUsed + 1) v }
    BipViewInv vcfg G χ_base χ' missL0 (numSets + 1) A' ∧
    bipViewPot vcfg G χ' missL0 A' ≤
      bipViewPot vcfg G χ_view missL0 A + 2 * bipViewFreeCred + 2 * bipViewCurCred := by
  intro χ' fh1 fc1 fn1 fv1 A'
  have hfhL := hI.freedHead_len; have hfcL := hI.freedCol_len
  have hfnL := hI.freedNext_len; have hfvL := hI.freedVert_len
  have hroomFreed1 : A.freedUsed < 2 * vcfg.cap := by have := hI.freedUsed_le; omega
  have hroomFreed2 : A.freedUsed + 1 < 2 * vcfg.cap := by have := hI.freedUsed_le; omega
  have huv_ne : u ≠ v := fun heq =>
    G.ne_of_ends_eq (by rw [huniv]; exact Finset.mem_univ _) hends (Fin.ext heq)
  have hfh1_le : ∀ w < vcfg.n, fh1.getD w 0 ≤ A.freedUsed + 1 := fun w hw => by
    dsimp only [fh1]; rw [puf_getD_set, hfhL]; split_ifs
    · exact le_rfl
    · have := hI.freedHead_le w hw; omega
  have hphiFree_eq : phiFree vcfg.n A'.freedHead A'.freedCol A'.freedNext =
      phiFree vcfg.n A.freedHead A.freedCol A.freedNext + 2 := by
    have hfh1L : fh1.length = vcfg.n := by simp [fh1, hfhL]
    have hfc1L : fc1.length = 2 * vcfg.cap := by simp [fc1, hfcL]
    have hfn1L : fn1.length = 2 * vcfg.cap := by simp [fn1, hfnL]
    dsimp only [A']
    rw [phiFree_push hfh1L (by omega) (by omega) hfh1_le ⟨v, hv⟩]
    dsimp only [fh1, fc1, fn1]
    rw [phiFree_push hfhL (by omega) (by omega) hI.freedHead_le ⟨u, hu⟩]
  have hphiCur_le : phiCur G vcfg.Δ χ' missL0 A.cursor ≤ phiCur G vcfg.Δ χ_view missL0 A.cursor + 2 :=
    phiCur_update_le hnd ⟨e, he⟩ none
  have hpot_le : bipViewPot vcfg G χ' missL0 A' ≤
      bipViewPot vcfg G χ_view missL0 A + 2 * bipViewFreeCred + 2 * bipViewCurCred := by
    unfold bipViewPot; dsimp only [A']; rw [hphiFree_eq]; wr_nlinarith
  have hchain_u : freedChain A'.freedCol A'.freedNext (A'.freedHead.getD u 0) =
      oldC :: freedChain A.freedCol A.freedNext (A.freedHead.getD u 0) := by
    have hhd : A'.freedHead.getD u 0 = A.freedUsed + 1 := by
      dsimp only [A', fh1]; rw [puf_getD_set, List.length_set, hfhL, puf_getD_set, hfhL]
      simp only [show ¬(u = v ∧ v < vcfg.n) by omega, ↓reduceIte, hu, and_self]
    rw [hhd, freedChain_set_ge (k := A.freedUsed + 1) le_rfl]
    have hnxt : fn1.getD A.freedUsed 0 = A.freedHead.getD u 0 := by
      dsimp only [fn1]; rw [puf_getD_set, hfnL]; simp [hroomFreed1]
    have hcol : fc1.getD A.freedUsed 0 = oldC := by
      dsimp only [fc1]; rw [puf_getD_set, hfcL]; simp [hroomFreed1]
    rw [freedChain_succ (by rw [hnxt]; exact hI.freedHead_le u hu), hcol, hnxt,
      freedChain_set_ge (hI.freedHead_le u hu)]
  have hchain_v : freedChain A'.freedCol A'.freedNext (A'.freedHead.getD v 0) =
      oldC :: freedChain A.freedCol A.freedNext (A.freedHead.getD v 0) := by
    have hhd : A'.freedHead.getD v 0 = A.freedUsed + 2 := by
      dsimp only [A', fh1]; rw [puf_getD_set, List.length_set, hfhL]; simp [hv]
    have hfh1_v : fh1.getD v 0 = A.freedHead.getD v 0 := by
      dsimp only [fh1]; rw [puf_getD_set, hfhL]; simp [Ne.symm huv_ne]
    have hnxt : A'.freedNext.getD (A.freedUsed + 1) 0 = A.freedHead.getD v 0 := by
      dsimp only [A']; rw [puf_getD_set, List.length_set, hfnL, hfh1_v]; simp [hroomFreed2]
    have hcol : A'.freedCol.getD (A.freedUsed + 1) 0 = oldC := by
      dsimp only [A']; rw [puf_getD_set, List.length_set, hfcL]; simp [hroomFreed2]
    rw [hhd, freedChain_succ (by rw [hnxt]; have := hI.freedHead_le v hv; omega), hcol, hnxt]
    rw [freedChain_set_ge (k := A.freedUsed + 1) (by have := hI.freedHead_le v hv; omega)]
    rw [freedChain_set_ge (k := A.freedUsed) (hI.freedHead_le v hv)]
  have hchain_other : ∀ w < vcfg.n, w ≠ u → w ≠ v →
      freedChain A'.freedCol A'.freedNext (A'.freedHead.getD w 0) =
        freedChain A.freedCol A.freedNext (A.freedHead.getD w 0) := fun w hw hwu hwv => by
    have hhd : A'.freedHead.getD w 0 = A.freedHead.getD w 0 := by
      dsimp only [A', fh1]; rw [puf_getD_set, List.length_set, hfhL, puf_getD_set, hfhL]
      simp [hwv, hwu]
    rw [hhd, freedChain_set_ge (k := A.freedUsed + 1) (by have := hI.freedHead_le w hw; omega)]
    rw [freedChain_set_ge (k := A.freedUsed) (hI.freedHead_le w hw)]
  refine ⟨{
    delta_pos := hI.delta_pos
    ovPhiBase_ge := hI.ovPhiBase_ge
    ovIncBase_ge := hI.ovIncBase_ge
    numSets_le := by omega
    isPartial_view := isPartial_update_none hI.isPartial_view ⟨e, he⟩
    ovPhi_len := hlogPhi'.arr_len
    modEdges_len := hlogPhi'.log_len
    numModEdges_le := by dsimp only [A']; have := hI.numModEdges_le; omega
    ovPhi_eq := fun f => by
      dsimp only [A', χ']
      rw [puf_getD_set, hI.ovPhi_len]
      by_cases hfe : f.1 = e
      · have hf : f = ⟨e, he⟩ := Fin.ext hfe; subst hf
        simp [he, Function.update_self]
      · have hf : f ≠ ⟨e, he⟩ := fun h => hfe (congrArg Fin.val h)
        simp only [hfe, false_and, ↓reduceIte, Function.update_of_ne hf]
        exact hI.ovPhi_eq f
    modEdges_nodup := hlogPhi'.nodup
    modEdges_active := hlogPhi'.active
    modEdges_complete := hlogPhi'.complete
    modEdges_tail_zero := hlogPhi'.tail_zero
    ovInc_len := hlogInc'.arr_len
    modInc_len := hlogInc'.log_len
    numModInc_le := by dsimp only [A']; have := hI.numModInc_le; omega
    ovInc_spec := ovInc_spec_after_uncolor huniv hI.delta_pos hI.isPartial_view hI.ovInc_len
      hI.ovInc_spec hends holdC hxe
    modInc_nodup := hlogInc'.nodup
    modInc_active := hlogInc'.active
    modInc_complete := hlogInc'.complete
    modInc_tail_zero := hlogInc'.tail_zero
    cursor_len := hI.cursor_len
    modCur_len := hI.modCur_len
    numModCur_pot_le := by dsimp only [A']; have := hI.numModCur_pot_le; omega
    cursor_le := hI.cursor_le
    modCur_nodup := hI.modCur_nodup
    modCur_active := hI.modCur_active
    modCur_complete := hI.modCur_complete
    modCur_tail_zero := hI.modCur_tail_zero
    freedHead_len := by simp [A', fh1, hfhL]
    freedCol_len := by simp [A', fc1, hfcL]
    freedNext_len := by simp [A', fn1, hfnL]
    freedVert_len := by simp [A', fv1, hfvL]
    freedUsed_le := by dsimp only [A']; have := hI.freedUsed_le; omega
    freedHead_le := fun w hw => by
      dsimp only [A']; rw [puf_getD_set, List.length_set, hfhL]
      split_ifs
      · exact le_rfl
      · have := hfh1_le w hw; omega
    freedNode_spec := fun nd hnd => by
      dsimp only [A'] at hnd ⊢
      dsimp only [fc1, fn1, fv1]
      by_cases h1 : nd = A.freedUsed + 1
      · subst h1
        simp only [puf_getD_set, List.length_set, hfnL, hfcL, hfvL, hroomFreed2, and_self, ↓reduceIte]
        exact ⟨hfh1_le v hv, holdC, hv⟩
      · by_cases h0 : nd = A.freedUsed
        · subst h0
          simp only [puf_getD_set, List.length_set, hfnL, hfcL, hfvL, h1, false_and, ↓reduceIte,
            hroomFreed1, and_self]
          exact ⟨hI.freedHead_le u hu, holdC, hu⟩
        · simp only [puf_getD_set, List.length_set, hfnL, hfcL, hfvL, h1, h0, false_and, ↓reduceIte]
          exact hI.freedNode_spec nd (by omega)
    freedHead_in_vert := fun w hw hpos => by
      dsimp only [A'] at hpos ⊢
      by_cases hwv : w = v
      · subst hwv
        refine ⟨A.freedUsed + 1, by omega, ?_⟩
        rw [puf_getD_set, List.length_set, hfvL]; simp [hroomFreed2]
      · by_cases hwu : w = u
        · subst hwu
          refine ⟨A.freedUsed, by omega, ?_⟩
          dsimp only [fv1]; rw [puf_getD_set, List.length_set, hfvL, puf_getD_set, hfvL]
          simp [hroomFreed1]
        · have hpos0 : 0 < A.freedHead.getD w 0 := by
            dsimp only [fh1] at hpos
            rw [puf_getD_set, List.length_set, hfhL, puf_getD_set, hfhL] at hpos
            simpa [hwv, hwu] using hpos
          obtain ⟨nd, hnd, hndv⟩ := hI.freedHead_in_vert w hw hpos0
          refine ⟨nd, by omega, ?_⟩
          dsimp only [fv1]; rw [puf_getD_set, List.length_set, hfvL, puf_getD_set, hfvL]
          simp only [show nd ≠ A.freedUsed + 1 by omega, show nd ≠ A.freedUsed by omega,
            false_and, ↓reduceIte, hndv]
    freed_tail_zero := fun nd hnd1 hnd2 => by
      dsimp only [A'] at hnd1 ⊢
      dsimp only [fc1, fn1, fv1]
      simp only [puf_getD_set, List.length_set, hfcL, hfnL, hfvL,
        show nd ≠ A.freedUsed + 1 by omega, show nd ≠ A.freedUsed by omega, false_and, ↓reduceIte]
      exact hI.freed_tail_zero nd (by omega) hnd2
    freed_complete := fun w c hc_view hc_deg hc_notbase => by
      by_cases hwu : w.1 = u
      · rw [hwu, hchain_u, List.mem_cons]
        have hwe : w ∈ G.ends ⟨e, he⟩ := by rw [hends]; convert Sym2.mem_mk_left _ _ using 1; exact Fin.ext hwu
        rw [miss_update_none_of_mem hI.isPartial_view huniv holdC hxe hwe, Finset.mem_insert] at hc_view
        rcases hc_view with rfl | hc_old
        · exact Or.inl rfl
        · exact Or.inr (by rw [← hwu]; exact hI.freed_complete w c hc_old hc_deg hc_notbase)
      · by_cases hwv : w.1 = v
        · rw [hwv, hchain_v, List.mem_cons]
          have hwe : w ∈ G.ends ⟨e, he⟩ := by rw [hends]; convert Sym2.mem_mk_right _ _ using 1; exact Fin.ext hwv
          rw [miss_update_none_of_mem hI.isPartial_view huniv holdC hxe hwe, Finset.mem_insert] at hc_view
          rcases hc_view with rfl | hc_old
          · exact Or.inl rfl
          · exact Or.inr (by rw [← hwv]; exact hI.freed_complete w c hc_old hc_deg hc_notbase)
        · rw [hchain_other w.1 w.2 hwu hwv]
          have hnot : w ∉ G.ends ⟨e, he⟩ := by
            rw [hends, Sym2.mem_iff]; rintro (h | h)
            · exact hwu (congrArg Fin.val h)
            · exact hwv (congrArg Fin.val h)
          rw [miss_update_of_not_mem hnot none] at hc_view
          exact hI.freed_complete w c hc_view hc_deg hc_notbase
    cursor_complete := fun w hdeg i hi hc_view => by
      dsimp only [A'] at hi
      by_cases hwu : w.1 = u
      · rw [hwu, hchain_u, List.mem_cons]
        have hwe : w ∈ G.ends ⟨e, he⟩ := by rw [hends]; convert Sym2.mem_mk_left _ _ using 1; exact Fin.ext hwu
        rw [miss_update_none_of_mem hI.isPartial_view huniv holdC hxe hwe, Finset.mem_insert] at hc_view
        rcases hc_view with hc_eq | hc_old
        · rw [← hwu]; exact Or.inl hc_eq
        · exact Or.inr (by rw [← hwu]; exact hI.cursor_complete w hdeg i hi hc_old)
      · by_cases hwv : w.1 = v
        · rw [hwv, hchain_v, List.mem_cons]
          have hwe : w ∈ G.ends ⟨e, he⟩ := by rw [hends]; convert Sym2.mem_mk_right _ _ using 1; exact Fin.ext hwv
          rw [miss_update_none_of_mem hI.isPartial_view huniv holdC hxe hwe, Finset.mem_insert] at hc_view
          rcases hc_view with hc_eq | hc_old
          · rw [← hwv]; exact Or.inl hc_eq
          · exact Or.inr (by rw [← hwv]; exact hI.cursor_complete w hdeg i hi hc_old)
        · rw [hchain_other w.1 w.2 hwu hwv]
          have hnot : w ∉ G.ends ⟨e, he⟩ := by
            rw [hends, Sym2.mem_iff]; rintro (h | h)
            · exact hwu (congrArg Fin.val h)
            · exact hwv (congrArg Fin.val h)
          rw [miss_update_of_not_mem hnot none] at hc_view
          exact hI.cursor_complete w hdeg i hi hc_view
  }, hpot_le⟩

theorem bipViewUncolor_meets {w : ℕ} {p : Program} {f fWriteSlot fPushFreed : ℕ}
    {FWrite FPush : ℕ}
    (hp : p.procs[f]? = some (bipViewUncolor fWriteSlot fPushFreed))
    (hWrite : Meets w p fWriteSlot (bipViewWriteSlotSpec.withCost fun _ _ => FWrite))
    (hPush : Meets w p fPushFreed (bipViewPushFreedSpec.withCost fun _ _ => FPush)) :
    Meets w p f (bipViewUncolorSpec.withCost fun _ _ =>
      3 * FWrite + 2 * FPush + 2 * bipViewFreeCred + 2 * bipViewCurCred + 120) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ with huniv hcap holdC hnd hpre
  obtain ⟨he, hu, hv, hends, hxe⟩ := hpre
  sep_apply bipView_eq vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have h1_lt_w : 1 < 2 ^ w := by wr_omega
  have ho1 := (Finset.mem_Icc.mp holdC).1; have ho2 := (Finset.mem_Icc.mp holdC).2
  have hslotU : u * vcfg.Δ + (oldC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (u + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ hu
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslotV : v * vcfg.Δ + (oldC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (v + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ hv
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hinc_w : vcfg.n * vcfg.Δ ≤ 2 ^ w := by
    have hpos : 0 < vcfg.n * vcfg.Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hslotU
    have hne : A.ovInc ≠ [] := List.ne_nil_of_length_pos (by have := h.ovInc_len; omega)
    have := ‹A.ovInc ≠ [] → vcfg.ovIncBase + A.ovInc.length ≤ 2 ^ w› hne
    rw [h.ovInc_len] at this; wr_omega
  have hLogPhi : LoggedOverlayInv vcfg.m vcfg.cap A.numModEdges A.ovPhi A.modEdges :=
    ⟨by have := h.numModEdges_le; omega, h.ovPhi_len, h.modEdges_len,
     h.modEdges_nodup, h.modEdges_active, h.modEdges_complete, h.modEdges_tail_zero⟩
  have hLogInc : LoggedOverlayInv (vcfg.n * vcfg.Δ) (4 * vcfg.cap) A.numModInc A.ovInc A.modInc :=
    ⟨by have := h.numModInc_le; omega, h.ovInc_len, h.modInc_len,
     h.modInc_nodup, h.modInc_active, h.modInc_complete, h.modInc_tail_zero⟩
  have hroomPhi : A.ovPhi.getD e 0 = 0 → A.numModEdges < vcfg.cap := fun _ => by
    have := h.numModEdges_le; omega
  have hroomInc1 : A.ovInc.getD (u * vcfg.Δ + (oldC - 1)) 0 = 0 → A.numModInc < 4 * vcfg.cap := fun _ => by
    have := h.numModInc_le; omega
  have hroomFreed1 : A.freedUsed < 2 * vcfg.cap := by have := h.freedUsed_le; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step
  have hroomInc2 : (A.ovInc.set (u * vcfg.Δ + (oldC - 1)) 1).getD (v * vcfg.Δ + (oldC - 1)) 0 = 0 →
      cnt'_1 < 4 * vcfg.cap := fun _ => by have := h.numModInc_le; omega
  sep_step
  have hfhL := h.freedHead_len; have hfcL := h.freedCol_len
  have hfnL := h.freedNext_len; have hfvL := h.freedVert_len
  sep_step
  have hroomFreed2 : A.freedUsed + 1 < 2 * vcfg.cap := by have := h.freedUsed_le; omega
  sep_step
  obtain ⟨hI', hpot_le⟩ := bipViewInv_uncolor h huniv hcap hnd he hu hv hends holdC hxe
    h_2 h_3 (by omega) h_7
  sep_run
  sep_apply bipView_intro_nocred hI'
  sep_entail

theorem bipViewUncolor_meetsO {w : ℕ} {p : Program} {f fWriteSlot fPushFreed : ℕ}
    (hp : p.procs[f]? = some (bipViewUncolor fWriteSlot fPushFreed))
    (hWrite : MeetsO w p fWriteSlot bipViewWriteSlotSpec fun _ _ => 1)
    (hPush : MeetsO w p fPushFreed bipViewPushFreedSpec fun _ _ => 1) :
    MeetsO w p f bipViewUncolorSpec fun _ _ => 1 := by
  obtain ⟨K1, hK1⟩ := hWrite
  obtain ⟨K2, hK2⟩ := hPush
  exact MeetsO.of_meets
    (bipViewUncolor_meets (FWrite := K1 * 1) (FPush := K2 * 1) hp hK1 hK2)
    ⟨3 * K1 + 2 * K2 + 2 * bipViewFreeCred + 2 * bipViewCurCred + 120,
      fun _ => by dsimp only; wr_omega⟩

/-- Specification of `bipViewColor`: colors an uncolored edge `e` (`G.ends e = s(u, v)`,
`χ_view e = none`) with `newC ∈ G.miss vcfg.Δ χ_view u ∩ G.miss vcfg.Δ χ_view v` in `O(1)`
amortized time, advancing `numSets → numSets + 1`. -/
def bipViewColorSpec :
    Spec (Σ vcfg : BipViewCfg, EdgeGraph (Fin vcfg.n) (Fin vcfg.m) ×
      (Fin vcfg.m → Option ℕ) × (Fin vcfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args =>
    ⨆ (vh : ℕ) (e : ℕ) (u : ℕ) (v : ℕ) (newC : ℕ),
      ⌜args = [vh, e, u, v, newC] ∧ G.edges = Finset.univ ∧ numSets < vcfg.cap ∧
        newC ∈ Finset.Icc 1 vcfg.Δ ∧
        (∀ w : Fin vcfg.n, 0 < G.deg w → (missL0 w.1).Nodup) ∧
        ∃ (he : e < vcfg.m) (hu : u < vcfg.n) (hv : v < vcfg.n),
          G.ends ⟨e, he⟩ = s(⟨u, hu⟩, ⟨v, hv⟩) ∧ χ_view ⟨e, he⟩ = none ∧
          newC ∈ G.miss vcfg.Δ χ_view ⟨u, hu⟩ ∧ newC ∈ G.miss vcfg.Δ χ_view ⟨v, hv⟩⌝ *
      bipView vh vcfg G χ_base χ_view missL0 numSets
  post := fun ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ args ret =>
    ⨆ (vh : ℕ) (e : ℕ) (u : ℕ) (v : ℕ) (newC : ℕ) (χ_view' : Fin vcfg.m → Option ℕ),
      ⌜args = [vh, e, u, v, newC] ∧ ret = 0 ∧
        ∀ he : e < vcfg.m, χ_view' = Function.update χ_view ⟨e, he⟩ (some newC)⌝ *
      bipView vh vcfg G χ_base χ_view' missL0 (numSets + 1)

private theorem bipViewInv_color {vcfg : BipViewCfg} {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    {A : BipViewArrays} (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A)
    (huniv : G.edges = Finset.univ) (hcap : numSets < vcfg.cap)
    (hnd : ∀ w : Fin vcfg.n, 0 < G.deg w → (missL0 w.1).Nodup)
    {e u v newC : ℕ} (he : e < vcfg.m) (hu : u < vcfg.n) (hv : v < vcfg.n)
    (hends : G.ends ⟨e, he⟩ = s(⟨u, hu⟩, ⟨v, hv⟩))
    (hnewC : newC ∈ Finset.Icc 1 vcfg.Δ) (huncol : χ_view ⟨e, he⟩ = none)
    (hmissU : newC ∈ G.miss vcfg.Δ χ_view ⟨u, hu⟩) (hmissV : newC ∈ G.miss vcfg.Δ χ_view ⟨v, hv⟩)
    {cnt' cnt'_2 : ℕ} {log' log'_2 : List ℕ}
    (hcnt' : cnt' ≤ A.numModEdges + 1)
    (hlogPhi' : LoggedOverlayInv vcfg.m vcfg.cap cnt' (A.ovPhi.set e (newC + 1)) log')
    (hcnt'_2 : cnt'_2 ≤ A.numModInc + 2)
    (hlogInc' : LoggedOverlayInv (vcfg.n * vcfg.Δ) (4 * vcfg.cap) cnt'_2
      ((A.ovInc.set (u * vcfg.Δ + (newC - 1)) (e + 2)).set (v * vcfg.Δ + (newC - 1)) (e + 2)) log'_2) :
    let χ' := Function.update χ_view ⟨e, he⟩ (some newC)
    let A' : BipViewArrays :=
      { A with
        numModEdges := cnt'
        numModInc := cnt'_2
        ovPhi := A.ovPhi.set e (newC + 1)
        modEdges := log'
        ovInc := (A.ovInc.set (u * vcfg.Δ + (newC - 1)) (e + 2)).set (v * vcfg.Δ + (newC - 1)) (e + 2)
        modInc := log'_2 }
    BipViewInv vcfg G χ_base χ' missL0 (numSets + 1) A' ∧
    bipViewPot vcfg G χ' missL0 A' ≤
      bipViewPot vcfg G χ_view missL0 A + 2 * bipViewCurCred := by
  intro χ' A'
  have hphiCur_le : phiCur G vcfg.Δ χ' missL0 A.cursor ≤ phiCur G vcfg.Δ χ_view missL0 A.cursor + 2 :=
    phiCur_update_le hnd ⟨e, he⟩ (some newC)
  have hpot_le : bipViewPot vcfg G χ' missL0 A' ≤
      bipViewPot vcfg G χ_view missL0 A + 2 * bipViewCurCred := by
    unfold bipViewPot; dsimp only [A']; wr_nlinarith
  have hmiss_sub : ∀ (w : Fin vcfg.n) (c : ℕ), c ∈ G.miss vcfg.Δ χ' w → c ∈ G.miss vcfg.Δ χ_view w := by
    intro w c hc
    by_cases hw : w ∈ G.ends ⟨e, he⟩
    · rw [miss_update_some_of_mem huniv huncol hw] at hc
      exact Finset.mem_of_mem_erase hc
    · rwa [miss_update_of_not_mem hw (some newC)] at hc
  refine ⟨{
    delta_pos := hI.delta_pos
    ovPhiBase_ge := hI.ovPhiBase_ge
    ovIncBase_ge := hI.ovIncBase_ge
    numSets_le := by omega
    isPartial_view := hI.isPartial_view.update_some (by rw [huniv]; exact Finset.mem_univ _)
      hends hmissU hmissV
    ovPhi_len := hlogPhi'.arr_len
    modEdges_len := hlogPhi'.log_len
    numModEdges_le := by dsimp only [A']; have := hI.numModEdges_le; omega
    ovPhi_eq := fun f => by
      dsimp only [A', χ']
      rw [puf_getD_set, hI.ovPhi_len]
      by_cases hfe : f.1 = e
      · have hf : f = ⟨e, he⟩ := Fin.ext hfe; subst hf
        simp [he, Function.update_self]
      · have hf : f ≠ ⟨e, he⟩ := fun h => hfe (congrArg Fin.val h)
        simp only [hfe, false_and, ↓reduceIte, Function.update_of_ne hf]
        exact hI.ovPhi_eq f
    modEdges_nodup := hlogPhi'.nodup
    modEdges_active := hlogPhi'.active
    modEdges_complete := hlogPhi'.complete
    modEdges_tail_zero := hlogPhi'.tail_zero
    ovInc_len := hlogInc'.arr_len
    modInc_len := hlogInc'.log_len
    numModInc_le := by dsimp only [A']; have := hI.numModInc_le; omega
    ovInc_spec := ovInc_spec_after_color hI.delta_pos hI.ovInc_len hI.ovInc_spec hends hnewC huncol
    modInc_nodup := hlogInc'.nodup
    modInc_active := hlogInc'.active
    modInc_complete := hlogInc'.complete
    modInc_tail_zero := hlogInc'.tail_zero
    cursor_len := hI.cursor_len
    modCur_len := hI.modCur_len
    numModCur_pot_le := by dsimp only [A']; have := hI.numModCur_pot_le; omega
    cursor_le := hI.cursor_le
    modCur_nodup := hI.modCur_nodup
    modCur_active := hI.modCur_active
    modCur_complete := hI.modCur_complete
    modCur_tail_zero := hI.modCur_tail_zero
    freedHead_len := hI.freedHead_len
    freedCol_len := hI.freedCol_len
    freedNext_len := hI.freedNext_len
    freedVert_len := hI.freedVert_len
    freedUsed_le := by dsimp only [A']; have := hI.freedUsed_le; omega
    freedHead_le := hI.freedHead_le
    freedNode_spec := hI.freedNode_spec
    freedHead_in_vert := hI.freedHead_in_vert
    freed_tail_zero := hI.freed_tail_zero
    freed_complete := fun w c hc_view hc_deg hc_notbase =>
      hI.freed_complete w c (hmiss_sub w c hc_view) hc_deg hc_notbase
    cursor_complete := fun w hdeg i hi hc_view =>
      hI.cursor_complete w hdeg i hi (hmiss_sub w _ hc_view)
  }, hpot_le⟩

theorem bipViewColor_meets {w : ℕ} {p : Program} {f fWriteSlot : ℕ} {FWrite : ℕ}
    (hp : p.procs[f]? = some (bipViewColor fWriteSlot))
    (hWrite : Meets w p fWriteSlot (bipViewWriteSlotSpec.withCost fun _ _ => FWrite)) :
    Meets w p f (bipViewColorSpec.withCost fun _ _ => 3 * FWrite + 2 * bipViewCurCred + 115) := by
  sep_enter ⟨vcfg, G, χ_base, χ_view, missL0, numSets⟩ with huniv hcap hnewC hnd hpre
  obtain ⟨he, hu, hv, hends, huncol, hmissU, hmissV⟩ := hpre
  sep_apply bipView_eq vh vcfg G χ_base χ_view missL0 numSets
  sep_words
  have hn1 := (Finset.mem_Icc.mp hnewC).1; have hn2 := (Finset.mem_Icc.mp hnewC).2
  have hslotU : u * vcfg.Δ + (newC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (u + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ hu
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslotV : v * vcfg.Δ + (newC - 1) < vcfg.n * vcfg.Δ := by
    have h1 : (v + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ hv
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hinc_end : vcfg.ovIncBase + vcfg.n * vcfg.Δ ≤ 2 ^ w := by
    have hpos : 0 < vcfg.n * vcfg.Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hslotU
    have hne : A.ovInc ≠ [] := List.ne_nil_of_length_pos (by have := h.ovInc_len; omega)
    have := ‹A.ovInc ≠ [] → vcfg.ovIncBase + A.ovInc.length ≤ 2 ^ w› hne
    rwa [h.ovInc_len] at this
  have hphi_end : vcfg.ovPhiBase + vcfg.m ≤ 2 ^ w := by
    have hne : A.ovPhi ≠ [] := List.ne_nil_of_length_pos (by have := h.ovPhi_len; omega)
    have := ‹A.ovPhi ≠ [] → vcfg.ovPhiBase + A.ovPhi.length ≤ 2 ^ w› hne
    rwa [h.ovPhi_len] at this
  have he2_lt_w : e + 2 < 2 ^ w := by have := h.ovPhiBase_ge; omega
  have hc1_lt_w : newC + 1 < 2 ^ w := by
    have := h.ovIncBase_ge
    have hΔ_le : vcfg.Δ ≤ vcfg.n * vcfg.Δ := by
      have : 1 * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ (by omega)
      simpa using this
    omega
  have hLogPhi : LoggedOverlayInv vcfg.m vcfg.cap A.numModEdges A.ovPhi A.modEdges :=
    ⟨by have := h.numModEdges_le; omega, h.ovPhi_len, h.modEdges_len,
     h.modEdges_nodup, h.modEdges_active, h.modEdges_complete, h.modEdges_tail_zero⟩
  have hLogInc : LoggedOverlayInv (vcfg.n * vcfg.Δ) (4 * vcfg.cap) A.numModInc A.ovInc A.modInc :=
    ⟨by have := h.numModInc_le; omega, h.ovInc_len, h.modInc_len,
     h.modInc_nodup, h.modInc_active, h.modInc_complete, h.modInc_tail_zero⟩
  have hroomPhi : A.ovPhi.getD e 0 = 0 → A.numModEdges < vcfg.cap := fun _ => by
    have := h.numModEdges_le; omega
  have hroomInc1 : A.ovInc.getD (u * vcfg.Δ + (newC - 1)) 0 = 0 → A.numModInc < 4 * vcfg.cap := fun _ => by
    have := h.numModInc_le; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step
  have hroomInc2 : (A.ovInc.set (u * vcfg.Δ + (newC - 1)) (e + 2)).getD (v * vcfg.Δ + (newC - 1)) 0 = 0 →
      cnt'_1 < 4 * vcfg.cap := fun _ => by have := h.numModInc_le; omega
  sep_step
  obtain ⟨hI', hpot_le⟩ := bipViewInv_color h huniv hcap hnd he hu hv hends hnewC huncol hmissU hmissV
    h_2 h_3 (by omega) h_7
  sep_run
  sep_apply bipView_intro_nocred hI'
  sep_entail

theorem bipViewColor_meetsO {w : ℕ} {p : Program} {f fWriteSlot : ℕ}
    (hp : p.procs[f]? = some (bipViewColor fWriteSlot))
    (hWrite : MeetsO w p fWriteSlot bipViewWriteSlotSpec fun _ _ => 1) :
    MeetsO w p f bipViewColorSpec fun _ _ => 1 := by
  obtain ⟨K, hK⟩ := hWrite
  exact MeetsO.of_meets (bipViewColor_meets (FWrite := K * 1) hp hK)
    ⟨3 * K + 2 * bipViewCurCred + 115, fun _ => by dsimp only; wr_omega⟩

/-! ### General view edge color update (`bipViewSetColor`) -/

wram_def bipViewSetColor (fGetEnds fViewGet fViewUncolor fViewColor : ℕ) (bh, vh, e, newC, tmp2) {
  oldC := fViewGet(bh, vh, e)
  if oldC == newC {
    return 0
  }
  r := fGetEnds(bh, e, tmp2)
  u := mem[tmp2]
  v := mem[tmp2 + 1]
  mem[tmp2] := 0
  mem[tmp2 + 1] := 0
  if 0 < oldC {
    r := fViewUncolor(vh, e, u, v, oldC)
  }
  if 0 < newC {
    r := fViewColor(vh, e, u, v, newC)
  }
  return 0
}

/-- Specification of `bipViewSetColor`: sets `χ_view e` to `none` (when `newC = 0`) or `some newC`
(when `1 ≤ newC ≤ cfg.Δ` is missing at both endpoints of `e` under `Function.update χ_view e none`)
in `O(1)` amortized time, advancing `numSets` by at most `2` (so `numSets + 2 ≤ vcfg.cap`). Uses a
2-word zeroed scratch cell `tmp2`, returned zeroed (`Assn.free tmp2 2`). -/
def bipViewSetColorSpec :
    Spec (Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args =>
    ⨆ (bh : ℕ) (vh : ℕ) (e : ℕ) (newC : ℕ) (tmp2 : ℕ),
      ⌜args = [bh, vh, e, newC, tmp2] ∧ numSets + 2 ≤ vcfg.cap ∧ newC ≤ cfg.Δ ∧
        ∃ he : e < cfg.m,
          0 < newC → ∀ w ∈ G.ends ⟨e, he⟩, newC ∈ G.miss cfg.Δ (Function.update χ_view ⟨e, he⟩ none) w⌝ *
      bipBaseFrozen bh cfg G χ_base missL0 *
      bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets *
      Assn.free tmp2 2
  post := fun ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ args ret =>
    ⨆ (bh : ℕ) (vh : ℕ) (e : ℕ) (newC : ℕ) (tmp2 : ℕ)
      (χ_view' : Fin cfg.m → Option ℕ) (numSets' : ℕ),
      ⌜args = [bh, vh, e, newC, tmp2] ∧ ret = 0 ∧ numSets' ≤ numSets + 2 ∧
        ∀ he : e < cfg.m,
          χ_view' = Function.update χ_view ⟨e, he⟩ (if newC = 0 then none else some newC)⌝ *
      bipBaseFrozen bh cfg G χ_base missL0 *
      bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view' missL0 numSets' *
      Assn.free tmp2 2

theorem bipViewSetColor_meets {w : ℕ} {p : Program}
    {f fGetEnds fViewGet fViewUncolor fViewColor : ℕ} {FEnds FGet FUn FCol : ℕ}
    (hp : p.procs[f]? = some (bipViewSetColor fGetEnds fViewGet fViewUncolor fViewColor))
    (hEnds : Meets w p fGetEnds (bipBaseGetEndsPairSpec.withCost fun _ _ => FEnds))
    (hGet : Meets w p fViewGet (bipViewGetColorSpec.withCost fun _ _ => FGet))
    (hUn : Meets w p fViewUncolor (bipViewUncolorSpec.withCost fun _ _ => FUn))
    (hCol : Meets w p fViewColor (bipViewColorSpec.withCost fun _ _ => FCol)) :
    Meets w p f (bipViewSetColorSpec.withCost fun _ _ => FGet + FEnds + FUn + FCol + 85) := by
  sep_enter ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hcap hle hpre
  obtain ⟨he, hmiss⟩ := hpre
  sep_words
  have htmp2 : Assn.free tmp2 2 = (tmp2 ↦ 0) * (tmp2 + 1 ↦ 0) := by
    rw [Assn.free]; simp [Assn.list_cons, Assn.list_nil]
  have huniv : G.edges = Finset.univ := ‹G.edges = Finset.univ›
  apply SE.words; intro _ hW
  have hwf_v := WordFact.mul_left (WordFact.mul_right
    (WordFact.bipView (w := w) vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ_view missL0 numSets)
    (Assn.free tmp2 2))
    (bipBaseFrozen bh cfg G χ_base missL0)
  rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hW
  have hpart_v : G.IsPartialColoring cfg.Δ χ_view := (hW _ hwf_v).2.2.1
  have hnd : ∀ z : Fin cfg.n, 0 < G.deg z → (missL0 z.1).Nodup := fun z hz =>
    (‹∀ u : Fin cfg.n, 0 < G.deg u → (missL0 u.1).Nodup ∧ _› z hz).1
  sep_step from ⟨cfg, vcfg, G, χ_base, χ_view, missL0, numSets⟩ with hold_all
  sep_step
  · -- `oldC = newC`: no-op!
    have hold_eq : oldC = optColorWord (χ_view ⟨e, he⟩) := hold_all he
    have heq_opt : χ_view ⟨e, he⟩ = (if newC = 0 then none else some newC) := by
      cases hval : χ_view ⟨e, he⟩ with
      | none => rw [hval, optColorWord_none] at hold_eq; simp [show newC = 0 by omega]
      | some c =>
        have hc1 := (hpart_v.1 ⟨e, he⟩
          (by rw [huniv]; exact Finset.mem_univ _) c hval).1
        rw [hval, optColorWord_some] at hold_eq
        simp [show newC ≠ 0 by omega, show c = newC by omega]
    have hupd_eq : χ_view = Function.update χ_view ⟨e, he⟩ (if newC = 0 then none else some newC) :=
      (Function.update_eq_self_iff.mpr heq_opt.symm).symm
    sep_run
    intro _; exact hupd_eq
  · -- `oldC ≠ newC`
    have hold_eq : oldC = optColorWord (χ_view ⟨e, he⟩) := hold_all he
    sep_apply htmp2
    sep_step; sep_step from ⟨cfg, G, χ_base, missL0, 0, 0⟩ with hu_lt hv_lt hends_all
    sep_step; sep_step; sep_step; sep_step
    have hends : G.ends ⟨e, he⟩ = s(⟨u, hu_lt⟩, ⟨w0, hv_lt⟩) := hends_all he hu_lt hv_lt
    sep_step
    · -- `0 < oldC`: uncolor first
      have hxe : χ_view ⟨e, he⟩ = some oldC := by
        cases hval : χ_view ⟨e, he⟩ with
        | none => rw [hval, optColorWord_none] at hold_eq; omega
        | some c => rw [hval, optColorWord_some] at hold_eq; rw [hold_eq]
      have holdIcc : oldC ∈ Finset.Icc 1 cfg.Δ :=
        Finset.mem_Icc.mpr (hpart_v.1 ⟨e, he⟩ (by rw [huniv]; exact Finset.mem_univ _) oldC hxe)
      sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view, missL0, numSets⟩ with hχ1_all
      · have hχ1 : χ_view' = Function.update χ_view ⟨e, he⟩ none := hχ1_all he
        sep_step
        · -- `0 < newC`: color with `newC`
          have hnewIcc : newC ∈ Finset.Icc 1 cfg.Δ := Finset.mem_Icc.mpr ⟨by omega, hle⟩
          have huncol1 : χ_view' ⟨e, he⟩ = none := by rw [hχ1]; exact Function.update_self _ _ _
          have hmissU : newC ∈ G.miss cfg.Δ χ_view' ⟨u, hu_lt⟩ := by
            rw [hχ1]; exact hmiss hcond_2 _ (by rw [hends]; exact Sym2.mem_mk_left _ _)
          have hmissV : newC ∈ G.miss cfg.Δ χ_view' ⟨w0, hv_lt⟩ := by
            rw [hχ1]; exact hmiss hcond_2 _ (by rw [hends]; exact Sym2.mem_mk_right _ _)
          sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view', missL0, numSets + 1⟩ with hχ2_all
          · have hχ2 : χ_view'_1 = Function.update χ_view ⟨e, he⟩ (some newC) := by
              rw [hχ2_all he, hχ1]
              funext x
              by_cases hx : x.1 = e
              · simp only [Function.update]
                split_ifs <;> first | rfl | (exfalso; apply ‹¬_›; exact Fin.ext hx)
              · simp only [Function.update]
                split_ifs <;> first | rfl | (exfalso; apply hx; exact congrArg Fin.val ‹_›)
            rw [hχ2]
            sep_apply htmp2.symm
            sep_run
            intro _; simp [show newC ≠ 0 by omega]
          · dsimp only [BipViewCfg.withDims]; omega
          · exact ⟨he, hu_lt, hv_lt, hends, huncol1, hmissU, hmissV⟩
        · -- `newC = 0`: done after uncolor
          rw [hχ1]
          sep_apply htmp2.symm
          sep_run
          intro _; simp [show newC = 0 by omega]
      · dsimp only [BipViewCfg.withDims]; omega
      · exact ⟨he, hu_lt, hv_lt, hends, hxe⟩
    · -- `oldC = 0`: already uncolored, so `0 < newC`!
      have huncol : χ_view ⟨e, he⟩ = none := by
        cases hval : χ_view ⟨e, he⟩ with
        | none => rfl
        | some c =>
          have hc1 := (hpart_v.1 ⟨e, he⟩
            (by rw [huniv]; exact Finset.mem_univ _) c hval).1
          rw [hval, optColorWord_some] at hold_eq; omega
      have hupd_eq : Function.update χ_view ⟨e, he⟩ none = χ_view :=
        Function.update_eq_self_iff.mpr huncol.symm
      sep_step; sep_step
      have hnewIcc : newC ∈ Finset.Icc 1 cfg.Δ := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      have hmissU : newC ∈ G.miss cfg.Δ χ_view ⟨u, hu_lt⟩ := by
        rw [← hupd_eq]; exact hmiss hcond_2 _ (by rw [hends]; exact Sym2.mem_mk_left _ _)
      have hmissV : newC ∈ G.miss cfg.Δ χ_view ⟨w0, hv_lt⟩ := by
        rw [← hupd_eq]; exact hmiss hcond_2 _ (by rw [hends]; exact Sym2.mem_mk_right _ _)
      sep_step from ⟨vcfg.withDims cfg.n cfg.m cfg.Δ, G, χ_base, χ_view, missL0, numSets⟩ with hχ2_all
      · have hχ2 : χ_view' = Function.update χ_view ⟨e, he⟩ (some newC) := hχ2_all he
        rw [hχ2]
        sep_apply htmp2.symm
        sep_run
        intro _; simp [show newC ≠ 0 by omega]
      · dsimp only [BipViewCfg.withDims]; omega
      · exact ⟨he, hu_lt, hv_lt, hends, huncol, hmissU, hmissV⟩

theorem bipViewSetColor_meetsO {w : ℕ} {p : Program}
    {f fGetEnds fViewGet fViewUncolor fViewColor : ℕ}
    (hp : p.procs[f]? = some (bipViewSetColor fGetEnds fViewGet fViewUncolor fViewColor))
    (hEnds : MeetsO w p fGetEnds bipBaseGetEndsPairSpec fun _ _ => 1)
    (hGet : MeetsO w p fViewGet bipViewGetColorSpec fun _ _ => 1)
    (hUn : MeetsO w p fViewUncolor bipViewUncolorSpec fun _ _ => 1)
    (hCol : MeetsO w p fViewColor bipViewColorSpec fun _ _ => 1) :
    MeetsO w p f bipViewSetColorSpec fun _ _ => 1 := by
  obtain ⟨K1, hK1⟩ := hEnds
  obtain ⟨K2, hK2⟩ := hGet
  obtain ⟨K3, hK3⟩ := hUn
  obtain ⟨K4, hK4⟩ := hCol
  exact MeetsO.of_meets
    (bipViewSetColor_meets (FEnds := K1 * 1) (FGet := K2 * 1)
      (FUn := K3 * 1) (FCol := K4 * 1) hp hK1 hK2 hK3 hK4)
    ⟨K1 + K2 + K3 + K4 + 85, fun _ => by dsimp only; wr_omega⟩

end Sec3

end Vizing
