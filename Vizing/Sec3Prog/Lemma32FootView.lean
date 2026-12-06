module

public import Vizing.Sec3Prog.Lemma32FootCore
public import Vizing.Sec3Prog.BipColorViewOps
public import Vizing.Sec3Prog.BipColorViewMiss

/-!
# Read/Write Footprint Locality for `BipView` Operations (`Lemma32FootView`)

Proves `FootRuns` locality and `ViewRawOk` preservation for all 14 `BipView` procedures
(`bipViewWriteSlot`, `bipViewGetColor`, `bipViewEdgeOfColor`, `bipViewPushFreed`,
`bipViewUncolor`, `bipViewColor`, `bipViewSetColor`, `bipViewPeekFreed`,
`bipViewPopFreed`, `bipViewScanFreed`, `bipViewPeekCur`, `bipViewAdvCur`,
`bipViewScanCur`, `bipViewMissingColor`).

Each `BipView` mutation writes strictly inside `viewRW vh n m Δ cap` (plus `tmp2, tmp2 + 1`
for `bipViewSetColor`), and reads only from `h_base` and `viewRW vh n m Δ cap` (plus `tmp2,
tmp2 + 1` for `bipViewSetColor`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep

namespace Sec3

/-! ### 1. General loop induction for `FootRuns` and `eval` helpers -/

/-- General strong-induction rule for `FootRuns` on a `Stmt.loop` statement. -/
theorem footRuns_loop {w : ℕ} {p : Program} {ω : ℕ → Bool} {R W : ℕ → Prop}
    {e : Expr} {body : Stmt} {Inv : State → Prop} {Post : Outcome → State → Prop}
    (htest : ∀ st, Inv st → e.ReadsIn w st R)
    (hzero : ∀ st, Inv st → e.eval w st = some 0 → Post .normal st)
    (hbody : ∀ st v o st' c, Inv st → e.eval w st = some v → v ≠ 0 →
      Runs w p ω body st o st' c →
      FootRuns w p ω R W body st o st' c ∧
      (∀ u, o = .returned u → Post (.returned u) st') ∧
      (o = .normal → Inv st')) :
    ∀ {c st o st'}, Inv st → Runs w p ω (.loop e body) st o st' c →
      FootRuns w p ω R W (.loop e body) st o st' c ∧ Post o st' := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro st o st' hI hrun
    rcases runs_loop_iff.mp hrun with
      ⟨he0, rfl, hst, rfl⟩ |
      ⟨v, u, c1, hev, hvnz, hb, rfl, rfl⟩ |
      ⟨v, st1, c1, c2, hev, hvnz, hb, hrest, rfl⟩
    · subst st'; exact ⟨.loop_false _ _ _ (htest st hI) he0, hzero st hI he0⟩
    · obtain ⟨hfb, hret, _⟩ := hbody st v (.returned u) st' c1 hI hev hvnz hb
      exact ⟨.loop_ret _ _ _ _ _ _ _ (htest st hI) hev hvnz hfb, hret u rfl⟩
    · obtain ⟨hfb, _, hI1⟩ := hbody st v .normal st1 c1 hI hev hvnz hb
      have hc2 : c2 < e.size + c1 + c2 + 1 := by omega
      obtain ⟨hfrest, hpost⟩ := ih c2 hc2 (hI1 rfl) hrest
      exact ⟨.loop_next _ _ _ _ _ _ _ _ _ (htest st hI) hev hvnz hfb hfrest, hpost⟩

theorem evalArgs_cons {w : ℕ} {st : State} {e : Expr} {es : List Expr} {vs : List ℕ}
    (h : evalArgs w st (e :: es) = some vs) :
    ∃ v vs', e.eval w st = some v ∧ evalArgs w st es = some vs' ∧ vs = v :: vs' := by
  simp only [evalArgs] at h
  cases he : e.eval w st with
  | none => simp [he] at h
  | some v =>
    cases hes : evalArgs w st es with
    | none => simp [he, hes] at h
    | some vs' =>
      simp only [he, hes, Option.some.injEq] at h
      exact ⟨v, vs', rfl, rfl, h.symm⟩

theorem eval_eq_reg_reg_iff {w : ℕ} {st : State} {r1 r2 v : ℕ}
    (h : Expr.eval w st (.bin .eq (.reg r1) (.reg r2)) = some v) :
    (v ≠ 0 ↔ st.regs r1 = st.regs r2) := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx hy
  rw [hv, ← hx, ← hy]; simp only [BinOp.eval]; split_ifs <;> omega

theorem eval_add_reg_const_eq {w : ℕ} {st : State} {r k v : ℕ}
    (h : Expr.eval w st (.bin .add (.reg r) (.const k)) = some v) :
    v = st.regs r + k := eval_add_reg_const h

theorem eval_load_reg_eq {w : ℕ} {st : State} {r v : ℕ}
    (h : Expr.eval w st (.load (.reg r)) = some v) :
    v = st.mem (st.regs r) := by
  obtain ⟨x, hx, hv⟩ := eval_load_eq h
  simp only [Expr.eval, Option.some.injEq] at hx
  rw [hv, ← hx]

theorem eval_view_slot_expr {w : ℕ} {st : State} {rU rΔ rC v : ℕ}
    (h : Expr.eval w st
      (.bin .add (.bin .mul (.reg rU) (.reg rΔ)) (.bin .sub (.reg rC) (.const 1))) = some v) :
    v = st.regs rU * st.regs rΔ + (st.regs rC - 1) := by
  obtain ⟨a, b, ha, hb, hv⟩ := eval_bin_eq h
  obtain ⟨p1, p2, hp1, hp2, hav⟩ := eval_bin_eq ha
  have hbv := eval_sub_reg_const hb
  simp only [Expr.eval, Option.some.injEq] at hp1 hp2
  rw [hv, hav, ← hp1, ← hp2, hbv]; rfl

/-! ### 2. `viewRW` address membership and `ViewRawOk` update lemmas -/

theorem hdr_in_viewRW {vh n m Δ cap i : ℕ} (hi : i < 18) :
    viewRW vh n m Δ cap (vh + i) := by
  dsimp only [viewRW, bipViewSpace]; omega

theorem ovPhi_in_viewRW {vh n m Δ cap e : ℕ} (he : e < m) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).ovPhiBase + e) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem modEdges_in_viewRW {vh n m Δ cap k : ℕ} (hk : k < cap) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).modEdgesBase + k) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem ovInc_in_viewRW {vh n m Δ cap slot : ℕ} (hs : slot < n * Δ) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).ovIncBase + slot) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem modInc_in_viewRW {vh n m Δ cap k : ℕ} (hk : k < 4 * cap) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).modIncBase + k) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem cursor_in_viewRW {vh n m Δ cap u : ℕ} (hu : u < n) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem modCur_in_viewRW {vh n m Δ cap k : ℕ} (hk : k < 2 * cap) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).modCurBase + k) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem freedHead_in_viewRW {vh n m Δ cap u : ℕ} (hu : u < n) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).freedHeadBase + u) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem freedCol_in_viewRW {vh n m Δ cap k : ℕ} (hk : k < 2 * cap) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).freedColBase + k) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem freedNext_in_viewRW {vh n m Δ cap k : ℕ} (hk : k < 2 * cap) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).freedNextBase + k) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

theorem freedVert_in_viewRW {vh n m Δ cap k : ℕ} (hk : k < 2 * cap) :
    viewRW vh n m Δ cap ((BipViewCfg.sequential vh n m Δ cap).freedVertBase + k) := by
  dsimp only [viewRW, BipViewCfg.sequential, bipViewSpace]; omega

/-- Updating `ovPhi[e]` (and optionally logging to `modEdges[nE]` + incrementing `vh + 4`)
preserves `ViewRawOk`. -/
theorem ViewRawOk.update_ovPhi {vh n m Δ cap nE nI nC nF e val : ℕ} {mem mem' : ℕ → ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (he : e < m) (hval : val ≤ Δ + 1)
    (hnE' : mem ((BipViewCfg.sequential vh n m Δ cap).ovPhiBase + e) = 0 → nE + 1 ≤ cap)
    (hmem' : ∀ a,
      let vcfg := BipViewCfg.sequential vh n m Δ cap
      a ≠ vcfg.ovPhiBase + e →
      (mem (vcfg.ovPhiBase + e) = 0 → a ≠ vcfg.modEdgesBase + nE ∧ a ≠ vh + 4) → mem' a = mem a)
    (hslot : mem' ((BipViewCfg.sequential vh n m Δ cap).ovPhiBase + e) = val)
    (hcnt : mem' (vh + 4) =
      if mem ((BipViewCfg.sequential vh n m Δ cap).ovPhiBase + e) = 0 then nE + 1 else nE) :
    ViewRawOk vh n m Δ cap
      (if mem ((BipViewCfg.sequential vh n m Δ cap).ovPhiBase + e) = 0 then nE + 1 else nE)
      nI nC nF mem' := by
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  have hH := hv.hdr
  have hne : ∀ a, a ≠ vcfg.ovPhiBase + e →
      (mem (vcfg.ovPhiBase + e) = 0 → a ≠ vcfg.modEdgesBase + nE ∧ a ≠ vh + 4) →
      mem' a = mem a := hmem'
  have hne_hdr : ∀ i, i < 18 → i ≠ 4 → mem' (vh + i) = mem (vh + i) := fun i hi hi4 =>
    hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega, by omega⟩)
  refine ⟨⟨?_, hcnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by split_ifs with h0; exact hnE' h0; exact hv.nE_le,
    hv.nI_le, hv.nC_le, hv.nF_le, ?_, ?_, ?_, ?_⟩
  · rw [hne_hdr 2 (by omega) (by omega)]; exact hH.1
  · rw [hne_hdr 5 (by omega) (by omega)]; exact hH.2.2.1
  · rw [hne_hdr 6 (by omega) (by omega)]; exact hH.2.2.2.1
  · rw [hne_hdr 7 (by omega) (by omega)]; exact hH.2.2.2.2.1
  · rw [hne_hdr 8 (by omega) (by omega)]; exact hH.2.2.2.2.2.1
  · rw [hne_hdr 9 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.1
  · rw [hne_hdr 10 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.1
  · rw [hne_hdr 11 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 12 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 13 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 14 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 15 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 16 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 17 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro e' he'
    by_cases h : e' = e
    · subst h; rw [hslot]; exact hval
    · rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
        (fun h0 => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega,
          by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
      exact hv.ovPhi_le e' he'
  · intro u hu c hc1 hc2
    have := view_slot_lt hu hc1 hc2
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnE' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.ovInc_le u hu c hc1 hc2
  · intro u hu
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnE' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.fh_le u hu
  · intro i hi
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnE' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnE' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.fn_le i hi

/-- Updating `ovInc[slot]` (and optionally logging to `modInc[nI]` + incrementing `vh + 5`)
preserves `ViewRawOk`. -/
theorem ViewRawOk.update_ovInc {vh n m Δ cap nE nI nC nF slot val : ℕ} {mem mem' : ℕ → ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (hs : slot < n * Δ) (hval : val ≤ m + 1)
    (hnI' : mem ((BipViewCfg.sequential vh n m Δ cap).ovIncBase + slot) = 0 → nI + 1 ≤ 4 * cap)
    (hmem' : ∀ a,
      let vcfg := BipViewCfg.sequential vh n m Δ cap
      a ≠ vcfg.ovIncBase + slot →
      (mem (vcfg.ovIncBase + slot) = 0 → a ≠ vcfg.modIncBase + nI ∧ a ≠ vh + 5) → mem' a = mem a)
    (hslot : mem' ((BipViewCfg.sequential vh n m Δ cap).ovIncBase + slot) = val)
    (hcnt : mem' (vh + 5) =
      if mem ((BipViewCfg.sequential vh n m Δ cap).ovIncBase + slot) = 0 then nI + 1 else nI) :
    ViewRawOk vh n m Δ cap nE
      (if mem ((BipViewCfg.sequential vh n m Δ cap).ovIncBase + slot) = 0 then nI + 1 else nI)
      nC nF mem' := by
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  have hH := hv.hdr
  have hne : ∀ a, a ≠ vcfg.ovIncBase + slot →
      (mem (vcfg.ovIncBase + slot) = 0 → a ≠ vcfg.modIncBase + nI ∧ a ≠ vh + 5) →
      mem' a = mem a := hmem'
  have hne_hdr : ∀ i, i < 18 → i ≠ 5 → mem' (vh + i) = mem (vh + i) := fun i hi hi5 =>
    hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega, by omega⟩)
  refine ⟨⟨?_, ?_, hcnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hv.nE_le,
    by split_ifs with h0; exact hnI' h0; exact hv.nI_le,
    hv.nC_le, hv.nF_le, ?_, ?_, ?_, ?_⟩
  · rw [hne_hdr 2 (by omega) (by omega)]; exact hH.1
  · rw [hne_hdr 4 (by omega) (by omega)]; exact hH.2.1
  · rw [hne_hdr 6 (by omega) (by omega)]; exact hH.2.2.2.1
  · rw [hne_hdr 7 (by omega) (by omega)]; exact hH.2.2.2.2.1
  · rw [hne_hdr 8 (by omega) (by omega)]; exact hH.2.2.2.2.2.1
  · rw [hne_hdr 9 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.1
  · rw [hne_hdr 10 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.1
  · rw [hne_hdr 11 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 12 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 13 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 14 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 15 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 16 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 17 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro e' he'
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.ovPhi_le e' he'
  · intro u hu c hc1 hc2
    have hlt := view_slot_lt hu hc1 hc2
    by_cases h : u * Δ + (c - 1) = slot
    · rw [h, hslot]; exact hval
    · rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
        (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega,
          by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
      exact hv.ovInc_le u hu c hc1 hc2
  · intro u hu
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnI' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.fh_le u hu
  · intro i hi
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnI' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnI' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.fn_le i hi

/-- Updating `cursor[u]` (and optionally logging to `modCur[nC]` + incrementing `vh + 6`)
preserves `ViewRawOk`. -/
theorem ViewRawOk.update_cursor {vh n m Δ cap nE nI nC nF u : ℕ} {mem mem' : ℕ → ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (hu : u < n)
    (hnC' : mem ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) = 0 → nC + 1 ≤ 2 * cap)
    (hmem' : ∀ a,
      let vcfg := BipViewCfg.sequential vh n m Δ cap
      a ≠ vcfg.cursorBase + u →
      (mem (vcfg.cursorBase + u) = 0 → a ≠ vcfg.modCurBase + nC ∧ a ≠ vh + 6) → mem' a = mem a)
    (hcnt : mem' (vh + 6) =
      if mem ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) = 0 then nC + 1 else nC) :
    ViewRawOk vh n m Δ cap nE nI
      (if mem ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) = 0 then nC + 1 else nC)
      nF mem' := by
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  have hH := hv.hdr
  have hne : ∀ a, a ≠ vcfg.cursorBase + u →
      (mem (vcfg.cursorBase + u) = 0 → a ≠ vcfg.modCurBase + nC ∧ a ≠ vh + 6) →
      mem' a = mem a := hmem'
  have hne_hdr : ∀ i, i < 18 → i ≠ 6 → mem' (vh + i) = mem (vh + i) := fun i hi hi6 =>
    hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega, by omega⟩)
  refine ⟨⟨?_, ?_, ?_, hcnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hv.nE_le, hv.nI_le,
    by split_ifs with h0; exact hnC' h0; exact hv.nC_le,
    hv.nF_le, ?_, ?_, ?_, ?_⟩
  · rw [hne_hdr 2 (by omega) (by omega)]; exact hH.1
  · rw [hne_hdr 4 (by omega) (by omega)]; exact hH.2.1
  · rw [hne_hdr 5 (by omega) (by omega)]; exact hH.2.2.1
  · rw [hne_hdr 7 (by omega) (by omega)]; exact hH.2.2.2.2.1
  · rw [hne_hdr 8 (by omega) (by omega)]; exact hH.2.2.2.2.2.1
  · rw [hne_hdr 9 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.1
  · rw [hne_hdr 10 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.1
  · rw [hne_hdr 11 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 12 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 13 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 14 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 15 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 16 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 17 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro e' he'
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.ovPhi_le e' he'
  · intro u' hu' c hc1 hc2
    have := view_slot_lt hu' hc1 hc2
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun _ => ⟨by dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.ovInc_le u' hu' c hc1 hc2
  · intro u' hu'
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnC' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.fh_le u' hu'
  · intro i hi
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnC' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (fun h0 => ⟨by have := hnC' h0; dsimp only [vcfg, BipViewCfg.sequential]; omega,
        by dsimp only [vcfg, BipViewCfg.sequential]; omega⟩)]
    exact hv.fn_le i hi

/-! ### 3. `FootRuns` for all 14 `BipView` procedures -/

/-- `bipViewWriteSlot` reads only `arrBase + slot` and (when `old = 0`) `cntAddr`, and writes only
`arrBase + slot`, `logBase + cnt`, `cntAddr`. -/
theorem footRuns_bipViewWriteSlot {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {R W : ℕ → Prop} {arrBase logBase cntAddr slot val : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hr_arr : R (arrBase + slot)) (hw_arr : W (arrBase + slot))
    (hr_cnt : mem (arrBase + slot) = 0 → R cntAddr)
    (hw_cnt : mem (arrBase + slot) = 0 → W cntAddr)
    (hw_log : mem (arrBase + slot) = 0 → W (logBase + mem cntAddr))
    (hne_ac : arrBase + slot ≠ cntAddr)
    (hrun : Runs w p ω bipViewWriteSlot (startState [arrBase, logBase, cntAddr, slot, val] mem pos) o st' k) :
    FootRuns w p ω R W bipViewWriteSlot
      (startState [arrBase, logBase, cntAddr, slot, val] mem pos) o st' k ∧
    (∀ a, a ≠ arrBase + slot →
      (mem (arrBase + slot) = 0 → a ≠ logBase + mem cntAddr ∧ a ≠ cntAddr) → st'.mem a = mem a) ∧
    st'.mem (arrBase + slot) = val ∧
    st'.mem cntAddr = (if mem (arrBase + slot) = 0 then mem cntAddr + 1 else mem cntAddr) := by
  unfold bipViewWriteSlot at hrun ⊢
  set st0 := startState [arrBase, logBase, cntAddr, slot, val] mem pos
  obtain ⟨old, _, hev_old, h2, rfl⟩ := runs_seq_assign hrun
  have hold : old = mem (arrBase + slot) := by
    have := eval_load_reg_reg hev_old; simpa [st0, startState] using this
  subst old
  set st1 := { st0 with regs := Function.update st0.regs 5 (mem (arrBase + slot)) }
  have hr1 : Expr.ReadsIn w st0 R (.load (.bin .add (.reg 0) (.reg 3))) :=
    readsIn_load_reg_reg (by simpa [st0, startState] using hr_arr)
  rcases runs_seq_iff.mp h2 with ⟨_, _, h2a, _, _⟩ | ⟨st2, c2a, c2b, h2a, h2b, rfl⟩
  · -- cond never returns
    obtain ⟨vc, _, _, hbr, _⟩ := runs_cond_iff.mp h2a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨_, _, _, h3, _⟩ := runs_seq_assign hbr
      obtain ⟨_, _, _, _, _, h4, _⟩ := runs_seq_store h3
      obtain ⟨_, _, _, _, hno, _, _⟩ := runs_store_iff.mp h4; cases hno
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h2a
    obtain ⟨xa, va, _, ha_arr, he_arr, hret, rfl⟩ := runs_seq_store h2b
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
    by_cases hvc : vc = 0
    · simp [hvc] at hbr
      obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      have hnz : mem (arrBase + slot) ≠ 0 :=
        fun h0 => ((eval_eq_zero_iff hevc).mpr (by simpa [st1] using h0)) hvc
      have hxa : xa = arrBase + slot := by
        have := eval_add_reg_reg ha_arr; simpa [st1, st0, startState] using this
      subst xa
      have hva : va = val := by simp [Expr.eval, st1, st0, startState] at he_arr; exact he_arr.symm
      subst va
      refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev_old)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
        (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha_arr he_arr hw_arr)
        (.ret _ _ _ trivial hevr))), ?_, ?_, ?_⟩
      · intro a ha1 _; exact Function.update_of_ne ha1 _ _
      · exact Function.update_self _ _ _
      · simp [st1, st0, startState, hnz, Function.update_of_ne hne_ac.symm]
    · simp [hvc] at hbr
      have h0 : mem (arrBase + slot) = 0 := by
        have := (eval_eq_zero_iff hevc).mp hvc; simpa [st1] using this
      obtain ⟨kv, _, hev_k, hbr2, rfl⟩ := runs_seq_assign hbr
      have hkv : kv = mem cntAddr := by
        have := eval_load_reg_eq hev_k; simpa [st1, st0, startState] using this
      subst kv
      set st1b := { st1 with regs := Function.update st1.regs 6 (mem cntAddr) }
      obtain ⟨xl, vl, _, ha_l, he_l, hbr3, rfl⟩ := runs_seq_store hbr2
      have hxl : xl = logBase + mem cntAddr := by
        have := eval_add_reg_reg ha_l; simpa [st1b, st1, st0, startState] using this
      subst xl
      obtain ⟨xc, vc2, ha_c, he_c, _, rfl, rfl⟩ := runs_store_iff.mp hbr3
      have hxc : xc = cntAddr := by
        simp [Expr.eval, st1b, st1, st0, startState] at ha_c; exact ha_c.symm
      subst xc
      have hvc2 : vc2 = mem cntAddr + 1 := by
        have := eval_add_reg_const he_c; simpa [st1b, st1, st0, startState] using this
      subst vc2
      have hxa : xa = arrBase + slot := by
        have := eval_add_reg_reg ha_arr; simpa [st1b, st1, st0, startState] using this
      subst xa
      have hva : va = val := by
        simp [Expr.eval, st1b, st1, st0, startState] at he_arr; exact he_arr.symm
      subst va
      refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev_old)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _
            (readsIn_load_reg (by simpa [st1, st0, startState] using hr_cnt h0)) hev_k)
          (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha_l he_l (hw_log h0))
          (.store _ _ _ _ _ trivial ⟨trivial, trivial⟩ ha_c he_c (hw_cnt h0)))))
        (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha_arr he_arr hw_arr)
        (.ret _ _ _ trivial hevr))), ?_, ?_, ?_⟩
      · intro a ha1 h0ne
        obtain ⟨ha2, ha3⟩ := h0ne h0
        simp [st1b, st1, st0, startState, Function.update_of_ne ha1,
          Function.update_of_ne ha3, Function.update_of_ne ha2]
      · exact Function.update_self _ _ _
      · simp [h0, st1b, st1, st0, startState, Function.update_of_ne hne_ac.symm]

theorem footRuns_bipViewGetColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fBaseGet : ℕ} {h_base : Heap} {bh vh cap nE nI nC nF e : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_base : p.procs[fBaseGet]? = some bipBaseGetColor)
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (he : e < cfg.m)
    (hrun : Runs w p ω (bipViewGetColor fBaseGet) (startState [bh, vh, e] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a) (fun _ => False)
      (bipViewGetColor fBaseGet) (startState [bh, vh, e] mem pos) o st' k ∧
    o.value ≤ cfg.Δ ∧ st'.mem = mem := by
  unfold bipViewGetColor at hrun ⊢
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a
  set vcfg := BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, e] mem pos
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : v1 = vcfg.ovPhiBase := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.2.2.2.2.2.1] using this
  subst hv1
  set st1 := { st0 with regs := Function.update st0.regs 3 vcfg.ovPhiBase }
  obtain ⟨ov, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hov : ov = mem (vcfg.ovPhiBase + e) := by
    have := eval_load_reg_reg hev2; simpa [st1, st0, startState] using this
  subst hov
  set st2 := { st1 with regs := Function.update st1.regs 4 (mem (vcfg.ovPhiBase + e)) }
  have hr1 : Expr.ReadsIn w st0 R (.load (.bin .add (.reg 1) (.const 8))) :=
    readsIn_load_reg_const (Or.inr (by simpa [st0, startState] using hdr_in_viewRW (by omega)))
  have hr2 : Expr.ReadsIn w st1 R (.load (.bin .add (.reg 3) (.reg 2))) :=
    readsIn_load_reg_reg (Or.inr (by simpa [st1, st0, startState] using ovPhi_in_viewRW he))
  rcases runs_seq_iff.mp h3 with ⟨vr, _, h3a, rfl, rfl⟩ | ⟨st3, _, _, h3a, h3b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h3a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      have hvr : vr = mem (vcfg.ovPhiBase + e) - 1 := by
        have := eval_sub_reg_const hevr; simpa [st2] using this
      have hle : mem (vcfg.ovPhiBase + e) ≤ cfg.Δ + 1 := hv.ovPhi_le e he
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ ⟨trivial, trivial⟩ hevr)))), by simp [Outcome.value]; omega, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h3a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      obtain ⟨vs, body, o1, st_c, c1, c2, hargs, hp, hbody, hret, rfl⟩ := runs_seq_call h3b
      rw [hp_base] at hp; cases hp
      have hvs : vs = [bh, e] := by simp [evalArgs, Expr.eval, st2, st1, st0, startState] at hargs; exact hargs.symm
      subst hvs
      obtain ⟨hf_base, ho1_le, hst_mem⟩ := footRuns_bipBaseGetColor hb he hbody
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
      have hvr : vr = o1.value := by simp [Expr.eval] at hevr; exact hevr.symm
      subst hvr
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
        (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hargs hp_base
          (hf_base.mono (fun _ ha => Or.inl ha) (fun _ h => h.elim)))
        (.ret _ _ _ trivial hevr)))), by simp only [Outcome.value]; exact ho1_le, hst_mem⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

theorem footRuns_bipViewEdgeOfColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fBaseEOC : ℕ} {h_base : Heap} {bh vh cap nE nI nC nF u c : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_base : p.procs[fBaseEOC]? = some bipBaseEdgeOfColor)
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hu : u < cfg.n) (hΔ : 1 ≤ cfg.Δ) (hc2 : c ≤ cfg.Δ)
    (hrun : Runs w p ω (bipViewEdgeOfColor fBaseEOC) (startState [bh, vh, u, c] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a) (fun _ => False)
      (bipViewEdgeOfColor fBaseEOC) (startState [bh, vh, u, c] mem pos) o st' k ∧
    o.value ≤ cfg.m ∧ st'.mem = mem := by
  unfold bipViewEdgeOfColor at hrun ⊢
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a
  set vcfg := BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, u, c] mem pos
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : v1 = cfg.Δ := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.1] using this
  subst hv1
  set st1 := { st0 with regs := Function.update st0.regs 4 cfg.Δ }
  obtain ⟨v2, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hv2 : v2 = vcfg.ovIncBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.1] using this
  subst hv2
  set st2 := { st1 with regs := Function.update st1.regs 5 vcfg.ovIncBase }
  obtain ⟨ov, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have hslot_eval : ∀ x, Expr.eval w st2
      (.bin .add (.reg 5) (.bin .add (.bin .mul (.reg 2) (.reg 4)) (.bin .sub (.reg 3) (.const 1)))) = some x →
      x = vcfg.ovIncBase + (u * cfg.Δ + (c - 1)) := fun x hx => by
    obtain ⟨a, b, ha, hb', hxv⟩ := eval_bin_eq hx
    have hbv := eval_view_slot_expr hb'
    simp [Expr.eval, st2, st1, st0, startState] at ha hbv
    rw [hxv, ← ha, hbv]; rfl
  have hov : ov = mem (vcfg.ovIncBase + (u * cfg.Δ + (c - 1))) := by
    obtain ⟨x, hx, hvx⟩ := eval_load_eq hev3
    rw [hvx, hslot_eval x hx]; rfl
  subst hov
  set st3 := { st2 with regs := Function.update st2.regs 6 (mem (vcfg.ovIncBase + (u * cfg.Δ + (c - 1)))) }
  have hr1 : Expr.ReadsIn w st0 R (.load (.bin .add (.reg 1) (.const 2))) :=
    readsIn_load_reg_const (Or.inr (by simpa [st0, startState] using hdr_in_viewRW (by omega)))
  have hr2 : Expr.ReadsIn w st1 R (.load (.bin .add (.reg 1) (.const 10))) :=
    readsIn_load_reg_const (Or.inr (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega)))
  have hcm : c - 1 = max c 1 - 1 := by omega
  have hr3 : Expr.ReadsIn w st2 R
      (.load (.bin .add (.reg 5) (.bin .add (.bin .mul (.reg 2) (.reg 4)) (.bin .sub (.reg 3) (.const 1))))) :=
    ⟨⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩, fun x hx =>
      Or.inr (by rw [hslot_eval x hx, hcm]; exact ovInc_in_viewRW (view_slot_lt hu (by omega) (by omega)))⟩
  rcases runs_seq_iff.mp h4 with ⟨vr, _, h4a, rfl, rfl⟩ | ⟨st4, _, _, h4a, h4b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h4a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      have hvr : vr = mem (vcfg.ovIncBase + (u * cfg.Δ + (c - 1))) - 1 := by
        have := eval_sub_reg_const hevr; simpa [st3] using this
      have hle : mem (vcfg.ovIncBase + (u * cfg.Δ + (c - 1))) ≤ cfg.m + 1 := by
        rw [hcm]; exact hv.ovInc_le u hu (max c 1) (by omega) (by omega)
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr3 hev3)
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ ⟨trivial, trivial⟩ hevr))))), by simp [Outcome.value]; omega, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h4a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      obtain ⟨vs, body, o1, st_c, c1, c2, hargs, hp, hbody, hret, rfl⟩ := runs_seq_call h4b
      rw [hp_base] at hp; cases hp
      have hvs : vs = [bh, u, c] := by simp [evalArgs, Expr.eval, st3, st2, st1, st0, startState] at hargs; exact hargs.symm
      subst hvs
      obtain ⟨hf_base, ho1_le, hst_mem⟩ := footRuns_bipBaseEdgeOfColor hb hu hΔ hc2 hbody
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
      have hvr : vr = o1.value := by simp [Expr.eval] at hevr; exact hevr.symm
      subst hvr
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr3 hev3)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
        (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hargs hp_base
          (hf_base.mono (fun _ ha => Or.inl ha) (fun _ h => h.elim)))
        (.ret _ _ _ trivial hevr))))), by simp only [Outcome.value]; exact ho1_le, hst_mem⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

theorem footRuns_bipViewPushFreed {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {vh n m Δ cap nE nI nC nF u c : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (hu : u < n) (hc1 : 1 ≤ c) (hc2 : c ≤ Δ) (hnF : nF + 1 ≤ 2 * cap)
    (hrun : Runs w p ω bipViewPushFreed (startState [vh, u, c] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (viewRW vh n m Δ cap)
      bipViewPushFreed (startState [vh, u, c] mem pos) o st' k ∧
    ViewRawOk vh n m Δ cap nE nI nC (nF + 1) st'.mem := by
  unfold bipViewPushFreed at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set W := viewRW vh n m Δ cap
  set st0 := startState [vh, u, c] mem pos
  obtain ⟨fhB, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have h1 : fhB = vcfg.freedHeadBase := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h1
  set st1 := { st0 with regs := Function.update st0.regs 3 vcfg.freedHeadBase }
  obtain ⟨fcB, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have h2v : fcB = vcfg.freedColBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h2v
  set st2 := { st1 with regs := Function.update st1.regs 4 vcfg.freedColBase }
  obtain ⟨fnB, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have h3v : fnB = vcfg.freedNextBase := by
    have := eval_load_reg_const hev3; simpa [st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h3v
  set st3 := { st2 with regs := Function.update st2.regs 5 vcfg.freedNextBase }
  obtain ⟨fvB, _, hev4, h5, rfl⟩ := runs_seq_assign h4
  have h4v : fvB = vcfg.freedVertBase := by
    have := eval_load_reg_const hev4; simpa [st3, st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using this
  subst h4v
  set st4 := { st3 with regs := Function.update st3.regs 6 vcfg.freedVertBase }
  obtain ⟨kv, _, hev5, h6, rfl⟩ := runs_seq_assign h5
  have h5v : kv = nF := by
    have := eval_load_reg_const hev5; simpa [st4, st3, st2, st1, st0, startState, hv.hdr.2.2.2.2.1] using this
  subst kv
  set st5 := { st4 with regs := Function.update st4.regs 7 nF }
  obtain ⟨oldH, _, hev6, h7, rfl⟩ := runs_seq_assign h6
  have h6v : oldH = mem (vcfg.freedHeadBase + u) := by
    have := eval_load_reg_reg hev6; simpa [st5, st4, st3, st2, st1, st0, startState] using this
  subst oldH
  set st6 := { st5 with regs := Function.update st5.regs 8 (mem (vcfg.freedHeadBase + u)) }
  obtain ⟨x1, v1, _, ha1, he1, h8, rfl⟩ := runs_seq_store h7
  have hx1 : x1 = vcfg.freedColBase + nF := by
    have := eval_add_reg_reg ha1; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x1
  have hv1 : v1 = c := by simp [Expr.eval, st6, st5, st4, st3, st2, st1, st0, startState] at he1; exact he1.symm
  subst v1
  obtain ⟨x2, v2, _, ha2, he2, h9, rfl⟩ := runs_seq_store h8
  have hx2 : x2 = vcfg.freedNextBase + nF := by
    have := eval_add_reg_reg ha2; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x2
  have hv2 : v2 = mem (vcfg.freedHeadBase + u) := by
    simp [Expr.eval, st6, st5, st4, st3, st2, st1, st0, startState] at he2; exact he2.symm
  subst v2
  obtain ⟨x3, v3, _, ha3, he3, h10, rfl⟩ := runs_seq_store h9
  have hx3 : x3 = vcfg.freedVertBase + nF := by
    have := eval_add_reg_reg ha3; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x3
  have hv3 : v3 = u := by simp [Expr.eval, st6, st5, st4, st3, st2, st1, st0, startState] at he3; exact he3.symm
  subst v3
  obtain ⟨x4, v4, _, ha4, he4, h11, rfl⟩ := runs_seq_store h10
  have hx4 : x4 = vcfg.freedHeadBase + u := by
    have := eval_add_reg_reg ha4; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x4
  have hv4 : v4 = nF + 1 := by
    have := eval_add_reg_const he4; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst v4
  obtain ⟨x5, v5, _, ha5, he5, h12, rfl⟩ := runs_seq_store h11
  have hx5 : x5 = vh + 7 := by
    have := eval_add_reg_const ha5; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x5
  have hv5 : v5 = nF + 1 := by
    have := eval_add_reg_const he5; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst v5
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h12
  refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega))) hev2)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev3)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev4)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st4, st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev5)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_reg (by simpa [st5, st4, st3, st2, st1, st0, startState] using freedHead_in_viewRW hu)) hev6)
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha1 he1 (freedCol_in_viewRW (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha2 he2 (freedNext_in_viewRW (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha3 he3 (freedVert_in_viewRW (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ha4 he4 (freedHead_in_viewRW hu))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ha5 he5 (hdr_in_viewRW (by omega)))
    (.ret _ _ _ trivial hevr))))))))))), ?_⟩
  -- Prove `ViewRawOk vh n m Δ cap nE nI nC (nF + 1)` on the 5-times updated memory
  set mem' := Function.update (Function.update (Function.update (Function.update (Function.update mem
    (vcfg.freedColBase + nF) c) (vcfg.freedNextBase + nF) (mem (vcfg.freedHeadBase + u)))
    (vcfg.freedVertBase + nF) u) (vcfg.freedHeadBase + u) (nF + 1)) (vh + 7) (nF + 1)
  have hmem_other : ∀ a, a ≠ vh + 7 → a ≠ vcfg.freedHeadBase + u → a ≠ vcfg.freedVertBase + nF →
      a ≠ vcfg.freedNextBase + nF → a ≠ vcfg.freedColBase + nF → mem' a = mem a := fun a h1 h2 h3 h4 h5 => by
    simp [mem', Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5]
  have hH := hv.hdr
  have hne_hdr : ∀ i, i < 18 → i ≠ 7 → mem' (vh + i) = mem (vh + i) := fun i hi hi7 =>
    hmem_other _ (by omega) (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
  change ViewRawOk vh n m Δ cap nE nI nC (nF + 1) mem'
  refine ⟨⟨?_, ?_, ?_, ?_, by simp [mem'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hv.nE_le, hv.nI_le, hv.nC_le, hnF, ?_, ?_, ?_, ?_⟩
  · rw [hne_hdr 2 (by omega) (by omega)]; exact hH.1
  · rw [hne_hdr 4 (by omega) (by omega)]; exact hH.2.1
  · rw [hne_hdr 5 (by omega) (by omega)]; exact hH.2.2.1
  · rw [hne_hdr 6 (by omega) (by omega)]; exact hH.2.2.2.1
  · rw [hne_hdr 8 (by omega) (by omega)]; exact hH.2.2.2.2.2.1
  · rw [hne_hdr 9 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.1
  · rw [hne_hdr 10 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.1
  · rw [hne_hdr 11 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 12 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 13 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 14 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 15 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 16 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hne_hdr 17 (by omega) (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro e' he'
    rw [hmem_other _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]
    exact hv.ovPhi_le e' he'
  · intro u' hu' c' hc1' hc2'
    have := view_slot_lt hu' hc1' hc2'
    rw [hmem_other _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]
    exact hv.ovInc_le u' hu' c' hc1' hc2'
  · intro u' hu'
    by_cases h : u' = u
    · subst u'
      have hne1 : vcfg.freedHeadBase + u ≠ vh + 7 := by dsimp only [vcfg, BipViewCfg.sequential]; omega
      dsimp only [mem', vcfg]
      rw [Function.update_of_ne hne1, Function.update_self]
    · rw [hmem_other _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
        (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
        (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
        (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
        (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]
      have := hv.fh_le u' hu'; omega
  · intro i hi
    by_cases h : i = nF
    · subst i
      have hfn : mem' (vcfg.freedNextBase + nF) = mem (vcfg.freedHeadBase + u) := by
        simp only [mem']
        rw [Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_self]
      have hfc : mem' (vcfg.freedColBase + nF) = c := by
        simp only [mem']
        rw [Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_of_ne (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
            Function.update_self]
      have hfh : mem (vcfg.freedHeadBase + u) ≤ nF := hv.fh_le u hu
      dsimp only [vcfg] at hfh hfn hfc ⊢; rw [hfn, hfc]; exact ⟨by omega, hc1, hc2⟩
    · have hi' : i < nF := by omega
      have hfn : mem' (vcfg.freedNextBase + i) = mem (vcfg.freedNextBase + i) :=
        hmem_other _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      have hfc : mem' (vcfg.freedColBase + i) = mem (vcfg.freedColBase + i) :=
        hmem_other _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
          (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
      obtain ⟨h1, h2, h3⟩ := hv.fn_le i hi'
      dsimp only [vcfg] at hfn hfc ⊢; rw [hfn, hfc]; exact ⟨by omega, h2, h3⟩

theorem footRuns_bipViewUncolor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fWriteSlot fPushFreed : ℕ} {vh n m Δ cap nE nI nC nF e u v oldC : ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_ws : p.procs[fWriteSlot]? = some bipViewWriteSlot)
    (hp_pf : p.procs[fPushFreed]? = some bipViewPushFreed)
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (he : e < m) (hu : u < n) (hv_lt : v < n) (hc1 : 1 ≤ oldC) (hc2 : oldC ≤ Δ)
    (hnE : nE + 1 ≤ cap) (hnI : nI + 2 ≤ 4 * cap) (hnF : nF + 2 ≤ 2 * cap)
    (hrun : Runs w p ω (bipViewUncolor fWriteSlot fPushFreed) (startState [vh, e, u, v, oldC] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (viewRW vh n m Δ cap)
      (bipViewUncolor fWriteSlot fPushFreed) (startState [vh, e, u, v, oldC] mem pos) o st' k ∧
    ∃ nE' nI', nE' ≤ nE + 1 ∧ nI' ≤ nI + 2 ∧
      ViewRawOk vh n m Δ cap nE' nI' nC (nF + 2) st'.mem := by
  unfold bipViewUncolor at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set W := viewRW vh n m Δ cap
  set st0 := startState [vh, e, u, v, oldC] mem pos
  obtain ⟨vΔ, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : vΔ = Δ := by have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.1] using this
  subst vΔ; set st1 := { st0 with regs := Function.update st0.regs 5 Δ }
  obtain ⟨opB, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hv2 : opB = vcfg.ovPhiBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, hv.hdr.2.2.2.2.2.1] using this
  subst opB; set st2 := { st1 with regs := Function.update st1.regs 6 vcfg.ovPhiBase }
  obtain ⟨meB, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have hv3 : meB = vcfg.modEdgesBase := by
    have := eval_load_reg_const hev3; simpa [st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.1] using this
  subst meB; set st3 := { st2 with regs := Function.update st2.regs 7 vcfg.modEdgesBase }
  obtain ⟨oiB, _, hev4, h5, rfl⟩ := runs_seq_assign h4
  have hv4 : oiB = vcfg.ovIncBase := by
    have := eval_load_reg_const hev4; simpa [st3, st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.1] using this
  subst oiB; set st4 := { st3 with regs := Function.update st3.regs 8 vcfg.ovIncBase }
  obtain ⟨miB, _, hev5, h6, rfl⟩ := runs_seq_assign h5
  have hv5 : miB = vcfg.modIncBase := by
    have := eval_load_reg_const hev5; simpa [st4, st3, st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.1] using this
  subst miB; set st5 := { st4 with regs := Function.update st4.regs 9 vcfg.modIncBase }
  -- Call 1: writeSlot(ovPhiBase, modEdgesBase, vh + 4, e, 1)
  obtain ⟨vs1, b1, o1, sc1, _, _, ha1, hp1, hb1, h7, rfl⟩ := runs_seq_call h6
  rw [hp_ws] at hp1; cases hp1
  have hvs1 : vs1 = [vcfg.ovPhiBase, vcfg.modEdgesBase, vh + 4, e, 1] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha1
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha5' := eval_const_eq ha5e
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1e ha2e ha3' ha4e ha5r
    rw [← ha1e, ← ha2e, ha3', ← ha4e, ha5', ← ha5r]
  subst vs1
  have hst5m : st5.mem = mem := rfl
  obtain ⟨hf1, hmem1, hslot1, hcnt1⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (ovPhi_in_viewRW he) (ovPhi_in_viewRW he) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega))
    (fun _ => by rw [hst5m, hv.hdr.2.1]; exact modEdges_in_viewRW (by omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb1
  rw [hst5m, hv.hdr.2.1] at hmem1 hcnt1
  have hv_1 := hv.update_ovPhi he (by omega) (fun _ => hnE) hmem1 hslot1 hcnt1
  set nE1 := if mem (vcfg.ovPhiBase + e) = 0 then nE + 1 else nE
  have hnE1 : nE1 ≤ nE + 1 := by dsimp only [nE1]; split_ifs <;> omega
  -- Call 2: writeSlot(ovIncBase, modIncBase, vh + 5, u * Δ + (oldC - 1), 1)
  obtain ⟨vs2, b2, o2, sc2, _, _, ha2, hp2, hb2, h8, rfl⟩ := runs_seq_call h7
  rw [hp_ws] at hp2; cases hp2
  have hvs2 : vs2 = [vcfg.ovIncBase, vcfg.modIncBase, vh + 5, u * Δ + (oldC - 1), 1] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha2
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha4' := eval_view_slot_expr ha4e
    have ha5' := eval_const_eq ha5e
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1e ha2e ha3' ha4' ha5r
    rw [← ha1e, ← ha2e, ha3', ha4', ha5', ← ha5r]
  subst vs2
  have hsu := view_slot_lt hu hc1 hc2
  obtain ⟨hf2, hmem2, hslot2, hcnt2⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (ovInc_in_viewRW hsu) (ovInc_in_viewRW hsu) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega)) (fun _ => by rw [hv_1.hdr.2.2.1]; exact modInc_in_viewRW (by omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb2
  rw [hv_1.hdr.2.2.1] at hmem2 hcnt2
  have hv_2 := hv_1.update_ovInc hsu (by omega) (fun _ => by omega) hmem2 hslot2 hcnt2
  set nI1 := if sc1.mem (vcfg.ovIncBase + (u * Δ + (oldC - 1))) = 0 then nI + 1 else nI
  have hnI1 : nI1 ≤ nI + 1 := by dsimp only [nI1]; split_ifs <;> omega
  -- Call 3: writeSlot(ovIncBase, modIncBase, vh + 5, v * Δ + (oldC - 1), 1)
  obtain ⟨vs3, b3, o3, sc3, _, _, ha3, hp3, hb3, h9, rfl⟩ := runs_seq_call h8
  rw [hp_ws] at hp3; cases hp3
  have hvs3 : vs3 = [vcfg.ovIncBase, vcfg.modIncBase, vh + 5, v * Δ + (oldC - 1), 1] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha3
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha4' := eval_view_slot_expr ha4e
    have ha5' := eval_const_eq ha5e
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1e ha2e ha3' ha4' ha5r
    rw [← ha1e, ← ha2e, ha3', ha4', ha5', ← ha5r]
  subst vs3
  have hsv := view_slot_lt hv_lt hc1 hc2
  obtain ⟨hf3, hmem3, hslot3, hcnt3⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (ovInc_in_viewRW hsv) (ovInc_in_viewRW hsv) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega)) (fun _ => by rw [hv_2.hdr.2.2.1]; exact modInc_in_viewRW (by omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb3
  rw [hv_2.hdr.2.2.1] at hmem3 hcnt3
  have hv_3 := hv_2.update_ovInc hsv (by omega) (fun _ => by omega) hmem3 hslot3 hcnt3
  set nI2 := if sc2.mem (vcfg.ovIncBase + (v * Δ + (oldC - 1))) = 0 then nI1 + 1 else nI1
  have hnI2 : nI2 ≤ nI + 2 := by dsimp only [nI2]; split_ifs <;> omega
  -- Call 4: pushFreed(vh, u, oldC)
  obtain ⟨vs4, b4, o4, sc4, _, _, ha4, hp4, hb4, h10, rfl⟩ := runs_seq_call h9
  rw [hp_pf] at hp4; cases hp4
  have hvs4 : vs4 = [vh, u, oldC] := by
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha4; exact ha4.symm
  subst hvs4
  obtain ⟨hf4, hv_4⟩ := footRuns_bipViewPushFreed hv_3 hu hc1 hc2 (by omega) hb4
  -- Call 5: pushFreed(vh, v, oldC)
  obtain ⟨vs5, b5, o5, sc5, _, _, ha5, hp5, hb5, h11, rfl⟩ := runs_seq_call h10
  rw [hp_pf] at hp5; cases hp5
  have hvs5 : vs5 = [vh, v, oldC] := by
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha5; exact ha5.symm
  subst hvs5
  obtain ⟨hf5, hv_5⟩ := footRuns_bipViewPushFreed hv_4 hv_lt hc1 hc2 (by omega) hb5
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h11
  refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega))) hev2)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev3)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev4)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st4, st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev5)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_ws hf1)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_ws hf2)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha3 hp_ws hf3)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha4 hp_pf hf4)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha5 hp_pf hf5)
    (.ret _ _ _ trivial hevr)))))))))), nE1, nI2, hnE1, hnI2, hv_5⟩

theorem footRuns_bipViewColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fWriteSlot : ℕ} {vh n m Δ cap nE nI nC nF e u v newC : ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_ws : p.procs[fWriteSlot]? = some bipViewWriteSlot)
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (he : e < m) (hu : u < n) (hv_lt : v < n) (hc1 : 1 ≤ newC) (hc2 : newC ≤ Δ)
    (hnE : nE + 1 ≤ cap) (hnI : nI + 2 ≤ 4 * cap)
    (hrun : Runs w p ω (bipViewColor fWriteSlot) (startState [vh, e, u, v, newC] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (viewRW vh n m Δ cap)
      (bipViewColor fWriteSlot) (startState [vh, e, u, v, newC] mem pos) o st' k ∧
    ∃ nE' nI', nE' ≤ nE + 1 ∧ nI' ≤ nI + 2 ∧
      ViewRawOk vh n m Δ cap nE' nI' nC nF st'.mem := by
  unfold bipViewColor at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set W := viewRW vh n m Δ cap
  set st0 := startState [vh, e, u, v, newC] mem pos
  obtain ⟨vΔ, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : vΔ = Δ := by have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.1] using this
  subst vΔ; set st1 := { st0 with regs := Function.update st0.regs 5 Δ }
  obtain ⟨opB, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hv2 : opB = vcfg.ovPhiBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, hv.hdr.2.2.2.2.2.1] using this
  subst opB; set st2 := { st1 with regs := Function.update st1.regs 6 vcfg.ovPhiBase }
  obtain ⟨meB, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have hv3 : meB = vcfg.modEdgesBase := by
    have := eval_load_reg_const hev3; simpa [st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.1] using this
  subst meB; set st3 := { st2 with regs := Function.update st2.regs 7 vcfg.modEdgesBase }
  obtain ⟨oiB, _, hev4, h5, rfl⟩ := runs_seq_assign h4
  have hv4 : oiB = vcfg.ovIncBase := by
    have := eval_load_reg_const hev4; simpa [st3, st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.1] using this
  subst oiB; set st4 := { st3 with regs := Function.update st3.regs 8 vcfg.ovIncBase }
  obtain ⟨miB, _, hev5, h6, rfl⟩ := runs_seq_assign h5
  have hv5 : miB = vcfg.modIncBase := by
    have := eval_load_reg_const hev5; simpa [st4, st3, st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.1] using this
  subst miB; set st5 := { st4 with regs := Function.update st4.regs 9 vcfg.modIncBase }
  -- Call 1: writeSlot(ovPhiBase, modEdgesBase, vh + 4, e, newC + 1)
  obtain ⟨vs1, b1, o1, sc1, _, _, ha1, hp1, hb1, h7, rfl⟩ := runs_seq_call h6
  rw [hp_ws] at hp1; cases hp1
  have hvs1 : vs1 = [vcfg.ovPhiBase, vcfg.modEdgesBase, vh + 4, e, newC + 1] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha1
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha5' := eval_add_reg_const ha5e
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1e ha2e ha3' ha4e ha5' ha5r
    rw [← ha1e, ← ha2e, ha3', ← ha4e, ha5', ← ha5r]
  subst vs1
  have hst5m : st5.mem = mem := rfl
  obtain ⟨hf1, hmem1, hslot1, hcnt1⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (ovPhi_in_viewRW he) (ovPhi_in_viewRW he) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega))
    (fun _ => by rw [hst5m, hv.hdr.2.1]; exact modEdges_in_viewRW (by omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb1
  rw [hst5m, hv.hdr.2.1] at hmem1 hcnt1
  have hv_1 := hv.update_ovPhi he (by omega) (fun _ => hnE) hmem1 hslot1 hcnt1
  set nE1 := if mem (vcfg.ovPhiBase + e) = 0 then nE + 1 else nE
  have hnE1 : nE1 ≤ nE + 1 := by dsimp only [nE1]; split_ifs <;> omega
  -- Call 2: writeSlot(ovIncBase, modIncBase, vh + 5, u * Δ + (newC - 1), e + 2)
  obtain ⟨vs2, b2, o2, sc2, _, _, ha2, hp2, hb2, h8, rfl⟩ := runs_seq_call h7
  rw [hp_ws] at hp2; cases hp2
  have hvs2 : vs2 = [vcfg.ovIncBase, vcfg.modIncBase, vh + 5, u * Δ + (newC - 1), e + 2] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha2
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha4' := eval_view_slot_expr ha4e
    have ha5' := eval_add_reg_const ha5e
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1e ha2e ha3' ha4' ha5' ha5r
    rw [← ha1e, ← ha2e, ha3', ha4', ha5', ← ha5r]
  subst vs2
  have hsu := view_slot_lt hu hc1 hc2
  obtain ⟨hf2, hmem2, hslot2, hcnt2⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (ovInc_in_viewRW hsu) (ovInc_in_viewRW hsu) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega)) (fun _ => by rw [hv_1.hdr.2.2.1]; exact modInc_in_viewRW (by omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb2
  rw [hv_1.hdr.2.2.1] at hmem2 hcnt2
  have hv_2 := hv_1.update_ovInc hsu (by omega) (fun _ => by omega) hmem2 hslot2 hcnt2
  set nI1 := if sc1.mem (vcfg.ovIncBase + (u * Δ + (newC - 1))) = 0 then nI + 1 else nI
  have hnI1 : nI1 ≤ nI + 1 := by dsimp only [nI1]; split_ifs <;> omega
  -- Call 3: writeSlot(ovIncBase, modIncBase, vh + 5, v * Δ + (newC - 1), e + 2)
  obtain ⟨vs3, b3, o3, sc3, _, _, ha3, hp3, hb3, h9, rfl⟩ := runs_seq_call h8
  rw [hp_ws] at hp3; cases hp3
  have hvs3 : vs3 = [vcfg.ovIncBase, vcfg.modIncBase, vh + 5, v * Δ + (newC - 1), e + 2] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha3
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha4' := eval_view_slot_expr ha4e
    have ha5' := eval_add_reg_const ha5e
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1e ha2e ha3' ha4' ha5' ha5r
    rw [← ha1e, ← ha2e, ha3', ha4', ha5', ← ha5r]
  subst vs3
  have hsv := view_slot_lt hv_lt hc1 hc2
  obtain ⟨hf3, hmem3, hslot3, hcnt3⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (ovInc_in_viewRW hsv) (ovInc_in_viewRW hsv) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega)) (fun _ => by rw [hv_2.hdr.2.2.1]; exact modInc_in_viewRW (by omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb3
  rw [hv_2.hdr.2.2.1] at hmem3 hcnt3
  have hv_3 := hv_2.update_ovInc hsv (by omega) (fun _ => by omega) hmem3 hslot3 hcnt3
  set nI2 := if sc2.mem (vcfg.ovIncBase + (v * Δ + (newC - 1))) = 0 then nI1 + 1 else nI1
  have hnI2 : nI2 ≤ nI + 2 := by dsimp only [nI2]; split_ifs <;> omega
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h9
  refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega))) hev2)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev3)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev4)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st4, st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev5)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_ws hf1)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_ws hf2)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha3 hp_ws hf3)
    (.ret _ _ _ trivial hevr)))))))), nE1, nI2, hnE1, hnI2, hv_3⟩

theorem footRuns_bipViewSetColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fGetEnds fViewGet fBaseGet fViewUncolor fViewColor fWriteSlot fPushFreed : ℕ}
    {h_base : Heap} {bh vh cap nE nI nC nF e newC tmp2 : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_ge : p.procs[fGetEnds]? = some bipBaseGetEnds)
    (hp_vg : p.procs[fViewGet]? = some (bipViewGetColor fBaseGet))
    (hp_bg : p.procs[fBaseGet]? = some bipBaseGetColor)
    (hp_vu : p.procs[fViewUncolor]? = some (bipViewUncolor fWriteSlot fPushFreed))
    (hp_vc : p.procs[fViewColor]? = some (bipViewColor fWriteSlot))
    (hp_ws : p.procs[fWriteSlot]? = some bipViewWriteSlot)
    (hp_pf : p.procs[fPushFreed]? = some bipViewPushFreed)
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (he : e < cfg.m) (hnewC : newC ≤ cfg.Δ)
    (hnE : nE + 2 ≤ cap) (hnI : nI + 4 ≤ 4 * cap) (hnF : nF + 2 ≤ 2 * cap)
    (htmp_disj_base : h_base tmp2 = none ∧ h_base (tmp2 + 1) = none)
    (htmp_disj_view : ¬viewRW vh cfg.n cfg.m cfg.Δ cap tmp2 ∧ ¬viewRW vh cfg.n cfg.m cfg.Δ cap (tmp2 + 1))
    (hrun : Runs w p ω (bipViewSetColor fGetEnds fViewGet fViewUncolor fViewColor)
      (startState [bh, vh, e, newC, tmp2] mem pos) o st' k) :
    FootRuns w p ω
      (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = tmp2 ∨ a = tmp2 + 1)
      (fun a => viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = tmp2 ∨ a = tmp2 + 1)
      (bipViewSetColor fGetEnds fViewGet fViewUncolor fViewColor)
      (startState [bh, vh, e, newC, tmp2] mem pos) o st' k ∧
    ∃ nE' nI' nF', nE' ≤ nE + 2 ∧ nI' ≤ nI + 4 ∧ nF' ≤ nF + 2 ∧
      ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE' nI' nC nF' st'.mem := by
  unfold bipViewSetColor at hrun ⊢
  set W : ℕ → Prop := fun a => viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = tmp2 ∨ a = tmp2 + 1
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ W a
  set st0 := startState [bh, vh, e, newC, tmp2] mem pos
  -- Call 1: oldC := fViewGet(bh, vh, e)
  obtain ⟨vs1, b1, o1, sc1, _, _, ha1, hp1, hb1, h2, rfl⟩ := runs_seq_call hrun
  rw [hp_vg] at hp1; cases hp1
  have hvs1 : vs1 = [bh, vh, e] := by simp [evalArgs, Expr.eval, st0, startState] at ha1; exact ha1.symm
  subst hvs1
  obtain ⟨hf1, holdC_le, hsc1_mem⟩ := footRuns_bipViewGetColor hp_bg hb hv he hb1
  set oldC := o1.value
  set st1 := { sc1 with regs := Function.update st0.regs 5 oldC }
  -- if oldC == newC { return 0 }
  rcases runs_seq_iff.mp h2 with ⟨vr, _, h2a, rfl, rfl⟩ | ⟨st2, _, _, h2a, h2b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h2a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_vg
        (hf1.mono (fun _ ha => ha.imp id Or.inl) (fun _ h => h.elim)))
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ trivial hevr))), nE, nI, nF, by omega, by omega, by omega, ?_⟩
      change ViewRawOk _ _ _ _ _ _ _ _ _ sc1.mem; rw [hsc1_mem]; exact hv
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h2a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      -- r := fGetEnds(bh, e, tmp2)
      obtain ⟨vs2, b2, o2, sc2, _, _, ha2, hp2, hb2, h3, rfl⟩ := runs_seq_call h2b
      rw [hp_ge] at hp2; cases hp2
      have hvs2 : vs2 = [bh, e, tmp2] := by
        simp [evalArgs, Expr.eval, st1, st0, startState] at ha2; exact ha2.symm
      subst hvs2
      have hb_sc1 : BaseRawOk h_base bh cfg sc1.mem := hsc1_mem ▸ hb
      obtain ⟨hf2, hu_lt, hv_lt⟩ := footRuns_bipBaseGetEnds (W := fun a => a = tmp2 ∨ a = tmp2 + 1)
        hb_sc1 he (Or.inl rfl) (Or.inr rfl)
        (fun a ha => by rcases ha with rfl | rfl; exact htmp_disj_base.1; exact htmp_disj_base.2) hb2
      have hsc2_view : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF sc2.mem :=
        hv.of_agree fun a hlo hhi => by
          have hmp := hf2.mem_preserves a (fun hw => by
            rcases hw with rfl | rfl
            · exact htmp_disj_view.1 ⟨hlo, hhi⟩
            · exact htmp_disj_view.2 ⟨hlo, hhi⟩)
          dsimp only [startState, st1] at hmp
          rw [hmp, hsc1_mem]
      set st2 := { sc2 with regs := Function.update st1.regs 6 o2.value }
      -- u := mem[tmp2]; v := mem[tmp2 + 1]; mem[tmp2] := 0; mem[tmp2 + 1] := 0
      obtain ⟨uv, _, hevu, h4, rfl⟩ := runs_seq_assign h3
      have huv : uv = sc2.mem tmp2 := by
        have := eval_load_reg_eq hevu; simpa [st2, st1, st0, startState] using this
      subst uv; set st3 := { st2 with regs := Function.update st2.regs 7 (sc2.mem tmp2) }
      obtain ⟨vv, _, hevv, h5, rfl⟩ := runs_seq_assign h4
      have hvv : vv = sc2.mem (tmp2 + 1) := by
        have := eval_load_reg_const hevv; simpa [st3, st2, st1, st0, startState] using this
      subst vv; set st4 := { st3 with regs := Function.update st3.regs 8 (sc2.mem (tmp2 + 1)) }
      obtain ⟨xz1, vz1, _, haz1, hez1, h6, rfl⟩ := runs_seq_store h5
      have hxz1 : xz1 = tmp2 := by simp [Expr.eval, st4, st3, st2, st1, st0, startState] at haz1; exact haz1.symm
      subst xz1
      obtain ⟨xz2, vz2, _, haz2, hez2, h7, rfl⟩ := runs_seq_store h6
      have hxz2 : xz2 = tmp2 + 1 := by
        have := eval_add_reg_const haz2; simpa [st4, st3, st2, st1, st0, startState] using this
      subst xz2
      set st5 := { st4 with mem := Function.update (Function.update sc2.mem tmp2 vz1) (tmp2 + 1) vz2 }
      have hst5_view : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF st5.mem :=
        hsc2_view.of_agree fun a hlo hhi => by
          have h1 : a ≠ tmp2 := fun h => htmp_disj_view.1 (h ▸ ⟨hlo, hhi⟩)
          have h2 : a ≠ tmp2 + 1 := fun h => htmp_disj_view.2 (h ▸ ⟨hlo, hhi⟩)
          simp [st5, Function.update_of_ne h2, Function.update_of_ne h1]
      -- if 0 < oldC { r := fViewUncolor(vh, e, u, v, oldC) }
      rcases runs_seq_iff.mp h7 with ⟨_, _, h7a, _, _⟩ | ⟨st6, _, _, h7a, h7b, rfl⟩
      · obtain ⟨vc1, _, _, hbr1, _⟩ := runs_cond_iff.mp h7a
        by_cases hvc1 : vc1 = 0
        · simp [hvc1] at hbr1; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr1; cases hno
        · simp [hvc1] at hbr1; obtain ⟨_, _, _, _, _, _, _, _, hno, _, _⟩ := runs_call_iff.mp hbr1; cases hno
      · obtain ⟨vc1, c1', hevc1, hbr1, rfl⟩ := runs_cond_iff.mp h7a
        have hstep1 : FootRuns w p ω R W
            (Stmt.cond (.bin .lt (.const 0) (.reg 5))
              (.call 6 fViewUncolor [.reg 1, .reg 2, .reg 7, .reg 8, .reg 5]) .nop)
            st5 .normal st6 ((Expr.bin .lt (.const 0) (.reg 5)).size + c1' + 1) ∧
            st6.regs = (if vc1 = 0 then st5.regs else Function.update st5.regs 6 (st6.regs 6)) ∧
            (∀ r, r ≠ 6 → st6.regs r = st5.regs r) ∧
            ∃ nE1 nI1 nF1, nE1 ≤ nE + 1 ∧ nI1 ≤ nI + 2 ∧ nF1 ≤ nF + 2 ∧
              ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE1 nI1 nC nF1 st6.mem := by
          by_cases hvc1 : vc1 = 0
          · simp [hvc1] at hbr1; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr1
            exact ⟨.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc1 ▸ hevc1) (.nop _),
              by simp [hvc1], fun _ _ => rfl, nE, nI, nF, by omega, by omega, by omega, hst5_view⟩
          · simp [hvc1] at hbr1
            have hold_pos : 0 < oldC := by
              have := (eval_lt_zero_iff hevc1).mp hvc1; simpa [st5, st4, st3, st2, st1] using this
            obtain ⟨vs3, b3, o3, sc3, _, ha3, hp3, hb3, _, rfl, rfl⟩ := runs_call_iff.mp hbr1
            rw [hp_vu] at hp3; cases hp3
            have hvs3 : vs3 = [vh, e, sc2.mem tmp2, sc2.mem (tmp2 + 1), oldC] := by
              simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha3; exact ha3.symm
            subst hvs3
            obtain ⟨hf3, nE1, nI1, hnE1, hnI1, hv_1⟩ := footRuns_bipViewUncolor hp_ws hp_pf
              hst5_view he hu_lt hv_lt hold_pos holdC_le (by omega) (by omega) hnF hb3
            refine ⟨.cond_true _ _ _ _ _ vc1 _ _ ⟨trivial, trivial⟩ hevc1 hvc1
              (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha3 hp_vu
                (hf3.mono (fun _ ha => Or.inr (Or.inl ha)) (fun _ ha => Or.inl ha))),
              by simp [hvc1], fun r hr => Function.update_of_ne hr _ _,
              nE1, nI1, nF + 2, hnE1, hnI1, le_rfl, hv_1⟩
        obtain ⟨hf_c1, _, hreg6, nE1, nI1, nF1, hnE1, hnI1, hnF1, hv_1⟩ := hstep1
        -- if 0 < newC { r := fViewColor(vh, e, u, v, newC) }
        rcases runs_seq_iff.mp h7b with ⟨_, _, h8a, _, _⟩ | ⟨st7, _, _, h8a, h8b, rfl⟩
        · obtain ⟨vc2, _, _, hbr2, _⟩ := runs_cond_iff.mp h8a
          by_cases hvc2 : vc2 = 0
          · simp [hvc2] at hbr2; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr2; cases hno
          · simp [hvc2] at hbr2; obtain ⟨_, _, _, _, _, _, _, _, hno, _, _⟩ := runs_call_iff.mp hbr2; cases hno
        · obtain ⟨vc2, c2', hevc2, hbr2, rfl⟩ := runs_cond_iff.mp h8a
          have hstep2 : FootRuns w p ω R W
              (Stmt.cond (.bin .lt (.const 0) (.reg 3))
                (.call 6 fViewColor [.reg 1, .reg 2, .reg 7, .reg 8, .reg 3]) .nop)
              st6 .normal st7 ((Expr.bin .lt (.const 0) (.reg 3)).size + c2' + 1) ∧
              ∃ nE2 nI2, nE2 ≤ nE1 + 1 ∧ nI2 ≤ nI1 + 2 ∧
                ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE2 nI2 nC nF1 st7.mem := by
            by_cases hvc2 : vc2 = 0
            · simp [hvc2] at hbr2; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr2
              exact ⟨.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc2 ▸ hevc2) (.nop _),
                nE1, nI1, by omega, by omega, hv_1⟩
            · simp [hvc2] at hbr2
              have hnew_pos : 0 < newC := by
                have := (eval_lt_zero_iff hevc2).mp hvc2
                rw [hreg6 3 (by omega)] at this; simpa [st5, st4, st3, st2, st1, st0, startState] using this
              obtain ⟨vs4, b4, o4, sc4, _, ha4, hp4, hb4, _, rfl, rfl⟩ := runs_call_iff.mp hbr2
              rw [hp_vc] at hp4; cases hp4
              have hvs4 : vs4 = [vh, e, sc2.mem tmp2, sc2.mem (tmp2 + 1), newC] := by
                simp only [evalArgs, Expr.eval, Option.some.injEq] at ha4
                rw [hreg6 1 (by omega), hreg6 2 (by omega), hreg6 7 (by omega),
                    hreg6 8 (by omega), hreg6 3 (by omega)] at ha4
                simpa [st5, st4, st3, st2, st1, st0, startState] using ha4.symm
              subst hvs4
              obtain ⟨hf4, nE2, nI2, hnE2, hnI2, hv_2⟩ := footRuns_bipViewColor hp_ws
                hv_1 he hu_lt hv_lt hnew_pos hnewC (by omega) (by omega) hb4
              exact ⟨.cond_true _ _ _ _ _ vc2 _ _ ⟨trivial, trivial⟩ hevc2 hvc2
                (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha4 hp_vc
                  (hf4.mono (fun _ ha => Or.inr (Or.inl ha)) (fun _ ha => Or.inl ha))),
                nE2, nI2, hnE2, hnI2, hv_2⟩
          obtain ⟨hf_c2, nE2, nI2, hnE2, hnI2, hv_2⟩ := hstep2
          obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h8b
          refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_vg
            (hf1.mono (fun _ ha => ha.imp id Or.inl) (fun _ h => h.elim)))
            (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
            (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_ge
              (hf2.mono (fun _ ha => Or.inl ha) (fun _ ha => Or.inr ha)))
            (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg (Or.inr (Or.inr (Or.inl (by simp [st0, startState]))))) hevu)
            (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (Or.inr (Or.inr (by simp [st0, startState]))))) hevv)
            (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ trivial trivial haz1 hez1 (Or.inr (Or.inl rfl)))
            (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial haz2 hez2 (Or.inr (Or.inr rfl)))
            (.seq_norm _ _ _ _ _ _ _ _ hf_c1
            (.seq_norm _ _ _ _ _ _ _ _ hf_c2
            (.ret _ _ _ trivial hevr))))))))),
            nE2, nI2, nF1, by omega, by omega, hnF1, hv_2⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

theorem footRuns_bipViewPeekFreed {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {vh n m Δ cap nE nI nC nF u : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem) (hu : u < n)
    (hrun : Runs w p ω bipViewPeekFreed (startState [vh, u] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (fun _ => False)
      bipViewPeekFreed (startState [vh, u] mem pos) o st' k ∧
    o.value ≤ Δ ∧ (0 < o.value → 0 < mem ((BipViewCfg.sequential vh n m Δ cap).freedHeadBase + u)) ∧
    st'.mem = mem := by
  unfold bipViewPeekFreed at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set R := viewRW vh n m Δ cap
  set st0 := startState [vh, u] mem pos
  obtain ⟨fhB, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have h1 : fhB = vcfg.freedHeadBase := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h1; set st1 := { st0 with regs := Function.update st0.regs 2 vcfg.freedHeadBase }
  obtain ⟨hd, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have h2v : hd = mem (vcfg.freedHeadBase + u) := by
    have := eval_load_reg_reg hev2; simpa [st1, st0, startState] using this
  subst h2v; set st2 := { st1 with regs := Function.update st1.regs 3 (mem (vcfg.freedHeadBase + u)) }
  have hr1 : Expr.ReadsIn w st0 R (.load (.bin .add (.reg 0) (.const 14))) :=
    readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))
  have hr2 : Expr.ReadsIn w st1 R (.load (.bin .add (.reg 2) (.reg 1))) :=
    readsIn_load_reg_reg (by simpa [st1, st0, startState] using freedHead_in_viewRW hu)
  rcases runs_seq_iff.mp h3 with ⟨vr, _, h3a, rfl, rfl⟩ | ⟨st3, _, _, h3a, h3b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h3a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      have hvr : vr = 0 := eval_const_eq hevr
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ trivial hevr)))), by simp [Outcome.value, hvr], by simp [Outcome.value, hvr], rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h3a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      have hhd_nz : mem (vcfg.freedHeadBase + u) ≠ 0 :=
        fun h0 => ((eval_eq_zero_iff hevc).mpr (by simpa [st2] using h0)) hvc
      obtain ⟨fcB, _, hev3, h4, rfl⟩ := runs_seq_assign h3b
      have h3v : fcB = vcfg.freedColBase := by
        have := eval_load_reg_const hev3; simpa [st2, st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.2.1] using this
      subst h3v; set st3 := { st2 with regs := Function.update st2.regs 4 vcfg.freedColBase }
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h4
      have hhd_le : mem (vcfg.freedHeadBase + u) ≤ nF := hv.fh_le u hu
      have hfc_eval : ∀ x, Expr.eval w st3 (.bin .add (.reg 4) (.bin .sub (.reg 3) (.const 1))) = some x →
          x = vcfg.freedColBase + (mem (vcfg.freedHeadBase + u) - 1) := fun x hx => by
        obtain ⟨a, b, ha, hb', hxv⟩ := eval_bin_eq hx
        have hbv := eval_sub_reg_const hb'
        simp [Expr.eval, st3, st2, st1, st0, startState] at ha hbv
        rw [hxv, ← ha, hbv]; rfl
      have hvr : vr = mem (vcfg.freedColBase + (mem (vcfg.freedHeadBase + u) - 1)) := by
        obtain ⟨x, hx, hvx⟩ := eval_load_eq hevr; rw [hvx, hfc_eval x hx]; rfl
      have hcol : mem (vcfg.freedNextBase + (mem (vcfg.freedHeadBase + u) - 1)) ≤ nF ∧
          1 ≤ mem (vcfg.freedColBase + (mem (vcfg.freedHeadBase + u) - 1)) ∧
          mem (vcfg.freedColBase + (mem (vcfg.freedHeadBase + u) - 1)) ≤ Δ :=
        hv.fn_le (mem (vcfg.freedHeadBase + u) - 1) (by omega)
      have hr4 : Expr.ReadsIn w st3 R (.load (.bin .add (.reg 4) (.bin .sub (.reg 3) (.const 1)))) :=
        ⟨⟨trivial, ⟨trivial, trivial⟩⟩, fun x hx => by
          rw [hfc_eval x hx]; exact freedCol_in_viewRW (by have := hv.nF_le; omega)⟩
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev3)
        (.ret _ _ _ hr4 hevr)))), by simp only [Outcome.value]; rw [hvr]; exact hcol.2.2, fun _ => by omega, rfl⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

theorem footRuns_bipViewPopFreed {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {vh n m Δ cap nE nI nC nF u : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem) (hu : u < n)
    (hhd_pos : 0 < mem ((BipViewCfg.sequential vh n m Δ cap).freedHeadBase + u))
    (hrun : Runs w p ω bipViewPopFreed (startState [vh, u] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (viewRW vh n m Δ cap)
      bipViewPopFreed (startState [vh, u] mem pos) o st' k ∧
    ViewRawOk vh n m Δ cap nE nI nC nF st'.mem ∧
    o.value ≤ Δ ∧ (0 < o.value → 0 < st'.mem ((BipViewCfg.sequential vh n m Δ cap).freedHeadBase + u)) := by
  unfold bipViewPopFreed at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set W := viewRW vh n m Δ cap
  set st0 := startState [vh, u] mem pos
  obtain ⟨fhB, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have h1 : fhB = vcfg.freedHeadBase := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h1; set st1 := { st0 with regs := Function.update st0.regs 2 vcfg.freedHeadBase }
  obtain ⟨fnB, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have h2v : fnB = vcfg.freedNextBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h2v; set st2 := { st1 with regs := Function.update st1.regs 3 vcfg.freedNextBase }
  obtain ⟨hd, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have h3v : hd = mem (vcfg.freedHeadBase + u) := by
    have := eval_load_reg_reg hev3; simpa [st2, st1, st0, startState] using this
  subst h3v; set st3 := { st2 with regs := Function.update st2.regs 4 (mem (vcfg.freedHeadBase + u)) }
  have hhd_le : mem (vcfg.freedHeadBase + u) ≤ nF := hv.fh_le u hu
  have hhd_pos' : 0 < mem (vcfg.freedHeadBase + u) := hhd_pos
  obtain ⟨nxt, _, hev4, h5, rfl⟩ := runs_seq_assign h4
  have hfn_eval : ∀ x, Expr.eval w st3 (.bin .add (.reg 3) (.bin .sub (.reg 4) (.const 1))) = some x →
      x = vcfg.freedNextBase + (mem (vcfg.freedHeadBase + u) - 1) := fun x hx => by
    obtain ⟨a, b, ha, hb', hxv⟩ := eval_bin_eq hx
    have hbv := eval_sub_reg_const hb'
    simp [Expr.eval, st3, st2, st1, st0, startState] at ha hbv
    rw [hxv, ← ha, hbv]; rfl
  have h4v : nxt = mem (vcfg.freedNextBase + (mem (vcfg.freedHeadBase + u) - 1)) := by
    obtain ⟨x, hx, hvx⟩ := eval_load_eq hev4; rw [hvx, hfn_eval x hx]; rfl
  subst nxt
  set nxtVal := mem (vcfg.freedNextBase + (mem (vcfg.freedHeadBase + u) - 1))
  set st4 := { st3 with regs := Function.update st3.regs 5 nxtVal }
  obtain ⟨xs, vs, _, has, hes, h6, rfl⟩ := runs_seq_store h5
  have hxs : xs = vcfg.freedHeadBase + u := by
    have := eval_add_reg_reg has; simpa [st4, st3, st2, st1, st0, startState] using this
  subst xs
  have hvs : vs = nxtVal := by simp [Expr.eval, st4, st3, st2, st1, st0, startState] at hes; exact hes.symm
  subst vs
  set st5 := { st4 with mem := Function.update mem (vcfg.freedHeadBase + u) nxtVal }
  have hnxt_le : nxtVal ≤ nF := (hv.fn_le (mem (vcfg.freedHeadBase + u) - 1) (by omega)).1
  have hv_5 : ViewRawOk vh n m Δ cap nE nI nC nF st5.mem := by
    have hH := hv.hdr
    have hne : ∀ a, a ≠ vcfg.freedHeadBase + u → st5.mem a = mem a := fun a h => Function.update_of_ne h _ _
    have hne_hdr : ∀ i, i < 18 → st5.mem (vh + i) = mem (vh + i) := fun i hi =>
      hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hv.nE_le, hv.nI_le, hv.nC_le, hv.nF_le, ?_, ?_, ?_, ?_⟩
    · rw [hne_hdr 2 (by omega)]; exact hH.1
    · rw [hne_hdr 4 (by omega)]; exact hH.2.1
    · rw [hne_hdr 5 (by omega)]; exact hH.2.2.1
    · rw [hne_hdr 6 (by omega)]; exact hH.2.2.2.1
    · rw [hne_hdr 7 (by omega)]; exact hH.2.2.2.2.1
    · rw [hne_hdr 8 (by omega)]; exact hH.2.2.2.2.2.1
    · rw [hne_hdr 9 (by omega)]; exact hH.2.2.2.2.2.2.1
    · rw [hne_hdr 10 (by omega)]; exact hH.2.2.2.2.2.2.2.1
    · rw [hne_hdr 11 (by omega)]; exact hH.2.2.2.2.2.2.2.2.1
    · rw [hne_hdr 12 (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.1
    · rw [hne_hdr 13 (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.1
    · rw [hne_hdr 14 (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hne_hdr 15 (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hne_hdr 16 (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hne_hdr 17 (by omega)]; exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · intro e' he'; rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]; exact hv.ovPhi_le e' he'
    · intro u' hu' c hc1 hc2
      have := view_slot_lt hu' hc1 hc2
      rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]; exact hv.ovInc_le u' hu' c hc1 hc2
    · intro u' hu'
      by_cases h : u' = u
      · subst h; dsimp only [st5, vcfg]; rw [Function.update_self]; exact hnxt_le
      · rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]; exact hv.fh_le u' hu'
    · intro i hi
      rw [hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega),
          hne _ (by dsimp only [vcfg, BipViewCfg.sequential]; omega)]
      exact hv.fn_le i hi
  have hr4 : Expr.ReadsIn w st3 W (.load (.bin .add (.reg 3) (.bin .sub (.reg 4) (.const 1)))) :=
    ⟨⟨trivial, ⟨trivial, trivial⟩⟩, fun x hx => by
      rw [hfn_eval x hx]; exact freedNext_in_viewRW (by have := hv.nF_le; omega)⟩
  rcases runs_seq_iff.mp h6 with ⟨vr, _, h6a, rfl, rfl⟩ | ⟨st6, _, _, h6a, h6b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h6a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      have hvr : vr = 0 := eval_const_eq hevr
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega))) hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_reg (by simpa [st2, st1, st0, startState] using freedHead_in_viewRW hu)) hev3)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr4 hev4)
        (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has hes (freedHead_in_viewRW hu))
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ trivial hevr))))))), hv_5, by simp [Outcome.value, hvr], by simp [Outcome.value, hvr]⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h6a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      have hnxt_nz : nxtVal ≠ 0 :=
        fun h0 => ((eval_eq_zero_iff hevc).mpr (by simpa [st5, st4] using h0)) hvc
      obtain ⟨fcB, _, hev5, h7, rfl⟩ := runs_seq_assign h6b
      have h5v : fcB = vcfg.freedColBase := by
        have h : fcB = st5.mem (st5.regs 0 + 15) := eval_load_reg_const hev5
        have hfcB : st5.mem (vh + 15) = vcfg.freedColBase := hv_5.hdr.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hr0 : st5.regs 0 = vh := by simp [st5, st4, st3, st2, st1, st0, startState]
        rw [hr0, hfcB] at h; exact h
      subst fcB; set st6 := { st5 with regs := Function.update st5.regs 6 vcfg.freedColBase }
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h7
      have hfc_eval : ∀ x, Expr.eval w st6 (.bin .add (.reg 6) (.bin .sub (.reg 5) (.const 1))) = some x →
          x = vcfg.freedColBase + (nxtVal - 1) := fun x hx => by
        obtain ⟨a, b, ha, hb', hxv⟩ := eval_bin_eq hx
        have hbv := eval_sub_reg_const hb'
        simp [Expr.eval, st6, st5, st4, st3, st2, st1, st0, startState] at ha hbv
        rw [hxv, ← ha, hbv]; rfl
      have hvr : vr = st5.mem (vcfg.freedColBase + (nxtVal - 1)) := by
        obtain ⟨x, hx, hvx⟩ := eval_load_eq hevr; rw [hvx, hfc_eval x hx]; rfl
      have hcol : st5.mem (vcfg.freedNextBase + (nxtVal - 1)) ≤ nF ∧
          1 ≤ st5.mem (vcfg.freedColBase + (nxtVal - 1)) ∧
          st5.mem (vcfg.freedColBase + (nxtVal - 1)) ≤ Δ :=
        hv_5.fn_le (nxtVal - 1) (by omega)
      have hr6 : Expr.ReadsIn w st6 W (.load (.bin .add (.reg 6) (.bin .sub (.reg 5) (.const 1)))) :=
        ⟨⟨trivial, ⟨trivial, trivial⟩⟩, fun x hx => by
          rw [hfc_eval x hx]; exact freedCol_in_viewRW (by have := hv.nF_le; omega)⟩
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega))) hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_reg (by simpa [st2, st1, st0, startState] using freedHead_in_viewRW hu)) hev3)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr4 hev4)
        (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has hes (freedHead_in_viewRW hu))
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st5, st4, st3, st2, st1, st0, startState] using hdr_in_viewRW (by omega))) hev5)
        (.ret _ _ _ hr6 hevr))))))), hv_5, by simp only [Outcome.value]; rw [hvr]; exact hcol.2.2,
        fun _ => by dsimp only [st5, vcfg]; rw [Function.update_self]; omega⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

theorem footRuns_bipViewScanFreed {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fPeekF fPopF fEdgeOfColor fBaseEOC : ℕ}
    {h_base : Heap} {bh vh cap nE nI nC nF u : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_pk : p.procs[fPeekF]? = some bipViewPeekFreed)
    (hp_pp : p.procs[fPopF]? = some bipViewPopFreed)
    (hp_ec : p.procs[fEdgeOfColor]? = some (bipViewEdgeOfColor fBaseEOC))
    (hp_be : p.procs[fBaseEOC]? = some bipBaseEdgeOfColor)
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hdisj : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hu : u < cfg.n)
    (hrun : Runs w p ω (bipViewScanFreed fPeekF fPopF fEdgeOfColor) (startState [bh, vh, u] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a)
      (viewRW vh cfg.n cfg.m cfg.Δ cap)
      (bipViewScanFreed fPeekF fPopF fEdgeOfColor) (startState [bh, vh, u] mem pos) o st' k ∧
    ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF st'.mem ∧
    o.value ≤ cfg.Δ := by
  unfold bipViewScanFreed at hrun ⊢
  set W := viewRW vh cfg.n cfg.m cfg.Δ cap
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ W a
  set vcfg := BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, u] mem pos
  obtain ⟨vs1, b1, o1, sc1, _, _, ha1, hp1, hb1, h2, rfl⟩ := runs_seq_call hrun
  rw [hp_pk] at hp1; cases hp1
  have hvs1 : vs1 = [vh, u] := by simp [evalArgs, Expr.eval, st0, startState] at ha1; exact ha1.symm
  subst hvs1
  obtain ⟨hf1, ho1_le, ho1_hd, hsc1_mem⟩ := footRuns_bipViewPeekFreed hv hu hb1
  set st1 := { sc1 with regs := Function.update st0.regs 3 o1.value }
  set loopBody : Stmt :=
    .seq (.call 4 fEdgeOfColor [.reg 0, .reg 1, .reg 2, .reg 3])
      (.seq (.cond (.bin .eq (.reg 4) (.const 0)) (.ret (.reg 3)) .nop)
        (.call 3 fPopF [.reg 1, .reg 2]))
  have hInv : ∀ st, (st.regs 0 = bh ∧ st.regs 1 = vh ∧ st.regs 2 = u ∧
      st.regs 3 ≤ cfg.Δ ∧ (0 < st.regs 3 → 0 < st.mem (vcfg.freedHeadBase + u)) ∧
      BaseRawOk h_base bh cfg st.mem ∧
      ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF st.mem) →
      ∀ {c' o' st''}, Runs w p ω (.loop (.bin .lt (.const 0) (.reg 3)) loopBody) st o' st'' c' →
      FootRuns w p ω R W (.loop (.bin .lt (.const 0) (.reg 3)) loopBody) st o' st'' c' ∧
      (ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF st''.mem ∧
        (∀ r, o' = .returned r → r ≤ cfg.Δ)) := by
    intro st hI c' o' st'' hloop
    exact footRuns_loop (R := R) (W := W) (e := .bin .lt (.const 0) (.reg 3)) (body := loopBody)
      (Inv := fun s => s.regs 0 = bh ∧ s.regs 1 = vh ∧ s.regs 2 = u ∧
        s.regs 3 ≤ cfg.Δ ∧ (0 < s.regs 3 → 0 < s.mem (vcfg.freedHeadBase + u)) ∧
        BaseRawOk h_base bh cfg s.mem ∧
        ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF s.mem)
      (Post := fun oo ss => ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF ss.mem ∧
        (∀ r, oo = .returned r → r ≤ cfg.Δ))
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun s hs _ => ⟨hs.2.2.2.2.2.2, fun _ h => by cases h⟩)
      (fun s v oo ss cc hs hev hvnz hbd => by
        obtain ⟨hr0, hr1, hr2, hc_le, hhd_pos, hb_s, hv_s⟩ := hs
        have hc_pos : 0 < s.regs 3 := (eval_lt_zero_iff hev).mp hvnz
        obtain ⟨vse, be, oe, sce, _, _, hae, hpe, hbe, hbd2, rfl⟩ := runs_seq_call hbd
        rw [hp_ec] at hpe; cases hpe
        have hvse : vse = [bh, vh, u, s.regs 3] := by
          simp [evalArgs, Expr.eval, hr0, hr1, hr2] at hae; exact hae.symm
        subst hvse
        obtain ⟨hfe, _, hsce_mem⟩ := footRuns_bipViewEdgeOfColor hp_be hb_s hv_s hu (by omega) hc_le hbe
        set s1 := { sce with regs := Function.update s.regs 4 oe.value }
        rcases runs_seq_iff.mp hbd2 with ⟨vr, _, hca, rfl, rfl⟩ | ⟨s2, _, _, hca, hcb, rfl⟩
        · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp hca
          by_cases hvc : vc = 0
          · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
          · simp [hvc] at hbr
            obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
            have hvr : vr = s.regs 3 := by simp [Expr.eval, s1] at hevr; exact hevr.symm
            refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae hp_ec
              (hfe.mono (fun _ ha => ha) (fun _ h => h.elim)))
              (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
                (.ret _ _ _ trivial hevr))),
              fun r hr => by
                cases hr
                exact ⟨by change ViewRawOk _ _ _ _ _ _ _ _ _ sce.mem; rw [hsce_mem]; exact hv_s,
                  fun r' hr' => by cases hr'; omega⟩,
              fun h => by cases h⟩
        · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp hca
          by_cases hvc : vc = 0
          · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
            obtain ⟨vsp, bp, op, scp, _, hap, hpp, hbp, rfl, rfl, rfl⟩ := runs_call_iff.mp hcb
            rw [hp_pp] at hpp; cases hpp
            have hvsp : vsp = [vh, u] := by
              simp [evalArgs, Expr.eval, s1, hr1, hr2] at hap; exact hap.symm
            subst hvsp
            have hv_s1 : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF sce.mem := hsce_mem ▸ hv_s
            have hhd_s1 : 0 < sce.mem (vcfg.freedHeadBase + u) := hsce_mem ▸ hhd_pos hc_pos
            obtain ⟨hfp, hv_p, hop_le, hop_hd⟩ := footRuns_bipViewPopFreed hv_s1 hu hhd_s1 hbp
            have hb_p : BaseRawOk h_base bh cfg scp.mem :=
              hb_s.of_in (by
                intro a v hav
                have hnotW : ¬W a := fun hwa => by rw [hdisj a hwa] at hav; cases hav
                have hmp := hfp.mem_preserves a hnotW
                dsimp only [startState, s1] at hmp
                rw [hmp, hsce_mem]; exact hb_s.h_in a v hav)
            refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae hp_ec
              (hfe.mono (fun _ ha => ha) (fun _ h => h.elim)))
              (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
              (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hap hp_pp
                (hfp.mono (fun _ ha => Or.inr ha) (fun _ ha => ha)))),
              (fun _ h => nomatch h),
              fun _ => ⟨by simp [s1, hr0], by simp [s1, hr1], by simp [s1, hr2],
                by simp [hop_le], by simp; exact hop_hd, hb_p, hv_p⟩⟩
          · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno)
      hI hloop
  have hI1 : st1.regs 0 = bh ∧ st1.regs 1 = vh ∧ st1.regs 2 = u ∧
      st1.regs 3 ≤ cfg.Δ ∧ (0 < st1.regs 3 → 0 < st1.mem (vcfg.freedHeadBase + u)) ∧
      BaseRawOk h_base bh cfg st1.mem ∧
      ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF st1.mem :=
    ⟨by simp [st1, st0, startState], by simp [st1, st0, startState], by simp [st1, st0, startState],
      by simpa [st1] using ho1_le,
      by simp only [st1, Function.update_self]; rw [hsc1_mem]; exact ho1_hd,
      by change BaseRawOk _ _ _ sc1.mem; rw [hsc1_mem]; exact hb,
      by change ViewRawOk _ _ _ _ _ _ _ _ _ sc1.mem; rw [hsc1_mem]; exact hv⟩
  rcases runs_seq_iff.mp h2 with ⟨vr, _, h2a, rfl, rfl⟩ | ⟨st2, _, _, h2a, h2b, rfl⟩
  · obtain ⟨hfl, hv', hret⟩ := hInv st1 hI1 h2a
    exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_pk
      (hf1.mono (fun _ ha => Or.inr ha) (fun _ h => h.elim)))
      (.seq_ret _ _ _ _ _ _ hfl), hv', by simp [Outcome.value, hret vr rfl]⟩
  · obtain ⟨hfl, hv', _⟩ := hInv st1 hI1 h2a
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h2b
    have hvr : vr = 0 := eval_const_eq hevr
    exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_pk
      (hf1.mono (fun _ ha => Or.inr ha) (fun _ h => h.elim)))
      (.seq_norm _ _ _ _ _ _ _ _ hfl (.ret _ _ _ trivial hevr)), hv', by simp [Outcome.value, hvr]⟩

theorem footRuns_bipViewPeekCur {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {vh n m Δ cap nE nI nC nF u : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem) (hu : u < n)
    (hrun : Runs w p ω bipViewPeekCur (startState [vh, u] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (fun _ => False)
      bipViewPeekCur (startState [vh, u] mem pos) o st' k ∧
    o.value = mem ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) ∧ st'.mem = mem := by
  unfold bipViewPeekCur at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set st0 := startState [vh, u] mem pos
  obtain ⟨cb, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have h1 : cb = vcfg.cursorBase := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.1] using this
  subst h1; set st1 := { st0 with regs := Function.update st0.regs 2 vcfg.cursorBase }
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h2
  have hvr : vr = mem (vcfg.cursorBase + u) := by
    have := eval_load_reg_reg hevr; simpa [st1, st0, startState] using this
  exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
    (.ret _ _ _ (readsIn_load_reg_reg (by simpa [st1, st0, startState] using cursor_in_viewRW hu)) hevr),
    by simp [Outcome.value, hvr], rfl⟩

theorem footRuns_bipViewAdvCur {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fWriteSlot : ℕ} {vh n m Δ cap nE nI nC nF u cur : ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_ws : p.procs[fWriteSlot]? = some bipViewWriteSlot)
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem) (hu : u < n)
    (hcur : mem ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) = cur)
    (hnC : cur = 0 → nC + 1 ≤ 2 * cap)
    (hrun : Runs w p ω (bipViewAdvCur fWriteSlot) (startState [vh, u, cur] mem pos) o st' k) :
    FootRuns w p ω (viewRW vh n m Δ cap) (viewRW vh n m Δ cap)
      (bipViewAdvCur fWriteSlot) (startState [vh, u, cur] mem pos) o st' k ∧
    ViewRawOk vh n m Δ cap nE nI (if cur = 0 then nC + 1 else nC) nF st'.mem ∧
    st'.mem ((BipViewCfg.sequential vh n m Δ cap).cursorBase + u) = cur + 1 ∧
    o.value = cur + 1 := by
  unfold bipViewAdvCur at hrun ⊢
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  set W := viewRW vh n m Δ cap
  set st0 := startState [vh, u, cur] mem pos
  obtain ⟨cB, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have h1 : cB = vcfg.cursorBase := by
    have := eval_load_reg_const hev1; simpa [st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.1] using this
  subst h1; set st1 := { st0 with regs := Function.update st0.regs 3 vcfg.cursorBase }
  obtain ⟨mcB, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have h2v : mcB = vcfg.modCurBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, hv.hdr.2.2.2.2.2.2.2.2.2.2.1] using this
  subst h2v; set st2 := { st1 with regs := Function.update st1.regs 4 vcfg.modCurBase }
  obtain ⟨vs, b, o1, sc1, _, _, ha1, hp1, hb1, h4, rfl⟩ := runs_seq_call h3
  rw [hp_ws] at hp1; cases hp1
  have hvs : vs = [vcfg.cursorBase, vcfg.modCurBase, vh + 6, u, cur + 1] := by
    obtain ⟨a1, _, ha1e, ha1r, rfl⟩ := evalArgs_cons ha1
    obtain ⟨a2, _, ha2e, ha2r, rfl⟩ := evalArgs_cons ha1r
    obtain ⟨a3, _, ha3e, ha3r, rfl⟩ := evalArgs_cons ha2r
    obtain ⟨a4, _, ha4e, ha4r, rfl⟩ := evalArgs_cons ha3r
    obtain ⟨a5, _, ha5e, ha5r, rfl⟩ := evalArgs_cons ha4r
    have ha3' := eval_add_reg_const ha3e
    have ha5' := eval_add_reg_const ha5e
    simp [evalArgs, Expr.eval, st2, st1, st0, startState] at ha1e ha2e ha3' ha4e ha5' ha5r
    rw [← ha1e, ← ha2e, ha3', ← ha4e, ha5', ← ha5r]
  subst vs
  have hst2m : st2.mem = mem := rfl
  obtain ⟨hf1, hmem1, hslot1, hcnt1⟩ := footRuns_bipViewWriteSlot (R := W) (W := W)
    (cursor_in_viewRW hu) (cursor_in_viewRW hu) (fun _ => hdr_in_viewRW (by omega))
    (fun _ => hdr_in_viewRW (by omega))
    (fun h0 => by rw [hst2m, hv.hdr.2.2.2.1]; exact modCur_in_viewRW (by have := hnC (hcur ▸ h0); omega))
    (by dsimp only [vcfg, BipViewCfg.sequential]; omega) hb1
  rw [hst2m, hv.hdr.2.2.2.1] at hmem1 hcnt1
  have hv_1 := hv.update_cursor hu (fun h0 => hnC (hcur ▸ h0)) hmem1 hcnt1
  rw [hcur] at hv_1
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h4
  have hvr : vr = cur + 1 := by
    have := eval_add_reg_const hevr; simpa [st2, st1, st0, startState] using this
  exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState] using hdr_in_viewRW (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState] using hdr_in_viewRW (by omega))) hev2)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_ws hf1)
    (.ret _ _ _ ⟨trivial, trivial⟩ hevr))), hv_1, hslot1, by simp [Outcome.value, hvr]⟩

theorem footRuns_bipViewScanCur {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fPeekC fAdvC fWriteSlot fMissLen fMissAt fEdgeOfColor fBaseEOC : ℕ}
    {h_base : Heap} {bh vh cap nE nI nC nF u : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_pc : p.procs[fPeekC]? = some bipViewPeekCur)
    (hp_ac : p.procs[fAdvC]? = some (bipViewAdvCur fWriteSlot))
    (hp_ws : p.procs[fWriteSlot]? = some bipViewWriteSlot)
    (hp_ml : p.procs[fMissLen]? = some bipBaseFrozenMissLen)
    (hp_ma : p.procs[fMissAt]? = some bipBaseFrozenMissAt)
    (hp_ec : p.procs[fEdgeOfColor]? = some (bipViewEdgeOfColor fBaseEOC))
    (hp_be : p.procs[fBaseEOC]? = some bipBaseEdgeOfColor)
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hdisj : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hu : u < cfg.n) (hnC : nC + 1 ≤ 2 * cap)
    (hrun : Runs w p ω (bipViewScanCur fPeekC fAdvC fMissLen fMissAt fEdgeOfColor)
      (startState [bh, vh, u] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a)
      (viewRW vh cfg.n cfg.m cfg.Δ cap)
      (bipViewScanCur fPeekC fAdvC fMissLen fMissAt fEdgeOfColor)
      (startState [bh, vh, u] mem pos) o st' k ∧
    ∃ nC', nC' ≤ nC + 1 ∧ ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF st'.mem ∧
    o.value ≤ cfg.Δ := by
  unfold bipViewScanCur at hrun ⊢
  set W := viewRW vh cfg.n cfg.m cfg.Δ cap
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ W a
  set vcfg := BipViewCfg.sequential vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, u] mem pos
  obtain ⟨vs1, b1, o1, sc1, _, _, ha1, hp1, hb1, h2, rfl⟩ := runs_seq_call hrun
  rw [hp_pc] at hp1; cases hp1
  have hvs1 : vs1 = [vh, u] := by simp [evalArgs, Expr.eval, st0, startState] at ha1; exact ha1.symm
  subst hvs1
  obtain ⟨hf1, hcur0, hsc1_mem⟩ := footRuns_bipViewPeekCur hv hu hb1
  set st1 := { sc1 with regs := Function.update st0.regs 3 o1.value }
  obtain ⟨vs2, b2, o2, sc2, _, _, ha2, hp2, hb2, h3, rfl⟩ := runs_seq_call h2
  rw [hp_ml] at hp2; cases hp2
  have hvs2 : vs2 = [bh, u] := by simp [evalArgs, Expr.eval, st1, st0, startState] at ha2; exact ha2.symm
  subst hvs2
  have hb1' : BaseRawOk h_base bh cfg sc1.mem := hsc1_mem ▸ hb
  obtain ⟨hf2, hlen0, hsc2_mem⟩ := footRuns_bipBaseFrozenMissLen hb1' hu hb2
  set st2 := { sc2 with regs := Function.update st1.regs 4 o2.value }
  -- Loop invariant tracks exact `nC'` with `(s.regs 3 = 0 → nC' = nC)` and `nC' ≤ nC + 1`.
  set loopBody : Stmt :=
    .seq (.call 5 fMissAt [.reg 0, .reg 2, .reg 3])
      (.seq (.call 6 fEdgeOfColor [.reg 0, .reg 1, .reg 2, .reg 5])
        (.seq (.cond (.bin .eq (.reg 6) (.const 0)) (.ret (.reg 5)) .nop)
          (.call 3 fAdvC [.reg 1, .reg 2, .reg 3])))
  have hInv : ∀ st, (st.regs 0 = bh ∧ st.regs 1 = vh ∧ st.regs 2 = u ∧
      st.mem (vcfg.cursorBase + u) = st.regs 3 ∧
      st.regs 4 = (if st.mem (cfg.vsCfg.addrBase + u) = 0 then 0 else st.mem (st.mem (cfg.vsCfg.addrBase + u))) ∧
      BaseRawOk h_base bh cfg st.mem ∧
      ∃ nC', nC' ≤ nC + 1 ∧ (st.regs 3 = 0 → nC' = nC) ∧
        ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF st.mem) →
      ∀ {c' o' st''}, Runs w p ω (.loop (.bin .lt (.reg 3) (.reg 4)) loopBody) st o' st'' c' →
      FootRuns w p ω R W (.loop (.bin .lt (.reg 3) (.reg 4)) loopBody) st o' st'' c' ∧
      (∃ nC', nC' ≤ nC + 1 ∧ ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF st''.mem ∧
        (∀ r, o' = .returned r → r ≤ cfg.Δ)) := by
    intro st hI c' o' st'' hloop
    exact footRuns_loop (R := R) (W := W) (e := .bin .lt (.reg 3) (.reg 4)) (body := loopBody)
      (Inv := fun s => s.regs 0 = bh ∧ s.regs 1 = vh ∧ s.regs 2 = u ∧
        s.mem (vcfg.cursorBase + u) = s.regs 3 ∧
        s.regs 4 = (if s.mem (cfg.vsCfg.addrBase + u) = 0 then 0 else s.mem (s.mem (cfg.vsCfg.addrBase + u))) ∧
        BaseRawOk h_base bh cfg s.mem ∧
        ∃ nC', nC' ≤ nC + 1 ∧ (s.regs 3 = 0 → nC' = nC) ∧
          ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF s.mem)
      (Post := fun oo ss => ∃ nC', nC' ≤ nC + 1 ∧
        ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF ss.mem ∧
        (∀ r, oo = .returned r → r ≤ cfg.Δ))
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun s hs _ => by
        obtain ⟨_, _, _, _, _, _, nC', hnC', _, hv'⟩ := hs
        exact ⟨nC', hnC', hv', fun _ h => by cases h⟩)
      (fun s v oo ss cc hs hev hvnz hbd => by
        obtain ⟨hr0, hr1, hr2, hcur_eq, hlen_eq, hb_s, nC', hnC'_le, hnC'_zero, hv_s⟩ := hs
        have hlt_len : s.regs 3 < s.regs 4 := (eval_lt_reg_reg_iff hev).mp hvnz
        have hbnz : s.mem (cfg.vsCfg.addrBase + u) ≠ 0 := by
          intro h0; rw [h0] at hlen_eq; simp at hlen_eq; omega
        have hcur_lt : s.regs 3 < s.mem (s.mem (cfg.vsCfg.addrBase + u)) := by
          simp only [hbnz, ↓reduceIte] at hlen_eq; omega
        -- c := fMissAt(bh, u, cur)
        obtain ⟨vsm, bm, om, scm, _, _, ham, hpm, hbm, hbd2, rfl⟩ := runs_seq_call hbd
        rw [hp_ma] at hpm; cases hpm
        have hvsm : vsm = [bh, u, s.regs 3] := by
          simp [evalArgs, Expr.eval, hr0, hr2] at ham; exact ham.symm
        subst hvsm
        obtain ⟨hfm, hc1, hc2, hscm_mem⟩ := footRuns_bipBaseFrozenMissAt hb_s hu hbnz hcur_lt hbm
        set s1 := { scm with regs := Function.update s.regs 5 om.value }
        -- occ := fEdgeOfColor(bh, vh, u, c)
        obtain ⟨vse, be, oe, sce, _, _, hae, hpe, hbe, hbd3, rfl⟩ := runs_seq_call hbd2
        rw [hp_ec] at hpe; cases hpe
        have hvse : vse = [bh, vh, u, om.value] := by
          simp [evalArgs, Expr.eval, s1, hr0, hr1, hr2] at hae; exact hae.symm
        subst hvse
        have hb_s1 : BaseRawOk h_base bh cfg scm.mem := hscm_mem ▸ hb_s
        have hv_s1 : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF scm.mem := hscm_mem ▸ hv_s
        obtain ⟨hfe, _, hsce_mem⟩ := footRuns_bipViewEdgeOfColor hp_be hb_s1 hv_s1 hu (by omega) hc2 hbe
        set s2 := { sce with regs := Function.update s1.regs 6 oe.value }
        rcases runs_seq_iff.mp hbd3 with ⟨vr, _, hca, rfl, rfl⟩ | ⟨s3, _, _, hca, hcb, rfl⟩
        · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp hca
          by_cases hvc : vc = 0
          · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
          · simp [hvc] at hbr
            obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
            have hvr : vr = om.value := by simp [Expr.eval, s2, s1] at hevr; exact hevr.symm
            refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ham hp_ma
              (hfm.mono (fun _ ha => Or.inl ha) (fun _ h => h.elim)))
              (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae hp_ec
                (hfe.mono (fun _ ha => ha) (fun _ h => h.elim)))
              (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
                (.ret _ _ _ trivial hevr)))),
              fun r hr => by
                cases hr
                exact ⟨nC', hnC'_le, by change ViewRawOk _ _ _ _ _ _ _ _ _ sce.mem; rw [hsce_mem, hscm_mem]; exact hv_s,
                  fun r' hr' => by cases hr'; omega⟩,
              fun h => by cases h⟩
        · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp hca
          by_cases hvc : vc = 0
          · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
            obtain ⟨vsa, ba, oa, sca, _, haa, hpa, hba, rfl, rfl, rfl⟩ := runs_call_iff.mp hcb
            rw [hp_ac] at hpa; cases hpa
            have hvsa : vsa = [vh, u, s.regs 3] := by
              simp [evalArgs, Expr.eval, s2, s1, hr1, hr2] at haa; exact haa.symm
            subst hvsa
            have hv_s2 : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF sce.mem := hsce_mem ▸ hv_s1
            have hcur_s2 : sce.mem (vcfg.cursorBase + u) = s.regs 3 := by rw [hsce_mem, hscm_mem, hcur_eq]
            obtain ⟨hfa, hv_a, hcur_a, hoa_eq⟩ := footRuns_bipViewAdvCur hp_ws hv_s2 hu hcur_s2
              (fun h0 => by rw [hnC'_zero h0]; exact hnC) hba
            have hbase_ag : ∀ a, h_base a ≠ none → sca.mem a = s.mem a := fun a ha => by
              have hnotW : ¬W a := fun hwa => ha (hdisj a hwa)
              have hmp := hfa.mem_preserves a hnotW
              dsimp only [startState, s2] at hmp
              rw [hmp, hsce_mem, hscm_mem]
            have hb_a : BaseRawOk h_base bh cfg sca.mem :=
              hb_s.of_in (fun a v hav => by rw [hbase_ag a (by simp [hav])]; exact hb_s.h_in a v hav)
            have hlen_a : s.regs 4 = (if sca.mem (cfg.vsCfg.addrBase + u) = 0 then 0
                else sca.mem (sca.mem (cfg.vsCfg.addrBase + u))) := by
              have ha1 := hbase_ag (cfg.vsCfg.addrBase + u) (hb_s.vs_u u hu).1
              have ha2 := hbase_ag (s.mem (cfg.vsCfg.addrBase + u)) ((hb_s.vs_u u hu).2 hbnz).1
              rw [ha1, ha2, hlen_eq]
            refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ham hp_ma
              (hfm.mono (fun _ ha => Or.inl ha) (fun _ h => h.elim)))
              (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae hp_ec
                (hfe.mono (fun _ ha => ha) (fun _ h => h.elim)))
              (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
              (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) haa hp_ac
                (hfa.mono (fun _ ha => Or.inr ha) (fun _ ha => ha))))),
              (fun _ h => nomatch h),
              fun _ => ⟨by simp [s2, s1, hr0], by simp [s2, s1, hr1], by simp [s2, s1, hr2],
                by dsimp only [vcfg]; simp [hoa_eq, hcur_a], by simp [s2, s1, hlen_a], hb_a,
                if s.regs 3 = 0 then nC' + 1 else nC',
                (by split_ifs with h0
                    · rw [hnC'_zero h0]
                    · exact hnC'_le),
                by simp [hoa_eq], hv_a⟩⟩
          · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno)
      hI hloop
  have hI2 : st2.regs 0 = bh ∧ st2.regs 1 = vh ∧ st2.regs 2 = u ∧
      st2.mem (vcfg.cursorBase + u) = st2.regs 3 ∧
      st2.regs 4 = (if st2.mem (cfg.vsCfg.addrBase + u) = 0 then 0 else st2.mem (st2.mem (cfg.vsCfg.addrBase + u))) ∧
      BaseRawOk h_base bh cfg st2.mem ∧
      ∃ nC', nC' ≤ nC + 1 ∧ (st2.regs 3 = 0 → nC' = nC) ∧
        ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF st2.mem :=
    ⟨by simp [st2, st1, st0, startState], by simp [st2, st1, st0, startState], by simp [st2, st1, st0, startState],
      by simp [st2, st1, hsc2_mem, hsc1_mem, hcur0]; rfl,
      by simp [st2, hsc2_mem, hlen0],
      by change BaseRawOk _ _ _ sc2.mem; rw [hsc2_mem, hsc1_mem]; exact hb,
      nC, by omega, fun _ => rfl, by change ViewRawOk _ _ _ _ _ _ _ _ _ sc2.mem; rw [hsc2_mem, hsc1_mem]; exact hv⟩
  rcases runs_seq_iff.mp h3 with ⟨vr, _, h3a, rfl, rfl⟩ | ⟨st3, _, _, h3a, h3b, rfl⟩
  · obtain ⟨hfl, nC', hnC', hv', hret⟩ := hInv st2 hI2 h3a
    exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_pc
      (hf1.mono (fun _ ha => Or.inr ha) (fun _ h => h.elim)))
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_ml
        (hf2.mono (fun _ ha => Or.inl ha) (fun _ h => h.elim)))
      (.seq_ret _ _ _ _ _ _ hfl)), nC', hnC', hv', by simp [Outcome.value, hret vr rfl]⟩
  · obtain ⟨hfl, nC', hnC', hv', _⟩ := hInv st2 hI2 h3a
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h3b
    have hvr : vr = 0 := eval_const_eq hevr
    exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_pc
      (hf1.mono (fun _ ha => Or.inr ha) (fun _ h => h.elim)))
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_ml
        (hf2.mono (fun _ ha => Or.inl ha) (fun _ h => h.elim)))
      (.seq_norm _ _ _ _ _ _ _ _ hfl (.ret _ _ _ trivial hevr))), nC', hnC', hv', by simp [Outcome.value, hvr]⟩

theorem footRuns_bipViewMissingColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fScanFreed fScanCur fPeekF fPopF fPeekC fAdvC fWriteSlot fMissLen fMissAt fEdgeOfColor fBaseEOC : ℕ}
    {h_base : Heap} {bh vh cap nE nI nC nF u : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hp_sf : p.procs[fScanFreed]? = some (bipViewScanFreed fPeekF fPopF fEdgeOfColor))
    (hp_sc : p.procs[fScanCur]? = some (bipViewScanCur fPeekC fAdvC fMissLen fMissAt fEdgeOfColor))
    (hp_pk : p.procs[fPeekF]? = some bipViewPeekFreed)
    (hp_pp : p.procs[fPopF]? = some bipViewPopFreed)
    (hp_pc : p.procs[fPeekC]? = some bipViewPeekCur)
    (hp_ac : p.procs[fAdvC]? = some (bipViewAdvCur fWriteSlot))
    (hp_ws : p.procs[fWriteSlot]? = some bipViewWriteSlot)
    (hp_ml : p.procs[fMissLen]? = some bipBaseFrozenMissLen)
    (hp_ma : p.procs[fMissAt]? = some bipBaseFrozenMissAt)
    (hp_ec : p.procs[fEdgeOfColor]? = some (bipViewEdgeOfColor fBaseEOC))
    (hp_be : p.procs[fBaseEOC]? = some bipBaseEdgeOfColor)
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hdisj : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hu : u < cfg.n) (hnC : nC + 1 ≤ 2 * cap)
    (hrun : Runs w p ω (bipViewMissingColor fScanFreed fScanCur) (startState [bh, vh, u] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a)
      (viewRW vh cfg.n cfg.m cfg.Δ cap)
      (bipViewMissingColor fScanFreed fScanCur) (startState [bh, vh, u] mem pos) o st' k ∧
    ∃ nC', nC' ≤ nC + 1 ∧ ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC' nF st'.mem ∧
    o.value ≤ cfg.Δ := by
  unfold bipViewMissingColor at hrun ⊢
  set W := viewRW vh cfg.n cfg.m cfg.Δ cap
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ W a
  set st0 := startState [bh, vh, u] mem pos
  obtain ⟨vs1, b1, o1, sc1, _, _, ha1, hp1, hb1, h2, rfl⟩ := runs_seq_call hrun
  rw [hp_sf] at hp1; cases hp1
  have hvs1 : vs1 = [bh, vh, u] := by simp [evalArgs, Expr.eval, st0, startState] at ha1; exact ha1.symm
  subst hvs1
  obtain ⟨hf1, hv1, ho1_le⟩ := footRuns_bipViewScanFreed hp_pk hp_pp hp_ec hp_be hb hv hdisj hu hb1
  set st1 := { sc1 with regs := Function.update st0.regs 3 o1.value }
  rcases runs_seq_iff.mp h2 with ⟨vr, _, h2a, rfl, rfl⟩ | ⟨st2, _, _, h2a, h2b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h2a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      obtain ⟨vr2, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      have hvr : vr = o1.value := by simp [Expr.eval, st1] at hevr; exact hevr.symm
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_sf hf1)
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ trivial hevr))), nC, by omega, hv1, by simp only [Outcome.value]; rw [hvr]; exact ho1_le⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h2a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      obtain ⟨vs2, b2, o2, sc2, _, _, ha2, hp2, hb2, h3, rfl⟩ := runs_seq_call h2b
      rw [hp_sc] at hp2; cases hp2
      have hvs2 : vs2 = [bh, vh, u] := by simp [evalArgs, Expr.eval, st1, st0, startState] at ha2; exact ha2.symm
      subst hvs2
      have hb1' : BaseRawOk h_base bh cfg sc1.mem :=
        hb.of_in (fun a v hav => by
          rw [hf1.mem_preserves a (fun hwa => by rw [hdisj a hwa] at hav; cases hav)]
          exact hb.h_in a v hav)
      obtain ⟨hf2, nC', hnC', hv2, ho2_le⟩ :=
        footRuns_bipViewScanCur hp_pc hp_ac hp_ws hp_ml hp_ma hp_ec hp_be hb1' hv1 hdisj hu hnC hb2
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h3
      have hvr : vr = o2.value := by simp [Expr.eval] at hevr; exact hevr.symm
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_sf hf1)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
        (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_sc hf2)
        (.ret _ _ _ trivial hevr))), nC', hnC', hv2, by simp only [Outcome.value]; rw [hvr]; exact ho2_le⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

end Sec3

end Vizing
