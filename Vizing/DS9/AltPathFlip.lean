module

public import Vizing.DS9.AltPathProg

/-!
# Verification of 1-pass zero-scratch alternating-path flipping (`altPathFlip`)

Proves `altPathFlip_omeets` for the 1-pass zero-scratch alternating-path flip procedure
`altPathFlip` defined in `Vizing/DS9/AltPathProg.lean`:

* Updates `coloringDS w cH cfg G χ ds` to `coloringDS w cH cfg G (flipPath χ a b P) ds'` where
  `P = G.maxAltPath cfg.κ χ a b x0`, maintaining `coloringDS` at every intermediate step via the
  hole invariant `altFlipState`.
* Writes `(G.maxAltPathEnd cfg.κ χ a b x0, P.length)` into `outBuf[0..1]` and returns
  `G.maxAltPathEnd cfg.κ χ a b x0`.
* Preserves all non-`φ'` dictionary entries (`DictPreservesNonPhi ds ds'`).
* Runs in `3500 * |P| + 1900` oracle time (`O(|P| + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-- Loop invariant for the 1-pass zero-scratch `altPathFlip` `while 0 < r` loop. -/
private structure FlipLoopInv (cfg : ColoringCfg) (P vs : List ℕ) (ds0 : DictState)
    (c₁ c₂ k prevE xv prevCol curCol rv : ℕ) (dsCur : DictState) : Prop where
  k_ge : 1 ≤ k
  k_le : k ≤ P.length
  prevE_eq : prevE = P.getD (k - 1) 0
  x_eq : xv = vs.getD k 0
  x_lt : xv < cfg.n
  prevCol_eq : prevCol = if (k - 1) % 2 = 0 then c₁ else c₂
  curCol_eq : curCol = if k % 2 = 0 then c₁ else c₂
  rv_eq : rv = if k < P.length then P.getD k 0 + 1 else 0
  pres : DictPreservesNonPhi ds0 dsCur

/-- Shared continuation proof for `altPathFlip` when `P ≠ []` and the starting color pair is
`(c₁, c₂)` (either `(a, b)` or `(b, a)`). -/
private theorem altPathFlip_nonempty_body {w : ℕ} {dp : RDictProcs}
    {p : Program} {fEdgeOfColor fOtherEnd fColSet : ℕ}
    (hw : 15 < 2 ^ w) (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((colSetSpec w).withCost fun _ _ => 1650))
    {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {cH x0 a b outBuf v0 v1 c₁ c₂ : ℕ} {ds : DictState} {P vs : List ℕ}
    (hproper : G.IsPartialColoring cfg.κ χ) (hW : ColoringWordOk w cfg)
    (hE : G.edges = Finset.range cfg.m)
    (_hx0 : x0 < cfg.n) (ha1 : 1 ≤ a) (ha2 : a ≤ cfg.κ) (hb1 : 1 ≤ b) (hb2 : b ≤ cfg.κ) (hab : a ≠ b)
    (hP_eq : P = G.maxAltPath cfg.κ χ a b x0)
    (hy_eq : G.maxAltPathEnd cfg.κ χ a b x0 = G.maxAltPathEnd cfg.κ χ a b x0)
    (hP_spec : G.IsMaxAltPathFrom cfg.κ χ a b x0 (G.maxAltPathEnd cfg.κ χ a b x0) P)
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0)
    (hlast : vs.getLast? = some (G.maxAltPathEnd cfg.κ χ a b x0)) (hvs_nd : vs.Nodup)
    (hP_ne : P ≠ []) (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    {z : ℤ} (hz : (3500 * P.length + 1780 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, x0, a, b, outBuf, P[0]'(List.length_pos_iff.mpr hP_ne) + 1,
      c₁, c₂, 0, 0, 0, 0, 0, 0, 0], v < 2 ^ w) :
    let hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    let sTail : Stmt :=
      (Stmt.cond (Expr.bin BinOp.eq (Expr.reg 5) (Expr.const 0))
        (Stmt.store (Expr.reg 4) (Expr.reg 1) ;;
         Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.const 0) ;;
         Stmt.ret (Expr.reg 1)) Stmt.nop) ;;
      Stmt.assign 8 (Expr.bin BinOp.sub (Expr.reg 5) (Expr.const 1)) ;;
      Stmt.call 9 fOtherEnd [Expr.reg 0, Expr.reg 8, Expr.reg 1] ;;
      Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 8, Expr.const 0] ;;
      Stmt.assign 11 (Expr.const 1) ;;
      Stmt.call 5 fEdgeOfColor [Expr.reg 0, Expr.reg 9, Expr.reg 7] ;;
      Stmt.loop (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 5))
        (Stmt.assign 12 (Expr.bin BinOp.sub (Expr.reg 5) (Expr.const 1)) ;;
         Stmt.call 13 fOtherEnd [Expr.reg 0, Expr.reg 12, Expr.reg 9] ;;
         Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 12, Expr.const 0] ;;
         Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 8, Expr.reg 7] ;;
         Stmt.assign 8 (Expr.reg 12) ;;
         Stmt.assign 9 (Expr.reg 13) ;;
         Stmt.assign 14 (Expr.reg 6) ;;
         Stmt.assign 6 (Expr.reg 7) ;;
         Stmt.assign 7 (Expr.reg 14) ;;
         Stmt.assign 11 (Expr.bin BinOp.add (Expr.reg 11) (Expr.const 1)) ;;
         Stmt.call 5 fEdgeOfColor [Expr.reg 0, Expr.reg 9, Expr.reg 7]) ;;
      Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 8, Expr.reg 7] ;;
      Stmt.store (Expr.reg 4) (Expr.reg 9) ;;
      Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.reg 11) ;;
      Stmt.ret (Expr.reg 9)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "x0", "a", "b", "outBuf", "r", "prevCol", "curCol", "prevE", "x", "dummy", "len",
        "eNext", "xNext", "tmp"]
      [cH, x0, a, b, outBuf, P[0]'hP_pos + 1, c₁, c₂, 0, 0, 0, 0, 0, 0, 0] ds z
      [outBuf ↦ v0, outBuf + 1 ↦ v1, coloringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (outBuf_1 : ℕ),
          ⌜[cH, x0, a, b, outBuf] = [cH_1, x0, a, b, outBuf_1] ∧
            o.value = G.maxAltPathEnd cfg.κ χ a b x0 ∧ DictPreservesNonPhi ds ds'⌝ *
          coloringDS w cH_1 cfg G (flipPath χ a b P) ds' *
          (outBuf_1 ↦ o.value) * (outBuf_1 + 1 ↦ P.length)) := by
  intro hP_pos sTail
  have hnd : P.Nodup := hP_spec.1.1.nodup
  have hP_len_le : P.length ≤ cfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hm_lt : cfg.m < 2 ^ w := hW.m_lt
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  have he0_lt : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
  have hx0_mem : x0 ∈ G.ends P[0] := by
    have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _
  have hc1_bounds : 1 ≤ c₁ ∧ c₁ ≤ cfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_bounds : 1 ≤ c₂ ∧ c₂ ≤ cfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  -- `P[0] + 1 == 0` is closed automatically by `sep_step`; step into `else`:
  sep_step
  sep_step; sep_step
  sep_step from (cfg, G, χ, ds) with hend0 hx1_lt hx1_ne
  have hx1_eq : x = vs[1]'(by rw [hwalk.length_eq]; omega) := by
    have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; rw [hend0] at hs
    exact Sym2.congr_right.mp hs
  have hx1_getD : x = vs.getD 1 0 := by
    rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hx1_eq
  sep_step from (cfg, G, χ)
  have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
  simp only [↓reduceIte, ← altFlipState_one (a := a) (b := b) (by omega : 1 ≤ P.length)]
  sep_step
  have hc2_1 : 1 ≤ c₂ := hc2_bounds.1; have hc2_2 : c₂ ≤ cfg.κ := hc2_bounds.2
  sep_step from (cfg, G, altFlipState χ a b P 1) with hr1_0 hr1_some
  have hq1 := altFlipState_query_at_k hproper hP_spec hab hc12 hwalk hlast hvs_nd halt
    (k := 1) le_rfl (by omega)
  have hr1_eq : r = (if 1 < P.length then P.getD 1 0 + 1 else 0) := by
    by_cases h1 : 1 < P.length
    · simp only [h1, ↓reduceIte, List.getD_eq_getElem P 0 h1]
      have hq := hq1.1 h1
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at hq
      exact (hr1_some P[1]).mpr ⟨hq.1, hx1_eq ▸ hq.2.1, hq.2.2⟩
    · simp only [h1, ↓reduceIte]
      have h1_eq : 1 = P.length := by omega
      have hq := hq1.2 h1_eq
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at hq
      exact hr1_0.mpr (hx1_eq ▸ hq)
  -- Main `while 0 < r` loop
  sep_while
    (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × DictState × ℕ × ℕ × ℕ × ℕ) =>
      let k := s.1; let prevE := s.2.1; let xv := s.2.2.1
      let prevCol := s.2.2.2.1; let curCol := s.2.2.2.2.1; let rv := s.2.2.2.2.2.1
      let dsCur := s.2.2.2.2.2.2.1
      let dtmp := s.2.2.2.2.2.2.2.1; let eN := s.2.2.2.2.2.2.2.2.1
      let xN := s.2.2.2.2.2.2.2.2.2.1; let tv := s.2.2.2.2.2.2.2.2.2.2
      ⟨[cH, x0, a, b, outBuf, rv, prevCol, curCol, prevE, xv, dtmp, k, eN, xN, tv],
        dsCur,
        FlipLoopInv cfg P vs ds c₁ c₂ k prevE xv prevCol curCol rv dsCur,
        3500 * (P.length - k) + 1700,
        [coloringDS w cH cfg G (altFlipState χ a b P k) dsCur, outBuf ↦ v0, outBuf + 1 ↦ v1]⟩)
    (fun s => P.length - s.1)
    from (1, P[0]'hP_pos, x, c₁, c₂, r, ds_1, dummy, 0, 0, 0)
    with ⟨k, prevE, xv, prevCol, curCol, rv, dsCur, dtmp, eN, xN, tv⟩
  · -- Loop body: `0 < rv` implies `k < P.length`
    have hk1 := hinv.k_ge; have hk2 := hinv.k_le
    have hk_lt : k < P.length := by
      by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
    have hrv_eq : rv = P[k]'hk_lt + 1 := by
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this
      rwa [List.getD_eq_getElem P 0 hk_lt] at this
    have hprevE_eq : prevE = P[k - 1]'(by omega) := by
      have := hinv.prevE_eq; rwa [List.getD_eq_getElem P 0 (by omega)] at this
    have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
      have := hinv.x_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
    have hek_lt : P[k]'hk_lt < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step k hk_lt).1)
    have heprev_lt : P[k - 1]'(by omega) < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step (k - 1) (by omega)).1)
    have hxk_mem : xv ∈ G.ends P[k] := by
      rw [hxv_eq]; exact (hwalk.step k hk_lt).2 ▸ Sym2.mem_mk_left _ _
    have hcur1 : 1 ≤ curCol := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur2 : curCol ≤ cfg.κ := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hprev1 : 1 ≤ prevCol := by rw [hinv.prevCol_eq]; split_ifs <;> omega
    have hprev2 : prevCol ≤ cfg.κ := by rw [hinv.prevCol_eq]; split_ifs <;> omega
    -- Step `eNext := rv - 1`, `xNext := fOtherEnd(cH, eNext, xv)`
    sep_step; rw [hrv_eq]; simp only [Nat.add_sub_cancel]
    sep_step from (cfg, G, altFlipState χ a b P k, dsCur) with hend_k hxN_lt hxN_ne
    have hxN_eq : xNext = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
      have hs := (hwalk.step k hk_lt).2; rw [hxv_eq] at hend_k; rw [hend_k] at hs
      exact Sym2.congr_right.mp hs
    have hxN_getD : xNext = vs.getD (k + 1) 0 := by
      rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hxN_eq
    -- Uncolor `P[k]`
    sep_step from (cfg, G, altFlipState χ a b P k)
    have hpres_u : DictPreservesNonPhi dsCur ds_2 := by assumption
    simp only [↓reduceIte]
    -- Recolor `prevE = P[k - 1]` to `curCol`, landing in `altFlipState χ a b P (k + 1)`
    have hstep_eq : Function.update (Function.update (altFlipState χ a b P k) P[k] none)
          prevE (some curCol) = altFlipState χ a b P (k + 1) := by
      rw [hprevE_eq, hinv.curCol_eq]; exact altFlipState_step hnd hc12 halt hk1 hk_lt
    have hnone_prev : Function.update (altFlipState χ a b P k) P[k] none prevE = none := by
      have hne_pk : prevE ≠ P[k] := by
        rw [hprevE_eq]; intro heq
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k, hk_lt⟩) heq)
        dsimp at this; omega
      rw [Function.update_of_ne hne_pk, hprevE_eq]
      have hc_k : 1 ≤ k ∧ k ≤ P.length := ⟨hk1, hk2⟩
      simp only [altFlipState, hc_k, and_self, ↓reduceDIte, Function.update_self]
    have hproper_k1 : G.IsPartialColoring cfg.κ (altFlipState χ a b P (k + 1)) :=
      altFlipState_proper hproper hP_spec hab (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
        (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) (by omega) (by omega)
    have hmiss_prev : 1 ≤ curCol →
        Function.update (altFlipState χ a b P k) P[k] none prevE ≠ some curCol →
        ∀ z ∈ G.ends prevE, curCol ∈ G.miss cfg.κ (Function.update (altFlipState χ a b P k) P[k] none) z :=
      fun _ _ => miss_of_update_some_proper (hstep_eq.symm ▸ hproper_k1)
        (hprevE_eq ▸ (hwalk.step (k - 1) (by omega)).1) hnone_prev
    have hprevE_lt : prevE < cfg.m := hprevE_eq ▸ heprev_lt
    sep_step from (cfg, G, Function.update (altFlipState χ a b P k) P[k] none)
    have hpres_c : DictPreservesNonPhi ds_2 ds_3 := by assumption
    simp only [show curCol ≠ 0 by omega, ↓reduceIte, hstep_eq]
    -- Swap registers & increment `len`, then probe `fEdgeOfColor(cH, xNext, prevCol)`
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from (cfg, G, altFlipState χ a b P (k + 1))
    have hr2_0 : r_1 = 0 ↔ prevCol ∈ G.miss cfg.κ (altFlipState χ a b P (k + 1)) xNext := by assumption
    have hr2_some : ∀ e, r_1 = e + 1 ↔ e ∈ G.edges ∧ xNext ∈ G.ends e ∧
        altFlipState χ a b P (k + 1) e = some prevCol := by assumption
    have hprevCol_next : prevCol = if (k + 1) % 2 = 0 then c₁ else c₂ := by
      rw [hinv.prevCol_eq]
      by_cases hp : (k - 1) % 2 = 0
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]
      · have hp1 : (k + 1) % 2 = 1 := by omega
        simp only [hp, hp1, one_ne_zero, ↓reduceIte]
    have hcurCol_next : curCol = if k % 2 = 0 then c₁ else c₂ := hinv.curCol_eq
    have hq_next := altFlipState_query_at_k hproper hP_spec hab hc12 hwalk hlast hvs_nd halt
      (k := k + 1) (by omega) (by omega)
    have hr2_eq : r_1 = (if k + 1 < P.length then P.getD (k + 1) 0 + 1 else 0) := by
      by_cases hk1_lt : k + 1 < P.length
      · simp only [hk1_lt, ↓reduceIte, List.getD_eq_getElem P 0 hk1_lt]
        have hq := hq_next.1 hk1_lt
        exact (hr2_some P[k + 1]).mpr ⟨hq.1, hxN_eq ▸ hq.2.1, hprevCol_next ▸ hq.2.2⟩
      · simp only [hk1_lt, ↓reduceIte]
        have hk1_eq : k + 1 = P.length := by omega
        have hq := hq_next.2 hk1_eq
        exact hr2_0.mpr (by rw [hxN_eq, hprevCol_next]; exact hq)
    exact ⟨by omega, by omega,
      by simp only [Nat.add_sub_cancel, List.getD_eq_getElem P 0 hk_lt],
      hxN_getD, hxN_lt,
      by simp only [Nat.add_sub_cancel]; exact hcurCol_next,
      hprevCol_next, hr2_eq,
      (hinv.pres.trans hpres_u).trans hpres_c⟩
  · -- After loop: `rv = 0`, so `k = P.length`, `xv = y = G.maxAltPathEnd`, finish last edge!
    have hk1 := hinv.k_ge; have hk2 := hinv.k_le
    have hk_end : k = P.length := by
      by_contra hne_end; have hlt : k < P.length := by omega
      have := hinv.rv_eq; simp only [hlt, ↓reduceIte] at this; omega
    have hprevE_eq : prevE = P[P.length - 1]'(by omega) := by
      have := hinv.prevE_eq; rw [hk_end] at this
      rwa [List.getD_eq_getElem P 0 (by omega)] at this
    have hprevE_lt : prevE < cfg.m := hprevE_eq ▸ Finset.mem_range.mp (hE ▸ (hwalk.step (P.length - 1) (by omega)).1)
    have hxv_eq : xv = G.maxAltPathEnd cfg.κ χ a b x0 := by
      have := hinv.x_eq; rw [hk_end, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
      exact this.trans (walkVertices_last hwalk hlast)
    have hcur1 : 1 ≤ curCol := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur2 : curCol ≤ cfg.κ := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur_end : curCol = if P.length % 2 = 0 then c₁ else c₂ := by rw [hinv.curCol_eq, hk_end]
    have hfin_eq : Function.update (altFlipState χ a b P k) prevE (some curCol) = flipPath χ a b P := by
      rw [hk_end, hprevE_eq, hcur_end]; exact altFlipState_finish hc12 halt hP_pos
    have hnone_last : altFlipState χ a b P k prevE = none := by
      rw [hk_end, hprevE_eq]
      have hc_l : 1 ≤ P.length ∧ P.length ≤ P.length := ⟨hP_pos, le_rfl⟩
      simp only [altFlipState, hc_l, and_self, ↓reduceDIte, Function.update_self]
    have hflip_proper : G.IsPartialColoring cfg.κ (flipPath χ a b P) :=
      hP_spec.flipPath_isPartialColoring hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
        (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
    have hmiss_last : 1 ≤ curCol → altFlipState χ a b P k prevE ≠ some curCol →
        ∀ z ∈ G.ends prevE, curCol ∈ G.miss cfg.κ (altFlipState χ a b P k) z :=
      fun _ _ => miss_of_update_some_proper (hfin_eq.symm ▸ hflip_proper)
        (hprevE_eq ▸ (hwalk.step (P.length - 1) (by omega)).1) hnone_last
    sep_step from (cfg, G, altFlipState χ a b P k)
    have hpres_fin : DictPreservesNonPhi dsCur ds_2 := by assumption
    simp only [show curCol ≠ 0 by omega, ↓reduceIte, hfin_eq]
    rw [hxv_eq, hk_end]
    sep_run
    exact hinv.pres.trans hpres_fin
  · -- Loop entry invariant at `k = 1`
    exact ⟨le_rfl, hP_pos, by simp only [Nat.sub_self, List.getD_eq_getElem P 0 hP_pos],
      hx1_getD, hx1_lt, by simp, by simp, hr1_eq, hpres1⟩

theorem altPathFlip_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd fColSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlip fEdgeOfColor fOtherEnd fColSet))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((colSetSpec w).withCost fun _ _ => 1650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        3500 * (G.maxAltPath cfg.κ χ a b x0).length + 1900) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, x0, a, b, v0, v1⟩ with hx0 ha1 ha2 hb1 hb2 hab hmiss
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  set P := G.maxAltPath cfg.κ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cfg.κ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cfg.κ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hmiss
  obtain ⟨vs, hwalk, hhead, hlast, hvs_nd⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  sep_step from (cfg, G, χ) with hr1_0 hr1_some
  sep_step
  · -- `0 < r`: `P ≠ []` with `c₁ = a, c₂ = b`
    have ha_not_miss : a ∉ G.miss cfg.κ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not_miss (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not_miss
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = P[0]'hP_pos + 1 :=
      (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    sep_step; sep_step; sep_step
    rw [hr_eq]
    refine altPathFlip_nonempty_body hw isPriv hEdge hOther hSet hproper hW hE
      hx0 ha1 ha2 hb1 hb2 hab hP_def rfl hP_spec hwalk hhead hlast hvs_nd hP_ne
      (Or.inl ⟨rfl, rfl⟩) halt ?_ ?_
    · omega
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have he0_lt : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
      have hm_lt : cfg.m < 2 ^ w := hW.m_lt
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        wr_omega
  · -- `r == 0`: probe `b`
    have ha_miss : a ∈ G.miss cfg.κ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cfg, G, χ) with hr2_0 hr2_some
    sep_step; sep_step; sep_step
    by_cases hP_nil : P = []
    · -- `P = []`: `r_1 = 0`, return `x0` immediately
      have hb_miss : b ∈ G.miss cfg.κ χ x0 := (hP_spec.2.1 hP_nil).2
      have hr2_eq0 : r_1 = 0 := hr2_0.mpr hb_miss
      have hy_eq_x0 : x0 = y := by
        have := hP_spec.1.1; rw [hP_nil] at this
        obtain ⟨vs', hw', hh', hl', _⟩ := this
        cases vs' with
        | nil => simp at hh'
        | cons v t =>
          cases t with
          | nil => simp at hh' hl'; exact hh'.symm.trans hl'
          | cons _ _ => have := hw'.length_eq; simp at this
      rw [hr2_eq0]
      sep_step
      rw [hP_nil, flipPath_nil]
      sep_run
    · -- `P ≠ []` with `c₁ = b, c₂ = a`
      have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_nil
      obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_spec hP_nil
      have hc1_b : c₁ = b ∧ c₂ = a := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have h0 := halt 0 hP_pos; simp at h0
          exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
            (by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _) h0
        · exact ⟨rfl, rfl⟩
      rw [hc1_b.1, hc1_b.2] at halt
      have hr_eq : r_1 = P[0]'hP_pos + 1 :=
        (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
      rw [hr_eq]
      refine altPathFlip_nonempty_body hw isPriv hEdge hOther hSet hproper hW hE
        hx0 ha1 ha2 hb1 hb2 hab hP_def rfl hP_spec hwalk hhead hlast hvs_nd hP_nil
        (Or.inr ⟨rfl, rfl⟩) halt ?_ ?_
      · omega
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        have he0_lt : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
        have hm_lt : cfg.m < 2 ^ w := hW.m_lt
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          wr_omega

end Vizing.DS9