module

public import Vizing.DS9.AltPathProg
public import WordRAM.Syntax

/-!
# Zero-scratch alternating-path endpoint traversal (`altPathEnd`)

Traverses the maximal `{a, b}`-alternating path `P = G.maxAltPath cfg.κ χ a b x0` from `x0`
without any scratch buffer, returning `G.maxAltPathEnd cfg.κ χ a b x0` in `O(|P| + 1)` oracle time.
Used by Algorithm 8 (`Activate-U-Fans`) to traverse `P_u` to its far endpoint `z` before choosing
the safe leaf `chosen ∈ {v, w} \ {z}`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.Sec8Prog

open Vizing.DS9

/-- Zero-scratch traversal of the maximal `{a, b}`-alternating path starting at `x0`, returning
its far endpoint `G.maxAltPathEnd cfg.κ χ a b x0` in `O(|P| + 1)` oracle time. -/
wram_def altPathEnd (fEdgeOfColor fOtherEnd : ℕ) (cH, x0, a, b) {
  r := fEdgeOfColor(cH, x0, a)
  if 0 < r {
    curCol := a
    otherCol := b
  } else {
    r := fEdgeOfColor(cH, x0, b)
    curCol := b
    otherCol := a
  }
  x := x0
  while 0 < r {
    e := r - 1
    x := fOtherEnd(cH, e, x)
    tmp := curCol
    curCol := otherCol
    otherCol := tmp
    r := fEdgeOfColor(cH, x, curCol)
  }
  return x
}

/-- Specification of `altPathEnd`: returns `G.maxAltPathEnd cfg.κ χ a b x0` (which is `< cfg.n`),
leaving `coloringDS` and `ds` unchanged. -/
def altPathEndSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, x0, a, b) args ds => ⨆ (cH : ℕ),
    ⌜args = [cH, x0, a, b] ∧
      x0 < cfg.n ∧ 1 ≤ a ∧ a ≤ cfg.κ ∧ 1 ≤ b ∧ b ≤ cfg.κ ∧ a ≠ b ∧
      (a ∈ G.miss cfg.κ χ x0 ∨ b ∈ G.miss cfg.κ χ x0)⌝ *
    coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, x0, a, b) args ds y ds' => ⨆ (cH : ℕ),
    ⌜args = [cH, x0, a, b] ∧ ds' = ds ∧
      y = G.maxAltPathEnd cfg.κ χ a b x0 ∧ y < cfg.n⌝ *
    coloringDS w cH cfg G χ ds

private structure EndLoopInv (cfg : ColoringCfg) (P vs : List ℕ) (c₁ c₂ k : ℕ)
    (cur oth xv rv : ℕ) : Prop where
  k_le : k ≤ P.length
  xv_eq : xv = vs.getD k 0
  xv_lt : xv < cfg.n
  cur_eq : cur = if k % 2 = 0 then c₁ else c₂
  oth_eq : oth = if k % 2 = 0 then c₂ else c₁
  rv_eq : rv = if k < P.length then P.getD k 0 + 1 else 0

private theorem altPathEnd_loop {w : ℕ} {dp : RDictProcs} {p : Program}
    {fEdgeOfColor fOtherEnd : ℕ} (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {ds : DictState}
    {cH x0 a b c₁ c₂ r0 : ℕ} {P vs : List ℕ}
    (hproper : G.IsPartialColoring cfg.κ χ) (_hW : ColoringWordOk w cfg)
    (hE : G.edges = Finset.range cfg.m)
    (hx0 : x0 < cfg.n) (ha1 : 1 ≤ a) (ha2 : a ≤ cfg.κ) (hb1 : 1 ≤ b) (hb2 : b ≤ cfg.κ)
    (hab : a ≠ b) (hP_spec : G.IsMaxAltPathFrom cfg.κ χ a b x0 (G.maxAltPathEnd cfg.κ χ a b x0) P)
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0)
    (hlast : vs.getLast? = some (G.maxAltPathEnd cfg.κ χ a b x0))
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    (hr0 : r0 = if 0 < P.length then P.getD 0 0 + 1 else 0)
    {z : ℤ} (hz : (135 * P.length + 25 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, x0, a, b, r0, c₁, c₂, 0, 0, 0], v < 2 ^ w) :
    let sTail : Stmt :=
      Stmt.assign 7 (Expr.reg 1) ;;
      Stmt.loop (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 4))
        (Stmt.assign 8 (Expr.bin BinOp.sub (Expr.reg 4) (Expr.const 1)) ;;
         Stmt.call 7 fOtherEnd [Expr.reg 0, Expr.reg 8, Expr.reg 7] ;;
         Stmt.assign 9 (Expr.reg 5) ;;
         Stmt.assign 5 (Expr.reg 6) ;;
         Stmt.assign 6 (Expr.reg 9) ;;
         Stmt.call 4 fEdgeOfColor [Expr.reg 0, Expr.reg 7, Expr.reg 5]) ;;
      Stmt.ret (Expr.reg 7)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "x0", "a", "b", "r", "curCol", "otherCol", "x", "e", "tmp"]
      [cH, x0, a, b, r0, c₁, c₂, 0, 0, 0] ds z
      [coloringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' => ⨆ (cH_1 : ℕ),
        ⌜[cH, x0, a, b] = [cH_1, x0, a, b] ∧ ds' = ds ∧
          o.value = G.maxAltPathEnd cfg.κ χ a b x0 ∧ o.value < cfg.n⌝ *
        coloringDS w cH_1 cfg G χ ds) := by
  intro sTail
  have hc1_bounds : 1 ≤ c₁ ∧ c₁ ≤ cfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_bounds : 1 ≤ c₂ ∧ c₂ ≤ cfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hvs0 : vs.getD 0 0 = x0 := by
    cases vs with
    | nil => simp at hhead
    | cons v t => simp at hhead; simp [hhead]
  dsimp only [sTail]
  sep_step
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (k, cur, oth, xv, rv, ev, tv) := s
    ⟨[cH, x0, a, b, rv, cur, oth, xv, ev, tv], ds,
      EndLoopInv cfg P vs c₁ c₂ k cur oth xv rv,
      135 * (P.length - k) + 12,
      [coloringDS w cH cfg G χ ds]⟩)
    (fun s => P.length - s.1) from (0, c₁, c₂, x0, r0, 0, 0)
    with ⟨k, cur, oth, xv, rv, ev, tv⟩
  · have hinv : EndLoopInv cfg P vs c₁ c₂ k cur oth xv rv := by assumption
    have hk_lt : k < P.length := by
      by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
    have hrv_eq : rv = P[k]'hk_lt + 1 := by
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte, List.getD_eq_getElem P 0 hk_lt] at this; exact this
    have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
      have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
    have hek_mem : P[k]'hk_lt ∈ G.edges := (hwalk.step k hk_lt).1
    have hek_lt : P[k]'hk_lt < cfg.m := Finset.mem_range.mp (hE ▸ hek_mem)
    have hxv_mem : xv ∈ G.ends P[k] := by
      have hs := (hwalk.step k hk_lt).2; rw [hxv_eq]; exact hs ▸ Sym2.mem_mk_left _ _
    have hrv_sub : rv - 1 = P[k]'hk_lt := by omega
    have hoth1 : 1 ≤ oth := by rw [hinv.oth_eq]; split_ifs <;> omega
    have hoth2 : oth ≤ cfg.κ := by rw [hinv.oth_eq]; split_ifs <;> omega
    sep_step; rw [hrv_sub]
    sep_step from (cfg, G, χ, ds) with hendk hxNext_lt hxNext_ne
    have hxNext_eq : x = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
      have hs := (hwalk.step k hk_lt).2; rw [← hxv_eq, hendk] at hs
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd h2 hxNext_ne
    have hxNext_getD : x = vs.getD (k + 1) 0 := by
      rw [hxNext_eq, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]
    sep_step; sep_step; sep_step
    have hoth_next : oth = if (k + 1) % 2 = 0 then c₁ else c₂ := by
      rw [hinv.oth_eq]
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 = 1 := by omega
        simp only [hp, hp1, one_ne_zero, ↓reduceIte]
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]
    have hcur_next : cur = if (k + 1) % 2 = 0 then c₂ else c₁ := by
      rw [hinv.cur_eq]
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 = 1 := by omega
        simp only [hp, hp1, one_ne_zero, ↓reduceIte]
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]
    sep_step from (cfg, G, χ)
    sep_exists (k + 1, oth, cur, x, r, P[k]'hk_lt, cur)
    have hrn0 : r = 0 ↔ oth ∈ G.miss cfg.κ χ x := by assumption
    have hrn1 : ∀ e', r = e' + 1 ↔ e' ∈ G.edges ∧ x ∈ G.ends e' ∧ χ e' = some oth := by assumption
    have hr_next_eq : r = if k + 1 < P.length then P.getD (k + 1) 0 + 1 else 0 := by
      by_cases h1 : k + 1 < P.length
      · simp only [h1, ↓reduceIte, List.getD_eq_getElem P 0 h1]
        have he := altPath_edge_at_k hproper hwalk halt h1
        rw [← hxNext_eq, ← hoth_next] at he
        exact (hrn1 P[k + 1]).mpr ⟨he.1, he.2.1, he.2.2.1⟩
      · have hlen : k + 1 = P.length := by omega
        have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hm := altPath_end_missing hP_spec hPne hab hc12 hwalk hlast halt
        have hy : x = G.maxAltPathEnd cfg.κ χ a b x0 := by
          rw [hxNext_eq]; simp only [hlen]; exact walkVertices_last hwalk hlast
        simp only [h1, ↓reduceIte]
        rw [hrn0, hy, hoth_next, hlen]; exact hm
    exact ⟨by omega, hxNext_getD, hxNext_lt, hoth_next, hcur_next, hr_next_eq⟩
  · have hinv : EndLoopInv cfg P vs c₁ c₂ k cur oth xv rv := by assumption
    have hk_end : k = P.length := by
      by_contra hne; have hlt : k < P.length := by have := hinv.k_le; omega
      have := hinv.rv_eq; simp only [hlt, ↓reduceIte] at this; omega
    have hxv_end : xv = G.maxAltPathEnd cfg.κ χ a b x0 := by
      have := hinv.xv_eq
      rw [hk_end, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
      exact this.trans (walkVertices_last hwalk hlast)
    have hxv_lt := hinv.xv_lt
    rw [hxv_end] at hxv_lt ⊢
    sep_run
  · exact ⟨Nat.zero_le _, hvs0.symm, hx0, by simp, by simp, hr0⟩

theorem altPathEnd_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fEdgeOfColor fOtherEnd : ℕ} (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathEnd fEdgeOfColor fOtherEnd))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathEndSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b) := x
        135 * (G.maxAltPath cfg.κ χ a b x0).length + 140) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, x0, a, b⟩ with hx0 ha1 ha2 hb1 hb2 hab hmiss
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  set P := G.maxAltPath cfg.κ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cfg.κ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cfg.κ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hmiss
  obtain ⟨vs, hwalk, hhead, hlast, _⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  sep_step from (cfg, G, χ) with hr1_0 hr1_some
  sep_step
  · have ha_not_miss : a ∉ G.miss cfg.κ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not_miss (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not_miss
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
      simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]
      exact (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    sep_step; sep_step; sep_step
    refine altPathEnd_loop isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
      hP_spec hwalk hhead hlast (Or.inl ⟨rfl, rfl⟩) halt hr_eq (by omega) ?_
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have he0_lt : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
    have hm_lt := hW.m_lt
    have hr_lt : r < 2 ^ w := by
      rw [hr_eq]; simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]; omega
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
  · have ha_miss : a ∈ G.miss cfg.κ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cfg, G, χ) with hr2_0 hr2_some
    sep_step; sep_step; sep_step
    by_cases hP_nil : P = []
    · have hb_miss : b ∈ G.miss cfg.κ χ x0 := (hP_spec.2.1 hP_nil).2
      have hr2_eq : r_1 = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
        simp [hP_nil, hr2_0.mpr hb_miss]
      have hr2_lt : r_1 < 2 ^ w := by rw [hr2_eq]; simp [hP_nil, Nat.two_pow_pos w]
      have halt_nil : EdgeGraph.AltColors χ b a P := by
        intro i hi; simp [hP_nil] at hi
      refine altPathEnd_loop isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
        hP_spec hwalk hhead hlast (Or.inr ⟨rfl, rfl⟩) halt_nil hr2_eq (by omega) ?_
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
    · have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_nil
      obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_spec hP_nil
      have hc1_b : c₁ = b ∧ c₂ = a := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have h0 := halt 0 hP_pos; simp at h0
          exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
            (by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _) h0
        · exact ⟨rfl, rfl⟩
      rw [hc1_b.1, hc1_b.2] at halt
      have hr2_eq : r_1 = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
        simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]
        exact (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
      have he0_lt : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
      have hm_lt := hW.m_lt
      have hr2_lt : r_1 < 2 ^ w := by
        rw [hr2_eq]; simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]; omega
      refine altPathEnd_loop isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
        hP_spec hwalk hhead hlast (Or.inr ⟨rfl, rfl⟩) halt hr2_eq (by omega) ?_
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega

end Vizing.Sec8Prog
