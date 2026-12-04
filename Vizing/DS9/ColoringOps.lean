module

public import Vizing.DS9.ColoringDef
public import Vizing.DS9.IntrusiveDLL
public import Vizing.DS.ColorCountOps
public import WordRAM.Syntax

/-!
# Section 9 `ColoringDS` read and query operations

Implements and verifies all read-only operations on `ColoringDS` (`ds.tex`, Section 9):

* `colGet (cH, e)` — reads `φ(e)` (`0` for `none`, `c` for `some c`) in `O(1)` (`MeetsPriv`).
* `colOtherEnd (cH, e, x)` — returns the other endpoint of edge `e` from `x` in `O(1)` (`MeetsPriv`).
* `colEdgeOfColor (fLookup) (cH, u, c)` — queries `φ'_u(c)` via `rdictLookup(D, 4*u, c)` in
  `O(1)` oracle time (`∀ isPriv, OMeets (rdictOracle ...) ...`).
* `colMissing (fVsetsAny) (cH, u)` — returns a color in `miss_χ(u) ∩ [cap(u)]` in `O(1)`
  (`MeetsPriv`, given `vsetsAny`).
* `colLeast (fCCLeast) (cH, j, dst)` — extracts the `j` least common colors in `[κ]` in
  `O(j + 1)` (`MeetsPriv`, given `colorCountLeast`), with `colLeast_two_isTwoLeastCommon`.
* `colClassCopy (fDllCopy) (cH, c, dst)` — enumerates `χ^{-1}(c)` (or `G.uncolored χ` for `c = 0`)
  into `dst` in `O(|χ^{-1}(c)| + 1)` (`MeetsPriv`, given `dllCopy`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.DS9

/-! ### `colGet`: read edge color `φ(e)` -/

/-- Read `φ(e)` (`0` if uncolored, `c` if colored `some c`) in `O(1)` time. -/
wram_def colGet (cH, e) {
  phiArr := mem[cH + 9]
  return mem[phiArr + e]
}

/-- Specification of `colGet`: returns `(χ e).getD 0` for `e < cfg.m`. -/
def colGetSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ e < cfg.m⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args v => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ v = (χ e).getD 0 ∧
      (v = 0 ↔ χ e = none) ∧ (∀ c, 1 ≤ c → (v = c ↔ χ e = some c))⌝ *
    coloringDS w cH cfg G χ ds

theorem colGet_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some colGet) :
    MeetsPriv w p f ((colGetSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hpl := h_1.phiL_len
  have hpe : phiL[e]'(by wr_omega) = (χ e).getD 0 := by
    have := h_1.phiL_eq e he; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hne0 : ∀ c, χ e = some c → 1 ≤ c := fun c hc =>
    (h_1.proper.color_bounds (h.edges_eq ▸ Finset.mem_range.mpr he) hc).1
  sep_step
  dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_run
  sep_apply coloringDS_intro h h_1 h_2
  sep_entail
  · rw [hpe]
    rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c, hc⟩
    · simp [h0]
    · have := hne0 c hc; simp [hc]; omega
  · intro c hc
    rw [hpe]
    rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c', hc'⟩
    · simp [h0]; omega
    · simp [hc', eq_comm]

theorem colGet_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some colGet) : p.NoOracle O f :=
  noOracle_of_noCalls hO hp fun _ h => by simp [colGet, Stmt.DirectCalls] at h

/-! ### `colOtherEnd`: other endpoint of an edge -/

/-- Given edge `e` incident to vertex `x`, return its other endpoint `y` in `O(1)` time. -/
wram_def colOtherEnd (cH, e, x) {
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  u := mem[uArr + e]
  v := mem[vArr + e]
  if u == x {
    return v
  } else {
    return u
  }
}

/-- Specification of `colOtherEnd`: given `e < cfg.m` and `x ∈ G.ends e`, returns `y` with
`G.ends e = s(x, y)` (and `y < cfg.n`, `y ≠ x`). -/
def colOtherEndSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ) (x : ℕ),
    ⌜args = [cH, e, x] ∧ e < cfg.m ∧ x ∈ G.ends e⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args y => ⨆ (cH : ℕ) (e : ℕ) (x : ℕ),
    ⌜args = [cH, e, x] ∧ G.ends e = s(x, y) ∧ y < cfg.n ∧ y ≠ x⌝ * coloringDS w cH cfg G χ ds

theorem colOtherEnd_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some colOtherEnd) :
    MeetsPriv w p f ((colOtherEndSpec w).withCost fun _ _ => 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he hx
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hul := h.uL_len; have hvl := h.vL_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := h.ends_eq e he
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have huv_ne : uL.getD e 0 ≠ vL.getD e 0 :=
    G.ne_of_ends_eq (h.edges_eq ▸ Finset.mem_range.mpr he) hends
  have hx_mem : x = uL.getD e 0 ∨ x = vL.getD e 0 := by rwa [hends, Sym2.mem_iff] at hx
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; sep_step; sep_step
  · -- `u == x`
    sep_apply coloringDS_intro h h_1 h_2
    sep_run
    rw [hends, hve, ← hue, hcond]
  · -- `u ≠ x`
    have hxv : x = vL.getD e 0 := hx_mem.resolve_left fun h' => hcond (hue.trans h'.symm)
    sep_apply coloringDS_intro h h_1 h_2
    sep_run
    rw [hends, hue, hxv, Sym2.eq_swap]

theorem colOtherEnd_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some colOtherEnd) : p.NoOracle O f :=
  noOracle_of_noCalls hO hp fun _ h => by simp [colOtherEnd, Stmt.DirectCalls] at h

/-! ### `colEdgeOfColor`: query `φ'_u(c)` via `rdictLookup` -/

/-- Query `φ'_u(c)` in `O(1)` oracle time via `rdictLookup(D, 4 * u, c)`.
Returns `e + 1` if edge `e` incident to `u` has color `c`, or `0` if `c` is missing at `u`. -/
wram_def colEdgeOfColor (fLookup : ℕ) (cH, u, c) {
  D := mem[cH + 15]
  k1 := 4 * u
  r := fLookup(D, k1, c)
  return r
}

/-- Specification of `colEdgeOfColor`: returns `e + 1` iff `e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = some c`,
and `0` iff no edge incident to `u` has color `c` (equivalently `c ∈ G.miss cfg.κ χ u` for `1 ≤ c ≤ cfg.κ`). -/
def colEdgeOfColorSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [cH, u, c] ∧ u < cfg.n ∧ 1 ≤ c ∧ c ≤ cfg.κ⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [cH, u, c] ∧ ds' = ds ∧
      (r = 0 ↔ c ∈ G.miss cfg.κ χ u) ∧
      (∀ e, r = e + 1 ↔ e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = some c)⌝ *
    coloringDS w cH cfg G χ ds

theorem colEdgeOfColor_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colEdgeOfColor dp.fLookup)) :
    ∀ isPriv, OMeets (rdictOracle w dp isPriv) w p f
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45) := by
  intro isPriv
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩ with hu hc1 hc2
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hk1_lt : 4 * u < 2 ^ w := by have := h_2.key_lt; wr_omega
  have hval_lt : ∀ v, ds (keyPhi u c) = some v → v + 1 < 2 ^ w := by
    intro v hv
    have he := (h_1.phiDict u c).1 v hv
    have hlt : v < cfg.m := Finset.mem_range.mp (h.edges_eq ▸ he.1)
    have := h_2.m_lt; wr_omega
  have hdictOpen : ds (3, 0) = some cfg.dictH := h_1.dictOpen
  have htag0 : (4 * u) % 4 < 3 := by omega
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  sep_step
  sep_step from (cfg.dictH, 4 * u, c) with h_r0 h_r1
  sep_apply coloringDS_intro h h_1 h_2
  sep_run
  · rw [h_r0]
    constructor
    · intro hnone
      exact EdgeGraph.mem_miss.mpr ⟨⟨hc1, hc2⟩, (h_1.phiDict u c).2 hnone⟩
    · intro hmiss
      rcases Option.eq_none_or_eq_some (ds (keyPhi u c)) with h0 | ⟨e, he⟩
      · exact h0
      · obtain ⟨heE, hue, hce⟩ := (h_1.phiDict u c).1 e he
        exact absurd hce ((EdgeGraph.mem_miss.mp hmiss).2 e heE hue)
  · intro e
    rw [h_r1 e]
    constructor
    · exact (h_1.phiDict u c).1 e
    · rintro ⟨heE, hue, hce⟩
      rcases Option.eq_none_or_eq_some (ds (keyPhi u c)) with h0 | ⟨e', he'⟩
      · exact absurd hce ((h_1.phiDict u c).2 h0 e heE hue)
      · obtain ⟨he'E, hu'e, hc'e⟩ := (h_1.phiDict u c).1 e' he'
        have heq := h_1.proper.eq_of_mem_ends_color he'E heE hu'e hue hc'e hce
        subst heq; exact he'

/-! ### `colMissing`: arbitrary missing color in `miss_χ(u) ∩ [cap(u)]` -/

/-- Return an arbitrary color in `miss_χ(u) ∩ [cap(u)]` in `O(1)` deterministic time. -/
wram_def colMissing (fVsetsAny : ℕ) (cH, u) {
  missH := mem[cH + 14]
  c := fVsetsAny(missH, u)
  return c
}

/-- Specification of `colMissing`: for an active vertex `u` with `G.deg u + 1 ≤ cfg.κ`, returns
a color `c ∈ G.miss cfg.κ χ u ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u))` (and hence
`c ∈ G.miss cfg.κ χ u`). -/
def colMissingSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (u : ℕ),
    ⌜args = [cH, u] ∧ u ∈ activeVerts G cfg.n ∧ G.deg u + 1 ≤ cfg.κ⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args c => ⨆ (cH : ℕ) (u : ℕ),
    ⌜args = [cH, u] ∧ c ∈ G.miss cfg.κ χ u ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u))⌝ *
    coloringDS w cH cfg G χ ds

private theorem miss_inter_cap_nonempty {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cfg.κ χ) {u : ℕ}
    (hu : u ∈ activeVerts G cfg.n) (hκ : G.deg u + 1 ≤ cfg.κ) :
    ((missVSetState cfg G χ).S u).Nonempty := by
  simp only [missVSetState, hu, ↓reduceIte]
  have hdeg_pos : 0 < G.deg u := (mem_activeVerts.mp hu).2
  have hcap_ge : G.deg u + 1 ≤ cfg.mode.cap cfg.κ (G.deg u) := by
    cases cfg.mode with
    | simple => simp [PaletteMode.cap]
    | multi => simp only [PaletteMode.cap]; omega
  have hsub : G.miss cfg.κ χ u ∩ Finset.Icc 1 (G.deg u + 1) ⊆
      G.miss cfg.κ χ u ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u)) := by
    intro c hc
    rw [Finset.mem_inter, Finset.mem_Icc] at hc ⊢
    exact ⟨hc.1, hc.2.1, le_trans hc.2.2 hcap_ge⟩
  have hcard := EdgeGraph.card_uncoloredIncident_lt_card_miss_inter_deg_succ hχ hκ
  exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (Finset.card_le_card hsub))

theorem colMissing_meetsPriv {w : ℕ} {p : Program} {f fVsetsAny : ℕ} (hw : 14 < 2 ^ w)
    (hp : p.procs[f]? = some (colMissing fVsetsAny))
    (hAny : MeetsPriv w p fVsetsAny (vsetsAnySpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f ((colMissingSpec w).withCost fun _ _ => 80) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hAny' := hAny isPriv
  sep_enter ⟨cfg, G, χ, ds⟩ with huA hκ
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hun : u < cfg.missVSetCfg.n := (mem_activeVerts.mp huA).1
  have hne : ((missVSetState cfg G χ).S u).Nonempty := miss_inter_cap_nonempty h_1.proper huA hκ
  sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
  sep_step from (cfg.missVSetCfg, missVSetState cfg G χ) with hc_mem
  sep_apply coloringDS_intro h h_1 h_2
  sep_run
  simpa only [missVSetState, huA, ↓reduceIte] using hc_mem

/-! ### `colLeast`: `j` least common colors in `[κ]` -/

/-- Extract the `j` least common colors in `{1, …, κ}` into `dst[0 .. j - 1]` in `O(j + 1)` time. -/
wram_def colLeast (fCCLeast : ℕ) (cH, j, dst) {
  ccBase := mem[cH + 13]
  r := fCCLeast(ccBase, j, dst)
  for i in 0 .. j {
    mem[dst + i] := mem[dst + i] + 1
  }
  return 0
}

/-- Specification of `colLeast`: writes `j` distinct colors `ls` in `[κ]` into `dst`, each having
`G.colorCount χ c ≤ G.colorCount χ c'` for every `c' ∈ [κ] \ ls`, in `O(j + 1)` time. -/
def colLeastSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × List ℕ) where
  pre := fun (cfg, G, χ, ds, ys) args => ⨆ (cH : ℕ) (dst : ℕ),
    ⌜args = [cH, ys.length, dst] ∧ ys.length ≤ cfg.κ⌝ *
    coloringDS w cH cfg G χ ds * Assn.list dst ys
  post := fun (cfg, G, χ, ds, ys) args v => ⨆ (cH : ℕ) (dst : ℕ) (ls : List ℕ),
    ⌜args = [cH, ys.length, dst] ∧ v = 0 ∧
      ls.length = ys.length ∧ ls.Nodup ∧
      (∀ c ∈ ls, c ∈ Finset.Icc 1 cfg.κ) ∧
      (∀ c ∈ ls, ∀ c' ∈ Finset.Icc 1 cfg.κ, c' ∉ ls →
        G.colorCount χ c ≤ G.colorCount χ c')⌝ *
    coloringDS w cH cfg G χ ds * Assn.list dst ls

/-- When `j = 2`, the output list `[α, β]` of `colLeast` satisfies `G.IsTwoLeastCommon cfg.κ χ α β`
(`Vizing/Bipartite/Basic.lean`). -/
theorem colLeast_two_isTwoLeastCommon {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {ls : List ℕ} (hlen : ls.length = 2) (hnd : ls.Nodup)
    (hmem : ∀ c ∈ ls, c ∈ Finset.Icc 1 κ)
    (hmin : ∀ c ∈ ls, ∀ c' ∈ Finset.Icc 1 κ, c' ∉ ls → G.colorCount χ c ≤ G.colorCount χ c') :
    G.IsTwoLeastCommon κ χ (ls[0]'(by omega)) (ls[1]'(by omega)) := by
  have h0 : ls[0]'(by omega) ∈ ls := List.getElem_mem (by omega)
  have h1 : ls[1]'(by omega) ∈ ls := List.getElem_mem (by omega)
  have hne : ls[0]'(by omega) ≠ ls[1]'(by omega) := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  refine ⟨hmem _ h0, hmem _ h1, hne, fun γ hγ hne0 hne1 => ?_⟩
  have hnot : γ ∉ ls := by
    intro hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact hne0 rfl
    · exact hne1 rfl
  exact ⟨hmin _ h0 γ hγ hnot, hmin _ h1 γ hγ hnot⟩

private theorem set_map_succ_prefix {ls : List ℕ} {i : ℕ} (hi : i < ls.length) :
    ((ls.map (· + 1)).take i ++ ls.drop i).set i (ls[i] + 1) =
      (ls.map (· + 1)).take (i + 1) ++ ls.drop (i + 1) := by
  have hlen : ((ls.map (· + 1)).take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero,
    List.take_succ_eq_append_getElem (by simp; omega), List.getElem_map, List.append_assoc]
  rfl

theorem colLeast_meetsPriv {w : ℕ} {p : Program} {f fCCLeast : ℕ} (hw : 13 < 2 ^ w)
    (hp : p.procs[f]? = some (colLeast fCCLeast))
    (hLeast : MeetsPriv w p fCCLeast (colorCountLeastSpec.withCost fun x _ => 30 * x.2.2.2.length + 30)) :
    MeetsPriv w p f ((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hLeast' := hLeast isPriv
  sep_enter ⟨cfg, G, χ, ds, ys⟩ with hj
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  sep_step; dsimp [ColoringCfg.header] at hccBase; subst hccBase
  sep_step from (cfg.κ, cfg.m, colCountFn G χ, ys)
  sep_apply coloringDS_intro h h_1 h_2
  sep_for fun i =>
    ⟨[cH, ys.length, dst, cfg.ccBase, 0, i], (), i ≤ ys.length, 15 * (ys.length - i) + 4,
      [coloringDS w cH cfg G χ ds, Assn.list dst ((ls.map (· + 1)).take i ++ ls.drop i)]⟩
  · have hilt : i < ls.length := by wr_omega
    have hget : ((ls.map (· + 1)).take i ++ ls.drop i)[i]'(by simp [h_5]; wr_omega) = ls[i] := by
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_take, List.length_map, List.getElem_drop]
      congr 1; omega
    have hlt_κ : ls[i] < cfg.κ := h_7 _ (List.getElem_mem hilt)
    have hsucc_lt : ls[i] + 1 < 2 ^ w := by have := h_2.κ_lt; wr_omega
    sep_run
    rw [hget]
    exact set_map_succ_prefix hilt
  · rw [List.drop_of_length_le (by wr_omega), List.append_nil,
      List.take_of_length_le (by simp [h_5])]
    sep_run
    · exact h_6.map (fun _ _ h => Nat.succ.inj h)
    · intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), h_7 c0 hc0⟩
    · intro c hc c' hc' hnot
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hc'1, hc'2⟩ := Finset.mem_Icc.mp hc'
      have hc'0_lt : c' - 1 < cfg.κ := by omega
      have hc'0_not : c' - 1 ∉ ls := fun hm =>
        hnot (List.mem_map.mpr ⟨c' - 1, hm, by omega⟩)
      have hle := h_8 c0 hc0 (c' - 1) hc'0_lt hc'0_not
      simpa only [colCountFn, show c' - 1 + 1 = c' by omega] using hle

/-! ### `colClassCopy`: enumerate color class `χ^{-1}(c)` or uncolored edges `c = 0` -/

/-- Copy all edges in color class `c` (or uncolored edges when `c = 0`) into `dst`, returning the
count in `O(|χ^{-1}(c)| + 1)` time. -/
wram_def colClassCopy (fDllCopy : ℕ) (cH, c, dst) {
  ccHead := mem[cH + 10]
  ccNext := mem[cH + 12]
  len := fDllCopy(ccHead, ccNext, c, dst)
  return len
}

/-- Specification of `colClassCopy`: enumerates `G.colorClass χ c` (if `1 ≤ c ≤ cfg.κ`) or
`G.uncolored χ` (if `c = 0`) as a duplicate-free prefix of `dst` in `O(|bucket| + 1)` time. -/
def colClassCopySpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × ℕ × List ℕ) where
  pre := fun (cfg, G, χ, ds, c, ys) args => ⨆ (cH : ℕ) (dst : ℕ),
    ⌜args = [cH, c, dst] ∧ c ≤ cfg.κ ∧
      (if c = 0 then (G.uncolored χ).card else G.colorCount χ c) ≤ ys.length⌝ *
    coloringDS w cH cfg G χ ds * Assn.list dst ys
  post := fun (cfg, G, χ, ds, c, ys) args len => ⨆ (cH : ℕ) (dst : ℕ) (ls : List ℕ),
    ⌜args = [cH, c, dst] ∧ len = ls.length ∧ ls.Nodup ∧
      ls.toFinset = (if c = 0 then G.uncolored χ else G.colorClass χ c)⌝ *
    coloringDS w cH cfg G χ ds * Assn.list dst (ls ++ ys.drop ls.length)

theorem colClassCopy_meetsPriv {w : ℕ} {p : Program} {f fDllCopy : ℕ} (hw : 12 < 2 ^ w)
    (hp : p.procs[f]? = some (colClassCopy fDllCopy))
    (hCopy : MeetsPriv w p fDllCopy
      ((dllCopySpec w).withCost fun x _ => 30 * (bucketSet x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).card + 30)) :
    MeetsPriv w p f ((colClassCopySpec w).withCost fun x _ =>
      30 * (if x.2.2.2.2.1 = 0 then (x.2.1.uncolored x.2.2.1).card
            else x.2.1.colorCount x.2.2.1 x.2.2.2.2.1) + 65) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCopy' := hCopy isPriv
  sep_enter ⟨cfg, G, χ, ds, c, ys⟩ with hc hcard
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hset : bucketSet cfg.m (colBucket cfg.m χ) c =
      if c = 0 then G.uncolored χ else G.colorClass χ c := by
    by_cases hc0 : c = 0
    · subst hc0; simp only [↓reduceIte]; exact bucketSet_colBucket_zero_eq_uncolored h.edges_eq h_1.proper
    · simp only [hc0, ↓reduceIte]; exact bucketSet_colBucket_eq_colorClass h.edges_eq (by omega)
  have hcard' : (bucketSet cfg.m (colBucket cfg.m χ) c).card =
      if c = 0 then (G.uncolored χ).card else G.colorCount χ c := by
    rw [hset]; split_ifs <;> rfl
  sep_step; dsimp [ColoringCfg.header] at hccHead; subst hccHead
  sep_step; dsimp [ColoringCfg.header] at hccNext; subst hccNext
  have hcard_b : (bucketSet cfg.m (colBucket cfg.m χ) c).card ≤ ys.length := by
    rw [hcard']; exact hcard
  have hm_lt : cfg.m < 2 ^ w := h_2.m_lt
  sep_step from (cfg.ccPrev, cfg.κ + 1, cfg.m, colBucket cfg.m χ, c, ys) with _ _ _
  sep_apply coloringDS_intro h h_1 h_2
  sep_run

end Vizing.DS9
