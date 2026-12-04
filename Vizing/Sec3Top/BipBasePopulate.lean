module

public import Vizing.Sec3Top.CombineHelpers
public import Vizing.Sec3Prog.BipColorBaseInit
public import Vizing.Sec3Prog.BipColorBaseUpdate
public import Vizing.Sec3Prog.BipColorMulti
import Mathlib.Tactic.Ring

/-!
# Explicit `bipBase` operations, struct initialization, and base population

Provides three building blocks for Theorem 3.1's combine step:

* `bipBaseOps_placed_meets`: extracts explicit `w`-independent `Meets` judgments for
  `bipBaseInitHeader` (cost `75`), `bipBaseGetColor` (cost `25`), `bipBaseColor` (cost `645`),
  `bipBaseUncolor` (cost `635`), `bipBaseInit` (cost `900 * (m + Δ + 1)`), and `bipBaseClear`
  (cost `1200 * (m + Δ + 1)`) whenever `bipColorMod`, `vsetsMod`, `idxSetMod`, and
  `colorCountMod` are placed in `p`.
* `bipInitBaseStructProg` and `bipInitBaseStructProg_meets`: computes the sequential offsets of
  `BipBaseCfg.sequential h n m' dH locU locV`, writes the header, and initializes `bipBase` to
  the empty partial coloring in `900 * (m' + dH + 1) + 250` steps.
* `bipPopulateBaseProg` and `bipPopulateBaseProg_meets`: scans `sub[0 .. m' - 1]`, records edges
  of colors `a` and `b` into `u1Buf` and `u2Buf`, populates `bipBase` with
  `dropTwoColoring a b (localColOfGlobal sub col)` via `bipBaseColor`, and writes the two lengths
  to `out2[0 .. 1]` in `750 * m' + 80` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3

/-! ### 1. Explicit `w`-independent `Meets` bundle for `bipBase` operations -/

/-- Explicit `w`-independent `Meets` judgments for the `bipBase` procedures used by Theorem 3.1,
derived directly from the placed module certificates without unpacking `MeetsO`. -/
theorem bipBaseOps_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w)
    (hpB : bipColorMod.Placed p idx) (hpVS : vsetsMod.Placed p idx)
    (hpIS : idxSetMod.Placed p idx) (hpCC : colorCountMod.Placed p idx) :
    Meets w p (idx "bipBaseInitHeader") (bipBaseInitHeaderSpec.withCost fun _ _ => 75) ∧
    Meets w p (idx "bipBaseGetColor") (bipBaseGetColorSpec.withCost fun _ _ => 25) ∧
    Meets w p (idx "bipBaseColor") (bipBaseColorSpec.withCost fun _ _ => 645) ∧
    Meets w p (idx "bipBaseUncolor") (bipBaseUncolorSpec.withCost fun _ _ => 635) ∧
    Meets w p (idx "bipBaseInit")
      (bipBaseInitSpec.withCost fun x _ => 900 * (x.1.m + x.1.Δ + 1)) ∧
    Meets w p (idx "bipBaseClear")
      (bipBaseClearSpec.withCost fun x _ => 1200 * (x.1.m + x.1.Δ + 1)) := by
  have hISInit : Meets w p (idx "idxSetInit") (idxSetInitSpec.withCost fun _ _ => 12) :=
    idxSetInit_meets (hpIS.get (show ("idxSetInit", fun _ => idxSetInit) ∈ idxSetMod.procs by
      unfold idxSetMod; simp))
  have hISCap : Meets w p (idx "idxSetCap") (idxSetCapSpec.withCost fun _ _ => 10) :=
    idxSetCap_meets (hpIS.get (show ("idxSetCap", fun _ => idxSetCap) ∈ idxSetMod.procs by
      unfold idxSetMod; simp))
  have hISIns : Meets w p (idx "idxSetInsert") (idxSetInsertSpec.withCost fun _ _ => 55) :=
    idxSetInsert_meets (hpIS.get (show ("idxSetInsert", fun _ => idxSetInsert) ∈ idxSetMod.procs by
      unfold idxSetMod; simp))
  have hISDel : Meets w p (idx "idxSetDelete") (idxSetDeleteSpec.withCost fun _ _ => 100) :=
    idxSetDelete_meets (hpIS.get (show ("idxSetDelete", fun _ => idxSetDelete) ∈ idxSetMod.procs by
      unfold idxSetMod; simp))
  have hISFill : Meets w p (idx "idxSetFillAll")
      (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30) :=
    idxSetFillAll_meets (hpIS.get (show ("idxSetFillAll", fun _ => idxSetFillAll) ∈ idxSetMod.procs by
      unfold idxSetMod; simp))
  have hISClr : Meets w p (idx "idxSetClear")
      (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45) :=
    idxSetClear_meets (hpIS.get (show ("idxSetClear", fun _ => idxSetClear) ∈ idxSetMod.procs by
      unfold idxSetMod; simp))
  have hCCInc : Meets w p (idx "colorCountInc") (colorCountIncSpec.withCost fun _ _ => 140) :=
    colorCountInc_meets (hpCC.get (show ("colorCountInc", fun _ => colorCountInc) ∈ colorCountMod.procs by
      unfold colorCountMod; simp))
  have hCCDec : Meets w p (idx "colorCountDec") (colorCountDecSpec.withCost fun _ _ => 140) :=
    colorCountDec_meets (hpCC.get (show ("colorCountDec", fun _ => colorCountDec) ∈ colorCountMod.procs by
      unfold colorCountMod; simp))
  have hCCInit0 : Meets w p (idx "colorCountInitZero")
      (colorCountInitZeroSpec.withCost fun x _ => 50 * (x.1 + 1)) :=
    (colorCountInitZero_meets (hpCC.get (show ("colorCountInitZero", fun _ => colorCountInitZero) ∈
      colorCountMod.procs by unfold colorCountMod; simp))).withCost_mono fun x _ => by wr_omega
  have hCCClr : Meets w p (idx "colorCountClear")
      (colorCountClearSpec.withCost fun x _ => 115 * (x.1 + totalCount x.1 x.2.2 + 1)) :=
    (colorCountClear_meets (hpCC.get (show ("colorCountClear", fun _ => colorCountClear) ∈
      colorCountMod.procs by unfold colorCountMod; simp))).withCost_mono fun x _ => by
      have hm := maxCount_le_totalCount x.1 x.2.2
      wr_omega
  have hVSInit : Meets w p (idx "vsetsInit") (vsetsInitSpec.withCost fun _ _ => 30) :=
    vsetsInit_meets (hpVS.get (show ("vsetsInit", fun _ => vsetsInit) ∈ vsetsMod.procs by
      unfold vsetsMod; simp))
  have hVSTouch : Meets w p (idx "vsetsTouch") (vsetsTouchSpec.withCost fun _ _ => 115) :=
    vsetsTouch_meets (hpVS.get (show ("vsetsTouch", fun i => vsetsTouch (i "idxSetInit")) ∈
      vsetsMod.procs by unfold vsetsMod; simp)) hISInit
  have hVSFill : Meets w p (idx "vsetsFillAll")
      (vsetsFillAllSpec.withCost fun x _ => 65 * (x.2.1.cap x.2.2 + 1)) :=
    (vsetsFillAll_meets (hpVS.get (show ("vsetsFillAll", fun i => vsetsFillAll (i "idxSetFillAll")) ∈
      vsetsMod.procs by unfold vsetsMod; simp)) hISFill).withCost_mono fun x _ => by wr_omega
  have hVSIns : Meets w p (idx "vsetsInsert") (vsetsInsertSpec.withCost fun _ _ => 130) :=
    vsetsInsert_meets (hpVS.get (show ("vsetsInsert", fun i => vsetsInsert (i "idxSetCap") (i "idxSetInsert")) ∈
      vsetsMod.procs by unfold vsetsMod; simp)) hISCap hISIns
  have hVSDel : Meets w p (idx "vsetsDelete") (vsetsDeleteSpec.withCost fun _ _ => 160) :=
    vsetsDelete_meets (hpVS.get (show ("vsetsDelete", fun i => vsetsDelete (i "idxSetDelete")) ∈
      vsetsMod.procs by unfold vsetsMod; simp)) hISDel
  have hVSClr : Meets w p (idx "vsetsClear")
      (vsetsClearSpec.withCost fun x _ => 115 * (x.2.totalCard + x.2.T.card + 1)) :=
    (vsetsClear_meets (hpVS.get (show ("vsetsClear", fun i => vsetsClear (i "idxSetClear")) ∈
      vsetsMod.procs by unfold vsetsMod; simp)) hISClr).withCost_mono fun x _ => by wr_omega
  have hInitHdr : Meets w p (idx "bipBaseInitHeader")
      (bipBaseInitHeaderSpec.withCost fun _ _ => 75) :=
    bipBaseInitHeader_meets (hpB.get (show ("bipBaseInitHeader", fun _ => bipBaseInitHeader) ∈
      bipColorMod.procs by unfold bipColorMod; simp))
  have hGetCol : Meets w p (idx "bipBaseGetColor")
      (bipBaseGetColorSpec.withCost fun _ _ => 25) :=
    bipBaseGetColor_meets (hpB.get (show ("bipBaseGetColor", fun _ => bipBaseGetColor) ∈
      bipColorMod.procs by unfold bipColorMod; simp))
  have hDLLIns : Meets w p (idx "dllInsert") (dllInsertSpec.withCost fun _ _ => 50) :=
    dllInsert_meets (hpB.get (show ("dllInsert", fun _ => dllInsert) ∈ bipColorMod.procs by
      unfold bipColorMod; simp))
  have hDLLRem : Meets w p (idx "dllRemove") (dllRemoveSpec.withCost fun _ _ => 70) :=
    dllRemove_meets (hpB.get (show ("dllRemove", fun _ => dllRemove) ∈ bipColorMod.procs by
      unfold bipColorMod; simp))
  have hCol : Meets w p (idx "bipBaseColor") (bipBaseColorSpec.withCost fun _ _ => 645) :=
    (bipBaseColor_meets (hpB.get (show ("bipBaseColor", fun i => bipBaseColor (i "dllInsert") (i "colorCountInc") (i "vsetsDelete")) ∈
      bipColorMod.procs by unfold bipColorMod; simp)) hDLLIns hCCInc hVSDel).withCost_mono fun _ _ => by decide
  have hUncol : Meets w p (idx "bipBaseUncolor") (bipBaseUncolorSpec.withCost fun _ _ => 635) :=
    (bipBaseUncolor_meets (hpB.get (show ("bipBaseUncolor", fun i => bipBaseUncolor (i "dllRemove") (i "colorCountDec") (i "vsetsInsert")) ∈
      bipColorMod.procs by unfold bipColorMod; simp)) hDLLRem hCCDec hVSIns).withCost_mono fun _ _ => by decide
  have hCntDegs : Meets w p (idx "bipBaseCountDegs")
      (bipBaseCountDegsSpec.withCost fun x _ => 55 * (x.2.1 + 1)) :=
    (bipBaseCountDegs_meets hw (hpB.get (show ("bipBaseCountDegs", fun _ => bipBaseCountDegs) ∈
      bipColorMod.procs by unfold bipColorMod; simp))).withCost_mono fun x _ => by wr_omega
  have hTouchVert : Meets w p (idx "bipBaseTouchVert")
      (bipBaseTouchVertSpec.withCost fun x _ => 65 * x.2.2.2.1.getD x.2.2.2.2 0 + 230) :=
    (bipBaseTouchVert_meets (hpB.get (show ("bipBaseTouchVert", fun i => bipBaseTouchVert (i "vsetsTouch") (i "vsetsFillAll")) ∈
      bipColorMod.procs by unfold bipColorMod; simp)) hVSTouch hVSFill).withCost_mono fun _ _ => by wr_omega
  have hTouchAll : Meets w p (idx "bipBaseTouchAll")
      (bipBaseTouchAllSpec.withCost fun x _ => 670 * (x.1.m + 1)) :=
    (bipBaseTouchAll_meets (hpB.get (show ("bipBaseTouchAll", fun i => bipBaseTouchAll (i "bipBaseTouchVert")) ∈
      bipColorMod.procs by unfold bipColorMod; simp)) hTouchVert).withCost_mono fun x _ => by wr_omega
  have hInit : Meets w p (idx "bipBaseInit")
      (bipBaseInitSpec.withCost fun x _ => 900 * (x.1.m + x.1.Δ + 1)) :=
    (bipBaseInit_meets (hpB.get (show ("bipBaseInit", fun i => bipBaseInit (i "colorCountInitZero") (i "vsetsInit") (i "bipBaseCountDegs") (i "bipBaseTouchAll")) ∈
      bipColorMod.procs by unfold bipColorMod; simp)) hCCInit0 hVSInit hCntDegs hTouchAll).withCost_mono fun x _ => by
      wr_omega
  have hClear : Meets w p (idx "bipBaseClear")
      (bipBaseClearSpec.withCost fun x _ => 1200 * (x.1.m + x.1.Δ + 1)) :=
    (bipBaseClear_meets (hpB.get (show ("bipBaseClear", fun i => bipBaseClear (i "bipBaseUncolor") (i "colorCountClear") (i "vsetsClear")) ∈
      bipColorMod.procs by unfold bipColorMod; simp)) hUncol hCCClr hVSClr).withCost_mono fun x _ => by wr_omega
  exact ⟨hInitHdr, hGetCol, hCol, hUncol, hInit, hClear⟩

/-! ### 2. Sequential `bipBase` initialization wrapper (`bipInitBaseStructProg`) -/

/-- Compute sequential offsets for `BipBaseCfg.sequential h n m' dH locU locV`, write the 12-word
header via `fInitHdr`, and initialize `bipBase` to the empty coloring via `fInit`. -/
wram_def bipInitBaseStructProg (fInitHdr fInit : ℕ) (h, n, m', dH, locU, locV, deg) {
  phiBase := h + 12
  incBase := phiBase + m'
  nd := n * dH
  ccBase := incBase + nd
  ccHead := ccBase + 3 * dH + m' + 4
  ccPrev := ccHead + dH + 1
  ccNext := ccPrev + m'
  vsH := ccNext + m'
  vsAddr := vsH + 5
  vsTouched := vsAddr + n
  vsPool := vsTouched + 2 * m'
  r := fInitHdr(h, n, m', dH, locU, locV, phiBase, incBase, ccBase, ccHead, ccPrev, ccNext, vsH)
  r := fInit(h, vsAddr, vsTouched, vsPool, deg)
  return 0
}

def bipInitBaseStructSpec (w : ℕ) :
    Spec (Σ (n m' _dH : ℕ), EdgeGraph (Fin n) (Fin m') × List ℕ × List ℕ) where
  pre := fun ⟨n, m', dH, G, uArr, vArr⟩ args => ⨆ (h : ℕ) (locU : ℕ) (locV : ℕ) (deg : ℕ),
    ⌜args = [h, n, m', dH, locU, locV, deg] ∧
      1 ≤ dH ∧ G.maxDeg ≤ dH ∧ BipGraphRep G uArr vArr ∧
      h + bipBaseSpace n m' dH < 2 ^ w⌝ *
    Assn.list locU uArr * Assn.list locV vArr *
    Assn.free h (bipBaseSpace n m' dH) * Assn.free deg n
  post := fun ⟨n, m', dH, G, _, _⟩ args r => ⨆ (h : ℕ) (locU : ℕ) (locV : ℕ) (deg : ℕ),
    ⌜args = [h, n, m', dH, locU, locV, deg] ∧ r = 0⌝ *
    bipBase h (BipBaseCfg.sequential h n m' dH locU locV) G (fun _ => none) *
    Assn.free deg n

def bipInitBaseStructCost (m' dH : ℕ) : ℕ := 900 * (m' + dH + 1) + 250

theorem bipInitBaseStructProg_meets {w : ℕ} {p : Program} {f fInitHdr fInit : ℕ}
    (hp : p.procs[f]? = some (bipInitBaseStructProg fInitHdr fInit))
    (hHdr : Meets w p fInitHdr (bipBaseInitHeaderSpec.withCost fun _ _ => 75))
    (hInit : Meets w p fInit (bipBaseInitSpec.withCost fun x _ => 900 * (x.1.m + x.1.Δ + 1))) :
    Meets w p f ((bipInitBaseStructSpec w).withCost fun x _ =>
      bipInitBaseStructCost x.2.1 x.2.2.1) := by
  sep_enter ⟨n, m', dH, G, uArr, vArr⟩ with hdH hmax hrep hspace
  have hcost : bipInitBaseStructCost m' dH = 900 * (m' + dH + 1) + 250 := rfl
  have hsp : bipBaseSpace n m' dH = n * dH + n + 4 * dH + 14 * m' + 22 := rfl
  have hnd_lt : n * dH < 2 ^ w := by omega
  sep_words
  set cfg := BipBaseCfg.sequential h n m' dH locU locV
  have hpool_pos : 0 < cfg.vsPoolBase := by
    dsimp only [cfg, BipBaseCfg.sequential]; omega
  have hsplit_cfg : Assn.free h (bipBaseSpace n m' dH) =
      Assn.free h 12 * Assn.free cfg.phiBase cfg.m * Assn.free cfg.incBase (cfg.n * cfg.Δ) *
      Assn.free cfg.ccBase (3 * cfg.Δ + cfg.m + 4) * Assn.free cfg.ccHeadBase (cfg.Δ + 1) *
      Assn.free cfg.ccPrevBase cfg.m * Assn.free cfg.ccNextBase cfg.m *
      Assn.free cfg.vsH 5 * Assn.free cfg.vsAddrBase cfg.n *
      Assn.free cfg.vsTouchedBase (2 * cfg.m) * Assn.free cfg.vsPoolBase (8 * cfg.m) :=
    free_split_bipBase h n m' dH locU locV
  sep_apply hsplit_cfg
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from cfg
  all_goals try (dsimp only [cfg, BipBaseCfg.sequential] at *; omega)
  sep_step from ⟨cfg, G, uArr, vArr⟩
  all_goals try (dsimp only [cfg, BipBaseCfg.sequential] at *; first | exact hmax | omega)
  sep_run

/-! ### 3. Populating `bipBase` with `dropTwoColoring` and extracting `U₁, U₂` (`bipPopulateBaseProg`) -/

/-- Prefix list of local edge indices `j < i` whose color in `col[sub[j]]` equals `target`. -/
def popColorList (sub col : List ℕ) (target : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 =>
    popColorList sub col target i ++
      if col.getD (sub.getD i 0) 0 = target then [i] else []

theorem popColorList_length_le (sub col : List ℕ) (target : ℕ) :
    ∀ i, (popColorList sub col target i).length ≤ i
  | 0 => le_rfl
  | i + 1 => by
    unfold popColorList
    have ih := popColorList_length_le sub col target i
    split_ifs <;> simp <;> omega

theorem mem_popColorList_iff (sub col : List ℕ) (target : ℕ) :
    ∀ i j, j ∈ popColorList sub col target i ↔ j < i ∧ col.getD (sub.getD j 0) 0 = target
  | 0, j => by simp [popColorList]
  | i + 1, j => by
    unfold popColorList
    rw [List.mem_append, mem_popColorList_iff sub col target i j]
    by_cases hc : col.getD (sub.getD i 0) 0 = target
    · simp only [hc, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨Nat.lt_succ_self _, hc⟩
      · rintro ⟨h1, h2⟩
        by_cases hji : j = i
        · exact Or.inr hji
        · exact Or.inl ⟨by omega, h2⟩
    · simp only [hc, ↓reduceIte, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        have hne : j ≠ i := fun h => hc (h ▸ h2)
        exact ⟨by omega, h2⟩

theorem popColorList_nodup (sub col : List ℕ) (target : ℕ) :
    ∀ i, (popColorList sub col target i).Nodup
  | 0 => List.nodup_nil
  | i + 1 => by
    unfold popColorList
    have ih := popColorList_nodup sub col target i
    split_ifs
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy
      exact Nat.lt_irrefl x ((mem_popColorList_iff sub col target x x).mp hx).1
    · rw [List.append_nil]; exact ih

theorem edgeFinsetOfList_popColorList {n : ℕ} {sub col : List ℕ}
    {G : EdgeGraph (Fin n) (Fin sub.length)} (huniv : G.edges = Finset.univ)
    {target : ℕ} (ht : 1 ≤ target) :
    edgeFinsetOfList sub.length (popColorList sub col target sub.length) =
      G.colorClass (localColOfGlobal col sub) target := by
  ext e
  rw [mem_edgeFinsetOfList_iff, mem_colorClass, mem_popColorList_iff,
    localColOfGlobal_eq_some_iff, List.getD_eq_getElem sub 0 e.2]
  simp only [huniv, Finset.mem_univ, true_and, e.2, true_and]
  exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩

/-- Prefix of `χ₀` containing colors of edges `j < i` and `none` for `j ≥ i`. -/
def popChiPrefix {m' : ℕ} (χ₀ : Fin m' → Option ℕ) (i : ℕ) : Fin m' → Option ℕ :=
  fun j => if j.1 < i then χ₀ j else none

theorem popChiPrefix_zero {m' : ℕ} (χ₀ : Fin m' → Option ℕ) :
    popChiPrefix χ₀ 0 = fun _ => none := by
  funext j; simp [popChiPrefix]

theorem popChiPrefix_full {m' : ℕ} (χ₀ : Fin m' → Option ℕ) :
    popChiPrefix χ₀ m' = χ₀ := by
  funext j; simp [popChiPrefix, j.2]

theorem popChiPrefix_succ_none {m' : ℕ} {χ₀ : Fin m' → Option ℕ} {i : ℕ} (hi : i < m')
    (hnone : χ₀ ⟨i, hi⟩ = none) :
    popChiPrefix χ₀ (i + 1) = popChiPrefix χ₀ i := by
  funext j
  simp only [popChiPrefix]
  by_cases hji : j.1 = i
  · have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
    subst hjeq; simp [hnone]
  · have hiff : (j.1 < i + 1) ↔ (j.1 < i) := by omega
    simp [hiff]

theorem popChiPrefix_succ_some {m' : ℕ} {χ₀ : Fin m' → Option ℕ} {i c : ℕ} (hi : i < m')
    (hsome : χ₀ ⟨i, hi⟩ = some c) :
    Function.update (popChiPrefix χ₀ i) ⟨i, hi⟩ (some c) = popChiPrefix χ₀ (i + 1) := by
  funext j
  by_cases hji : j = ⟨i, hi⟩
  · subst hji; simp [popChiPrefix, hsome]
  · rw [Function.update_of_ne hji]
    simp only [popChiPrefix]
    have hne : j.1 ≠ i := fun h => hji (Fin.ext h)
    have hiff : (j.1 < i) ↔ (j.1 < i + 1) := by omega
    simp [hiff]

theorem popChiPrefix_miss_of_partial {n m' Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m')}
    {χ₀ : Fin m' → Option ℕ} (hpart : G.IsPartialColoring Δ χ₀) (huniv : G.edges = Finset.univ)
    {i c : ℕ} (hi : i < m') (hsome : χ₀ ⟨i, hi⟩ = some c) :
    c ∈ Finset.Icc 1 Δ ∧
    ∀ w ∈ G.ends ⟨i, hi⟩, c ∈ G.miss Δ (popChiPrefix χ₀ i) w := by
  have he : (⟨i, hi⟩ : Fin m') ∈ G.edges := by rw [huniv]; exact Finset.mem_univ _
  have hc_b := hpart.1 ⟨i, hi⟩ he c hsome
  refine ⟨Finset.mem_Icc.mpr hc_b, fun w hw => ?_⟩
  rw [mem_miss]
  refine ⟨hc_b, fun e' he' hw' hce' => ?_⟩
  simp only [popChiPrefix] at hce'
  split_ifs at hce' with hlt
  have hne : e' ≠ ⟨i, hi⟩ := fun h => by subst h; exact Nat.lt_irrefl i hlt
  exact hpart.2 e' he' ⟨i, hi⟩ he hne ⟨w, hw', hw⟩ c hce' hsome

/-- Appending one element `v` into the zero-padded slot `xs.length` of `xs ++ replicate (m - xs.length) 0`. -/
theorem list_set_append_replicate {xs : List ℕ} {m v : ℕ} (hlt : xs.length < m) :
    (xs ++ List.replicate (m - xs.length) 0).set xs.length v =
      (xs ++ [v]) ++ List.replicate (m - (xs.length + 1)) 0 := by
  rw [List.set_append]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.append_assoc]
  congr 1
  obtain ⟨r, hr⟩ : ∃ r, m - xs.length = r + 1 := ⟨m - xs.length - 1, by omega⟩
  rw [hr, show m - (xs.length + 1) = r by omega]
  simp [List.replicate_succ]

/-- Scan `sub[0 .. m' - 1]`: collect edges of color `a` into `u1Buf`, edges of color `b` into
`u2Buf`, insert all other edges with `relabelDropTwo a b c` into `bipBase` via `fColor`, and
store `(u1Len, u2Len)` at `out2[0 .. 1]`. -/
wram_def bipPopulateBaseProg (fColor : ℕ) (baseH, sub, m', col, a, b, u1Buf, u2Buf, out2) {
  k1 := 0
  k2 := 0
  for i in 0 .. m' {
    e := mem[sub + i]
    c := mem[col + e]
    if c == a {
      mem[u1Buf + k1] := i
      k1 := k1 + 1
    } else {
      if c == b {
        mem[u2Buf + k2] := i
        k2 := k2 + 1
      } else {
        c' := c
        if b < c {
          c' := c - 2
        } else {
          if a < c {
            c' := c - 1
          }
        }
        r := fColor(baseH, i, c')
      }
    }
  }
  mem[out2] := k1
  mem[out2 + 1] := k2
  return 0
}

def bipPopulateBaseSpec (w : ℕ) :
    Spec (Σ (n : ℕ) (sub : List ℕ),
      EdgeGraph (Fin n) (Fin sub.length) × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨n, sub, G, h, dH, locU, locV, col, a, b⟩ args =>
    let cfg := BipBaseCfg.sequential h n sub.length dH locU locV
    ⨆ (subP : ℕ) (colP : ℕ) (u1P : ℕ) (u2P : ℕ) (out2 : ℕ),
      ⌜args = [h, subP, sub.length, colP, a, b, u1P, u2P, out2] ∧
        (∀ e ∈ sub, e < col.length) ∧
        1 ≤ a ∧ a < b ∧ b ≤ dH + 2 ∧
        G.edges = Finset.univ ∧
        G.IsFullColoring (dH + 2) (localColOfGlobal col sub) ∧
        sub.length + 1 < 2 ^ w ∧ dH + 3 < 2 ^ w⌝ *
      bipBase h cfg G (fun _ => none) *
      Assn.list subP sub * Assn.list colP col *
      Assn.free u1P sub.length * Assn.free u2P sub.length *
      (out2 ↦ 0) * (out2 + 1 ↦ 0)
  post := fun ⟨n, sub, G, h, dH, locU, locV, col, a, b⟩ args r =>
    let cfg := BipBaseCfg.sequential h n sub.length dH locU locV
    let χ_loc := localColOfGlobal col sub
    let χ₀ := dropTwoColoring a b χ_loc
    let u1L := popColorList sub col a sub.length
    let u2L := popColorList sub col b sub.length
    ⨆ (subP : ℕ) (colP : ℕ) (u1P : ℕ) (u2P : ℕ) (out2 : ℕ),
      ⌜args = [h, subP, sub.length, colP, a, b, u1P, u2P, out2] ∧ r = 0 ∧
        u1L.length ≤ sub.length ∧ u2L.length ≤ sub.length ∧
        u1L.Nodup ∧ u2L.Nodup ∧
        (∀ x ∈ u1L, x < sub.length) ∧ (∀ x ∈ u2L, x < sub.length) ∧
        edgeFinsetOfList sub.length u1L = G.colorClass χ_loc a ∧
        edgeFinsetOfList sub.length u2L = G.colorClass χ_loc b⌝ *
      bipBase h cfg G χ₀ *
      Assn.list subP sub * Assn.list colP col *
      Assn.list u1P (u1L ++ List.replicate (sub.length - u1L.length) 0) *
      Assn.list u2P (u2L ++ List.replicate (sub.length - u2L.length) 0) *
      (out2 ↦ u1L.length) * (out2 + 1 ↦ u2L.length)

def bipPopulateBaseCost (m' : ℕ) : ℕ := 750 * m' + 80

theorem bipPopulateBaseProg_meets {w : ℕ} {p : Program} {f fColor : ℕ}
    (hp : p.procs[f]? = some (bipPopulateBaseProg fColor))
    (hCol : Meets w p fColor (bipBaseColorSpec.withCost fun _ _ => 645)) :
    Meets w p f ((bipPopulateBaseSpec w).withCost fun x _ => bipPopulateBaseCost x.2.1.length) := by
  sep_enter ⟨n, sub, G, h, dH, locU, locV, col, a, b⟩ with hsub_lt ha hab hb huniv hfull hmw hdw
  have hcost : bipPopulateBaseCost sub.length = 750 * sub.length + 80 := rfl
  sep_words
  set cfg := BipBaseCfg.sequential h n sub.length dH locU locV
  set χ_loc := localColOfGlobal col sub
  set χ₀ := dropTwoColoring a b χ_loc
  have hdrop := dropTwoColoring_spec hfull ha hab hb
  have hpart0 : G.IsPartialColoring dH χ₀ := hdrop.1
  have hpref0 : bipBase h cfg G (fun _ => none) = bipBase h cfg G (popChiPrefix χ₀ 0) :=
    congrArg (bipBase h cfg G) (popChiPrefix_zero χ₀).symm
  have hu1_0 : Assn.free u1P sub.length =
      Assn.list u1P (popColorList sub col a 0 ++ List.replicate (sub.length - (popColorList sub col a 0).length) 0) := rfl
  have hu2_0 : Assn.free u2P sub.length =
      Assn.list u2P (popColorList sub col b 0 ++ List.replicate (sub.length - (popColorList sub col b 0).length) 0) := rfl
  sep_apply hpref0
  sep_apply hu1_0
  sep_apply hu2_0
  sep_step; sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
    let u1i := popColorList sub col a i
    let u2i := popColorList sub col b i
    ⟨[h, subP, sub.length, colP, a, b, u1P, u2P, out2,
      u1i.length, u2i.length, i, t.1, t.2.1, t.2.2.1, t.2.2.2],
     i ≤ sub.length,
     725 * (sub.length - i) + 35,
     [bipBase h cfg G (popChiPrefix χ₀ i),
      Assn.list subP sub, Assn.list colP col,
      Assn.list u1P (u1i ++ List.replicate (sub.length - u1i.length) 0),
      Assn.list u2P (u2i ++ List.replicate (sub.length - u2i.length) 0),
      out2 ↦ 0, out2 + 1 ↦ 0]⟩) with ⟨te, tc, tc', tr⟩
  · have he_lt : sub[i]'hhi < col.length := hsub_lt _ (List.getElem_mem hhi)
    have hu1_le : (popColorList sub col a i).length ≤ i := popColorList_length_le sub col a i
    have hu2_le : (popColorList sub col b i).length ≤ i := popColorList_length_le sub col b i
    have hc_getD : col.getD (sub.getD i 0) 0 = col[sub[i]'hhi]'he_lt := by
      rw [List.getD_eq_getElem sub 0 hhi, List.getD_eq_getElem col 0 he_lt]
    have hc_pos : 1 ≤ col[sub[i]'hhi]'he_lt ∧ col[sub[i]'hhi]'he_lt ≤ dH + 2 := by
      have hne := hfull.2 ⟨i, hhi⟩ (by rw [huniv]; exact Finset.mem_univ _)
      have hnz : col[sub[i]'hhi]'he_lt ≠ 0 := by
        intro h0
        apply hne
        rw [localColOfGlobal_eq_none_iff, List.getD_eq_getElem col 0 he_lt]
        exact h0
      have hsome : χ_loc ⟨i, hhi⟩ = some (col[sub[i]'hhi]'he_lt) :=
        localColOfGlobal_eq_some_iff.mpr ⟨List.getD_eq_getElem col 0 he_lt, hnz⟩
      exact hfull.1.1 ⟨i, hhi⟩ (by rw [huniv]; exact Finset.mem_univ _) _ hsome
    have hχ_loc_eq : χ_loc ⟨i, hhi⟩ = some (col[sub[i]'hhi]'he_lt) :=
      localColOfGlobal_eq_some_iff.mpr ⟨List.getD_eq_getElem col 0 he_lt, by omega⟩
    sep_step; sep_step
    have hc_val : c = col[sub[i]'hhi]'he_lt := by exact hc
    sep_step
    · -- Branch `c == a`
      have hca : col.getD (sub.getD i 0) 0 = a := by rw [hc_getD, ← hc_val]; exact hcond
      have hcb : col.getD (sub.getD i 0) 0 ≠ b := by omega
      have hχ0_none : χ₀ ⟨i, hhi⟩ = none := by
        simp [χ₀, dropTwoColoring, hχ_loc_eq, ← hc_val, hcond]
      have hpref_eq : popChiPrefix χ₀ (i + 1) = popChiPrefix χ₀ i :=
        popChiPrefix_succ_none hhi hχ0_none
      have hu1_succ : popColorList sub col a (i + 1) = popColorList sub col a i ++ [i] := by
        conv_lhs => unfold popColorList
        rw [hca]; simp
      have hu2_succ : popColorList sub col b (i + 1) = popColorList sub col b i := by
        conv_lhs => unfold popColorList
        simp only [hcb, ↓reduceIte, List.append_nil]
      sep_apply (congrArg (bipBase h cfg G) hpref_eq.symm)
      sep_run
      all_goals first
        | (rw [hu1_succ]; simp; done)
        | (rw [hu1_succ]; simp only [List.length_append, List.length_singleton];
           exact list_set_append_replicate (by omega))
    · sep_step
      · -- Branch `c == b` (and `c ≠ a`)
        have hca : col.getD (sub.getD i 0) 0 ≠ a := by rw [hc_getD, ← hc_val]; exact hcond
        have hcb : col.getD (sub.getD i 0) 0 = b := by rw [hc_getD, ← hc_val]; exact hcond_1
        have hχ0_none : χ₀ ⟨i, hhi⟩ = none := by
          simp [χ₀, dropTwoColoring, hχ_loc_eq, ← hc_val, hcond_1]
        have hpref_eq : popChiPrefix χ₀ (i + 1) = popChiPrefix χ₀ i :=
          popChiPrefix_succ_none hhi hχ0_none
        have hu1_succ : popColorList sub col a (i + 1) = popColorList sub col a i := by
          conv_lhs => unfold popColorList
          simp only [hca, ↓reduceIte, List.append_nil]
        have hu2_succ : popColorList sub col b (i + 1) = popColorList sub col b i ++ [i] := by
          conv_lhs => unfold popColorList
          rw [hcb]; simp
        sep_apply (congrArg (bipBase h cfg G) hpref_eq.symm)
        sep_run
        all_goals first
          | (rw [hu2_succ]; simp; done)
          | (rw [hu2_succ]; simp only [List.length_append, List.length_singleton];
             exact list_set_append_replicate (by omega))
      · -- Branch `c ≠ a ∧ c ≠ b`: relabel and call `bipBaseColor`
        have hca : col.getD (sub.getD i 0) 0 ≠ a := by rw [hc_getD, ← hc_val]; exact hcond
        have hcb : col.getD (sub.getD i 0) 0 ≠ b := by rw [hc_getD, ← hc_val]; exact hcond_1
        have hrel_eq : χ₀ ⟨i, hhi⟩ = some (relabelDropTwo a b c) := by
          simp [χ₀, dropTwoColoring, hχ_loc_eq, ← hc_val, hcond, hcond_1]
        have hmiss := popChiPrefix_miss_of_partial hpart0 huniv hhi hrel_eq
        have hu1_succ : popColorList sub col a (i + 1) = popColorList sub col a i := by
          conv_lhs => unfold popColorList
          simp only [hca, ↓reduceIte, List.append_nil]
        have hu2_succ : popColorList sub col b (i + 1) = popColorList sub col b i := by
          conv_lhs => unfold popColorList
          simp only [hcb, ↓reduceIte, List.append_nil]
        have huncol_i : popChiPrefix χ₀ i ⟨i, hhi⟩ = none := by simp [popChiPrefix]
        have hupd : Function.update (popChiPrefix χ₀ i) ⟨i, hhi⟩ (some (relabelDropTwo a b c)) =
            popChiPrefix χ₀ (i + 1) :=
          popChiPrefix_succ_some hhi hrel_eq
        sep_step; sep_step
        · -- `b < c`
          have hc'_eq : c - 2 = relabelDropTwo a b c := by
            unfold relabelDropTwo
            simp only [show ¬ (c < a) by omega, show ¬ (c < b) by omega, ↓reduceIte]
          sep_step
          sep_step from ⟨cfg, G, popChiPrefix χ₀ i⟩
          · rw [hc'_eq]; exact hmiss.1
          · rw [hc'_eq]; exact ⟨hhi, huncol_i, hmiss.2⟩
          · exact (h_2 hhi).trans (by rw [hc'_eq]; exact hupd)
        · sep_step
          · -- `a < c ≤ b`
            have hc'_eq : c - 1 = relabelDropTwo a b c := by
              unfold relabelDropTwo
              simp only [show ¬ (c < a) by omega, show c < b by omega, ↓reduceIte]
            sep_step
            sep_step from ⟨cfg, G, popChiPrefix χ₀ i⟩
            · rw [hc'_eq]; exact hmiss.1
            · rw [hc'_eq]; exact ⟨hhi, huncol_i, hmiss.2⟩
            · exact (h_2 hhi).trans (by rw [hc'_eq]; exact hupd)
          · -- `c < a`
            have hc'_eq : c = relabelDropTwo a b c := by
              unfold relabelDropTwo
              simp only [show c < a by omega, ↓reduceIte]
            sep_step
            sep_step from ⟨cfg, G, popChiPrefix χ₀ i⟩
            · rw [hc'_eq]; exact hmiss.1
            · rw [hc'_eq]; exact ⟨hhi, huncol_i, hmiss.2⟩
            · exact (h_2 hhi).trans (by rw [hc'_eq]; exact hupd)
  · sep_apply (congrArg (bipBase h cfg G) (popChiPrefix_full χ₀))
    sep_run
    · exact popColorList_length_le sub col a sub.length
    · exact popColorList_length_le sub col b sub.length
    · exact popColorList_nodup sub col a sub.length
    · exact popColorList_nodup sub col b sub.length
    · exact fun x hx => ((mem_popColorList_iff sub col a sub.length x).mp hx).1
    · exact fun x hx => ((mem_popColorList_iff sub col b sub.length x).mp hx).1
    · exact edgeFinsetOfList_popColorList huniv ha
    · exact edgeFinsetOfList_popColorList huniv (by omega)

end Sec3Top

end Vizing
