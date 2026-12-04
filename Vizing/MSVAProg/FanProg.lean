module

public import Vizing.MSVA.FanAlg
public import Vizing.MSVAProg.FanHelpers

/-!
# Vizing Fan WordRAM Programs (`FirstVizingFan` and `NextVizingFan`)

This file implements and verifies the hashmap-free WordRAM programs for **Algorithm A.1**
(`firstVizingFanProg`) and **Algorithm A.2** (`nextVizingFanProg`) of [Dhawan24] (and [BernshteynD23]
at `μ = 1`), using the monotone `cursor` array (`Vizing/MSVA/FanAlg.lean`, `firstVizingFanCursor_eq`,
`nextVizingFanCursor_eq`) and returning all scratch arrays (`used`, `cursor`, `inFan`) zeroed:

* `vizingFanProg`: unified cursor-based fan construction matching `vizingFanCursorLoop` step for
  step (`stopColor = 0` for `FirstVizingFan`, `stopColor = β` for `NextVizingFan`) in
  `O(Δ * (Δ + κ) + 1)` time.
* `firstVizingFanProg` / `firstVizingFanProg_meets`: exact match to `Vizing.MSVA.firstVizingFan`.
* `nextVizingFanProg` / `nextVizingFanProg_meets`: exact match to `Vizing.MSVA.nextVizingFan`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### Fuel independence of `vizingFanCursorLoop` -/

private theorem nbrEdge_mem_incident {V E : Type*} [DecidableEq V]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {x : V} {η : ℕ} {e : E}
    (h : nbrEdge G φ x η = some e) : e ∈ G.incident x := by
  classical
  unfold nbrEdge at h
  split_ifs at h with hex
  · cases h; exact hex.choose_spec.1

private theorem fan_length_le_deg_gen {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {x : V} {F : List E}
    (hnd : F.Nodup) (hinc : ∀ e ∈ F, e ∈ G.edges ∧ x ∈ G.ends e) :
    F.length ≤ G.deg x := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (fun e he => by
    have hm := List.mem_toFinset.mp he
    exact EdgeGraph.mem_incident.mpr (hinc e hm))

theorem vizingFanCursorLoop_fuel_indep {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (x : V) (base : V → Finset ℕ)
    (stopColor : Option ℕ) :
    ∀ {f₁ f₂ : ℕ} {F : List E} {yk : V} {cur : V → ℕ} {s : ℕ},
      F.Nodup → (∀ e ∈ F, e ∈ G.edges ∧ x ∈ G.ends e) →
      G.deg x + 1 ≤ F.length + f₁ → G.deg x + 1 ≤ F.length + f₂ →
      vizingFanCursorLoop G κ φ x base stopColor f₁ F yk cur s =
        vizingFanCursorLoop G κ φ x base stopColor f₂ F yk cur s
  | 0, _, F, _, _, _, hnd, hinc, hf1, _ => by
      have hle := fan_length_le_deg_gen hnd hinc
      omega
  | _ + 1, 0, F, _, _, _, hnd, hinc, _, hf2 => by
      have hle := fan_length_le_deg_gen hnd hinc
      omega
  | f₁ + 1, f₂ + 1, F, yk, cur, s, hnd, hinc, hf1, hf2 => by
      simp only [vizingFanCursorLoop]
      split_ifs with hne hmiss hstop
      · rfl
      · rfl
      · cases hnbr : nbrEdge G φ x _ with
        | none => rfl
        | some eNext =>
          dsimp only
          split_ifs with hmem hxNext
          · rfl
          · have he_inc := EdgeGraph.mem_incident.mp (nbrEdge_mem_incident hnbr)
            refine vizingFanCursorLoop_fuel_indep G κ φ x base stopColor ?_ ?_ ?_ ?_
            · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
                fun a ha b hb hab => hmem (by rw [List.mem_singleton.mp hb] at hab; rwa [← hab])⟩
            · intro e he
              rcases List.mem_append.mp he with heF | heS
              · exact hinc e heF
              · rw [List.mem_singleton.mp heS]; exact he_inc
            · simp only [List.length_append, List.length_singleton]; omega
            · simp only [List.length_append, List.length_singleton]; omega
          · rfl
      · rfl

/-! ### 1. Unified Vizing fan procedure `vizingFanProg` -/

/-- Unified cursor-based Vizing fan construction (`FirstVizingFan` when `stopColor = 0`,
`NextVizingFan` when `stopColor = β ≥ 1`). Stores `F` in `fanBuf[0 .. fLen - 1]`, writes
`[fLen, retCol, retIdx]` into `out3[0..2]`, restores `used`, `cursor`, `inFan` to all zeros,
and returns `fLen`. -/
wram_def vizingFanProg (otherEndP findEdgeP nextMissP iteEqP cleanP : ℕ)
    (edges, head, next, col, used, cursor, inFan, fanBuf, out3, kappa, maxDeg, e0, x, stopColor) {
  y0 := otherEndP(edges, e0, x)
  mem[fanBuf] := e0
  mem[inFan + e0] := 1
  fLen := 1
  yk := y0
  retCol := 0
  retIdx := 1
  fuel := maxDeg
  while fuel {
    cur := mem[cursor + yk]
    skipC := iteEqP(yk, y0, stopColor)
    eta := nextMissP(head, next, col, used, yk, kappa, cur, skipC)
    if eta == 0 {
      retCol := 0
      retIdx := fLen
      fuel := 0
    } else {
      mem[cursor + yk] := eta
      eNext1 := findEdgeP(head, next, col, x, eta)
      if eNext1 == 0 {
        retCol := eta
        retIdx := fLen
        fuel := 0
      } else {
        if eta == stopColor {
          retCol := eta
          retIdx := fLen
          fuel := 0
        } else {
          eNext := eNext1 - 1
          pos1 := mem[inFan + eNext]
          if pos1 {
            retCol := eta
            retIdx := pos1 - 1
            fuel := 0
          } else {
            mem[fanBuf + fLen] := eNext
            mem[inFan + eNext] := fLen + 1
            fLen := fLen + 1
            retIdx := fLen
            yk := otherEndP(edges, eNext, x)
            fuel := fuel - 1
          }
        }
      }
    }
  }
  r := cleanP(edges, x, fanBuf, fLen, cursor, inFan)
  mem[out3] := fLen
  mem[out3 + 1] := retCol
  mem[out3 + 2] := retIdx
  return fLen
}

/-- Specification parameter for `vizingFanProg`. -/
structure VizingFanArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e
  stopColor : ℕ
  fanCap : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ

/-- The `Option ℕ` stop color corresponding to `stopColor : ℕ` (`0` = `none`, `β ≥ 1` = `some β`). -/
def stopColorOpt (stopColor : ℕ) : Option ℕ :=
  if stopColor = 0 then none else some stopColor

/-- Per-vertex base palette for `vizingFanCursorLoop` corresponding to `stopColor`. -/
def fanBasePalette (a : VizingFanArg) : Fin a.n → Finset ℕ :=
  let G := EdgeGraph.ofEdgeList a.es a.hloop
  if a.stopColor = 0 then fun z => G.miss a.κ a.φ z
  else
    let y0 := G.otherEnd a.hx
    Function.update (fun z => G.miss a.κ a.φ z) y0 ((G.miss a.κ a.φ y0).erase a.stopColor)

/-- Mathematical output of `vizingFanCursorLoop` for `a : VizingFanArg`. -/
noncomputable def vizingFanModelOut (a : VizingFanArg) : FanOut (Fin a.es.length) :=
  let G := EdgeGraph.ofEdgeList a.es a.hloop
  vizingFanCursorLoop G a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
    (G.deg a.x) [a.e] (G.otherEnd a.hx) (fun _ => 0) 0

theorem vizingFanModelOut_first (a : VizingFanArg) (h0 : a.stopColor = 0) :
    vizingFanModelOut a =
      firstVizingFan (EdgeGraph.ofEdgeList a.es a.hloop) a.κ a.φ a.e a.hx := by
  unfold vizingFanModelOut fanBasePalette stopColorOpt
  simp only [h0, ↓reduceIte]
  exact firstVizingFanCursor_eq _ _ _ _ _

theorem vizingFanModelOut_next (a : VizingFanArg) (hpos : 1 ≤ a.stopColor) :
    vizingFanModelOut a =
      nextVizingFan (EdgeGraph.ofEdgeList a.es a.hloop) a.κ a.φ a.e a.hx a.stopColor := by
  unfold vizingFanModelOut fanBasePalette stopColorOpt
  have hne : a.stopColor ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact nextVizingFanCursor_eq _ _ _ _ _ _

/-- Per-iteration credit budget for `vizingFanProg`. -/
def vizingFanIterCost (Δ κ : ℕ) : ℕ :=
  140 * Δ + 35 * κ + 320

/-- Total credit budget for `vizingFanProg`: `O(Δ * (Δ + κ) + 1)`. -/
def vizingFanCost (Δ κ : ℕ) : ℕ :=
  Δ * vizingFanIterCost Δ κ + 80 * Δ + 120

/-- Specification of `vizingFanProg`. -/
def vizingFanProgSpec (w : ℕ) : Spec VizingFanArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.stopColor] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        a.Δ ≤ a.fanCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (List.replicate a.fanCap 0) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2)
  post := fun a args r =>
    let out := vizingFanModelOut a
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.stopColor] ∧
        r = out.fan.length ∧ out.fan.length ≤ a.Δ⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (finPad a.fanCap out.fan) *
      (outP ↦ out.fan.length) * ((outP + 1) ↦ out.color) * ((outP + 2) ↦ out.idx)

private theorem base_eq_erase_skip {a : VizingFanArg} (yk : Fin a.n) :
    fanBasePalette a yk =
      ((EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ yk).erase
        (if yk.val = ((EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx).val
          then a.stopColor else 0) := by
  unfold fanBasePalette
  by_cases hs : a.stopColor = 0
  · simp only [hs, ↓reduceIte, ite_self]
    exact (Finset.erase_eq_of_notMem (fun hm => by
      have := (EdgeGraph.mem_miss.mp hm).1; omega)).symm
  · simp only [hs, ↓reduceIte]
    by_cases hy : yk.val = ((EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx).val
    · have hy' : yk = (EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx := Fin.ext hy
      simp [hy']
    · have hy' : yk ≠ (EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx :=
        fun h => hy (congrArg Fin.val h)
      simp only [hy, ↓reduceIte, Function.update_of_ne hy']
      exact (Finset.erase_eq_of_notMem (fun hm => by
        have := (EdgeGraph.mem_miss.mp hm).1; omega)).symm

private theorem fanInv_init (a : VizingFanArg) (hdeg : ∀ z : Fin a.n, (EdgeGraph.ofEdgeList a.es a.hloop).deg z ≤ a.Δ) :
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let out := vizingFanModelOut a
    let r := vizingFanCursorLoop G a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
      a.Δ [a.e] (G.otherEnd a.hx) (fun _ => 0) 0
    r.fan = out.fan ∧ r.color = out.color ∧ r.idx = out.idx := by
  dsimp only [vizingFanModelOut]
  have h1 := hdeg a.x
  have heq := vizingFanCursorLoop_fuel_indep (EdgeGraph.ofEdgeList a.es a.hloop)
    a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
    (f₁ := a.Δ) (f₂ := (EdgeGraph.ofEdgeList a.es a.hloop).deg a.x)
    (F := [a.e]) (yk := (EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx) (cur := fun _ => 0) (s := 0)
    (List.nodup_singleton a.e)
    (fun e' he' => by rw [List.mem_singleton.mp he']; exact ⟨by simp [EdgeGraph.ofEdgeList], a.hx⟩)
    (by simp; omega) (by simp)
  rw [heq]; exact ⟨rfl, rfl, rfl⟩

private def fanLoopInv (a : VizingFanArg) (F : List (Fin a.es.length)) (yk : Fin a.n)
    (cur : Fin a.n → ℕ) (fuel retCol retIdx : ℕ) : Prop :=
  let G := EdgeGraph.ofEdgeList a.es a.hloop
  let out := vizingFanModelOut a
  F.Nodup ∧
  (∀ e ∈ F, a.x ∈ G.ends e) ∧
  1 ≤ F.length ∧ F.length ≤ a.Δ ∧
  (∀ v : Fin a.n, cur v ≤ a.κ) ∧
  (∀ v : Fin a.n, cur v ≠ 0 → v ∈ fanLeaves G a.x F) ∧
  (fuel = 0 → F = out.fan ∧ retCol = out.color ∧ retIdx = out.idx) ∧
  (0 < fuel →
    retCol = 0 ∧ retIdx = F.length ∧
    yk ∈ fanLeaves G a.x F ∧
    let r := vizingFanCursorLoop G a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
      fuel F yk cur 0
    r.fan = out.fan ∧ r.color = out.color ∧ r.idx = out.idx)

private theorem fanStep_some_facts (a : VizingFanArg) {F : List (Fin a.es.length)}
    {yk : Fin a.n} {cur : Fin a.n → ℕ} {skipC cur_1 : ℕ}
    (hcurκ : ∀ v : Fin a.n, cur v ≤ a.κ)
    (hsupp : ∀ v : Fin a.n, cur v ≠ 0 → v ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x F)
    (hyk_leaf : yk ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x F)
    (hcur_eq : cur_1 = cur yk)
    (hskip : skipC = if yk.val = ((EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx).val then a.stopColor else 0)
    (hne : ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty) :
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let eta := nextMissVal a.hloop a.κ a.φ yk cur_1 skipC
    eta = ((fanBasePalette a yk).filter (cur yk < ·)).min' hne ∧
    eta ∈ Finset.Icc 1 a.κ ∧ 1 ≤ eta ∧ eta ≤ a.κ ∧
    (∀ v : Fin a.n, Function.update cur yk eta v ≤ a.κ) ∧
    (∀ v : Fin a.n, Function.update cur yk eta v ≠ 0 → v ∈ fanLeaves G a.x F) := by
  let G := EdgeGraph.ofEdgeList a.es a.hloop
  have hbase : fanBasePalette a yk = (G.miss a.κ a.φ yk).erase skipC := by
    rw [hskip]; exact base_eq_erase_skip (a := a) yk
  have hS_eq : ((fanBasePalette a yk).filter (cur yk < ·)) =
      ((G.miss a.κ a.φ yk).erase skipC).filter (cur_1 < ·) := by
    rw [hbase, hcur_eq]
  have hne' : (((EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ yk).erase skipC |>.filter (cur_1 < ·)).Nonempty :=
    hS_eq ▸ hne
  have heta_eq : nextMissVal a.hloop a.κ a.φ yk cur_1 skipC =
      ((fanBasePalette a yk).filter (cur yk < ·)).min' hne := by
    simp only [nextMissVal, hne', ↓reduceDIte]
    congr 1; exact hS_eq.symm
  have heta_mem : nextMissVal a.hloop a.κ a.φ yk cur_1 skipC ∈ (fanBasePalette a yk).filter (cur yk < ·) := by
    rw [heta_eq]; exact Finset.min'_mem _ hne
  have heta_miss_yk : nextMissVal a.hloop a.κ a.φ yk cur_1 skipC ∈ G.miss a.κ a.φ yk := by
    have h1 := (Finset.mem_filter.mp heta_mem).1
    rw [hbase] at h1; exact Finset.mem_of_mem_erase h1
  have heta_Icc : nextMissVal a.hloop a.κ a.φ yk cur_1 skipC ∈ Finset.Icc 1 a.κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp heta_miss_yk).1
  have heta_pos : 1 ≤ nextMissVal a.hloop a.κ a.φ yk cur_1 skipC := (Finset.mem_Icc.mp heta_Icc).1
  have heta_le : nextMissVal a.hloop a.κ a.φ yk cur_1 skipC ≤ a.κ := (Finset.mem_Icc.mp heta_Icc).2
  refine ⟨heta_eq, heta_Icc, heta_pos, heta_le, ?_, ?_⟩
  · intro v
    by_cases hvy : v = yk
    · subst hvy; simpa using heta_le
    · rw [Function.update_of_ne hvy]; exact hcurκ v
  · intro v hv
    by_cases hvy : v = yk
    · subst hvy; exact hyk_leaf
    · rw [Function.update_of_ne hvy] at hv; exact hsupp v hv

private theorem fanStep_none_eq (a : VizingFanArg) {yk : Fin a.n} {cur : Fin a.n → ℕ}
    {skipC cur_1 : ℕ}
    (hcur_eq : cur_1 = cur yk)
    (hskip : skipC = if yk.val = ((EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hx).val then a.stopColor else 0)
    (hne : ¬ ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty) :
    nextMissVal a.hloop a.κ a.φ yk cur_1 skipC = 0 := by
  have hbase : fanBasePalette a yk = ((EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ yk).erase skipC := by
    rw [hskip]; exact base_eq_erase_skip (a := a) yk
  have hne' : ¬ (((EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ yk).erase skipC |>.filter (cur_1 < ·)).Nonempty := by
    intro h; exact hne (by rw [hbase, ← hcur_eq]; exact h)
  simp only [nextMissVal, hne', ↓reduceDIte]

private theorem nbrEdge_eq_none_of_miss {a : VizingFanArg} {eta : ℕ}
    (hmx : eta ∈ (EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ a.x) :
    nbrEdge (EdgeGraph.ofEdgeList a.es a.hloop) a.φ a.x eta = none := by
  classical
  unfold nbrEdge
  split_ifs with hex
  · exfalso
    obtain ⟨e', he', hc'⟩ := hex
    exact (EdgeGraph.mem_miss.mp hmx).2 e'
      (EdgeGraph.mem_incident.mp he').1 (EdgeGraph.mem_incident.mp he').2 hc'
  · rfl

private theorem fanStep_inv_none (a : VizingFanArg) {F : List (Fin a.es.length)} {yk : Fin a.n}
    {cur : Fin a.n → ℕ} {fuel : ℕ}
    (hinv : fanLoopInv a F yk cur fuel 0 F.length) (hfuel : 0 < fuel)
    (hne : ¬ ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty) :
    fanLoopInv a F yk cur 0 0 F.length := by
  rcases hinv with ⟨hnd, hFinc, hFpos, hFle, hcurκ, hsupp, _, hrun⟩
  obtain ⟨_, _, _, hmatch⟩ := hrun hfuel
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  simp only [vizingFanCursorLoop, hne, ↓reduceDIte] at hmatch
  exact ⟨hnd, hFinc, hFpos, hFle, hcurκ, hsupp, fun _ => hmatch, fun h => by omega⟩

private theorem fanStep_inv_miss_x (a : VizingFanArg) {F : List (Fin a.es.length)} {yk : Fin a.n}
    {cur : Fin a.n → ℕ} {fuel eta : ℕ}
    (hinv : fanLoopInv a F yk cur fuel 0 F.length) (hfuel : 0 < fuel)
    (hne : ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty)
    (heta_eq : eta = ((fanBasePalette a yk).filter (cur yk < ·)).min' hne)
    (hcurκ' : ∀ v : Fin a.n, Function.update cur yk eta v ≤ a.κ)
    (hsupp' : ∀ v : Fin a.n, Function.update cur yk eta v ≠ 0 →
      v ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x F)
    (hmx : eta ∈ (EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ a.x) :
    fanLoopInv a F yk (Function.update cur yk eta) 0 eta F.length := by
  rcases hinv with ⟨hnd, hFinc, hFpos, hFle, _, _, _, hrun⟩
  obtain ⟨_, _, _, hmatch⟩ := hrun hfuel
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  simp only [vizingFanCursorLoop, hne, ↓reduceDIte, ← heta_eq, hmx, ↓reduceIte] at hmatch
  exact ⟨hnd, hFinc, hFpos, hFle, hcurκ', hsupp', fun _ => hmatch, fun h => by omega⟩

private theorem fanStep_inv_stop (a : VizingFanArg) {F : List (Fin a.es.length)} {yk : Fin a.n}
    {cur : Fin a.n → ℕ} {fuel eta : ℕ}
    (hinv : fanLoopInv a F yk cur fuel 0 F.length) (hfuel : 0 < fuel)
    (hne : ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty)
    (heta_eq : eta = ((fanBasePalette a yk).filter (cur yk < ·)).min' hne)
    (heta_pos : 1 ≤ eta)
    (hcurκ' : ∀ v : Fin a.n, Function.update cur yk eta v ≤ a.κ)
    (hsupp' : ∀ v : Fin a.n, Function.update cur yk eta v ≠ 0 →
      v ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x F)
    (hmx : eta ∉ (EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ a.x)
    (hstop : eta = a.stopColor) :
    fanLoopInv a F yk (Function.update cur yk eta) 0 eta F.length := by
  rcases hinv with ⟨hnd, hFinc, hFpos, hFle, _, _, _, hrun⟩
  obtain ⟨_, _, _, hmatch⟩ := hrun hfuel
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  have hstop_opt : stopColorOpt a.stopColor = some eta := by
    unfold stopColorOpt; simp only [show a.stopColor ≠ 0 by omega, ↓reduceIte, hstop]
  simp only [vizingFanCursorLoop, hne, ↓reduceDIte, ← heta_eq, hmx, ↓reduceIte, hstop_opt] at hmatch
  exact ⟨hnd, hFinc, hFpos, hFle, hcurκ', hsupp', fun _ => hmatch, fun h => by omega⟩

private theorem fanStep_inv_cycle (a : VizingFanArg) {F : List (Fin a.es.length)} {yk : Fin a.n}
    {cur : Fin a.n → ℕ} {fuel eta : ℕ} {eNext_e : Fin a.es.length}
    (hinv : fanLoopInv a F yk cur fuel 0 F.length) (hfuel : 0 < fuel)
    (hne : ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty)
    (heta_eq : eta = ((fanBasePalette a yk).filter (cur yk < ·)).min' hne)
    (hcurκ' : ∀ v : Fin a.n, Function.update cur yk eta v ≤ a.κ)
    (hsupp' : ∀ v : Fin a.n, Function.update cur yk eta v ≠ 0 →
      v ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x F)
    (hmx : eta ∉ (EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ a.x)
    (hstop : eta ≠ a.stopColor)
    (hnbr_some : nbrEdge (EdgeGraph.ofEdgeList a.es a.hloop) a.φ a.x eta = some eNext_e)
    (hmem : eNext_e ∈ F) :
    fanLoopInv a F yk (Function.update cur yk eta) 0 eta (F.idxOf eNext_e) := by
  rcases hinv with ⟨hnd, hFinc, hFpos, hFle, _, _, _, hrun⟩
  obtain ⟨_, _, _, hmatch⟩ := hrun hfuel
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  have hstop_opt : stopColorOpt a.stopColor ≠ some eta := by
    unfold stopColorOpt
    split_ifs with hs0
    · simp
    · intro h; injection h with h'; exact hstop h'.symm
  simp only [vizingFanCursorLoop, hne, ↓reduceDIte, ← heta_eq, hmx, ↓reduceIte, hstop_opt,
    hnbr_some, hmem] at hmatch
  exact ⟨hnd, hFinc, hFpos, hFle, hcurκ', hsupp', fun _ => hmatch, fun h => by omega⟩

private theorem fanStep_inv_extend (a : VizingFanArg) {F : List (Fin a.es.length)} {yk : Fin a.n}
    {cur : Fin a.n → ℕ} {fuel' eta : ℕ} {eNext_e : Fin a.es.length}
    (hdeg_x : (EdgeGraph.ofEdgeList a.es a.hloop).deg a.x ≤ a.Δ)
    (hinv : fanLoopInv a F yk cur (fuel' + 1) 0 F.length)
    (hne : ((fanBasePalette a yk).filter (cur yk < ·)).Nonempty)
    (heta_eq : eta = ((fanBasePalette a yk).filter (cur yk < ·)).min' hne)
    (hcurκ' : ∀ v : Fin a.n, Function.update cur yk eta v ≤ a.κ)
    (hsupp' : ∀ v : Fin a.n, Function.update cur yk eta v ≠ 0 →
      v ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x F)
    (hmx : eta ∉ (EdgeGraph.ofEdgeList a.es a.hloop).miss a.κ a.φ a.x)
    (hstop : eta ≠ a.stopColor)
    (hnbr_some : nbrEdge (EdgeGraph.ofEdgeList a.es a.hloop) a.φ a.x eta = some eNext_e)
    (hxNext : a.x ∈ (EdgeGraph.ofEdgeList a.es a.hloop).ends eNext_e)
    (hmem : eNext_e ∉ F) :
    F.length < a.Δ ∧
    fanLoopInv a (F ++ [eNext_e]) ((EdgeGraph.ofEdgeList a.es a.hloop).otherEnd hxNext)
      (Function.update cur yk eta) fuel' 0 (F ++ [eNext_e]).length := by
  let G := EdgeGraph.ofEdgeList a.es a.hloop
  rcases hinv with ⟨hnd, hFinc, hFpos, hFle, _, _, _, hrun⟩
  obtain ⟨_, _, _, hmatch⟩ := hrun (Nat.succ_pos fuel')
  have hFlt_deg : F.length < G.deg a.x :=
    fan_length_lt_deg_of_not_mem (hloop := a.hloop) (x := a.x) hnd hFinc hxNext hmem
  have hFlt_Δ : F.length < a.Δ := lt_of_lt_of_le hFlt_deg hdeg_x
  have hFnd' : (F ++ [eNext_e]).Nodup :=
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
      fun e1 _ e2 hb hab => hmem (by rw [List.mem_singleton.mp hb] at hab; rwa [← hab])⟩
  have hFinc' : ∀ e ∈ F ++ [eNext_e], a.x ∈ G.ends e := by
    intro e he
    rcases List.mem_append.mp he with heF | heS
    · exact hFinc e heF
    · rw [List.mem_singleton.mp heS]; exact hxNext
  have hsupp'' : ∀ v : Fin a.n, Function.update cur yk eta v ≠ 0 →
      v ∈ fanLeaves G a.x (F ++ [eNext_e]) := by
    intro v hv
    simp only [fanLeaves, List.map_append, List.mem_append]; exact Or.inl (hsupp' v hv)
  have hstop_opt : stopColorOpt a.stopColor ≠ some eta := by
    unfold stopColorOpt
    split_ifs with hs0
    · simp
    · intro h; injection h with h'; exact hstop h'.symm
  simp only [vizingFanCursorLoop, hne, ↓reduceDIte, ← heta_eq, hmx, ↓reduceIte, hstop_opt,
    hnbr_some, hmem, hxNext] at hmatch
  have hmatch' := vizingFanCursorLoop_steps_indep G a.κ a.φ a.x (fanBasePalette a)
    (stopColorOpt a.stopColor) fuel' (F ++ [eNext_e]) (G.otherEnd hxNext)
    (Function.update cur yk eta) 1 0
  have hmatch0 :
      (vizingFanCursorLoop G a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
        fuel' (F ++ [eNext_e]) (G.otherEnd hxNext)
        (Function.update cur yk eta) 0).fan = (vizingFanModelOut a).fan ∧
      (vizingFanCursorLoop G a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
        fuel' (F ++ [eNext_e]) (G.otherEnd hxNext)
        (Function.update cur yk eta) 0).color = (vizingFanModelOut a).color ∧
      (vizingFanCursorLoop G a.κ a.φ a.x (fanBasePalette a) (stopColorOpt a.stopColor)
        fuel' (F ++ [eNext_e]) (G.otherEnd hxNext)
        (Function.update cur yk eta) 0).idx = (vizingFanModelOut a).idx := by
    rw [← hmatch'.1, ← hmatch'.2.1, ← hmatch'.2.2]; exact hmatch
  refine ⟨hFlt_Δ, hFnd', hFinc', by simp, by simp; omega, hcurκ', hsupp'',
    fun hf0 => by subst hf0; simp only [vizingFanCursorLoop] at hmatch0; exact hmatch0,
    fun _ => ⟨rfl, rfl, ?_, hmatch0⟩⟩
  simp only [fanLeaves, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
  exact Or.inr (dite_eq_left_of_eq_true (eq_true hxNext)).symm

private theorem fanIter_credit_step {fuel fuel' Δ κ degYk degX : ℕ}
    (hf : fuel = fuel' + 1) (hdy : degYk ≤ Δ) (hdx : degX ≤ Δ) :
    (fuel : ℤ) * (vizingFanIterCost Δ κ : ℤ) ≥
      (fuel' : ℤ) * (vizingFanIterCost Δ κ : ℤ) +
        90 * (degYk : ℤ) + 40 * (degX : ℤ) + 35 * (κ : ℤ) + 300 := by
  subst hf
  have hdef : (vizingFanIterCost Δ κ : ℤ) = 140 * (Δ : ℤ) + 35 * (κ : ℤ) + 320 := by
    unfold vizingFanIterCost; push_cast; ring
  have h1 : ((fuel' + 1 : ℕ) : ℤ) * (vizingFanIterCost Δ κ : ℤ) =
      (fuel' : ℤ) * (vizingFanIterCost Δ κ : ℤ) + (vizingFanIterCost Δ κ : ℤ) := by
    push_cast; ring
  omega

private theorem fanIter_credit_stop {fuel fuel' Δ κ degYk degX : ℕ}
    (hf : fuel = fuel' + 1) (hdy : degYk ≤ Δ) (hdx : degX ≤ Δ) :
    (fuel : ℤ) * (vizingFanIterCost Δ κ : ℤ) ≥
      90 * (degYk : ℤ) + 40 * (degX : ℤ) + 35 * (κ : ℤ) + 300 := by
  have hnn : (0 : ℤ) ≤ (fuel' : ℤ) * (vizingFanIterCost Δ κ : ℤ) := by positivity
  have h := fanIter_credit_step (κ := κ) hf hdy hdx
  omega

private theorem vizingFanCost_eq (Δ κ : ℕ) :
    vizingFanCost Δ κ = Δ * vizingFanIterCost Δ κ + 80 * Δ + 120 := rfl

private def fanOut3Assn (outP o0 o1 o2 : ℕ) : Assn :=
  (outP ↦ o0) * ((outP + 1) ↦ o1) * ((outP + 2) ↦ o2)

private theorem fanOut3Assn_eq (outP o0 o1 o2 : ℕ) :
    (outP ↦ o0) * ((outP + 1) ↦ o1) * ((outP + 2) ↦ o2) = fanOut3Assn outP o0 o1 o2 := rfl

private abbrev FanState (n m : ℕ) :=
  List (Fin m) × Fin n × (Fin n → ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev fanLoopOSInv (a0 : VizingFanArg)
    (eP headP nextP colP usedP curP inFanP fanP outP : ℕ)
    (s : FanState a0.n a0.es.length) : OSInv Unit :=
  let F := s.1; let yk := s.2.1; let cur := s.2.2.1
  let fuel := s.2.2.2.1; let retCol := s.2.2.2.2.1; let retIdx := s.2.2.2.2.2.1
  let curV := s.2.2.2.2.2.2.1; let skipV := s.2.2.2.2.2.2.2.1
  let etaV := s.2.2.2.2.2.2.2.2.1; let eNext1V := s.2.2.2.2.2.2.2.2.2.1
  let eNextV := s.2.2.2.2.2.2.2.2.2.2.1; let pos1V := s.2.2.2.2.2.2.2.2.2.2.2
  let y0 := (EdgeGraph.ofEdgeList a0.es a0.hloop).otherEnd a0.hx
  ⟨[eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP, a0.κ, a0.Δ, a0.e.val, a0.x.val,
    a0.stopColor, y0.val, F.length, yk.val, retCol, retIdx, fuel, curV, skipV, etaV, eNext1V,
    eNextV, pos1V, 0], (),
    fanLoopInv a0 F yk cur fuel retCol retIdx,
    fuel * vizingFanIterCost a0.Δ a0.κ + 80 * a0.Δ + 55,
    [Assn.list eP (edgeCells (toNatEdges a0.es)),
     Assn.list headP a0.head, Assn.list nextP a0.next, Assn.list colP (colList a0.φ),
     Assn.list usedP (List.replicate (a0.κ + 1) 0),
     Assn.list curP (cursorList cur),
     Assn.list inFanP (inFanList F),
     Assn.list fanP (finPad a0.fanCap F),
     fanOut3Assn outP a0.o0 a0.o1 a0.o2]⟩

private def fanElseBranch (otherEndP findEdgeP : ℕ) : Stmt :=
  Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.reg 16)) (Expr.reg 22) ;;
  Stmt.call 23 findEdgeP [Expr.reg 1, Expr.reg 2, Expr.reg 3, Expr.reg 12, Expr.reg 22] ;;
  Stmt.cond (Expr.bin BinOp.eq (Expr.reg 23) (Expr.const 0))
    (Stmt.assign 17 (Expr.reg 22) ;; Stmt.assign 18 (Expr.reg 15) ;; Stmt.assign 19 (Expr.const 0))
    (Stmt.cond (Expr.bin BinOp.eq (Expr.reg 22) (Expr.reg 13))
      (Stmt.assign 17 (Expr.reg 22) ;; Stmt.assign 18 (Expr.reg 15) ;; Stmt.assign 19 (Expr.const 0))
      (Stmt.assign 24 (Expr.bin BinOp.sub (Expr.reg 23) (Expr.const 1)) ;;
        Stmt.assign 25 (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 24)).load ;;
        Stmt.cond (Expr.reg 25)
          (Stmt.assign 17 (Expr.reg 22) ;;
            Stmt.assign 18 (Expr.bin BinOp.sub (Expr.reg 25) (Expr.const 1)) ;;
            Stmt.assign 19 (Expr.const 0))
          (Stmt.store (Expr.bin BinOp.add (Expr.reg 7) (Expr.reg 15)) (Expr.reg 24) ;;
            Stmt.store (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 24))
                (Expr.bin BinOp.add (Expr.reg 15) (Expr.const 1)) ;;
            Stmt.assign 15 (Expr.bin BinOp.add (Expr.reg 15) (Expr.const 1)) ;;
            Stmt.assign 18 (Expr.reg 15) ;;
            Stmt.call 16 otherEndP [Expr.reg 0, Expr.reg 24, Expr.reg 12] ;;
            Stmt.assign 19 (Expr.bin BinOp.sub (Expr.reg 19) (Expr.const 1)))))

attribute [local irreducible] vizingFanIterCost vizingFanCost fanOut3Assn in
private theorem vizingFan_elseBranch_ose (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {otherEndP findEdgeP : ℕ} {names : List String}
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit))
    (hfind : OMeets (Oracle.priv isPriv) w p findEdgeP
      (((findColorEdgeSpec w).withCost fun a _ =>
        40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25).toOSpec Unit))
    {a0 : VizingFanArg}
    {eP headP nextP colP usedP curP inFanP fanP outP : ℕ}
    (hinc : GraphInc a0.es a0.head a0.next)
    (hcol : (EdgeGraph.ofEdgeList a0.es a0.hloop).IsPartialColoring a0.κ a0.φ)
    (hdeg : ∀ z : Fin a0.n, (EdgeGraph.ofEdgeList a0.es a0.hloop).deg z ≤ a0.Δ)
    (hcap : a0.Δ ≤ a0.fanCap)
    (hm_lt : a0.es.length < 2 ^ w)
    (hfc_lt : a0.fanCap + 1 < 2 ^ w) (hw : 1 < 2 ^ w)
    {F : List (Fin a0.es.length)} {yk : Fin a0.n} {cur : Fin a0.n → ℕ}
    {fuel fuel' curV skipV etaV cur_1 skipC eNext1V eNextV pos1V : ℕ}
    {Q : Outcome → Regs → Unit → Assn}
    (hfuel_eq : fuel = fuel' + 1)
    (hinv : fanLoopInv a0 F yk cur fuel 0 F.length)
    (hcur_eq : cur_1 = cur yk)
    (hskipC : skipC = if yk.val = ((EdgeGraph.ofEdgeList a0.es a0.hloop).otherEnd a0.hx).val
      then a0.stopColor else 0)
    (hne : ((fanBasePalette a0 yk).filter (cur yk < ·)).Nonempty) :
    let eta := nextMissVal a0.hloop a0.κ a0.φ yk cur_1 skipC
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP, a0.κ, a0.Δ, a0.e.val, a0.x.val,
        a0.stopColor, ((EdgeGraph.ofEdgeList a0.es a0.hloop).otherEnd a0.hx).val,
        F.length, yk.val, 0, F.length, fuel, cur_1, skipC, eta, eNext1V, eNextV, pos1V, 0]
      ()
      (fuel * vizingFanIterCost a0.Δ a0.κ + 80 * a0.Δ + 55 - 8 - 15 - 5 -
        (90 * (EdgeGraph.ofEdgeList a0.es a0.hloop).deg yk + 35 * a0.κ + 120) - 14)
      [Assn.list eP (edgeCells (toNatEdges a0.es)),
       Assn.list curP (cursorList cur),
       Assn.list inFanP (inFanList F),
       Assn.list fanP (finPad a0.fanCap F),
       fanOut3Assn outP a0.o0 a0.o1 a0.o2,
       Assn.list headP a0.head, Assn.list nextP a0.next,
       Assn.list colP (colList a0.φ),
       Assn.list usedP (List.replicate (a0.κ + 1) 0)]
      (fanElseBranch otherEndP findEdgeP)
      (OSE.loopPost (fun s => s.2.2.2.1)
        (fanLoopOSInv a0 eP headP nextP colP usedP curP inFanP fanP outP)
        (F, yk, cur, fuel, 0, F.length, curV, skipV, etaV, eNext1V, eNextV, pos1V) Q) := by
  dsimp only [fanElseBranch]
  let G := EdgeGraph.ofEdgeList a0.es a0.hloop
  have hfuel_pos : 0 < fuel := by wr_omega
  have hyk_leaf := (hinv.2.2.2.2.2.2.2 hfuel_pos).2.2.1
  have hcurκ := hinv.2.2.2.2.1
  have hsupp := hinv.2.2.2.2.2.1
  let eta := nextMissVal a0.hloop a0.κ a0.φ yk cur_1 skipC
  obtain ⟨heta_eq, heta_Icc, heta_pos, heta_le, hcurκ', hsupp'⟩ :=
    fanStep_some_facts a0 hcurκ hsupp hyk_leaf hcur_eq hskipC hne
  have hcr_step := fanIter_credit_step (κ := a0.κ) hfuel_eq (hdeg yk) (hdeg a0.x)
  have hcr_stop := fanIter_credit_stop (κ := a0.κ) hfuel_eq (hdeg yk) (hdeg a0.x)
  have hcur_set : (cursorList cur).set yk.val (nextMissVal a0.hloop a0.κ a0.φ yk cur_1 skipC) =
      cursorList (Function.update cur yk eta) := cursorList_set_eq_update cur yk eta
  sep_step
  sep_step from ⟨a0.n, a0.es, a0.hloop, a0.head, a0.next, a0.κ, a0.φ, a0.x, eta⟩
  by_cases hmx : eta ∈ G.miss a0.κ a0.φ a0.x
  · have heNext1_zero : x = 0 := by rw [hx, nbrEdge_eq_none_of_miss (a := a0) hmx]
    sep_step
    · sep_step; sep_step; sep_step
      sep_exists (F, yk, Function.update cur yk eta, 0, eta, F.length,
        cur_1, skipC, eta, x, eNextV, pos1V)
      exact fanStep_inv_miss_x a0 hinv hfuel_pos hne heta_eq hcurκ' hsupp' hmx
  · obtain ⟨eNext_e, hnbr_some, _, hxNext, _⟩ := nbrEdge_eq_some_of_not_miss heta_Icc hmx
    have heNext1_eq : x = eNext_e.val + 1 := by rw [hx, hnbr_some]
    sep_step
    · by_cases hstop : eta = a0.stopColor
      · have hstop' : nextMissVal a0.hloop a0.κ a0.φ yk cur_1 skipC = a0.stopColor := hstop
        sep_step
        · sep_step; sep_step; sep_step
          sep_exists (F, yk, Function.update cur yk eta, 0, eta, F.length,
            cur_1, skipC, eta, x, eNextV, pos1V)
          exact fanStep_inv_stop a0 hinv hfuel_pos hne heta_eq heta_pos hcurκ' hsupp' hmx hstop
      · have hstop' : nextMissVal a0.hloop a0.κ a0.φ yk cur_1 skipC ≠ a0.stopColor := hstop
        sep_step
        · sep_step
          have heNext_eq : x - 1 = eNext_e.val := by wr_omega
          have hinFan_get : (inFanList F)[x - 1]'(by simp [heNext_eq, eNext_e.isLt]) =
              if eNext_e ∈ F then F.idxOf eNext_e + 1 else 0 := by
            simp only [heNext_eq]; exact inFanList_getElem F eNext_e.isLt
          sep_step
          by_cases hmem : eNext_e ∈ F
          · have hpos1_eq : x_1 = F.idxOf eNext_e + 1 := by
              rw [hx_1, hinFan_get]; simp only [hmem, ↓reduceIte]
            sep_step
            · sep_step; sep_step; sep_step
              sep_exists (F, yk, Function.update cur yk eta, 0, eta, F.idxOf eNext_e,
                cur_1, skipC, eta, x, x - 1, x_1)
              exact fanStep_inv_cycle a0 hinv hfuel_pos hne heta_eq hcurκ' hsupp' hmx hstop
                hnbr_some hmem
          · have hpos1_zero : x_1 = 0 := by
              rw [hx_1, hinFan_get]; simp only [hmem, ↓reduceIte]
            obtain ⟨hFlt_Δ, hinv'⟩ := fanStep_inv_extend a0 (hdeg a0.x) (hfuel_eq ▸ hinv) hne heta_eq
              hcurκ' hsupp' hmx hstop hnbr_some hxNext hmem
            have hFlt_cap : F.length < a0.fanCap := lt_of_lt_of_le hFlt_Δ hcap
            have hfan_set : (finPad a0.fanCap F).set F.length (x - 1) =
                finPad a0.fanCap (F ++ [eNext_e]) := by
              rw [heNext_eq]; exact finPad_set_append hFlt_cap
            have hinfan_set : (inFanList F).set (x - 1) (F.length + 1) =
                inFanList (F ++ [eNext_e]) := by
              rw [heNext_eq]; exact inFanList_set_append hmem
            have hpad_len : (finPad a0.fanCap F).length = a0.fanCap := length_finPad (by wr_omega)
            sep_step
            · sep_step; sep_step; sep_step; sep_step
              sep_step from ⟨a0.n, a0.es, a0.hloop, eNext_e, a0.x, hxNext⟩
              sep_step
              sep_exists (F ++ [eNext_e], G.otherEnd hxNext, Function.update cur yk eta,
                fuel', 0, (F ++ [eNext_e]).length,
                cur_1, skipC, eta, x, x - 1, x_1)

attribute [local irreducible] vizingFanIterCost vizingFanCost fanOut3Assn in
private theorem vizingFanProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP findEdgeP nextMissP iteEqP cleanP : ℕ}
    (hp : p.procs[f]? = some (vizingFanProg otherEndP findEdgeP nextMissP iteEqP cleanP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit))
    (hfind : OMeets (Oracle.priv isPriv) w p findEdgeP
      (((findColorEdgeSpec w).withCost fun a _ =>
        40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25).toOSpec Unit))
    (hmiss : OMeets (Oracle.priv isPriv) w p nextMissP
      (((nextMissingColorSpec w).withCost fun a _ =>
        90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120).toOSpec Unit))
    (hite : OMeets (Oracle.priv isPriv) w p iteEqP
      (((iteEqSpec w).withCost fun _ _ => 15).toOSpec Unit))
    (hclean : OMeets (Oracle.priv isPriv) w p cleanP
      (((vizingFanCleanSpec w).withCost fun a _ => 80 * a.F.length + 25).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, stopColor, fanCap, o0, o1, o2⟩
    with hinc hcol hdeg hcap hm_lt hκ_lt hfc_lt hw
  let G := EdgeGraph.ofEdgeList es hloop
  let y0 := G.otherEnd hx0
  let a0 : VizingFanArg := ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, stopColor, fanCap, o0, o1, o2⟩
  let out := vizingFanModelOut a0
  have hx_deg_pos : 1 ≤ G.deg x := by
    have hm : e0 ∈ G.incident x := EdgeGraph.mem_incident.mpr ⟨by simp [G, EdgeGraph.ofEdgeList], hx0⟩
    exact Finset.card_pos.mpr ⟨e0, hm⟩
  have hΔ_pos : 1 ≤ Δ := le_trans hx_deg_pos (hdeg x)
  sep_apply (fanOut3Assn_eq outP o0 o1 o2)
  sep_step from ⟨n, es, hloop, e0, x, hx0⟩
  sep_run
  have hfan_init : (List.replicate fanCap 0).set 0 e0.val = finPad fanCap [e0] := by
    rw [← finPad_nil fanCap]
    simpa using finPad_set_append (cap := fanCap) (xs := ([] : List (Fin es.length))) (e := e0)
      (by simp; wr_omega)
  have hinfan_init : (List.replicate es.length 0).set e0.val 1 = inFanList [e0] := by
    rw [← inFanList_nil es.length]
    simpa using inFanList_set_append (F := ([] : List (Fin es.length))) (e := e0) (by simp)
  have hcur_init : List.replicate n 0 = cursorList (fun _ : Fin n => 0) := (cursorList_zero n).symm
  have hy0_leaf : y0 ∈ fanLeaves G x [e0] := by
    simp only [fanLeaves, List.map_singleton, List.mem_singleton, y0]
    exact (dite_eq_left_of_eq_true (eq_true hx0)).symm
  sep_while (fanLoopOSInv a0 eP headP nextP colP usedP curP inFanP fanP outP)
    (fun s => s.2.2.2.1)
    from ([e0], y0, fun _ => 0, Δ, 0, 1, 0, 0, 0, 0, 0, 0)
    with ⟨F, yk, cur, fuel, retCol, retIdx, curV, skipV, etaV, eNext1V, eNextV, pos1V⟩
  · -- Loop body: `fuel ≠ 0`
    dsimp only at *
    have hfuel_pos : 0 < fuel := by wr_omega
    obtain ⟨fuel', hfuel_eq_s⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : fuel ≠ 0)
    have hfuel_eq : fuel = fuel' + 1 := hfuel_eq_s
    have hinv_rc := hinv.2.2.2.2.2.2.2 hfuel_pos
    obtain ⟨rfl, rfl, hyk_leaf, _⟩ := hinv_rc
    have hcurκ := hinv.2.2.2.2.1
    have hsupp := hinv.2.2.2.2.2.1
    have hcur_yk : (cursorList cur)[yk.val]'(by simp [yk.isLt]) = cur yk := cursorList_getElem cur yk.isLt
    sep_step
    sep_step from (yk.val, y0.val, stopColor)
    have hcur_eq : cur_1 = cur yk := by rw [hcur_1, hcur_yk]
    have hcur_le : cur_1 ≤ κ := by rw [hcur_eq]; exact hcurκ yk
    sep_step from ⟨n, es, hloop, head, next, κ, φ, yk, cur_1, skipC⟩
    by_cases hne : ((fanBasePalette a0 yk).filter (cur yk < ·)).Nonempty
    · have heta_pos' : 1 ≤ nextMissVal hloop κ φ yk cur_1 skipC :=
        (fanStep_some_facts a0 hcurκ hsupp hyk_leaf hcur_eq hskipC hne).2.2.1
      sep_step
      · exact vizingFan_elseBranch_ose isPriv hoth hfind hinc hcol hdeg hcap hm_lt hfc_lt hw
          hfuel_eq hinv hcur_eq hskipC hne
    · have heta_zero : nextMissVal hloop κ φ yk cur_1 skipC = 0 := fanStep_none_eq a0 hcur_eq hskipC hne
      have hcr_stop := fanIter_credit_stop (κ := κ) hfuel_eq (hdeg yk) (hdeg x)
      sep_step
      · sep_step; sep_step; sep_step
        · dsimp only [a0]; wr_omega
        · rw [hretIdx]; exact fanStep_inv_none a0 hinv hfuel_pos hne
  · -- Loop exit: `fuel = 0`, clean `cursor` and `inFan`, write `out3`, return `fLen`
    dsimp only at *
    rcases hinv with ⟨_, hFinc, _, hFle, _, hsupp, hterm, _⟩
    obtain ⟨hF_eq, hrc_eq, hri_eq⟩ := hterm rfl
    have hFle_Δ : F.length ≤ Δ := hFle
    subst hF_eq hrc_eq hri_eq
    have hFle_cap : out.fan.length ≤ fanCap := le_trans hFle_Δ hcap
    sep_apply (fanOut3Assn_eq outP o0 o1 o2).symm
    sep_step from ⟨n, es, hloop, x, out.fan, fanCap, cur⟩
    sep_run
    dsimp only [out] at *; wr_omega
  · -- Loop entry remaining goals
    dsimp only [a0]
    have hcr := vizingFanCost_eq Δ κ
    wr_omega
  · exact ⟨List.nodup_singleton e0, fun e he => by rw [List.mem_singleton.mp he]; exact hx0,
      by simp, by wr_omega, fun _ => Nat.zero_le _, by simp, fun h => by wr_omega,
      fun _ => ⟨rfl, rfl, hy0_leaf, fanInv_init a0 hdeg⟩⟩

/-- Proof that `vizingFanProg` meets `vizingFanProgSpec` in `vizingFanCost Δ κ` steps
under every private region. -/
theorem vizingFanProg_meetsPriv {w : ℕ} {p : Program}
    {f otherEndP findEdgeP nextMissP iteEqP cleanP : ℕ}
    (hp : p.procs[f]? = some (vizingFanProg otherEndP findEdgeP nextMissP iteEqP cleanP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30))
    (hfind : MeetsPriv w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hmiss : MeetsPriv w p nextMissP ((nextMissingColorSpec w).withCost fun a _ =>
      90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120))
    (hite : MeetsPriv w p iteEqP ((iteEqSpec w).withCost fun _ _ => 15))
    (hclean : MeetsPriv w p cleanP ((vizingFanCleanSpec w).withCost fun a _ => 80 * a.F.length + 25)) :
    MeetsPriv w p f ((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ) :=
  fun isPriv => vizingFanProg_omeets isPriv hp (hoth isPriv) (hfind isPriv) (hmiss isPriv)
    (hite isPriv) (hclean isPriv)

/-- Proof that `vizingFanProg` meets `vizingFanProgSpec` in `vizingFanCost Δ κ` steps. -/
theorem vizingFanProg_meets {w : ℕ} {p : Program}
    {f otherEndP findEdgeP nextMissP iteEqP cleanP : ℕ}
    (hp : p.procs[f]? = some (vizingFanProg otherEndP findEdgeP nextMissP iteEqP cleanP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30))
    (hfind : Meets w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hmiss : Meets w p nextMissP ((nextMissingColorSpec w).withCost fun a _ =>
      90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120))
    (hite : Meets w p iteEqP ((iteEqSpec w).withCost fun _ _ => 15))
    (hclean : Meets w p cleanP ((vizingFanCleanSpec w).withCost fun a _ => 80 * a.F.length + 25)) :
    Meets w p f ((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ) :=
  meets_iff_omeets_none.mpr <|
    vizingFanProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)
      (meets_iff_omeets_none.mp hfind) (meets_iff_omeets_none.mp hmiss)
      (meets_iff_omeets_none.mp hite) (meets_iff_omeets_none.mp hclean)

/-! ### 2. `firstVizingFanProg` (Algorithm A.1) and `nextVizingFanProg` (Algorithm A.2) -/

/-- **Algorithm A.1 (`FirstVizingFan`)**: wrapper calling `vizingFanProg` with `stopColor = 0`. -/
wram_def firstVizingFanProg (fanP : ℕ)
    (edges, head, next, col, used, cursor, inFan, fanBuf, out3, kappa, maxDeg, e0, x) {
  r := fanP(edges, head, next, col, used, cursor, inFan, fanBuf, out3, kappa, maxDeg, e0, x, 0)
  return r
}

/-- **Algorithm A.2 (`NextVizingFan`)**: wrapper calling `vizingFanProg` with `stopColor = beta`. -/
wram_def nextVizingFanProg (fanP : ℕ)
    (edges, head, next, col, used, cursor, inFan, fanBuf, out3, kappa, maxDeg, e0, x, beta) {
  r := fanP(edges, head, next, col, used, cursor, inFan, fanBuf, out3, kappa, maxDeg, e0, x, beta)
  return r
}

/-- Specification parameter for `firstVizingFanProg`. -/
structure FirstVizingFanArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e
  fanCap : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ

/-- Specification of `firstVizingFanProg`, matching `Vizing.MSVA.firstVizingFan`. -/
def firstVizingFanSpec (w : ℕ) : Spec FirstVizingFanArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP,
          a.κ, a.Δ, a.e.val, a.x.val] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        a.Δ ≤ a.fanCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (List.replicate a.fanCap 0) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2)
  post := fun a args r =>
    let out := firstVizingFan (EdgeGraph.ofEdgeList a.es a.hloop) a.κ a.φ a.e a.hx
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP,
          a.κ, a.Δ, a.e.val, a.x.val] ∧
        r = out.fan.length ∧ out.fan.length ≤ a.Δ⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (finPad a.fanCap out.fan) *
      (outP ↦ out.fan.length) * ((outP + 1) ↦ out.color) * ((outP + 2) ↦ out.idx)

private theorem firstVizingFanProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fanP : ℕ}
    (hp : p.procs[f]? = some (firstVizingFanProg fanP))
    (hfan : OMeets (Oracle.priv isPriv) w p fanP
      (((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((firstVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, fanCap, o0, o1, o2⟩
    with hinc hcol hdeg hcap hm_lt hκ_lt hfc_lt hw
  let a0 : VizingFanArg := ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, 0, fanCap, o0, o1, o2⟩
  have heq : vizingFanModelOut a0 =
      firstVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 :=
    vizingFanModelOut_first a0 rfl
  sep_step from a0
  rw [heq] at *
  sep_run
  dsimp [a0]; omega

theorem firstVizingFanProg_meetsPriv {w : ℕ} {p : Program} {f fanP : ℕ}
    (hp : p.procs[f]? = some (firstVizingFanProg fanP))
    (hfan : MeetsPriv w p fanP ((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ)) :
    MeetsPriv w p f ((firstVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20) :=
  fun isPriv => firstVizingFanProg_omeets isPriv hp (hfan isPriv)

theorem firstVizingFanProg_meets {w : ℕ} {p : Program} {f fanP : ℕ}
    (hp : p.procs[f]? = some (firstVizingFanProg fanP))
    (hfan : Meets w p fanP ((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ)) :
    Meets w p f ((firstVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20) :=
  meets_iff_omeets_none.mpr <|
    firstVizingFanProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfan)

/-- Specification parameter for `nextVizingFanProg`. -/
structure NextVizingFanArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e
  β : ℕ
  fanCap : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ

/-- Specification of `nextVizingFanProg`, matching `Vizing.MSVA.nextVizingFan`. -/
def nextVizingFanSpec (w : ℕ) : Spec NextVizingFanArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.β] ∧
        1 ≤ a.β ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        a.Δ ≤ a.fanCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (List.replicate a.fanCap 0) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2)
  post := fun a args r =>
    let out := nextVizingFan (EdgeGraph.ofEdgeList a.es a.hloop) a.κ a.φ a.e a.hx a.β
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.β] ∧
        r = out.fan.length ∧ out.fan.length ≤ a.Δ⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (finPad a.fanCap out.fan) *
      (outP ↦ out.fan.length) * ((outP + 1) ↦ out.color) * ((outP + 2) ↦ out.idx)

private theorem nextVizingFanProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fanP : ℕ}
    (hp : p.procs[f]? = some (nextVizingFanProg fanP))
    (hfan : OMeets (Oracle.priv isPriv) w p fanP
      (((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((nextVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, β, fanCap, o0, o1, o2⟩
    with hβ hinc hcol hdeg hcap hm_lt hκ_lt hfc_lt hw
  let a0 : VizingFanArg := ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, β, fanCap, o0, o1, o2⟩
  have heq : vizingFanModelOut a0 =
      nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β :=
    vizingFanModelOut_next a0 hβ
  sep_step from a0
  rw [heq] at *
  sep_run
  dsimp [a0]; omega

theorem nextVizingFanProg_meetsPriv {w : ℕ} {p : Program} {f fanP : ℕ}
    (hp : p.procs[f]? = some (nextVizingFanProg fanP))
    (hfan : MeetsPriv w p fanP ((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ)) :
    MeetsPriv w p f ((nextVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20) :=
  fun isPriv => nextVizingFanProg_omeets isPriv hp (hfan isPriv)

theorem nextVizingFanProg_meets {w : ℕ} {p : Program} {f fanP : ℕ}
    (hp : p.procs[f]? = some (nextVizingFanProg fanP))
    (hfan : Meets w p fanP ((vizingFanProgSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ)) :
    Meets w p f ((nextVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20) :=
  meets_iff_omeets_none.mpr <|
    nextVizingFanProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfan)

end Vizing.MSVAProg
