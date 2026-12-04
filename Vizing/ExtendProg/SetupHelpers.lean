module

public import Vizing.DS9.UCompInit
public import Vizing.ExtendProg.GraphBridge
public import WordRAM.Syntax

/-!
# Setup and teardown helper procedures for `Extend-To`

Implements and verifies the four `MeetsPriv` deterministic helper procedures used by `extendSetup`
and `extendTeardown`:

* `extendCopyIn (eP, sP, m', cP, locU, locV, locSub, locCol)`: extracts the subgraph's endpoints
  and colors from the interleaved global edge array `eP` and global color array `cP` along `sP`
  into local `m'`-word arrays (`O(m' + 1)` time).
* `extendCopyOut (fColGet) (cH, sP, m', cP)`: writes the updated local colors from `ColoringDS`
  back into `cP` at indices `sP[0 .. m' - 1]` (`O(m' + 1)` time).
* `extendWriteColHdr (fVSetInit) (cH, n, m', κ, degArr, addrMiss, dictH)`: initializes the 16-word
  `ColoringCfg.header 0` and empty `missSet` (`O(1)` time).
* `extendWriteUHdr (fVSetInit) (uH, m', κ, addrCbar, dictH)`: initializes the 13-word
  `UCompCfg.header 0 0` and empty `cbarSet` (`O(1)` time).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9

namespace Vizing.ExtendProg

/-! ### 1. `extendCopyIn`: extract local subgraph arrays in `O(m')` time -/

/-- Extract subgraph endpoints `(locU, locV)`, identity index list `locSub = [0 .. m' - 1]`, and
initial local colors `locCol` from `(eP, sP, cP)` in `O(m')` time. -/
wram_def extendCopyIn (eP, sP, m', cP, locU, locV, locSub, locCol) {
  for i in 0 .. m' {
    ge := mem[sP + i]
    mem[locU + i] := mem[eP + 2 * ge]
    mem[locV + i] := mem[eP + 2 * ge + 1]
    mem[locSub + i] := i
    mem[locCol + i] := mem[cP + ge]
  }
  return 0
}

/-- Specification of `extendCopyIn`. -/
def extendCopyInSpec (w : ℕ) : Spec ExtendToInput where
  pre := fun x args =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (locU : ℕ) (locV : ℕ) (locSub : ℕ) (locCol : ℕ),
      ⌜args = [eP, sP, x.sub.length, cP, locU, locV, locSub, locCol] ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        2 * x.es.length + 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free locU x.sub.length *
      Assn.free locV x.sub.length *
      Assn.free locSub x.sub.length *
      Assn.free locCol x.sub.length
  post := fun x args v =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (locU : ℕ) (locV : ℕ) (locSub : ℕ) (locCol : ℕ),
      ⌜args = [eP, sP, x.sub.length, cP, locU, locV, locSub, locCol] ∧ v = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list locU (locUList x) *
      Assn.list locV (locVList x) *
      Assn.list locSub (List.range x.sub.length) *
      Assn.list locCol (locColList x)

private lemma set_take_append_zeros {l : List ℕ} {i v : ℕ} (hi : i < l.length) (hv : l[i]'hi = v) :
    (l.take i ++ List.replicate (l.length - i) 0).set i v =
      l.take (i + 1) ++ List.replicate (l.length - (i + 1)) 0 := by
  have h1 : l.length - i = (l.length - (i + 1)) + 1 := by omega
  have hlt : (l.take i).length = i := List.length_take_of_le (by omega)
  rw [h1, List.replicate_succ, List.set_append]
  simp only [hlt, lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hv]
  simp [List.append_assoc]

theorem extendCopyIn_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some extendCopyIn) :
    MeetsPriv w p f ((extendCopyInSpec w).withCost fun x _ => 80 * x.sub.length + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter x with hsub hcol h2m
  sep_words
  have hec_len : (edgeCells (toNatEdges x.es)).length = 2 * x.es.length := by
    rw [length_edgeCells]; simp [toNatEdges]; omega
  have hfree_eq : ∀ (a : ℕ) (l : List ℕ), l.length = x.sub.length →
      Assn.free a x.sub.length = Assn.list a (l.take 0 ++ List.replicate (l.length - 0) 0) := by
    intro a l hl; simp [Assn.free, hl]
  rw [hfree_eq locU (locUList x) (locUList_length x),
      hfree_eq locV (locVList x) (locVList_length x),
      hfree_eq locSub (List.range x.sub.length) (List.length_range),
      hfree_eq locCol (locColList x) (locColList_length x)]
  sep_for (fun i (s : ℕ) =>
    (⟨[eP, sP, x.sub.length, cP, locU, locV, locSub, locCol, i, s], (),
      i ≤ x.sub.length, 71 * (x.sub.length - i) + 5,
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP x.sub,
       Assn.list cP x.col,
       Assn.list locU ((locUList x).take i ++ List.replicate ((locUList x).length - i) 0),
       Assn.list locV ((locVList x).take i ++ List.replicate ((locVList x).length - i) 0),
       Assn.list locSub ((List.range x.sub.length).take i ++
         List.replicate ((List.range x.sub.length).length - i) 0),
       Assn.list locCol ((locColList x).take i ++ List.replicate ((locColList x).length - i) 0)]⟩ :
      OSInv Unit)) with ge0
  · have hge_lt : x.sub[i]'(by wr_omega) < x.es.length := hsub _ (List.getElem_mem (by wr_omega))
    have h2ge_lt : 2 * x.sub[i]'(by wr_omega) < 2 ^ w := by wr_omega
    have h2ge1_lt : 2 * x.sub[i]'(by wr_omega) + 1 < 2 ^ w := by wr_omega
    sep_run
    · exact set_take_append_zeros (by simp; wr_omega)
        (by simp [locUList, hge, List.getElem?_eq_getElem (by wr_omega : 2 * x.sub[i] < (edgeCells (toNatEdges x.es)).length)])
    · exact set_take_append_zeros (by simp; wr_omega)
        (by simp [locVList, hge, List.getElem?_eq_getElem (by wr_omega : 2 * x.sub[i] + 1 < (edgeCells (toNatEdges x.es)).length)])
    · exact set_take_append_zeros (by simp; wr_omega) (by simp)
    · exact set_take_append_zeros (by simp; wr_omega)
        (by simp [locColList, hge, List.getElem?_eq_getElem (by wr_omega : x.sub[i] < x.col.length)])
  · sep_run

/-! ### 2. `extendCopyOut`: write updated colors back to `cP` in `O(m')` time -/

/-- Write updated local edge colors from `ColoringDS` back into the global color array `cP` at
indices `sP[0 .. m' - 1]` in `O(m')` time. -/
wram_def extendCopyOut (fColGet : ℕ) (cH, sP, m', cP) {
  for i in 0 .. m' {
    ge := mem[sP + i]
    c := fColGet(cH, i)
    mem[cP + ge] := c
  }
  return 0
}

/-- Specification of `extendCopyOut`. -/
def extendCopyOutSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × List ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, ds, sub, col) args =>
    ⨆ (cH : ℕ) (sP : ℕ) (cP : ℕ),
      ⌜args = [cH, sP, cCfg.m, cP] ∧
        sub.length = cCfg.m ∧
        (∀ e ∈ sub, e < col.length)⌝ *
      coloringDS w cH cCfg G χ ds *
      Assn.list sP sub *
      Assn.list cP col
  post := fun (cCfg, G, χ, ds, sub, col) args v =>
    ⨆ (cH : ℕ) (sP : ℕ) (cP : ℕ),
      ⌜args = [cH, sP, cCfg.m, cP] ∧ v = 0⌝ *
      coloringDS w cH cCfg G χ ds *
      Assn.list sP sub *
      Assn.list cP (writeBackPrefix sub χ col sub.length)

theorem extendCopyOut_meetsPriv {w : ℕ} {p : Program} {f fColGet : ℕ}
    (hp : p.procs[f]? = some (extendCopyOut fColGet))
    (hColGet : MeetsPriv w p fColGet ((colGetSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((extendCopyOutSpec w).withCost fun x _ => 70 * x.1.m + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hColGet' := hColGet isPriv
  sep_enter ⟨cCfg, G, χ, ds, sub, col⟩ with hsubLen hsubLt
  sep_words
  sep_for (fun i (s : ℕ × ℕ) =>
    (⟨[cH, sP, cCfg.m, cP, i, s.1, s.2], (),
      i ≤ cCfg.m, 61 * (cCfg.m - i) + 5,
      [coloringDS w cH cCfg G χ ds,
       Assn.list sP sub,
       Assn.list cP (writeBackPrefix sub χ col i)]⟩ : OSInv Unit)) with ⟨ge0, c0⟩
  · have hge_lt : sub[i]'(by wr_omega) < col.length := hsubLt _ (List.getElem_mem (by wr_omega))
    sep_step
    sep_step from (cCfg, G, χ, ds) with _ _
    sep_run
    simp only [writeBackPrefix, List.getD_eq_getElem _ _ (by wr_omega : i < sub.length), hc]
  · sep_run

/-! ### 3. `extendWriteColHdr` and `extendWriteUHdr`: initialize `DS9` headers in `O(1)` time -/

/-- Initialize the 16-word `ColoringCfg.header 0` (for either `.simple` or `.multi` mode,
indicated by `modeNat = mode.toNat`) at `cH` and call `vsetsInit` on `missSet` in `O(1)` time. -/
wram_def extendWriteColHdr (fVSetInit : ℕ) (cH, n, m', κ, modeNat, degArr, addrMiss, dictH) {
  mem[cH] := n
  mem[cH + 1] := m'
  mem[cH + 2] := κ
  mem[cH + 3] := modeNat
  mem[cH + 4] := 0
  mem[cH + 5] := cH + 16
  mem[cH + 6] := cH + 16 + m'
  mem[cH + 7] := degArr
  mem[cH + 8] := cH + 16 + 2 * m'
  mem[cH + 9] := cH + 16 + 4 * m'
  mem[cH + 10] := cH + 16 + 5 * m'
  mem[cH + 11] := cH + 17 + 5 * m' + κ
  mem[cH + 12] := cH + 17 + 6 * m' + κ
  mem[cH + 13] := cH + 17 + 7 * m' + κ
  missH := cH + 21 + 8 * m' + 4 * κ
  mem[cH + 14] := missH
  mem[cH + 15] := dictH
  dummy := fVSetInit(missH, addrMiss, missH + 5, missH + 5 + 2 * m')
  return 0
}

/-- Specification of `extendWriteColHdr` for any `mode : PaletteMode` and ghost capacity `dictK`. -/
def extendWriteColHdrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × PaletteMode × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, m', κ, mode, degArr, addrMiss, dictH, dictK) args =>
    ⨆ (cH : ℕ),
      let cfg := ColoringCfg.ofScratch cH n m' κ mode degArr addrMiss dictH dictK
      ⌜args = [cH, n, m', κ, mode.toNat, degArr, addrMiss, dictH] ∧
        1 ≤ m' ∧ cH + coloringScratchWords m' κ ≤ 2 ^ w ∧ 26 < 2 ^ w⌝ *
      Assn.free cH 16 *
      Assn.free cfg.missH 5 *
      Assn.free cfg.addrMiss n *
      Assn.free cfg.touchedMiss (2 * m') *
      Assn.free cfg.poolMiss (12 * m')
  post := fun (n, m', κ, mode, degArr, addrMiss, dictH, dictK) args v =>
    ⨆ (cH : ℕ),
      let cfg := ColoringCfg.ofScratch cH n m' κ mode degArr addrMiss dictH dictK
      ⌜args = [cH, n, m', κ, mode.toNat, degArr, addrMiss, dictH] ∧ v = 0⌝ *
      Assn.list cH (cfg.header 0) *
      vsets cfg.missH cfg.missVSetCfg VSetState.empty

private theorem free_split_16 (a : ℕ) :
    Assn.free a 16 =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) *
      (a + 4 ↦ 0) * (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) *
      (a + 8 ↦ 0) * (a + 9 ↦ 0) * (a + 10 ↦ 0) * (a + 11 ↦ 0) *
      (a + 12 ↦ 0) * (a + 13 ↦ 0) * (a + 14 ↦ 0) * (a + 15 ↦ 0) := by
  simp only [Assn.free, List.replicate, Assn.list, mul_one, ← mul_assoc, Nat.add_assoc]

private theorem list_16_of_cells (a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ) :
    (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) *
    (a + 4 ↦ x4) * (a + 5 ↦ x5) * (a + 6 ↦ x6) * (a + 7 ↦ x7) *
    (a + 8 ↦ x8) * (a + 9 ↦ x9) * (a + 10 ↦ x10) * (a + 11 ↦ x11) *
    (a + 12 ↦ x12) * (a + 13 ↦ x13) * (a + 14 ↦ x14) * (a + 15 ↦ x15) =
    Assn.list a [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] := by
  simp only [Assn.list, mul_one, ← mul_assoc, Nat.add_assoc]

private theorem free_split_13 (a : ℕ) :
    Assn.free a 13 =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) *
      (a + 4 ↦ 0) * (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) *
      (a + 8 ↦ 0) * (a + 9 ↦ 0) * (a + 10 ↦ 0) * (a + 11 ↦ 0) *
      (a + 12 ↦ 0) := by
  simp only [Assn.free, List.replicate, Assn.list, mul_one, ← mul_assoc, Nat.add_assoc]

private theorem list_13_of_cells (a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℕ) :
    (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) *
    (a + 4 ↦ x4) * (a + 5 ↦ x5) * (a + 6 ↦ x6) * (a + 7 ↦ x7) *
    (a + 8 ↦ x8) * (a + 9 ↦ x9) * (a + 10 ↦ x10) * (a + 11 ↦ x11) *
    (a + 12 ↦ x12) =
    Assn.list a [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] := by
  simp only [Assn.list, mul_one, ← mul_assoc, Nat.add_assoc]

theorem extendWriteColHdr_meetsPriv {w : ℕ} {p : Program} {f fVSetInit : ℕ}
    (hp : p.procs[f]? = some (extendWriteColHdr fVSetInit))
    (hVSetInit : MeetsPriv w p fVSetInit (vsetsInitSpec.withCost fun _ _ => 30)) :
    MeetsPriv w p f ((extendWriteColHdrSpec w).withCost fun _ _ => 320) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hVSetInit' := hVSetInit isPriv
  sep_enter ⟨n, m', κ, mode, degArr, addrMiss, dictH, dictK⟩ with hm1 hfit hw26
  sep_words
  dsimp only [coloringScratchWords] at hfit
  set cfg := ColoringCfg.ofScratch cH n m' κ mode degArr addrMiss dictH dictK
  have hpool_pos : 0 < cfg.missVSetCfg.poolBase := by
    simp only [cfg, ColoringCfg.missVSetCfg, ColoringCfg.ofScratch]; omega
  have ht_eq : cfg.missH + 5 = cfg.touchedMiss := by
    simp only [cfg, ColoringCfg.ofScratch]; omega
  have hp_eq : cfg.missH + 5 + 2 * m' = cfg.poolMiss := by
    simp only [cfg, ColoringCfg.ofScratch]; omega
  have hfree_eq :
      Assn.free cfg.missH 5 * Assn.free cfg.addrMiss n *
      Assn.free cfg.touchedMiss (2 * m') * Assn.free cfg.poolMiss (12 * m') =
      Assn.free (cH + 21 + 8 * m' + 4 * κ) 5 *
      Assn.free cfg.missVSetCfg.addrBase cfg.missVSetCfg.n *
      Assn.free cfg.missVSetCfg.touchedBase cfg.missVSetCfg.maxT *
      Assn.free cfg.missVSetCfg.poolBase cfg.missVSetCfg.poolCap := rfl
  sep_apply free_split_16 cH
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst hmissH
  sep_step; sep_step
  sep_apply list_16_of_cells cH n m' κ mode.toNat 0 (cH + 16) (cH + 16 + m') degArr
    (cH + 16 + 2 * m') (cH + 16 + 4 * m') (cH + 16 + 5 * m')
    (cH + 17 + 5 * m' + κ) (cH + 17 + 6 * m' + κ) (cH + 17 + 7 * m' + κ)
    (cH + 21 + 8 * m' + 4 * κ) dictH
  sep_apply hfree_eq
  sep_step from cfg.missVSetCfg
  · sep_run
    change $ _ * vsets cfg.missH cfg.missVSetCfg VSetState.empty ≤ _
    sep_entail
  · exact ht_eq
  · exact hp_eq

/-- Initialize the 13-word `UCompCfg.header 0 0` at `uH` and call `vsetsInit` on `cbarSet` in
`O(1)` time. -/
wram_def extendWriteUHdr (fVSetInit : ℕ) (uH, m', κ, addrCbar, dictH) {
  mem[uH] := 0
  mem[uH + 1] := 0
  mem[uH + 2] := uH + 13
  mem[uH + 3] := uH + 13 + 8 * m'
  mem[uH + 4] := uH + 13 + 9 * m'
  mem[uH + 5] := uH + 13 + 10 * m'
  mem[uH + 6] := uH + 15 + 12 * m'
  mem[uH + 7] := uH + 16 + 12 * m' + κ
  mem[uH + 8] := uH + 16 + 13 * m' + κ
  cbarH := uH + 16 + 14 * m' + κ
  mem[uH + 9] := cbarH
  mem[uH + 10] := m'
  mem[uH + 11] := κ
  mem[uH + 12] := dictH
  dummy := fVSetInit(cbarH, addrCbar, cbarH + 5, cbarH + 5 + 2 * m')
  return 0
}

/-- Specification of `extendWriteUHdr` with ghost capacity `dictK`. -/
def extendWriteUHdrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, m', κ, addrCbar, dictH, dictK) args =>
    ⨆ (uH : ℕ),
      let uCfg := UCompCfg.ofScratch uH m' κ addrCbar dictH dictK
      ⌜args = [uH, m', κ, addrCbar, dictH] ∧
        1 ≤ m' ∧ uH + ucompScratchWords m' κ ≤ 2 ^ w ∧ 26 < 2 ^ w⌝ *
      Assn.free uH 13 *
      Assn.free uCfg.cbarH 5 *
      Assn.free uCfg.addrCbar n *
      Assn.free uCfg.touchedCbar (2 * m') *
      Assn.free uCfg.poolCbar (12 * m')
  post := fun (n, m', κ, addrCbar, dictH, dictK) args v =>
    ⨆ (uH : ℕ),
      let uCfg := UCompCfg.ofScratch uH m' κ addrCbar dictH dictK
      ⌜args = [uH, m', κ, addrCbar, dictH] ∧ v = 0⌝ *
      Assn.list uH (uCfg.header 0 0) *
      vsets uCfg.cbarH (uCfg.cbarVSetCfg n) VSetState.empty

theorem extendWriteUHdr_meetsPriv {w : ℕ} {p : Program} {f fVSetInit : ℕ}
    (hp : p.procs[f]? = some (extendWriteUHdr fVSetInit))
    (hVSetInit : MeetsPriv w p fVSetInit (vsetsInitSpec.withCost fun _ _ => 30)) :
    MeetsPriv w p f ((extendWriteUHdrSpec w).withCost fun _ _ => 280) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hVSetInit' := hVSetInit isPriv
  sep_enter ⟨n, m', κ, addrCbar, dictH, dictK⟩ with hm1 hfit hw26
  sep_words
  dsimp only [ucompScratchWords] at hfit
  set uCfg := UCompCfg.ofScratch uH m' κ addrCbar dictH dictK
  have hpool_pos : 0 < (uCfg.cbarVSetCfg n).poolBase := by
    simp only [uCfg, UCompCfg.cbarVSetCfg, UCompCfg.ofScratch]; omega
  have ht_eq : uCfg.cbarH + 5 = uCfg.touchedCbar := by
    simp only [uCfg, UCompCfg.ofScratch]; omega
  have hp_eq : uCfg.cbarH + 5 + 2 * m' = uCfg.poolCbar := by
    simp only [uCfg, UCompCfg.ofScratch]; omega
  have hfree_eq :
      Assn.free uCfg.cbarH 5 * Assn.free uCfg.addrCbar n *
      Assn.free uCfg.touchedCbar (2 * m') * Assn.free uCfg.poolCbar (12 * m') =
      Assn.free (uH + 16 + 14 * m' + κ) 5 *
      Assn.free (uCfg.cbarVSetCfg n).addrBase (uCfg.cbarVSetCfg n).n *
      Assn.free (uCfg.cbarVSetCfg n).touchedBase (uCfg.cbarVSetCfg n).maxT *
      Assn.free (uCfg.cbarVSetCfg n).poolBase (uCfg.cbarVSetCfg n).poolCap := rfl
  sep_apply free_split_13 uH
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst hcbarH
  sep_step; sep_step; sep_step; sep_step
  sep_apply list_13_of_cells uH 0 0 (uH + 13) (uH + 13 + 8 * m') (uH + 13 + 9 * m')
    (uH + 13 + 10 * m') (uH + 15 + 12 * m') (uH + 16 + 12 * m' + κ)
    (uH + 16 + 13 * m' + κ) (uH + 16 + 14 * m' + κ) m' κ dictH
  sep_apply hfree_eq
  sep_step from (uCfg.cbarVSetCfg n)
  · sep_run
    change $ _ * vsets uCfg.cbarH (uCfg.cbarVSetCfg n) VSetState.empty ≤ _
    sep_entail
  · exact ht_eq
  · exact hp_eq

end Vizing.ExtendProg
