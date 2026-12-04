module

public import Vizing.BatchProg.Basic
public import Vizing.DS9.ColoringOps
public import Vizing.DS9.IntrusiveDLL
public import Vizing.DS.VertexSets
public import WordRAM.Syntax

/-!
# Shared setup, header initialization, write-back, and zeroing helpers for batch Vizing extension

Four small deterministic `MeetsPriv` procedures reused verbatim by both `vizingBatchProg`
(simple graphs, `PaletteMode.simple`) and `multiVizingBatchProg` (multigraphs,
`PaletteMode.multi`):

* `batchCopyIn (eP, m, locU, locV, locSub)`: unpacks interleaved `edgeCells (toNatEdges es)` into
  `batchUList es`, `batchVList es`, and `List.range m` in `70 * m + 30` steps.
* `batchWriteColHdr (fVSetInit) (cH, n, m, κ, mode, degArr, addrMiss, dictH)`: writes the 16-word
  `ColoringCfg.ofScratch` header and initializes `missSet` in `300` steps.
* `batchWriteBack (fColGet) (cH, m, cP)`: writes `writeBackList m χ` from `ColoringDS` back into
  `cP` in `65 * m + 30` steps.
* `batchZeroIn (fZero) (locU, locV, locSub, m)`: zeroes `locU`, `locV`, `locSub` back to
  `Assn.free` in `60 * m + 75` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9

namespace Vizing.BatchProg

/-! ### Helper lemma for list prefix construction -/

private lemma set_take_append_zeros {l : List ℕ} {i v : ℕ} (hi : i < l.length) (hv : l[i]'hi = v) :
    (l.take i ++ List.replicate (l.length - i) 0).set i v =
      l.take (i + 1) ++ List.replicate (l.length - (i + 1)) 0 := by
  have h1 : l.length - i = (l.length - (i + 1)) + 1 := by omega
  have hlt : (l.take i).length = i := List.length_take_of_le (by omega)
  rw [h1, List.replicate_succ, List.set_append]
  simp only [hlt, lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hv]
  simp [List.append_assoc]

private lemma set_take_append_drop_eq {l col : List ℕ} {i v : ℕ}
    (hlen : l.length = col.length) (hi : i < l.length) (hv : l[i]'hi = v) :
    (l.take i ++ col.drop i).set i v = l.take (i + 1) ++ col.drop (i + 1) := by
  have hlt : (l.take i).length = i := List.length_take_of_le (by omega)
  have hi_col : i < col.length := by omega
  rw [List.set_append, ite_eq_right_iff.mpr (by omega), hlt, Nat.sub_self]
  cases hd : col.drop i with
  | nil =>
    have h0 : (col.drop i).length = 0 := by rw [hd]; rfl
    rw [List.length_drop] at h0; omega
  | cons x rest =>
    have hdrop1 : col.drop (i + 1) = rest := by
      have h1 : col.drop (i + 1) = (col.drop i).tail := List.drop_add_one_eq_tail_drop
      rw [hd] at h1; exact h1
    rw [hdrop1, List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem hi,
      Option.toList_some, hv]
    simp [List.append_assoc]

/-! ### 1. `batchCopyIn`: unpack interleaved edges into `locU`, `locV`, `locSub` -/

/-- Unpack interleaved `edgeCells (toNatEdges es)` into `locU`, `locV`, and `locSub = [0..m-1]`
in `O(m + 1)` time. -/
wram_def batchCopyIn (eP, m, locU, locV, locSub) {
  for i in 0 .. m {
    mem[locU + i] := mem[eP + 2 * i]
    mem[locV + i] := mem[eP + 2 * i + 1]
    mem[locSub + i] := i
  }
  return 0
}

/-- Specification of `batchCopyIn`. -/
def batchCopyInSpec (w : ℕ) : Spec BatchInput where
  pre := fun x args =>
    ⨆ (eP : ℕ) (locU : ℕ) (locV : ℕ) (locSub : ℕ),
      ⌜args = [eP, x.es.length, locU, locV, locSub] ∧
        2 * x.es.length + 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.free locU x.es.length *
      Assn.free locV x.es.length *
      Assn.free locSub x.es.length
  post := fun x args v =>
    ⨆ (eP : ℕ) (locU : ℕ) (locV : ℕ) (locSub : ℕ),
      ⌜args = [eP, x.es.length, locU, locV, locSub] ∧ v = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list locU (batchUList x.es) *
      Assn.list locV (batchVList x.es) *
      Assn.list locSub (List.range x.es.length)

theorem batchCopyIn_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some batchCopyIn) :
    MeetsPriv w p f ((batchCopyInSpec w).withCost fun x _ => 70 * x.es.length + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter x with h2m
  sep_words
  have hec_len : (edgeCells (toNatEdges x.es)).length = 2 * x.es.length :=
    edgeCells_toNatEdges_length x.es
  have hfree_eq : ∀ (a : ℕ) (l : List ℕ), l.length = x.es.length →
      Assn.free a x.es.length = Assn.list a (l.take 0 ++ List.replicate (l.length - 0) 0) := by
    intro a l hl; simp [Assn.free, hl]
  rw [hfree_eq locU (batchUList x.es) (batchUList_length x.es),
      hfree_eq locV (batchVList x.es) (batchVList_length x.es),
      hfree_eq locSub (List.range x.es.length) List.length_range]
  sep_for (fun i =>
    (⟨[eP, x.es.length, locU, locV, locSub, i], (),
      i ≤ x.es.length, 60 * (x.es.length - i) + 10,
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list locU ((batchUList x.es).take i ++ List.replicate ((batchUList x.es).length - i) 0),
       Assn.list locV ((batchVList x.es).take i ++ List.replicate ((batchVList x.es).length - i) 0),
       Assn.list locSub ((List.range x.es.length).take i ++
         List.replicate ((List.range x.es.length).length - i) 0)]⟩ : OSInv Unit))
  · have h2i_lt : 2 * i < (edgeCells (toNatEdges x.es)).length := by wr_omega
    have h2i1_lt : 2 * i + 1 < (edgeCells (toNatEdges x.es)).length := by wr_omega
    have hget := edgeCells_toNatEdges_getD x.es hhi
    have hu_eq : (edgeCells (toNatEdges x.es))[2 * i]'h2i_lt = (batchUList x.es)[i]'(by simp [hhi]) := by
      rw [← List.getD_eq_getElem _ 0 h2i_lt, hget.1, batchUList_getElem]
    have hv_eq : (edgeCells (toNatEdges x.es))[2 * i + 1]'h2i1_lt = (batchVList x.es)[i]'(by simp [hhi]) := by
      rw [← List.getD_eq_getElem _ 0 h2i1_lt, hget.2, batchVList_getElem]
    sep_run
    · exact set_take_append_zeros (by simp [hhi]) hu_eq.symm
    · exact set_take_append_zeros (by simp [hhi]) hv_eq.symm
    · exact set_take_append_zeros (by simp [hhi]) (by simp)
  · sep_run

/-! ### 2. `batchWriteColHdr`: write 16-word `ColoringCfg` header and init `missSet` -/

/-- Write the 16-word `ColoringCfg.ofScratch` header at `cH` and initialize the empty `missSet`
via `vsetsInit`, parameterized by `mode` (`0` = `.simple`, `1` = `.multi`). -/
wram_def batchWriteColHdr (fVSetInit : ℕ) (cH, n, m, κ, mode, degArr, addrMiss, dictH) {
  mem[cH] := n
  mem[cH + 1] := m
  mem[cH + 2] := κ
  mem[cH + 3] := mode
  mem[cH + 4] := 0
  mem[cH + 5] := cH + 16
  mem[cH + 6] := cH + 16 + m
  mem[cH + 7] := degArr
  mem[cH + 8] := cH + 16 + 2 * m
  mem[cH + 9] := cH + 16 + 4 * m
  mem[cH + 10] := cH + 16 + 5 * m
  mem[cH + 11] := cH + 17 + 5 * m + κ
  mem[cH + 12] := cH + 17 + 6 * m + κ
  mem[cH + 13] := cH + 17 + 7 * m + κ
  missH := cH + 21 + 8 * m + 4 * κ
  mem[cH + 14] := missH
  mem[cH + 15] := dictH
  r := fVSetInit(missH, addrMiss, missH + 5, missH + 5 + 2 * m)
  return 0
}

private lemma free_split_16 (a : ℕ) :
    Assn.free a 16 =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) *
      (a + 4 ↦ 0) * (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) *
      (a + 8 ↦ 0) * (a + 9 ↦ 0) * (a + 10 ↦ 0) * (a + 11 ↦ 0) *
      (a + 12 ↦ 0) * (a + 13 ↦ 0) * (a + 14 ↦ 0) * (a + 15 ↦ 0) := by
  simp only [Assn.free, List.replicate, Assn.list, mul_one, ← mul_assoc, Nat.add_assoc]

private lemma list_header16 (a v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :
    (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) *
    (a + 4 ↦ v4) * (a + 5 ↦ v5) * (a + 6 ↦ v6) * (a + 7 ↦ v7) *
    (a + 8 ↦ v8) * (a + 9 ↦ v9) * (a + 10 ↦ v10) * (a + 11 ↦ v11) *
    (a + 12 ↦ v12) * (a + 13 ↦ v13) * (a + 14 ↦ v14) * (a + 15 ↦ v15) =
      Assn.list a [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := by
  simp only [Assn.list, mul_one, ← mul_assoc, Nat.add_assoc]

/-- Specification of `batchWriteColHdr`. -/
def batchWriteColHdrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × PaletteMode × ℕ) where
  pre := fun (n, m, κ, mode, dictK) args =>
    ⨆ (cH : ℕ) (degArr : ℕ) (addrMiss : ℕ) (dictH : ℕ),
      let cfg := ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK
      ⌜args = [cH, n, m, κ, mode.toNat, degArr, addrMiss, dictH] ∧
        1 ≤ m ∧ 26 < 2 ^ w ∧ cH + coloringScratchWords m κ ≤ 2 ^ w⌝ *
      Assn.free cH 16 *
      Assn.free cfg.missH 5 *
      Assn.free addrMiss n *
      Assn.free cfg.touchedMiss (2 * m) *
      Assn.free cfg.poolMiss (12 * m)
  post := fun (n, m, κ, mode, dictK) args v =>
    ⨆ (cH : ℕ) (degArr : ℕ) (addrMiss : ℕ) (dictH : ℕ),
      let cfg := ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK
      ⌜args = [cH, n, m, κ, mode.toNat, degArr, addrMiss, dictH] ∧ v = 0⌝ *
      Assn.list cH (cfg.header 0) *
      vsets cfg.missH cfg.missVSetCfg VSetState.empty

theorem batchWriteColHdr_meetsPriv {w : ℕ} {p : Program} {f fVSetInit : ℕ}
    (hp : p.procs[f]? = some (batchWriteColHdr fVSetInit))
    (hVSetInit : MeetsPriv w p fVSetInit (vsetsInitSpec.withCost fun _ _ => 30)) :
    MeetsPriv w p f ((batchWriteColHdrSpec w).withCost fun _ _ => 320) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hVI := hVSetInit isPriv
  sep_enter ⟨n, m, κ, mode, dictK⟩ with hm1 h26 hspan
  sep_words
  dsimp only [coloringScratchWords] at hspan
  let cfg := ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK
  have hpool_pos : 0 < cfg.missVSetCfg.poolBase := by
    dsimp [cfg, ColoringCfg.ofScratch, ColoringCfg.missVSetCfg]; wr_omega
  sep_apply free_split_16 cH
  -- Step through the 16 stores and `missH` assignment (17 steps), stopping before `fVSetInit`.
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step
  have hmiss_eq : missH = cfg.missH := by
    dsimp [cfg, ColoringCfg.ofScratch]; wr_omega
  have htouch_eq : missH + 5 = cfg.touchedMiss := by
    dsimp [cfg, ColoringCfg.ofScratch]; wr_omega
  have hpool_eq : missH + 5 + 2 * m = cfg.poolMiss := by
    dsimp [cfg, ColoringCfg.ofScratch]; wr_omega
  have hhdr :
      (cH ↦ n) * (cH + 1 ↦ m) * (cH + 2 ↦ κ) * (cH + 3 ↦ mode.toNat) *
      (cH + 4 ↦ 0) * (cH + 5 ↦ cH + 16) * (cH + 6 ↦ cH + 16 + m) * (cH + 7 ↦ degArr) *
      (cH + 8 ↦ cH + 16 + 2 * m) * (cH + 9 ↦ cH + 16 + 4 * m) * (cH + 10 ↦ cH + 16 + 5 * m) *
      (cH + 11 ↦ cH + 17 + 5 * m + κ) * (cH + 12 ↦ cH + 17 + 6 * m + κ) *
      (cH + 13 ↦ cH + 17 + 7 * m + κ) * (cH + 14 ↦ missH) * (cH + 15 ↦ dictH) =
      Assn.list cH (cfg.header 0) := by
    rw [hmiss_eq]
    exact list_header16 cH n m κ mode.toNat 0 (cH + 16) (cH + 16 + m) degArr
      (cH + 16 + 2 * m) (cH + 16 + 4 * m) (cH + 16 + 5 * m) (cH + 17 + 5 * m + κ)
      (cH + 17 + 6 * m + κ) (cH + 17 + 7 * m + κ) cfg.missH dictH
  sep_apply hhdr
  have hvs_pre :
      Assn.free (ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK).missH 5 *
      Assn.free addrMiss n *
      Assn.free (ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK).touchedMiss (2 * m) *
      Assn.free (ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK).poolMiss (12 * m) =
      Assn.free missH 5 *
      Assn.free cfg.missVSetCfg.addrBase cfg.missVSetCfg.n *
      Assn.free cfg.missVSetCfg.touchedBase cfg.missVSetCfg.maxT *
      Assn.free cfg.missVSetCfg.poolBase cfg.missVSetCfg.poolCap := by
    rw [hmiss_eq]; rfl
  sep_apply hvs_pre
  have htouch_lt : missH + 5 < 2 ^ w := by wr_omega
  have hpool_lt : missH + 5 + 2 * m < 2 ^ w := by wr_omega
  sep_step from cfg.missVSetCfg
  · rw [hmiss_eq]; sep_run
  · exact htouch_eq
  · exact hpool_eq

/-! ### 3. `batchWriteBack`: write updated colors from `ColoringDS` back into `cP` -/

/-- Write the `m` edge colors stored in `ColoringDS` at `cH` back into the flat array `cP`
in `O(m + 1)` time. -/
wram_def batchWriteBack (fColGet : ℕ) (cH, m, cP) {
  for i in 0 .. m {
    c := fColGet(cH, i)
    mem[cP + i] := c
  }
  return 0
}

/-- Specification of `batchWriteBack`. -/
def batchWriteBackSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × List ℕ) where
  pre := fun (cfg, G, χ, ds, col) args =>
    ⨆ (cH : ℕ) (cP : ℕ),
      ⌜args = [cH, cfg.m, cP] ∧ col.length = cfg.m⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.list cP col
  post := fun (cfg, G, χ, ds, _col) args v =>
    ⨆ (cH : ℕ) (cP : ℕ),
      ⌜args = [cH, cfg.m, cP] ∧ v = 0⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.list cP (writeBackList cfg.m χ)

theorem batchWriteBack_meetsPriv {w : ℕ} {p : Program} {f fColGet : ℕ}
    (hp : p.procs[f]? = some (batchWriteBack fColGet))
    (hColGet : MeetsPriv w p fColGet ((colGetSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((batchWriteBackSpec w).withCost fun x _ => 65 * x.1.m + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hGet := hColGet isPriv
  sep_enter ⟨cfg, G, χ, ds, col⟩ with hcolLen
  sep_words
  have hinit : Assn.list cP col = Assn.list cP ((writeBackList cfg.m χ).take 0 ++ col.drop 0) := by
    simp
  rw [hinit]
  sep_for (fun i (c0 : ℕ) =>
    (⟨[cH, cfg.m, cP, i, c0], (), i ≤ cfg.m, 55 * (cfg.m - i) + 10,
      [coloringDS w cH cfg G χ ds,
       Assn.list cP ((writeBackList cfg.m χ).take i ++ col.drop i)]⟩ : OSInv Unit)) with c0
  · sep_step from (cfg, G, χ, ds)
    sep_run
    exact set_take_append_drop_eq (by simp [hcolLen]) (by simp [hhi])
      ((writeBackList_getElem (χ := χ) hhi).trans hc.symm)
  · have hfin : (writeBackList cfg.m χ).take cfg.m ++ col.drop cfg.m = writeBackList cfg.m χ := by
      rw [List.take_of_length_le (by simp), List.drop_of_length_le (by omega), List.append_nil]
    rw [hfin]
    sep_run

/-! ### 4. `batchZeroIn`: zero `locU`, `locV`, `locSub` back to `Assn.free` -/

/-- Zero the three `m`-word temporary input arrays `locU`, `locV`, `locSub` back to `Assn.free`
using `DS9`'s `arrZero`, in `O(m + 1)` time. -/
wram_def batchZeroIn (fZero : ℕ) (locU, locV, locSub, m) {
  r := fZero(locU, m)
  r := fZero(locV, m)
  r := fZero(locSub, m)
  return 0
}

/-- Specification of `batchZeroIn`. -/
def batchZeroInSpec : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (uL, vL, sL) args =>
    ⨆ (locU : ℕ) (locV : ℕ) (locSub : ℕ),
      ⌜args = [locU, locV, locSub, uL.length] ∧
        vL.length = uL.length ∧ sL.length = uL.length⌝ *
      Assn.list locU uL * Assn.list locV vL * Assn.list locSub sL
  post := fun (uL, _vL, _sL) args v =>
    ⨆ (locU : ℕ) (locV : ℕ) (locSub : ℕ),
      ⌜args = [locU, locV, locSub, uL.length] ∧ v = 0⌝ *
      Assn.free locU uL.length * Assn.free locV uL.length * Assn.free locSub uL.length

theorem batchZeroIn_meetsPriv {w : ℕ} {p : Program} {f fZero : ℕ}
    (hp : p.procs[f]? = some (batchZeroIn fZero))
    (hZero : MeetsPriv w p fZero (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14)) :
    MeetsPriv w p f (batchZeroInSpec.withCost fun x _ => 60 * x.1.length + 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hZ := hZero isPriv
  sep_enter ⟨uL, vL, sL⟩ with hvL hsL
  sep_step from uL
  sep_step from vL
  sep_step from sL
  rw [hvL, hsL]
  sep_run

end Vizing.BatchProg
