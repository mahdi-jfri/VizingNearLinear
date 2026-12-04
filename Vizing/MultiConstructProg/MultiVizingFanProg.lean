module

public import Vizing.DS9.UCompDelete
public import Vizing.Sec7Prog.FanPoolCopy
public import Vizing.Sec7Prog.FanPoolInit
public import Vizing.Sec7Prog.PruneCase12Prog
public import Vizing.MultiConstructProg.MultiFanPoolDef
public import Vizing.MultiConstructProg.MultiVizingAtProg

/-!
# Fan-Pool Wrappers for Multigraph Vizing Activation (`Vizing/MultiConstructProg/MultiVizingFanProg.lean`)

Wraps the core zero-scratch multigraph activation procedures of `MultiVizingAtProg.lean` with
`multiFanPoolDS` field/metadata reads, leaf buffer copy-out/zeroing, and u-edge deletion:

* `multiVizingTrivFanProg` (`OMeets`, `2565 * |F.parentChain (k-1)| + 125 * |F| + 460`):
  activates a trivial fan `fid` in Phase 0 of `Reduce-U-Edges`.
* `multiVizingAtFanProg` (`OMeets`, `5200 * (multiVizingAt G κ χ F).2 + 125 * |F| + 3450`):
  activates a non-trivial fan `fid` in `Update-Path` Cases 1, 2, 2', and 3, leaving
  `(outBuf ↦ yOut) * (outBuf + 1 ↦ 0)`.
* `deleteMultiFanUEdgeProg` (`OMeets`, `1740`): reads `(u, v₁, e₁, α)` of `fid` from
  `multiFanPoolDS` and deletes `e_F` from `UCompDS`, updating `U` to `eraseMultiFanUEdge U F`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### `multiVizingTrivFanProg` and `multiVizingAtFanProg` (fan-pool wrappers) -/

/-- Copy trivial fan `fid` out of `multiFanPoolDS`, run `multiVizingTrivProg`, zero
`(vBuf, eBuf, pBuf)[0..k-1]`, and return `dam`. -/
wram_def multiVizingTrivFanProg (fReadField fReadMeta fCopyOut fVizingTriv fZeroBuf3 : ℕ)
    (cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf) {
  u := fReadField(fpH, fid, 1)
  vCol := fReadMeta(metaBuf, fid, 0)
  repIdx := fReadMeta(metaBuf, fid, 1)
  k := fCopyOut(fpH, fid, vBuf, eBuf, pBuf)
  dam := fVizingTriv(cH, uH, u, repIdx, vCol, eBuf, pBuf)
  d := fZeroBuf3(vBuf, eBuf, pBuf, k)
  return dam
}

structure MultiVizingTrivFanCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : MultiVizingFan ℕ ℕ
  cap : ℕ

structure MultiVizingTrivFanPre (x : MultiVizingTrivFanCtx) : Prop where
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fan_valid : x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F
  triv : x.F.IsTrivial x.G x.cCfg.κ x.χ
  meta_eq : x.fMeta x.F = multiFanMeta x.G x.cCfg.κ x.χ x.F
  u_lt : x.F.center < x.cCfg.n
  len_le : x.F.leaves.length ≤ x.cap

def multiVizingTrivFanSpec (w : ℕ) : OSpec DictState MultiVizingTrivFanCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.fid, vBuf, eBuf, pBuf] ∧
        MultiVizingTrivFanPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap
  post := fun x args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      let q := x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F
      ⌜args = [cH, uH, fpH, metaBuf, x.fid, vBuf, eBuf, pBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult x.U q.1 q.2 (if dam = 0 then none else x.idMap (dam - 1)) ∧
        (0 < dam → ∃ g, x.idMap (dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < x.cCfg.m) ∧
        (dam = 0 → ∀ g ∈ x.U, g.colorAt q.1 ≠ some q.2)⌝ *
      coloringDS w cH x.cCfg x.G (x.G.multiVizing x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (x.G.multiVizing x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap

theorem multiVizingTrivFanProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fReadMeta fCopyOut fVizingTriv fZeroBuf3 : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingTrivFanProg fReadField fReadMeta fCopyOut fVizingTriv fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hReadMeta : OMeets (rdictOracle w dp isPriv) w p fReadMeta
      (((multiFanReadMetaSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ =>
        80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hVizingTriv : OMeets (rdictOracle w dp isPriv) w p fVizingTriv
      ((multiVizingTrivSpec w).withCost fun x _ =>
        2565 * (x.F.parentChain (x.F.leaves.length - 1)).length + 170))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingTrivFanSpec w).withCost fun x _ =>
        2565 * (x.F.parentChain (x.F.leaves.length - 1)).length + 125 * x.F.leaves.length + 460) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  have hlen_le := hPre.len_le
  have hcap_pool : (toPoolFan x.F).leaves.length ≤ x.cap := by simpa using hlen_le
  have ⟨hle_len, hlc_len, hlv_len, hbuf_eq, hbuf_zv, hbuf_ze, hbuf_zc⟩ := leafBuf_getD hcap_pool
  have hmeta_0 : (x.fMeta x.F).1 = x.G.multiVizingColor x.cCfg.κ x.χ x.F := by
    rw [hPre.meta_eq]; simp [multiFanMeta, hPre.triv]
  have hmeta_1 : (x.fMeta x.F).2.1 = x.F.leaves.length - 1 := by
    rw [hPre.meta_eq]; simp [multiFanMeta, hPre.triv]
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap x.fid = some (toPoolFan x.F) := by simp [poolMap, hfid_some]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr1
  have hu_eq : u = x.F.center := by
    simpa [toPoolFan] using (hr1 (toPoolFan x.F) hpool_map).2.1 rfl
  subst hu_eq
  sep_apply multiFanPoolDS_intro hM
  sep_step from (fpH, x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F, 0) with hvCol
  simp only [↓reduceIte, hmeta_0] at hvCol; subst hvCol
  sep_step from (fpH, x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F, 1) with hrepIdx
  simp only [one_ne_zero, ↓reduceIte, hmeta_1] at hrepIdx; subst hrepIdx
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM2 : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref_1 metaL_1 := by assumption
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref_1, x.S, x.fb, x.lb,
      toPoolFan x.F, x.cap)
  have hk_eq : k = x.F.leaves.length := by simpa using (by assumption : k = (toPoolFan x.F).leaves.length)
  subst hk_eq
  sep_apply multiFanPoolDS_intro hM2
  set vsL' := (toPoolFan x.F).leafVertices ++ List.replicate (x.cap - (toPoolFan x.F).leaves.length) 0
  set esL' := (toPoolFan x.F).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F).leaves.length) 0
  set psL' := (toPoolFan x.F).leafColors ++ List.replicate (x.cap - (toPoolFan x.F).leaves.length) 0
  have hbuf_multi : ∀ (i : ℕ) (hi : i < x.F.leaves.length),
      esL'.getD i 0 = x.F.leaves[i].edge ∧ psL'.getD i 0 = x.F.leaves[i].parent := fun i hi => by
    simpa [esL', psL', toPoolFan] using hbuf_eq i (by simpa using hi)
  let tCtx : MultiVizingTrivCtx :=
    ⟨x.cCfg, x.uCfg, x.G, x.μ, x.χ, x.U, x.idMap, x.F, esL', psL'⟩
  have ht_f := hPre.fan_valid; have ht_t := hPre.triv; have ht_u := hPre.u_lt
  have ht_es : tCtx.F.leaves.length ≤ tCtx.esL.length := by simp [tCtx, hle_len, hlen_le]
  have ht_ps : tCtx.F.leaves.length ≤ tCtx.psL.length := by simp [tCtx, hlc_len, hlen_le]
  sep_step from tCtx
  dsimp only [tCtx] at *
  have hle1 : x.F.leaves.length ≤ vsL'.length := by omega
  have hle2 : x.F.leaves.length ≤ esL'.length := by omega
  have hle3 : x.F.leaves.length ≤ psL'.length := by omega
  have hzv' : ∀ j, x.F.leaves.length ≤ j → j < vsL'.length → vsL'.getD j 0 = 0 := by simpa [vsL'] using hbuf_zv
  have hze' : ∀ j, x.F.leaves.length ≤ j → j < esL'.length → esL'.getD j 0 = 0 := by simpa [esL'] using hbuf_ze
  have hzp' : ∀ j, x.F.leaves.length ≤ j → j < psL'.length → psL'.getD j 0 = 0 := by simpa [psL'] using hbuf_zc
  sep_step from (vsL', esL', psL', x.F.leaves.length)
  rw [hlv_len, hle_len, hlc_len]
  sep_step

/-- Copy non-trivial fan `fid` out of `multiFanPoolDS`, run `multiVizingNonTrivProg`, zero
`(vBuf, eBuf, pBuf)[0..k-1]`, leave `(outBuf ↦ yOut) * (outBuf + 1 ↦ 0)`, and return `dam`. -/
wram_def multiVizingAtFanProg (fReadField fReadMeta fCopyOut fVizingNonTriv fZeroBuf3 : ℕ)
    (cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf, outBuf) {
  u := fReadField(fpH, fid, 1)
  alpha := fReadField(fpH, fid, 2)
  vCol := fReadMeta(metaBuf, fid, 0)
  repIdx := fReadMeta(metaBuf, fid, 1)
  k := fCopyOut(fpH, fid, vBuf, eBuf, pBuf)
  dam := fVizingNonTriv(cH, uH, u, alpha, k, vCol, repIdx, vBuf, eBuf, pBuf, outBuf)
  d := fZeroBuf3(vBuf, eBuf, pBuf, k)
  return dam
}

structure MultiVizingAtFanCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : MultiVizingFan ℕ ℕ
  cap : ℕ

structure MultiVizingAtFanPre (x : MultiVizingAtFanCtx) : Prop where
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  meta_nt : x.fMeta x.F = (multiRepeatColor x.F, multiRepeatIndex x.F, 0)
  u_lt : x.F.center < x.cCfg.n
  c_bounds : 1 ≤ multiRepeatColor x.F ∧ multiRepeatColor x.F ≤ x.cCfg.κ
  j_lt : multiRepeatIndex x.F < x.F.leaves.length
  par_lt : ∀ (r : ℕ) (hr : r < x.F.leaves.length), 0 < r → x.F.leaves[r].parent < r
  trunc_valid : multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center →
    x.G.IsValidRotationChain x.cCfg.κ x.χ x.F.center
      (x.F.parentChainVertices (multiRepeatIndex x.F))
      (x.F.parentChainEdges (multiRepeatIndex x.F)) ∧
    multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ (x.F.leaves[multiRepeatIndex x.F]'j_lt).vertex
  normal_valid : multiRepeatColor x.F ∉ x.G.miss x.cCfg.κ x.χ x.F.center →
    x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F ∧ ¬ x.F.IsTrivial x.G x.cCfg.κ x.χ
  len_le : x.F.leaves.length ≤ x.cap

def multiVizingAtFanSpec (w : ℕ) : OSpec DictState MultiVizingAtFanCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.fid, vBuf, eBuf, pBuf, outBuf] ∧
        MultiVizingAtFanPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2
  post := fun x args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      let yOut := if multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center
        then x.F.center else x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F
      let q := x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F
      ⌜args = [cH, uH, fpH, metaBuf, x.fid, vBuf, eBuf, pBuf, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        (multiRepeatColor x.F ∉ x.G.miss x.cCfg.κ x.χ x.F.center →
          dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
          EdgeGraph.IsFindComponentResult x.U q.1 q.2 (if dam = 0 then none else x.idMap (dam - 1)) ∧
          (0 < dam → ∃ g, x.idMap (dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < x.cCfg.m) ∧
          (dam = 0 → ∀ g ∈ x.U, g.colorAt q.1 ≠ some q.2))⌝ *
      coloringDS w cH x.cCfg x.G (multiVizingAt x.G x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (multiVizingAt x.G x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      (outBuf ↦ yOut) * (outBuf + 1 ↦ 0)

theorem multiVizingAtFanProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fReadMeta fCopyOut fVizingNonTriv fZeroBuf3 : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiVizingAtFanProg fReadField fReadMeta fCopyOut fVizingNonTriv fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hReadMeta : OMeets (rdictOracle w dp isPriv) w p fReadMeta
      (((multiFanReadMetaSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ =>
        80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hVizingNonTriv : OMeets (rdictOracle w dp isPriv) w p fVizingNonTriv
      ((multiVizingNonTrivSpec w).withCost fun x _ =>
        5200 * (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 + 3100))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingAtFanSpec w).withCost fun x _ =>
        5200 * (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 + 125 * x.F.leaves.length + 3450) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  have hlen_le := hPre.len_le
  have hcap_pool : (toPoolFan x.F).leaves.length ≤ x.cap := by simpa using hlen_le
  have ⟨hle_len, hlc_len, hlv_len, hbuf_eq, hbuf_zv, hbuf_ze, hbuf_zc⟩ := leafBuf_getD hcap_pool
  have hmeta_0 : (x.fMeta x.F).1 = multiRepeatColor x.F := by rw [hPre.meta_nt]
  have hmeta_1 : (x.fMeta x.F).2.1 = multiRepeatIndex x.F := by rw [hPre.meta_nt]
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap x.fid = some (toPoolFan x.F) := by simp [poolMap, hfid_some]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr1
  have hu_eq : u = x.F.center := by
    simpa [toPoolFan] using (hr1 (toPoolFan x.F) hpool_map).2.1 rfl
  subst hu_eq
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.F.prime := by
    simpa [toPoolFan] using (hr2 (toPoolFan x.F) hpool_map).2.2.1 rfl
  subst hα_eq
  sep_apply multiFanPoolDS_intro hM
  sep_step from (fpH, x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F, 0) with hvCol
  simp only [↓reduceIte, hmeta_0] at hvCol; subst hvCol
  sep_step from (fpH, x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F, 1) with hrepIdx
  simp only [one_ne_zero, ↓reduceIte, hmeta_1] at hrepIdx; subst hrepIdx
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM2 : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref_1 metaL_1 := by assumption
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref_1, x.S, x.fb, x.lb,
      toPoolFan x.F, x.cap)
  have hk_eq : k = x.F.leaves.length := by simpa using (by assumption : k = (toPoolFan x.F).leaves.length)
  subst hk_eq
  sep_apply multiFanPoolDS_intro hM2
  set vsL' := (toPoolFan x.F).leafVertices ++ List.replicate (x.cap - (toPoolFan x.F).leaves.length) 0
  set esL' := (toPoolFan x.F).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F).leaves.length) 0
  set psL' := (toPoolFan x.F).leafColors ++ List.replicate (x.cap - (toPoolFan x.F).leaves.length) 0
  have hbuf_multi : ∀ (i : ℕ) (hi : i < x.F.leaves.length),
      vsL'.getD i 0 = x.F.leaves[i].vertex ∧
      esL'.getD i 0 = x.F.leaves[i].edge ∧ psL'.getD i 0 = x.F.leaves[i].parent := fun i hi => by
    have hv : vsL'.getD i 0 = x.F.leaves[i].vertex := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      dsimp only [vsL']
      rw [List.getElem_append_left (by simp [toPoolFan_leafVertices, MultiVizingFan.leafVertices]; omega)]
      simp [toPoolFan_leafVertices, MultiVizingFan.leafVertices]
    have hep : esL'.getD i 0 = x.F.leaves[i].edge ∧ psL'.getD i 0 = x.F.leaves[i].parent := by
      simpa [esL', psL', toPoolFan] using hbuf_eq i (by simpa using hi)
    exact ⟨hv, hep.1, hep.2⟩
  let ntCtx : MultiVizingNonTrivCtx :=
    ⟨x.cCfg, x.uCfg, x.G, x.μ, x.χ, x.U, x.idMap, x.F, vsL', esL', psL'⟩
  have hntPre : MultiVizingNonTrivPre ntCtx :=
    ⟨hPre.u_lt, hPre.c_bounds, hPre.j_lt, hPre.par_lt, hPre.trunc_valid, hPre.normal_valid,
     by simp [ntCtx, hlv_len, hlen_le], by simp [ntCtx, hle_len, hlen_le],
     by simp [ntCtx, hlc_len, hlen_le], hbuf_multi⟩
  sep_step from ntCtx
  dsimp only [ntCtx] at *
  have hle1 : x.F.leaves.length ≤ vsL'.length := by omega
  have hle2 : x.F.leaves.length ≤ esL'.length := by omega
  have hle3 : x.F.leaves.length ≤ psL'.length := by omega
  have hzv' : ∀ j, x.F.leaves.length ≤ j → j < vsL'.length → vsL'.getD j 0 = 0 := by simpa [vsL'] using hbuf_zv
  have hze' : ∀ j, x.F.leaves.length ≤ j → j < esL'.length → esL'.getD j 0 = 0 := by simpa [esL'] using hbuf_ze
  have hzp' : ∀ j, x.F.leaves.length ≤ j → j < psL'.length → psL'.getD j 0 = 0 := by simpa [psL'] using hbuf_zc
  sep_step from (vsL', esL', psL', x.F.leaves.length)
  rw [hlv_len, hle_len, hlc_len]
  sep_step

/-! ### `deleteMultiFanUEdgeProg`: delete `e_F` from `UCompDS` -/

/-- Read `(u, v₁, e₁, α)` of multigraph fan `fid` from `multiFanPoolDS` and delete `e_F` from
`UCompDS`. -/
wram_def deleteMultiFanUEdgeProg (fReadField fDelEdge : ℕ) (cH, uH, fpH, fid) {
  u := fReadField(fpH, fid, 1)
  v1 := fReadField(fpH, fid, 5)
  e1 := fReadField(fpH, fid, 6)
  alpha := fReadField(fpH, fid, 2)
  d := fDelEdge(cH, uH, u, v1, e1, alpha)
  return 0
}

structure DeleteMultiFanUEdgeCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  metaBuf : ℕ
  fid : ℕ
  F : MultiVizingFan ℕ ℕ
  eF : UEdge ℕ ℕ

structure DeleteMultiFanUEdgePre (x : DeleteMultiFanUEdgeCtx) : Prop where
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fan_edge : EdgeGraph.IsMultiVizingFanOfUEdge x.F x.eF
  eF_lt : x.eF.edge < x.cCfg.m

def deleteMultiFanUEdgeSpec (w : ℕ) : OSpec DictState DeleteMultiFanUEdgeCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ),
      ⌜args = [cH, uH, fpH, x.fid] ∧ DeleteMultiFanUEdgePre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH x.metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.fid] ∧ r = 0 ∧
        eraseMultiFanUEdge x.U x.F = x.U.erase (.edge x.eF) ∧
        DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ (eraseMultiFanUEdge x.U x.F) idMap' ds' *
      multiFanPoolDS w fpH x.metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb

theorem deleteMultiFanUEdgeProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fDelEdge : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (deleteMultiFanUEdgeProg fReadField fDelEdge))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((deleteMultiFanUEdgeSpec w).withCost fun _ _ => 1740) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  have hfe := hPre.fan_edge; have he1_lt_m := hPre.eF_lt
  have huEq : x.F.uEdge? = some x.eF := MultiVizingFan.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hfe
  have herase : eraseMultiFanUEdge x.U x.F = x.U.erase (.edge x.eF) := by
    simp [eraseMultiFanUEdge, huEq]
  have hleaves : ∃ l rest, (toPoolFan x.F).leaves = l :: rest ∧ l.vertex = x.eF.leaf ∧ l.edge = x.eF.edge := by
    cases hl : x.F.leaves with
    | nil => exact absurd hl hfe.2.2.1
    | cons l rest =>
      refine ⟨⟨l.vertex, l.edge, l.parent⟩, rest.map fun m => ⟨m.vertex, m.edge, m.parent⟩,
        by simp [toPoolFan, hl], ?_, ?_⟩
      · have := hfe.2.2.2.1; simpa [MultiVizingFan.firstVertex, hl] using this
      · have := hfe.2.2.2.2; simpa [MultiVizingFan.firstEdge, hl] using this
  obtain ⟨l0, rest0, hleaves_eq, hl0_v, hl0_e⟩ := hleaves
  sep_apply multiFanPoolDS_eq w fpH x.metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap x.fid = some (toPoolFan x.F) := by simp [poolMap, hfid_some]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr1
  have hu_eq : u = x.eF.center := by
    have h1 := (hr1 (toPoolFan x.F) hpool_map).2.1 rfl
    simpa [toPoolFan] using h1.trans hfe.1
  subst hu_eq
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr5
  have hv_eq : v1 = x.eF.leaf := by
    have := (hr5 (toPoolFan x.F) hpool_map).2.2.2.2.1 rfl
    rw [hleaves_eq] at this; exact this.trans hl0_v
  subst hv_eq
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr6
  have he_eq : e1 = x.eF.edge := by
    have := (hr6 (toPoolFan x.F) hpool_map).2.2.2.2.2.1 rfl
    rw [hleaves_eq] at this; exact this.trans hl0_e
  subst he_eq
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.eF.color := by
    have h2 := (hr2 (toPoolFan x.F) hpool_map).2.2.1 rfl
    simpa [toPoolFan] using h2.trans hfe.2.1
  subst hα_eq
  sep_apply multiFanPoolDS_intro hM
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap) with hres hr0' hr1' hr01 hpres
  have hU'_eq : U' = x.U.erase (.edge x.eF) := by
    rcases hr01 with rfl | rfl
    · simp only [↓reduceIte] at hres
      have hnot : UComponent.edge x.eF ∉ x.U := fun hm => by cases hres.1 hm
      rw [(hr0' rfl).1, Finset.erase_eq_of_notMem hnot]
    · exact hr1' rfl
  rw [hU'_eq, ← herase]
  sep_step

end Vizing.MultiConstructProg
