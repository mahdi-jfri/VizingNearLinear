module

public import Vizing.Sec7Prog.FanPoolDef
public import Vizing.DS.IdxSet
public import WordRAM.Syntax

/-!
# `FanPool` initialization, empty teardown, buffer zeroing, and `O(1)` queries

Implements and verifies the basic lifecycle and read-only operations on `FanPool` (`FanPoolDef.lean`),
all under `MeetsPriv` (uniformly over every private dictionary region `isPriv`):

* `zeroBuf1Prog`, `zeroBuf3Prog`: zero prefixes `0 .. k - 1` of 1 or 3 buffers back to `Assn.free`
  in `O(k + 1)` steps.
* `fanPoolInitProg`: initializes `fanPoolFree` into an empty `fanPoolDS` (`ℱ = ∅, S = ∅`) in `O(1)`.
* `fanPoolClearEmptyProg`: tears down an empty `fanPoolDS` (`ℱ = ∅`) back to `fanPoolFree` in
  `O(fanBound + leafBound + 1)` steps.
* `O(1)` read queries: `fanPoolLookupVert`, `fanPoolLookupPos`, `fanPoolReadField`,
  `fanPoolSize`, `fanPoolIsLive`, `fanPoolCopyIds`, `fanEdgeFan`, `fanEdgeFromV`, `fanEdgePrevE`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.Sec7Prog

/-! ### Helper lemma for all-zero lists -/

theorem list_eq_replicate_zero {xs : List ℕ} {n : ℕ}
    (hlen : xs.length = n) (hzero : ∀ i < n, xs.getD i 0 = 0) :
    xs = List.replicate n 0 := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
  rw [List.getElem_replicate]
  have h := hzero i (by simpa [hlen] using hi1)
  rwa [List.getD_eq_getElem xs 0 hi1] at h

/-! ### `zeroBuf1Prog` and `zeroBuf3Prog`: zero scratch buffers back to `Assn.free` -/

/-- Zero `buf[0 .. k - 1]` in `O(k + 1)` time. -/
wram_def zeroBuf1Prog (buf, k) {
  for i in 0 .. k {
    mem[buf + i] := 0
  }
  return 0
}

/-- Specification of `zeroBuf1Prog`: zeroes `buf[0 .. k - 1]`, turning `Assn.list buf xs` into
`Assn.free buf xs.length` whenever entries at indices `≥ k` are already `0`. -/
def zeroBuf1Spec : Spec (List ℕ × ℕ) where
  pre := fun (xs, k) args => ⨆ (buf : ℕ),
    ⌜args = [buf, k] ∧ k ≤ xs.length ∧ (∀ j, k ≤ j → j < xs.length → xs.getD j 0 = 0)⌝ *
    Assn.list buf xs
  post := fun (xs, k) args r => ⨆ (buf : ℕ),
    ⌜args = [buf, k] ∧ r = 0⌝ * Assn.free buf xs.length

theorem zeroBuf1Prog_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some zeroBuf1Prog) :
    MeetsPriv w p f (zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨xs, k⟩ with hk_le htail_zero
  sep_words
  sep_for (fun i (cur : List ℕ) =>
    ⟨[buf, k, i], (),
      i ≤ k ∧ cur.length = xs.length ∧
        (∀ j, (j < i ∨ k ≤ j) → j < xs.length → cur.getD j 0 = 0),
      15 * (k - i) + 8,
      [Assn.list buf cur]⟩) with cur
  · have hlen : cur.length = xs.length := by assumption
    have hcur_z : ∀ j, (j < i ∨ k ≤ j) → j < xs.length → cur.getD j 0 = 0 := by assumption
    sep_step
    intro j hj hj_lt
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    by_cases hji : j = i
    · subst hji; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hji)]
      have hj' : j < i ∨ k ≤ j := by omega
      have h0 := hcur_z j hj' hj_lt
      rwa [List.getD_eq_getElem cur 0 (by omega)] at h0
  · have hlen : cur.length = xs.length := by assumption
    have hcur_z : ∀ j, (j < k ∨ k ≤ j) → j < xs.length → cur.getD j 0 = 0 := by assumption
    have hz : cur = List.replicate xs.length 0 :=
      list_eq_replicate_zero hlen fun j hj => hcur_z j (by omega) hj
    rw [hz]; unfold Assn.free
    sep_step
  · intro j hj hj_lt
    exact htail_zero j (by omega) hj_lt

/-- Zero `vBuf[0..k-1]`, `eBuf[0..k-1]`, and `cBuf[0..k-1]` in `O(k + 1)` time. -/
wram_def zeroBuf3Prog (vBuf, eBuf, cBuf, k) {
  for i in 0 .. k {
    mem[vBuf + i] := 0
    mem[eBuf + i] := 0
    mem[cBuf + i] := 0
  }
  return 0
}

/-- Specification of `zeroBuf3Prog`: zeroes `vBuf, eBuf, cBuf` over `0 .. k - 1`, returning
`Assn.free` on all three buffers when indices `≥ k` are already `0`. -/
def zeroBuf3Spec : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (vs, es, cs, k) args => ⨆ (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
    ⌜args = [vBuf, eBuf, cBuf, k] ∧
      k ≤ vs.length ∧ k ≤ es.length ∧ k ≤ cs.length ∧
      (∀ j, k ≤ j → j < vs.length → vs.getD j 0 = 0) ∧
      (∀ j, k ≤ j → j < es.length → es.getD j 0 = 0) ∧
      (∀ j, k ≤ j → j < cs.length → cs.getD j 0 = 0)⌝ *
    Assn.list vBuf vs * Assn.list eBuf es * Assn.list cBuf cs
  post := fun (vs, es, cs, k) args r => ⨆ (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
    ⌜args = [vBuf, eBuf, cBuf, k] ∧ r = 0⌝ *
    Assn.free vBuf vs.length * Assn.free eBuf es.length * Assn.free cBuf cs.length

private theorem set_zero_preserves_band {xs : List ℕ} {i k n : ℕ}
    (hlen : xs.length = n) (hi : i < k) (_hk : k ≤ n)
    (hz : ∀ j, (j < i ∨ k ≤ j) → j < n → xs.getD j 0 = 0) :
    ∀ j, (j < i + 1 ∨ k ≤ j) → j < n → (xs.set i 0).getD j 0 = 0 := by
  intro j hj hj_lt
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  by_cases hji : j = i
  · subst hji; simp [List.getElem_set_self]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    have h0 := hz j (by omega) hj_lt
    rwa [List.getD_eq_getElem xs 0 (by omega)] at h0

theorem zeroBuf3Prog_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some zeroBuf3Prog) :
    MeetsPriv w p f (zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨vs, es, cs, k⟩ with hkv hke hkc hzv hze hzc
  sep_words
  sep_for (fun i (st : List ℕ × List ℕ × List ℕ) =>
    ⟨[vBuf, eBuf, cBuf, k, i], (),
      i ≤ k ∧ st.1.length = vs.length ∧ st.2.1.length = es.length ∧ st.2.2.length = cs.length ∧
        (∀ j, (j < i ∨ k ≤ j) → j < vs.length → st.1.getD j 0 = 0) ∧
        (∀ j, (j < i ∨ k ≤ j) → j < es.length → st.2.1.getD j 0 = 0) ∧
        (∀ j, (j < i ∨ k ≤ j) → j < cs.length → st.2.2.getD j 0 = 0),
      35 * (k - i) + 10,
      [Assn.list vBuf st.1, Assn.list eBuf st.2.1, Assn.list cBuf st.2.2]⟩)
    with ⟨curV, curE, curC⟩
  · have hlv : curV.length = vs.length := by assumption
    have hle : curE.length = es.length := by assumption
    have hlc : curC.length = cs.length := by assumption
    have hcv : ∀ j, (j < i ∨ k ≤ j) → j < vs.length → curV.getD j 0 = 0 := by assumption
    have hce : ∀ j, (j < i ∨ k ≤ j) → j < es.length → curE.getD j 0 = 0 := by assumption
    have hcc : ∀ j, (j < i ∨ k ≤ j) → j < cs.length → curC.getD j 0 = 0 := by assumption
    sep_step; sep_step; sep_step
    · exact set_zero_preserves_band hlv hhi hkv hcv
    · exact set_zero_preserves_band hle hhi hke hce
    · exact set_zero_preserves_band hlc hhi hkc hcc
  · have hlv : curV.length = vs.length := by assumption
    have hle : curE.length = es.length := by assumption
    have hlc : curC.length = cs.length := by assumption
    have hcv : ∀ j, (j < k ∨ k ≤ j) → j < vs.length → curV.getD j 0 = 0 := by assumption
    have hce : ∀ j, (j < k ∨ k ≤ j) → j < es.length → curE.getD j 0 = 0 := by assumption
    have hcc : ∀ j, (j < k ∨ k ≤ j) → j < cs.length → curC.getD j 0 = 0 := by assumption
    rw [list_eq_replicate_zero hlv fun j hj => hcv j (by omega) hj,
        list_eq_replicate_zero hle fun j hj => hce j (by omega) hj,
        list_eq_replicate_zero hlc fun j hj => hcc j (by omega) hj]
    unfold Assn.free
    sep_step
  · intro j hj hj_lt; exact hzv j (by omega) hj_lt
  · intro j hj hj_lt; exact hze j (by omega) hj_lt
  · intro j hj hj_lt; exact hzc j (by omega) hj_lt

/-! ### `fanPoolInitProg`: initialize `FanPool` in `O(1)` time -/

/-- Initialize `FanPool` header at `fpH` and empty `activeFans` `idxSet` from zeroed memory. -/
wram_def fanPoolInitProg (fIdxInit : ℕ)
    (fpH, n, m, fanRec, fanFree, leafPool, leafFree, activeFans,
      vFanId, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE) {
  mem[fpH] := n
  mem[fpH + 1] := m
  mem[fpH + 6] := fanRec
  mem[fpH + 7] := fanFree
  mem[fpH + 8] := leafPool
  mem[fpH + 9] := leafFree
  mem[fpH + 10] := activeFans
  mem[fpH + 11] := vFanId
  mem[fpH + 12] := vFanPos
  mem[fpH + 13] := edgeFan
  mem[fpH + 14] := edgeFromV
  mem[fpH + 15] := edgePrevE
  mem[fpH + 16] := edgeNextE
  dummy := fIdxInit(activeFans, m)
  return 0
}

/-- Specification of `fanPoolInitProg`: turns `fanPoolFree fpH cfg` into an empty `fanPoolDS`
(`ℱ = ∅, S = ∅, fanBound = 0, leafBound = 0`) in `O(1)` time. -/
def fanPoolInitSpec (w : ℕ) : Spec (FanPoolCfg × EdgeGraph ℕ ℕ) where
  pre := fun (cfg, G) args => ⨆ (fpH : ℕ),
    ⌜args = [fpH, cfg.n, cfg.m, cfg.fanRec, cfg.fanFree, cfg.leafPool, cfg.leafFree,
        cfg.activeFans, cfg.vFanId, cfg.vFanPos, cfg.edgeFan, cfg.edgeFromV,
        cfg.edgePrevE, cfg.edgeNextE] ∧
      FanPoolWordOk w cfg ∧ G.edges = Finset.range cfg.m⌝ *
    fanPoolFree fpH cfg
  post := fun (cfg, G) args r => ⨆ (fpH : ℕ),
    ⌜args = [fpH, cfg.n, cfg.m, cfg.fanRec, cfg.fanFree, cfg.leafPool, cfg.leafFree,
        cfg.activeFans, cfg.vFanId, cfg.vFanPos, cfg.edgeFan, cfg.edgeFromV,
        cfg.edgePrevE, cfg.edgeNextE] ∧ r = 0⌝ *
    fanPoolDS w fpH cfg G ∅ (fun _ => none) (fun _ => []) ∅ 0 0

private theorem header_init_eq (cfg : FanPoolCfg) :
    (((((((((((((List.replicate 17 0).set 0 cfg.n).set 1 cfg.m).set 6 cfg.fanRec).set
      7 cfg.fanFree).set 8 cfg.leafPool).set 9 cfg.leafFree).set 10 cfg.activeFans).set
      11 cfg.vFanId).set 12 cfg.vFanPos).set 13 cfg.edgeFan).set 14 cfg.edgeFromV).set
      15 cfg.edgePrevE).set 16 cfg.edgeNextE = cfg.header 0 0 0 0 := rfl

theorem fanPoolInitProg_meetsPriv {w : ℕ} {p : Program} {f fIdxInit : ℕ}
    (hp : p.procs[f]? = some (fanPoolInitProg fIdxInit))
    (hIdxInit : MeetsPriv w p fIdxInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    MeetsPriv w p f ((fanPoolInitSpec w).withCost fun _ _ => 170) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxInit' := hIdxInit isPriv
  sep_enter ⟨cfg, G⟩ with hW hE
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  sep_apply (show fanPoolFree fpH cfg =
      Assn.list fpH (List.replicate 17 0) *
      Assn.list cfg.fanRec (List.replicate (12 * cfg.m) 0) *
      Assn.list cfg.fanFree (List.replicate cfg.m 0) *
      Assn.list cfg.leafPool (List.replicate (8 * cfg.m) 0) *
      Assn.list cfg.leafFree (List.replicate (2 * cfg.m) 0) *
      Assn.free cfg.activeFans (2 * cfg.m + 2) *
      Assn.list cfg.vFanId (List.replicate cfg.n 0) *
      Assn.list cfg.vFanPos (List.replicate cfg.n 0) *
      Assn.list cfg.edgeFan (List.replicate cfg.m 0) *
      Assn.list cfg.edgeFromV (List.replicate cfg.m 0) *
      Assn.list cfg.edgePrevE (List.replicate cfg.m 0) *
      Assn.list cfg.edgeNextE (List.replicate cfg.m 0) by
    unfold fanPoolFree Assn.free; rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from cfg.m
  have hhdr : _ = cfg.header 0 0 0 0 := header_init_eq cfg
  rw [hhdr]
  have hlive : liveFanIds cfg.m (fun _ => none) = ∅ := by ext x; simp
  rw [← hlive]
  sep_apply fanPoolDS_intro (FanPoolInv.empty hE) hW le_rfl le_rfl
  sep_step

/-! ### `fanPoolClearEmptyProg`: tear down an empty `FanPool` back to `fanPoolFree` -/

/-- Tear down an empty `FanPool` (`ℱ = ∅`) back to `fanPoolFree` in `O(fanFreeTop + leafFreeTop + 1)`. -/
wram_def fanPoolClearEmptyProg (fIdxClear fZeroBuf1 : ℕ) (fpH) {
  fft := mem[fpH + 3]
  ff := mem[fpH + 7]
  d1 := fZeroBuf1(ff, fft)
  lft := mem[fpH + 5]
  lf := mem[fpH + 9]
  d2 := fZeroBuf1(lf, lft)
  af := mem[fpH + 10]
  d3 := fIdxClear(af)
  d4 := fZeroBuf1(fpH, 17)
  return 0
}

/-- Specification of `fanPoolClearEmptyProg`: tears down `fanPoolDS` when `ℱ = ∅` back to
`fanPoolFree`, in `O(fanBound + leafBound + 1)` time. -/
def fanPoolClearEmptySpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × (ℕ → Option (VizingFan ℕ ℕ)) ×
      (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, fanMap, pref, S, fanBound, leafBound) args => ⨆ (fpH : ℕ),
    ⌜args = [fpH]⌝ * fanPoolDS w fpH cfg G ∅ fanMap pref S fanBound leafBound
  post := fun (cfg, _, _, _, _, _, _) args r => ⨆ (fpH : ℕ),
    ⌜args = [fpH] ∧ r = 0⌝ * fanPoolFree fpH cfg

private theorem fanPoolInv_empty_all_zero {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {fanMap : ℕ → Option (VizingFan ℕ ℕ)} {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ}
    (hI : FanPoolInv cfg G ∅ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes) :
    liveFanIds cfg.m fanMap = ∅ ∧
    fanRecL = List.replicate (12 * cfg.m) 0 ∧
    leafPoolL = List.replicate (8 * cfg.m) 0 ∧
    vFanIdL = List.replicate cfg.n 0 ∧
    vFanPosL = List.replicate cfg.n 0 ∧
    edgeFanL = List.replicate cfg.m 0 ∧
    edgeFromVL = List.replicate cfg.m 0 ∧
    edgePrevEL = List.replicate cfg.m 0 ∧
    edgeNextEL = List.replicate cfg.m 0 := by
  have hnone : ∀ fid, fanMap fid = none := fun fid => by
    cases hm : fanMap fid with
    | none => rfl
    | some F => exact absurd (hI.fan_mem_F fid F hm) (Finset.notMem_empty _)
  have hnodes : ∀ fid, nodes fid = [] := fun fid => hI.nodes_none fid (hnone fid)
  have hS0 : S = ∅ := by rw [hI.S_eq]; simp
  refine ⟨by ext x; simp [hnone], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine list_eq_replicate_zero hI.fanRecL_len fun idx hidx => ?_
    have hq : idx / 12 < cfg.m := by omega
    have hr : idx % 12 < 12 := by omega
    have hdm : 12 * (idx / 12) + idx % 12 = idx := by omega
    rw [← hdm, hI.fanRecL_eq (idx / 12) hq (idx % 12) hr, hnone]
    dsimp only [fanRecWords]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · refine list_eq_replicate_zero hI.leafPoolL_len fun idx hidx => ?_
    have hq : idx / 4 < 2 * cfg.m := by omega
    have hr : idx % 4 < 4 := by omega
    have hdm : 4 * (idx / 4) + idx % 4 = idx := by omega
    rw [← hdm]
    exact hI.leafPool_zero (idx / 4) hq (fun fid _ => by simp [hnodes]) (idx % 4) hr
  · exact list_eq_replicate_zero hI.vFanIdL_len fun x hx =>
      (hI.vFan_zero x hx fun _ h => absurd h (Finset.notMem_empty _)).1
  · exact list_eq_replicate_zero hI.vFanPosL_len fun x hx =>
      (hI.vFan_zero x hx fun _ h => absurd h (Finset.notMem_empty _)).2
  · exact list_eq_replicate_zero hI.edgeFanL_len fun e he =>
      (hI.edge_zero e he (by rw [hS0]; simp)).1
  · exact list_eq_replicate_zero hI.edgeFromVL_len fun e he =>
      (hI.edge_zero e he (by rw [hS0]; simp)).2.1
  · exact list_eq_replicate_zero hI.edgePrevEL_len fun e he =>
      (hI.edge_zero e he (by rw [hS0]; simp)).2.2.1
  · exact list_eq_replicate_zero hI.edgeNextEL_len fun e he =>
      (hI.edge_zero e he (by rw [hS0]; simp)).2.2.2

theorem fanPoolClearEmptyProg_meetsPriv {w : ℕ} {p : Program} {f fIdxClear fZeroBuf1 : ℕ}
    (hp : p.procs[f]? = some (fanPoolClearEmptyProg fIdxClear fZeroBuf1))
    (hIdxClear : MeetsPriv w p fIdxClear (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45))
    (hZero : MeetsPriv w p fZeroBuf1 (zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20)) :
    MeetsPriv w p f ((fanPoolClearEmptySpec w).withCost fun x _ =>
      25 * (x.2.2.2.2.2.1 + x.2.2.2.2.2.2) + 580) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxClear' := hIdxClear isPriv
  have hZero' := hZero isPriv
  sep_enter ⟨cfg, G, fanMap, pref, S, fanBound, leafBound⟩
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ∅ fanMap pref S fanBound leafBound
  have hI : FanPoolInv cfg G ∅ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fanBound := by assumption
  have hlB : leafFresh ≤ leafBound := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hfft_le : fanFreeTop ≤ fanFreeL.length := by
    rw [hI.fanFreeL_len]; have := hI.fanFreeTop_le; have := hI.fanFresh_le; omega
  have hlft_le : leafFreeTop ≤ leafFreeL.length := by
    rw [hI.leafFreeL_len]; have := hI.leafFreeTop_le; have := hI.leafFresh_le; omega
  have hfft_z : ∀ j, fanFreeTop ≤ j → j < fanFreeL.length → fanFreeL.getD j 0 = 0 := by
    rw [hI.fanFreeL_len]; exact hI.fanFree_zero
  have hlft_z : ∀ j, leafFreeTop ≤ j → j < leafFreeL.length → leafFreeL.getD j 0 = 0 := by
    rw [hI.leafFreeL_len]; exact hI.leafFree_zero
  have hfft_leB : fanFreeTop ≤ fanBound := le_trans hI.fanFreeTop_le hfB
  have hlft_leB : leafFreeTop ≤ leafBound := le_trans hI.leafFreeTop_le hlB
  obtain ⟨hlive0, hrec0, hleaf0, hvid0, hvpos0, hef0, hefr0, hep0, hen0⟩ :=
    fanPoolInv_empty_all_zero hI
  sep_step; dsimp [FanPoolCfg.header] at hfft; rcases hfft.symm with rfl
  sep_step; dsimp [FanPoolCfg.header] at hff; subst hff
  sep_step from (fanFreeL, fanFreeTop)
  sep_step; dsimp [FanPoolCfg.header] at hlft; rcases hlft.symm with rfl
  sep_step; dsimp [FanPoolCfg.header] at hlf; subst hlf
  sep_step from (leafFreeL, leafFreeTop)
  sep_step; dsimp [FanPoolCfg.header] at haf; subst haf
  sep_step from (cfg.m, liveFanIds cfg.m fanMap)
  sep_step from (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop, 17)
  rw [hI.fanFreeL_len, hI.leafFreeL_len, hrec0, hleaf0, hvid0, hvpos0, hef0, hefr0, hep0, hen0,
      hlive0]
  simp only [Finset.card_empty, Nat.mul_zero, Nat.zero_add]
  unfold fanPoolFree Assn.free
  sep_step

/-! ### `O(1)` read-only queries on `FanPool` -/

/-- Read `vFanId[x]` (`0` if absent, `fid + 1` if vertex `x` lies in live fan `fid`). -/
wram_def fanPoolLookupVert (fpH, x) {
  arr := mem[fpH + 11]
  r := mem[arr + x]
  return r
}

/-- Specification of `fanPoolLookupVert`. -/
def fanPoolLookupVertSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (x : ℕ),
    ⌜args = [fpH, x] ∧ x < cfg.n⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (x : ℕ),
    ⌜args = [fpH, x] ∧
      (r = 0 ↔ ∀ F ∈ ℱ, x ∉ F.vertices) ∧
      (0 < r → ∃ F, fanMap (r - 1) = some F ∧ F ∈ ℱ ∧ x ∈ F.vertices ∧ r - 1 < cfg.m)⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanPoolLookupVert_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanPoolLookupVert) :
    MeetsPriv w p f ((fanPoolLookupVertSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with hx
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hvid_len := hI.vFanIdL_len
  sep_step; dsimp [FanPoolCfg.header] at harr; subst harr
  sep_step
  have hspec :
      (vFanIdL[x]'(by omega) = 0 ↔ ∀ F ∈ ℱ, x ∉ F.vertices) ∧
      (0 < vFanIdL[x]'(by omega) →
        ∃ F, fanMap (vFanIdL[x]'(by omega) - 1) = some F ∧ F ∈ ℱ ∧ x ∈ F.vertices ∧
          vFanIdL[x]'(by omega) - 1 < cfg.m) := by
    have hget : vFanIdL[x]'(by omega) = vFanIdL.getD x 0 :=
      (List.getD_eq_getElem vFanIdL 0 (by omega)).symm
    rw [hget]
    by_cases hex : ∃ F ∈ ℱ, x ∈ F.vertices
    · obtain ⟨F, hF, hxF⟩ := hex
      obtain ⟨fid, hfid_fr, hfid_m⟩ := hI.F_mem_fan F hF
      have hfid_lt : fid < cfg.m := lt_of_lt_of_le hfid_fr hI.fanFresh_le
      have hval : vFanIdL.getD x 0 = fid + 1 := by
        rw [VizingFan.vertices, List.mem_cons] at hxF
        rcases hxF with rfl | hxL
        · exact (hI.vFan_center fid hfid_lt F hfid_m).1
        · rw [VizingFan.leafVertices, List.mem_map] at hxL
          obtain ⟨l, hl, rfl⟩ := hxL
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
          exact (hI.vFan_leaf fid hfid_lt F hfid_m q hq).1
      rw [hval]
      refine ⟨⟨by omega, fun hall => absurd hxF (hall F hF)⟩, fun _ => ?_⟩
      exact ⟨F, by simpa using hfid_m, hF, hxF, by omega⟩
    · push Not at hex
      have h0 : vFanIdL.getD x 0 = 0 := (hI.vFan_zero x hx hex).1
      rw [h0]
      exact ⟨⟨fun _ => hex, fun _ => rfl⟩, fun h => by omega⟩
  have hs1 := hspec.1
  have hs2 := hspec.2
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-- Read `vFanPos[x]` (`0` if center or absent, `q + 1` if leaf index `q` of its fan). -/
wram_def fanPoolLookupPos (fpH, x) {
  arr := mem[fpH + 12]
  r := mem[arr + x]
  return r
}

/-- Specification of `fanPoolLookupPos`. -/
def fanPoolLookupPosSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (x : ℕ),
    ⌜args = [fpH, x] ∧ x < cfg.n⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (x : ℕ),
    ⌜args = [fpH, x] ∧
      (∀ fid F, fanMap fid = some F → x = F.center → r = 0) ∧
      (∀ fid F, fanMap fid = some F → ∀ (q : ℕ) (hq : q < F.leaves.length),
        x = F.leaves[q].vertex → r = q + 1) ∧
      (∀ fid F, fanMap fid = some F → x ∈ F.vertices →
        (r = 0 ↔ x = F.center) ∧
        (0 < r → ∃ hq : r - 1 < F.leaves.length, F.leaves[r - 1].vertex = x))⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanPoolLookupPos_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanPoolLookupPos) :
    MeetsPriv w p f ((fanPoolLookupPosSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with hx
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hvpos_len := hI.vFanPosL_len
  sep_step; dsimp [FanPoolCfg.header] at harr; subst harr
  sep_step
  have hget : vFanPosL[x]'(by omega) = vFanPosL.getD x 0 :=
    (List.getD_eq_getElem vFanPosL 0 (by omega)).symm
  have hfid_lt : ∀ fid F, fanMap fid = some F → fid < cfg.m := fun fid F hm => by
    by_contra hge
    have : fanFresh ≤ fid := by have := hI.fanFresh_le; omega
    rw [hI.fan_ge_fresh fid this] at hm; cases hm
  have hc1 : ∀ fid F, fanMap fid = some F → x = F.center → vFanPosL[x]'(by omega) = 0 := by
    intro fid F hm rfl; rw [hget]; exact (hI.vFan_center fid (hfid_lt fid F hm) F hm).2
  have hc2 : ∀ fid F, fanMap fid = some F → ∀ (q : ℕ) (hq : q < F.leaves.length),
      x = F.leaves[q].vertex → vFanPosL[x]'(by omega) = q + 1 := by
    intro fid F hm q hq rfl; rw [hget]; exact (hI.vFan_leaf fid (hfid_lt fid F hm) F hm q hq).2
  have hc3 : ∀ fid F, fanMap fid = some F → x ∈ F.vertices →
      (vFanPosL[x]'(by omega) = 0 ↔ x = F.center) ∧
      (0 < vFanPosL[x]'(by omega) → ∃ hq : vFanPosL[x]'(by omega) - 1 < F.leaves.length,
        F.leaves[vFanPosL[x]'(by omega) - 1].vertex = x) := by
    intro fid F hm hxF
    rw [VizingFan.vertices, List.mem_cons] at hxF
    rcases hxF with rfl | hxL
    · have h0 := hc1 fid F hm rfl
      exact ⟨⟨fun _ => rfl, fun _ => h0⟩, fun h => by omega⟩
    · rw [VizingFan.leafVertices, List.mem_map] at hxL
      obtain ⟨l, hl, rfl⟩ := hxL
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
      have hq1 := hc2 fid F hm q hq rfl
      have hne : F.leaves[q].vertex ≠ F.center := by
        have hnd := (hI.fans_valid F (hI.fan_mem_F fid F hm)).2.1
        rw [VizingFan.vertices, List.nodup_cons] at hnd
        intro heq; apply hnd.1
        rw [← heq, VizingFan.leafVertices]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩
      refine ⟨⟨fun h => by omega, fun h => absurd h hne⟩, fun _ => ?_⟩
      refine ⟨by omega, ?_⟩
      have hidx : vFanPosL[F.leaves[q].vertex]'(by omega) - 1 = q := by omega
      simp only [hidx]
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-- Read field `off < 12` from `fanRec[12 * fid + off]`. -/
wram_def fanPoolReadField (fpH, fid, off) {
  rec := mem[fpH + 6]
  r := mem[rec + 12 * fid + off]
  return r
}

/-- Specification of `fanPoolReadField`. -/
def fanPoolReadFieldSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (fid : ℕ) (off : ℕ),
    ⌜args = [fpH, fid, off] ∧ fid < cfg.m ∧ off < 12⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (fid : ℕ) (off : ℕ),
    ⌜args = [fpH, fid, off] ∧
      (∀ F, fanMap fid = some F →
        (off = 0 → r = 1) ∧
        (off = 1 → r = F.center) ∧
        (off = 2 → r = F.prime) ∧
        (off = 3 → r = F.leaves.length) ∧
        (off = 5 → r = match F.leaves with | [] => 0 | l :: _ => l.vertex) ∧
        (off = 6 → r = match F.leaves with | [] => 0 | l :: _ => l.edge) ∧
        (off = 7 → r = F.lastColor) ∧
        (off = 8 → r = (pref F).length) ∧
        (off = 9 → r = pathEnd G F.center (pref F)) ∧
        (off = 10 → r = match (pref F).head? with | none => 0 | some e => e + 1) ∧
        (off = 11 → r = match (pref F).getLast? with | none => 0 | some e => e + 1))⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanPoolReadField_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanPoolReadField) :
    MeetsPriv w p f ((fanPoolReadFieldSpec w).withCost fun _ _ => 45) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with hfid hoff
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hrec_len := hI.fanRecL_len
  have h12_lt : 12 * fid + off < 2 ^ w := by have := hW.rec_lt; omega
  sep_step; dsimp [FanPoolCfg.header] at hrec; subst hrec
  sep_step
  have hval : ∀ F, fanMap fid = some F →
      (off = 0 → fanRecL[12 * fid + off]'(by omega) = 1) ∧
      (off = 1 → fanRecL[12 * fid + off]'(by omega) = F.center) ∧
      (off = 2 → fanRecL[12 * fid + off]'(by omega) = F.prime) ∧
      (off = 3 → fanRecL[12 * fid + off]'(by omega) = F.leaves.length) ∧
      (off = 5 → fanRecL[12 * fid + off]'(by omega) = match F.leaves with | [] => 0 | l :: _ => l.vertex) ∧
      (off = 6 → fanRecL[12 * fid + off]'(by omega) = match F.leaves with | [] => 0 | l :: _ => l.edge) ∧
      (off = 7 → fanRecL[12 * fid + off]'(by omega) = F.lastColor) ∧
      (off = 8 → fanRecL[12 * fid + off]'(by omega) = (pref F).length) ∧
      (off = 9 → fanRecL[12 * fid + off]'(by omega) = pathEnd G F.center (pref F)) ∧
      (off = 10 → fanRecL[12 * fid + off]'(by omega) = match (pref F).head? with | none => 0 | some e => e + 1) ∧
      (off = 11 → fanRecL[12 * fid + off]'(by omega) = match (pref F).getLast? with | none => 0 | some e => e + 1) := by
    intro F hF
    have hq := hI.fanRecL_eq fid hfid off hoff
    rw [List.getD_eq_getElem fanRecL 0 (by omega), hF] at hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; exact hq)
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-- Return `|ℱ|` in `O(1)` time. -/
wram_def fanPoolSize (fIdxSize : ℕ) (fpH) {
  af := mem[fpH + 10]
  r := fIdxSize(af)
  return r
}

def fanPoolSizeSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ),
    ⌜args = [fpH]⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ),
    ⌜args = [fpH] ∧ r = ℱ.card⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanPoolSize_meetsPriv {w : ℕ} {p : Program} {f fIdxSize : ℕ}
    (hp : p.procs[f]? = some (fanPoolSize fIdxSize))
    (hIdxSize : MeetsPriv w p fIdxSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPriv w p f ((fanPoolSizeSpec w).withCost fun _ _ => 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxSize' := hIdxSize isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hcard := hI.card_liveFanIds_eq
  sep_step; dsimp [FanPoolCfg.header] at haf; subst haf
  sep_step from (cfg.m, liveFanIds cfg.m fanMap)
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-- Return `1` iff slot `fid` is live in `FanPool`, else `0` (`O(1)`). -/
wram_def fanPoolIsLive (fIdxMem : ℕ) (fpH, fid) {
  af := mem[fpH + 10]
  r := fIdxMem(af, fid)
  return r
}

def fanPoolIsLiveSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (fid : ℕ),
    ⌜args = [fpH, fid] ∧ fid < cfg.m⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (fid : ℕ),
    ⌜args = [fpH, fid] ∧ (r = 1 ↔ (fanMap fid).isSome) ∧ (r = 0 ↔ fanMap fid = none) ∧
      (r = 0 ∨ r = 1)⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanPoolIsLive_meetsPriv {w : ℕ} {p : Program} {f fIdxMem : ℕ}
    (hp : p.procs[f]? = some (fanPoolIsLive fIdxMem))
    (hIdxMem : MeetsPriv w p fIdxMem (idxSetMemSpec.withCost fun _ _ => 30)) :
    MeetsPriv w p f ((fanPoolIsLiveSpec w).withCost fun _ _ => 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxMem' := hIdxMem isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with hfid
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  sep_step; dsimp [FanPoolCfg.header] at haf; subst haf
  sep_step from (cfg.m, liveFanIds cfg.m fanMap) with hr_eq
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step
  · rw [hr_eq]; simp [liveFanIds, hfid]; cases fanMap fid <;> simp
  · rw [hr_eq]; simp [liveFanIds, hfid]
  · rw [hr_eq]; split_ifs <;> simp

/-- Copy all live fan slot IDs into `dst[0 .. k - 1]` and return `k = |ℱ|`. -/
wram_def fanPoolCopyIds (fIdxCopy : ℕ) (fpH, dst) {
  af := mem[fpH + 10]
  r := fIdxCopy(af, dst)
  return r
}

def fanPoolCopyIdsSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, ys) args => ⨆ (fpH : ℕ) (dst : ℕ),
    ⌜args = [fpH, dst] ∧ ℱ.card ≤ ys.length⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb * Assn.list dst ys
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, ys) args r => ⨆ (fpH : ℕ) (dst : ℕ) (ls : List ℕ),
    ⌜args = [fpH, dst] ∧ r = ls.length ∧ ls.length = ℱ.card ∧ ls.Nodup ∧
      ls.toFinset = liveFanIds cfg.m fanMap⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb * Assn.list dst (ls ++ ys.drop ls.length)

theorem fanPoolCopyIds_meetsPriv {w : ℕ} {p : Program} {f fIdxCopy : ℕ}
    (hp : p.procs[f]? = some (fanPoolCopyIds fIdxCopy))
    (hIdxCopy : MeetsPriv w p fIdxCopy (idxSetCopySpec.withCost fun x _ => 30 * x.2.1.card + 25)) :
    MeetsPriv w p f ((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxCopy' := hIdxCopy isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, ys⟩ with hys
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hcard := hI.card_liveFanIds_eq
  have hys_split : Assn.list dst ys =
      Assn.list dst (ys.take ℱ.card) * Assn.list (dst + ℱ.card) (ys.drop ℱ.card) := by
    have hlen : (ys.take ℱ.card).length = ℱ.card := by simp; omega
    conv_lhs => rw [← List.take_append_drop ℱ.card ys]
    rw [Assn.list_append, hlen]
  have hys_take_len : (ys.take ℱ.card).length = (liveFanIds cfg.m fanMap).card := by
    rw [List.length_take, hcard, Nat.min_eq_left hys]
  sep_apply hys_split
  sep_step; dsimp [FanPoolCfg.header] at haf; subst haf
  sep_step from (cfg.m, liveFanIds cfg.m fanMap, ys.take ℱ.card) with hnd hfin
  sep_apply fanPoolDS_intro hI hW hfB hlB
  have hl_len : l.length = ℱ.card := by
    rw [← List.toFinset_card_of_nodup hnd, hfin, hcard]
  have hrejoin : Assn.list dst l * Assn.list (dst + ℱ.card) (ys.drop ℱ.card) =
      Assn.list dst (l ++ ys.drop l.length) := by
    rw [hl_len, Assn.list_append, hl_len]
  sep_apply hrejoin
  sep_step

/-- Read `edgeFan[e]` (`0` if `e ∉ S`, else `fid + 1`). -/
wram_def fanEdgeFan (fpH, e) {
  arr := mem[fpH + 13]
  r := mem[arr + e]
  return r
}

def fanEdgeFanSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (e : ℕ),
    ⌜args = [fpH, e] ∧ e < cfg.m⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (e : ℕ),
    ⌜args = [fpH, e] ∧
      (r = 0 ↔ e ∉ S) ∧
      (0 < r → ∃ F, fanMap (r - 1) = some F ∧ F ∈ ℱ ∧ e ∈ pref F ∧ r - 1 < cfg.m)⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanEdgeFan_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanEdgeFan) :
    MeetsPriv w p f ((fanEdgeFanSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with he
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hef_len := hI.edgeFanL_len
  sep_step; dsimp [FanPoolCfg.header] at harr; subst harr
  sep_step
  have hspec :
      (edgeFanL[e]'(by omega) = 0 ↔ e ∉ S) ∧
      (0 < edgeFanL[e]'(by omega) →
        ∃ F, fanMap (edgeFanL[e]'(by omega) - 1) = some F ∧ F ∈ ℱ ∧ e ∈ pref F ∧
          edgeFanL[e]'(by omega) - 1 < cfg.m) := by
    have hget : edgeFanL[e]'(by omega) = edgeFanL.getD e 0 :=
      (List.getD_eq_getElem edgeFanL 0 (by omega)).symm
    rw [hget]
    by_cases heS : e ∈ S
    · rw [hI.S_eq, Finset.mem_biUnion] at heS
      obtain ⟨F, hF, hePF⟩ := heS
      have hePF' : e ∈ pref F := List.mem_toFinset.mp hePF
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hePF'
      obtain ⟨fid, hfid_fr, hfid_m⟩ := hI.F_mem_fan F hF
      have hfid_lt : fid < cfg.m := lt_of_lt_of_le hfid_fr hI.fanFresh_le
      have hval := (hI.edge_live fid hfid_lt F hfid_m k hk).1
      rw [hke] at hval
      rw [hval]
      refine ⟨⟨by omega, fun hnot => absurd (by rw [hI.S_eq, Finset.mem_biUnion]; exact ⟨F, hF, hePF⟩) hnot⟩,
        fun _ => ⟨F, by simpa using hfid_m, hF, hePF', by omega⟩⟩
    · have h0 := (hI.edge_zero e he heS).1
      rw [h0]
      exact ⟨⟨fun _ => heS, fun _ => rfl⟩, fun h => by omega⟩
  have hs1 := hspec.1
  have hs2 := hspec.2
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-- Read `edgeFromV[e]` (start vertex `x` of `e` along `P_F` when `e ∈ S`). -/
wram_def fanEdgeFromV (fpH, e) {
  arr := mem[fpH + 14]
  r := mem[arr + e]
  return r
}

def fanEdgeFromVSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (e : ℕ),
    ⌜args = [fpH, e] ∧ e < cfg.m⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (e : ℕ),
    ⌜args = [fpH, e] ∧
      (∀ fid F, fanMap fid = some F → ∀ (k : ℕ) (hk : k < (pref F).length),
        (pref F)[k] = e → r = (walkVerticesFrom G F.center (pref F)).getD k 0)⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanEdgeFromV_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanEdgeFromV) :
    MeetsPriv w p f ((fanEdgeFromVSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with he
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hefr_len := hI.edgeFromVL_len
  sep_step; dsimp [FanPoolCfg.header] at harr; subst harr
  sep_step
  have hspec : ∀ fid F, fanMap fid = some F → ∀ (k : ℕ) (hk : k < (pref F).length),
      (pref F)[k] = e → edgeFromVL[e]'(by omega) = (walkVerticesFrom G F.center (pref F)).getD k 0 := by
    intro fid F hm k hk hke
    have hfid_lt : fid < cfg.m := by
      by_contra hge
      have : fanFresh ≤ fid := by have := hI.fanFresh_le; omega
      rw [hI.fan_ge_fresh fid this] at hm; cases hm
    have hval := (hI.edge_live fid hfid_lt F hm k hk).2.1
    rw [hke, List.getD_eq_getElem edgeFromVL 0 (by omega)] at hval
    exact hval
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-- Read `edgePrevE[e]` (`(pref F)[k - 1] + 1` when `e = (pref F)[k]` with `k > 0`, else `0`). -/
wram_def fanEdgePrevE (fpH, e) {
  arr := mem[fpH + 15]
  r := mem[arr + e]
  return r
}

def fanEdgePrevESpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args => ⨆ (fpH : ℕ) (e : ℕ),
    ⌜args = [fpH, e] ∧ e < cfg.m⌝ * fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args r => ⨆ (fpH : ℕ) (e : ℕ),
    ⌜args = [fpH, e] ∧
      (∀ fid F, fanMap fid = some F → ∀ (k : ℕ) (hk : k < (pref F).length),
        (pref F)[k] = e →
        r = if hk0 : 0 < k then (pref F)[k - 1]'(by omega) + 1 else 0)⌝ *
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanEdgePrevE_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanEdgePrevE) :
    MeetsPriv w p f ((fanEdgePrevESpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩ with he
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hep_len := hI.edgePrevEL_len
  sep_step; dsimp [FanPoolCfg.header] at harr; subst harr
  sep_step
  have hspec : ∀ fid F, fanMap fid = some F → ∀ (k : ℕ) (hk : k < (pref F).length),
      (pref F)[k] = e →
      edgePrevEL[e]'(by omega) = if hk0 : 0 < k then (pref F)[k - 1]'(by omega) + 1 else 0 := by
    intro fid F hm k hk hke
    have hfid_lt : fid < cfg.m := by
      by_contra hge
      have : fanFresh ≤ fid := by have := hI.fanFresh_le; omega
      rw [hI.fan_ge_fresh fid this] at hm; cases hm
    have hval := (hI.edge_live fid hfid_lt F hm k hk).2.2.1
    rw [hke, List.getD_eq_getElem edgePrevEL 0 (by omega)] at hval
    exact hval
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

end Vizing.Sec7Prog
