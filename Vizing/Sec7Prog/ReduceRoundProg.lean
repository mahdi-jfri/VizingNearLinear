module

public import Vizing.Sec7Prog.ActTrivProg

/-!
# Round Loop (`reduceRoundStepProg`, `reduceRoundProg`) of `Reduce-U-Edges` (`Vizing/Sec7Prog/ReduceRoundProg.lean`)

Implements and verifies one full round of `Reduce-U-Edges` (Section 7.2) using amortized potential
credits `$ (roundFanPot degBound L_hi * st.ℱ.card)`:

* `reduceRoundStepProg` (`OMeets`, `820` overhead + amortized potential): checks `fanPoolIsLive(fpH, fid)`;
  if alive (`1`), calls `updatePathProg` (Algorithm 5) and advances `RoundInv` from `F_t :: rest` to
  `rest`; if already removed (`0`), skips in `O(1)`.
* `reduceRoundProg` (`OMeets`, `1050 * st.ℱ.card + 150` overhead + amortized potential): snapshots
  all live fan IDs into `snapBuf`, calls `reduceRoundStepProg` for each ID, zeroes `snapBuf`, and
  re-establishes `ReduceInv`, `Invariant7_6`, `st'.L = st.L + 1`, and `ReduceDelta`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### Amortized per-removed-fan potential unit -/

/-- Amortized per-removed-fan potential unit for `reduceRoundStepProg` and `reduceRoundProg`. -/
def roundFanPot (degBound L_hi : ℕ) : ℕ :=
  11000 * degBound + 10600 * L_hi + 24000

/-- Construct a `ReduceState` with fixed `L` and trivial `removedAt` (unused by `ReduceInv`,
`RoundInv`, and `ReduceDelta`). -/
def mkRoundState (L : ℕ) (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (ℱ : Finset (VizingFan ℕ ℕ)) (pref : VizingFan ℕ ℕ → List ℕ) (S : Finset ℕ) :
    ReduceState ℕ ℕ :=
  ⟨χ, U, ℱ, L, pref, S, fun _ => none⟩

/-! ### `reduceRoundStepProg`: one fan-ID step inside a round -/

/-- Process one snapshotted fan ID `fid`: if still live (`fanPoolIsLive == 1`), run `updatePathProg`
and return `1`; otherwise skip and return `0`. -/
wram_def reduceRoundStepProg (fIsLive fUpdatePath : ℕ)
    (cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf) {
  alive := fIsLive(fpH, fid)
  if alive == 1 {
    d := fUpdatePath(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
    return 0
  } else {
    return 0
  }
}

structure RoundStepCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  L_hi : ℕ
  L_cur : ℕ
  st0 : ReduceState ℕ ℕ
  fanMap0 : ℕ → Option (VizingFan ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F_t : VizingFan ℕ ℕ
  rest : List (VizingFan ℕ ℕ)
  cap : ℕ

structure RoundStepPre (x : RoundStepCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  L_le : x.L_cur ≤ x.L_hi
  fid_lt : x.fid < x.fpCfg.m
  fm0_t : x.fanMap0 x.fid = some x.F_t
  fm0_inj : ∀ fid₁ fid₂ F, x.fanMap0 fid₁ = some F → x.fanMap0 fid₂ = some F → fid₁ = fid₂
  F_t_not_rest : x.F_t ∉ x.rest
  inv : ReduceInv x.G x.cCfg.κ x.α (mkRoundState x.L_cur x.χ x.U x.ℱ x.pref x.S)
  rnd : RoundInv (mkRoundState x.L_cur x.χ x.U x.ℱ x.pref x.S) (x.F_t :: x.rest)
  fans_sub : x.ℱ ⊆ x.st0.ℱ
  delta : ReduceDelta x.G x.α x.st0 (mkRoundState x.L_cur x.χ x.U x.ℱ x.pref x.S)
  fm_mono : ∀ j F, x.fanMap j = some F → x.fanMap0 j = some F

/-- Shared state invariant for `reduceRoundStepProg` and `reduceRoundProg`'s `sep_for` loop. -/
structure RoundStateInv (G : EdgeGraph ℕ ℕ) (κ α L : ℕ) (st0 : ReduceState ℕ ℕ)
    (fanMap0 : ℕ → Option (VizingFan ℕ ℕ)) (rest : List (VizingFan ℕ ℕ))
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ)) (ℱ : Finset (VizingFan ℕ ℕ))
    (pref : VizingFan ℕ ℕ → List ℕ) (S : Finset ℕ)
    (fanMap : ℕ → Option (VizingFan ℕ ℕ)) : Prop where
  inv : ReduceInv G κ α (mkRoundState L χ U ℱ pref S)
  rnd : RoundInv (mkRoundState L χ U ℱ pref S) rest
  fans_sub : ℱ ⊆ st0.ℱ
  delta : ReduceDelta G α st0 (mkRoundState L χ U ℱ pref S)
  fm_mono : ∀ j F, fanMap j = some F → fanMap0 j = some F

def reduceRoundStepSpec (w : ℕ) : OSpec DictState RoundStepCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ RoundStepPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2 *
      ($ ((roundFanPot x.degBound x.L_hi * x.ℱ.card : ℕ) : ℤ))
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (ℱ' : Finset (VizingFan ℕ ℕ))
      (pref' : VizingFan ℕ ℕ → List ℕ) (S' : Finset ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (fanMap' : ℕ → Option (VizingFan ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧
        r = 0 ∧ RoundStateInv x.G x.cCfg.κ x.α x.L_cur x.st0 x.fanMap0 x.rest
          χ' U' ℱ' pref' S' fanMap'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G ℱ' fanMap' pref' S' x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2 *
      ($ ((roundFanPot x.degBound x.L_hi * ℱ'.card : ℕ) : ℤ))

theorem reduceRoundStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fIsLive fUpdatePath : ℕ}
    (hw : 1 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (reduceRoundStepProg fIsLive fUpdatePath))
    (isPriv : ℕ → Bool)
    (hIsLive : OMeets (rdictOracle w dp isPriv) w p fIsLive
      (((fanPoolIsLiveSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hUpd : OMeets (rdictOracle w dp isPriv) w p fUpdatePath
      ((updatePathSpec w).withCost fun x _ =>
        if x.F ∈ (updatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 700
        else 11000 * x.degBound + 10600 * x.st.L + 24500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((reduceRoundStepSpec w).withCost fun _ _ => 820) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfm_mem : ∀ fid F, x.fanMap fid = some F → F ∈ x.ℱ ∧ fid < x.fpCfg.m := by assumption
  have hfm_surj : ∀ F ∈ x.ℱ, ∃ fid < x.fpCfg.m, x.fanMap fid = some F := by assumption
  set stC : ReduceState ℕ ℕ := mkRoundState x.L_cur x.χ x.U x.ℱ x.pref x.S
  have hfid_lt : x.fid < x.fpCfg.m := hPre.fid_lt
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hal1 hal0 _
  sep_step
  · -- `alive == 1`: `x.fanMap x.fid = some x.F_t`, call `fUpdatePath`
    obtain ⟨F_cur, hfmC_some⟩ := Option.isSome_iff_exists.mp (hal1.mp (by wr_omega))
    have hFcur_eq : F_cur = x.F_t := Option.some.inj ((hPre.fm_mono _ _ hfmC_some).symm.trans hPre.fm0_t)
    subst hFcur_eq
    have hFt_memC : x.F_t ∈ stC.ℱ := (hfm_mem _ _ hfmC_some).1
    have hPF_len : (stC.pref x.F_t).length = stC.L - 1 :=
      hPre.rnd.2.1 x.F_t hFt_memC List.mem_cons_self
    have hPF_min : ∀ F' ∈ stC.ℱ, (stC.pref x.F_t).length ≤ (stC.pref F').length := by
      intro F' hF'
      by_cases hm : F' ∈ x.F_t :: x.rest
      · have h1 := hPre.rnd.2.1 F' hF' hm; dsimp only [stC] at hPF_len ⊢; omega
      · have h1 := hPre.rnd.2.2 F' hF' hm; dsimp only [stC] at hPF_len ⊢; omega
    let updCtx : UpdatePathCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, stC, x.idMap, x.fanMap, x.fb, x.lb,
       x.fid, x.F_t, x.cap⟩
    have hupdPre : UpdatePathPre updCtx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.simp, hPre.ends_lt, hPre.deg_le, hPre.cap_ge,
       hPre.inv, hfid_lt, hfmC_some, hFt_memC, hPre.rnd.1, hPF_len, hPF_min⟩
    have hstep := updatePath_spec hPre.simp hPre.inv hFt_memC hPre.rnd.1 hPF_len hPF_min
    have hdelta1 := updatePath_delta hPre.simp hPre.inv hFt_memC hPre.rnd.1 hPF_len hPF_min
    set st₁ := (updatePath x.G x.cCfg.κ stC x.F_t).1
    have hrnd₁ : RoundInv st₁ x.rest := by
      refine ⟨by rw [hstep.L_eq]; exact hPre.rnd.1, ?_, ?_⟩
      · intro F' hF' htl
        have hne : F' ≠ x.F_t := fun h => hPre.F_t_not_rest (h ▸ htl)
        rw [hstep.pref_other F' hF' hne, hstep.L_eq]
        exact hPre.rnd.2.1 F' (hstep.fans_sub hF') (List.mem_cons_of_mem x.F_t htl)
      · intro F' hF' hnot_tl
        by_cases h1 : F' = x.F_t
        · subst h1
          rcases hstep.keep_or_remove with hkeep | hrem
          · rw [hkeep.2.2.2.2.2.1, hstep.L_eq, hPF_len]; have := hPre.rnd.1; dsimp only [stC] at *; omega
          · exact absurd hF' hrem.1
        · rw [hstep.pref_other F' hF' h1, hstep.L_eq]
          exact hPre.rnd.2.2 F' (hstep.fans_sub hF') (fun hm =>
            (List.mem_cons.mp hm).elim h1 hnot_tl)
    sep_step from updCtx with hpref'_eq hfm'_mono
    dsimp only [updCtx] at *
    have hL1_eq : st₁.L = x.L_cur := hstep.L_eq
    have hinv1' := reduceInv_congr_pref hstep.inv' hpref'_eq
    have hrnd1' := roundInv_congr_pref hrnd₁ hpref'_eq
    have hdel1' := hPre.delta.trans (reduceDelta_congr_pref (pref' := pref') hdelta1)
    have hpost : RoundStateInv x.G x.cCfg.κ x.α x.L_cur x.st0 x.fanMap0 x.rest
        st₁.χ st₁.U st₁.ℱ pref' st₁.S fanMap' :=
      ⟨⟨hinv1'.isPartial,
        ⟨hinv1'.inv75.pref_is_prefix, hinv1'.inv75.pref_edge_disjoint, hinv1'.inv75.S_eq_union,
         hinv1'.inv75.isSeparable, hinv1'.inv75.card_eq, hinv1'.inv75.uAvoiding,
         hinv1'.inv75.vertexDisjoint⟩,
        hinv1'.matchesUEdges, hinv1'.nonTrivial, hinv1'.centers_disjoint_prefs,
        fun F hF => by dsimp only [mkRoundState]; rw [← hL1_eq]; exact hinv1'.pref_le_L F hF⟩,
       ⟨by dsimp only [mkRoundState]; rw [← hL1_eq]; exact hrnd1'.1,
        fun F hF h => by dsimp only [mkRoundState]; rw [← hL1_eq]; exact hrnd1'.2.1 F hF h,
        fun F hF h => by dsimp only [mkRoundState]; rw [← hL1_eq]; exact hrnd1'.2.2 F hF h⟩,
       Finset.Subset.trans hstep.fans_sub hPre.fans_sub,
       ⟨hdel1'.uEdges_sub, hdel1'.uncolored_le, hdel1'.potential_le, hdel1'.colorCount_le,
        hdel1'.alpha_plus_fans_le, hdel1'.uncolored_sub_le_fans_sub⟩,
       fun j F h => hPre.fm_mono j F (hfm'_mono j F h)⟩
    have hcred_ok :
        ((if x.F_t ∈ st₁.ℱ then 700 else 11000 * x.degBound + 10600 * x.L_cur + 24500 : ℕ) : ℤ) +
          ((roundFanPot x.degBound x.L_hi * st₁.ℱ.card : ℕ) : ℤ) ≤
          ((roundFanPot x.degBound x.L_hi * x.ℱ.card : ℕ) : ℤ) + 700 := by
      rcases hstep.keep_or_remove with hkeep | hrem
      · have hk1 : x.F_t ∈ st₁.ℱ := hkeep.1
        have hk2 : st₁.ℱ = x.ℱ := hkeep.2.1
        simp only [hk1, ↓reduceIte]; rw [hk2]; omega
      · have hr1 : x.F_t ∉ st₁.ℱ := hrem.1
        simp only [hr1, ↓reduceIte]
        have hcard_lt : st₁.ℱ.card + 1 ≤ x.ℱ.card := by
          have h1 := Finset.card_le_card hrem.2.1
          have h2 := Finset.card_erase_add_one hFt_memC
          dsimp only [stC, mkRoundState] at h1 h2; omega
        have hB_ge : 11000 * x.degBound + 10600 * x.L_cur + 23800 ≤ roundFanPot x.degBound x.L_hi := by
          have := hPre.L_le; unfold roundFanPot; omega
        have hmul : roundFanPot x.degBound x.L_hi + roundFanPot x.degBound x.L_hi * st₁.ℱ.card ≤
            roundFanPot x.degBound x.L_hi * x.ℱ.card := by
          calc roundFanPot x.degBound x.L_hi + roundFanPot x.degBound x.L_hi * st₁.ℱ.card
              = roundFanPot x.degBound x.L_hi * (st₁.ℱ.card + 1) := by ring
            _ ≤ roundFanPot x.degBound x.L_hi * x.ℱ.card := Nat.mul_le_mul_left _ hcard_lt
        have hnat : (11000 * x.degBound + 10600 * x.L_cur + 24500) +
            roundFanPot x.degBound x.L_hi * st₁.ℱ.card ≤
            roundFanPot x.degBound x.L_hi * x.ℱ.card + 700 := by omega
        exact_mod_cast hnat
    sep_step
    dsimp only [stC, mkRoundState, st₁] at hcred_ok ⊢
    omega
  · -- `alive == 0`: `x.fanMap x.fid = none`, so `x.F_t ∉ x.ℱ` -> skip!
    have hfmC_none : x.fanMap x.fid = none := hal0.mp (by wr_omega)
    have hFt_not_memC : x.F_t ∉ x.ℱ := by
      intro hm
      obtain ⟨fid', _, hmap'⟩ := hfm_surj x.F_t hm
      have h0' := hPre.fm_mono fid' x.F_t hmap'
      have heq_id := hPre.fm0_inj fid' x.fid x.F_t h0' hPre.fm0_t
      rw [heq_id, hfmC_none] at hmap'; cases hmap'
    have hrnd_next : RoundInv stC x.rest :=
      ⟨hPre.rnd.1,
       fun F' hF' htl => hPre.rnd.2.1 F' hF' (List.mem_cons_of_mem x.F_t htl),
       fun F' hF' hnot => hPre.rnd.2.2 F' hF' (fun hm =>
         (List.mem_cons.mp hm).elim (fun h => hFt_not_memC (h ▸ hF')) hnot)⟩
    have hpost : RoundStateInv x.G x.cCfg.κ x.α x.L_cur x.st0 x.fanMap0 x.rest
        x.χ x.U x.ℱ x.pref x.S x.fanMap :=
      ⟨hPre.inv, hrnd_next, hPre.fans_sub, hPre.delta, hPre.fm_mono⟩
    sep_step

/-! ### `reduceRoundProg`: one full round of `Reduce-U-Edges` -/

/-- One round of `Reduce-U-Edges`: snapshot all live fan IDs into `snapBuf`, call
`reduceRoundStepProg` on each ID, and zero `snapBuf`. -/
wram_def reduceRoundProg (fCopyIds fRoundStep fZeroBuf1 : ℕ)
    (cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf) {
  cnt := fCopyIds(fpH, snapBuf)
  for t in 0 .. cnt {
    fid := mem[snapBuf + t]
    d := fRoundStep(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  return 0
}

structure ReduceRoundCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  L_hi : ℕ
  st : ReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  cap : ℕ

structure ReduceRoundPre (x : ReduceRoundCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : ReduceInv x.G x.cCfg.κ x.α x.st
  inv76 : Invariant7_6 x.st
  L_lt : x.st.L + 1 ≤ x.L_hi

structure ReduceRoundPost (x : ReduceRoundCtx) (st' : ReduceState ℕ ℕ) : Prop where
  inv : ReduceInv x.G x.cCfg.κ x.α st'
  inv76 : Invariant7_6 st'
  L_eq : st'.L = x.st.L + 1
  fans_sub : st'.ℱ ⊆ x.st.ℱ
  delta : ReduceDelta x.G x.α x.st st'

/-- Specification of `reduceRoundProg`: carries amortized potential credits
`$ (roundFanPot degBound L_hi * st.ℱ.card)` in `pre` and
`$ (roundFanPot degBound L_hi * st'.ℱ.card)` in `post`, charging `1050 * st.ℱ.card + 150`
per round from the caller's budget. -/
def reduceRoundSpec (w : ℕ) : OSpec DictState ReduceRoundCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf] ∧ ReduceRoundPre x⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.st.ℱ x.fanMap x.st.pref x.st.S x.fb x.lb *
      Assn.free snapBuf x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2 *
      ($ ((roundFanPot x.degBound x.L_hi * x.st.ℱ.card : ℕ) : ℤ))
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (st' : ReduceState ℕ ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (fanMap' : ℕ → Option (VizingFan ℕ ℕ)),
      ⌜args = [cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf] ∧ r = 0 ∧
        ReduceRoundPost x st'⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G st'.ℱ fanMap' st'.pref st'.S x.fb x.lb *
      Assn.free snapBuf x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2 *
      ($ ((roundFanPot x.degBound x.L_hi * st'.ℱ.card : ℕ) : ℤ))

theorem reduceRoundProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fRoundStep fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (reduceRoundProg fCopyIds fRoundStep fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hStep : OMeets (rdictOracle w dp isPriv) w p fRoundStep
      ((reduceRoundStepSpec w).withCost fun _ _ => 820))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((reduceRoundSpec w).withCost fun x _ => 1050 * x.st.ℱ.card + 150) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfm_mem : ∀ fid F, x.fanMap fid = some F → F ∈ x.st.ℱ ∧ fid < x.fpCfg.m := by assumption
  have hfm_surj : ∀ F ∈ x.st.ℱ, ∃ fid < x.fpCfg.m, x.fanMap fid = some F := by assumption
  have hfm_inj : ∀ fid₁ fid₂ F, x.fanMap fid₁ = some F → x.fanMap fid₂ = some F → fid₁ = fid₂ := by
    assumption
  have hlive_card : (liveFanIds x.fpCfg.m x.fanMap).card = x.st.ℱ.card := by assumption
  have hℱ_le_m : x.st.ℱ.card ≤ x.cCfg.m := by
    have h1 : (liveFanIds x.fpCfg.m x.fanMap).card ≤ (Finset.range x.fpCfg.m).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [hlive_card, Finset.card_range, hPre.m_eq] at h1; exact h1
  have hrep_eq : Assn.free snapBuf x.cCfg.m = Assn.list snapBuf (List.replicate x.cCfg.m 0) := rfl
  sep_apply hrep_eq
  have hle_rep : x.st.ℱ.card ≤ (List.replicate x.cCfg.m 0).length := by simp [hℱ_le_m]
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb,
      List.replicate x.cCfg.m 0) with hls_len hls_nd hls_fin
  rw [hls_len]
  set snapL := ls ++ (List.replicate x.cCfg.m 0).drop x.st.ℱ.card with hsnapL_def
  have hsnap_len : snapL.length = x.cCfg.m := by simp [hsnapL_def, hls_len]; omega
  have hsnap_z : ∀ j, x.st.ℱ.card ≤ j → j < snapL.length → snapL.getD j 0 = 0 := by
    intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]
    simp only [hsnapL_def, List.getElem_append_right (by omega : ls.length ≤ j),
      List.getElem_drop, List.getElem_replicate]
  obtain ⟨hfans_len, hfans_nd, hfans_fin, hfans_at⟩ :=
    liveIds_to_fans hfm_mem hfm_surj hfm_inj hls_nd hls_fin
  set fansL := ls.map (fun fid => (x.fanMap fid).getD ⟨0, 0, []⟩) with hfansL_def
  have hinit : RoundStateInv x.G x.cCfg.κ x.α (x.st.L + 1) x.st x.fanMap (fansL.drop 0)
      x.st.χ x.st.U x.st.ℱ x.st.pref x.st.S x.fanMap := by
    have h0 := ReduceDelta.refl x.G x.α x.st
    exact ⟨⟨hPre.inv.isPartial,
        ⟨hPre.inv.inv75.pref_is_prefix, hPre.inv.inv75.pref_edge_disjoint, hPre.inv.inv75.S_eq_union,
         hPre.inv.inv75.isSeparable, hPre.inv.inv75.card_eq, hPre.inv.inv75.uAvoiding,
         hPre.inv.inv75.vertexDisjoint⟩,
        hPre.inv.matchesUEdges, hPre.inv.nonTrivial, hPre.inv.centers_disjoint_prefs,
        fun F hF => by dsimp only [mkRoundState]; have := hPre.inv.pref_le_L F hF; omega⟩,
      ⟨by dsimp only [mkRoundState]; omega,
       fun F hF _ => by dsimp only [mkRoundState]; rw [hPre.inv76 F hF]; omega,
       fun F hF hnot => absurd (List.mem_toFinset.mp (hfans_fin.symm ▸ hF)) (by simpa using hnot)⟩,
      Finset.Subset.refl _,
      ⟨h0.uEdges_sub, h0.uncolored_le, h0.potential_le, h0.colorCount_le,
       h0.alpha_plus_fans_le, h0.uncolored_sub_le_fans_sub⟩,
      fun _ _ h => h⟩
  sep_for (fun t (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × Finset (VizingFan ℕ ℕ) ×
      (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × (ℕ → Option (UComponent ℕ ℕ)) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × DictState × ℕ) =>
    ⟨[cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf, x.st.ℱ.card, t,
        st.2.2.2.2.2.2.2.2, 0, 0],
      st.2.2.2.2.2.2.2.1,
      RoundStateInv x.G x.cCfg.κ x.α (x.st.L + 1) x.st x.fanMap (fansL.drop t)
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2.1,
      (860 : ℤ) * (x.st.ℱ.card - t) + 25 * x.st.ℱ.card + 50,
      [coloringDS w cH x.cCfg x.G st.1 st.2.2.2.2.2.2.2.1,
       uCompDS w uH x.cCfg x.uCfg x.G st.1 st.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1,
       fanPoolDS w fpH x.fpCfg x.G st.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.1 st.2.2.2.2.1 x.fb x.lb,
       Assn.list snapBuf snapL,
       Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free cBuf x.cap,
       Assn.free outBuf 2,
       $ ((roundFanPot x.degBound x.L_hi * st.2.2.1.card : ℕ) : ℤ)]⟩)
    with ⟨χC, UC, ℱC, prefC, SC, idMapC, fanMapC, dsC, fidTmp⟩
  · -- Loop body: `t < x.st.ℱ.card`
    have hinvC : RoundStateInv x.G x.cCfg.κ x.α (x.st.L + 1) x.st x.fanMap (fansL.drop t)
        χC UC ℱC prefC SC fanMapC := by assumption
    have ht_ls : t < ls.length := by omega
    have hfid_snap : snapL[t]'(by omega) = ls[t]'ht_ls := by
      simp [hsnapL_def, List.getElem_append_left ht_ls]
    have ⟨hfid_lt, hfm0_t, _⟩ := hfans_at t ht_ls
    set F_t := fansL[t]'(by omega)
    have hdrop : fansL.drop t = F_t :: fansL.drop (t + 1) := List.drop_eq_getElem_cons (by omega)
    have hnd_drop : (F_t :: fansL.drop (t + 1)).Nodup := by
      rw [← hdrop]; exact hfans_nd.sublist (List.drop_sublist t fansL)
    have hFt_not_tail : F_t ∉ fansL.drop (t + 1) := (List.nodup_cons.mp hnd_drop).1
    sep_step; rw [hfid_snap]
    let stepCtx : RoundStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, x.L_hi, x.st.L + 1, x.st, x.fanMap,
       χC, UC, ℱC, prefC, SC, idMapC, fanMapC, x.fb, x.lb, ls[t]'ht_ls, F_t,
       fansL.drop (t + 1), x.cap⟩
    have hstepPre : RoundStepPre stepCtx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.simp, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hPre.L_lt,
       hfid_lt, hfm0_t, hfm_inj, hFt_not_tail, hinvC.inv, hdrop ▸ hinvC.rnd, hinvC.fans_sub,
       hinvC.delta, hinvC.fm_mono⟩
    sep_step from stepCtx
    dsimp only [stepCtx]; omega
  · -- After loop: zero `snapBuf`, establish `Invariant7_6`, and return amortized credits!
    set stC : ReduceState ℕ ℕ := mkRoundState (x.st.L + 1) χC UC ℱC prefC SC
    have hinvEnd : RoundStateInv x.G x.cCfg.κ x.α (x.st.L + 1) x.st x.fanMap (fansL.drop x.st.ℱ.card)
        χC UC ℱC prefC SC fanMapC := by assumption
    have hdrop_nil : fansL.drop x.st.ℱ.card = [] := List.drop_eq_nil_of_le (by omega)
    have hinv76 : Invariant7_6 stC := fun F hF => by
      have hr := hinvEnd.rnd; rw [hdrop_nil] at hr
      exact hr.2.2 F hF List.not_mem_nil
    have hpost : ReduceRoundPost x stC :=
      ⟨hinvEnd.inv, hinv76, rfl, hinvEnd.fans_sub, hinvEnd.delta⟩
    have hle_snap : x.st.ℱ.card ≤ snapL.length := by omega
    sep_step from (snapL, x.st.ℱ.card)
    rw [hsnap_len]
    sep_step
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of fpH
        (Assn.le_iSup_of snapBuf (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf
          (Assn.le_iSup_of cBuf (Assn.le_iSup_of outBuf
            (Assn.le_iSup_of stC (Assn.le_iSup_of idMapC (Assn.le_iSup_of fanMapC le_rfl)))))))))))
      le_rfl)
    sep_entail
    dsimp only [stC, mkRoundState]; omega

end Vizing.Sec7Prog
