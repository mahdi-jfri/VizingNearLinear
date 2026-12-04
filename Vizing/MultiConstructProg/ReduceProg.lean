module

public import Vizing.MultiConstructProg.ReduceTrivProg

/-!
# Multigraph `Reduce-U-Edges` (`Vizing/MultiConstructProg/ReduceProg.lean`)

Implements and verifies multigraph `Reduce-U-Edges` (Appendix A.3 / Section 7.2,
Lemma 7.13):

* `multiReduceRoundProg` (amortized `OMeets` using separation-logic time credits `$`):
  copies all live fan IDs into `snapBuf`, calls `multiUpdatePathProg` on each still-live fan,
  and zeroes `snapBuf`, advancing `L ↦ L + 1` and preserving `MultiReduceInv`, `MultiInvariant7_6`,
  and `MultiReduceDelta`.
* `multiReduceUEdgesProg` (**multigraph Lemma 7.13**, `OMeets`,
  `51000 * colorCount G χ α + (24200 * degBound + 10400 * μ + 111000) * ℱ₀.card + 150 * lb +
  980 * fb + 4500`): runs Phase 0 (`activateTrivialMultiFansProg`), repeats `multiReduceRoundProg`
  while `2 * |ℱ| > |ℱ₀|`, and tears down `multiFanPoolDS` via `multiFanPoolClearAllProg`,
  returning `multiFanPoolFree`, `ParDictClean`, `|E_α(U')| ≤ |E_α(U)| / 2`, and `MultiReduceDelta`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-- Per-fan amortized credit unit for `multiReduceRoundProg` and `multiReduceUEdgesProg`.

Departure from the paper: Rather than charging `Update-Path` only to removed fans `F*`,
`multiReduceUEdgesProg_omeets` allocates per-fan potential credits `remUnit degBound μ L_bound` to
all `λ_α` initial fans (including surviving fans up to `L_bound ≤ 4 * m_α / λ_α + 6`), preserving
the `O(m_α + Δ · λ_α)` running time of Lemma 7.13. See `corrections/paper.md`, "Claim 7.11". -/
def remUnit (degBound μ L_bound : ℕ) : ℕ :=
  21300 * degBound + 10400 * μ + 10960 * L_bound + 32000

/-! ### `multiReduceRoundProg`: one round of `Reduce-U-Edges` -/

/-- Execute one round of multigraph `Reduce-U-Edges`: snapshot all live fan IDs into `snapBuf`,
call `multiUpdatePathProg` on each still-live fan, and zero `snapBuf[0..cnt-1]`. -/
wram_def multiReduceRoundProg (fCopyIds fIsLive fUpdatePath fZeroBuf1 : ℕ)
    (cH, uH, fpH, metaBuf, dictH, snapBuf, vBuf, eBuf, pBuf, outBuf) {
  cnt := fCopyIds(fpH, snapBuf)
  for t in 0 .. cnt {
    fid := mem[snapBuf + t]
    live := fIsLive(fpH, fid)
    if live == 1 {
      d := fUpdatePath(cH, uH, fpH, metaBuf, dictH, fid, vBuf, eBuf, pBuf, outBuf)
    } else {
      skip
    }
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  return 0
}

structure MultiReduceRoundCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  degBound : ℕ
  L_bound : ℕ
  st : MultiReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  prefDS : MultiVizingFan ℕ ℕ → List ℕ
  fb : ℕ
  lb : ℕ
  cap : ℕ

structure MultiReduceRoundPre (x : MultiReduceRoundCtx) : Prop where
  mode_multi : x.cCfg.mode = .multi
  fp_m : x.fpCfg.m = x.cCfg.m
  fp_n : x.fpCfg.n = x.cCfg.n
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  L_next_le : x.st.L + 1 ≤ x.L_bound
  inv : MultiReduceInv x.G x.cCfg.κ x.μ x.α x.st
  inv76 : MultiInvariant7_6 x.st
  pref_ag : ∀ G' ∈ x.st.ℱ, x.prefDS G' = x.st.pref G'
  meta_nt : ∀ G' ∈ x.st.ℱ, x.fMeta G' = (multiRepeatColor G', multiRepeatIndex G', 0)

/-- Amortized specification of `multiReduceRoundProg`: takes `1100 * |ℱ| + |ℱ| * remUnit + 200`
credits and returns `|ℱ'| * remUnit` credits, so each removed fan pays its own `Update-Path` cost. -/
def multiReduceRoundSpec (w : ℕ) : OSpec DictState MultiReduceRoundCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, snapBuf, vBuf, eBuf, pBuf, outBuf] ∧
        MultiReduceRoundPre x ∧ ParDictInv x.G x.st.S ds⌝ *
      $ ((1100 * x.st.ℱ.card + x.st.ℱ.card * remUnit x.degBound x.μ x.L_bound + 200 : ℕ) : ℤ) *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb *
      Assn.free snapBuf x.fpCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ)
      (st' : MultiReduceState ℕ ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ))
      (prefDS' : MultiVizingFan ℕ ℕ → List ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, snapBuf, vBuf, eBuf, pBuf, outBuf] ∧ r = 0 ∧
        st'.L = x.st.L + 1 ∧
        MultiReduceInv x.G x.cCfg.κ x.μ x.α st' ∧
        MultiInvariant7_6 st' ∧
        st'.ℱ ⊆ x.st.ℱ ∧
        MultiReduceDelta x.G x.α x.st st' ∧
        ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G')⌝ *
      $ ((st'.ℱ.card * remUnit x.degBound x.μ x.L_bound : ℕ) : ℤ) *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free snapBuf x.fpCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

private structure RoundLoopInv (x : MultiReduceRoundCtx) (ls : List ℕ) (t : ℕ)
    (stC : MultiReduceState ℕ ℕ) (fanMapC : ℕ → Option (MultiVizingFan ℕ ℕ))
    (prefDSC : MultiVizingFan ℕ ℕ → List ℕ) (dsC : DictState) : Prop where
  t_le : t ≤ ls.length
  L_eq : stC.L = x.st.L + 1
  inv : MultiReduceInv x.G x.cCfg.κ x.μ x.α stC
  F_sub : stC.ℱ ⊆ x.st.ℱ
  delta : MultiReduceDelta x.G x.α x.st stC
  par : ParDictInv x.G stC.S dsC
  pref_ag : ∀ G' ∈ stC.ℱ, prefDSC G' = stC.pref G'
  map_sub : ∀ fid G', fanMapC fid = some G' → x.fanMap fid = some G'
  map_keep : ∀ fid G', x.fanMap fid = some G' → G' ∈ stC.ℱ → fanMapC fid = some G'
  done_len : ∀ (j : ℕ) (hj : j < t), ∀ G',
    x.fanMap (ls[j]'(lt_of_lt_of_le hj t_le)) = some G' → G' ∈ stC.ℱ →
    (stC.pref G').length = x.st.L + 1
  rem_len : ∀ (j : ℕ) (hj : j < ls.length), t ≤ j → ∀ G',
    x.fanMap (ls[j]'hj) = some G' → G' ∈ stC.ℱ →
    (stC.pref G').length = x.st.L

theorem multiReduceRoundProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fIsLive fUpdatePath fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiReduceRoundProg fCopyIds fIsLive fUpdatePath fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hIsLive : OMeets (rdictOracle w dp isPriv) w p fIsLive
      (((fanPoolIsLiveSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hUpdatePath : OMeets (rdictOracle w dp isPriv) w p fUpdatePath
      ((multiUpdatePathSpec w).withCost fun x _ =>
        if x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 900
        else 21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 32000))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f (multiReduceRoundSpec w) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  set RU := remUnit x.degBound x.μ x.L_bound
  have hfan_inj0 : ∀ fid₁ fid₂ F', x.fanMap fid₁ = some F' → x.fanMap fid₂ = some F' → fid₁ = fid₂ := by
    assumption
  -- Snapshot all live fan IDs into `snapBuf`
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.st.ℱ x.fanMap x.fMeta x.prefDS pPref metaL := by assumption
  sep_apply fanPoolDS_eq w fpH x.fpCfg x.G (poolSet x.st.ℱ) (poolMap x.fanMap) pPref x.st.S x.fb x.lb
  have hI : FanPoolInv x.fpCfg x.G (poolSet x.st.ℱ) (poolMap x.fanMap) pPref x.st.S
      fanFresh fanFreeTop leafFresh leafFreeTop fanRecL fanFreeL leafPoolL leafFreeL
      vFanIdL vFanPosL edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w x.fpCfg := by assumption
  have hfB : fanFresh ≤ x.fb := by assumption
  have hlB : leafFresh ≤ x.lb := by assumption
  have hcard_le_m : (poolSet x.st.ℱ).card ≤ x.fpCfg.m := by
    have h1 := hI.card_liveFanIds_eq
    have hsub : liveFanIds x.fpCfg.m (poolMap x.fanMap) ⊆ Finset.range x.fpCfg.m :=
      Finset.filter_subset _ _
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_range] at h2; omega
  sep_apply fanPoolDS_intro hI hW hfB hlB
  have hfree_eq : Assn.free snapBuf x.fpCfg.m = Assn.list snapBuf (List.replicate x.fpCfg.m 0) := rfl
  sep_apply hfree_eq
  have hrep_len : (poolSet x.st.ℱ).card ≤ (List.replicate x.fpCfg.m 0).length := by simp [hcard_le_m]
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb,
      List.replicate x.fpCfg.m 0)
  have hls_len : ls.length = (poolSet x.st.ℱ).card := by assumption
  have hls_nodup : ls.Nodup := by assumption
  have hls_set : ls.toFinset = liveFanIds x.fpCfg.m (poolMap x.fanMap) := by assumption
  sep_apply multiFanPoolDS_intro hM
  have hpool_card : (poolSet x.st.ℱ).card = x.st.ℱ.card := poolSet_card_eq hM.fans_disj
  have hls_card : ls.length = x.st.ℱ.card := hls_len.trans hpool_card
  have hbuf_len : (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length).length = x.fpCfg.m := by
    simp; omega
  have hls_live : ∀ (j : ℕ) (hj : j < ls.length),
      ls[j]'hj < x.fpCfg.m ∧ ∃ F', x.fanMap (ls[j]'hj) = some F' ∧ F' ∈ x.st.ℱ := by
    intro j hj
    have hmem : ls[j]'hj ∈ liveFanIds x.fpCfg.m (poolMap x.fanMap) := by
      rw [← hls_set, List.mem_toFinset]; exact List.getElem_mem hj
    rw [mem_liveFanIds] at hmem
    obtain ⟨hlt, pf, hpf⟩ := hmem
    simp only [poolMap, Option.map_eq_some_iff] at hpf
    obtain ⟨F', hF'_map, _⟩ := hpf
    exact ⟨hlt, F', hF'_map, (hM.fan_mem_F _ F' hF'_map).1⟩
  have hF_in_ls : ∀ G' ∈ x.st.ℱ, ∃ (j : ℕ) (hj : j < ls.length), x.fanMap (ls[j]'hj) = some G' := by
    intro G' hG'
    obtain ⟨fid, hfid_lt, hfid_m⟩ := hM.F_mem_fan G' hG'
    have hfid_live : fid ∈ liveFanIds x.fpCfg.m (poolMap x.fanMap) := by
      rw [mem_liveFanIds]; exact ⟨hfid_lt, toPoolFan G', by simp [poolMap, hfid_m]⟩
    rw [← hls_set, List.mem_toFinset] at hfid_live
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hfid_live
    exact ⟨j, hj, by rw [hjeq]; exact hfid_m⟩
  -- Initial bumped state `st0 = { x.st with L := x.st.L + 1 }`
  let st0 : MultiReduceState ℕ ℕ := { x.st with L := x.st.L + 1 }
  have h75_0 : MultiInvariant7_5 x.G x.cCfg.κ x.μ x.α st0 :=
    ⟨hPre.inv.inv75.pref_is_prefix, hPre.inv.inv75.pref_not_parallel, hPre.inv.inv75.S_eq_union,
     hPre.inv.inv75.isSeparable, hPre.inv.inv75.card_eq, hPre.inv.inv75.uAvoiding,
     hPre.inv.inv75.vertexDisjoint⟩
  have hinv0 : MultiReduceInv x.G x.cCfg.κ x.μ x.α st0 :=
    ⟨hPre.inv.isPartial, h75_0, hPre.inv.matchesUEdges, hPre.inv.nonTrivial,
     hPre.inv.centers_disjoint_prefs, fun G' hG' => by
       have := hPre.inv.pref_le_L G' hG'; dsimp only [st0]; omega⟩
  have hdelta0 : MultiReduceDelta x.G x.α x.st st0 :=
    ⟨Finset.Subset.refl _, le_rfl, by dsimp only [st0]; omega,
     fun _ => by dsimp only [st0]; omega, le_rfl, le_rfl⟩
  have hinit_inv : RoundLoopInv x ls 0 st0 x.fanMap x.prefDS ds :=
    ⟨Nat.zero_le _, rfl, hinv0, Finset.Subset.refl _, hdelta0,
     hPar, hPre.pref_ag, fun _ _ h => h, fun _ _ h _ => h,
     fun _ hj => by omega, fun _ _ _ G' _ hG' => hPre.inv76 G' hG'⟩
  have hinit_ex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = x.st.χ ∧ stC.U = x.st.U ∧
      stC.ℱ = x.st.ℱ ∧ stC.S = x.st.S ∧ RoundLoopInv x ls 0 stC x.fanMap x.prefDS ds :=
    ⟨st0, rfl, rfl, rfl, rfl, hinit_inv⟩
  sep_for (fun t (s : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × Finset (MultiVizingFan ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × (ℕ → Option (MultiVizingFan ℕ ℕ)) ×
      (MultiVizingFan ℕ ℕ → List ℕ) × Finset ℕ × DictState × ℕ × ℕ × ℕ) =>
    let χC := s.1; let UC := s.2.1; let ℱC := s.2.2.1
    let idMapC := s.2.2.2.1; let fanMapC := s.2.2.2.2.1; let prefDSC := s.2.2.2.2.2.1
    let SC := s.2.2.2.2.2.2.1; let dsC := s.2.2.2.2.2.2.2.1
    let fidT := s.2.2.2.2.2.2.2.2.1; let lvT := s.2.2.2.2.2.2.2.2.2.1; let dT := s.2.2.2.2.2.2.2.2.2.2
    ⟨[cH, uH, fpH, metaBuf, x.cCfg.dictH, snapBuf, vBuf, eBuf, pBuf, outBuf,
        ls.length, t, fidT, lvT, dT, 0],
      dsC,
      ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧ stC.S = SC ∧
        RoundLoopInv x ls t stC fanMapC prefDSC dsC,
      (1020 * (ls.length - t) + ℱC.card * RU + 25 * ls.length + 120 : ℤ),
      [coloringDS w cH x.cCfg x.G χC dsC,
       uCompDS w uH x.cCfg x.uCfg x.G χC UC idMapC dsC,
       multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱC fanMapC x.fMeta prefDSC SC x.fb x.lb,
       Assn.list snapBuf (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length),
       Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free pBuf x.cap,
       Assn.free outBuf 2]⟩)
    with ⟨χC, UC, ℱC, idMapC, fanMapC, prefDSC, SC, dsC, fidT, lvT, dT⟩
  · -- Loop body at index `t < ls.length`
    sep_words
    have hex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧ stC.S = SC ∧
        RoundLoopInv x ls t stC fanMapC prefDSC dsC := by assumption
    obtain ⟨stC, hχC, hUC, hℱC, hSC, hLInv⟩ := hex
    subst hχC; subst hUC; subst hℱC; subst hSC
    have ht_lt : t < ls.length := by assumption
    obtain ⟨hfid_lt, F_orig, hF_orig_map, _⟩ := hls_live t ht_lt
    have hbuf_get : (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length)[t]'(by omega) = ls[t]'ht_lt :=
      List.getElem_append_left ht_lt
    sep_step
    rw [hbuf_get] at hfid; subst hfid
    sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G stC.ℱ fanMapC x.fMeta prefDSC stC.S x.fb x.lb
    have hMC : MultiMetaInv x.fpCfg stC.ℱ fanMapC x.fMeta prefDSC pPref_1 metaL_1 := by assumption
    sep_step from (x.fpCfg, x.G, poolSet stC.ℱ, poolMap fanMapC, pPref_1, stC.S, x.fb, x.lb) with hlv1 hlv0 _
    sep_apply multiFanPoolDS_intro hMC
    sep_step
    · -- `live == 1`: `ls[t]` is still live → run `multiUpdatePathProg`
      have hsome_pool : (poolMap fanMapC (ls[t]'ht_lt)).isSome := hlv1.mp hcond
      have hsome_map : ∃ F, fanMapC (ls[t]'ht_lt) = some F := by
        cases hm : fanMapC (ls[t]'ht_lt) with
        | none => simp [poolMap, hm] at hsome_pool
        | some F => exact ⟨F, rfl⟩
      obtain ⟨F, hfid_some⟩ := hsome_map
      have hF_eq_orig : F = F_orig := Option.some.inj ((hLInv.map_sub _ F hfid_some).symm.trans hF_orig_map)
      subst hF_eq_orig
      have hF_mem : F ∈ stC.ℱ := (hMC.fan_mem_F _ F hfid_some).1
      have hPF_len_val : (stC.pref F).length = x.st.L := hLInv.rem_len t ht_lt le_rfl F hF_orig_map hF_mem
      have hPF_len : (stC.pref F).length + 1 = stC.L := by rw [hPF_len_val, hLInv.L_eq]
      have hPF_min : ∀ G' ∈ stC.ℱ, (stC.pref F).length ≤ (stC.pref G').length := by
        intro G' hG'
        obtain ⟨j, hj, hjm⟩ := hF_in_ls G' (hLInv.F_sub hG')
        by_cases hjt : j < t
        · have := hLInv.done_len j hjt G' hjm hG'; omega
        · have := hLInv.rem_len j hj (by omega) G' hjm hG'; omega
      have hmeta_ntC : ∀ G' ∈ stC.ℱ, x.fMeta G' = (multiRepeatColor G', multiRepeatIndex G', 0) :=
        fun G' hG' => hPre.meta_nt G' (hLInv.F_sub hG')
      let uCtx : MultiUpdatePathCtx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, stC, idMapC, fanMapC, x.fMeta,
         prefDSC, x.fb, x.lb, ls[t]'ht_lt, F, x.cap⟩
      have huPre : MultiUpdatePathPre uCtx :=
        ⟨hPre.mode_multi, hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hLInv.inv, hLInv.pref_ag, hmeta_ntC,
         hfid_lt, hfid_some, hF_mem, hPF_len, hPF_min⟩
      have hParC := hLInv.par
      have hup_spec := multiUpdatePath_spec hLInv.inv hF_mem (by rw [hLInv.L_eq]; omega)
        (by omega) hPF_min
      have hup_delta := multiUpdatePath_delta hLInv.inv hF_mem (by rw [hLInv.L_eq]; omega)
        (by omega) hPF_min
      sep_step from uCtx
      · -- Amortized credit balance!
        dsimp only [uCtx]
        set stN := (multiUpdatePath x.G x.cCfg.κ stC F).1
        rcases hup_spec.keep_or_remove with ⟨hF_in, hℱ_eq, _, _, _, _, _⟩ | ⟨hF_out, hℱ_sub_er, _⟩
        · -- Non-maximal extension (`F ∈ stN.ℱ`): costs 900, paid by `1020` per-step credit!
          rw [ite_eq_left_iff.mpr (fun h => absurd hF_in h), hℱ_eq]
          omega
        · -- Removal (`F ∉ stN.ℱ`): costs ≤ `RU`, paid by `(stC.ℱ.card - stN.ℱ.card) * RU ≥ RU`!
          rw [ite_eq_right_iff.mpr (fun h => absurd h hF_out)]
          have hcard_dec : stN.ℱ.card + 1 ≤ stC.ℱ.card := by
            have h1 := Finset.card_le_card hℱ_sub_er
            have h2 := Finset.card_erase_add_one hF_mem
            omega
          have hru_ge : 21300 * x.degBound + 10400 * x.μ + 10960 * stC.L + 32000 ≤ RU := by
            have hL1 := hLInv.L_eq; have hLb := hPre.L_next_le; dsimp only [RU, remUnit]; omega
          have hmul_step : ((stN.ℱ.card : ℤ) + 1) * (RU : ℤ) ≤ (stC.ℱ.card : ℤ) * (RU : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_dec) (Int.natCast_nonneg RU)
          have hring : ((stN.ℱ.card : ℤ) + 1) * (RU : ℤ) = (stN.ℱ.card : ℤ) * (RU : ℤ) + (RU : ℤ) := by ring
          omega
      · -- Loop invariant preservation for `t + 1`
        set stN := (multiUpdatePath x.G x.cCfg.κ stC F).1
        have hParN : ParDictInv x.G stN.S ds_1 := by assumption
        have hprefN : ∀ G' ∈ stN.ℱ, prefDS' G' = stN.pref G' := by assumption
        have hsubN : ∀ fid G', fanMap' fid = some G' → fanMapC fid = some G' := by assumption
        have hkeepN : ∀ fid G', fanMapC fid = some G' → G' ∈ stN.ℱ → fanMap' fid = some G' := by assumption
        refine ⟨stN, rfl, rfl, rfl, rfl, ⟨by omega, hup_spec.L_eq.trans hLInv.L_eq, hup_spec.inv',
          Finset.Subset.trans hup_spec.fans_sub hLInv.F_sub, hLInv.delta.trans hup_delta,
          hParN, hprefN, fun fid G' hm => hLInv.map_sub fid G' (hsubN fid G' hm),
          fun fid G' hm hG' => hkeepN fid G' (hLInv.map_keep fid G' hm (hup_spec.fans_sub hG')) hG',
          ?_, ?_⟩⟩
        · intro j hj G' hG'm hG'N
          by_cases hjt : j = t
          · subst hjt; rw [hF_orig_map] at hG'm; have hEq := Option.some.inj hG'm; subst hEq
            rcases hup_spec.keep_or_remove with ⟨_, _, _, _, _, hlen_inc, _⟩ | ⟨hnot, _⟩
            · omega
            · exact absurd hG'N hnot
          · have hne_id : ls[j]'(by omega) ≠ ls[t]'ht_lt :=
              (List.Nodup.getElem_inj_iff hls_nodup).ne.mpr (by omega)
            have hne_F : G' ≠ F := fun hEq => hne_id (hfan_inj0 _ _ F (hEq ▸ hG'm) hF_orig_map)
            rw [hup_spec.pref_other G' hG'N hne_F]
            exact hLInv.done_len j (by omega) G' hG'm (hup_spec.fans_sub hG'N)
        · intro j hj1 hj2 G' hG'm hG'N
          have hne_id : ls[j]'hj1 ≠ ls[t]'ht_lt :=
            (List.Nodup.getElem_inj_iff hls_nodup).ne.mpr (by omega)
          have hne_F : G' ≠ F := fun hEq => hne_id (hfan_inj0 _ _ F (hEq ▸ hG'm) hF_orig_map)
          rw [hup_spec.pref_other G' hG'N hne_F]
          exact hLInv.rem_len j hj1 (by omega) G' hG'm (hup_spec.fans_sub hG'N)
    · -- `live != 1`: `ls[t]` was already removed → `skip`
      have hlive0 : live = 0 := by omega
      have hnone_pool : poolMap fanMapC (ls[t]'ht_lt) = none := hlv0.mp hlive0
      have hF_out : F_orig ∉ stC.ℱ := by
        intro hmem
        have hm := hLInv.map_keep _ F_orig hF_orig_map hmem
        simp [poolMap, hm] at hnone_pool
      sep_step
      refine ⟨stC, rfl, rfl, rfl, rfl, ⟨by omega, hLInv.L_eq, hLInv.inv, hLInv.F_sub, hLInv.delta,
        hLInv.par, hLInv.pref_ag, hLInv.map_sub, hLInv.map_keep, ?_, fun j hj1 hj2 => hLInv.rem_len j hj1 (by omega)⟩⟩
      intro j hj G' hG'm hG'C
      by_cases hjt : j = t
      · subst hjt; rw [hF_orig_map] at hG'm
        exact absurd (Option.some.inj hG'm ▸ hG'C) hF_out
      · exact hLInv.done_len j (by omega) G' hG'm hG'C
  · -- Loop exit (`t = ls.length`): zero `snapBuf[0..cnt-1]` and return `$ (stC.ℱ.card * RU)`
    have hex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧ stC.S = SC ∧
        RoundLoopInv x ls ls.length stC fanMapC prefDSC dsC := by assumption
    obtain ⟨stC, hχC, hUC, hℱC, hSC, hLInv⟩ := hex
    subst hχC; subst hUC; subst hℱC; subst hSC
    have htail_z : ∀ j, ls.length ≤ j → j < (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length).length →
        (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length).getD j 0 = 0 := by
      intro j hj1 hj2
      rw [List.getD_eq_getElem _ _ hj2, List.getElem_append_right (by omega), List.getElem_drop,
        List.getElem_replicate]
    sep_step from (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length, ls.length)
    rw [hbuf_len]
    have h76_fin : MultiInvariant7_6 stC := by
      intro G' hG'
      obtain ⟨j, hj, hjm⟩ := hF_in_ls G' (hLInv.F_sub hG')
      rw [hLInv.L_eq]; exact hLInv.done_len j hj G' hjm hG'
    have hL_fin := hLInv.L_eq; have hinv_fin := hLInv.inv; have hF_fin := hLInv.F_sub
    have hD_fin := hLInv.delta; have hP_fin := hLInv.par; have hPref_fin := hLInv.pref_ag
    sep_step

/-! ### `multiReduceUEdgesProg`: multigraph `Reduce-U-Edges` (Lemma 7.13) -/

/-- **Multigraph `Reduce-U-Edges` (Appendix A.3 / Section 7.2):** Phase 0 trivial-fan activation,
round loop while `2 * |ℱ| > |ℱ₀|`, and full teardown of `multiFanPoolDS` to `multiFanPoolFree`
and `ParDictClean`. -/
wram_def multiReduceUEdgesProg
    (fPoolSize fActivateTriv fReduceRound fClearAll : ℕ)
    (cH, uH, fpH, metaBuf, dictH, snapBuf, vBuf, eBuf, pBuf, outBuf) {
  initCnt := fPoolSize(fpH)
  d1 := fActivateTriv(cH, uH, fpH, metaBuf, snapBuf, vBuf, eBuf, pBuf)
  cur := fPoolSize(fpH)
  while initCnt < 2 * cur {
    d2 := fReduceRound(cH, uH, fpH, metaBuf, dictH, snapBuf, vBuf, eBuf, pBuf, outBuf)
    cur := fPoolSize(fpH)
    skip
  }
  d3 := fClearAll(cH, fpH, metaBuf, dictH, snapBuf)
  return 0
}

structure MultiReduceUEdgesCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  degBound : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ₀ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  fb : ℕ
  lb : ℕ
  cap : ℕ

structure MultiReduceUEdgesPre (x : MultiReduceUEdgesCtx) : Prop where
  mode_multi : x.cCfg.mode = .multi
  fp_m : x.fpCfg.m = x.cCfg.m
  fp_n : x.fpCfg.n = x.cCfg.n
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inp : MultiReduceInput x.G x.cCfg.κ x.μ x.χ x.α x.U x.ℱ₀
  meta_ag : ∀ F' ∈ x.ℱ₀, x.fMeta F' = multiFanMeta x.G x.cCfg.κ x.χ F'

def multiReduceUEdgesSpec (w : ℕ) : OSpec DictState MultiReduceUEdgesCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, snapBuf, vBuf, eBuf, pBuf, outBuf] ∧
        MultiReduceUEdgesPre x ∧ ParDictClean ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ₀ x.fanMap x.fMeta (fun _ => []) ∅ x.fb x.lb *
      Assn.free snapBuf x.fpCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ)
      (st' : MultiReduceState ℕ ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, snapBuf, vBuf, eBuf, pBuf, outBuf] ∧ r = 0 ∧
        x.G.IsPartialColoring x.cCfg.κ st'.χ ∧
        x.G.IsSeparable x.cCfg.κ st'.χ st'.U ∧
        (EdgeGraph.uEdgesOfColor st'.U x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card / 2 ∧
        MultiReduceDelta x.G x.α (initMultiReduceState x.χ x.U x.ℱ₀) st' ∧
        ParDictClean ds'⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolFree fpH metaBuf x.fpCfg *
      Assn.free snapBuf x.fpCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

private theorem S_card_le_mul_L {G : EdgeGraph ℕ ℕ} {κ μ α L_bound : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st) (hL : st.L ≤ L_bound) :
    st.S.card ≤ st.ℱ.card * L_bound := by
  rw [hinv.inv75.S_eq_union]
  calc (st.ℱ.biUnion fun F => (st.pref F).toFinset).card
      ≤ ∑ F ∈ st.ℱ, (st.pref F).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ st.ℱ, L_bound := Finset.sum_le_sum fun F hF =>
        le_trans (List.toFinset_card_le _) (le_trans (hinv.pref_le_L F hF) hL)
    _ = st.ℱ.card * L_bound := by simp

private structure WhileLoopInv (x : MultiReduceUEdgesCtx) (L_bound : ℕ)
    (stC : MultiReduceState ℕ ℕ) (prefDSC : MultiVizingFan ℕ ℕ → List ℕ) (dsC : DictState) : Prop where
  inv : MultiReduceInv x.G x.cCfg.κ x.μ x.α stC
  inv76 : MultiInvariant7_6 stC
  L_le : stC.L ≤ L_bound
  F_sub : stC.ℱ ⊆ x.ℱ₀
  delta : MultiReduceDelta x.G x.α (initMultiReduceState x.χ x.U x.ℱ₀) stC
  par : ParDictInv x.G stC.S dsC
  pref_ag : ∀ G' ∈ stC.ℱ, prefDSC G' = stC.pref G'
  meta_nt : ∀ G' ∈ stC.ℱ, x.fMeta G' = (multiRepeatColor G', multiRepeatIndex G', 0)

/-- **Multigraph Lemma 7.13 (WordRAM form):** `multiReduceUEdgesProg` runs in
`O(m_α + (Δ + μ) · |ℱ₀| + lb + fb + 1)` oracle steps under `rdictOracle w dp isPriv`, halves
`|E_α(U)|`, preserves `MultiReduceDelta`, restores `ParDictClean`, and returns `multiFanPoolFree`.

Departure from the paper: Uses the repaired surviving-fan charge for Claim 7.11, charging `remUnit`
across all `|ℱ₀|` initial fans (including surviving fans) rather than only removed fans `F*`. See
`corrections/paper.md`, "Claim 7.11". -/
theorem multiReduceUEdgesProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPoolSize fActivateTriv fReduceRound fClearAll : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiReduceUEdgesProg fPoolSize fActivateTriv fReduceRound fClearAll))
    (isPriv : ℕ → Bool)
    (hPoolSize : OMeets (rdictOracle w dp isPriv) w p fPoolSize
      (((fanPoolSizeSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hActivateTriv : OMeets (rdictOracle w dp isPriv) w p fActivateTriv
      ((activateTrivialMultiFansSpec w).withCost fun x _ =>
        (2815 * x.degBound + 4650) * x.ℱ₀.card + 300))
    (hReduceRound : OMeets (rdictOracle w dp isPriv) w p fReduceRound (multiReduceRoundSpec w))
    (hClearAll : OMeets (rdictOracle w dp isPriv) w p fClearAll
      ((multiFanPoolClearAllSpec w).withCost fun x _ =>
        285 * x.S.card + 150 * x.lb + 980 * x.fb + 940)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiReduceUEdgesSpec w).withCost fun x _ =>
        51000 * EdgeGraph.colorCount x.G x.χ x.α +
          (24200 * x.degBound + 10400 * x.μ + 111000) * x.ℱ₀.card +
          150 * x.lb + 980 * x.fb + 4500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hClean
  sep_words
  have hWfp : FanPoolWordOk w x.fpCfg := by assumption
  set initCnt := x.ℱ₀.card
  set m_α := EdgeGraph.colorCount x.G x.χ x.α
  set L_bound := if initCnt = 0 then 0 else 4 * m_α / initCnt + 6
  set RU := remUnit x.degBound x.μ L_bound
  -- Step 1: `initCnt := fPoolSize(fpH)`
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ₀ x.fanMap x.fMeta (fun _ => []) ∅ x.fb x.lb
  have hM0 : MultiMetaInv x.fpCfg x.ℱ₀ x.fanMap x.fMeta (fun _ => []) pPref metaL := by assumption
  sep_apply fanPoolDS_eq w fpH x.fpCfg x.G (poolSet x.ℱ₀) (poolMap x.fanMap) pPref ∅ x.fb x.lb
  have hI0 : FanPoolInv x.fpCfg x.G (poolSet x.ℱ₀) (poolMap x.fanMap) pPref ∅
      fanFresh fanFreeTop leafFresh leafFreeTop fanRecL fanFreeL leafPoolL leafFreeL
      vFanIdL vFanPosL edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW0 : FanPoolWordOk w x.fpCfg := by assumption
  have hfB0 : fanFresh ≤ x.fb := by assumption
  have hlB0 : leafFresh ≤ x.lb := by assumption
  have hinit_le_m : initCnt ≤ x.fpCfg.m := by
    have h1 := hI0.card_liveFanIds_eq
    have h2 := Finset.card_le_card (show liveFanIds x.fpCfg.m (poolMap x.fanMap) ⊆ Finset.range x.fpCfg.m from Finset.filter_subset _ _)
    rw [Finset.card_range] at h2
    have h3 := poolSet_card_eq hM0.fans_disj
    dsimp only [initCnt]; omega
  sep_apply fanPoolDS_intro hI0 hW0 hfB0 hlB0
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ₀, poolMap x.fanMap, pPref, ∅, x.fb, x.lb) with hinit_eq
  rw [poolSet_card_eq hM0.fans_disj] at hinit_eq; subst hinit_eq
  sep_apply multiFanPoolDS_intro hM0
  -- Step 2: Phase 0 (`activateTrivialMultiFansProg`)
  let aCtx : ActivateTrivAllCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.χ, x.U, x.idMap, x.ℱ₀, x.fanMap,
     x.fMeta, x.fb, x.lb, x.cap⟩
  have haPre : ActivateTrivAllPre aCtx := ⟨hPre.deg_le, hPre.cap_ge, hPre.inp, hPre.meta_ag⟩
  sep_step from aCtx with hinv1 h76_1 hL1 hS1 hpref1 hFsub1 hdelta1 hpar1 hmeta1
  dsimp only [aCtx] at hinv1 h76_1 hL1 hS1 hpref1 hFsub1 hdelta1 hpar1 hmeta1 ⊢
  -- Step 3: `cur := fPoolSize(fpH)`
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G st₁.ℱ fanMap' x.fMeta (fun _ => []) st₁.S x.fb x.lb
  have hM1 : MultiMetaInv x.fpCfg st₁.ℱ fanMap' x.fMeta (fun _ => []) pPref_1 metaL_1 := by assumption
  sep_step from (x.fpCfg, x.G, poolSet st₁.ℱ, poolMap fanMap', pPref_1, st₁.S, x.fb, x.lb) with hcur1_eq
  rw [poolSet_card_eq hM1.fans_disj] at hcur1_eq; subst hcur1_eq
  sep_apply multiFanPoolDS_intro hM1
  -- Initial while-loop invariant and entry credit inequality
  have hwhile0 : WhileLoopInv x L_bound st₁ (fun _ => []) ds_1 :=
    ⟨hinv1, h76_1, by omega, hFsub1, hdelta1, hpar1, fun _ _ => by simp [hpref1], hmeta1⟩
  have hcard1_le : st₁.ℱ.card ≤ initCnt := Finset.card_le_card hFsub1
  have hmul_Lb : initCnt * L_bound ≤ 4 * m_α + 6 * initCnt := by
    dsimp only [L_bound]; split_ifs with h0
    · rw [h0]; simp
    · exact mul_L_bound_le m_α initCnt
  have hlin_Lb : L_bound ≤ 4 * m_α + 6 := by
    dsimp only [L_bound]; split_ifs with h0
    · omega
    · exact L_bound_le_linear m_α initCnt
  have hentry_cost :
      ((2815 * x.degBound + 4650) * initCnt + 300) +
      L_bound * (1100 * initCnt + 320) + st₁.ℱ.card * RU +
      (285 * initCnt * L_bound + 150 * x.lb + 980 * x.fb + 1150) + 200 ≤
      51000 * m_α + (24200 * x.degBound + 10400 * x.μ + 111000) * initCnt +
        150 * x.lb + 980 * x.fb + 4500 := by
    have h1 : st₁.ℱ.card * RU ≤ initCnt * RU := Nat.mul_le_mul_right RU hcard1_le
    have hRU_eq : initCnt * RU =
        (21300 * x.degBound + 10400 * x.μ + 32000) * initCnt + 10960 * (initCnt * L_bound) := by
      dsimp only [RU, remUnit]; ring
    have hL_mul : L_bound * (1100 * initCnt + 320) = 1100 * (initCnt * L_bound) + 320 * L_bound := by ring
    have hS_mul : 285 * initCnt * L_bound = 285 * (initCnt * L_bound) := by ring
    have hD_add : (2815 * x.degBound + 4650) * initCnt + (21300 * x.degBound + 10400 * x.μ + 32000) * initCnt =
        (24115 * x.degBound + 10400 * x.μ + 36650) * initCnt := by ring
    have hD_le : (24115 * x.degBound + 10400 * x.μ + 36650) * initCnt + 6 * 12345 * initCnt ≤
        (24200 * x.degBound + 10400 * x.μ + 111000) * initCnt := by
      have : (24115 * x.degBound + 10400 * x.μ + 36650) * initCnt + 6 * 12345 * initCnt =
          (24115 * x.degBound + 10400 * x.μ + 110720) * initCnt := by ring
      rw [this]
      exact Nat.mul_le_mul_right initCnt (by omega)
    omega
  have hentry_cost' :
      ((2815 * x.degBound + 4650) * x.ℱ₀.card + 300) +
      (L_bound - 0) * (1100 * initCnt + 320) + st₁.ℱ.card * RU +
      (285 * initCnt * L_bound + 150 * x.lb + 980 * x.fb + 1150) + 200 ≤
      51000 * m_α + (24200 * x.degBound + 10400 * x.μ + 111000) * initCnt +
        150 * x.lb + 980 * x.fb + 4500 := by
    simpa only [Nat.sub_zero] using hentry_cost
  have h2m_lt : 2 * x.fpCfg.m < 2 ^ w := by
    have := hWfp.rec_lt; omega
  have hwhile0_ex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = st₁.χ ∧ stC.U = st₁.U ∧ stC.ℱ = st₁.ℱ ∧
      stC.S = st₁.S ∧ stC.L = 0 ∧ WhileLoopInv x L_bound stC (fun _ => []) ds_1 :=
    ⟨st₁, rfl, rfl, rfl, rfl, hL1, hwhile0⟩
  sep_while (fun (s : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × Finset (MultiVizingFan ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × (ℕ → Option (MultiVizingFan ℕ ℕ)) ×
      (MultiVizingFan ℕ ℕ → List ℕ) × Finset ℕ × DictState × ℕ × ℕ) =>
    let χC := s.1; let UC := s.2.1; let ℱC := s.2.2.1
    let idMapC := s.2.2.2.1; let fanMapC := s.2.2.2.2.1; let prefDSC := s.2.2.2.2.2.1
    let SC := s.2.2.2.2.2.2.1; let dsC := s.2.2.2.2.2.2.2.1
    let Lval := s.2.2.2.2.2.2.2.2.1; let d2T := s.2.2.2.2.2.2.2.2.2
    ⟨[cH, uH, fpH, metaBuf, x.cCfg.dictH, snapBuf, vBuf, eBuf, pBuf, outBuf,
        initCnt, 0, ℱC.card, d2T, 0],
      dsC,
      ℱC.card ≤ initCnt ∧
        ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧ stC.S = SC ∧
          stC.L = Lval ∧ WhileLoopInv x L_bound stC prefDSC dsC,
      (((L_bound - Lval) * (1100 * initCnt + 320) + ℱC.card * RU +
        (285 * initCnt * L_bound + 150 * x.lb + 980 * x.fb + 1150) : ℕ) : ℤ),
      [coloringDS w cH x.cCfg x.G χC dsC,
       uCompDS w uH x.cCfg x.uCfg x.G χC UC idMapC dsC,
       multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱC fanMapC x.fMeta prefDSC SC x.fb x.lb,
       Assn.free snapBuf x.fpCfg.m,
       Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free pBuf x.cap,
       Assn.free outBuf 2]⟩)
    (fun s => L_bound - s.2.2.2.2.2.2.2.2.1)
    from (st₁.χ, st₁.U, st₁.ℱ, idMap', fanMap', fun _ => [], st₁.S, ds_1, 0, 0)
    with ⟨χC, UC, ℱC, idMapC, fanMapC, prefDSC, SC, dsC, Lval, d2T⟩
  · -- Loop body: `initCnt < 2 * ℱC.card`
    have hcard_le : ℱC.card ≤ initCnt := by assumption
    have hex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧
        stC.ℱ = ℱC ∧ stC.S = SC ∧ stC.L = Lval ∧ WhileLoopInv x L_bound stC prefDSC dsC := by assumption
    obtain ⟨stC, hχC, hUC, hℱC, hSC, hLC, hWInv⟩ := hex
    subst hχC; subst hUC; subst hℱC; subst hSC; subst hLC
    have hinit_pos : 0 < initCnt := by omega
    have hLb_eq : L_bound = 4 * m_α / initCnt + 6 := by simp [L_bound, Nat.ne_of_gt hinit_pos]
    have hL_lt_Lb : stC.L + 1 ≤ L_bound := by
      have hb := multiReduceRound_L_bound hWInv.inv hWInv.inv76 hWInv.delta hinit_pos hcond
      change stC.L ≤ 4 * m_α / initCnt + 5 at hb
      omega
    let rCtx : MultiReduceRoundCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, L_bound, stC, idMapC, fanMapC,
       x.fMeta, prefDSC, x.fb, x.lb, x.cap⟩
    have hrPre : MultiReduceRoundPre rCtx :=
      ⟨hPre.mode_multi, hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hL_lt_Lb, hWInv.inv, hWInv.inv76,
       hWInv.pref_ag, hWInv.meta_nt⟩
    have hParC := hWInv.par
    sep_step from rCtx with hLN hinvN h76N hFsubN hdeltaN hparN hprefN
    dsimp only [rCtx] at hLN hinvN h76N hFsubN hdeltaN hparN hprefN ⊢
    -- Refresh `cur := fPoolSize(fpH)`
    sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap'_1 x.fMeta prefDS' st'.S x.fb x.lb
    have hMN : MultiMetaInv x.fpCfg st'.ℱ fanMap'_1 x.fMeta prefDS' pPref_2 metaL_2 := by assumption
    sep_step from (x.fpCfg, x.G, poolSet st'.ℱ, poolMap fanMap'_1, pPref_2, st'.S, x.fb, x.lb) with hcurN_eq
    rw [poolSet_card_eq hMN.fans_disj] at hcurN_eq; subst hcurN_eq
    sep_apply multiFanPoolDS_intro hMN
    sep_step
    have hcardN_le : st'.ℱ.card ≤ initCnt := Finset.card_le_card (Finset.Subset.trans hFsubN hWInv.F_sub)
    sep_exists (st'.χ, st'.U, st'.ℱ, idMap'_1, fanMap'_1, prefDS', st'.S, ds_2, stC.L + 1, 0)
    · have hring_L : ((L_bound - stC.L : ℕ) : ℤ) * ((1100 * initCnt + 320 : ℕ) : ℤ) =
          ((L_bound - (stC.L + 1) : ℕ) : ℤ) * ((1100 * initCnt + 320 : ℕ) : ℤ) +
            ((1100 * initCnt + 320 : ℕ) : ℤ) := by
        have hsub_eq : L_bound - stC.L = (L_bound - (stC.L + 1)) + 1 := by omega
        rw [hsub_eq]; push_cast; ring
      dsimp only [RU] at ⊢
      omega
    · exact ⟨st', rfl, rfl, rfl, rfl, hLN,
        ⟨hinvN, h76N, by omega, Finset.Subset.trans hFsubN hWInv.F_sub,
         hWInv.delta.trans hdeltaN, hparN, hprefN, fun G' hG' => hWInv.meta_nt G' (hFsubN hG')⟩⟩
  · -- Loop exit (`2 * ℱC.card ≤ initCnt`): tear down `multiFanPoolDS` via `multiFanPoolClearAllProg`
    have hex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧
        stC.ℱ = ℱC ∧ stC.S = SC ∧ stC.L = Lval ∧ WhileLoopInv x L_bound stC prefDSC dsC := by assumption
    obtain ⟨stC, hχC, hUC, hℱC, hSC, hLC, hWInv⟩ := hex
    subst hχC; subst hUC; subst hℱC; subst hSC; subst hLC
    have hS_inj : ∀ e₁ ∈ stC.S, ∀ e₂ ∈ stC.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 hpeq; by_contra hne
      exact parDict_ends_disj_of_multiReduceInv hWInv.inv h1 h2 hne hpeq
    let clCtx : MultiClearAllCtx :=
      ⟨x.cCfg, x.fpCfg, x.G, stC.χ, stC.ℱ, fanMapC, x.fMeta, prefDSC, stC.S, x.fb, x.lb⟩
    have hcl_m : clCtx.fpCfg.m = clCtx.cCfg.m := hPre.fp_m
    have hcl_par : ParDictInv clCtx.G clCtx.S dsC := hWInv.par
    sep_step from clCtx with hpres_cl hclean_cl
    dsimp only [clCtx] at hpres_cl hclean_cl ⊢
    sep_apply uCompDS_of_preservesNonPar_multi hpres_cl hPre.mode_multi
    have hS_le : stC.S.card ≤ initCnt * L_bound :=
      le_trans (S_card_le_mul_L hWInv.inv hWInv.L_le) (Nat.mul_le_mul_right L_bound (Finset.card_le_card hWInv.F_sub))
    have hhalf : (EdgeGraph.uEdgesOfColor stC.U x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card / 2 := by
      have h1 := hWInv.inv.inv75.card_eq
      have h2 := hPre.inp.matchesUEdges.card_eq hPre.inp.vertexDisjoint
      omega
    have hpart_fin := hWInv.inv.isPartial
    have hsep_fin := hWInv.inv.inv75.isSeparable
    have hdelta_fin := hWInv.delta
    sep_step

end Vizing.MultiConstructProg
