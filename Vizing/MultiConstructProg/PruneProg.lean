module

public import Vizing.MultiConstructProg.PrunePreProg
public import Vizing.MultiConstructProg.PruneStepProg

/-!
# Multigraph `Prune-Vizing-Fans` Program (`Vizing/MultiConstructProg/PruneProg.lean`)

Implements and verifies multigraph `Prune-Vizing-Fans(U, α)` (Appendix A.3 / Section 7.1,
`vizing-for-multi.tex:125–145`) as a deterministic Word-RAM procedure under `rdictOracle w dp isPriv`:

* `multiPruneVizingFansProg`:
  1. Calls Step 0 (`multiPrunePreProg`) to snapshot `E_α(U)`, eliminate all parallel pairs of
     `α`-primed u-edges, compact the surviving non-parallel u-edges into `(ueU, ueV, ueE)[0..cnt-1]`,
     and restore `ParDictClean`.
  2. Loops `t = 0 .. cnt - 1`, invoking `multiPruneStepProg` on each surviving `α`-primed u-edge.
  3. Zeroes `(ueU, ueV, ueE)[0..cnt-1]` via `zeroBuf3Prog`.
* **`multiPruneVizingFansProg_omeets` (`multi_lemma_7_1_to_7_4_prog`)**: returns `multiFanPoolDS`
  holding a good multigraph fan set `ℱ` (`G.IsGoodMultiFanSet cCfg.κ μ χ' U' α ℱ`) with exact
  cached metadata `fMeta F = multiFanMeta G cCfg.κ χ' F`, empty prefix paths (`pref F = []`,
  `S = ∅`), `ParDictClean ds'`, watermarks `(|E_α(U)|, degBound * |E_α(U)|)`, all scratch buffers
  returned zeroed (`Assn.free`), and oracle step cost `O(degBound · |E_α(U)| + 1)` (when
  `vCap = degBound`, `cCap = degBound + μ`, `μ ≤ degBound`).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-- Full Word-RAM implementation of multigraph `Prune-Vizing-Fans(U, α)` (Appendix A.3): runs
Step 0 (`fPrePrune`) to eliminate parallel `α`-primed u-edges, runs `fPruneStep` on each surviving
u-edge, zeroes `(ueU, ueV, ueE)`, and leaves `multiFanPoolDS` holding the good fan set `ℱ`. -/
wram_def multiPruneVizingFansProg (fPrePrune fPruneStep fZeroBuf3 : ℕ)
    (cH, uH, D, fpH, metaBuf, alpha, mu, vCap, cCap,
      snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
      seenVertex, seenColor, qCol, qPar, outBuf) {
  cnt := fPrePrune(cH, uH, D, alpha, snapBuf, compBuf, ueU, ueV, ueE)
  for t in 0 .. cnt {
    ui := mem[ueU + t]
    vi := mem[ueV + t]
    ei := mem[ueE + t]
    d1 := fPruneStep(cH, uH, fpH, metaBuf, ui, vi, ei, alpha, mu, vCap, cCap,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf)
  }
  d2 := fZeroBuf3(ueU, ueV, ueE, cnt)
  return cnt
}

structure MultiPruneVizingFansCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  μ : ℕ
  α : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  vCap : ℕ
  cCap : ℕ
  qCap : ℕ

structure MultiPruneVizingFansPre (w : ℕ) (x : MultiPruneVizingFansCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  fpW : FanPoolWordOk w x.fpCfg
  mode_multi : x.cCfg.mode = .multi
  mult_le : ∀ u v : ℕ, x.G.mult u v ≤ x.μ
  sep : x.G.IsSeparable x.cCfg.κ x.χ x.U
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_mu_le : ∀ v < x.cCfg.n, x.G.deg v + x.μ ≤ x.cCfg.κ
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  vCap_ge : x.degBound ≤ x.vCap
  cCap_ge : x.degBound + x.μ ≤ x.cCap
  qCap_ge : x.degBound ≤ x.qCap
  α_le : x.α ≤ x.uCfg.κ

/-- Postcondition bundle of `multiPruneVizingFansProg` (multigraph Lemmas 7.1–7.3). -/
structure MultiPruneVizingFansPost (x : MultiPruneVizingFansCtx)
    (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
    (ℱ : Finset (MultiVizingFan ℕ ℕ))
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ)
    (pref : MultiVizingFan ℕ ℕ → List ℕ) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U'
  good : x.G.IsGoodMultiFanSet x.cCfg.κ x.μ χ' U' x.α ℱ
  meta_ok : ∀ F ∈ ℱ, fMeta F = multiFanMeta x.G x.cCfg.κ χ' F
  no_parallel_α : ∀ e₁ ∈ uEdgesOfColor U' x.α, ∀ e₂ ∈ uEdgesOfColor U' x.α,
    e₁ ≠ e₂ → x.G.ends e₁.edge ≠ x.G.ends e₂.edge
  uEdges_sub : uEdges U' ⊆ uEdges x.U
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)
  pot_le : 3 * (uFans x.U).card + (uEdges x.U).card ≤
    3 * ((uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
      (uEdges U').card
  pref_empty : ∀ F ∈ ℱ, pref F = []

def multiPruneVizingFansSpec (w : ℕ) : OSpec DictState MultiPruneVizingFansCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, fpH, metaBuf, x.α, x.μ, x.vCap, x.cCap,
          snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        ParDictClean ds ∧
        MultiPruneVizingFansPre w x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G ∅ (fun _ => none) (fun _ => (0, 0, 0))
        (fun _ => []) ∅ 0 0 *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap *
      Assn.free cBuf x.cCap *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.qCap * Assn.free qPar x.qCap * Assn.free outBuf 2
  post := fun x args _ cnt ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (ℱ : Finset (MultiVizingFan ℕ ℕ)) (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ))
      (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) (pref : MultiVizingFan ℕ ℕ → List ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, fpH, metaBuf, x.α, x.μ, x.vCap, x.cCap,
          snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        cnt ≤ (uEdgesOfColor x.U x.α).card ∧
        ParDictClean ds' ∧
        MultiPruneVizingFansPost x χ' U' ℱ fMeta pref⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱ fanMap fMeta pref ∅
        (uEdgesOfColor x.U x.α).card (x.degBound * (uEdgesOfColor x.U x.α).card) *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap *
      Assn.free cBuf x.cCap *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.qCap * Assn.free qPar x.qCap * Assn.free outBuf 2

private theorem multiPrune_cost_enter (degBound μ vCap cCap esLen cardU : ℕ)
    (hle : esLen ≤ cardU) :
    ((5500 * degBound + 620 * μ + 1100 * vCap + 25 * cCap + 8160 : ℕ) : ℤ) * ((esLen : ℤ) - (0 : ℕ)) +
      45 * (esLen : ℤ) + 60 +
      ((esLen - 0) * 9 + 8 : ℕ) + (6200 * cardU + 460 : ℕ) + 20 ≤
      ((5500 * degBound + 620 * μ + 1100 * vCap + 25 * cCap + 14450) * cardU + 600 : ℕ) := by
  have hleZ : (esLen : ℤ) ≤ (cardU : ℤ) := Int.ofNat_le.mpr hle
  have hmul : (((5500 * degBound + 620 * μ + 1100 * vCap + 25 * cCap + 8160 : ℕ) : ℤ) + 54) * (esLen : ℤ) ≤
      (((5500 * degBound + 620 * μ + 1100 * vCap + 25 * cCap + 8160 : ℕ) : ℤ) + 54) * (cardU : ℤ) :=
    mul_le_mul_of_nonneg_left hleZ (by positivity)
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
  push_cast at hmul ⊢
  nlinarith

private theorem multiPruneVizingFansPost_of_loop {x : MultiPruneVizingFansCtx}
    {χ' χC : ℕ → Option ℕ} {U' UC : Finset (UComponent ℕ ℕ)}
    {es : List (UEdge ℕ ℕ)} {ℱC : Finset (MultiVizingFan ℕ ℕ)}
    {fMC : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ} {prC : MultiVizingFan ℕ ℕ → List ℕ}
    (hprePost : MultiPrunePrePost ⟨x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.α⟩ χ' U' es)
    (hinv_end : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α χ' U'
      (es.take es.length) (es.drop es.length) χC UC ℱC fMC)
    (hpref_end : ∀ F ∈ ℱC, prC F = []) :
    MultiPruneVizingFansPost x χC UC ℱC fMC prC := by
  rw [List.take_length, List.drop_length] at hinv_end
  have huncol_end : (x.G.uncolored χC).card ≤ (x.G.uncolored x.χ).card :=
    le_trans hinv_end.uncol_le hprePost.uncol_le
  have hcc_end : ∀ γ, x.G.colorCount χC γ ≤
      x.G.colorCount x.χ γ + ((x.G.uncolored x.χ).card - (x.G.uncolored χC).card) := fun γ => by
    have h1 := hinv_end.colorCount_le γ
    have h2 := hprePost.colorCount_le γ
    have h3 := hinv_end.uncol_le; have h4 := hprePost.uncol_le
    dsimp only at h2 h4; omega
  have hpot_end : 3 * (uFans x.U).card + (uEdges x.U).card ≤
      3 * ((uFans UC).card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χC).card)) +
        (uEdges UC).card := by
    have h1 := hprePost.pot_le
    have h2 := hinv_end.pot_le
    have h3 := hinv_end.uncol_le; have h4 := hprePost.uncol_le
    dsimp only at h1 h4; omega
  exact ⟨hinv_end.isPartial, hinv_end.sep,
    hinv_end.to_isGoodMultiFanSet hinv_end.uEdges_sub
      (fun e he => List.mem_toFinset.mp (hprePost.es_finset.symm ▸ he)),
    hinv_end.meta_ok, hinv_end.no_parallel_α,
    Finset.Subset.trans hinv_end.uEdges_sub hprePost.uEdges_sub,
    huncol_end, hcc_end, hpot_end, hpref_end⟩

/-- **Multigraph Lemmas 7.1–7.4 (`Prune-Vizing-Fans`, Appendix A.3)**: deterministic Word-RAM
program under `rdictOracle w dp isPriv`, running in
`O((degBound + μ + vCap + cCap) · |E_α(U)| + 1)` oracle steps (`O(Δ · |E_α(U)| + 1)` when
`vCap = Δ`, `cCap = Δ + μ`, `μ ≤ Δ`). -/
theorem multiPruneVizingFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPrePrune fPruneStep fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPruneVizingFansProg fPrePrune fPruneStep fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hPrePrune : OMeets (rdictOracle w dp isPriv) w p fPrePrune
      ((multiPrunePreSpec w).withCost fun x _ => 6200 * (uEdgesOfColor x.U x.α).card + 460))
    (hPruneStep : OMeets (rdictOracle w dp isPriv) w p fPruneStep
      ((multiPruneStepSpec w).withCost fun x _ =>
        5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 8100))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneVizingFansSpec w).withCost fun x _ =>
        (5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 14450) *
          (uEdgesOfColor x.U x.α).card + 600) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean0 hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hfpW := hPre.fpW
  have h1_lt : 1 < 2 ^ w := by have := hfpW.hdr_lt; omega
  let preCtx : MultiPrunePreCtx := ⟨x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.α⟩
  have hmode_pre : preCtx.cCfg.mode = .multi := hPre.mode_multi
  have hsep_pre : preCtx.G.IsSeparable preCtx.cCfg.κ preCtx.χ preCtx.U := hPre.sep
  have hα_pre : preCtx.α ≤ preCtx.uCfg.κ := hPre.α_le
  sep_step from preCtx with hclean1 hus_len hvs_len hes_len htail_z hex_es
  dsimp only [preCtx] at *
  rcases hex_es with ⟨es, hcnt_eq, hprePost, hes_buf⟩
  subst hcnt_eq
  have hes_le_card : es.length ≤ (uEdgesOfColor x.U x.α).card := hprePost.es_len_le
  have hes_le_m : es.length ≤ x.cCfg.m := by
    have h1 : (uEdgesOfColor x.U x.α).card ≤ (uEdges x.U).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := card_uFans_add_card_uEdges x.U
    have h3 := hPre.sep.card_le_card_edges
    rw [hE, Finset.card_range] at h3; omega
  have hinit_inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α χ' U' (es.take 0) (es.drop 0)
      χ' U' ∅ (fun _ => (0, 0, 0)) :=
    multiPruneProgInv_init hprePost.isPartial hprePost.sep
      (fun e he => hprePost.es_finset ▸ List.mem_toFinset.mpr he)
      Finset.Subset.rfl hprePost.no_parallel_α le_rfl (fun _ => by simp) (by simp) (fun _ => (0, 0, 0))
  have hinit_pref : ∀ F ∈ (∅ : Finset (MultiVizingFan ℕ ℕ)), (fun _ => ([] : List ℕ)) F = [] :=
    fun _ h => absurd h (Finset.notMem_empty _)
  let stepCost := 5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 8160
  have hcost_enter :
      (stepCost : ℤ) * ((es.length : ℤ) - (0 : ℕ)) + 45 * (es.length : ℤ) + 60 +
        ((es.length - 0) * 9 + 8 : ℕ) + (6200 * (uEdgesOfColor x.U x.α).card + 460 : ℕ) + 20 ≤
        ((5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 14450) *
          (uEdgesOfColor x.U x.α).card + 600 : ℕ) :=
    multiPrune_cost_enter x.degBound x.μ x.vCap x.cCap es.length
      (uEdgesOfColor x.U x.α).card hes_le_card
  sep_for (fun t (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      Finset (MultiVizingFan ℕ ℕ) × (ℕ → Option (MultiVizingFan ℕ ℕ)) ×
      (MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) × (MultiVizingFan ℕ ℕ → List ℕ) ×
      DictState × ℕ × ℕ × ℕ × ℕ) =>
    let χC := st.1; let UC := st.2.1; let idC := st.2.2.1
    let ℱC := st.2.2.2.1; let fmC := st.2.2.2.2.1; let fMC := st.2.2.2.2.2.1
    let prC := st.2.2.2.2.2.2.1; let dsC := st.2.2.2.2.2.2.2.1
    let uiT := st.2.2.2.2.2.2.2.2.1; let viT := st.2.2.2.2.2.2.2.2.2.1
    let eiT := st.2.2.2.2.2.2.2.2.2.2.1; let d1T := st.2.2.2.2.2.2.2.2.2.2.2
    ⟨[cH, uH, x.cCfg.dictH, fpH, metaBuf, x.α, x.μ, x.vCap, x.cCap,
        snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
        seenVertex, seenColor, qCol, qPar, outBuf, es.length, t,
        uiT, viT, eiT, d1T, 0],
      dsC,
      ParDictClean dsC ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α χ' U' (es.take t) (es.drop t) χC UC ℱC fMC ∧
        (∀ F ∈ ℱC, prC F = []),
      stepCost * (es.length - t) + 45 * es.length + 60,
      [coloringDS w cH x.cCfg x.G χC dsC,
       uCompDS w uH x.cCfg x.uCfg x.G χC UC idC dsC,
       multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱC fmC fMC prC ∅ t (x.degBound * t),
       Assn.free snapBuf x.cCfg.m, Assn.free compBuf 8,
       Assn.list ueU usL', Assn.list ueV vsL', Assn.list ueE esL',
       Assn.free vBuf x.vCap, Assn.free eBuf x.vCap, Assn.free pBuf x.vCap,
       Assn.free cBuf x.cCap,
       Assn.free seenVertex x.cCfg.n, Assn.free seenColor (x.cCfg.κ + 1),
       Assn.free qCol x.qCap, Assn.free qPar x.qCap, Assn.free outBuf 2]⟩)
    with ⟨χC, UC, idC, ℱC, fmC, fMC, prC, dsC, uiT, viT, eiT, d1T⟩
  · -- Loop body: `t < es.length`
    have hcleanC : ParDictClean dsC := by assumption
    have hinvC : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α χ' U' (es.take t) (es.drop t)
        χC UC ℱC fMC := by assumption
    have hprefC : ∀ F ∈ ℱC, prC F = [] := by assumption
    have hdrop : es.drop t = es[t]'hhi :: es.drop (t + 1) := List.drop_eq_getElem_cons hhi
    have htake : es.take (t + 1) = es.take t ++ [es[t]'hhi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    have hnodup_split : (es.take t ++ es[t]'hhi :: es.drop (t + 1)).Nodup := by
      rw [← hdrop, List.take_append_drop]; exact hprePost.es_nodup
    have hbuf_t := hes_buf t hhi
    have hui_eq : usL'[t]'(by omega) = (es[t]'hhi).center := by
      have := hbuf_t.2.1; rwa [List.getD_eq_getElem usL' 0 (by omega)] at this
    have hvi_eq : vsL'[t]'(by omega) = (es[t]'hhi).leaf := by
      have := hbuf_t.2.2.1; rwa [List.getD_eq_getElem vsL' 0 (by omega)] at this
    have hei_eq : esL'[t]'(by omega) = (es[t]'hhi).edge := by
      have := hbuf_t.2.2.2; rwa [List.getD_eq_getElem esL' 0 (by omega)] at this
    sep_step; rw [hui_eq]
    sep_step; rw [hvi_eq]
    sep_step; rw [hei_eq]
    let stepCtx : MultiPruneStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.μ, x.α, χ', U',
       es.take t, es.drop (t + 1), χC, UC, idC, ℱC, fmC, fMC, prC,
       t, x.degBound * t, es[t]'hhi, x.vCap, x.cCap, x.qCap⟩
    have hstepPre : MultiPruneStepPre stepCtx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.mode_multi, hPre.mult_le, hPre.ends_lt, hPre.deg_le,
       hPre.deg_mu_le, hPre.deg_ok, hPre.vCap_ge, hPre.cCap_ge, hPre.qCap_ge,
       hdrop ▸ hinvC, hnodup_split, hbuf_t.1, hprefC⟩
    rw [htake, Nat.mul_succ]
    sep_step from stepCtx
    dsimp only [stepCtx]
    have hdiff :
        (stepCost : ℤ) * ((es.length : ℤ) - (t : ℤ)) -
          (stepCost : ℤ) * ((es.length : ℤ) - ((t + 1 : ℕ) : ℤ)) =
        (stepCost : ℤ) := by push_cast; ring
    dsimp only [stepCost] at hdiff ⊢
    omega
  · -- After loop: zero `(ueU, ueV, ueE)` and package `MultiPruneVizingFansPost`
    have hclean_end : ParDictClean dsC := by assumption
    have hinv_end : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α χ' U'
        (es.take es.length) (es.drop es.length) χC UC ℱC fMC := by assumption
    have hpref_end : ∀ F ∈ ℱC, prC F = [] := by assumption
    have hpost : MultiPruneVizingFansPost x χC UC ℱC fMC prC :=
      multiPruneVizingFansPost_of_loop hprePost hinv_end hpref_end
    have hle1 : es.length ≤ usL'.length := by omega
    have hle2 : es.length ≤ vsL'.length := by omega
    have hle3 : es.length ≤ esL'.length := by omega
    have hzv : ∀ j, es.length ≤ j → j < usL'.length → usL'.getD j 0 = 0 :=
      fun j h1 h2 => (htail_z j h1 (by omega)).1
    have hze : ∀ j, es.length ≤ j → j < vsL'.length → vsL'.getD j 0 = 0 :=
      fun j h1 h2 => (htail_z j h1 (by omega)).2.1
    have hzc : ∀ j, es.length ≤ j → j < esL'.length → esL'.getD j 0 = 0 :=
      fun j h1 h2 => (htail_z j h1 (by omega)).2.2
    sep_step from (usL', vsL', esL', es.length)
    rw [hus_len, hvs_len, hes_len]
    sep_apply multiFanPoolDS_mono_bounds (fb₂ := (uEdgesOfColor x.U x.α).card)
      (lb₂ := x.degBound * (uEdgesOfColor x.U x.α).card) hes_le_card
      (Nat.mul_le_mul_left x.degBound hes_le_card)
    sep_step

/-- Alias matching the paper's numbering for multigraph Section 7.1 / Appendix A.3. -/
abbrev multi_lemma_7_1_to_7_4_prog := @multiPruneVizingFansProg_omeets

end Vizing.MultiConstructProg
