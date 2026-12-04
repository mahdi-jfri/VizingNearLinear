module

public import Vizing.FanProg.MultiUAvoidFanProg
public import Vizing.FanProg.MultiVizingHelpers
public import Vizing.MultiConstructProg.PruneCase3Prog

/-!
# Single-Step Subroutines for Multigraph `Prune-Vizing-Fans` (`Vizing/MultiConstructProg/PruneStepProg.lean`)

Implements and verifies one step of the main loop of multigraph `Prune-Vizing-Fans`
(`vizing-for-multi.tex`), split into small procedures (≤ 6 calls each):
* `multiFanPool_capacity_of_disjoint`: leaf-edge packing bound (`|ℱ| < m` and
  `(∑ F ∈ ℱ, |F.leaves|) + |F_i.leaves| ≤ 2 * m`).
* `multiPruneInsertDisjointProg`: computes `multiFanMeta G κ χ F_i = (vizingCol, repeatIdx, isTriv)`
  via `multiFindTrivialColorProg` + `multiFindRepeatProg`, inserts `F_i` into `multiFanPoolDS`,
  and zeroes `(vBuf, eBuf, pBuf)` and `cBuf` (`O(degBound + mu + vCap + cCap + 1)`).
* `multiPruneHitDispatchProg`: on `hit < ki`, zeroes `cBuf`, looks up `F_j` and `posJ` for
  `vBuf[hit]`, and dispatches to `multiPruneCase2Prog` or `multiPruneCase3Prog`
  (`O(degBound + vCap + cCap + 1)`).
* `multiPruneStepProg`: processes one `α`-primed u-edge `e_i`, dispatching Case 1, Disjoint
  insertion, Case 2, or Case 3 while preserving `MultiPruneProgInv` and `ParDictClean`
  (`O(degBound + mu + vCap + cCap + 1)`).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### Pure helpers for multigraph fan pool capacity and Case 1 center inequality -/

theorem multiFanPool_capacity_of_disjoint {G : EdgeGraph ℕ ℕ} {κ μ m : ℕ} {χ : ℕ → Option ℕ}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {F : MultiVizingFan ℕ ℕ}
    (hE : G.edges = Finset.range m)
    (hF : G.IsMultiVizingFan κ μ χ F)
    (hℱ : ∀ F' ∈ ℱ, G.IsMultiVizingFan κ μ χ F')
    (hℱ_disj : MultiFansVertexDisjoint ℱ)
    (hdisj : ∀ F' ∈ ℱ, F.VertexDisjoint F') :
    ℱ.card < m ∧ (∑ F' ∈ ℱ, F'.leaves.length) + F.leaves.length ≤ 2 * m := by
  have hF_not_mem : F ∉ ℱ := fun hm =>
    hdisj F hm F.center (by simp [MultiVizingFan.vertices]) (by simp [MultiVizingFan.vertices])
  have hdisj_all : MultiFansVertexDisjoint (insert F ℱ) := by
    intro F₁ h1 F₂ h2 hne
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdisj F₂ h2'
    · exact fun v hv1 hv2 => hdisj F₁ h1' v hv2 hv1
    · exact hℱ_disj F₁ h1' F₂ h2' hne
  have hval_all : ∀ F' ∈ insert F ℱ, G.IsMultiVizingFan κ μ χ F' := by
    intro F' hF'
    rcases Finset.mem_insert.mp hF' with rfl | h'
    · exact hF
    · exact hℱ F' h'
  have hpw : ((insert F ℱ : Finset (MultiVizingFan ℕ ℕ)) : Set (MultiVizingFan ℕ ℕ)).PairwiseDisjoint
      (fun F' => F'.leafEdges.toFinset) := by
    intro F₁ h1 F₂ h2 hne
    rw [Finset.mem_coe] at h1 h2
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset, MultiVizingFan.leafEdges, List.mem_map] at he1 he2
    obtain ⟨l₁, hl₁, rfl⟩ := he1
    obtain ⟨l₂, hl₂, heq⟩ := he2
    have hm1 := (hval_all F₁ h1).leaf_edges_mem l₁ hl₁
    have hm2 := (hval_all F₂ h2).leaf_edges_mem l₂ hl₂
    have hc1_end : F₁.center ∈ G.ends l₁.edge := hm1.2 ▸ Sym2.mem_mk_left _ _
    rw [← heq, hm2.2, Sym2.mem_iff] at hc1_end
    have hc1_in_F2 : F₁.center ∈ F₂.vertices := by
      rcases hc1_end with hc | hl
      · rw [hc]; simp [MultiVizingFan.vertices]
      · rw [hl, MultiVizingFan.vertices]
        exact List.mem_cons_of_mem _ (by
          rw [MultiVizingFan.leafVertices]; exact List.mem_map.mpr ⟨l₂, hl₂, rfl⟩)
    exact hdisj_all F₁ h1 F₂ h2 hne F₁.center (by simp [MultiVizingFan.vertices]) hc1_in_F2
  have hsub : (insert F ℱ).biUnion (fun F' => F'.leafEdges.toFinset) ⊆ G.edges := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨F', hF', heF⟩ := he
    rw [List.mem_toFinset, MultiVizingFan.leafEdges, List.mem_map] at heF
    obtain ⟨l, hl, rfl⟩ := heF
    exact ((hval_all F' hF').leaf_edges_mem l hl).1
  have hsum_le_m : ∑ F' ∈ insert F ℱ, F'.leaves.length ≤ m := by
    have hcard_eq : ∀ F' ∈ insert F ℱ, F'.leafEdges.toFinset.card = F'.leaves.length := fun F' hF' => by
      rw [List.toFinset_card_of_nodup (hval_all F' hF').leafEdges_nodup]
      simp [MultiVizingFan.leafEdges]
    calc ∑ F' ∈ insert F ℱ, F'.leaves.length
        = ∑ F' ∈ insert F ℱ, F'.leafEdges.toFinset.card :=
          (Finset.sum_congr rfl fun F' hF' => hcard_eq F' hF').symm
      _ = ((insert F ℱ).biUnion (fun F' => F'.leafEdges.toFinset)).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ G.edges.card := Finset.card_le_card hsub
      _ = m := by rw [hE, Finset.card_range]
  rw [Finset.sum_insert hF_not_mem] at hsum_le_m
  have hcard_le : (insert F ℱ).card ≤ ∑ F' ∈ insert F ℱ, F'.leaves.length := by
    calc (insert F ℱ).card = ∑ _F' ∈ insert F ℱ, 1 := by simp
      _ ≤ ∑ F' ∈ insert F ℱ, F'.leaves.length :=
        Finset.sum_le_sum fun F' hF' => List.length_pos_iff.mpr (hval_all F' hF').nonempty
  rw [Finset.card_insert_of_notMem hF_not_mem, Finset.sum_insert hF_not_mem] at hcard_le
  omega

theorem multi_case1_center_ne {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_j : MultiVizingFan ℕ ℕ}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hFj_mem : F_j ∈ ℱ) :
    e_i.center ≠ F_j.center := by
  obtain ⟨_, _, hej_col, hej_proc⟩ := hinv.fans_valid F_j hFj_mem
  have hei_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have hej_U : UComponent.edge (multiFanUEdge F_j) ∈ U := (mem_uEdgesOfColor.mp hej_col).1
  have hcol_j : (multiFanUEdge F_j).color = α := (mem_uEdgesOfColor.mp hej_col).2
  have he_ne : e_i ≠ multiFanUEdge F_j := fun h =>
    (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F_j) hej_proc e_i (List.mem_cons_self ..) h.symm
  have hne := hinv.sep.uEdge_centers_ne hei_U hej_U (hcol_i.trans hcol_j.symm) he_ne
  simpa [multiFanUEdge] using hne

private theorem assn_free_two (a : ℕ) :
    Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, mul_one]

/-! ### `multiComputeMetaProg` & `multiPruneInsertDisjointProg`: metadata + disjoint insertion -/

/-- Compute `multiFanMeta G κ χ F = (vizingCol, repeatIdx, isTriv)` from `cBuf`, writing
`(repeatIdx, isTriv)` to `outBuf[0..1]` and returning `vizingCol`. -/
wram_def multiComputeMetaProg (fFindTriv fFindRepeat : ℕ)
    (cH, ui, ki, mu, cBuf, seenColor, outBuf) {
  km1 := ki - 1
  lastOff := km1 * mu
  vCol := fFindTriv(cH, ui, cBuf, lastOff, mu)
  if 0 < vCol {
    mem[outBuf] := km1
    mem[outBuf + 1] := 1
    return vCol
  } else {
    d0 := fFindRepeat(cBuf, km1, mu, seenColor, outBuf)
    vCol := mem[outBuf]
    repIdx := mem[outBuf + 1]
    mem[outBuf] := repIdx
    mem[outBuf + 1] := 0
    return vCol
  }
}

structure MultiComputeMetaCtx where
  cCfg : ColoringCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  F : MultiVizingFan ℕ ℕ
  degBound : ℕ
  vL : List ℕ
  eL : List ℕ
  pL : List ℕ
  cL : List ℕ

def multiComputeMetaSpec (w : ℕ) : OSpec DictState MultiComputeMetaCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, x.F.center, x.F.leaves.length, x.μ, cBuf, seenColor, outBuf] ∧
        x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F ∧
        x.F.center < x.cCfg.n ∧
        (x.F.leaves.length - 1) * x.μ ≤ x.degBound ∧
        MultiFanBufs x.F x.μ x.vL x.eL x.pL x.cL⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      Assn.list cBuf x.cL * Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2
  post := fun x args ds vCol ds' =>
    ⨆ (cH : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ) (repIdx : ℕ) (isTriv : ℕ),
      ⌜args = [cH, x.F.center, x.F.leaves.length, x.μ, cBuf, seenColor, outBuf] ∧
        ds' = ds ∧
        (vCol, repIdx, isTriv) = multiFanMeta x.G x.cCfg.κ x.χ x.F⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      Assn.list cBuf x.cL * Assn.free seenColor (x.cCfg.κ + 1) *
      (outBuf ↦ repIdx) * (outBuf + 1 ↦ isTriv)

theorem multiComputeMetaProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFindTriv fFindRepeat : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiComputeMetaProg fFindTriv fFindRepeat))
    (isPriv : ℕ → Bool)
    (hFindTriv : OMeets (rdictOracle w dp isPriv) w p fFindTriv
      ((multiFindTrivialColorSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35))
    (hFindRepeat : OMeets (rdictOracle w dp isPriv) w p fFindRepeat
      (((multiFindRepeatSpec w).withCost fun x _ =>
        95 * (x.1 * x.2.1) + 70 * x.2.1 + 120).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiComputeMetaSpec w).withCost fun x _ => 95 * x.degBound + 185 * x.μ + 240) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hFi_valid hui_lt hkm1_le hBufs
  sep_words
  have hW : ColoringWordOk w x.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hk_pos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hFi_valid.nonempty
  have hmu_pos : 0 < x.μ := hFi_valid.mu_pos
  have hmul_eq : (x.F.leaves.length - 1) * x.μ + x.μ = x.F.leaves.length * x.μ := by
    have h1 : x.F.leaves.length - 1 + 1 = x.F.leaves.length := by omega
    calc (x.F.leaves.length - 1) * x.μ + x.μ
        = (x.F.leaves.length - 1 + 1) * x.μ := by rw [Nat.add_mul, Nat.one_mul]
      _ = x.F.leaves.length * x.μ := by rw [h1]
  have hlast_le : (x.F.leaves.length - 1) * x.μ + x.μ ≤ x.cL.length := by
    rw [hmul_eq]; exact hBufs.cs_len
  have hcL_len_w : x.cL.length ≤ 2 ^ w := by
    have hne : x.cL ≠ [] := by
      intro h; rw [h, List.length_nil] at hlast_le; omega
    have hle : cBuf + x.cL.length ≤ 2 ^ w := (by assumption : x.cL ≠ [] → cBuf + x.cL.length ≤ 2 ^ w) hne
    omega
  have hlast_lt_w : (x.F.leaves.length - 1) * x.μ < 2 ^ w := by omega
  have hc_bounds_all : ∀ p < x.F.leaves.length * x.μ,
      1 ≤ x.cL.getD p 0 ∧ x.cL.getD p 0 ≤ x.cCfg.κ := by
    intro p hp
    have hi : p / x.μ < x.F.leaves.length :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)
    have hpeq : p / x.μ * x.μ + p % x.μ = p := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod p x.μ
    have hmem : x.cL.getD p 0 ∈ (x.F.leaves[p / x.μ]'hi).colors := by
      have h := hBufs.cs_getD_mem hi (Nat.mod_lt p hmu_pos)
      rwa [hpeq] at h
    exact (mem_miss.mp (hFi_valid.leaf_colors_miss _ (List.getElem_mem hi) hmem)).1
  have hc_last_bounds : ∀ t < x.μ,
      1 ≤ x.cL.getD ((x.F.leaves.length - 1) * x.μ + t) 0 ∧
      x.cL.getD ((x.F.leaves.length - 1) * x.μ + t) 0 ≤ x.cCfg.κ := fun t ht =>
    hc_bounds_all _ (by omega)
  sep_step; subst hkm1
  sep_step; subst hlastOff
  sep_step from (x.cCfg, x.G, x.χ, x.F.center, (x.F.leaves.length - 1) * x.μ, x.μ, x.cL) with
    htriv0 htriv_pos
  obtain ⟨htriv_iff, htriv_eq⟩ := multiFindTrivialColor_eq hFi_valid hBufs htriv0 htriv_pos
  sep_apply assn_free_two outBuf
  sep_step
  · -- Trivial fan: `0 < vCol`
    have hvCol_pos : 0 < vCol := by wr_omega
    obtain ⟨hF_triv, hvCol_eq⟩ := htriv_eq hvCol_pos
    have hmeta_eq : (vCol, x.F.leaves.length - 1, 1) = multiFanMeta x.G x.cCfg.κ x.χ x.F := by
      simp [multiFanMeta, hF_triv, hvCol_eq]
    sep_step
    sep_step
    sep_step
  · -- Non-trivial fan: `vCol = 0`
    have hvCol_eq0 : vCol = 0 := by wr_omega
    have hF_nt : ¬ x.F.IsTrivial x.G x.cCfg.κ x.χ := htriv_iff.mp hvCol_eq0
    have hseen_bounds : ∀ p < ((x.F.leaves.length - 1) + 1) * x.μ,
        1 ≤ x.cL.getD p 0 ∧ x.cL.getD p 0 < x.cCfg.κ + 1 := by
      intro p hp
      have hp' : p < x.F.leaves.length * x.μ := by
        have h1 : x.F.leaves.length - 1 + 1 = x.F.leaves.length := by omega
        rwa [h1] at hp
      have hb := hc_bounds_all p hp'
      exact ⟨hb.1, by omega⟩
    have hdiv_eq := multiFanBufs_init_div_eq hFi_valid hBufs
    have hmul_le_cL : ((x.F.leaves.length - 1) + 1) * x.μ ≤ x.cL.length := by
      have h1 : x.F.leaves.length - 1 + 1 = x.F.leaves.length := by omega
      rw [h1]; exact hBufs.cs_len
    sep_step from (x.F.leaves.length - 1, x.μ, x.cCfg.κ + 1, x.cL, 0, 0) with hrep0 hrep_pos
    obtain ⟨hbest_eq, hrep_eq, _⟩ := multiFindRepeat_eq hFi_valid hF_nt hBufs hrep0 hrep_pos
    have hmeta_eq : (d0, rep, 0) = multiFanMeta x.G x.cCfg.κ x.χ x.F := by
      simp [multiFanMeta, hF_nt, hbest_eq, hrep_eq,
        multiVizingColor_eq_multiRepeatColor hF_nt,
        multiVizingRepeatIndex_eq_multiRepeatIndex hF_nt]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step

/-- Disjoint branch of `multiPruneStepProg`: compute `multiFanMeta G κ χ F_i = (vCol, repIdx, isTriv)`,
insert `F_i` into `multiFanPoolDS`, and zero `(vBuf, eBuf, pBuf)` and `cBuf`. -/
wram_def multiPruneInsertDisjointProg
    (fComputeMeta fMultiFanIns fZeroBuf3 fZeroBuf1 : ℕ)
    (cH, fpH, metaBuf, ui, alpha, ki, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf, seenColor, outBuf) {
  vCol := fComputeMeta(cH, ui, ki, mu, cBuf, seenColor, outBuf)
  repIdx := mem[outBuf]
  isTriv := mem[outBuf + 1]
  mem[outBuf] := 0
  mem[outBuf + 1] := 0
  fidI := fMultiFanIns(fpH, metaBuf, ui, alpha, ki, vBuf, eBuf, pBuf, vCol, repIdx, isTriv)
  d1 := fZeroBuf3(vBuf, eBuf, pBuf, vCap)
  d2 := fZeroBuf1(cBuf, cCap)
  return 0
}

structure MultiPruneDisjCtx where
  cCfg : ColoringCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  degBound : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  F_i : MultiVizingFan ℕ ℕ
  vCap : ℕ
  cCap : ℕ
  vL : List ℕ
  eL : List ℕ
  pL : List ℕ
  cL : List ℕ

structure MultiPruneDisjPre (x : MultiPruneDisjCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  col_i : x.e_i.color = x.α
  Fi_avoid : x.G.IsMultiUAvoiding x.cCfg.κ x.μ x.χ x.U x.F_i
  Fi_edge : IsMultiVizingFanOfUEdge x.F_i x.e_i
  disj : ∀ F' ∈ x.ℱ, x.F_i.VertexDisjoint F'
  Fi_len_le : x.F_i.leaves.length ≤ x.degBound
  km1_mu_le : (x.F_i.leaves.length - 1) * x.μ ≤ x.degBound
  vL_len : x.vL.length = x.vCap
  eL_len : x.eL.length = x.vCap
  pL_len : x.pL.length = x.vCap
  cL_len : x.cL.length = x.cCap
  bufs : MultiFanBufs x.F_i x.μ x.vL x.eL x.pL x.cL
  pref_empty : ∀ F ∈ x.ℱ, x.pref F = []

def multiPruneInsertDisjointSpec (w : ℕ) : OSpec DictState MultiPruneDisjCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, fpH, metaBuf, x.e_i.center, x.α, x.F_i.leaves.length, x.μ, x.vCap, x.cCap,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        MultiPruneDisjPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref ∅ x.fb x.lb *
      Assn.list vBuf x.vL * Assn.list eBuf x.eL * Assn.list pBuf x.pL *
      Assn.list cBuf x.cL * Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ)
      (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ))
      (fMeta' : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ)
      (pref' : MultiVizingFan ℕ ℕ → List ℕ),
      ⌜args = [cH, fpH, metaBuf, x.e_i.center, x.α, x.F_i.leaves.length, x.μ, x.vCap, x.cCap,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        r = 0 ∧ ds' = ds ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          x.χ x.U (insert x.F_i x.ℱ) fMeta' ∧
        (∀ F ∈ insert x.F_i x.ℱ, pref' F = [])⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G (insert x.F_i x.ℱ) fanMap' fMeta' pref' ∅
        (x.fb + 1) (x.lb + x.degBound) *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap *
      Assn.free cBuf x.cCap * Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2

theorem multiPruneInsertDisjointProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fComputeMeta fMultiFanIns fZeroBuf3 fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiPruneInsertDisjointProg fComputeMeta fMultiFanIns fZeroBuf3 fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hComputeMeta : OMeets (rdictOracle w dp isPriv) w p fComputeMeta
      ((multiComputeMetaSpec w).withCost fun x _ => 95 * x.degBound + 185 * x.μ + 240))
    (hMultiFanIns : OMeets (rdictOracle w dp isPriv) w p fMultiFanIns
      (((multiFanPoolInsertSpec w).withCost fun x _ =>
        195 * x.F.leaves.length + 540).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneInsertDisjointSpec w).withCost fun x _ =>
        290 * x.degBound + 185 * x.μ + 45 * x.vCap + 25 * x.cCap + 920) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hFi_len : x.F_i.leaves.length ≤ x.degBound := hPre.Fi_len_le
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hW : ColoringWordOk w x.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hFi_valid := hPre.Fi_avoid.1
  have hk_pos : 0 < x.F_i.leaves.length := List.length_pos_iff.mpr hFi_valid.nonempty
  have hBufs := hPre.bufs
  have hvL_len := hPre.vL_len; have heL_len := hPre.eL_len
  have hpL_len := hPre.pL_len; have hcL_len := hPre.cL_len
  have hui_eq_c : x.e_i.center = x.F_i.center := hPre.Fi_edge.1.symm
  have hui_lt : x.F_i.center < x.cCfg.n := by
    have h0 := hFi_valid.leaf_edges_mem (x.F_i.leaves[0]'hk_pos) (List.getElem_mem hk_pos)
    exact hPre.ends_lt _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
  have hE_fp : x.G.edges = Finset.range x.fpCfg.m := by rw [hPre.m_eq]; exact hE
  have hFi_fp : FanPoolValidFan x.fpCfg (toPoolFan x.F_i) :=
    toPoolFan_valid_of_isMultiVizingFan hE_fp
      (fun e he v hv => by rw [hPre.n_eq]; exact hPre.ends_lt e he v hv) hFi_valid
  have ⟨hcard_lt, hsum_le⟩ := multiFanPool_capacity_of_disjoint hE_fp hFi_valid
    (fun F' hF' => (hPre.inv.fans_valid F' hF').1.1) hPre.inv.fans_disj hPre.disj
  have hFi_p : x.α = x.F_i.prime := hPre.col_i.symm.trans hPre.Fi_edge.2.1.symm
  have hbuf3 : ∀ (i : ℕ) (hi : i < x.F_i.leaves.length),
      x.vL.getD i 0 = x.F_i.leaves[i].vertex ∧
      x.eL.getD i 0 = x.F_i.leaves[i].edge ∧
      x.pL.getD i 0 = x.F_i.leaves[i].parent :=
    fun i hi => ⟨hBufs.vs_eq i hi, hBufs.es_eq i hi, hBufs.ps_eq i hi⟩
  have hvs_ge : x.F_i.leaves.length ≤ x.vL.length := hBufs.vs_len
  have hes_ge : x.F_i.leaves.length ≤ x.eL.length := hBufs.es_len
  have hps_ge : x.F_i.leaves.length ≤ x.pL.length := hBufs.ps_len
  have hzv : ∀ j, x.vCap ≤ j → j < x.vL.length → x.vL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hze : ∀ j, x.vCap ≤ j → j < x.eL.length → x.eL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hzp : ∀ j, x.vCap ≤ j → j < x.pL.length → x.pL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hzc : ∀ j, x.cCap ≤ j → j < x.cL.length → x.cL.getD j 0 = 0 := fun _ h1 h2 => by omega
  let metaCtx : MultiComputeMetaCtx :=
    ⟨x.cCfg, x.G, x.μ, x.χ, x.F_i, x.degBound, x.vL, x.eL, x.pL, x.cL⟩
  have hkm1_le : (metaCtx.F.leaves.length - 1) * metaCtx.μ ≤ metaCtx.degBound := hPre.km1_mu_le
  rw [hui_eq_c]
  sep_step from metaCtx with hmeta_eq
  dsimp only [metaCtx] at hmeta_eq ⊢
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (assn_free_two outBuf).symm
  rw [hFi_p]
  let insCtx : MultiFanInsertCtx :=
    ⟨x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, ∅, x.fb, x.lb,
     x.F_i, x.vL, x.eL, x.pL, vCol, repIdx, isTriv⟩
  have hins_disj : ∀ F' ∈ insCtx.ℱ, insCtx.F.VertexDisjoint F' := hPre.disj
  sep_step from insCtx
  dsimp only [insCtx] at *
  sep_step from (x.vL, x.eL, x.pL, x.vCap)
  sep_step from (x.cL, x.cCap)
  rw [hvL_len, heL_len, hpL_len, hcL_len, ← hui_eq_c, ← hFi_p]
  sep_apply multiFanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound)
    le_rfl (by omega)
  have hinv' := multiPruneProgInv_step_disjoint hPre.inv hPre.col_i hPre.Fi_avoid hPre.Fi_edge
    hPre.disj
  rw [← hmeta_eq] at hinv'
  have hpref' : ∀ F' ∈ insert x.F_i x.ℱ, Function.update x.pref x.F_i [] F' = [] := by
    intro F' hF'
    rcases Finset.mem_insert.mp hF' with rfl | h'
    · simp
    · by_cases heq : F' = x.F_i
      · subst heq; simp
      · rw [Function.update_of_ne heq]; exact hPre.pref_empty F' h'
  sep_step

/-! ### `multiPruneHitDispatchProg`: dispatch Case 2 vs Case 3 on `hit < ki` -/

/-- Hit branch (`hit < ki`) of `multiPruneStepProg`: zero `cBuf`, look up `(fidJ, posJ)` for
`vBuf[hit]`, and dispatch to Case 2 (`posJ == 0`) or Case 3 (`0 < posJ`). -/
wram_def multiPruneHitDispatchProg
    (fZeroBuf1 fLookupVert fLookupPos fCase2 fCase3 : ℕ)
    (cH, uH, fpH, metaBuf, ui, vi, ei, alpha, vCap, cCap, hit, vBuf, eBuf, pBuf, cBuf) {
  d0 := fZeroBuf1(cBuf, cCap)
  wv := mem[vBuf + hit]
  id2 := fLookupVert(fpH, wv)
  fidJ := id2 - 1
  posJ := fLookupPos(fpH, wv)
  if posJ == 0 {
    d3 := fCase2(cH, uH, fpH, metaBuf, ui, vi, ei, alpha, vCap, hit, fidJ, vBuf, eBuf, pBuf)
    return 0
  } else {
    q := posJ - 1
    d4 := fCase3(cH, uH, fpH, metaBuf, ui, vi, ei, alpha, vCap, hit, fidJ, q, vBuf, eBuf, pBuf)
    return 0
  }
}

structure MultiPruneHitCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  degBound : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  F_i : MultiVizingFan ℕ ℕ
  vCap : ℕ
  cCap : ℕ
  hit : ℕ
  vL : List ℕ
  eL : List ℕ
  pL : List ℕ
  cL : List ℕ

structure MultiPruneHitPre (x : MultiPruneHitCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  vCap_ge : x.degBound ≤ x.vCap
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  Fi_avoid : x.G.IsMultiUAvoiding x.cCfg.κ x.μ x.χ x.U x.F_i
  Fi_edge : IsMultiVizingFanOfUEdge x.F_i x.e_i
  hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices
  hit_lt : x.hit < x.F_i.leaves.length
  hprev : ∀ (r : ℕ) (hr : r < x.hit), ∀ F ∈ x.ℱ, (x.F_i.leaves[r]'(by omega)).vertex ∉ F.vertices
  hhit_mem : ∃ F ∈ x.ℱ, x.F_i.leaves[x.hit].vertex ∈ F.vertices
  Fi_len_le : x.F_i.leaves.length ≤ x.degBound
  vL_len : x.vL.length = x.vCap
  eL_len : x.eL.length = x.vCap
  pL_len : x.pL.length = x.vCap
  cL_len : x.cL.length = x.cCap
  bufs : MultiFanBufs x.F_i x.μ x.vL x.eL x.pL x.cL
  pref_empty : ∀ F ∈ x.ℱ, x.pref F = []

def multiPruneHitDispatchSpec (w : ℕ) : OSpec DictState MultiPruneHitCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, x.vCap, x.cCap, x.hit, vBuf, eBuf, pBuf, cBuf] ∧
        ParDictClean ds ∧
        MultiPruneHitPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref ∅ x.fb x.lb *
      Assn.list vBuf x.vL * Assn.list eBuf x.eL * Assn.list pBuf x.pL * Assn.list cBuf x.cL
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (ℱ' : Finset (MultiVizingFan ℕ ℕ)) (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, x.vCap, x.cCap, x.hit, vBuf, eBuf, pBuf, cBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' ℱ' x.fMeta ∧
        (∀ F ∈ ℱ', x.pref F = [])⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱ' fanMap' x.fMeta x.pref ∅
        (x.fb + 1) (x.lb + x.degBound) *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap * Assn.free cBuf x.cCap

theorem multiPruneHitDispatchProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fZeroBuf1 fLookupVert fLookupPos fCase2 fCase3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiPruneHitDispatchProg fZeroBuf1 fLookupVert fLookupPos fCase2 fCase3))
    (isPriv : ℕ → Bool)
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState))
    (hLookupVert : OMeets (rdictOracle w dp isPriv) w p fLookupVert
      (((fanPoolLookupVertSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hLookupPos : OMeets (rdictOracle w dp isPriv) w p fLookupPos
      (((fanPoolLookupPosSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCase2 : OMeets (rdictOracle w dp isPriv) w p fCase2
      ((multiPruneCase2Spec w).withCost fun x _ =>
        2565 * x.F_i.leaves.length + 125 * x.F_j.leaves.length + 45 * x.vCap + 6450))
    (hCase3 : OMeets (rdictOracle w dp isPriv) w p fCase3
      ((multiPruneCase3Spec w).withCost fun x _ =>
        2565 * x.F_i.leaves.length + 2815 * x.F_j.leaves.length + 45 * x.vCap + 6760)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneHitDispatchSpec w).withCost fun x _ =>
        5380 * x.degBound + 45 * x.vCap + 25 * x.cCap + 6950) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre
  sep_words
  have hFi_len : x.F_i.leaves.length ≤ x.degBound := hPre.Fi_len_le
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hE_fp : x.G.edges = Finset.range x.fpCfg.m := by rw [hPre.m_eq]; exact hE
  have hFi_valid := hPre.Fi_avoid.1
  have hhit_lt := hPre.hit_lt
  have hvCap_i : x.F_i.leaves.length ≤ x.vCap := le_trans hPre.Fi_len_le hPre.vCap_ge
  have hvL_len := hPre.vL_len; have heL_len := hPre.eL_len
  have hpL_len := hPre.pL_len; have hcL_len := hPre.cL_len
  have hBufs := hPre.bufs
  have hzc : ∀ j, x.cCap ≤ j → j < x.cL.length → x.cL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hFi_fp : FanPoolValidFan x.fpCfg (toPoolFan x.F_i) :=
    toPoolFan_valid_of_isMultiVizingFan hE_fp
      (fun e he v hv => by rw [hPre.n_eq]; exact hPre.ends_lt e he v hv) hFi_valid
  have hw_eq : x.vL[x.hit]'(by omega) = x.F_i.leaves[x.hit].vertex := by
    have := hBufs.vs_eq x.hit hhit_lt; rwa [List.getD_eq_getElem x.vL 0 (by omega)] at this
  have hw_lt_fp : x.F_i.leaves[x.hit].vertex < x.fpCfg.n := hFi_fp.2.2.1 _ (by
    rw [toPoolFan_vertices, MultiVizingFan.vertices]; exact List.mem_cons_of_mem _
      (by rw [MultiVizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hhit_lt, rfl⟩))
  have hfan_len_le : ∀ F ∈ x.ℱ, F.leaves.length ≤ x.degBound := by
    intro F hF
    have hV := (hPre.inv.fans_valid F hF).1.1
    have h0 := hV.leaf_edges_mem (F.leaves[0]'(List.length_pos_iff.mpr hV.nonempty)) (List.getElem_mem _)
    have hc_lt : F.center < x.cCfg.n := hPre.ends_lt _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
    have hc_act : F.center ∈ activeVerts x.G x.cCfg.n :=
      mem_activeVerts.mpr ⟨hc_lt, Finset.card_pos.mpr ⟨_,
        Finset.mem_filter.mpr ⟨h0.1, h0.2 ▸ Sym2.mem_mk_left _ _⟩⟩⟩
    exact le_trans (isMultiVizingFan_length_le_deg hV) (hPre.deg_le _ hc_act)
  sep_step from (x.cL, x.cCap)
  rw [hcL_len]
  sep_step; rw [hw_eq] at hwv; subst hwv
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref ∅ x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, ∅, x.fb, x.lb) with
    hid2_0 hid2_pos
  obtain ⟨F_hit, hFhit_mem, hw_in_Fhit⟩ := hPre.hhit_mem
  have hid2_gt0 : 0 < id2 := Nat.pos_of_ne_zero fun h0 =>
    hid2_0.mp h0 (toPoolFan F_hit) (Finset.mem_image_of_mem toPoolFan hFhit_mem)
      (by rwa [toPoolFan_vertices])
  obtain ⟨P_j, hP_map, hP_mem, hw_in_Pj, hfidJ_lt⟩ := hid2_pos hid2_gt0
  have hex_Fj : ∃ F_j, x.fanMap (id2 - 1) = some F_j ∧ toPoolFan F_j = P_j := by
    cases h : x.fanMap (id2 - 1) with
    | none => simp [poolMap, h] at hP_map
    | some F_j => simp [poolMap, h] at hP_map; exact ⟨F_j, rfl, hP_map⟩
  obtain ⟨F_j, hfidJ_some, hPj_eq⟩ := hex_Fj
  have hFj_mem : F_j ∈ x.ℱ := (hM.fan_mem_F (id2 - 1) F_j hfidJ_some).1
  have hFj_len : F_j.leaves.length ≤ x.degBound := hfan_len_le F_j hFj_mem
  sep_step
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, ∅, x.fb, x.lb) with _ _ hpos2_all
  have ⟨hpos2_0, hpos2_pos⟩ := hpos2_all (id2 - 1) P_j hP_map hw_in_Pj
  sep_apply multiFanPoolDS_intro hM
  sep_step
  · -- Case 2: `posJ == 0`
    have hw_c : x.F_i.leaves[x.hit].vertex = F_j.center := by
      have h := hpos2_0.mp (by wr_omega)
      simpa [← hPj_eq, toPoolFan] using h
    let c2Ctx : MultiPruneCase2Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
       x.ℱ, x.fanMap, x.fMeta, x.pref, ∅, x.fb, x.lb, x.e_i, x.F_i, F_j, x.vCap, x.vL, x.eL, x.pL⟩
    have hc2Pre : MultiPruneCase2Pre c2Ctx x.hit (id2 - 1) :=
      ⟨hPre.m_eq, hPre.inv, hPre.nodup, hPre.col_i, hPre.Fi_avoid, hPre.Fi_edge, hPre.hu_not,
       hfidJ_lt, hfidJ_some, hFj_mem, hPre.pref_empty F_j hFj_mem, hhit_lt, hPre.hprev,
       hw_c, hvCap_i, hvL_len, heL_len, hpL_len, fun i hi => ⟨hBufs.es_eq i hi, hBufs.ps_eq i hi⟩⟩
    sep_step from c2Ctx
    dsimp only [c2Ctx] at *
    sep_apply multiFanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound)
      (by omega) (by omega)
    have hpref' : ∀ F' ∈ x.ℱ.erase F_j, x.pref F' = [] := fun F' hF' =>
      hPre.pref_empty F' (Finset.mem_of_mem_erase hF')
    sep_step
  · -- Case 3: `0 < posJ`
    have hpos2_gt0 : 0 < posJ := by wr_omega
    obtain ⟨hq_lt_p, hleaf_jv_p⟩ := hpos2_pos hpos2_gt0
    have hq_lt : posJ - 1 < F_j.leaves.length := by simpa [← hPj_eq] using hq_lt_p
    have hleaf_jv : F_j.leaves[posJ - 1].vertex = x.F_i.leaves[x.hit].vertex := by
      simpa [← hPj_eq, toPoolFan] using hleaf_jv_p
    sep_step
    let c3Ctx : MultiPruneCase3Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
       x.ℱ, x.fanMap, x.fMeta, x.pref, ∅, x.fb, x.lb, x.e_i, x.F_i, F_j, x.vCap, x.vL, x.eL, x.pL⟩
    have hc3Pre : MultiPruneCase3Pre c3Ctx x.hit (id2 - 1) (posJ - 1) :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.deg_ok, hPre.inv, hPre.nodup, hPre.col_i, hPre.Fi_avoid, hPre.Fi_edge,
       hFi_fp, hPre.hu_not, hfidJ_lt, hfidJ_some, hFj_mem, hPre.pref_empty F_j hFj_mem,
       hhit_lt, hq_lt, hPre.hprev, hleaf_jv, hvCap_i, le_trans hFj_len hPre.vCap_ge⟩
    have hbuf3 : ∀ (i : ℕ) (hi : i < c3Ctx.F_i.leaves.length),
        c3Ctx.vL.getD i 0 = c3Ctx.F_i.leaves[i].vertex ∧
        c3Ctx.eL.getD i 0 = c3Ctx.F_i.leaves[i].edge ∧
        c3Ctx.pL.getD i 0 = c3Ctx.F_i.leaves[i].parent :=
      fun i hi => ⟨hBufs.vs_eq i hi, hBufs.es_eq i hi, hBufs.ps_eq i hi⟩
    sep_step from c3Ctx
    dsimp only [c3Ctx] at *
    sep_apply multiFanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound)
      (by omega) (by omega)
    have hpref' : ∀ F' ∈ x.ℱ.erase F_j, x.pref F' = [] := fun F' hF' =>
      hPre.pref_empty F' (Finset.mem_of_mem_erase hF')
    sep_step

/-! ### `multiPruneStepProg`: one iteration of multigraph `Prune-Vizing-Fans` -/

/-- Process one `α`-primed u-edge `e_i = (ui, vi, ei, alpha)` in multigraph `Prune-Vizing-Fans`. -/
wram_def multiPruneStepProg
    (fLookupVert fLookupPos fCase1 fUAvoidMultiFan fFindHit fInsertDisj fHitDispatch : ℕ)
    (cH, uH, fpH, metaBuf, ui, vi, ei, alpha, mu, vCap, cCap,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf) {
  id1 := fLookupVert(fpH, ui)
  if 0 < id1 {
    fidJ := id1 - 1
    posJ := fLookupPos(fpH, ui)
    q := posJ - 1
    d1 := fCase1(cH, uH, fpH, metaBuf, ui, vi, ei, alpha, fidJ, q, vBuf, eBuf, pBuf)
    return 0
  } else {
    ki := fUAvoidMultiFan(cH, uH, ui, vi, ei, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar)
    hit := fFindHit(fpH, ki, vBuf)
    if hit == ki {
      d2 := fInsertDisj(cH, fpH, metaBuf, ui, alpha, ki, mu, vCap, cCap,
        vBuf, eBuf, pBuf, cBuf, seenColor, outBuf)
      return 0
    } else {
      d3 := fHitDispatch(cH, uH, fpH, metaBuf, ui, vi, ei, alpha, vCap, cCap,
        hit, vBuf, eBuf, pBuf, cBuf)
      return 0
    }
  }
}

structure MultiPruneStepCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  μ : ℕ
  α : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  vCap : ℕ
  cCap : ℕ
  qCap : ℕ

structure MultiPruneStepPre (x : MultiPruneStepCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  mode_multi : x.cCfg.mode = .multi
  mult_le : ∀ u v : ℕ, x.G.mult u v ≤ x.μ
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_mu_le : ∀ v < x.cCfg.n, x.G.deg v + x.μ ≤ x.cCfg.κ
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  vCap_ge : x.degBound ≤ x.vCap
  cCap_ge : x.degBound + x.μ ≤ x.cCap
  qCap_ge : x.degBound ≤ x.qCap
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  pref_empty : ∀ F ∈ x.ℱ, x.pref F = []

def multiPruneStepSpec (w : ℕ) : OSpec DictState MultiPruneStepCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, x.μ, x.vCap, x.cCap, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        ParDictClean ds ∧
        MultiPruneStepPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref ∅ x.fb x.lb *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap *
      Assn.free cBuf x.cCap *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.qCap * Assn.free qPar x.qCap * Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (ℱ' : Finset (MultiVizingFan ℕ ℕ)) (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ))
      (fMeta' : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) (pref' : MultiVizingFan ℕ ℕ → List ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, x.μ, x.vCap, x.cCap, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' ℱ' fMeta' ∧
        (∀ F ∈ ℱ', pref' F = [])⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱ' fanMap' fMeta' pref' ∅
        (x.fb + 1) (x.lb + x.degBound) *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap *
      Assn.free cBuf x.cCap *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.qCap * Assn.free qPar x.qCap * Assn.free outBuf 2

theorem multiPruneStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fLookupVert fLookupPos fCase1 fUAvoidMultiFan fFindHit fInsertDisj fHitDispatch : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiPruneStepProg fLookupVert fLookupPos fCase1 fUAvoidMultiFan fFindHit
        fInsertDisj fHitDispatch))
    (isPriv : ℕ → Bool)
    (hLookupVert : OMeets (rdictOracle w dp isPriv) w p fLookupVert
      (((fanPoolLookupVertSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hLookupPos : OMeets (rdictOracle w dp isPriv) w p fLookupPos
      (((fanPoolLookupPosSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCase1 : OMeets (rdictOracle w dp isPriv) w p fCase1
      ((multiPruneCase1Spec w).withCost fun x _ => 2815 * x.F_j.leaves.length + 6450))
    (hUAvoid : OMeets (rdictOracle w dp isPriv) w p fUAvoidMultiFan
      ((uAvoidingMultiVizingFanSpec w).withCost fun (_, _, G, _, _, _, uEdge, mu, _, _, _) _ =>
        1090 * G.deg uEdge.center + 420 * mu + 960))
    (hFindHit : OMeets (rdictOracle w dp isPriv) w p fFindHit
      (((pruneFindHitSpec w).withCost fun x _ => 65 * x.Fi.leaves.length + 35).toOSpec DictState))
    (hInsertDisj : OMeets (rdictOracle w dp isPriv) w p fInsertDisj
      ((multiPruneInsertDisjointSpec w).withCost fun x _ =>
        290 * x.degBound + 185 * x.μ + 45 * x.vCap + 25 * x.cCap + 920))
    (hHitDispatch : OMeets (rdictOracle w dp isPriv) w p fHitDispatch
      ((multiPruneHitDispatchSpec w).withCost fun x _ =>
        5380 * x.degBound + 45 * x.vCap + 25 * x.cCap + 6950)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneStepSpec w).withCost fun x _ =>
        5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 8100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hhei_U : UComponent.edge x.e_i ∈ x.U := hPre.inv.rem_mem x.e_i (List.mem_cons_self ..)
  have hei_val := hPre.inv.sep.1 (.edge x.e_i) hhei_U
  have hui_lt_c : x.e_i.center < x.cCfg.n :=
    hPre.ends_lt _ hei_val.1 _ (hei_val.2.1 ▸ Sym2.mem_mk_left _ _)
  have hui_lt_fp : x.e_i.center < x.fpCfg.n := by rw [hPre.n_eq]; exact hui_lt_c
  have hui_act : x.e_i.center ∈ activeVerts x.G x.cCfg.n :=
    mem_activeVerts.mpr ⟨hui_lt_c, Finset.card_pos.mpr ⟨x.e_i.edge,
      Finset.mem_filter.mpr ⟨hei_val.1, hei_val.2.1 ▸ Sym2.mem_mk_left _ _⟩⟩⟩
  have hdeg_ui : x.G.deg x.e_i.center ≤ x.degBound := hPre.deg_le _ hui_act
  have hfan_len_le : ∀ F ∈ x.ℱ, F.leaves.length ≤ x.degBound := by
    intro F hF
    have hV := (hPre.inv.fans_valid F hF).1.1
    have h0 := hV.leaf_edges_mem (F.leaves[0]'(List.length_pos_iff.mpr hV.nonempty)) (List.getElem_mem _)
    have hc_lt : F.center < x.cCfg.n := hPre.ends_lt _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
    have hc_act : F.center ∈ activeVerts x.G x.cCfg.n :=
      mem_activeVerts.mpr ⟨hc_lt, Finset.card_pos.mpr ⟨_,
        Finset.mem_filter.mpr ⟨h0.1, h0.2 ▸ Sym2.mem_mk_left _ _⟩⟩⟩
    exact le_trans (isMultiVizingFan_length_le_deg hV) (hPre.deg_le _ hc_act)
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref ∅ x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, ∅, x.fb, x.lb) with
    hid1_0 hid1_pos
  sep_step
  · -- Case 1: `0 < id1`
    have hpos : 0 < id1 := by wr_omega
    obtain ⟨P_j, hP_map, hP_mem, hui_in_Pj, hfidJ_lt⟩ := hid1_pos hpos
    have hex_Fj : ∃ F_j, x.fanMap (id1 - 1) = some F_j ∧ toPoolFan F_j = P_j := by
      cases h : x.fanMap (id1 - 1) with
      | none => simp [poolMap, h] at hP_map
      | some F_j => simp [poolMap, h] at hP_map; exact ⟨F_j, rfl, hP_map⟩
    obtain ⟨F_j, hfidJ_some, hPj_eq⟩ := hex_Fj
    have hFj_mem : F_j ∈ x.ℱ := (hM.fan_mem_F (id1 - 1) F_j hfidJ_some).1
    have hFj_len : F_j.leaves.length ≤ x.degBound := hfan_len_le F_j hFj_mem
    have hne_c : x.e_i.center ≠ F_j.center :=
      multi_case1_center_ne hPre.inv hPre.nodup hPre.col_i hFj_mem
    sep_step
    sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, ∅, x.fb, x.lb) with
      _ _ hpos_all
    have ⟨hpos_0, hpos_pos⟩ := hpos_all (id1 - 1) P_j hP_map hui_in_Pj
    have hpos_gt0 : 0 < posJ := Nat.pos_of_ne_zero fun h0 =>
      hne_c (by simpa [← hPj_eq, toPoolFan] using hpos_0.mp h0)
    obtain ⟨hq_lt_p, hleaf_v_p⟩ := hpos_pos hpos_gt0
    have hq_lt : posJ - 1 < F_j.leaves.length := by simpa [← hPj_eq] using hq_lt_p
    have hleaf_v : F_j.leaves[posJ - 1].vertex = x.e_i.center := by
      simpa [← hPj_eq, toPoolFan] using hleaf_v_p
    sep_apply multiFanPoolDS_intro hM
    sep_step
    let c1Ctx : MultiPruneCase1Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
       x.ℱ, x.fanMap, x.fMeta, x.pref, ∅, x.fb, x.lb, x.e_i, F_j, x.vCap⟩
    have hc1Pre : MultiPruneCase1Pre c1Ctx (id1 - 1) (posJ - 1) :=
      ⟨hPre.m_eq, hPre.inv, hPre.nodup, hPre.col_i, hfidJ_lt, hfidJ_some, hFj_mem,
       hPre.pref_empty F_j hFj_mem, hq_lt, hleaf_v, le_trans hFj_len hPre.vCap_ge⟩
    sep_step from c1Ctx
    dsimp only [c1Ctx] at *
    sep_apply multiFanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound)
      (by omega) (by omega)
    have hpref' : ∀ F ∈ x.ℱ.erase F_j, x.pref F = [] := fun F hF =>
      hPre.pref_empty F (Finset.mem_of_mem_erase hF)
    sep_step
  · -- `id1 = 0`: `u_i` is not in any kept fan; build `F_i` via Lemma A.5
    have hid1_eq0 : id1 = 0 := by wr_omega
    have hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices := fun F hF hv =>
      hid1_0.mp hid1_eq0 (toPoolFan F) (Finset.mem_image_of_mem toPoolFan hF)
        (by rwa [toPoolFan_vertices])
    have hmode := hPre.mode_multi
    have hmult := hPre.mult_le
    have hsep := hPre.inv.sep
    have hdeg_mu := hPre.deg_mu_le
    have hvCap_ui : x.G.deg x.e_i.center ≤ x.vCap := le_trans hdeg_ui hPre.vCap_ge
    have hcCap_ui : x.G.deg x.e_i.center + x.μ ≤ x.cCap := by have := hPre.cCap_ge; omega
    have hqCap_ui : x.G.deg x.e_i.center ≤ x.qCap := le_trans hdeg_ui hPre.qCap_ge
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.e_i, x.μ, x.vCap, x.cCap, x.qCap) with
      hFi_avoid hFi_edge hvL_len heL_len hpL_len hcL_len hBufs hkm1_le hki_eq
    subst hki_eq
    have hFi_len : F.leaves.length ≤ x.degBound := by
      have h1 := isMultiVizingFan_length_le_deg hFi_avoid.1
      rw [hFi_edge.1] at h1; exact le_trans h1 hdeg_ui
    have hE_fp : x.G.edges = Finset.range x.fpCfg.m := by rw [hPre.m_eq]; exact hE
    have hFi_fp : FanPoolValidFan x.fpCfg (toPoolFan F) :=
      toPoolFan_valid_of_isMultiVizingFan hE_fp
        (fun e he v hv => by rw [hPre.n_eq]; exact hPre.ends_lt e he v hv) hFi_avoid.1
    let fhCtx : PruneFindHitCtx :=
      ⟨x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, ∅, x.fb, x.lb, toPoolFan F, vL⟩
    have hfh_len : (toPoolFan F).leaves.length ≤ fhCtx.vsL.length := by
      simpa [fhCtx] using hBufs.vs_len
    have hfh_vs : ∀ (i : ℕ) (hi : i < (toPoolFan F).leaves.length),
        fhCtx.vsL.getD i 0 = (toPoolFan F).leaves[i].vertex := fun i hi => by
      simpa [fhCtx, toPoolFan] using hBufs.vs_eq i (by simpa using hi)
    have hlen_pool : F.leaves.length = (toPoolFan F).leaves.length := by simp
    rw [hlen_pool]
    sep_step from fhCtx with hhit_le hhit_prev hhit_mem
    dsimp only [fhCtx] at *
    rw [← hlen_pool] at hhit_le ⊢
    sep_apply multiFanPoolDS_intro hM
    sep_step
    · -- Disjoint branch: `hit == F.leaves.length`
      have hhit_eq : hit = F.leaves.length := by wr_omega
      have hdisj : ∀ F' ∈ x.ℱ, F.VertexDisjoint F' := by
        intro F' hF' v hv hv'
        rw [MultiVizingFan.vertices, List.mem_cons] at hv
        rcases hv with rfl | hvl
        · exact hu_not F' hF' (hFi_edge.1 ▸ hv')
        · rw [MultiVizingFan.leafVertices, List.mem_map] at hvl
          obtain ⟨l, hl, rfl⟩ := hvl
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
          exact hhit_prev r (by simpa using hr) (by omega) (toPoolFan F')
            (Finset.mem_image_of_mem toPoolFan hF') (by rw [toPoolFan_vertices]; simpa [toPoolFan] using hv')
      let disjCtx : MultiPruneDisjCtx :=
        ⟨x.cCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.χ₀, x.U₀, x.processed, x.rem,
         x.χ, x.U, x.ℱ, x.fanMap, x.fMeta, x.pref, x.fb, x.lb, x.e_i, F,
         x.vCap, x.cCap, vL, eL, pL, cL⟩
      have hdisjPre : MultiPruneDisjPre disjCtx :=
        ⟨hPre.n_eq, hPre.m_eq, hPre.ends_lt, hPre.inv, hPre.col_i, hFi_avoid, hFi_edge, hdisj,
         hFi_len, by dsimp only [disjCtx]; omega, hvL_len, heL_len, hpL_len, hcL_len, hBufs, hPre.pref_empty⟩
      sep_step from disjCtx
      dsimp only [disjCtx] at *
      sep_step
    · -- Hit branch: `hit < F.leaves.length`
      have hhit_lt : hit < F.leaves.length := by wr_omega
      have hhit_mem' : ∃ F' ∈ x.ℱ, F.leaves[hit].vertex ∈ F'.vertices := by
        obtain ⟨P, hP_mem, hvP⟩ := hhit_mem (by simpa using hhit_lt)
        simp only [poolSet, Finset.mem_image] at hP_mem
        obtain ⟨F', hF', rfl⟩ := hP_mem
        rw [toPoolFan_vertices] at hvP
        exact ⟨F', hF', by simpa [toPoolFan] using hvP⟩
      have hprev' : ∀ (r : ℕ) (hr : r < hit), ∀ F' ∈ x.ℱ,
          (F.leaves[r]'(by omega)).vertex ∉ F'.vertices := fun r hr F' hF' hv => by
        have h := hhit_prev r (by simp; omega) hr (toPoolFan F')
          (Finset.mem_image_of_mem toPoolFan hF')
        rw [toPoolFan_vertices] at h
        exact h (by simpa [toPoolFan] using hv)
      let hitCtx : MultiPruneHitCtx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.χ₀, x.U₀, x.processed, x.rem,
         x.χ, x.U, x.idMap, x.ℱ, x.fanMap, x.fMeta, x.pref, x.fb, x.lb, x.e_i, F,
         x.vCap, x.cCap, hit, vL, eL, pL, cL⟩
      have hhitPre : MultiPruneHitPre hitCtx :=
        ⟨hPre.n_eq, hPre.m_eq, hPre.ends_lt, hPre.deg_le, hPre.deg_ok, hPre.vCap_ge,
         hPre.inv, hPre.nodup, hPre.col_i, hFi_avoid, hFi_edge, hu_not, hhit_lt, hprev',
         hhit_mem', hFi_len, hvL_len, heL_len, hpL_len, hcL_len, hBufs, hPre.pref_empty⟩
      sep_step from hitCtx
      dsimp only [hitCtx] at *
      sep_step

end Vizing.MultiConstructProg
