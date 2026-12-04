module

public import WordRAM.Sep.Tactic
public import WordRAM.Module
public import Vizing.Bipartite.WhileAnalysis
public import Vizing.Sec3Prog.BipColorViewOps
public import Vizing.Sec3Prog.BipColorViewMiss
public import Vizing.Sec3Prog.Alg1Path
public import Vizing.Sec3Prog.Alg1CopyState

/-!
# One iteration of the Algorithm 1 **while** loop (`Alg1WhileStep`)

Implements Lines 85–107 of Algorithm 1 (`bipartite.tex`, `whileStep` in
`Vizing/Bipartite/Algorithm1.lean`) on `bipBaseFrozen`, `bipView`, and `alg1CopyMem`, split into
four small deterministic (`NoRand`) procedures:

1. `alg1WhileCaseDirect`: Type II edge (`c_u = c_v`), coloring `e` on `bipView` and recording it in
   `C` and `inPhiC`.
2. `alg1CommitFlip`: Type III success, flipping pre-traversed `P_u` and `P_v` via `bipViewFlipBuf`
   and recording `e` in `Φ`, `inPhiC`, and `vInPhi`.
3. `alg1WhileCasePaths`: Type III dispatch — traverses `P_u` and `P_v` up to the remaining step
   budget `remCap - 1`, checks `vInPhi[endU]` and `vInPhi[endV]`, conditionally calls
   `alg1CommitFlip`, and zeros both path buffers via `alg1ZeroPrefix`.
4. `alg1WhileStep`: top-level single step — checks `inPhiC[e]` (Type I), fetches `(u, v)` and
   missing colors `(c_u, c_v)`, dispatches to `alg1WhileCaseDirect` (Type II) or swaps `(u, v)` if
   `c_u = β ∨ c_v = α` and calls `alg1WhileCasePaths` (Type III).

Amortized step cost is paid via `$(stepCred * remCap)` potential so that each step consumes
`stepCred * (remCap - remCap')` credits and telescopes to `O(B)` across an entire bounded copy.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### 1. Core/buffer split of `alg1CopyMem` and pure helpers -/

/-- The copy state minus `bufU`, `bufV`, and `tmp4` (used inside `alg1CommitFlip` while `bufU` and
`bufV` hold traversed alternating paths). -/
def alg1CopyCore (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) : Assn :=
  ⌜ccfg.n = n ∧ ccfg.m = m ∧
    phiL.Nodup ∧ cL.Nodup ∧ Disjoint phiL.toFinset cL.toFinset ∧
    phiL.length + cL.length + remCap ≤ ccfg.capPC ∧
    remCap ≤ ccfg.bufCap ∧ trunc ≤ 1⌝ *
  alg1CopyHdr cs ccfg phiL.length cL.length remCap trunc *
  Assn.list ccfg.vInPhi (vInPhiList G phiL) *
  Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
  Assn.list ccfg.phiArr (edgeNatList phiL ++ List.replicate (ccfg.capPC - phiL.length) 0) *
  Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0)

theorem alg1CopyMem_eq_core (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) :
    alg1CopyMem cs ccfg G phiL cL remCap trunc =
      alg1CopyCore cs ccfg G phiL cL remCap trunc *
      Assn.free ccfg.bufU ccfg.bufCap *
      Assn.free ccfg.bufV ccfg.bufCap *
      Assn.free ccfg.tmp4 4 :=
  rfl

theorem free_four_split (p : ℕ) :
    Assn.free p 4 = (p ↦ 0) * (p + 1 ↦ 0) * Assn.free (p + 2) 2 := by
  simp [Assn.free, Assn.list, mul_assoc]

theorem bipView_le_of_eq' {vh : ℕ} {cfg : BipBaseCfg} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base χ1 χ2 : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {ns : ℕ} (h : χ1 = χ2) :
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ1 missL0 ns ≤
      bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ2 missL0 ns := by
  cases h; exact le_rfl

private theorem bipView_extract_isPartial' (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    bipView vh vcfg G χ_base χ_view missL0 numSets ≤
      ⌜G.IsPartialColoring vcfg.Δ χ_view⌝ * bipView vh vcfg G χ_base χ_view missL0 numSets := by
  intro h c hx
  have hx' := hx
  unfold bipView at hx'
  rw [Assn.iSup_apply] at hx'
  obtain ⟨A, hA⟩ := hx'
  simp only [mul_assoc] at hA
  obtain ⟨h1, h2, c1, c2, _, rfl, rfl, hp, _⟩ := hA
  exact ⟨Heap.empty, h1.union h2, 0, c1 + c2,
    Heap.disjoint_empty_left _, (Heap.empty_union _).symm, (zero_add _).symm,
    Assn.pure_apply.mpr ⟨(Assn.pure_apply.mp hp).1.isPartial_view, rfl, rfl⟩, hx⟩

private theorem nodup_length_succ_le_fin {m : ℕ} {L : List (Fin m)} {e : Fin m}
    (hnd : L.Nodup) (hnot : e ∉ L) : L.length + 1 ≤ m := by
  have hnd' : (e :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hle := hnd'.length_le_card
  simp only [List.length_cons, Fintype.card_fin] at hle
  exact hle

theorem vInPhi_zero_iff_no_end {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {phiL : List (Fin m)} (w : Fin n) :
    (vInPhiList G phiL)[w.1]'(by simp) = 0 ↔ ∀ f ∈ phiL.toFinset, w ∉ G.ends f := by
  rw [getElem_vInPhiList G phiL w.1 w.2]
  constructor
  · intro h f hf hmem
    have hfL : f ∈ phiL := List.mem_toFinset.mp hf
    have hex : ∃ e ∈ phiL, (⟨w.1, w.2⟩ : Fin n) ∈ G.ends e := ⟨f, hfL, hmem⟩
    rw [ite_eq_left hex] at h
    omega
  · intro h
    have hno : ¬ ∃ e ∈ phiL, (⟨w.1, w.2⟩ : Fin n) ∈ G.ends e := by
      rintro ⟨e, he, hmem⟩
      exact h e (List.mem_toFinset.mpr he) hmem
    exact ite_eq_right hno

theorem inPhiC_zero_iff_not_mem {m : ℕ} {phiL cL : List (Fin m)} (e : Fin m) :
    (inPhiCList m phiL cL)[e.1]'(by simp) = 0 ↔ e ∉ phiL.toFinset ∪ cL.toFinset := by
  rw [getElem_inPhiCList m phiL cL e.1 e.2]
  simp only [Finset.mem_union, List.mem_toFinset, not_or]
  constructor
  · intro h
    by_contra hmem
    push Not at hmem
    have hor : (⟨e.1, e.2⟩ : Fin m) ∈ phiL ∨ (⟨e.1, e.2⟩ : Fin m) ∈ cL := by
      by_cases hp : e ∈ phiL
      · exact Or.inl hp
      · exact Or.inr (hmem hp)
    rw [ite_eq_left hor] at h
    omega
  · rintro ⟨hp, hc⟩
    have hno : ¬ ((⟨e.1, e.2⟩ : Fin m) ∈ phiL ∨ (⟨e.1, e.2⟩ : Fin m) ∈ cL) := by
      rintro (h | h)
      · exact hp h
      · exact hc h
    exact ite_eq_right hno

/-! ### 2. Type II direct coloring (`alg1WhileCaseDirect`) -/

/-- Type II case (`c_u = c_v = c`): color edge `e` with `c` on `bipView`, append `e` to `cArr`,
mark `inPhiC[e] := 1`, and decrement `remCap`. -/
wram_def alg1WhileCaseDirect (fViewSet : ℕ) (bh, vh, cs, e, c) {
  inPhiC := mem[cs + 1]
  cArr := mem[cs + 3]
  tmp4 := mem[cs + 6]
  lenC := mem[cs + 8]
  remCap := mem[cs + 9]
  tmp2 := tmp4 + 2
  r := fViewSet(bh, vh, e, c, tmp2)
  mem[cArr + lenC] := e
  mem[inPhiC + e] := 1
  mem[cs + 8] := lenC + 1
  mem[cs + 9] := remCap - 1
  return 0
}

/-- Bundled input for `alg1WhileCaseDirect`. -/
structure Alg1DirectData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  ccfg : Alg1CopyCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  phiL : List (Fin cfg.m)
  cL : List (Fin cfg.m)
  remCap : ℕ
  e : Fin cfg.m
  c : ℕ

def alg1WhileCaseDirectSpec : Spec Alg1DirectData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    ⌜args = [bh, vh, cs, D.e.1, D.c] ∧
      1 ≤ D.remCap ∧ D.numSets + 2 ≤ D.vcfg.cap ∧
      D.c ∈ Finset.Icc 1 D.cfg.Δ ∧
      D.e ∉ D.phiL.toFinset ∪ D.cL.toFinset ∧
      D.χ_view D.e = none ∧
      ∀ w ∈ D.G.ends D.e, D.c ∈ D.G.miss D.cfg.Δ D.χ_view w⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyMem cs D.ccfg D.G D.phiL D.cL D.remCap 0
  post := fun D args v => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ) (numSets' : ℕ),
    ⌜args = [bh, vh, cs, D.e.1, D.c] ∧ v = 0 ∧ numSets' ≤ D.numSets + 2⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
      (Function.update D.χ_view D.e (some D.c)) D.missL0 numSets' *
    alg1CopyMem cs D.ccfg D.G D.phiL (D.cL ++ [D.e]) (D.remCap - 1) 0

theorem alg1WhileCaseDirect_meets {w : ℕ} {p : Program} {f fViewSet FSet : ℕ}
    (hp : p.procs[f]? = some (alg1WhileCaseDirect fViewSet))
    (hSet : Meets w p fViewSet (bipViewSetColorSpec.withCost fun _ _ => FSet)) :
    Meets w p f (alg1WhileCaseDirectSpec.withCost fun _ _ => FSet + 120) := by
  sep_enter D with hrem hns hc henot huncol hmiss
  sep_apply (alg1CopyMem_unfold cs D.ccfg D.G D.phiL D.cL D.remCap 0).le
  unfold alg1CopyHdr
  have htmp4_list : Assn.free D.ccfg.tmp4 4 = Assn.list D.ccfg.tmp4 (List.replicate 4 0) := rfl
  have htmp4_s := free_four_split D.ccfg.tmp4
  sep_apply htmp4_list.le
  sep_words
  sep_apply htmp4_list.symm.le
  sep_apply htmp4_s.le
  have htmp4_4 : D.ccfg.tmp4 + 4 ≤ 2 ^ w := by
    have := hwords_15 (by simp : List.replicate 4 0 ≠ [])
    simpa using this
  have hc_bounds := Finset.mem_Icc.mp hc
  have hc_pos : D.c ≠ 0 := by omega
  have he_not_phi : D.e ∉ D.phiL := fun h => henot (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
  have he_not_c : D.e ∉ D.cL := fun h => henot (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hlenC_lt : D.cL.length < D.ccfg.capPC := by omega
  have hlenC1_w : D.cL.length + 1 < 2 ^ w := by
    have := nodup_length_succ_le_fin h_3 he_not_c
    omega
  have hpre_set : ∃ he : D.e.1 < D.cfg.m,
      0 < D.c → ∀ w ∈ D.G.ends ⟨D.e.1, he⟩,
        D.c ∈ D.G.miss D.cfg.Δ (Function.update D.χ_view ⟨D.e.1, he⟩ none) w := by
    refine ⟨D.e.2, fun _ w hw => ?_⟩
    have hfin : (⟨D.e.1, D.e.2⟩ : Fin D.cfg.m) = D.e := rfl
    have hupd_self : Function.update D.χ_view D.e none = D.χ_view :=
      Function.update_eq_self_iff.mpr huncol.symm
    rw [hfin, hupd_self]
    exact hmiss w hw
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hinPhiC hcArr htmp4 hlenC hremCap
  subst hinPhiC hcArr htmp4 hlenC hremCap
  sep_step
  sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets⟩ :
    Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) with hns' hupd_all
  have hupd : χ_view' = Function.update D.χ_view D.e (some D.c) := by
    have h1 := hupd_all D.e.2
    simp only [hc_pos, ↓reduceIte] at h1
    exact h1
  sep_apply bipView_le_of_eq' hupd
  have he_lt_in : D.e.1 < (inPhiCList D.cfg.m D.phiL D.cL).length := by simp [D.e.2]
  have hc_lt_buf : D.cL.length < (edgeNatList D.cL ++ List.replicate (D.ccfg.capPC - D.cL.length) 0).length := by
    simp; omega
  have hc_set := edgeBuf_set_append D.cL D.ccfg.capPC D.e hlenC_lt
  have hin_set := inPhiCList_set_append_c D.cfg.m D.phiL D.cL D.e
  sep_run
  unfold alg1CopyMem alg1CopyHdr
  rw [htmp4_s, hc_set, hin_set]
  dsimp only [List.set, List.length_append, List.length_singleton]
  have hnodup_c' : (D.cL ++ [D.e]).Nodup :=
    List.nodup_append.mpr ⟨h_3, List.nodup_singleton _, fun x hx y hy hxy =>
      he_not_c (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
  have hdisj' : Disjoint D.phiL.toFinset (D.cL ++ [D.e]).toFinset := by
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
    refine Finset.disjoint_union_right.mpr ⟨h_4, ?_⟩
    rw [Finset.disjoint_insert_right]
    exact ⟨by rwa [List.mem_toFinset], Finset.disjoint_empty_right _⟩
  sep_entail

theorem alg1WhileCaseDirect_meetsO {w : ℕ} {p : Program} {f fViewSet : ℕ}
    (hp : p.procs[f]? = some (alg1WhileCaseDirect fViewSet))
    (hSet : MeetsO w p fViewSet bipViewSetColorSpec fun _ _ => 1) :
    MeetsO w p f alg1WhileCaseDirectSpec fun _ _ => 1 := by
  obtain ⟨K, hK⟩ := hSet
  exact MeetsO.of_meets (alg1WhileCaseDirect_meets (FSet := K * 1) hp hK)
    ⟨K + 120, fun _ => by dsimp only; omega⟩

/-! ### 3. Type III path flip and `Φ` update (`alg1CommitFlip`) -/

/-- Flip the two pre-traversed maximal alternating paths `P_u` (in `bufU[0..lU-1]`) and `P_v` (in
`bufV[0..lV-1]`) on `bipView`, then append `e` to `phiArr` and mark `inPhiC[e]`, `vInPhi[u]`,
`vInPhi[v]`. Leaves `bufU` and `bufV` intact for the caller to zero. -/
wram_def alg1CommitFlip (fFlip : ℕ) (bh, vh, cs, e, u, v, cu, cv, α, β, lU, lV) {
  vInPhi := mem[cs]
  inPhiC := mem[cs + 1]
  phiArr := mem[cs + 2]
  bufU := mem[cs + 4]
  bufV := mem[cs + 5]
  tmp4 := mem[cs + 6]
  lenPhi := mem[cs + 7]
  tmp2 := tmp4 + 2
  r := fFlip(bh, vh, bufU, lU, cu, α, tmp2)
  r := fFlip(bh, vh, bufV, lV, cv, β, tmp2)
  mem[phiArr + lenPhi] := e
  mem[cs + 7] := lenPhi + 1
  mem[inPhiC + e] := 1
  mem[vInPhi + u] := 1
  mem[vInPhi + v] := 1
  return 0
}

/-- Bundled input for `alg1CommitFlip`. -/
structure Alg1CommitFlipData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  ccfg : Alg1CopyCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  phiL : List (Fin cfg.m)
  cL : List (Fin cfg.m)
  remCap' : ℕ
  e : Fin cfg.m
  u : Fin cfg.n
  v : Fin cfg.n
  cu : ℕ
  cv : ℕ
  α : ℕ
  β : ℕ

/-- Total path length `|P_u| + |P_v|` flipped by `alg1CommitFlip`. -/
noncomputable def commitFlipLen (D : Alg1CommitFlipData) : ℕ :=
  (D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u).length +
  (D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v).length

def alg1CommitFlipSpec : Spec Alg1CommitFlipData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β, Pu.length, Pv.length] ∧
      D.G.ends D.e = s(D.u, D.v) ∧
      D.cu ∈ D.G.miss D.cfg.Δ D.χ_view D.u ∧
      D.cv ∈ D.G.miss D.cfg.Δ D.χ_view D.v ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧
      D.α ≠ D.β ∧ D.cu ≠ D.cv ∧ D.cu ≠ D.β ∧ D.cv ≠ D.α ∧
      D.e ∉ D.phiL.toFinset ∪ D.cL.toFinset ∧
      D.phiL.length + D.cL.length + 1 + D.remCap' ≤ D.ccfg.capPC ∧
      D.numSets + 4 * Pu.length + 4 * Pv.length ≤ D.vcfg.cap ∧
      Pu.length ≤ D.ccfg.bufCap ∧ Pv.length ≤ D.ccfg.bufCap⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyCore cs D.ccfg D.G D.phiL D.cL D.remCap' 0 *
    Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) *
    Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) *
    Assn.free (D.ccfg.tmp4 + 2) 2
  post := fun D args ret => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ) (numSets' : ℕ),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
    let χ₁ := flipPath D.χ_view D.cu D.α Pu
    let χ₂ := flipPath χ₁ D.cv D.β Pv
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β, Pu.length, Pv.length] ∧
      ret = 0 ∧ numSets' ≤ D.numSets + 4 * Pu.length + 4 * Pv.length⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ₂ D.missL0 numSets' *
    alg1CopyCore cs D.ccfg D.G (D.phiL ++ [D.e]) D.cL D.remCap' 0 *
    Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) *
    Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) *
    Assn.free (D.ccfg.tmp4 + 2) 2

theorem alg1CommitFlip_meets {w : ℕ} {p : Program} {f fFlip KFlip : ℕ}
    (hp : p.procs[f]? = some (alg1CommitFlip fFlip))
    (hFlip : Meets w p fFlip (bipViewFlipBufSpec.withCost fun D _ => KFlip * (flipPathLen D + 1))) :
    Meets w p f (alg1CommitFlipSpec.withCost fun D _ =>
      KFlip * (commitFlipLen D + 2) + 160) := by
  sep_enter D with hends hcu hcv hα hβ hαβ hne_c hcu_ne_β hcv_ne_α henot hpc_le hns_cap hbu hbv
  unfold alg1CopyCore alg1CopyHdr
  sep_apply bipView_extract_isPartial' vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets
  have hpart : D.G.IsPartialColoring D.cfg.Δ D.χ_view := by assumption
  have htmp2_list : Assn.free (D.ccfg.tmp4 + 2) 2 = Assn.list (D.ccfg.tmp4 + 2) (List.replicate 2 0) := rfl
  sep_apply htmp2_list.le
  sep_words
  sep_apply htmp2_list.symm.le
  have htmp4_2 : D.ccfg.tmp4 + 2 < 2 ^ w := by
    have := hwords_17 (by simp : List.replicate 2 0 ≠ [])
    simp only [List.length_replicate] at this
    omega
  set Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
  set Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
  set χ₁ := flipPath D.χ_view D.cu D.α Pu
  set χ₂ := flipPath χ₁ D.cv D.β Pv
  have hcu_Icc : D.cu ∈ Finset.Icc 1 D.cfg.Δ := Finset.mem_Icc.mpr (mem_miss.mp hcu).1
  have hcv_Icc : D.cv ∈ Finset.Icc 1 D.cfg.Δ := Finset.mem_Icc.mpr (mem_miss.mp hcv).1
  have hPu := D.G.maxAltPath_spec hpart hcu_Icc hα (Or.inl hcu)
  have hPv := D.G.maxAltPath_spec hpart hcv_Icc hβ (Or.inl hcv)
  have hpart₁ : D.G.IsPartialColoring D.cfg.Δ χ₁ := hPu.flipPath_isPartialColoring hpart hcu_Icc hα
  have hPv₁ : D.G.IsMaxAltPathFrom D.cfg.Δ χ₁ D.cv D.β D.v
      (D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v) Pv :=
    hPv.of_flipPath_disjoint_colors hne_c.symm hcv_ne_α hcu_ne_β.symm hαβ.symm Pu
  have hPv₁_eq : D.G.maxAltPath D.cfg.Δ χ₁ D.cv D.β D.v = Pv :=
    (D.G.maxAltPath_eq_of_isMaxAltPathFrom hpart₁ hPv₁).1
  have hcv₁ : D.cv ∈ D.G.miss D.cfg.Δ χ₁ D.v :=
    (mem_miss_flipPath_of_ne hne_c.symm hcv_ne_α Pu D.v).mpr hcv
  have he_not_phi : D.e ∉ D.phiL := fun h => henot (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
  have he_not_c : D.e ∉ D.cL := fun h => henot (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hlenPhi_lt : D.phiL.length < D.ccfg.capPC := by omega
  have hlenPhi1_w : D.phiL.length + 1 < 2 ^ w := by
    have := nodup_length_succ_le_fin h_2 he_not_phi
    omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hvInPhi hinPhiC hphiArr hbufU hbufV htmp4 hlenPhi
  subst hvInPhi hinPhiC hphiArr hbufU hbufV htmp4 hlenPhi
  sep_step
  -- Flip 1: `Pu` with `(cu, α)`
  set DU : BipViewFlipData :=
    ⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
      D.u.1, D.cu, D.α, List.replicate (D.ccfg.bufCap - Pu.length) 0⟩
  have hflU : flipPathLen DU = Pu.length := by unfold flipPathLen DU; rw [dite_eq_left D.u.2]
  have hcapU : DU.numSets + 4 * flipPathLen DU ≤ DU.vcfg.cap := by dsimp only [DU]; rw [hflU]; omega
  have hpreU : ∃ hx : DU.x0 < DU.cfg.n, DU.c1 ∈ DU.G.miss DU.cfg.Δ DU.χ_view ⟨DU.x0, hx⟩ :=
    ⟨D.u.2, hcu⟩
  have hbufU_spec : ∀ hx : DU.x0 < DU.cfg.n,
      edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0 =
        edgeNatList (DU.G.maxAltPath DU.cfg.Δ DU.χ_view DU.c1 DU.c2 ⟨DU.x0, hx⟩) ++ DU.bufTail := by
    intro _; rfl
  sep_step from DU with hflU' hns1 hχ1_all hbufU_post
  have hχ1_eq : χ_view' = χ₁ := hχ1_all D.u.2
  sep_apply bipView_le_of_eq' hχ1_eq
  sep_apply (show Assn.list D.ccfg.bufU buf =
      Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) by
    exact congrArg (Assn.list D.ccfg.bufU) (hbufU_post D.u.2)).le
  -- Flip 2: `Pv` with `(cv, β)` on `χ₁`
  set DV : BipViewFlipData :=
    ⟨D.cfg, D.vcfg, D.G, D.χ_base, χ₁, D.missL0, numSets',
      D.v.1, D.cv, D.β, List.replicate (D.ccfg.bufCap - Pv.length) 0⟩
  have hflV : flipPathLen DV = Pv.length := by
    unfold flipPathLen DV; rw [dite_eq_left D.v.2, hPv₁_eq]
  have hcapV : DV.numSets + 4 * flipPathLen DV ≤ DV.vcfg.cap := by
    dsimp only [DV]; rw [hflV]; dsimp only [DU] at hns1; rw [hflU] at hns1; omega
  have hpreV : ∃ hx : DV.x0 < DV.cfg.n, DV.c1 ∈ DV.G.miss DV.cfg.Δ DV.χ_view ⟨DV.x0, hx⟩ :=
    ⟨D.v.2, hcv₁⟩
  have hbufV_spec : ∀ hx : DV.x0 < DV.cfg.n,
      edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0 =
        edgeNatList (DV.G.maxAltPath DV.cfg.Δ DV.χ_view DV.c1 DV.c2 ⟨DV.x0, hx⟩) ++ DV.bufTail := by
    intro _; dsimp only [DV]; rw [hPv₁_eq]
  sep_step from DV with hflV' hns2 hχ2_all hbufV_post
  have hχ2_eq : χ_view'_1 = χ₂ := by
    have h1 := hχ2_all D.v.2
    dsimp only [DV] at h1
    rwa [hPv₁_eq] at h1
  sep_apply bipView_le_of_eq' hχ2_eq
  sep_apply (show Assn.list D.ccfg.bufV buf_1 =
      Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) by
    have h1 := hbufV_post D.v.2
    dsimp only [DV] at h1
    rw [hPv₁_eq] at h1
    exact congrArg (Assn.list D.ccfg.bufV) h1).le
  have hphi_lt_buf : D.phiL.length < (edgeNatList D.phiL ++ List.replicate (D.ccfg.capPC - D.phiL.length) 0).length := by
    simp; omega
  have he_lt_in : D.e.1 < (inPhiCList D.cfg.m D.phiL D.cL).length := by simp [D.e.2]
  have hu_lt_v : D.u.1 < (vInPhiList D.G D.phiL).length := by simp [D.u.2]
  have hv_lt_v : D.v.1 < ((vInPhiList D.G D.phiL).set D.u.1 1).length := by simp [D.v.2]
  have hphi_set := edgeBuf_set_append D.phiL D.ccfg.capPC D.e hlenPhi_lt
  have hin_set := inPhiCList_set_append_phi D.cfg.m D.phiL D.cL D.e
  have hv_set := vInPhiList_set_append D.G D.phiL hends
  sep_run
  unfold alg1CopyCore alg1CopyHdr
  rw [hphi_set, hin_set, hv_set]
  dsimp only [List.set, List.length_append, List.length_singleton]
  have hnodup_p' : (D.phiL ++ [D.e]).Nodup :=
    List.nodup_append.mpr ⟨h_2, List.nodup_singleton _, fun x hx y hy hxy =>
      he_not_phi (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
  have hdisj' : Disjoint (D.phiL ++ [D.e]).toFinset D.cL.toFinset := by
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
    refine Finset.disjoint_union_left.mpr ⟨h_4, ?_⟩
    rw [Finset.disjoint_insert_left]
    exact ⟨by rwa [List.mem_toFinset], Finset.disjoint_empty_left _⟩
  sep_entail
  · have hsum : (commitFlipLen D : ℤ) + 2 = (↑(flipPathLen DU) + 1) + (↑(flipPathLen DV) + 1) := by
      unfold commitFlipLen; rw [hflU, hflV]; push_cast; ring
    have hmul : (KFlip : ℤ) * (↑(commitFlipLen D) + 2) =
        ↑KFlip * (↑(flipPathLen DU) + 1) + ↑KFlip * (↑(flipPathLen DV) + 1) := by
      rw [hsum]; ring
    push_cast at hmul ⊢
    linarith only [hmul]
  · dsimp only [DU, DV] at hns1 hns2
    rw [hflU] at hns1; rw [hflV] at hns2; omega

theorem alg1CommitFlip_meetsO {w : ℕ} {p : Program} {f fFlip : ℕ}
    (hp : p.procs[f]? = some (alg1CommitFlip fFlip))
    (hFlip : MeetsO w p fFlip bipViewFlipBufSpec fun D _ => flipPathLen D + 1) :
    MeetsO w p f alg1CommitFlipSpec fun D _ => commitFlipLen D + 1 := by
  obtain ⟨K, hK⟩ := hFlip
  exact MeetsO.of_meets (alg1CommitFlip_meets (KFlip := K) hp hK)
    ⟨2 * K + 160, fun D => by dsimp only; wr_nlinarith⟩

/-! ### 4. Type III path traversal, Φ-endpoint check, flip commit, and buffer zeroing -/

/-- Check whether either alternating-path endpoint `endU, endV` already belongs to `V(Φ)`;
if neither does, call `fCommitFlip` to flip both paths and insert `e` into `Φ`. -/
wram_def alg1WhileCheckHit (fCommitFlip : ℕ)
    (bh, vh, cs, e, u, v, cu, cv, α, β, lU, lV, endU, endV) {
  vInPhi := mem[cs]
  bU := mem[vInPhi + endU]
  bV := mem[vInPhi + endV]
  if bU == 0 {
    if bV == 0 {
      r := fCommitFlip(bh, vh, cs, e, u, v, cu, cv, α, β, lU, lV)
      return 0
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- Specification of `alg1WhileCheckHit`: operates on `alg1CopyCore` plus populated `bufU`, `bufV`. -/
def alg1WhileCheckHitSpec : Spec Alg1CommitFlipData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
    let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
    let endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β,
        Pu.length, Pv.length, endU.1, endV.1] ∧
      D.numSets + 4 * (Pu.length + Pv.length + 1) ≤ D.vcfg.cap ∧
      D.phiL.length + D.cL.length + 1 + D.remCap' ≤ D.ccfg.capPC ∧
      Pu.length ≤ D.ccfg.bufCap ∧ Pv.length ≤ D.ccfg.bufCap ∧
      D.G.ends D.e = s(D.u, D.v) ∧
      D.cu ∈ D.G.miss D.cfg.Δ D.χ_view D.u ∧
      D.cv ∈ D.G.miss D.cfg.Δ D.χ_view D.v ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧
      D.α ≠ D.β ∧ D.cu ≠ D.cv ∧ D.cu ≠ D.β ∧ D.cv ≠ D.α ∧
      D.e ∉ D.phiL.toFinset ∪ D.cL.toFinset⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyCore cs D.ccfg D.G D.phiL D.cL D.remCap' 0 *
    Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) *
    Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) *
    Assn.free (D.ccfg.tmp4 + 2) 2
  post := fun D args ret => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ) (χ_view' : Fin D.cfg.m → Option ℕ)
      (numSets' : ℕ) (phiL' : List (Fin D.cfg.m)),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
    let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
    let endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
    let hitPhi := (∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
                  (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f)
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β,
        Pu.length, Pv.length, endU.1, endV.1] ∧
      ret = 0 ∧
      numSets' ≤ D.numSets + 4 * (Pu.length + Pv.length) ∧
      phiL'.length ≤ D.phiL.length + 1 ∧
      (hitPhi → χ_view' = D.χ_view ∧ phiL' = D.phiL) ∧
      (¬ hitPhi →
        χ_view' = flipPath (flipPath D.χ_view D.cu D.α Pu) D.cv D.β Pv ∧
        phiL' = D.phiL ++ [D.e])⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_view' D.missL0 numSets' *
    alg1CopyCore cs D.ccfg D.G phiL' D.cL D.remCap' 0 *
    Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) *
    Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) *
    Assn.free (D.ccfg.tmp4 + 2) 2

theorem alg1WhileCheckHit_meets {w : ℕ} {p : Program} {f fCommitFlip KCF : ℕ}
    (hp : p.procs[f]? = some (alg1WhileCheckHit fCommitFlip))
    (hCF : Meets w p fCommitFlip (alg1CommitFlipSpec.withCost fun D _ => KCF * (commitFlipLen D + 1))) :
    Meets w p f (alg1WhileCheckHitSpec.withCost fun D _ => KCF * (commitFlipLen D + 1) + 40) := by
  sep_enter D with hns hcap hPu_buf hPv_buf hends hcu hcv hα hβ hαβ hne hcuβ hcvα henot
  set Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
  set endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
  set Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
  set endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
  unfold alg1CopyCore alg1CopyHdr
  sep_words
  have hendU_lt : endU.1 < (vInPhiList D.G D.phiL).length := by simp [endU.2]
  have hendV_lt : endV.1 < (vInPhiList D.G D.phiL).length := by simp [endV.2]
  sep_step
  simp only [List.getElem_cons_zero] at hvInPhi
  subst hvInPhi
  sep_step; sep_step
  sep_step
  · -- `bU == 0`
    sep_step
    · -- `bU == 0 ∧ bV == 0`: no hit, call `fCommitFlip`
      have hnoU : ∀ f ∈ D.phiL.toFinset, endU ∉ D.G.ends f :=
        (vInPhi_zero_iff_no_end endU).mp (by rw [← hbU]; exact hcond)
      have hnoV : ∀ f ∈ D.phiL.toFinset, endV ∉ D.G.ends f :=
        (vInPhi_zero_iff_no_end endV).mp (by rw [← hbV]; exact hcond_1)
      have hnot_hit : ¬ ((∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
          (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f)) := by
        rintro (⟨f, hf, hm⟩ | ⟨f, hf, hm⟩)
        · exact hnoU f hf hm
        · exact hnoV f hf hm
      have hcore :
          Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
            D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, D.remCap', 0, 0] *
          Assn.list D.ccfg.vInPhi (vInPhiList D.G D.phiL) *
          Assn.list D.ccfg.inPhiC (inPhiCList D.cfg.m D.phiL D.cL) *
          Assn.list D.ccfg.phiArr (edgeNatList D.phiL ++ List.replicate (D.ccfg.capPC - D.phiL.length) 0) *
          Assn.list D.ccfg.cArr (edgeNatList D.cL ++ List.replicate (D.ccfg.capPC - D.cL.length) 0) ≤
          alg1CopyCore cs D.ccfg D.G D.phiL D.cL D.remCap' 0 := by
        unfold alg1CopyCore alg1CopyHdr; sep_entail
      sep_apply hcore
      have hns_cf : D.numSets + 4 * Pu.length + 4 * Pv.length ≤ D.vcfg.cap := by omega
      sep_step from D with hns_cf'
      sep_run
      intro hh; exact absurd hh hnot_hit
    · -- `bU == 0 ∧ bV ≠ 0`: `endV` hits `Φ`
      have hhit : (∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
          (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f) := by
        right; by_contra hno; push Not at hno
        have h0 := (vInPhi_zero_iff_no_end endV).mpr hno
        rw [← hbV] at h0; exact hcond_1 h0
      sep_run
      unfold alg1CopyCore alg1CopyHdr
      sep_entail
      intro hnh; exact absurd hhit hnh
  · -- `bU ≠ 0`: `endU` hits `Φ`
    have hhit : (∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
        (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f) := by
      left; by_contra hno; push Not at hno
      have h0 := (vInPhi_zero_iff_no_end endU).mpr hno
      rw [← hbU] at h0; exact hcond h0
    sep_run
    unfold alg1CopyCore alg1CopyHdr
    sep_entail
    intro hnh; exact absurd hhit hnh

theorem alg1WhileCheckHit_meetsO {w : ℕ} {p : Program} {f fCommitFlip : ℕ}
    (hp : p.procs[f]? = some (alg1WhileCheckHit fCommitFlip))
    (hCF : MeetsO w p fCommitFlip alg1CommitFlipSpec fun D _ => commitFlipLen D + 1) :
    MeetsO w p f alg1WhileCheckHitSpec fun D _ => commitFlipLen D + 1 := by
  obtain ⟨K, hK⟩ := hCF
  exact MeetsO.of_meets (alg1WhileCheckHit_meets (KCF := K) hp hK)
    ⟨K + 40, fun D => by dsimp only; wr_nlinarith⟩

/-- Bundled input for Type III path traversal (`alg1WhileCasePathV` and `alg1WhileCasePaths`). -/
structure Alg1PathsData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  ccfg : Alg1CopyCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  phiL : List (Fin cfg.m)
  cL : List (Fin cfg.m)
  remCap : ℕ
  e : Fin cfg.m
  u : Fin cfg.n
  v : Fin cfg.n
  cu : ℕ
  cv : ℕ
  α : ℕ
  β : ℕ

/-- Zero both path buffers `bufU[0..lU-1]` and `bufV[0..lV-1]` using `fZero`. -/
wram_def alg1ZeroBothBufs (fZero : ℕ) (bufU, lU, bufV, lV) {
  r := fZero(bufU, lU)
  r := fZero(bufV, lV)
  return 0
}

/-- Specification of `alg1ZeroBothBufs`. -/
def alg1ZeroBothBufsSpec : Spec ((List ℕ × ℕ) × (List ℕ × ℕ)) where
  pre := fun x args => ⨆ (aU : ℕ) (aV : ℕ),
    ⌜args = [aU, x.1.1.length, aV, x.2.1.length]⌝ *
    Assn.list aU (x.1.1 ++ List.replicate x.1.2 0) *
    Assn.list aV (x.2.1 ++ List.replicate x.2.2 0)
  post := fun x args ret => ⨆ (aU : ℕ) (aV : ℕ),
    ⌜args = [aU, x.1.1.length, aV, x.2.1.length] ∧ ret = 0⌝ *
    Assn.free aU (x.1.1.length + x.1.2) *
    Assn.free aV (x.2.1.length + x.2.2)

theorem alg1ZeroBothBufs_meets {w : ℕ} {p : Program} {f fZero KZero : ℕ}
    (hp : p.procs[f]? = some (alg1ZeroBothBufs fZero))
    (hZero : Meets w p fZero (alg1ZeroPrefixSpec.withCost fun x _ => KZero * (x.1.length + 1))) :
    Meets w p f (alg1ZeroBothBufsSpec.withCost fun x _ =>
      KZero * (x.1.1.length + 1) + KZero * (x.2.1.length + 1) + 20) := by
  sep_enter x
  sep_step from x.1
  sep_step from x.2
  sep_run

/-- Non-truncated finish of Type III: store `rem3`, check `Φ` endpoints / conditionally commit
flips via `fCheckHit`, and zero both `bufU` and `bufV` via `fZeroBoth`. -/
wram_def alg1WhileFinishPaths (fCheckHit fZeroBoth : ℕ)
    (bh, vh, cs, e, u, v, cu, cv, α, β, lU, lV, endU, endV, rem3) {
  bufU := mem[cs + 4]
  bufV := mem[cs + 5]
  mem[cs + 9] := rem3
  r := fCheckHit(bh, vh, cs, e, u, v, cu, cv, α, β, lU, lV, endU, endV)
  r := fZeroBoth(bufU, lU, bufV, lV)
  return 0
}

/-- Specification of `alg1WhileFinishPaths`. -/
def alg1WhileFinishPathsSpec : Spec Alg1PathsData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
    let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
    let endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
    let rem3 := D.remCap - (1 + Pu.length + Pv.length)
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β,
        Pu.length, Pv.length, endU.1, endV.1, rem3] ∧
      1 + Pu.length + Pv.length ≤ D.remCap ∧
      D.numSets + 4 * D.remCap ≤ D.vcfg.cap ∧
      D.G.ends D.e = s(D.u, D.v) ∧
      D.cu ∈ D.G.miss D.cfg.Δ D.χ_view D.u ∧
      D.cv ∈ D.G.miss D.cfg.Δ D.χ_view D.v ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧
      D.α ≠ D.β ∧ D.cu ≠ D.cv ∧ D.cu ≠ D.β ∧ D.cv ≠ D.α ∧
      D.e ∉ D.phiL.toFinset ∪ D.cL.toFinset⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyCore cs D.ccfg D.G D.phiL D.cL D.remCap 0 *
    Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) *
    Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) *
    Assn.free D.ccfg.tmp4 4
  post := fun D args ret => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ)
      (χ_view' : Fin D.cfg.m → Option ℕ) (numSets' : ℕ) (phiL' : List (Fin D.cfg.m)) (remCap' : ℕ),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
    let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
    let endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
    let rem3 := D.remCap - (1 + Pu.length + Pv.length)
    let hitPhi := (∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
                  (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f)
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β,
        Pu.length, Pv.length, endU.1, endV.1, rem3] ∧
      ret = 0 ∧
      remCap' = rem3 ∧
      remCap' < D.remCap ∧
      numSets' + 4 * remCap' ≤ D.numSets + 4 * D.remCap ∧
      phiL'.length + D.cL.length + remCap' ≤ D.phiL.length + D.cL.length + D.remCap ∧
      (hitPhi → χ_view' = D.χ_view ∧ phiL' = D.phiL) ∧
      (¬ hitPhi →
        χ_view' = flipPath (flipPath D.χ_view D.cu D.α Pu) D.cv D.β Pv ∧
        phiL' = D.phiL ++ [D.e])⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_view' D.missL0 numSets' *
    alg1CopyMem cs D.ccfg D.G phiL' D.cL remCap' 0

private theorem finish_bounds {a b rem capV numSets phiLen cLen capPC bufCap : ℕ}
    (hcost : 1 + a + b ≤ rem) (hns : numSets + 4 * rem ≤ capV)
    (hcap : phiLen + cLen + rem ≤ capPC) (hbuf : rem ≤ bufCap) :
    numSets + 4 * (a + b + 1) ≤ capV ∧
    phiLen + cLen + 1 + (rem - (1 + a + b)) ≤ capPC ∧
    a ≤ bufCap ∧ b ≤ bufCap := by
  omega

private theorem free_buf_merge {m : ℕ} (addr cap : ℕ) (L : List (Fin m)) (h : L.length ≤ cap) :
    Assn.free addr ((edgeNatList L).length + (cap - L.length)) = Assn.free addr cap := by
  congr 1; simp only [edgeNatList, List.length_map]; omega

/-- Named cost bound for `alg1WhileFinishPaths` (keeps `simp` from unfolding `maxAltPath`). -/
noncomputable def finishPathsCost (KCheck KZero : ℕ) (D : Alg1PathsData) : ℕ :=
  let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
  let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
  KCheck * (Pu.length + Pv.length + 1) + KZero * (Pu.length + 1) + KZero * (Pv.length + 1) + 80

theorem alg1WhileFinishPaths_meets {w : ℕ} {p : Program}
    {f fCheckHit fZeroBoth KCheck KZero : ℕ}
    (hp : p.procs[f]? = some (alg1WhileFinishPaths fCheckHit fZeroBoth))
    (hCheck : Meets w p fCheckHit (alg1WhileCheckHitSpec.withCost fun D _ => KCheck * (commitFlipLen D + 1)))
    (hZeroBoth : Meets w p fZeroBoth (alg1ZeroBothBufsSpec.withCost fun x _ =>
      KZero * (x.1.1.length + 1) + KZero * (x.2.1.length + 1) + 20)) :
    Meets w p f (alg1WhileFinishPathsSpec.withCost fun D _ => finishPathsCost KCheck KZero D) := by
  sep_enter D with hcost hns hends hcu hcv hα hβ hαβ hne hcuβ hcvα henot
  unfold alg1CopyCore alg1CopyHdr
  have htmp4_s := free_four_split D.ccfg.tmp4
  sep_apply htmp4_s.le
  sep_words
  set Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
  set Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
  set rem3 := D.remCap - (1 + Pu.length + Pv.length)
  obtain ⟨hns_cf, hcap_cf, hPu_buf, hPv_buf⟩ := finish_bounds hcost hns h_5 h_6
  have hlenU_e : (edgeNatList Pu).length = Pu.length := List.length_map _
  have hlenV_e : (edgeNatList Pv).length = Pv.length := List.length_map _
  have hfreeU_eq := free_buf_merge D.ccfg.bufU D.ccfg.bufCap Pu hPu_buf
  have hfreeV_eq := free_buf_merge D.ccfg.bufV D.ccfg.bufCap Pv hPv_buf
  sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbufU hbufV
  subst hbufU hbufV
  sep_step
  have hhdr_set :
      Assn.list cs ([D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
        D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, D.remCap, 0, 0].set 9 rem3) =
      Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
        D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, rem3, 0, 0] := rfl
  sep_apply hhdr_set.le
  have hcore_eq :
      Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
        D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, rem3, 0, 0] *
      Assn.list D.ccfg.vInPhi (vInPhiList D.G D.phiL) *
      Assn.list D.ccfg.inPhiC (inPhiCList D.cfg.m D.phiL D.cL) *
      Assn.list D.ccfg.phiArr (edgeNatList D.phiL ++ List.replicate (D.ccfg.capPC - D.phiL.length) 0) *
      Assn.list D.ccfg.cArr (edgeNatList D.cL ++ List.replicate (D.ccfg.capPC - D.cL.length) 0) ≤
      alg1CopyCore cs D.ccfg D.G D.phiL D.cL rem3 0 := by
    unfold alg1CopyCore alg1CopyHdr; sep_entail
  sep_apply hcore_eq
  sep_step from (⟨D.cfg, D.vcfg, D.ccfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
      D.phiL, D.cL, rem3, D.e, D.u, D.v, D.cu, D.cv, D.α, D.β⟩ : Alg1CommitFlipData)
    with hns_ch hphi_ch hhit_ch hnhit_ch
  sep_step from ((edgeNatList Pu, D.ccfg.bufCap - Pu.length),
      (edgeNatList Pv, D.ccfg.bufCap - Pv.length))
  sep_apply hfreeU_eq.le
  sep_apply hfreeV_eq.le
  have hpack_mem :
      alg1CopyCore cs D.ccfg D.G phiL' D.cL rem3 0 *
      Assn.free D.ccfg.bufU D.ccfg.bufCap *
      Assn.free D.ccfg.bufV D.ccfg.bufCap *
      (D.ccfg.tmp4 ↦ 0) * (D.ccfg.tmp4 + 1 ↦ 0) * Assn.free (D.ccfg.tmp4 + 2) 2 ≤
      alg1CopyMem cs D.ccfg D.G phiL' D.cL rem3 0 := by
    rw [alg1CopyMem_eq_core, htmp4_s]; sep_entail
  sep_apply hpack_mem
  sep_run
  · have hcf_eq : commitFlipLen ⟨D.cfg, D.vcfg, D.ccfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
        D.phiL, D.cL, rem3, D.e, D.u, D.v, D.cu, D.cv, D.α, D.β⟩ = Pu.length + Pv.length := rfl
    unfold finishPathsCost
    rw [hcf_eq, hlenU_e, hlenV_e]
    dsimp only [Pu, Pv]
    push_cast; linarith
  · dsimp only [rem3, Pu, Pv] at hcost ⊢; omega

/-- Second half of Type III (`P_u` already traversed into `bufU` without truncation):
traverse `P_v` into `bufV`; if truncated, zero both buffers and set `remCap := 0, trunc := 1`;
otherwise delegate to `fFinish`. -/
wram_def alg1WhileCasePathV (fTraverse fFinish fZeroBoth : ℕ)
    (bh, vh, cs, e, u, v, cu, cv, α, β, lU, endU) {
  bufU := mem[cs + 4]
  bufV := mem[cs + 5]
  tmp4 := mem[cs + 6]
  remCap := mem[cs + 9]
  rem2 := remCap - 1 - lU
  tmp2 := tmp4 + 2
  lV := fTraverse(bh, vh, v, cv, β, rem2, bufV, tmp4, tmp2)
  endV := mem[tmp4]
  truncV := mem[tmp4 + 1]
  mem[tmp4] := 0
  mem[tmp4 + 1] := 0
  if truncV == 1 {
    r := fZeroBoth(bufU, lU, bufV, lV)
    mem[cs + 9] := 0
    mem[cs + 10] := 1
    return 1
  } else {
    rem3 := rem2 - lV
    r := fFinish(bh, vh, cs, e, u, v, cu, cv, α, β, lU, lV, endU, endV, rem3)
    return 0
  }
}

/-- Specification of `alg1WhileCasePathV` parameterized by per-step potential `stepCred`. -/
def alg1WhileCasePathVSpec (stepCred : ℕ) : Spec Alg1PathsData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
    let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β, Pu.length, endU.1] ∧
      1 + Pu.length ≤ D.remCap ∧
      D.numSets + 4 * D.remCap ≤ D.vcfg.cap ∧
      D.G.ends D.e = s(D.u, D.v) ∧
      D.cu ∈ D.G.miss D.cfg.Δ D.χ_view D.u ∧
      D.cv ∈ D.G.miss D.cfg.Δ D.χ_view D.v ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧
      D.α ≠ D.β ∧ D.cu ≠ D.cv ∧ D.cu ≠ D.β ∧ D.cv ≠ D.α ∧
      D.e ∉ D.phiL.toFinset ∪ D.cL.toFinset⌝ *
    $ (stepCred * D.remCap) *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyCore cs D.ccfg D.G D.phiL D.cL D.remCap 0 *
    Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) *
    Assn.free D.ccfg.bufV D.ccfg.bufCap *
    Assn.free D.ccfg.tmp4 4
  post := fun D args ret =>
    ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ) (χ_view' : Fin D.cfg.m → Option ℕ) (numSets' : ℕ)
      (phiL' : List (Fin D.cfg.m)) (remCap' : ℕ),
      let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
      let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
      let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
      let endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
      let cost := 1 + Pu.length + Pv.length
      let hitPhi := (∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
                    (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f)
      ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β, Pu.length, endU.1] ∧
        remCap' < D.remCap ∧
        numSets' + 4 * remCap' ≤ D.numSets + 4 * D.remCap ∧
        phiL'.length + D.cL.length + remCap' ≤ D.phiL.length + D.cL.length + D.remCap ∧
        (cost ≤ D.remCap →
          ret = 0 ∧ remCap' = D.remCap - cost ∧
          (hitPhi → χ_view' = D.χ_view ∧ phiL' = D.phiL) ∧
          (¬ hitPhi →
            χ_view' = flipPath (flipPath D.χ_view D.cu D.α Pu) D.cv D.β Pv ∧
            phiL' = D.phiL ++ [D.e])) ∧
        (D.remCap < cost →
          ret = 1 ∧ remCap' = 0 ∧ χ_view' = D.χ_view ∧ phiL' = D.phiL)⌝ *
      $ (stepCred * remCap') *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_view' D.missL0 numSets' *
      alg1CopyMem cs D.ccfg D.G phiL' D.cL remCap' ret

private theorem pathV_cred_le {KTrav KCheck KZero stepCred remCap rem' tV cf zU zV c : ℕ}
    (hcred : KTrav + KCheck + 2 * KZero + 200 ≤ stepCred)
    (hc : c ≤ 200) (hdiff : 1 ≤ remCap - rem') (hle : rem' ≤ remCap)
    (ht : tV ≤ remCap - rem')
    (hcf : cf ≤ remCap - rem')
    (hz : zU + zV ≤ 2 * (remCap - rem')) :
    KTrav * tV + KCheck * cf + KZero * zU + KZero * zV + c + stepCred * rem' ≤
      stepCred * remCap := by
  have h1 : KTrav * tV ≤ KTrav * (remCap - rem') := Nat.mul_le_mul_left KTrav ht
  have h2 : KCheck * cf ≤ KCheck * (remCap - rem') := Nat.mul_le_mul_left KCheck hcf
  have h3 : KZero * zU + KZero * zV ≤ 2 * KZero * (remCap - rem') := by
    calc KZero * zU + KZero * zV = KZero * (zU + zV) := (Nat.mul_add ..).symm
      _ ≤ KZero * (2 * (remCap - rem')) := Nat.mul_le_mul_left KZero hz
      _ = 2 * KZero * (remCap - rem') := by ring
  have h4 : c ≤ 200 * (remCap - rem') := le_trans hc (Nat.le_mul_of_pos_right 200 hdiff)
  have h5 : (KTrav + KCheck + 2 * KZero + 200) * (remCap - rem') ≤ stepCred * (remCap - rem') :=
    Nat.mul_le_mul_right _ hcred
  have h6 : stepCred * (remCap - rem') + stepCred * rem' = stepCred * remCap := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h7 : (KTrav + KCheck + 2 * KZero + 200) * (remCap - rem') =
      KTrav * (remCap - rem') + KCheck * (remCap - rem') +
      2 * KZero * (remCap - rem') + 200 * (remCap - rem') := by ring
  omega

private theorem alg1CopyCore_pack {n m : ℕ} (cs : ℕ) (ccfg : Alg1CopyCfg)
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ)
    (hn : ccfg.n = n) (hm : ccfg.m = m) (hp : phiL.Nodup) (hc : cL.Nodup)
    (hdisj : Disjoint phiL.toFinset cL.toFinset)
    (hcap : phiL.length + cL.length + remCap ≤ ccfg.capPC)
    (hbuf : remCap ≤ ccfg.bufCap) (htr : trunc ≤ 1) :
    Assn.list cs [ccfg.vInPhi, ccfg.inPhiC, ccfg.phiArr, ccfg.cArr,
      ccfg.bufU, ccfg.bufV, ccfg.tmp4, phiL.length, cL.length, remCap, trunc, 0] *
    Assn.list ccfg.vInPhi (vInPhiList G phiL) *
    Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
    Assn.list ccfg.phiArr (edgeNatList phiL ++ List.replicate (ccfg.capPC - phiL.length) 0) *
    Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0) ≤
    alg1CopyCore cs ccfg G phiL cL remCap trunc := by
  unfold alg1CopyCore alg1CopyHdr; sep_entail

private theorem alg1CopyMem_pack_trunc {n m : ℕ} (cs : ℕ) (ccfg : Alg1CopyCfg)
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap : ℕ)
    (hn : ccfg.n = n) (hm : ccfg.m = m) (hp : phiL.Nodup) (hc : cL.Nodup)
    (hdisj : Disjoint phiL.toFinset cL.toFinset)
    (hcap : phiL.length + cL.length + 0 ≤ ccfg.capPC)
    (hbuf : 0 ≤ ccfg.bufCap) :
    Assn.list cs (([ccfg.vInPhi, ccfg.inPhiC, ccfg.phiArr, ccfg.cArr,
        ccfg.bufU, ccfg.bufV, ccfg.tmp4, phiL.length, cL.length, remCap, 0, 0].set 9 0).set 10 1) *
    Assn.list ccfg.vInPhi (vInPhiList G phiL) *
    Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
    Assn.list ccfg.phiArr (edgeNatList phiL ++ List.replicate (ccfg.capPC - phiL.length) 0) *
    Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0) *
    Assn.free ccfg.bufU ccfg.bufCap *
    Assn.free ccfg.bufV ccfg.bufCap *
    (ccfg.tmp4 ↦ 0) * (ccfg.tmp4 + 1 ↦ 0) * Assn.free (ccfg.tmp4 + 2) 2 ≤
    alg1CopyMem cs ccfg G phiL cL 0 1 := by
  unfold alg1CopyMem alg1CopyHdr
  rw [free_four_split ccfg.tmp4]
  dsimp only [List.set]
  sep_entail

theorem alg1WhileCasePathV_meets {w : ℕ} {p : Program}
    {f fTraverse fFinish fZeroBoth KTrav KCheck KZero stepCred : ℕ}
    (hcred : KTrav + KCheck + 2 * KZero + 200 ≤ stepCred)
    (hp : p.procs[f]? = some (alg1WhileCasePathV fTraverse fFinish fZeroBoth))
    (hTrav : Meets w p fTraverse (bipViewTraversePathSpec.withCost fun D _ => KTrav * (traverseLen D + 1)))
    (hFinish : Meets w p fFinish (alg1WhileFinishPathsSpec.withCost fun D _ => finishPathsCost KCheck KZero D))
    (hZeroBoth : Meets w p fZeroBoth (alg1ZeroBothBufsSpec.withCost fun x _ =>
      KZero * (x.1.1.length + 1) + KZero * (x.2.1.length + 1) + 20)) :
    Meets w p f ((alg1WhileCasePathVSpec stepCred).withCost fun _ _ => 0) := by
  sep_enter D with hPu_le hns hends hcu hcv hα hβ hαβ hne_c hcu_ne_β hcv_ne_α henot
  unfold alg1CopyCore alg1CopyHdr
  have htmp4_list : Assn.free D.ccfg.tmp4 4 = Assn.list D.ccfg.tmp4 (List.replicate 4 0) := rfl
  have htmp4_s := free_four_split D.ccfg.tmp4
  sep_apply htmp4_list.le
  sep_apply bipView_extract_isPartial' vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets
  have hpart : D.G.IsPartialColoring D.cfg.Δ D.χ_view := by assumption
  sep_words
  sep_apply htmp4_list.symm.le
  sep_apply htmp4_s.le
  have htmp4_4 : D.ccfg.tmp4 + 4 ≤ 2 ^ w := by
    have := hwords_16 (by simp : List.replicate 4 0 ≠ [])
    simpa using this
  set Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
  set endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
  set Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
  set endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
  have hcv_Icc : D.cv ∈ Finset.Icc 1 D.cfg.Δ := Finset.mem_Icc.mpr (mem_miss.mp hcv).1
  sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbufU hbufV htmp4 hremCap
  subst hbufU hbufV htmp4 hremCap
  sep_step; sep_step
  set DV : BipViewTraverseData :=
    ⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
      D.v.1, D.cv, D.β, D.remCap - 1 - Pu.length, D.ccfg.bufCap, 0, 0⟩
  have hcapV : DV.remCap ≤ DV.bufCap := by dsimp only [DV]; omega
  have htravV : traverseLen DV = min Pv.length (D.remCap - 1 - Pu.length) := by
    unfold traverseLen DV; rw [dite_eq_left D.v.2]
  have hpreV : ∃ hx : DV.x0 < DV.cfg.n, DV.c1 ∈ DV.G.miss DV.cfg.Δ DV.χ_view ⟨DV.x0, hx⟩ :=
    ⟨D.v.2, hcv⟩
  sep_step from DV with hrem2_eq hTV_all hbufV_all
  obtain ⟨hlV_eq, htrV_eq, hendV_eq⟩ := hTV_all D.v.2
  change lV = min Pv.length (D.remCap - 1 - Pu.length) at hlV_eq
  change trunc = (if Pv.length ≤ D.remCap - 1 - Pu.length then 0 else 1) at htrV_eq
  change trunc = 0 → endV_1 = endV.1 at hendV_eq
  have hbufV_eq : buf = edgeNatList (Pv.take (min Pv.length (D.remCap - 1 - Pu.length))) ++
      List.replicate (D.ccfg.bufCap - min Pv.length (D.remCap - 1 - Pu.length)) 0 := by
    have h1 := hbufV_all D.v.2
    change buf = edgeNatList (Pv.take lV) ++ List.replicate (D.ccfg.bufCap - lV) 0 at h1
    rwa [hlV_eq] at h1
  have hlenU_e : (edgeNatList Pu).length = Pu.length := List.length_map _
  have hPu_buf : Pu.length ≤ D.ccfg.bufCap :=
    Nat.le_trans (Nat.le_sub_of_add_le' hPu_le) (Nat.le_trans (Nat.sub_le _ _) h_6)
  have hfreeU_eq : Assn.free D.ccfg.bufU ((edgeNatList Pu).length + (D.ccfg.bufCap - Pu.length)) =
      Assn.free D.ccfg.bufU D.ccfg.bufCap := free_buf_merge D.ccfg.bufU D.ccfg.bufCap Pu hPu_buf
  sep_step; sep_step; sep_step; sep_step
  sep_step
  · -- Branch 1: `truncV == 1` (`Pv.length > D.remCap - 1 - Pu.length`)
    have hPv_gt : ¬ Pv.length ≤ D.remCap - 1 - Pu.length := by
      intro hle; rw [ite_eq_left hle] at htrV_eq; omega
    have hlV_val : lV = D.remCap - 1 - Pu.length := by omega
    have hlenV_e : (edgeNatList (Pv.take (min Pv.length (D.remCap - 1 - Pu.length)))).length = lV := by
      simp [hlV_eq, List.length_take]
    sep_apply (show Assn.list D.ccfg.bufV buf =
        Assn.list D.ccfg.bufV (edgeNatList (Pv.take (min Pv.length (D.remCap - 1 - Pu.length))) ++
          List.replicate (D.ccfg.bufCap - min Pv.length (D.remCap - 1 - Pu.length)) 0) by
      rw [hbufV_eq]).le
    sep_step from ((edgeNatList Pu, D.ccfg.bufCap - Pu.length),
        (edgeNatList (Pv.take (min Pv.length (D.remCap - 1 - Pu.length))),
          D.ccfg.bufCap - min Pv.length (D.remCap - 1 - Pu.length)))
    have hfreeV_eq : Assn.free D.ccfg.bufV
        ((edgeNatList (Pv.take (min Pv.length (D.remCap - 1 - Pu.length)))).length +
          (D.ccfg.bufCap - min Pv.length (D.remCap - 1 - Pu.length))) =
        Assn.free D.ccfg.bufV D.ccfg.bufCap := by
      congr 1; simp only [edgeNatList, List.length_map, List.length_take]; omega
    sep_apply hfreeU_eq.le
    sep_apply hfreeV_eq.le
    sep_step; sep_step
    sep_apply (alg1CopyMem_pack_trunc cs D.ccfg D.G D.phiL D.cL D.remCap h h_1 h_2 h_3 h_4
      (by omega) (Nat.zero_le _))
    sep_run
    · have hle := pathV_cred_le hcred (c := 200) (le_refl _) (by omega : 1 ≤ D.remCap - 0) (Nat.zero_le _)
        (tV := traverseLen DV + 1) (by rw [htravV]; omega)
        (cf := 0) (Nat.zero_le _)
        (zU := (edgeNatList Pu).length + 1)
        (zV := (edgeNatList (Pv.take (min Pv.length (D.remCap - 1 - Pu.length)))).length + 1) (by omega)
      zify at hle ⊢; omega
    · dsimp only [DV]; omega
    · intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  · -- Branch 2: `truncV ≠ 1` (`1 + Pu.length + Pv.length ≤ D.remCap`), delegate to `fFinish`
    have hPv_le : Pv.length ≤ D.remCap - 1 - Pu.length := by
      by_contra hgt; rw [ite_eq_right hgt] at htrV_eq; omega
    have htrV_zero : trunc = 0 := by rw [htrV_eq, ite_eq_left hPv_le]
    have hlV_val : lV = Pv.length := by rw [hlV_eq, Nat.min_eq_left hPv_le]
    have hendV_val : endV_1 = endV.1 := hendV_eq htrV_zero
    have hbufV_full : buf = edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0 := by
      rw [hbufV_eq, Nat.min_eq_left hPv_le, List.take_length]
    have hcost_le : 1 + Pu.length + Pv.length ≤ D.remCap := by
      have h1 : Pu.length + Pv.length ≤ D.remCap - 1 := by
        have := Nat.add_le_add_left hPv_le Pu.length
        rwa [Nat.add_sub_of_le (Nat.le_sub_of_add_le' hPu_le)] at this
      have h2 := Nat.add_le_add_left h1 1
      rw [Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right 1 _) hPu_le), ← Nat.add_assoc] at h2
      exact h2
    have hrem3_eq : rem2 - lV = D.remCap - (1 + Pu.length + Pv.length) := by
      rw [hrem2, hlV_val, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]
    sep_step
    sep_apply (show Assn.list D.ccfg.bufV buf =
        Assn.list D.ccfg.bufV (edgeNatList Pv ++ List.replicate (D.ccfg.bufCap - Pv.length) 0) by
      rw [hbufV_full]).le
    sep_apply (alg1CopyCore_pack cs D.ccfg D.G D.phiL D.cL D.remCap 0 h h_1 h_2 h_3 h_4 h_5 h_6 h_7)
    sep_apply htmp4_s.symm.le
    subst hlV_val hendV_val
    sep_step from D with hrem_arg hrem_eq hrem_lt hns_ch hphi_ch hhit_ch hnhit_ch
    sep_run
    · have hle := pathV_cred_le hcred (c := 200) (le_refl _)
        (by omega : 1 ≤ D.remCap - remCap') (by omega)
        (tV := traverseLen DV + 1) (by rw [htravV, Nat.min_eq_left hPv_le]; omega)
        (cf := Pu.length + Pv.length + 1) (by omega)
        (zU := Pu.length + 1) (zV := Pv.length + 1) (by omega)
      unfold finishPathsCost
      dsimp only [Pu, Pv] at hle ⊢
      zify at hle ⊢; omega
    · intro _; exact ⟨rfl, hrem_eq, hhit_ch, hnhit_ch⟩

/-- Type III handler (`cu ≠ cv`, already swapped so `cu ≠ β` and `cv ≠ α`):
traverses `P_u` into `bufU`; if truncated, zeros `bufU` and sets `remCap := 0, trunc := 1`;
otherwise delegates `P_v` traversal, `Φ`-endpoint check, flip commit, and buffer zeroing to
`fPathV`. -/
wram_def alg1WhileCasePaths (fTraverse fPathV fZero : ℕ)
    (bh, vh, cs, e, u, v, cu, cv, α, β) {
  bufU := mem[cs + 4]
  tmp4 := mem[cs + 6]
  remCap := mem[cs + 9]
  rem1 := remCap - 1
  tmp2 := tmp4 + 2
  lU := fTraverse(bh, vh, u, cu, α, rem1, bufU, tmp4, tmp2)
  endU := mem[tmp4]
  truncU := mem[tmp4 + 1]
  mem[tmp4] := 0
  mem[tmp4 + 1] := 0
  if truncU == 1 {
    r := fZero(bufU, lU)
    mem[cs + 9] := 0
    mem[cs + 10] := 1
    return 1
  } else {
    t := fPathV(bh, vh, cs, e, u, v, cu, cv, α, β, lU, endU)
    return t
  }
}

/-- Specification of `alg1WhileCasePaths` parameterized by per-step potential `stepCred`. -/
def alg1WhileCasePathsSpec (stepCred : ℕ) : Spec Alg1PathsData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β] ∧
      1 ≤ D.remCap ∧
      D.numSets + 4 * D.remCap ≤ D.vcfg.cap ∧
      D.G.ends D.e = s(D.u, D.v) ∧
      D.cu ∈ D.G.miss D.cfg.Δ D.χ_view D.u ∧
      D.cv ∈ D.G.miss D.cfg.Δ D.χ_view D.v ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧
      D.α ≠ D.β ∧ D.cu ≠ D.cv ∧ D.cu ≠ D.β ∧ D.cv ≠ D.α ∧
      D.e ∉ D.phiL.toFinset ∪ D.cL.toFinset⌝ *
    $ (stepCred * D.remCap) *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyMem cs D.ccfg D.G D.phiL D.cL D.remCap 0
  post := fun D args ret =>
    ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ) (χ_view' : Fin D.cfg.m → Option ℕ) (numSets' : ℕ)
      (phiL' : List (Fin D.cfg.m)) (remCap' : ℕ),
      let Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
      let endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
      let Pv := D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v
      let endV := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cv D.β D.v
      let cost := 1 + Pu.length + Pv.length
      let hitPhi := (∃ f ∈ D.phiL.toFinset, endU ∈ D.G.ends f) ∨
                    (∃ f ∈ D.phiL.toFinset, endV ∈ D.G.ends f)
      ⌜args = [bh, vh, cs, D.e.1, D.u.1, D.v.1, D.cu, D.cv, D.α, D.β] ∧
        remCap' < D.remCap ∧
        numSets' + 4 * remCap' ≤ D.numSets + 4 * D.remCap ∧
        phiL'.length + D.cL.length + remCap' ≤ D.phiL.length + D.cL.length + D.remCap ∧
        (cost ≤ D.remCap →
          ret = 0 ∧ remCap' = D.remCap - cost ∧
          (hitPhi → χ_view' = D.χ_view ∧ phiL' = D.phiL) ∧
          (¬ hitPhi →
            χ_view' = flipPath (flipPath D.χ_view D.cu D.α Pu) D.cv D.β Pv ∧
            phiL' = D.phiL ++ [D.e])) ∧
        (D.remCap < cost →
          ret = 1 ∧ remCap' = 0 ∧ χ_view' = D.χ_view ∧ phiL' = D.phiL)⌝ *
      $ (stepCred * remCap') *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_view' D.missL0 numSets' *
      alg1CopyMem cs D.ccfg D.G phiL' D.cL remCap' ret

private theorem paths_truncU_cred_le {KTrav KZero stepCred remCap tU zU c : ℕ}
    (hcred : KTrav + KZero + 120 ≤ stepCred)
    (hc : c ≤ 120) (hrem : 1 ≤ remCap)
    (ht : tU ≤ remCap) (hz : zU ≤ remCap) :
    KTrav * tU + KZero * zU + c ≤ stepCred * remCap := by
  have h1 : KTrav * tU ≤ KTrav * remCap := Nat.mul_le_mul_left KTrav ht
  have h2 : KZero * zU ≤ KZero * remCap := Nat.mul_le_mul_left KZero hz
  have h3 : c ≤ 120 * remCap := le_trans hc (Nat.le_mul_of_pos_right 120 hrem)
  have h4 : (KTrav + KZero + 120) * remCap ≤ stepCred * remCap := Nat.mul_le_mul_right _ hcred
  have h5 : (KTrav + KZero + 120) * remCap =
      KTrav * remCap + KZero * remCap + 120 * remCap := by ring
  omega

private theorem paths_cont_cred_le {KTrav stepCredV stepCred remCap rem' tU c : ℕ}
    (hcred : stepCredV + KTrav + 120 ≤ stepCred)
    (hc : c ≤ 120) (hdiff : 1 ≤ remCap - rem') (hle : rem' ≤ remCap)
    (ht : tU ≤ remCap - rem') :
    KTrav * tU + c + stepCred * rem' + stepCredV * remCap ≤
      stepCred * remCap + stepCredV * rem' := by
  have h1 : stepCred * (remCap - rem') = stepCred * remCap - stepCred * rem' := Nat.mul_sub ..
  have h2 : stepCredV * (remCap - rem') = stepCredV * remCap - stepCredV * rem' := Nat.mul_sub ..
  have h3 : KTrav * tU + c ≤ (stepCred - stepCredV) * (remCap - rem') := by
    have hK : KTrav * tU ≤ KTrav * (remCap - rem') := Nat.mul_le_mul_left KTrav ht
    have hC : c ≤ 120 * (remCap - rem') := le_trans hc (Nat.le_mul_of_pos_right 120 hdiff)
    have hS : (KTrav + 120) * (remCap - rem') ≤ (stepCred - stepCredV) * (remCap - rem') :=
      Nat.mul_le_mul_right _ (by omega)
    have hD : (KTrav + 120) * (remCap - rem') = KTrav * (remCap - rem') + 120 * (remCap - rem') := by ring
    omega
  have h4 : stepCred * (remCap - rem') =
      stepCredV * (remCap - rem') + (stepCred - stepCredV) * (remCap - rem') := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
  have h5 : stepCredV * rem' ≤ stepCredV * remCap := Nat.mul_le_mul_left _ hle
  have h6 : stepCred * rem' ≤ stepCred * remCap := Nat.mul_le_mul_left _ hle
  omega

theorem alg1WhileCasePaths_meets {w : ℕ} {p : Program}
    {f fTraverse fPathV fZero KTrav KZero stepCredV stepCred : ℕ}
    (hcred : stepCredV + KTrav + KZero + 120 ≤ stepCred)
    (hp : p.procs[f]? = some (alg1WhileCasePaths fTraverse fPathV fZero))
    (hTrav : Meets w p fTraverse (bipViewTraversePathSpec.withCost fun D _ => KTrav * (traverseLen D + 1)))
    (hPathV : Meets w p fPathV ((alg1WhileCasePathVSpec stepCredV).withCost fun _ _ => 0))
    (hZero : Meets w p fZero (alg1ZeroPrefixSpec.withCost fun x _ => KZero * (x.1.length + 1))) :
    Meets w p f ((alg1WhileCasePathsSpec stepCred).withCost fun _ _ => 0) := by
  sep_enter D with hrem hns hends hcu hcv hα hβ hαβ hne_c hcu_ne_β hcv_ne_α henot
  sep_apply (alg1CopyMem_unfold cs D.ccfg D.G D.phiL D.cL D.remCap 0).le
  unfold alg1CopyHdr
  have htmp4_list : Assn.free D.ccfg.tmp4 4 = Assn.list D.ccfg.tmp4 (List.replicate 4 0) := rfl
  have htmp4_s := free_four_split D.ccfg.tmp4
  sep_apply htmp4_list.le
  sep_apply bipView_extract_isPartial' vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets
  have hpart : D.G.IsPartialColoring D.cfg.Δ D.χ_view := by assumption
  sep_words
  sep_apply htmp4_list.symm.le
  sep_apply htmp4_s.le
  have htmp4_4 : D.ccfg.tmp4 + 4 ≤ 2 ^ w := by
    have := hwords_15 (by simp : List.replicate 4 0 ≠ [])
    simpa using this
  set Pu := D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u
  set endU := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.cu D.α D.u
  have hcu_Icc : D.cu ∈ Finset.Icc 1 D.cfg.Δ := Finset.mem_Icc.mpr (mem_miss.mp hcu).1
  sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbufU htmp4 hremCap
  subst hbufU htmp4 hremCap
  sep_step; sep_step
  set DU : BipViewTraverseData :=
    ⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
      D.u.1, D.cu, D.α, D.remCap - 1, D.ccfg.bufCap, 0, 0⟩
  have hcapU : DU.remCap ≤ DU.bufCap := by dsimp only [DU]; omega
  have htravU : traverseLen DU = min Pu.length (D.remCap - 1) := by
    unfold traverseLen DU; rw [dite_eq_left D.u.2]
  have hpreU : ∃ hx : DU.x0 < DU.cfg.n, DU.c1 ∈ DU.G.miss DU.cfg.Δ DU.χ_view ⟨DU.x0, hx⟩ :=
    ⟨D.u.2, hcu⟩
  sep_step from DU with hrem1_eq hTU_all hbufU_all
  obtain ⟨hlU_eq, htrU_eq, hendU_eq⟩ := hTU_all D.u.2
  change lU = min Pu.length (D.remCap - 1) at hlU_eq
  change trunc = (if Pu.length ≤ D.remCap - 1 then 0 else 1) at htrU_eq
  change trunc = 0 → endV = endU.1 at hendU_eq
  have hbufU_eq : buf = edgeNatList (Pu.take (min Pu.length (D.remCap - 1))) ++
      List.replicate (D.ccfg.bufCap - min Pu.length (D.remCap - 1)) 0 := by
    have h1 := hbufU_all D.u.2
    change buf = edgeNatList (Pu.take lU) ++ List.replicate (D.ccfg.bufCap - lU) 0 at h1
    rwa [hlU_eq] at h1
  sep_step; sep_step; sep_step; sep_step
  sep_step
  · -- Branch 1: `truncU == 1` (`Pu.length > D.remCap - 1`)
    have hPu_gt : ¬ Pu.length ≤ D.remCap - 1 := by
      intro hle; rw [ite_eq_left hle] at htrU_eq; omega
    have hlU_val : lU = D.remCap - 1 := by omega
    have htakeU_len : (edgeNatList (Pu.take (min Pu.length (D.remCap - 1)))).length = lU := by
      simp [hlU_eq, List.length_take]
    sep_apply (show Assn.list D.ccfg.bufU buf =
        Assn.list D.ccfg.bufU (edgeNatList (Pu.take (min Pu.length (D.remCap - 1))) ++
          List.replicate (D.ccfg.bufCap - min Pu.length (D.remCap - 1)) 0) by rw [hbufU_eq]).le
    sep_step from (edgeNatList (Pu.take (min Pu.length (D.remCap - 1))),
        D.ccfg.bufCap - min Pu.length (D.remCap - 1))
    have hfreeU_eq : Assn.free D.ccfg.bufU
        ((edgeNatList (Pu.take (min Pu.length (D.remCap - 1)))).length +
          (D.ccfg.bufCap - min Pu.length (D.remCap - 1))) = Assn.free D.ccfg.bufU D.ccfg.bufCap := by
      congr 1; omega
    sep_apply hfreeU_eq.le
    sep_run
    unfold alg1CopyMem alg1CopyHdr
    rw [htmp4_s]
    dsimp only [List.set]
    sep_entail
    · have hle := paths_truncU_cred_le (by omega : KTrav + KZero + 120 ≤ stepCred) (c := 120)
        (le_refl _) hrem
        (tU := traverseLen DU + 1) (by rw [htravU]; omega)
        (zU := (edgeNatList (Pu.take (min Pu.length (D.remCap - 1)))).length + 1) (by omega)
      zify at hle ⊢; omega
    · dsimp only [DU]; omega
    · intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  · -- Branch 2: `truncU ≠ 1` (`1 + Pu.length ≤ D.remCap`), delegate to `fPathV`
    have hPu_le : Pu.length ≤ D.remCap - 1 := by
      by_contra hgt; rw [ite_eq_right hgt] at htrU_eq; omega
    have hPu_add : 1 + Pu.length ≤ D.remCap := by omega
    have htrU_zero : trunc = 0 := by rw [htrU_eq, ite_eq_left hPu_le]
    have hlU_val : lU = Pu.length := by rw [hlU_eq, Nat.min_eq_left hPu_le]
    have hendU_val : endV = endU.1 := hendU_eq htrU_zero
    have hbufU_full : buf = edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0 := by
      rw [hbufU_eq, Nat.min_eq_left hPu_le, List.take_length]
    sep_apply (show Assn.list D.ccfg.bufU buf =
        Assn.list D.ccfg.bufU (edgeNatList Pu ++ List.replicate (D.ccfg.bufCap - Pu.length) 0) by
      rw [hbufU_full]).le
    have hcore_eq :
        Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
          D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, D.remCap, 0, 0] *
        Assn.list D.ccfg.vInPhi (vInPhiList D.G D.phiL) *
        Assn.list D.ccfg.inPhiC (inPhiCList D.cfg.m D.phiL D.cL) *
        Assn.list D.ccfg.phiArr (edgeNatList D.phiL ++ List.replicate (D.ccfg.capPC - D.phiL.length) 0) *
        Assn.list D.ccfg.cArr (edgeNatList D.cL ++ List.replicate (D.ccfg.capPC - D.cL.length) 0) ≤
        alg1CopyCore cs D.ccfg D.G D.phiL D.cL D.remCap 0 := by
      unfold alg1CopyCore alg1CopyHdr; sep_entail
    sep_apply hcore_eq
    sep_apply htmp4_s.symm.le
    subst hlU_val hendU_val
    sep_step from D with hrem' hns' hlen' hfit htrunc
    sep_run
    have hle := paths_cont_cred_le (by omega : stepCredV + KTrav + 120 ≤ stepCred) (c := 120)
      (le_refl _) (by omega : 1 ≤ D.remCap - remCap') (by omega)
      (tU := traverseLen DU + 1) (by
        rw [htravU, Nat.min_eq_left hPu_le]
        dsimp only [Pu] at hPu_le ⊢
        by_cases hcost : 1 + (D.G.maxAltPath D.cfg.Δ D.χ_view D.cu D.α D.u).length +
            (D.G.maxAltPath D.cfg.Δ D.χ_view D.cv D.β D.v).length ≤ D.remCap
        · obtain ⟨_, hrm, _, _⟩ := hfit hcost; omega
        · obtain ⟨_, hrm, _, _⟩ := htrunc (by omega); omega)
    zify at hle ⊢; omega

/-! ### 5. Top-level single while-loop iteration (`alg1WhileStep`) -/

/-- One iteration of Algorithm 1's **while** loop (`bipartite.tex`, Lines 85–107) on edge `e ∈ U`.
Returns `0` if within step budget, or `1` if truncated (`remCap` dropped to `0` mid-step). -/
wram_def alg1WhileStep (fGetEnds fMiss fDirect fPaths : ℕ) (bh, vh, cs, e, α, β) {
  inPhiC := mem[cs + 1]
  mark := mem[inPhiC + e]
  if mark == 1 {
    remCap := mem[cs + 9]
    mem[cs + 9] := remCap - 1
    return 0
  } else {
    tmp4 := mem[cs + 6]
    tmp2 := tmp4 + 2
    r := fGetEnds(bh, e, tmp2)
    u := mem[tmp2]
    v := mem[tmp2 + 1]
    mem[tmp2] := 0
    mem[tmp2 + 1] := 0
    cu := fMiss(bh, vh, u)
    cv := fMiss(bh, vh, v)
    if cu == cv {
      r := fDirect(bh, vh, cs, e, cu)
      return 0
    } else {
      if cu == β {
        t := fPaths(bh, vh, cs, e, v, u, cv, cu, α, β)
        return t
      } else {
        if cv == α {
          t := fPaths(bh, vh, cs, e, v, u, cv, cu, α, β)
          return t
        } else {
          t := fPaths(bh, vh, cs, e, u, v, cu, cv, α, β)
          return t
        }
      }
    }
  }
}

/-- Bundled input for `alg1WhileStep`. -/
structure Alg1WhileStepData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  ccfg : Alg1CopyCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  U : Finset (Fin cfg.m)
  phiL : List (Fin cfg.m)
  cL : List (Fin cfg.m)
  remCap : ℕ
  e : Fin cfg.m
  α : ℕ
  β : ℕ

/-- Concrete projection of `Alg1WhileStepData` to the abstract `BipExtState`. -/
def Alg1WhileStepData.toState (D : Alg1WhileStepData) : BipExtState (Fin D.cfg.m) :=
  ⟨D.χ_view, D.phiL.toFinset, D.cL.toFinset, D.α, D.β⟩

/-- Specification of `alg1WhileStep`: deterministic simulation of `whileStep` with amortized
potential `$(stepCred * remCap)` and budget truncation. -/
def alg1WhileStepSpec (stepCred : ℕ) : Spec Alg1WhileStepData where
  pre := fun D args => ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ),
    ⌜args = [bh, vh, cs, D.e.1, D.α, D.β] ∧
      1 ≤ D.remCap ∧
      D.numSets + 4 * D.remCap ≤ D.vcfg.cap ∧
      D.G.IsMatching D.U ∧ D.e ∈ D.U ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      WhileInv D.G D.cfg.Δ D.U D.χ_base D.α D.β D.toState⌝ *
    $ (stepCred * D.remCap) *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    alg1CopyMem cs D.ccfg D.G D.phiL D.cL D.remCap 0
  post := fun D args ret =>
    ⨆ (bh : ℕ) (vh : ℕ) (cs : ℕ) (χ_view' : Fin D.cfg.m → Option ℕ) (numSets' : ℕ)
      (phiL' : List (Fin D.cfg.m)) (cL' : List (Fin D.cfg.m)) (remCap' : ℕ),
      ⌜args = [bh, vh, cs, D.e.1, D.α, D.β] ∧
        remCap' < D.remCap ∧
        numSets' + 4 * remCap' ≤ D.numSets + 4 * D.remCap ∧
        phiL'.length + cL'.length + remCap' ≤ D.phiL.length + D.cL.length + D.remCap ∧
        ∃ u0 v0 cu0 cv0 : ℕ,
          (D.e ∉ D.toState.Φ ∪ D.toState.C →
            ∃ (hu0 : u0 < D.cfg.n) (hv0 : v0 < D.cfg.n),
              D.G.ends D.e = s(⟨u0, hu0⟩, ⟨v0, hv0⟩) ∧
              cu0 ∈ D.G.miss D.cfg.Δ D.χ_view ⟨u0, hu0⟩ ∧
              cv0 ∈ D.G.miss D.cfg.Δ D.χ_view ⟨v0, hv0⟩) ∧
          (∀ ch : BipExtChoices D.G D.cfg.Δ,
            (D.e ∉ D.toState.Φ ∪ D.toState.C →
              (ch.orient D.e).1.1 = u0 ∧ (ch.orient D.e).2.1 = v0 ∧
              ch.pickMiss D.χ_view (ch.orient D.e).1 = cu0 ∧
              ch.pickMiss D.χ_view (ch.orient D.e).2 = cv0) →
            let out := whileStep D.G D.cfg.Δ ch D.toState D.e
            (out.steps ≤ D.remCap →
              ret = 0 ∧ remCap' = D.remCap - out.steps ∧
              χ_view' = out.state.χ ∧
              phiL'.toFinset = out.state.Φ ∧ cL'.toFinset = out.state.C) ∧
            (D.remCap < out.steps →
              ret = 1 ∧ remCap' = 0 ∧
              χ_view' = D.χ_view ∧ phiL' = D.phiL ∧ cL' = D.cL))⌝ *
      $ (stepCred * remCap') *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_view' D.missL0 numSets' *
      alg1CopyMem cs D.ccfg D.G phiL' cL' remCap' ret

/-- Pure helper: when `ch` agrees with `(u0, v0, cu0, cv0)` on an edge `e ∉ Φ ∪ C` with `cu0 ≠ cv0`,
`orientedAfterSwap` matches the imperative swap test `cu0 = β ∨ cv0 = α`. -/
private theorem orientedAfterSwap_eq_of_match {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {ch : BipExtChoices G Δ} {st : BipExtState (Fin m)} {e : Fin m}
    {u0 v0 : Fin n} {cu0 cv0 : ℕ}
    (hu : (ch.orient e).1 = u0) (hv : (ch.orient e).2 = v0)
    (hcu : ch.pickMiss st.χ (ch.orient e).1 = cu0)
    (hcv : ch.pickMiss st.χ (ch.orient e).2 = cv0) :
    orientedAfterSwap G Δ ch st e =
      if cu0 = st.β ∨ cv0 = st.α then (v0, u0, cv0, cu0) else (u0, v0, cu0, cv0) := by
  unfold orientedAfterSwap
  dsimp only
  rw [hcu, hcv, hu, hv]

private theorem step_cred_paths_le {stepCredPaths FEnds FMiss FDirect stepCred remCap rem' c : ℕ}
    (hcred : stepCredPaths + FEnds + 2 * FMiss + FDirect + 220 ≤ stepCred)
    (hc : c ≤ 220) (hdiff : 1 ≤ remCap - rem') (hle : rem' ≤ remCap) :
    FEnds + 2 * FMiss + FDirect + c + stepCred * rem' + stepCredPaths * remCap ≤
      stepCred * remCap + stepCredPaths * rem' := by
  have h1 : stepCred * (remCap - rem') = stepCred * remCap - stepCred * rem' := Nat.mul_sub ..
  have h2 : stepCredPaths * (remCap - rem') = stepCredPaths * remCap - stepCredPaths * rem' :=
    Nat.mul_sub ..
  have h3 : (stepCred - stepCredPaths) * (remCap - rem') ≥ FEnds + 2 * FMiss + FDirect + c := by
    calc FEnds + 2 * FMiss + FDirect + c
        ≤ stepCred - stepCredPaths := by omega
      _ ≤ (stepCred - stepCredPaths) * (remCap - rem') := Nat.le_mul_of_pos_right _ hdiff
  have h4 : stepCred * (remCap - rem') =
      stepCredPaths * (remCap - rem') + (stepCred - stepCredPaths) * (remCap - rem') := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
  have h5 : stepCredPaths * rem' ≤ stepCredPaths * remCap := Nat.mul_le_mul_left _ hle
  have h6 : stepCred * rem' ≤ stepCred * remCap := Nat.mul_le_mul_left _ hle
  omega

private theorem whileStep_typeIII_post (D : Alg1WhileStepData)
    {uF vF u' v' : Fin D.cfg.n} {cu cv cu' cv' : ℕ}
    {χ_view' : Fin D.cfg.m → Option ℕ} {phiL' : List (Fin D.cfg.m)} {remCap' ret : ℕ}
    (he_not : D.e ∉ D.toState.Φ ∪ D.toState.C)
    (he_notPhi : D.e ∉ D.toState.Φ)
    (hcu_ne_cv : cu ≠ cv)
    (hsw_eq : (if cu = D.β ∨ cv = D.α then (vF, uF, cv, cu) else (uF, vF, cu, cv)) =
      (u', v', cu', cv'))
    (hfit : 1 + (D.G.maxAltPath D.cfg.Δ D.χ_view cu' D.α u').length +
        (D.G.maxAltPath D.cfg.Δ D.χ_view cv' D.β v').length ≤ D.remCap →
      ret = 0 ∧
      remCap' = D.remCap - (1 + (D.G.maxAltPath D.cfg.Δ D.χ_view cu' D.α u').length +
        (D.G.maxAltPath D.cfg.Δ D.χ_view cv' D.β v').length) ∧
      (((∃ f ∈ D.phiL.toFinset, D.G.maxAltPathEnd D.cfg.Δ D.χ_view cu' D.α u' ∈ D.G.ends f) ∨
        (∃ f ∈ D.phiL.toFinset, D.G.maxAltPathEnd D.cfg.Δ D.χ_view cv' D.β v' ∈ D.G.ends f)) →
        χ_view' = D.χ_view ∧ phiL' = D.phiL) ∧
      (¬ ((∃ f ∈ D.phiL.toFinset, D.G.maxAltPathEnd D.cfg.Δ D.χ_view cu' D.α u' ∈ D.G.ends f) ∨
          (∃ f ∈ D.phiL.toFinset, D.G.maxAltPathEnd D.cfg.Δ D.χ_view cv' D.β v' ∈ D.G.ends f)) →
        χ_view' = flipPath (flipPath D.χ_view cu' D.α (D.G.maxAltPath D.cfg.Δ D.χ_view cu' D.α u'))
          cv' D.β (D.G.maxAltPath D.cfg.Δ D.χ_view cv' D.β v') ∧
        phiL' = D.phiL ++ [D.e]))
    (htrunc : D.remCap < 1 + (D.G.maxAltPath D.cfg.Δ D.χ_view cu' D.α u').length +
        (D.G.maxAltPath D.cfg.Δ D.χ_view cv' D.β v').length →
      ret = 1 ∧ remCap' = 0 ∧ χ_view' = D.χ_view ∧ phiL' = D.phiL)
    (ch : BipExtChoices D.G D.cfg.Δ)
    (hch : D.e ∉ D.toState.Φ ∪ D.toState.C →
      (ch.orient D.e).1.1 = uF.1 ∧ (ch.orient D.e).2.1 = vF.1 ∧
      ch.pickMiss D.χ_view (ch.orient D.e).1 = cu ∧
      ch.pickMiss D.χ_view (ch.orient D.e).2 = cv) :
    let out := whileStep D.G D.cfg.Δ ch D.toState D.e
    (out.steps ≤ D.remCap →
      ret = 0 ∧ remCap' = D.remCap - out.steps ∧
      χ_view' = out.state.χ ∧
      phiL'.toFinset = out.state.Φ ∧ D.cL.toFinset = out.state.C) ∧
    (D.remCap < out.steps →
      ret = 1 ∧ remCap' = 0 ∧
      χ_view' = D.χ_view ∧ phiL' = D.phiL ∧ D.cL = D.cL) := by
  obtain ⟨hcu1, hcv1, hpm1, hpm2⟩ := hch he_not
  have hu_eq : (ch.orient D.e).1 = uF := Fin.ext hcu1
  have hv_eq : (ch.orient D.e).2 = vF := Fin.ext hcv1
  have hceq : ch.pickMiss D.toState.χ (ch.orient D.e).1 ≠
      ch.pickMiss D.toState.χ (ch.orient D.e).2 := by
    change ch.pickMiss D.χ_view (ch.orient D.e).1 ≠ ch.pickMiss D.χ_view (ch.orient D.e).2
    rw [hpm1, hpm2]; exact hcu_ne_cv
  have hoas : orientedAfterSwap D.G D.cfg.Δ ch D.toState D.e = (u', v', cu', cv') := by
    rw [orientedAfterSwap_eq_of_match (st := D.toState) hu_eq hv_eq hpm1 hpm2]
    dsimp only [Alg1WhileStepData.toState]
    exact hsw_eq
  have hpu : charPathU D.G D.cfg.Δ ch D.toState D.e =
      D.G.maxAltPath D.cfg.Δ D.χ_view cu' D.α u' := by
    unfold charPathU; rw [hoas]; rfl
  have heu : charEndU D.G D.cfg.Δ ch D.toState D.e =
      D.G.maxAltPathEnd D.cfg.Δ D.χ_view cu' D.α u' := by
    unfold charEndU; rw [hoas]; rfl
  have hpv : charPathV D.G D.cfg.Δ ch D.toState D.e =
      D.G.maxAltPath D.cfg.Δ D.χ_view cv' D.β v' := by
    unfold charPathV; rw [hoas]; rfl
  have hev : charEndV D.G D.cfg.Δ ch D.toState D.e =
      D.G.maxAltPathEnd D.cfg.Δ D.χ_view cv' D.β v' := by
    unfold charEndV; rw [hoas]; rfl
  have herase : D.toState.Φ.erase D.e = D.phiL.toFinset :=
    Finset.erase_eq_of_notMem he_notPhi
  dsimp only
  dsimp only [whileStep]
  rw [ite_eq_right he_not, ite_eq_right hceq, hpu, heu, hpv, hev, hoas, herase]
  dsimp only [Alg1WhileStepData.toState]
  split_ifs with hhit
  · exact ⟨fun hle => by
        obtain ⟨hr, hrm, hh, _⟩ := hfit hle
        obtain ⟨hχ, hp'⟩ := hh hhit
        exact ⟨hr, hrm, hχ, by rw [hp'], rfl⟩,
      fun hgt => by
        obtain ⟨hr, hrm, hχ, hp'⟩ := htrunc hgt
        exact ⟨hr, hrm, hχ, hp', rfl⟩⟩
  · exact ⟨fun hle => by
        obtain ⟨hr, hrm, _, hnh⟩ := hfit hle
        obtain ⟨hχ, hp'⟩ := hnh hhit
        refine ⟨hr, hrm, hχ, ?_, rfl⟩
        rw [hp']; simp [List.toFinset_append],
      fun hgt => by
        obtain ⟨hr, hrm, hχ, hp'⟩ := htrunc hgt
        exact ⟨hr, hrm, hχ, hp', rfl⟩⟩

theorem alg1WhileStep_meets {w : ℕ} {p : Program}
    {f fGetEnds fMiss fDirect fPaths FEnds FMiss FDirect stepCredPaths stepCred : ℕ}
    (hcred : stepCredPaths + FEnds + 2 * FMiss + FDirect + 220 ≤ stepCred)
    (hp : p.procs[f]? = some (alg1WhileStep fGetEnds fMiss fDirect fPaths))
    (hEnds : Meets w p fGetEnds (bipBaseGetEndsPairSpec.withCost fun _ _ => FEnds))
    (hMiss : Meets w p fMiss (bipViewMissingColorSpec.withCost fun _ _ => FMiss))
    (hDirect : Meets w p fDirect (alg1WhileCaseDirectSpec.withCost fun _ _ => FDirect))
    (hPaths : Meets w p fPaths ((alg1WhileCasePathsSpec stepCredPaths).withCost fun _ _ => 0)) :
    Meets w p f ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0) := by
  sep_enter D with hrem hns hU heU hα hβ hαβ hinv
  sep_apply (alg1CopyMem_unfold cs D.ccfg D.G D.phiL D.cL D.remCap 0).le
  unfold alg1CopyHdr
  have htmp4_s := free_four_split D.ccfg.tmp4
  have htmp2_s : Assn.free (D.ccfg.tmp4 + 2) 2 =
      (D.ccfg.tmp4 + 2 ↦ 0) * (D.ccfg.tmp4 + 2 + 1 ↦ 0) := by
    simp [Assn.free, Assn.list]
  sep_apply htmp4_s.le
  sep_apply htmp2_s.le
  sep_words
  have he_lt_in : D.e.1 < (inPhiCList D.cfg.m D.phiL D.cL).length := by simp [D.e.2]
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hinPhiC
  subst hinPhiC
  sep_step
  sep_step
  · -- Branch 1: `mark == 1` (`D.e ∈ Φ ∪ C`, Type I)
    have he_in : D.e ∈ D.toState.Φ ∪ D.toState.C := by
      by_contra hnot
      have h0 := (inPhiC_zero_iff_not_mem D.e).mpr hnot
      have h1 := hmark.symm.trans hcond
      omega
    sep_step
    have hrc_val : remCap = D.remCap := by
      have h1 := ‹remCap = _›
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using h1
    subst hrc_val
    sep_run
    unfold alg1CopyMem alg1CopyHdr
    rw [htmp4_s, htmp2_s]
    dsimp only [List.set]
    sep_entail
    refine ⟨0, 0, 0, 0,
      fun hnot => absurd he_in hnot, fun ch _ => ?_⟩
    unfold whileStep
    simp only [he_in, ↓reduceIte]
    exact ⟨fun _ => by simp [Alg1WhileStepData.toState], fun hlt => by omega⟩
  · -- `mark ≠ 1`, so `mark = 0` (`D.e ∉ Φ ∪ C`)
    have he_not : D.e ∉ D.toState.Φ ∪ D.toState.C := by
      have h0 : (inPhiCList D.cfg.m D.phiL D.cL)[D.e.1]'(by simp) = 0 := by
        rw [getElem_inPhiCList D.cfg.m D.phiL D.cL D.e.1 D.e.2] at hmark ⊢
        split_ifs at hmark ⊢
        · exact absurd hmark hcond
        · rfl
      exact (inPhiC_zero_iff_not_mem D.e).mp h0
    have he_notC : D.e ∉ D.toState.C := fun h => he_not (Finset.mem_union_right _ h)
    have he_notPhi : D.e ∉ D.toState.Φ := fun h => he_not (Finset.mem_union_left _ h)
    have he_uncol : D.χ_view D.e = none := by
      by_contra hne; exact he_notC ((hinv.C_eq D.e heU).mp hne)
    have heE : D.e ∈ D.G.edges := hU.1 heU
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at htmp4
    subst htmp4
    sep_step
    sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, 0, 0⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
        (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ × ℕ) with hu_lt hv_lt hends_raw
    set uF : Fin D.cfg.n := ⟨u, hu_lt⟩
    set vF : Fin D.cfg.n := ⟨w0, hv_lt⟩
    have hends_e : D.G.ends D.e = s(uF, vF) := by
      have h1 := hends_raw D.e.2 hu_lt hv_lt
      have hfin : (⟨D.e.1, D.e.2⟩ : Fin D.cfg.m) = D.e := rfl
      rwa [hfin] at h1
    have hu_mem : uF ∈ D.G.ends D.e := by rw [hends_e]; exact Sym2.mem_mk_left _ _
    have hv_mem : vF ∈ D.G.ends D.e := by rw [hends_e]; exact Sym2.mem_mk_right _ _
    have hne_u : ∃ hu : u < D.cfg.n,
        (D.G.miss D.cfg.Δ D.χ_view ⟨u, hu⟩ ∩ Finset.Icc 1 (D.G.deg ⟨u, hu⟩)).Nonempty :=
      ⟨hu_lt, exists_miss_le_deg_of_uncolored hinv.isPartial hwords_1 heE hu_mem he_uncol⟩
    have hne_v : ∃ hv : w0 < D.cfg.n,
        (D.G.miss D.cfg.Δ D.χ_view ⟨w0, hv⟩ ∩ Finset.Icc 1 (D.G.deg ⟨w0, hv⟩)).Nonempty :=
      ⟨hv_lt, exists_miss_le_deg_of_uncolored hinv.isPartial hwords_1 heE hv_mem he_uncol⟩
    sep_step; sep_step; sep_step; sep_step
    sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets⟩ :
      Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
        (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) with hcu_raw
    sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets⟩ :
      Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
        (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) with hcv_raw
    have hcu_miss : cu ∈ D.G.miss D.cfg.Δ D.χ_view uF := hcu_raw hu_lt
    have hcv_miss : cv ∈ D.G.miss D.cfg.Δ D.χ_view vF := hcv_raw hv_lt
    have hcu_Icc : cu ∈ Finset.Icc 1 D.cfg.Δ := Finset.mem_Icc.mpr (mem_miss.mp hcu_miss).1
    have hcv_Icc : cv ∈ Finset.Icc 1 D.cfg.Δ := Finset.mem_Icc.mpr (mem_miss.mp hcv_miss).1
    -- Repack `alg1CopyMem` before calling `fDirect` or `fPaths`
    have hrepack :
        Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
          D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, D.remCap, 0, 0] *
        Assn.list D.ccfg.vInPhi (vInPhiList D.G D.phiL) *
        Assn.list D.ccfg.inPhiC (inPhiCList D.cfg.m D.phiL D.cL) *
        Assn.list D.ccfg.phiArr (edgeNatList D.phiL ++ List.replicate (D.ccfg.capPC - D.phiL.length) 0) *
        Assn.list D.ccfg.cArr (edgeNatList D.cL ++ List.replicate (D.ccfg.capPC - D.cL.length) 0) *
        Assn.free D.ccfg.bufU D.ccfg.bufCap *
        Assn.free D.ccfg.bufV D.ccfg.bufCap *
        (D.ccfg.tmp4 ↦ 0) * (D.ccfg.tmp4 + 1 ↦ 0) *
        (D.ccfg.tmp4 + 2 ↦ 0) * (D.ccfg.tmp4 + 2 + 1 ↦ 0) ≤
        alg1CopyMem cs D.ccfg D.G D.phiL D.cL D.remCap 0 := by
      unfold alg1CopyMem alg1CopyHdr
      rw [htmp4_s, htmp2_s]
      sep_entail
    sep_apply hrepack
    sep_step
    · -- Branch 2: `cu == cv` (Type II)
      have hdir_ns : D.numSets + 2 ≤ D.vcfg.cap := by omega
      have hmiss_ends : ∀ w ∈ D.G.ends D.e, cu ∈ D.G.miss D.cfg.Δ D.χ_view w := by
        intro w hw; rw [hends_e, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hcu_miss
        · exact hcond_1 ▸ hcv_miss
      sep_step from (⟨D.cfg, D.vcfg, D.ccfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
          D.phiL, D.cL, D.remCap, D.e, cu⟩ : Alg1DirectData) with hns_dir
      sep_run
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.le_iSup_of bh (Assn.le_iSup_of vh (Assn.le_iSup_of cs
          (Assn.le_iSup_of (Function.update D.χ_view D.e (some cu))
            (Assn.le_iSup_of numSets' (Assn.le_iSup_of D.phiL
              (Assn.le_iSup_of (D.cL ++ [D.e]) (Assn.le_iSup_of (D.remCap - 1) le_rfl))))))))
        le_rfl)
      sep_entail
      refine ⟨u, w0, cu, cv,
        fun _ => ⟨hu_lt, hv_lt, hends_e, hcu_miss, hcv_miss⟩, fun ch hch => ?_⟩
      obtain ⟨hcu1, hcv1, hpm1, hpm2⟩ := hch he_not
      have hceq : ch.pickMiss D.toState.χ (ch.orient D.e).1 =
          ch.pickMiss D.toState.χ (ch.orient D.e).2 := by
        change ch.pickMiss D.χ_view (ch.orient D.e).1 = ch.pickMiss D.χ_view (ch.orient D.e).2
        rw [hpm1, hpm2, hcond_1]
      dsimp only [whileStep]
      rw [ite_eq_right he_not, ite_eq_left hceq]
      dsimp only [Alg1WhileStepData.toState]
      rw [hpm1]
      refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl, ?_⟩, fun hlt => by omega⟩
      simp [List.toFinset_append]
    · -- Branch 3: `cu ≠ cv` (Type III)
      have hcall_paths :
          ∀ (u' v' : Fin D.cfg.n) (cu' cv' : ℕ),
            (u', v', cu', cv') = (if cu = D.β ∨ cv = D.α then (vF, uF, cv, cu) else (uF, vF, cu, cv)) →
            D.G.ends D.e = s(u', v') ∧
            cu' ∈ D.G.miss D.cfg.Δ D.χ_view u' ∧
            cv' ∈ D.G.miss D.cfg.Δ D.χ_view v' ∧
            cu' ≠ cv' ∧ cu' ≠ D.β ∧ cv' ≠ D.α := by
        intro u' v' cu' cv' heq
        split_ifs at heq with hsw
        · rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
          rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          refine ⟨hends_e.trans Sym2.eq_swap, hcv_miss, hcu_miss, Ne.symm hcond_1, ?_, ?_⟩
          · rcases hsw with h1 | h2
            · intro h; exact hcond_1 (h1.trans h.symm)
            · rw [h2]; exact hαβ
          · rcases hsw with h1 | h2
            · rw [h1]; exact hαβ.symm
            · intro h; exact hcond_1 (h.trans h2.symm)
        · push Not at hsw
          rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
          rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact ⟨hends_e, hcu_miss, hcv_miss, hcond_1, hsw.1, hsw.2⟩
      sep_step -- `if cu == β`
      · -- `cu == D.β`: call `fPaths` with swapped `(v, u, cv, cu)`
        have hsw_cond : cu = D.β ∨ cv = D.α := Or.inl hcond_2
        obtain ⟨hends', hcu', hcv', hne', hcuβ', hcvα'⟩ :=
          hcall_paths vF uF cv cu (by simp [hsw_cond])
        set DP : Alg1PathsData :=
          ⟨D.cfg, D.vcfg, D.ccfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
            D.phiL, D.cL, D.remCap, D.e, vF, uF, cv, cu, D.α, D.β⟩
        sep_step from DP with hrem' hns' hlen' hfit htrunc
        dsimp only [DP] at hrem' hns' hlen' hfit htrunc
        sep_run
        · have hDP_rem : DP.remCap = D.remCap := rfl
          have hle := step_cred_paths_le hcred (c := 220) (le_refl _)
            (by omega : 1 ≤ D.remCap - remCap') (by omega)
          zify at hle; rw [hDP_rem]; omega
        · exact ⟨u, w0, cu, cv,
            fun _ => ⟨hu_lt, hv_lt, hends_e, hcu_miss, hcv_miss⟩,
            whileStep_typeIII_post D (uF := uF) (vF := vF) he_not he_notPhi hcond_1
              (by simp [hsw_cond]) hfit htrunc⟩
      · -- `cu ≠ D.β`
        sep_step -- `if cv == α`
        · -- `cu ≠ D.β`, `cv == D.α`: call `fPaths` with swapped `(v, u, cv, cu)`
          have hsw_cond : cu = D.β ∨ cv = D.α := Or.inr hcond_3
          obtain ⟨hends', hcu', hcv', hne', hcuβ', hcvα'⟩ :=
            hcall_paths vF uF cv cu (by simp [hsw_cond])
          set DP : Alg1PathsData :=
            ⟨D.cfg, D.vcfg, D.ccfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
              D.phiL, D.cL, D.remCap, D.e, vF, uF, cv, cu, D.α, D.β⟩
          sep_step from DP with hrem' hns' hlen' hfit htrunc
          dsimp only [DP] at hrem' hns' hlen' hfit htrunc
          sep_run
          · have hDP_rem : DP.remCap = D.remCap := rfl
            have hle := step_cred_paths_le hcred (c := 220) (le_refl _)
              (by omega : 1 ≤ D.remCap - remCap') (by omega)
            zify at hle; rw [hDP_rem]; omega
          · exact ⟨u, w0, cu, cv,
              fun _ => ⟨hu_lt, hv_lt, hends_e, hcu_miss, hcv_miss⟩,
              whileStep_typeIII_post D (uF := uF) (vF := vF) he_not he_notPhi hcond_1
                (by simp [hsw_cond]) hfit htrunc⟩
        · -- `cu ≠ D.β`, `cv ≠ D.α`: call `fPaths` with unswapped `(u, v, cu, cv)`
          have hsw_not : ¬ (cu = D.β ∨ cv = D.α) := by rintro (h | h) <;> contradiction
          obtain ⟨hends', hcu', hcv', hne', hcuβ', hcvα'⟩ :=
            hcall_paths uF vF cu cv (by simp [hsw_not])
          set DP : Alg1PathsData :=
            ⟨D.cfg, D.vcfg, D.ccfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
              D.phiL, D.cL, D.remCap, D.e, uF, vF, cu, cv, D.α, D.β⟩
          sep_step from DP with hrem' hns' hlen' hfit htrunc
          dsimp only [DP] at hrem' hns' hlen' hfit htrunc
          sep_run
          · have hDP_rem : DP.remCap = D.remCap := rfl
            have hle := step_cred_paths_le hcred (c := 220) (le_refl _)
              (by omega : 1 ≤ D.remCap - remCap') (by omega)
            zify at hle; rw [hDP_rem]; omega
          · exact ⟨u, w0, cu, cv,
              fun _ => ⟨hu_lt, hv_lt, hends_e, hcu_miss, hcv_miss⟩,
              whileStep_typeIII_post D (uF := uF) (vF := vF) he_not he_notPhi hcond_1
                (by simp [hsw_not]) hfit htrunc⟩

/-! ### 6. Module bundle (`alg1WhileMod`) -/

/-- Non-recursive module bundling the single-step Algorithm 1 procedures. -/
def alg1WhileMod : Module String :=
  ⟨[("alg1WhileCaseDirect", fun idx => alg1WhileCaseDirect (idx "bipViewSetColor")),
    ("alg1CommitFlip", fun idx => alg1CommitFlip (idx "bipViewFlipBuf")),
    ("alg1WhileCheckHit", fun idx => alg1WhileCheckHit (idx "alg1CommitFlip")),
    ("alg1ZeroBothBufs", fun idx => alg1ZeroBothBufs (idx "alg1ZeroPrefix")),
    ("alg1WhileFinishPaths", fun idx =>
      alg1WhileFinishPaths (idx "alg1WhileCheckHit") (idx "alg1ZeroBothBufs")),
    ("alg1WhileCasePathV", fun idx =>
      alg1WhileCasePathV (idx "bipViewTraversePath") (idx "alg1WhileFinishPaths") (idx "alg1ZeroBothBufs")),
    ("alg1WhileCasePaths", fun idx =>
      alg1WhileCasePaths (idx "bipViewTraversePath") (idx "alg1WhileCasePathV") (idx "alg1ZeroPrefix")),
    ("alg1WhileStep", fun idx =>
      alg1WhileStep (idx "bipBaseGetEnds") (idx "bipViewMissingColor")
        (idx "alg1WhileCaseDirect") (idx "alg1WhileCasePaths"))]⟩

theorem alg1WhileMod_noRand : alg1WhileMod.NoRand := by
  unfold alg1WhileMod; wram_no_rand

/-- Uniform per-step potential existence for `alg1WhileStep` from `MeetsO` callee bounds. -/
theorem alg1WhileMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpW : alg1WhileMod.Placed p idx)
    (hBEnds : MeetsO w p (idx "bipBaseGetEnds") bipBaseGetEndsPairSpec fun _ _ => 1)
    (hVSet : MeetsO w p (idx "bipViewSetColor") bipViewSetColorSpec fun _ _ => 1)
    (hVMiss : MeetsO w p (idx "bipViewMissingColor") bipViewMissingColorSpec fun _ _ => 1)
    (hTrav : MeetsO w p (idx "bipViewTraversePath") bipViewTraversePathSpec
      fun D _ => traverseLen D + 1)
    (hFlip : MeetsO w p (idx "bipViewFlipBuf") bipViewFlipBufSpec fun D _ => flipPathLen D + 1)
    (hZero : MeetsO w p (idx "alg1ZeroPrefix") alg1ZeroPrefixSpec fun x _ => x.1.length + 1) :
    ∃ stepCred : ℕ,
      Meets w p (idx "alg1WhileStep") ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0) := by
  have hDirO := alg1WhileCaseDirect_meetsO
    (hpW.get (n := "alg1WhileCaseDirect") (b := fun idx => alg1WhileCaseDirect (idx "bipViewSetColor"))
      (by simp [alg1WhileMod])) hVSet
  have hCFO := alg1CommitFlip_meetsO
    (hpW.get (n := "alg1CommitFlip") (b := fun idx => alg1CommitFlip (idx "bipViewFlipBuf"))
      (by simp [alg1WhileMod])) hFlip
  have hCheckO := alg1WhileCheckHit_meetsO
    (hpW.get (n := "alg1WhileCheckHit") (b := fun idx => alg1WhileCheckHit (idx "alg1CommitFlip"))
      (by simp [alg1WhileMod])) hCFO
  obtain ⟨KEnds, hEnds⟩ := hBEnds
  obtain ⟨KMiss, hMiss⟩ := hVMiss
  obtain ⟨KDir, hDir⟩ := hDirO
  obtain ⟨KTrav, hTrav'⟩ := hTrav
  obtain ⟨KCheck, hCheck'⟩ := hCheckO
  obtain ⟨KZero, hZero'⟩ := hZero
  have hZeroBoth := alg1ZeroBothBufs_meets (KZero := KZero)
    (hpW.get (n := "alg1ZeroBothBufs") (b := fun idx => alg1ZeroBothBufs (idx "alg1ZeroPrefix"))
      (by simp [alg1WhileMod])) hZero'
  have hFinish := alg1WhileFinishPaths_meets
    (hpW.get (n := "alg1WhileFinishPaths")
      (b := fun idx => alg1WhileFinishPaths (idx "alg1WhileCheckHit") (idx "alg1ZeroBothBufs"))
      (by simp [alg1WhileMod])) hCheck' hZeroBoth
  set CPathV := KTrav + KCheck + 2 * KZero + 200
  set CPaths := CPathV + KTrav + KZero + 120
  set CStep := CPaths + KEnds * 1 + 2 * (KMiss * 1) + KDir * 1 + 220
  have hPathV := alg1WhileCasePathV_meets (stepCred := CPathV) (le_refl _)
    (hpW.get (n := "alg1WhileCasePathV")
      (b := fun idx => alg1WhileCasePathV (idx "bipViewTraversePath") (idx "alg1WhileFinishPaths")
        (idx "alg1ZeroBothBufs"))
      (by simp [alg1WhileMod])) hTrav' hFinish hZeroBoth
  have hPaths := alg1WhileCasePaths_meets (stepCred := CPaths) (le_refl _)
    (hpW.get (n := "alg1WhileCasePaths")
      (b := fun idx => alg1WhileCasePaths (idx "bipViewTraversePath") (idx "alg1WhileCasePathV")
        (idx "alg1ZeroPrefix"))
      (by simp [alg1WhileMod])) hTrav' hPathV hZero'
  refine ⟨CStep, alg1WhileStep_meets (le_refl _)
    (hpW.get (n := "alg1WhileStep")
      (b := fun idx => alg1WhileStep (idx "bipBaseGetEnds") (idx "bipViewMissingColor")
        (idx "alg1WhileCaseDirect") (idx "alg1WhileCasePaths"))
      (by simp [alg1WhileMod])) hEnds hMiss hDir hPaths⟩

end Sec3

end Vizing
