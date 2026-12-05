module

public import Vizing.DS9.UCompInsertHelpers
public import Vizing.DS9.ColoringOps
public import Vizing.DS9.IntrusiveDLL
public import Vizing.DS.VertexSetsBasic
public import Vizing.DS.IdxSetBasic

/-!
# U-component insertion (`Insert_U(g)`, Section 5.2 and Section 9)

Implements and verifies `O(1)` insertion of u-edges and u-fans into `UCompDS`
(`ds.tex`, Section 9):

* `uWriteCompRec`: writes 8 words into `compRec[8*id .. 8*id+7]` (`MeetsPriv`, `O(1)`).
* `uAllocIdRaw`: pops a free slot from `freeId` or allocates `freshId` (`MeetsPriv`, `O(1)`).
* `uInsertEdgeCommit` / `uInsertEdge`: `Insert_U` for a u-edge `ge = ⟨u, v, e, alpha⟩` (`OMeets`,
  `O(1)`), proving Section 5.2's `EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge)`.
* `uInsertFanCommit` / `uInsertFan`: `Insert_U` for a u-fan `gf = ⟨u, v, wv, e1, e2, alpha, beta⟩`
  (`OMeets`, `O(1)`), proving Section 5.2's `EdgeGraph.IsInsertResult G cCfg.κ χ U (.fan gf)`.

Departure from the paper: `ds.tex:48` claims that at most 3 queries to `ψ` suffice to check if
`U ∪ {g}` is separable, omitting edge-disjointness (Definition 5.3(1)). Both `uInsertEdge` and
`uInsertFan` also check and maintain the edge-indexed array `edgeOwner` to enforce edge-disjointness
in `O(1)` time. See `corrections/paper.md`, "`Insert_U`, the check of separability".
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `coloringDS` invariance under non-`φ'` dictionary updates -/

/-- Updating dictionary keys outside `tag = 0` (`φ'`) preserves `coloringDS`. -/
theorem coloringDS_of_preservesNonPsi {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds ds' : DictState} (hpres : DictPreservesNonPsi ds ds') :
    coloringDS w cH cfg G χ ds ≤ coloringDS w cH cfg G χ ds' * Assn.gc := by
  rw [coloringDS_eq]
  refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
    Assn.iSup_le_iff'.mpr fun degL => Assn.iSup_le_iff'.mpr fun activeL =>
    Assn.iSup_le_iff'.mpr fun phiL => Assn.iSup_le_iff'.mpr fun actLen => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  have hS' : ColoringStateInv cfg G χ phiL ds' :=
    { hS with
      phiDict := hpres.preserves_phiDict hS.phiDict
      dictOpen := hpres.eq_dictHandle.trans hS.dictOpen
      dictCap := hpres.eq_dictCap.trans hS.dictCap
      tag2_empty := hpres.preserves_tag2_empty hS.tag2_empty
      dictColorsFit := hpres.preserves_dictColorsFit hS.dictColorsFit
      dictKeysFit := hpres.preserves_dictKeysFit hS.dictKeysFit }
  simpa only [mul_assoc] using coloringDS_intro (w := w) (cH := cH) hG hS' hW

/-! ### `uWriteCompRec`: write 8 words to `compRec[8*id .. 8*id+7]` -/

/-- Write 8 words `[w0, ..., w7]` to `compRec[8*id .. 8*id+7]`. -/
wram_def uWriteCompRec (compRec, id, w0, w1, w2, w3, w4, w5, w6, w7) {
  base := compRec + 8 * id
  mem[base] := w0
  mem[base + 1] := w1
  mem[base + 2] := w2
  mem[base + 3] := w3
  mem[base + 4] := w4
  mem[base + 5] := w5
  mem[base + 6] := w6
  mem[base + 7] := w7
  return 0
}

/-- Specification of `uWriteCompRec`: overwrites `compRecL[8*id .. 8*id+7]` with
`[w0, w1, w2, w3, w4, w5, w6, w7]`. -/
def uWriteCompRecSpec : Spec (List ℕ) where
  pre := fun compRecL args =>
    ⨆ (compRec : ℕ) (id : ℕ) (w0 : ℕ) (w1 : ℕ) (w2 : ℕ) (w3 : ℕ)
      (w4 : ℕ) (w5 : ℕ) (w6 : ℕ) (w7 : ℕ),
    ⌜args = [compRec, id, w0, w1, w2, w3, w4, w5, w6, w7] ∧ 8 * id + 8 ≤ compRecL.length⌝ *
    Assn.list compRec compRecL
  post := fun compRecL args r =>
    ⨆ (compRec : ℕ) (id : ℕ) (w0 : ℕ) (w1 : ℕ) (w2 : ℕ) (w3 : ℕ)
      (w4 : ℕ) (w5 : ℕ) (w6 : ℕ) (w7 : ℕ) (compRecL' : List ℕ),
    ⌜args = [compRec, id, w0, w1, w2, w3, w4, w5, w6, w7] ∧ r = 0 ∧
      compRecL'.length = compRecL.length ∧
      (∀ j k, 8 * j + k < compRecL.length → k < 8 →
        compRecL'.getD (8 * j + k) 0 =
          if j = id then [w0, w1, w2, w3, w4, w5, w6, w7].getD k 0
          else compRecL.getD (8 * j + k) 0)⌝ *
    Assn.list compRec compRecL'

theorem uWriteCompRec_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some uWriteCompRec) :
    MeetsPriv w p f (uWriteCompRecSpec.withCost fun _ _ => 70) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter compRecL with hbound
  sep_words
  sep_step; subst hbase
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hlen :
      ((((((((compRecL.set (8 * id) w0).set (8 * id + 1) w1).set (8 * id + 2) w2).set
        (8 * id + 3) w3).set (8 * id + 4) w4).set (8 * id + 5) w5).set
        (8 * id + 6) w6).set (8 * id + 7) w7).length = compRecL.length := by simp
  have heq : ∀ j k, 8 * j + k < compRecL.length → k < 8 →
      ((((((((compRecL.set (8 * id) w0).set (8 * id + 1) w1).set (8 * id + 2) w2).set
        (8 * id + 3) w3).set (8 * id + 4) w4).set (8 * id + 5) w5).set
        (8 * id + 6) w6).set (8 * id + 7) w7).getD (8 * j + k) 0 =
        if j = id then [w0, w1, w2, w3, w4, w5, w6, w7].getD k 0
        else compRecL.getD (8 * j + k) 0 := by
    intro j k hjk hk
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    by_cases hj : j = id
    · subst hj
      simp only [↓reduceIte]
      interval_cases k <;> simp [List.getElem_set_self, List.getElem_set_ne, show (8 * j + 0) = 8 * j by omega]
    · simp only [hj, ↓reduceIte, List.getD_eq_getElem _ _ hjk]
      have h0 : 8 * id ≠ 8 * j + k := by omega
      have h1 : 8 * id + 1 ≠ 8 * j + k := by omega
      have h2 : 8 * id + 2 ≠ 8 * j + k := by omega
      have h3 : 8 * id + 3 ≠ 8 * j + k := by omega
      have h4 : 8 * id + 4 ≠ 8 * j + k := by omega
      have h5 : 8 * id + 5 ≠ 8 * j + k := by omega
      have h6 : 8 * id + 6 ≠ 8 * j + k := by omega
      have h7 : 8 * id + 7 ≠ 8 * j + k := by omega
      simp [List.getElem_set_ne, h0, h1, h2, h3, h4, h5, h6, h7]
  sep_step

/-! ### `uAllocIdRaw`: allocate a free slot ID from `freeId` stack or `freshId` -/

/-- Allocate a free component ID from the `freeId` stack (if nonempty) or by bumping `freshId`. -/
wram_def uAllocIdRaw (uH) {
  ft := mem[uH + 1]
  if 0 < ft {
    ft := ft - 1
    mem[uH + 1] := ft
    freeId := mem[uH + 3]
    id := mem[freeId + ft]
    mem[freeId + ft] := 0
    return id
  }
  fr := mem[uH]
  mem[uH] := fr + 1
  return fr
}

/-- Specification of `uAllocIdRaw`: pops from `freeId` when `0 < freeTop`, else increments
`freshId`, returning an unused slot `id < freshId'` and updating `(freshId, freeTop, freeL)` so
the free-stack invariant holds after setting `idMap id := some g`. -/
def uAllocIdRawSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL) args =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ U.card < cCfg.m ∧ UCompWordOk w cCfg uCfg ∧
      UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL⌝ *
    Assn.list uH (uCfg.header freshId freeTop) * Assn.list uCfg.freeId freeL
  post := fun (cCfg, uCfg, _, U, idMap, _, _, _, _, _, _) args id =>
    ⨆ (uH : ℕ) (freshId' : ℕ) (freeTop' : ℕ) (freeL' : List ℕ),
    ⌜args = [uH] ∧ id < freshId' ∧ freshId' ≤ cCfg.m ∧ freeTop' ≤ freshId' ∧
      idMap id = none ∧
      (∀ j ≥ freshId', j ≠ id → idMap j = none) ∧
      (∀ g ∈ U, ∃ j < freshId', j ≠ id ∧ idMap j = some g) ∧
      freeL'.length = cCfg.m ∧ (freeL'.take freeTop').Nodup ∧
      (∀ (g : UComponent ℕ ℕ) (j : ℕ), j ∈ freeL'.take freeTop' ↔
        j < freshId' ∧ Function.update idMap id (some g) j = none) ∧
      (∀ k, freeTop' ≤ k → k < cCfg.m → freeL'.getD k 0 = 0)⌝ *
    Assn.list uH (uCfg.header freshId' freeTop') * Assn.list uCfg.freeId freeL'

theorem uAllocIdRaw_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some uAllocIdRaw) :
    MeetsPriv w p f ((uAllocIdRawSpec w).withCost fun _ _ => 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL⟩ with hcard hW hI
  sep_words
  have hfree_len := hI.freeL_len
  have hcard_eq := hI.card_add_freeTop
  sep_step; dsimp [UCompCfg.header] at hft; rcases hft.symm with rfl
  sep_step
  · -- `0 < freeTop`: pop `id := freeL[freeTop - 1]`
    have hft_pos : 0 < freeTop := by wr_omega
    have hft_lt_m : freeTop - 1 < cCfg.m := by have := hI.freeTop_le; have := hI.fresh_le; omega
    have hhdr_eq : (uCfg.header freshId freeTop).set 1 (freeTop - 1) =
        uCfg.header freshId (freeTop - 1) := by simp [UCompCfg.header]
    sep_step; sep_step
    sep_step; sep_step
    rw [hhdr_eq]
    sep_step; sep_step; dsimp [UCompCfg.header] at hfreeId; rcases hfreeId.symm with rfl
    sep_step; sep_step
    sep_step; sep_step
    set id := freeL[freeTop - 1]'(by wr_omega) with hid_def
    have hid_mem_take : id ∈ freeL.take freeTop := by
      rw [List.mem_iff_getElem]
      refine ⟨freeTop - 1, by simp [hfree_len]; omega, ?_⟩
      simp [List.getElem_take, hid_def]
    have ⟨hid_lt, hid_none⟩ := (hI.free_mem_iff id).mp hid_mem_take
    set freeL' := freeL.set (freeTop - 1) 0 with hfreeL'_def
    have htake_eq : freeL'.take (freeTop - 1) = freeL.take (freeTop - 1) := by
      refine List.ext_getElem (by simp [hfreeL'_def]) fun i hi _ => ?_
      have hi_lt : i < freeTop - 1 := by simp [hfreeL'_def, hfree_len] at hi; omega
      simp [List.getElem_take, hfreeL'_def, List.getElem_set_ne (by omega : freeTop - 1 ≠ i)]
    have htake_split : freeL.take freeTop = freeL.take (freeTop - 1) ++ [id] := by
      conv_lhs => rw [show freeTop = (freeTop - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hnd_split : (freeL.take (freeTop - 1)).Nodup ∧ id ∉ freeL.take (freeTop - 1) := by
      have hnd := hI.free_nodup
      rw [htake_split, List.nodup_append] at hnd
      exact ⟨hnd.1, fun hm => hnd.2.2 id hm id (List.mem_singleton_self _) rfl⟩
    have hfree'_len : freeL'.length = cCfg.m := by simp [hfreeL'_def, hfree_len]
    have hfree'_nodup : (freeL'.take (freeTop - 1)).Nodup := by rw [htake_eq]; exact hnd_split.1
    have hfree'_mem : ∀ (g : UComponent ℕ ℕ) (j : ℕ), j ∈ freeL'.take (freeTop - 1) ↔
        j < freshId ∧ Function.update idMap id (some g) j = none := by
      intro g j; rw [htake_eq]
      constructor
      · intro hj
        have hne : j ≠ id := fun h => hnd_split.2 (h ▸ hj)
        have hmem_all : j ∈ freeL.take freeTop := by
          rw [htake_split]; exact List.mem_append_left _ hj
        have ⟨hlt, hnone⟩ := (hI.free_mem_iff j).mp hmem_all
        exact ⟨hlt, by rw [Function.update_of_ne hne]; exact hnone⟩
      · rintro ⟨hlt, hnone⟩
        have hne : j ≠ id := fun h => by subst h; rw [Function.update_self] at hnone; cases hnone
        rw [Function.update_of_ne hne] at hnone
        have hmem_all := (hI.free_mem_iff j).mpr ⟨hlt, hnone⟩
        rw [htake_split, List.mem_append, List.mem_singleton] at hmem_all
        exact hmem_all.resolve_right hne
    have hfree'_zero : ∀ k, freeTop - 1 ≤ k → k < cCfg.m → freeL'.getD k 0 = 0 := by
      intro k hk1 hk2
      rw [List.getD_eq_getElem _ _ (by omega)]
      by_cases hkeq : k = freeTop - 1
      · subst hkeq; simp [hfreeL'_def, List.getElem_set_self]
      · simp only [hfreeL'_def, List.getElem_set_ne (by omega : freeTop - 1 ≠ k)]
        have := hI.free_zero k (by omega) hk2
        rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hU_lt : ∀ g ∈ U, ∃ j < freshId, j ≠ id ∧ idMap j = some g := by
      intro g hg
      obtain ⟨j, hj_lt, hj_eq⟩ := hI.U_mem_id g hg
      exact ⟨j, hj_lt, (fun h => by subst h; rw [hid_none] at hj_eq; cases hj_eq), hj_eq⟩
    have hge_id : ∀ j ≥ freshId, j ≠ id → idMap j = none := fun j hj _ => hI.id_ge_fresh j hj
    have hft'_le : freeTop - 1 ≤ freshId := by have := hI.freeTop_le; omega
    have hfresh_le := hI.fresh_le
    sep_step
  · -- `freeTop = 0`: bump `freshId`
    have hft0 : freeTop = 0 := by wr_omega
    have hfresh_lt : freshId < cCfg.m := by omega
    have hfresh1_lt : freshId + 1 < 2 ^ w := by have := hW.rec_lt; have := hI.m_eq; omega
    sep_step
    sep_step; dsimp [UCompCfg.header] at hfr; rcases hfr.symm with rfl
    sep_step
    have hhdr_eq : (uCfg.header freshId freeTop).set 0 (freshId + 1) =
        uCfg.header (freshId + 1) freeTop := by simp [UCompCfg.header]
    have hid_none : idMap freshId = none := hI.id_ge_fresh freshId le_rfl
    have hge_id : ∀ j ≥ freshId + 1, j ≠ freshId → idMap j = none :=
      fun j hj _ => hI.id_ge_fresh j (by omega)
    have hU_lt : ∀ g ∈ U, ∃ j < freshId + 1, j ≠ freshId ∧ idMap j = some g := by
      intro g hg
      obtain ⟨j, hj_lt, hj_eq⟩ := hI.U_mem_id g hg
      exact ⟨j, by omega, by omega, hj_eq⟩
    have hfree'_mem : ∀ (g : UComponent ℕ ℕ) (j : ℕ), j ∈ freeL.take freeTop ↔
        j < freshId + 1 ∧ Function.update idMap freshId (some g) j = none := by
      intro g j
      simp only [hft0, List.take_zero, List.not_mem_nil, false_iff]
      rintro ⟨hlt, hnone⟩
      by_cases hji : j = freshId
      · subst hji; rw [Function.update_self] at hnone; cases hnone
      · rw [Function.update_of_ne hji] at hnone
        have hmem := (hI.free_mem_iff j).mpr ⟨by omega, hnone⟩
        simp [hft0] at hmem
    have hfree'_zero := hI.free_zero
    have hfree'_nodup := hI.free_nodup
    have hft'_le : freeTop ≤ freshId + 1 := by omega
    have hfresh'_le : freshId + 1 ≤ cCfg.m := by omega
    rw [hhdr_eq]
    sep_step

/-! ### `uInsertEdgeCommit` and `uInsertEdge` -/

/-- Straight-line commit of a validated, disjoint, unassigned u-edge `⟨u, v, e, alpha⟩` into
`UCompDS`. Returns `id + 1`. -/
wram_def uInsertEdgeCommit (fAllocId fWriteRec fDllPrep fDictIns fVSetDel : ℕ)
    (uH, u, v, e, alpha) {
  id := fAllocId(uH)
  compRec := mem[uH + 2]
  dummy := fWriteRec(compRec, id, 1, u, v, 0, e, 0, alpha, 0)
  ow := mem[uH + 4]
  mem[ow + e] := id + 1
  ueHead := mem[uH + 6]
  uePrev := mem[uH + 7]
  ueNext := mem[uH + 8]
  dummy := fDllPrep(ueHead, uePrev, ueNext, alpha, id)
  dictH := mem[uH + 12]
  dummy := fDictIns(dictH, 4 * u + 1, alpha, id)
  cbarH := mem[uH + 9]
  dummy := fVSetDel(cbarH, u, alpha)
  return id + 1
}

/-- Specification of `uInsertEdgeCommit`. -/
def uInsertEdgeCommitSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ),
    ⌜args = [uH, u, v, e, alpha] ∧ u < cCfg.n ∧ v < cCfg.n ∧ e < cCfg.m ∧
      1 ≤ alpha ∧ alpha ≤ cCfg.κ ∧
      G.ends e = s(u, v) ∧ (∀ g ∈ U, e ∉ g.edges) ∧ ds (keyPsi u alpha) = none⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ) (id : ℕ),
    let ge : UEdge ℕ ℕ := ⟨u, v, e, alpha⟩
    ⌜args = [uH, u, v, e, alpha] ∧ r = id + 1 ∧ id < cCfg.m ∧ idMap id = none ∧
      DictPreservesNonPsi ds ds' ∧ ds' = Function.update ds (keyPsi u alpha) (some id)⌝ *
    uCompDS w uH cCfg uCfg G χ (insert (.edge ge) U) (Function.update idMap id (some (.edge ge))) ds'

theorem uInsertEdgeCommit_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fAllocId fWriteRec fDllPrep fVSetDel : ℕ}
    (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uInsertEdgeCommit fAllocId fWriteRec fDllPrep dp.fInsert fVSetDel))
    (isPriv : ℕ → Bool)
    (hAlloc : OMeets (rdictOracle w dp isPriv) w p fAllocId
      (((uAllocIdRawSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hWrite : OMeets (rdictOracle w dp isPriv) w p fWriteRec
      ((uWriteCompRecSpec.withCost fun _ _ => 70).toOSpec DictState))
    (hDllPrep : OMeets (rdictOracle w dp isPriv) w p fDllPrep
      (((dllPrependSpec w).withCost fun _ _ => 65).toOSpec DictState))
    (hVSetDel : OMeets (rdictOracle w dp isPriv) w p fVSetDel
      ((vsetsDeleteSpec.withCost fun _ _ => 160).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uInsertEdgeCommitSpec w).withCost fun _ _ => 520) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hu hv he hα1 hα2 hend hunowned hpsi_none
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have he_mem : e ∈ G.edges := by rw [hI.edges_eq]; exact Finset.mem_range.mpr he
  have hcard : U.card < cCfg.m := by
    have := card_lt_of_unowned_edge hI.struct_sep he_mem hunowned
    rwa [hI.edges_eq, Finset.card_range] at this
  sep_step from (cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL) with
    hid_lt_fresh' hfresh'_le hfreeTop'_le hid_none hid_ge' hU_lt' hfreeL'_len hfree'_nodup
    hfree'_mem hfree'_zero
  have hid_lt_m : id < cCfg.m := lt_of_lt_of_le hid_lt_fresh' hfresh'_le
  have hid_lt_um : id < uCfg.m := by have := hI.m_eq; omega
  have hrec_len := hI.compRecL_len
  have how_len := hI.ownerL_len
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step from compRecL with hcompRecL'_len hcompRecL'_eq
  sep_step; dsimp [UCompCfg.header] at how; subst how
  have hid1_lt : id + 1 < 2 ^ w := by have := hW.rec_lt; have := hI.m_eq; omega
  sep_step
  sep_step; dsimp [UCompCfg.header] at hueHead; subst hueHead
  sep_step; dsimp [UCompCfg.header] at huePrev; subst huePrev
  sep_step; dsimp [UCompCfg.header] at hueNext; subst hueNext
  have hα_ltK : alpha < uCfg.κ + 1 := by have := hI.κ_eq; omega
  have hum_lt : uCfg.m < 2 ^ w := by have := hW.rec_lt; omega
  have hbuck_none : ueBucket uCfg.m idMap id = none := by
    simp [ueBucket, hid_lt_um, hid_none]
  sep_step from (uCfg.κ + 1, uCfg.m, ueBucket uCfg.m idMap)
  sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
  set ge : UEdge ℕ ℕ := ⟨u, v, e, alpha⟩
  have hvalid : IsStructurallyValid G cCfg.κ (.edge ge) := ⟨he_mem, hend, hα1, hα2⟩
  have hcomp_eq : ∀ j < cCfg.m, ∀ k < 8,
      compRecL'.getD (8 * j + k) 0 =
        (compRecord (Function.update idMap id (some (.edge ge)) j)).getD k 0 := by
    intro j hj k hk
    rw [hcompRecL'_eq j k (by rw [hrec_len]; omega) hk]
    by_cases hji : j = id
    · subst hji; simp [compRecord, ge]
    · simp only [hji, ↓reduceIte, Function.update_of_ne hji]
      exact hI.compRecL_eq j hj k hk
  have how_eq : ∀ e' < cCfg.m,
      (ownerL.set e (id + 1)).getD e' 0 = if e' = ge.edge then id + 1 else ownerL.getD e' 0 := by
    intro e' he'
    rw [List.getD_eq_getElem _ _ (by simp [how_len]; omega)]
    by_cases h : e' = e
    · subst h; simp [ge, List.getElem_set_self]
    · simp only [ge, h, ↓reduceIte, List.getElem_set_ne (Ne.symm h)]
      rw [List.getD_eq_getElem _ _ (by rw [how_len]; omega)]
  have hI' : UCompInv cCfg uCfg G (insert (.edge ge) U)
      (Function.update idMap id (some (.edge ge)))
      (Function.update ds (keyPsi u alpha) (some id))
      freshId' freeTop' compRecL' freeL' (ownerL.set e (id + 1)) :=
    hI.insert_edge hvalid hunowned hpsi_none hid_lt_fresh' hfresh'_le hfreeTop'_le hid_none
      hid_ge' hU_lt' hfreeL'_len hfree'_nodup (hfree'_mem (.edge ge)) hfree'_zero
      (by rw [hcompRecL'_len, hrec_len]) hcomp_eq (by simp [how_len]) how_eq
  have hkeyu : 4 * u + 1 < 2 ^ w := by have := hW.key_lt; omega
  have hopen : ds (3, 0) = some uCfg.dictH := hI.dictOpen
  have hcr : ColorInRange ds alpha := hI.dictColorsFit.colorInRange_of_le hα2
  have hkr : KeyInRange ds (4 * u + 1) := hI.dictKeysFit.keyInRange_of_lt hu (by omega)
  have hcap_ins : ∃ K, ds (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds (4 * u + 1, alpha) (some id)) ((4 * u + 1) % 4) (K / 8) := by
    have hK := hI.dictCap
    have hKm := hI.dictCap_ge
    refine ⟨uCfg.dictK, hK, ?_⟩
    rw [show (4 * u + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono (by omega : 2 * cCfg.m ≤ uCfg.dictK / 8)
      (liveTagCardLe_tag1_of_sep hI.edges_eq hI'.struct_sep fun x c hne => ?_)
    rcases Option.eq_none_or_eq_some (Function.update ds (keyPsi u alpha) (some id) (keyPsi x c)) with h0 | ⟨j, hj⟩
    · exact absurd h0 hne
    · obtain ⟨g, hg, hgc⟩ := (hI'.psiDict x c).1 j hj
      exact ⟨g, hI'.id_mem_U j g hg, hgc⟩
  sep_step from (uCfg.dictH, 4 * u + 1, alpha, id)
  sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
  have hu' : u < (uCfg.cbarVSetCfg cCfg.n).n := hu
  sep_step from (uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U)
  have hfan_eq : fanIdSet uCfg.m idMap = fanIdSet uCfg.m (Function.update idMap id (some (.edge ge))) := by
    ext j; simp only [fanIdSet, Finset.mem_filter, Finset.mem_range]
    by_cases hji : j = id
    · subst hji; simp [hid_none]
    · simp [Function.update_of_ne hji]
  have hue_eq : Function.update (ueBucket uCfg.m idMap) id (some alpha) =
      ueBucket uCfg.m (Function.update idMap id (some (.edge ge))) := by
    funext j
    by_cases hji : j = id
    · subst hji; simp [ueBucket, hid_lt_um, ge]
    · simp [ueBucket, Function.update_of_ne hji]
  have hcbar_eq : vsetsDeleteState (cbarVSetState cCfg G χ U) u alpha =
      cbarVSetState cCfg G χ (insert (.edge ge) U) :=
    cbarVSetState_insert_edge (cCfg := cCfg) (G := G) (χ := χ) (U := U) (e := ge) he_mem hend hu
  have hpres : DictPreservesNonPsi ds (Function.update ds (keyPsi u alpha) (some id)) :=
    DictPreservesNonPsi.update_keyPsi ds u alpha (some id)
  rw [hfan_eq, hue_eq, hcbar_eq]
  sep_apply uCompDS_intro hI' hW
  sep_step

/-- `Insert_U(g)` for a u-edge `ge = ⟨u, v, e, alpha⟩` (`ds.tex`, Section 9; Definition 5.3).
Returns `id + 1` if `insert (.edge ge) U` is separable (inserting it if new, or returning its
existing ID if already in `U`), and `0` otherwise.

Departure from the paper: `ds.tex:48` checks separability using only queries to `ψ`, omitting the
edge-disjointness check of Definition 5.3(1). `uInsertEdge` checks `edgeOwner[e]` in `O(1)` time
before querying `ψ`. See `corrections/paper.md`, "`Insert_U`, the check of separability". -/
wram_def uInsertEdge (fCheckEnds fGet fEdgeOfColor fReadOwner fMatchEdge fLookup fCommit : ℕ)
    (cH, uH, u, v, e, alpha) {
  ow := fReadOwner(uH, e)
  if 0 < ow {
    m := fMatchEdge(uH, ow - 1, u, v, e, alpha)
    if m == 1 {
      return ow
    }
    return 0
  }
  okE := fCheckEnds(cH, e, u, v)
  if okE == 0 {
    return 0
  }
  ce := fGet(cH, e)
  if 0 < ce {
    return 0
  }
  ec := fEdgeOfColor(cH, u, alpha)
  if 0 < ec {
    return 0
  }
  dictH := mem[uH + 12]
  ps := fLookup(dictH, 4 * u + 1, alpha)
  if 0 < ps {
    return 0
  }
  res := fCommit(uH, u, v, e, alpha)
  return res
}

/-- Specification of `uInsertEdge`: implements Section 5.2's `Insert_U(g)` for a u-edge
`ge = ⟨u, v, e, alpha⟩`, proving `EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge)`. -/
def uInsertEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ),
    ⌜args = [cH, uH, u, v, e, alpha] ∧
      G.IsSeparable cCfg.κ χ U ∧
      u < cCfg.n ∧ v < cCfg.n ∧ e < cCfg.m ∧ 1 ≤ alpha ∧ alpha ≤ cCfg.κ⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ)
      (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
    let ge : UEdge ℕ ℕ := ⟨u, v, e, alpha⟩
    ⌜args = [cH, uH, u, v, e, alpha] ∧
      EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if r = 0 then none else some U') ∧
      (r = 0 → U' = U ∧ idMap' = idMap ∧ ds' = ds) ∧
      (0 < r → U' = insert (.edge ge) U ∧ idMap' (r - 1) = some (.edge ge) ∧ r - 1 < cCfg.m) ∧
      DictPreservesNonPsi ds ds'⌝ *
    coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

/-- `O(1)` verification of `uInsertEdge` (`Insert_U(g)` for a u-edge, Section 5.2 and Section 9,
`ds.tex:48`).

Departure from the paper: `ds.tex:48` checks separability using only queries to `ψ`, omitting the
edge-disjointness check of Definition 5.3(1). `uInsertEdge` also checks and updates `edgeOwner[e]`
in `O(1)` time. See `corrections/paper.md`, "`Insert_U`, the check of separability". -/
theorem uInsertEdge_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fCheckEnds fGet fEdgeOfColor fReadOwner fMatchEdge fCommit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (uInsertEdge fCheckEnds fGet fEdgeOfColor fReadOwner fMatchEdge dp.fLookup fCommit))
    (isPriv : ℕ → Bool)
    (hCheckEnds : OMeets (rdictOracle w dp isPriv) w p fCheckEnds
      (((colCheckEndsSpec w).withCost fun _ _ => 50).toOSpec DictState))
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hReadOwner : OMeets (rdictOracle w dp isPriv) w p fReadOwner
      (((uReadOwnerSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hMatchEdge : OMeets (rdictOracle w dp isPriv) w p fMatchEdge
      (((uSlotMatchEdgeSpec w).withCost fun _ _ => 85).toOSpec DictState))
    (hCommit : OMeets (rdictOracle w dp isPriv) w p fCommit
      ((uInsertEdgeCommitSpec w).withCost fun _ _ => 520)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uInsertEdgeSpec w).withCost fun _ _ => 860) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hU hu hv he hα1 hα2
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hpsi : PsiDictInv idMap ds := by assumption
  have hWu : UCompWordOk w cCfg uCfg := by assumption
  have hid_mem_U : ∀ id g, idMap id = some g → g ∈ U := by assumption
  have hU_mem_id : ∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g := by assumption
  have he_mem : e ∈ G.edges := by rw [hE]; exact Finset.mem_range.mpr he
  set ge : UEdge ℕ ℕ := ⟨u, v, e, alpha⟩
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with how0 how_pos how_lt
  sep_step
  · -- `0 < ow`: edge `e` is already owned by slot `ow - 1`
    have how_gt : 0 < ow := by wr_omega
    have hid_lt : ow - 1 < cCfg.m := how_lt how_gt
    sep_step; sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with hm1 _
    sep_step; sep_step
    · -- matches `ge`: already in `U`!
      have hslot : idMap (ow - 1) = some (.edge ge) := hm1.mp hcond_1
      have hmemU : UComponent.edge ge ∈ U := hid_mem_U (ow - 1) (.edge ge) hslot
      have hins_eq : insert (UComponent.edge ge) U = U := Finset.insert_eq_of_mem hmemU
      have hins_eq' : U = insert (UComponent.edge ge) U := hins_eq.symm
      have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if ow = 0 then none else some U) := by
        simp only [show ow ≠ 0 by omega, ↓reduceIte]
        exact ⟨fun _ => by rw [hins_eq], fun hn => absurd (hins_eq.symm ▸ hU) hn⟩
      have hpres := DictPreservesNonPsi.refl ds
      sep_step
      exact fun _ => ⟨hins_eq', hslot, hid_lt⟩
    · -- does not match `ge`: edge collision with a distinct component in `U`
      have hnot_slot : idMap (ow - 1) ≠ some (.edge ge) := fun h => hcond_1 (hm1.mpr h)
      obtain ⟨h, hslot, he_in_h⟩ := (how_pos (ow - 1)).mp (by omega)
      have hhU : h ∈ U := hid_mem_U (ow - 1) h hslot
      have hne : UComponent.edge ge ≠ h := fun heq => hnot_slot (heq ▸ hslot)
      have hnot_sep : ¬ G.IsSeparable cCfg.κ χ (insert (.edge ge) U) := by
        intro hsep
        have hdisj := hsep.2.1 (.edge ge) (Finset.mem_insert_self _ _) h (Finset.mem_insert_of_mem hhU) hne
        exact Finset.disjoint_left.mp hdisj (by simp [ge, UComponent.edges, UEdge.edges]) he_in_h
      have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
        simp only [↓reduceIte]; exact ⟨fun h => absurd h hnot_sep, fun _ => rfl⟩
      have hpres := DictPreservesNonPsi.refl ds
      sep_step; sep_step
  · -- `ow = 0`: edge `e` is unowned by `U`
    have how_zero : ow = 0 := by wr_omega
    have hunowned : ∀ g ∈ U, e ∉ g.edges := how0.mp how_zero
    sep_step
    sep_step from (cCfg, G, χ, ds) with hok1 hok01
    sep_step
    · -- `G.ends e ≠ s(u, v)`
      have hne_ends : G.ends e ≠ s(u, v) := fun h => by have := hok1.mpr h; omega
      have hnot_sep : ¬ G.IsSeparable cCfg.κ χ (insert (.edge ge) U) := fun hsep =>
        hne_ends (hsep.1 (.edge ge) (Finset.mem_insert_self _ _)).2.1
      have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
        simp only [↓reduceIte]; exact ⟨fun h => absurd h hnot_sep, fun _ => rfl⟩
      have hpres := DictPreservesNonPsi.refl ds
      sep_step
    · have hend : G.ends e = s(u, v) := hok1.mp (by omega)
      sep_step
      sep_step from (cCfg, G, χ, ds) with hce_none hce_some _
      sep_step
      · -- `0 < ce`: `e` is already colored
        have hcol : χ e ≠ none := fun h => by have := hce_none.mpr h; omega
        have hnot_sep : ¬ G.IsSeparable cCfg.κ χ (insert (.edge ge) U) := fun hsep =>
          hcol (hsep.1 (.edge ge) (Finset.mem_insert_self _ _)).2.2.1
        have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
          simp only [↓reduceIte]; exact ⟨fun h => absurd h hnot_sep, fun _ => rfl⟩
        have hpres := DictPreservesNonPsi.refl ds
        sep_step
      · have hce0 : χ e = none := hce_none.mp (by wr_omega)
        sep_step
        sep_step from (cCfg, G, χ) with hec0 hec_some
        sep_step
        · -- `0 < ec`: `alpha ∉ miss(u)`
          have hnot_miss : alpha ∉ G.miss cCfg.κ χ u := fun h => by have := hec0.mpr h; omega
          have hnot_sep : ¬ G.IsSeparable cCfg.κ χ (insert (.edge ge) U) := fun hsep =>
            hnot_miss (hsep.1 (.edge ge) (Finset.mem_insert_self _ _)).2.2.2
          have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
            simp only [↓reduceIte]; exact ⟨fun h => absurd h hnot_sep, fun _ => rfl⟩
          have hpres := DictPreservesNonPsi.refl ds
          sep_step
        · have hmiss_u : alpha ∈ G.miss cCfg.κ χ u := hec0.mp (by wr_omega)
          sep_step
          sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
          have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := by assumption
          have hW : UCompWordOk w cCfg uCfg := by assumption
          have hkeyu : 4 * u + 1 < 2 ^ w := by have := hW.key_lt; omega
          have hopen : ds (3, 0) = some uCfg.dictH := hI.dictOpen
          have htagu : (keyPsi u alpha).1 % 4 < 3 := by simp [keyPsi]
          have hval : ∀ val, ds (keyPsi u alpha) = some val → val + 1 < 2 ^ w := fun val hv => by
            have := hI.psi_val_lt hv; have := hW.rec_lt; have := hI.m_eq; omega
          sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
          sep_apply uCompDS_intro hI hW
          sep_step from (uCfg.dictH, keyPsi u alpha) with hps0 hps1
          sep_step
          · -- `0 < ps`: `alpha` is already assigned at `u`
            have hps_gt : 0 < ps := by wr_omega
            have hds0 : ds (keyPsi u alpha) = some (ps - 1) := (hps1 (ps - 1)).mp (by omega)
            obtain ⟨h, hslot, hhc⟩ := (hpsi u alpha).1 (ps - 1) hds0
            have hhU : h ∈ U := hid_mem_U (ps - 1) h hslot
            have hne : UComponent.edge ge ≠ h := fun heq =>
              hunowned h hhU (by rw [← heq]; simp [ge, UComponent.edges, UEdge.edges])
            have hnot_sep : ¬ G.IsSeparable cCfg.κ χ (insert (.edge ge) U) := fun hsep =>
              hne (hsep.2.2 u (.edge ge) (Finset.mem_insert_self _ _) h (Finset.mem_insert_of_mem hhU)
                alpha (by simp [ge, UComponent.colorAt, UEdge.colorAt]) hhc)
            have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
              simp only [↓reduceIte]; exact ⟨fun h => absurd h hnot_sep, fun _ => rfl⟩
            have hpres := DictPreservesNonPsi.refl ds
            sep_step
          · -- All checks passed: commit!
            have hpsi_none : ds (keyPsi u alpha) = none := hps0.mp (by wr_omega)
            sep_step
            sep_step from (cCfg, uCfg, G, χ, U, idMap) with hid_lt_m hid_none hpres
            have hsep' : G.IsSeparable cCfg.κ χ (insert (.edge ge) U) := by
              refine ⟨?_, ?_, ?_⟩
              · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hgU
                · exact ⟨he_mem, hend, hce0, hmiss_u⟩
                · exact hU.1 g hgU
              · intro g₁ hg₁ g₂ hg₂ hne
                rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
                rcases Finset.mem_insert.mp hg₂ with rfl | h2
                · exact absurd rfl hne
                · rw [Finset.disjoint_left]; intro e' he'
                  simp only [ge, UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
                  subst he'; exact hunowned g₂ h2
                · rw [Finset.disjoint_right]; intro e' he'
                  simp only [ge, UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
                  subst he'; exact hunowned g₁ h1
                · exact hU.2.1 g₁ h1 g₂ h2 hne
              · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
                have hna : ∀ g ∈ U, g.colorAt u ≠ some alpha := fun g hgU => by
                  obtain ⟨j, _, hj⟩ := hU_mem_id g hgU
                  exact (hpsi u alpha).2 hpsi_none j g hj
                rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
                rcases Finset.mem_insert.mp hg₂ with rfl | h2
                · rfl
                · exfalso; simp only [ge, UComponent.colorAt, UEdge.colorAt] at hc₁
                  split_ifs at hc₁ with hxu; subst hxu; rcases Option.some.inj hc₁ with rfl
                  exact hna g₂ h2 hc₂
                · exfalso; simp only [ge, UComponent.colorAt, UEdge.colorAt] at hc₂
                  split_ifs at hc₂ with hxu; subst hxu; rcases Option.some.inj hc₂ with rfl
                  exact hna g₁ h1 hc₁
                · exact hU.2.2 x g₁ h1 g₂ h2 c hc₁ hc₂
            have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.edge ge)
                (if id + 1 = 0 then none else some (insert (.edge ge) U)) := by
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              exact ⟨fun _ => rfl, fun hn => absurd hsep' hn⟩
            have hpost : 0 < id + 1 →
                insert (UComponent.edge ge) U = insert (UComponent.edge ge) U ∧
                  Function.update idMap id (some (UComponent.edge ge)) (id + 1 - 1) =
                    some (UComponent.edge ge) ∧ id + 1 - 1 < cCfg.m :=
              fun _ => ⟨rfl, by simp, hid_lt_m⟩
            sep_apply coloringDS_of_preservesNonPsi hpres
            sep_step

/-! ### `uInsertFanCommit` and `uInsertFan` -/

/-- Straight-line commit of a validated, disjoint, unassigned u-fan
`⟨u, v, wv, e1, e2, alpha, beta⟩` into `UCompDS`. Returns `id + 1`. -/
wram_def uInsertFanCommit (fAllocId fWriteRec fIdxIns fDictIns fVSetDel : ℕ)
    (uH, u, v, wv, e1, e2, alpha, beta) {
  id := fAllocId(uH)
  compRec := mem[uH + 2]
  dummy := fWriteRec(compRec, id, 2, u, v, wv, e1, e2, alpha, beta)
  ow := mem[uH + 4]
  mem[ow + e1] := id + 1
  mem[ow + e2] := id + 1
  af := mem[uH + 5]
  dummy := fIdxIns(af, id)
  dictH := mem[uH + 12]
  dummy := fDictIns(dictH, 4 * u + 1, alpha, id)
  dummy := fDictIns(dictH, 4 * v + 1, beta, id)
  dummy := fDictIns(dictH, 4 * wv + 1, beta, id)
  cbarH := mem[uH + 9]
  dummy := fVSetDel(cbarH, u, alpha)
  dummy := fVSetDel(cbarH, v, beta)
  dummy := fVSetDel(cbarH, wv, beta)
  return id + 1
}

/-- Specification of `uInsertFanCommit`. -/
def uInsertFanCommitSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ),
    ⌜args = [uH, u, v, wv, e1, e2, alpha, beta] ∧
      u < cCfg.n ∧ v < cCfg.n ∧ wv < cCfg.n ∧ e1 < cCfg.m ∧ e2 < cCfg.m ∧
      1 ≤ alpha ∧ alpha ≤ cCfg.κ ∧ 1 ≤ beta ∧ beta ≤ cCfg.κ ∧
      u ≠ v ∧ u ≠ wv ∧ v ≠ wv ∧ alpha ≠ beta ∧
      G.ends e1 = s(u, v) ∧ G.ends e2 = s(u, wv) ∧
      (∀ g ∈ U, e1 ∉ g.edges) ∧ (∀ g ∈ U, e2 ∉ g.edges) ∧
      ds (keyPsi u alpha) = none ∧ ds (keyPsi v beta) = none ∧ ds (keyPsi wv beta) = none⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ) (id : ℕ),
    let gf : UFan ℕ ℕ := ⟨u, v, wv, e1, e2, alpha, beta⟩
    ⌜args = [uH, u, v, wv, e1, e2, alpha, beta] ∧ r = id + 1 ∧ id < cCfg.m ∧ idMap id = none ∧
      DictPreservesNonPsi ds ds'⌝ *
    uCompDS w uH cCfg uCfg G χ (insert (.fan gf) U) (Function.update idMap id (some (.fan gf))) ds'

theorem uInsertFanCommit_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fAllocId fWriteRec fIdxIns fVSetDel : ℕ}
    (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uInsertFanCommit fAllocId fWriteRec fIdxIns dp.fInsert fVSetDel))
    (isPriv : ℕ → Bool)
    (hAlloc : OMeets (rdictOracle w dp isPriv) w p fAllocId
      (((uAllocIdRawSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hWrite : OMeets (rdictOracle w dp isPriv) w p fWriteRec
      ((uWriteCompRecSpec.withCost fun _ _ => 70).toOSpec DictState))
    (hIdxIns : OMeets (rdictOracle w dp isPriv) w p fIdxIns
      ((idxSetInsertSpec.withCost fun _ _ => 55).toOSpec DictState))
    (hVSetDel : OMeets (rdictOracle w dp isPriv) w p fVSetDel
      ((vsetsDeleteSpec.withCost fun _ _ => 160).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uInsertFanCommitSpec w).withCost fun _ _ => 880) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with
    hu hv hwv he1 he2 hα1 hα2 hβ1 hβ2 huv huw hvw hαβ hend1 hend2 hun1 hun2 hpsi_u hpsi_v hpsi_w
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have he1_mem : e1 ∈ G.edges := by rw [hI.edges_eq]; exact Finset.mem_range.mpr he1
  have he2_mem : e2 ∈ G.edges := by rw [hI.edges_eq]; exact Finset.mem_range.mpr he2
  have hcard : U.card < cCfg.m := by
    have := card_lt_of_unowned_edge hI.struct_sep he1_mem hun1
    rwa [hI.edges_eq, Finset.card_range] at this
  sep_step from (cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL) with
    hid_lt_fresh' hfresh'_le hfreeTop'_le hid_none hid_ge' hU_lt' hfreeL'_len hfree'_nodup
    hfree'_mem hfree'_zero
  have hid_lt_m : id < cCfg.m := lt_of_lt_of_le hid_lt_fresh' hfresh'_le
  have hid_lt_um : id < uCfg.m := by have := hI.m_eq; omega
  have hrec_len := hI.compRecL_len
  have how_len := hI.ownerL_len
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step from compRecL with hcompRecL'_len hcompRecL'_eq
  sep_step; dsimp [UCompCfg.header] at how; subst how
  have hid1_lt : id + 1 < 2 ^ w := by have := hW.rec_lt; have := hI.m_eq; omega
  sep_step; sep_step
  sep_step; dsimp [UCompCfg.header] at haf; subst haf
  sep_step from (uCfg.m, fanIdSet uCfg.m idMap)
  sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
  set gf : UFan ℕ ℕ := ⟨u, v, wv, e1, e2, alpha, beta⟩
  have hvalid : IsStructurallyValid G cCfg.κ (.fan gf) :=
    ⟨huv, huw, hvw, hαβ, he1_mem, hend1, he2_mem, hend2, hα1, hα2, hβ1, hβ2⟩
  have hcomp_eq : ∀ j < cCfg.m, ∀ k < 8,
      compRecL'.getD (8 * j + k) 0 =
        (compRecord (Function.update idMap id (some (.fan gf)) j)).getD k 0 := by
    intro j hj k hk
    rw [hcompRecL'_eq j k (by rw [hrec_len]; omega) hk]
    by_cases hji : j = id
    · subst hji; simp [compRecord, gf]
    · simp only [hji, ↓reduceIte, Function.update_of_ne hji]
      exact hI.compRecL_eq j hj k hk
  have how_eq : ∀ e' < cCfg.m,
      ((ownerL.set e1 (id + 1)).set e2 (id + 1)).getD e' 0 =
        if e' = gf.edge₁ ∨ e' = gf.edge₂ then id + 1 else ownerL.getD e' 0 := by
    intro e' he'
    rw [List.getD_eq_getElem _ _ (by simp [how_len]; omega)]
    by_cases h2 : e' = e2
    · subst h2; simp [gf, List.getElem_set_self]
    · simp only [List.getElem_set_ne (Ne.symm h2)]
      by_cases h1 : e' = e1
      · subst h1; simp [gf, List.getElem_set_self]
      · simp only [gf, h1, h2, or_self, ↓reduceIte, List.getElem_set_ne (Ne.symm h1)]
        rw [List.getD_eq_getElem _ _ (by rw [how_len]; omega)]
  have hI' : UCompInv cCfg uCfg G (insert (.fan gf) U)
      (Function.update idMap id (some (.fan gf)))
      (Function.update (Function.update (Function.update ds (keyPsi u alpha) (some id))
        (keyPsi v beta) (some id)) (keyPsi wv beta) (some id))
      freshId' freeTop' compRecL' freeL' ((ownerL.set e1 (id + 1)).set e2 (id + 1)) :=
    hI.insert_fan hvalid hun1 hun2 hpsi_u hpsi_v hpsi_w hid_lt_fresh' hfresh'_le hfreeTop'_le
      hid_none hid_ge' hU_lt' hfreeL'_len hfree'_nodup (hfree'_mem (.fan gf)) hfree'_zero
      (by rw [hcompRecL'_len, hrec_len]) hcomp_eq (by simp [how_len]) how_eq
  have hkeyu : 4 * u + 1 < 2 ^ w := by have := hW.key_lt; omega
  have hkeyv : 4 * v + 1 < 2 ^ w := by have := hW.key_lt; omega
  have hkeyw : 4 * wv + 1 < 2 ^ w := by have := hW.key_lt; omega
  have hK : ds (3, 1) = some uCfg.dictK := hI.dictCap
  have hKm : 16 * cCfg.m ≤ uCfg.dictK := hI.dictCap_ge
  have hopen0 : ds (3, 0) = some uCfg.dictH := hI.dictOpen
  have hopen1 : Function.update ds (4 * u + 1, alpha) (some id) (3, 0) = some uCfg.dictH := by
    rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen0
  have hopen2 : Function.update (Function.update ds (4 * u + 1, alpha) (some id))
      (4 * v + 1, beta) (some id) (3, 0) = some uCfg.dictH := by
    rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen1
  have hK1 : Function.update ds (4 * u + 1, alpha) (some id) (3, 1) = some uCfg.dictK := by
    rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hK
  have hK2 : Function.update (Function.update ds (4 * u + 1, alpha) (some id))
      (4 * v + 1, beta) (some id) (3, 1) = some uCfg.dictK := by
    rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hK1
  have hcr0 : ColorInRange ds alpha := hI.dictColorsFit.colorInRange_of_le hα2
  have hcr1 : ColorInRange (Function.update ds (4 * u + 1, alpha) (some id)) beta :=
    (colorInRange_update_of_tag_lt_three (by omega) (some id) beta).mpr
      (hI.dictColorsFit.colorInRange_of_le hβ2)
  have hcr2 : ColorInRange
      (Function.update (Function.update ds (4 * u + 1, alpha) (some id))
        (4 * v + 1, beta) (some id)) beta :=
    (colorInRange_update_of_tag_lt_three (by omega) (some id) beta).mpr hcr1
  have hkr0 : KeyInRange ds (4 * u + 1) := hI.dictKeysFit.keyInRange_of_lt hu (by omega)
  have hkr1 : KeyInRange (Function.update ds (4 * u + 1, alpha) (some id)) (4 * v + 1) :=
    (keyInRange_update_of_tag_lt_three (by omega) (some id) (4 * v + 1)).mpr
      (hI.dictKeysFit.keyInRange_of_lt hv (by omega))
  have hkr2 : KeyInRange
      (Function.update (Function.update ds (4 * u + 1, alpha) (some id))
        (4 * v + 1, beta) (some id)) (4 * wv + 1) :=
    (keyInRange_update_of_tag_lt_three (by omega) (some id) (4 * wv + 1)).mpr
      ((keyInRange_update_of_tag_lt_three (by omega) (some id) (4 * wv + 1)).mpr
        (hI.dictKeysFit.keyInRange_of_lt hwv (by omega)))
  have h2m_le : 2 * cCfg.m ≤ uCfg.dictK / 8 := by omega
  have hcap_u : ∃ K', ds (3, 1) = some K' ∧
      LiveTagCardLe (Function.update ds (4 * u + 1, alpha) (some id)) ((4 * u + 1) % 4) (K' / 8) := by
    refine ⟨uCfg.dictK, hK, ?_⟩
    rw [show (4 * u + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono h2m_le (liveTagCardLe_tag1_of_sep hI.edges_eq hI'.struct_sep fun x c hne => ?_)
    by_cases hk : keyPsi x c = keyPsi u alpha
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hk
      exact ⟨.fan gf, Finset.mem_insert_self _ _, by simp [gf, UComponent.colorAt, UFan.colorAt]⟩
    · rw [Function.update_of_ne (by simpa [keyPsi] using hk)] at hne
      rcases Option.eq_none_or_eq_some (ds (keyPsi x c)) with h0 | ⟨j, hj⟩
      · exact absurd h0 hne
      · obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
        exact ⟨g, Finset.mem_insert_of_mem (hI.id_mem_U j g hg), hgc⟩
  have hcap_v : ∃ K', Function.update ds (4 * u + 1, alpha) (some id) (3, 1) = some K' ∧
      LiveTagCardLe (Function.update (Function.update ds (4 * u + 1, alpha) (some id))
        (4 * v + 1, beta) (some id)) ((4 * v + 1) % 4) (K' / 8) := by
    refine ⟨uCfg.dictK, hK1, ?_⟩
    rw [show (4 * v + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono h2m_le (liveTagCardLe_tag1_of_sep hI.edges_eq hI'.struct_sep fun x c hne => ?_)
    by_cases hkv : keyPsi x c = keyPsi v beta
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hkv
      exact ⟨.fan gf, Finset.mem_insert_self _ _, by simp [gf, UComponent.colorAt, UFan.colorAt, huv.symm]⟩
    · rw [Function.update_of_ne (by simpa [keyPsi] using hkv)] at hne
      by_cases hku : keyPsi x c = keyPsi u alpha
      · obtain ⟨rfl, rfl⟩ := keyPsi_inj hku
        exact ⟨.fan gf, Finset.mem_insert_self _ _, by simp [gf, UComponent.colorAt, UFan.colorAt]⟩
      · rw [Function.update_of_ne (by simpa [keyPsi] using hku)] at hne
        rcases Option.eq_none_or_eq_some (ds (keyPsi x c)) with h0 | ⟨j, hj⟩
        · exact absurd h0 hne
        · obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
          exact ⟨g, Finset.mem_insert_of_mem (hI.id_mem_U j g hg), hgc⟩
  have hcap_w : ∃ K', Function.update (Function.update ds (4 * u + 1, alpha) (some id))
        (4 * v + 1, beta) (some id) (3, 1) = some K' ∧
      LiveTagCardLe (Function.update (Function.update (Function.update ds (4 * u + 1, alpha) (some id))
        (4 * v + 1, beta) (some id)) (4 * wv + 1, beta) (some id)) ((4 * wv + 1) % 4) (K' / 8) := by
    refine ⟨uCfg.dictK, hK2, ?_⟩
    rw [show (4 * wv + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono h2m_le (liveTagCardLe_tag1_of_sep hI.edges_eq hI'.struct_sep fun x c hne => ?_)
    rcases Option.eq_none_or_eq_some (Function.update (Function.update (Function.update ds (keyPsi u alpha) (some id))
        (keyPsi v beta) (some id)) (keyPsi wv beta) (some id) (keyPsi x c)) with h0 | ⟨j, hj⟩
    · exact absurd h0 hne
    · obtain ⟨g, hg, hgc⟩ := (hI'.psiDict x c).1 j hj
      exact ⟨g, hI'.id_mem_U j g hg, hgc⟩
  sep_step from (uCfg.dictH, 4 * u + 1, alpha, id)
  sep_step from (uCfg.dictH, 4 * v + 1, beta, id)
  sep_step from (uCfg.dictH, 4 * wv + 1, beta, id)
  sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
  have hu' : u < (uCfg.cbarVSetCfg cCfg.n).n := hu
  have hv' : v < (uCfg.cbarVSetCfg cCfg.n).n := hv
  have hwv' : wv < (uCfg.cbarVSetCfg cCfg.n).n := hwv
  sep_step from (uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U)
  sep_step from (uCfg.cbarVSetCfg cCfg.n, vsetsDeleteState (cbarVSetState cCfg G χ U) u alpha)
  sep_step from (uCfg.cbarVSetCfg cCfg.n,
    vsetsDeleteState (vsetsDeleteState (cbarVSetState cCfg G χ U) u alpha) v beta)
  have hfan_eq : insert id (fanIdSet uCfg.m idMap) =
      fanIdSet uCfg.m (Function.update idMap id (some (.fan gf))) := by
    ext j; simp only [Finset.mem_insert, fanIdSet, Finset.mem_filter, Finset.mem_range]
    by_cases hji : j = id
    · subst hji; simp [hid_lt_um]
    · simp only [hji, false_or, Function.update_of_ne hji]
  have hue_eq : ueBucket uCfg.m idMap =
      ueBucket uCfg.m (Function.update idMap id (some (.fan gf))) := by
    funext j
    by_cases hji : j = id
    · subst hji; simp [ueBucket, hid_none]
    · simp [ueBucket, Function.update_of_ne hji]
  have hcbar_eq : vsetsDeleteState (vsetsDeleteState (vsetsDeleteState
      (cbarVSetState cCfg G χ U) u alpha) v beta) wv beta =
      cbarVSetState cCfg G χ (insert (.fan gf) U) :=
    cbarVSetState_insert_fan (cCfg := cCfg) (G := G) (χ := χ) (U := U) (f := gf) hvalid hu hv hwv
  have hpres : DictPreservesNonPsi ds
      (Function.update (Function.update (Function.update ds (keyPsi u alpha) (some id))
        (keyPsi v beta) (some id)) (keyPsi wv beta) (some id)) :=
    (DictPreservesNonPsi.update_keyPsi ds u alpha (some id)).trans
      ((DictPreservesNonPsi.update_keyPsi _ v beta (some id)).trans
        (DictPreservesNonPsi.update_keyPsi _ wv beta (some id)))
  rw [hfan_eq, hue_eq, hcbar_eq]
  sep_apply uCompDS_intro hI' hW
  sep_step

/-- `Insert_U(g)` for a u-fan `gf = ⟨u, v, wv, e1, e2, alpha, beta⟩` (`ds.tex`, Section 9;
Definition 5.3). Returns `id + 1` if `insert (.fan gf) U` is separable, and `0` otherwise.

Departure from the paper: `ds.tex:48` checks separability using only queries to `ψ`, omitting the
edge-disjointness check of Definition 5.3(1). `uInsertFan` checks `edgeOwner[e1]` and
`edgeOwner[e2]` in `O(1)` time before querying `ψ`. See `corrections/paper.md`, "`Insert_U`, the
check of separability". -/
wram_def uInsertFan (fCheckEnds fGet fEdgeOfColor fReadOwner fMatchFan fLookup fCommit : ℕ)
    (cH, uH, u, v, wv, e1, e2, alpha, beta) {
  ow1 := fReadOwner(uH, e1)
  if 0 < ow1 {
    m := fMatchFan(uH, ow1 - 1, u, v, wv, e1, e2, alpha, beta)
    if m == 1 {
      return ow1
    }
    return 0
  }
  ow2 := fReadOwner(uH, e2)
  if 0 < ow2 { return 0 }
  if u == v { return 0 }
  if u == wv { return 0 }
  if v == wv { return 0 }
  if alpha == beta { return 0 }
  ok1 := fCheckEnds(cH, e1, u, v)
  if ok1 == 0 { return 0 }
  ok2 := fCheckEnds(cH, e2, u, wv)
  if ok2 == 0 { return 0 }
  c1 := fGet(cH, e1)
  if 0 < c1 { return 0 }
  c2 := fGet(cH, e2)
  if 0 < c2 { return 0 }
  ecu := fEdgeOfColor(cH, u, alpha)
  if 0 < ecu { return 0 }
  ecv := fEdgeOfColor(cH, v, beta)
  if 0 < ecv { return 0 }
  ecw := fEdgeOfColor(cH, wv, beta)
  if 0 < ecw { return 0 }
  dictH := mem[uH + 12]
  pu := fLookup(dictH, 4 * u + 1, alpha)
  if 0 < pu { return 0 }
  pv := fLookup(dictH, 4 * v + 1, beta)
  if 0 < pv { return 0 }
  pw := fLookup(dictH, 4 * wv + 1, beta)
  if 0 < pw { return 0 }
  res := fCommit(uH, u, v, wv, e1, e2, alpha, beta)
  return res
}

/-- Specification of `uInsertFan`: implements Section 5.2's `Insert_U(g)` for a u-fan
`gf = ⟨u, v, wv, e1, e2, alpha, beta⟩`, proving `EdgeGraph.IsInsertResult G cCfg.κ χ U (.fan gf)`. -/
def uInsertFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ),
    ⌜args = [cH, uH, u, v, wv, e1, e2, alpha, beta] ∧
      G.IsSeparable cCfg.κ χ U ∧
      u < cCfg.n ∧ v < cCfg.n ∧ wv < cCfg.n ∧ e1 < cCfg.m ∧ e2 < cCfg.m ∧
      1 ≤ alpha ∧ alpha ≤ cCfg.κ ∧ 1 ≤ beta ∧ beta ≤ cCfg.κ⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ)
      (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
    let gf : UFan ℕ ℕ := ⟨u, v, wv, e1, e2, alpha, beta⟩
    ⌜args = [cH, uH, u, v, wv, e1, e2, alpha, beta] ∧
      EdgeGraph.IsInsertResult G cCfg.κ χ U (.fan gf) (if r = 0 then none else some U') ∧
      (r = 0 → U' = U ∧ idMap' = idMap ∧ ds' = ds) ∧
      (0 < r → U' = insert (.fan gf) U ∧ idMap' (r - 1) = some (.fan gf) ∧ r - 1 < cCfg.m) ∧
      DictPreservesNonPsi ds ds'⌝ *
    coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

/-- `O(1)` verification of `uInsertFan` (`Insert_U(g)` for a u-fan, Section 5.2 and Section 9,
`ds.tex:48`).

Departure from the paper: `ds.tex:48` checks separability using only queries to `ψ`, omitting the
edge-disjointness check of Definition 5.3(1). `uInsertFan` also checks and updates `edgeOwner[e1]`
and `edgeOwner[e2]` in `O(1)` time. See `corrections/paper.md`, "`Insert_U`, the check of
separability". -/
theorem uInsertFan_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fCheckEnds fGet fEdgeOfColor fReadOwner fMatchFan fCommit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (uInsertFan fCheckEnds fGet fEdgeOfColor fReadOwner fMatchFan dp.fLookup fCommit))
    (isPriv : ℕ → Bool)
    (hCheckEnds : OMeets (rdictOracle w dp isPriv) w p fCheckEnds
      (((colCheckEndsSpec w).withCost fun _ _ => 50).toOSpec DictState))
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hReadOwner : OMeets (rdictOracle w dp isPriv) w p fReadOwner
      (((uReadOwnerSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hMatchFan : OMeets (rdictOracle w dp isPriv) w p fMatchFan
      (((uSlotMatchFanSpec w).withCost fun _ _ => 130).toOSpec DictState))
    (hCommit : OMeets (rdictOracle w dp isPriv) w p fCommit
      ((uInsertFanCommitSpec w).withCost fun _ _ => 880)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uInsertFanSpec w).withCost fun _ _ => 1650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hU hu hv hwv he1 he2 hα1 hα2 hβ1 hβ2
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hpsi : PsiDictInv idMap ds := by assumption
  have hWu : UCompWordOk w cCfg uCfg := by assumption
  have hid_mem_U : ∀ id g, idMap id = some g → g ∈ U := by assumption
  have hU_mem_id : ∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g := by assumption
  have he1_mem : e1 ∈ G.edges := by rw [hE]; exact Finset.mem_range.mpr he1
  have he2_mem : e2 ∈ G.edges := by rw [hE]; exact Finset.mem_range.mpr he2
  set gf : UFan ℕ ℕ := ⟨u, v, wv, e1, e2, alpha, beta⟩
  have hpres0 := DictPreservesNonPsi.refl ds
  have hfail : ¬ G.IsSeparable cCfg.κ χ (insert (.fan gf) U) →
      EdgeGraph.IsInsertResult G cCfg.κ χ U (.fan gf) (if (0 : ℕ) = 0 then none else some U) := by
    intro hns; simp only [↓reduceIte]; exact ⟨fun h => absurd h hns, fun _ => rfl⟩
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with how1_0 how1_pos how1_lt
  sep_step
  · have how1_gt : 0 < ow1 := by wr_omega
    have hid_lt : ow1 - 1 < cCfg.m := how1_lt how1_gt
    sep_step; sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with hm1 _
    sep_step; sep_step
    · have hslot : idMap (ow1 - 1) = some (.fan gf) := hm1.mp hcond_1
      have hmemU : UComponent.fan gf ∈ U := hid_mem_U (ow1 - 1) (.fan gf) hslot
      have hins_eq : insert (UComponent.fan gf) U = U := Finset.insert_eq_of_mem hmemU
      have hins_eq' : U = insert (UComponent.fan gf) U := hins_eq.symm
      have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.fan gf)
          (if ow1 = 0 then none else some U) := by
        simp only [show ow1 ≠ 0 by omega, ↓reduceIte]
        exact ⟨fun _ => by rw [hins_eq], fun hn => absurd (hins_eq.symm ▸ hU) hn⟩
      sep_step
      exact fun _ => ⟨hins_eq', hslot, hid_lt⟩
    · have hnot_slot : idMap (ow1 - 1) ≠ some (.fan gf) := fun h => hcond_1 (hm1.mpr h)
      obtain ⟨h, hslot, he_in_h⟩ := (how1_pos (ow1 - 1)).mp (by omega)
      have hhU : h ∈ U := hid_mem_U (ow1 - 1) h hslot
      have hne : UComponent.fan gf ≠ h := fun heq => hnot_slot (heq ▸ hslot)
      have hres := hfail fun hsep =>
        Finset.disjoint_left.mp (hsep.2.1 (.fan gf) (Finset.mem_insert_self _ _) h
          (Finset.mem_insert_of_mem hhU) hne) (by simp [gf, UComponent.edges, UFan.edges]) he_in_h
      sep_step; sep_step
  · have hun1 : ∀ g ∈ U, e1 ∉ g.edges := how1_0.mp (by wr_omega)
    sep_step
    sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with how2_0 how2_pos how2_lt
    sep_step
    · have how2_gt : 0 < ow2 := by wr_omega
      obtain ⟨h, hslot, he_in_h⟩ := (how2_pos (ow2 - 1)).mp (by omega)
      have hhU : h ∈ U := hid_mem_U (ow2 - 1) h hslot
      have hne : UComponent.fan gf ≠ h := fun heq =>
        hun1 h hhU (by rw [← heq]; simp [gf, UComponent.edges, UFan.edges])
      have hres := hfail fun hsep =>
        Finset.disjoint_left.mp (hsep.2.1 (.fan gf) (Finset.mem_insert_self _ _) h
          (Finset.mem_insert_of_mem hhU) hne) (by simp [gf, UComponent.edges, UFan.edges]) he_in_h
      sep_step
    · have hun2 : ∀ g ∈ U, e2 ∉ g.edges := how2_0.mp (by wr_omega)
      sep_step; sep_step
      · have hres := hfail fun hsep => (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).1 hcond_2
        sep_step
      · have huv : u ≠ v := hcond_2
        sep_step; sep_step
        · have hres := hfail fun hsep => (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.1 hcond_3
          sep_step
        · have huw : u ≠ wv := hcond_3
          sep_step; sep_step
          · have hres := hfail fun hsep => (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.1 hcond_4
            sep_step
          · have hvw : v ≠ wv := hcond_4
            sep_step; sep_step
            · have hres := hfail fun hsep => (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.1 hcond_5
              sep_step
            · have hαβ : alpha ≠ beta := hcond_5
              sep_step
              sep_step from (cCfg, G, χ, ds) with hok1_1 hok1_01
              sep_step
              · have hres := hfail fun hsep =>
                  by have := hok1_1.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.1; omega
                sep_step
              · have hend1 : G.ends e1 = s(u, v) := hok1_1.mp (by omega)
                sep_step
                sep_step from (cCfg, G, χ, ds) with hok2_1 hok2_01
                sep_step
                · have hres := hfail fun hsep =>
                    by have := hok2_1.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.2.2.2.1; omega
                  sep_step
                · have hend2 : G.ends e2 = s(u, wv) := hok2_1.mp (by omega)
                  sep_step
                  sep_step from (cCfg, G, χ, ds) with hc1_0 _ _
                  sep_step
                  · have hres := hfail fun hsep =>
                      by have := hc1_0.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.2.1; omega
                    sep_step
                  · have hc1_none : χ e1 = none := hc1_0.mp (by wr_omega)
                    sep_step
                    sep_step from (cCfg, G, χ, ds) with hc2_0 _ _
                    sep_step
                    · have hres := hfail fun hsep =>
                        by have := hc2_0.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.2.2.2.2.1; omega
                      sep_step
                    · have hc2_none : χ e2 = none := hc2_0.mp (by wr_omega)
                      sep_step
                      sep_step from (cCfg, G, χ) with hecu0 _
                      sep_step
                      · have hres := hfail fun hsep =>
                          by have := hecu0.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.2.2.2.2.2.1; omega
                        sep_step
                      · have hmiss_u : alpha ∈ G.miss cCfg.κ χ u := hecu0.mp (by wr_omega)
                        sep_step
                        sep_step from (cCfg, G, χ) with hecv0 _
                        sep_step
                        · have hres := hfail fun hsep =>
                            by have := hecv0.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.2.2.2.2.2.2.1; omega
                          sep_step
                        · have hmiss_v : beta ∈ G.miss cCfg.κ χ v := hecv0.mp (by wr_omega)
                          sep_step
                          sep_step from (cCfg, G, χ) with hecw0 _
                          sep_step
                          · have hres := hfail fun hsep =>
                              by have := hecw0.mpr (hsep.1 (.fan gf) (Finset.mem_insert_self _ _)).2.2.2.2.2.2.2.2.2.2.2.2; omega
                            sep_step
                          · have hmiss_w : beta ∈ G.miss cCfg.κ χ wv := hecw0.mp (by wr_omega)
                            sep_step
                            sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
                            have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := by assumption
                            have hW : UCompWordOk w cCfg uCfg := by assumption
                            have hkeyu : 4 * u + 1 < 2 ^ w := by have := hW.key_lt; omega
                            have hkeyv : 4 * v + 1 < 2 ^ w := by have := hW.key_lt; omega
                            have hkeyw : 4 * wv + 1 < 2 ^ w := by have := hW.key_lt; omega
                            have hopen : ds (3, 0) = some uCfg.dictH := hI.dictOpen
                            have htagu : (keyPsi u alpha).1 % 4 < 3 := by simp [keyPsi]
                            have htagv : (keyPsi v beta).1 % 4 < 3 := by simp [keyPsi]
                            have htagw : (keyPsi wv beta).1 % 4 < 3 := by simp [keyPsi]
                            have hval : ∀ x c val, ds (keyPsi x c) = some val → val + 1 < 2 ^ w :=
                              fun x c val hv => by have := hI.psi_val_lt hv; have := hW.rec_lt; have := hI.m_eq; omega
                            have hvalu := hval u alpha
                            have hvalv := hval v beta
                            have hvalw := hval wv beta
                            sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
                            sep_apply uCompDS_intro hI hW
                            sep_step from (uCfg.dictH, keyPsi u alpha) with hpu0 hpu1
                            sep_step
                            · have hpu_gt : 0 < pu := by wr_omega
                              obtain ⟨h, hslot, hhc⟩ := (hpsi u alpha).1 (pu - 1) ((hpu1 (pu - 1)).mp (by omega))
                              have hhU : h ∈ U := hid_mem_U (pu - 1) h hslot
                              have hne : UComponent.fan gf ≠ h := fun heq =>
                                hun1 h hhU (by rw [← heq]; simp [gf, UComponent.edges, UFan.edges])
                              have hres := hfail fun hsep =>
                                hne (hsep.2.2 u (.fan gf) (Finset.mem_insert_self _ _) h (Finset.mem_insert_of_mem hhU)
                                  alpha (by simp [gf, UComponent.colorAt, UFan.colorAt]) hhc)
                              sep_step
                            · have hpsi_u : ds (keyPsi u alpha) = none := hpu0.mp (by wr_omega)
                              sep_step
                              sep_step from (uCfg.dictH, keyPsi v beta) with hpv0 hpv1
                              sep_step
                              · have hpv_gt : 0 < pv := by wr_omega
                                obtain ⟨h, hslot, hhc⟩ := (hpsi v beta).1 (pv - 1) ((hpv1 (pv - 1)).mp (by omega))
                                have hhU : h ∈ U := hid_mem_U (pv - 1) h hslot
                                have hne : UComponent.fan gf ≠ h := fun heq =>
                                  hun1 h hhU (by rw [← heq]; simp [gf, UComponent.edges, UFan.edges])
                                have hres := hfail fun hsep =>
                                  hne (hsep.2.2 v (.fan gf) (Finset.mem_insert_self _ _) h (Finset.mem_insert_of_mem hhU)
                                    beta (by simp [gf, UComponent.colorAt, UFan.colorAt, huv.symm]) hhc)
                                sep_step
                              · have hpsi_v : ds (keyPsi v beta) = none := hpv0.mp (by wr_omega)
                                sep_step
                                sep_step from (uCfg.dictH, keyPsi wv beta) with hpw0 hpw1
                                sep_step
                                · have hpw_gt : 0 < pw := by wr_omega
                                  obtain ⟨h, hslot, hhc⟩ := (hpsi wv beta).1 (pw - 1) ((hpw1 (pw - 1)).mp (by omega))
                                  have hhU : h ∈ U := hid_mem_U (pw - 1) h hslot
                                  have hne : UComponent.fan gf ≠ h := fun heq =>
                                    hun1 h hhU (by rw [← heq]; simp [gf, UComponent.edges, UFan.edges])
                                  have hres := hfail fun hsep =>
                                    hne (hsep.2.2 wv (.fan gf) (Finset.mem_insert_self _ _) h (Finset.mem_insert_of_mem hhU)
                                      beta (by simp [gf, UComponent.colorAt, UFan.colorAt, huw.symm]) hhc)
                                  sep_step
                                · have hpsi_w : ds (keyPsi wv beta) = none := hpw0.mp (by wr_omega)
                                  sep_step
                                  sep_step from (cCfg, uCfg, G, χ, U, idMap) with hid_lt_m hid_none hpres
                                  have hsep' : G.IsSeparable cCfg.κ χ (insert (.fan gf) U) := by
                                    refine ⟨?_, ?_, ?_⟩
                                    · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hgU
                                      · exact ⟨huv, huw, hvw, hαβ, he1_mem, hend1, hc1_none,
                                          he2_mem, hend2, hc2_none, hmiss_u, hmiss_v, hmiss_w⟩
                                      · exact hU.1 g hgU
                                    · intro g₁ hg₁ g₂ hg₂ hne
                                      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
                                      rcases Finset.mem_insert.mp hg₂ with rfl | h2
                                      · exact absurd rfl hne
                                      · rw [Finset.disjoint_left]; intro e' he'
                                        simp only [gf, UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he'
                                        rcases he' with rfl | rfl <;> [exact hun1 g₂ h2; exact hun2 g₂ h2]
                                      · rw [Finset.disjoint_right]; intro e' he'
                                        simp only [gf, UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he'
                                        rcases he' with rfl | rfl <;> [exact hun1 g₁ h1; exact hun2 g₁ h1]
                                      · exact hU.2.1 g₁ h1 g₂ h2 hne
                                    · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
                                      have hna : ∀ z cz, ds (keyPsi z cz) = none → ∀ g ∈ U, g.colorAt z ≠ some cz :=
                                        fun z cz h0 g hgU => by
                                          obtain ⟨j, _, hj⟩ := hU_mem_id g hgU
                                          exact (hpsi z cz).2 h0 j g hj
                                      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
                                      rcases Finset.mem_insert.mp hg₂ with rfl | h2
                                      · rfl
                                      · exfalso; simp only [gf, UComponent.colorAt, UFan.colorAt] at hc₁
                                        split_ifs at hc₁ with hxu hxv
                                        · subst hxu; rcases Option.some.inj hc₁ with rfl; exact hna _ _ hpsi_u g₂ h2 hc₂
                                        · rcases hxv with rfl | rfl <;> (rcases Option.some.inj hc₁ with rfl)
                                          · exact hna _ _ hpsi_v g₂ h2 hc₂
                                          · exact hna _ _ hpsi_w g₂ h2 hc₂
                                      · exfalso; simp only [gf, UComponent.colorAt, UFan.colorAt] at hc₂
                                        split_ifs at hc₂ with hxu hxv
                                        · subst hxu; rcases Option.some.inj hc₂ with rfl; exact hna _ _ hpsi_u g₁ h1 hc₁
                                        · rcases hxv with rfl | rfl <;> (rcases Option.some.inj hc₂ with rfl)
                                          · exact hna _ _ hpsi_v g₁ h1 hc₁
                                          · exact hna _ _ hpsi_w g₁ h1 hc₁
                                      · exact hU.2.2 x g₁ h1 g₂ h2 c hc₁ hc₂
                                  have hres : EdgeGraph.IsInsertResult G cCfg.κ χ U (.fan gf)
                                      (if id + 1 = 0 then none else some (insert (.fan gf) U)) := by
                                    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                                    exact ⟨fun _ => rfl, fun hn => absurd hsep' hn⟩
                                  sep_apply coloringDS_of_preservesNonPsi hpres
                                  sep_step
                                  exact fun _ => ⟨rfl, by simp, hid_lt_m⟩

end Vizing.DS9
