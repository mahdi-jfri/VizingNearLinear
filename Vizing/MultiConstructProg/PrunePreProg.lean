module

public import Vizing.MultiConstructProg.PrunePreModel
public import Vizing.Sec7Prog.PruneProg
public import Vizing.DS9.UCompDelete
public import WordRAM.Syntax

/-!
# Step 0 of Multigraph `Prune-Vizing-Fans` (`Vizing/MultiConstructProg/PrunePreProg.lean`)

Implements and verifies Step 0 of multigraph `Prune-Vizing-Fans` (`vizing-for-multi.tex:137–138`,
`Vizing/MultiConstruct/PrunePre.lean`) in `O(|E_α(U)| + 1)` oracle steps under
`rdictOracle w dp isPriv`:

* `multiPrunePrePairProg`: eliminates a detected parallel pair `(e_i, e_j)` of `α`-primed u-edges
  via `parDelete`, two `uDeleteEdge` calls, and `uColSet(e_i, α)` (`5650` steps).
* `multiPrunePreScanProg`: scans the snapshot `es[0 .. cnt - 1]`, maintaining unmatched indices in
  `tag = 2` (`keyPar`) and `aliveBuf`, pairing parallel u-edges on the fly (`O(cnt + 1)`).
* `multiPrunePreCompactProg`: compacts surviving unmatched u-edges in-place into
  `(ueU, ueV, ueE)[0 .. out - 1]`, zeroes the tail `out .. cnt - 1` and `aliveBuf`, and calls
  `parDelete` on every surviving entry to restore `ParDictClean` (`O(cnt + 1)`).
* `multiPrunePreProg`: composes `Sec7Prog.copyUEdgesOfColorProg` with scan and compact, returning
  `out = |E_α(U')|` with no two remaining `α`-primed u-edges parallel, all Step 0 potential/count
  invariants established, and all scratch restored to `Assn.free` (`O(|E_α(U)| + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.Sec7Prog Vizing.EdgeGraph Vizing.FanProg

namespace Vizing.MultiConstructProg

/-! ### `multiPrunePrePairProg`: eliminate one parallel pair `(e_i, e_j)` -/

/-- Eliminate a parallel pair `(e_i, e_j)` of `α`-primed u-edges: delete `keyPar`, remove both
from `UCompDS`, and color `e_i.edge ← α`. -/
wram_def multiPrunePrePairProg (fParDel fUDelEdge fUColSet : ℕ)
    (cH, uH, D, alpha, ui, vi, ei, uj, vj, ej) {
  d1 := fParDel(D, ui, vi)
  d2 := fUDelEdge(cH, uH, ui, vi, ei, alpha)
  d3 := fUDelEdge(cH, uH, uj, vj, ej, alpha)
  d4 := fUColSet(cH, uH, ei, alpha)
  return 0
}

structure MultiPrePairCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  α : ℕ
  ei : UEdge ℕ ℕ
  ej : UEdge ℕ ℕ

def multiPrunePrePairSpec (w : ℕ) : OSpec DictState MultiPrePairCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, x.α, x.ei.center, x.ei.leaf, x.ei.edge,
          x.ej.center, x.ej.leaf, x.ej.edge] ∧
        x.ei.color = x.α ∧ x.ej.color = x.α ∧
        UComponent.edge x.ei ∈ x.U ∧ UComponent.edge x.ej ∈ x.U ∧ x.ei ≠ x.ej ∧
        x.ei.edge ∈ x.G.edges ∧ x.ej.edge ∈ x.G.edges ∧
        4 * min x.ei.center x.ei.leaf + 2 < 2 ^ w ∧
        1 ≤ x.α ∧ x.α ≤ x.cCfg.κ ∧
        (∀ v ∈ x.G.ends x.ei.edge, x.α ∈ x.G.miss x.cCfg.κ x.χ v)⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, x.cCfg.dictH, x.α, x.ei.center, x.ei.leaf, x.ei.edge,
          x.ej.center, x.ej.leaf, x.ej.edge] ∧ r = 0 ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k =
          Function.update ds (keyPar x.ei.center x.ei.leaf) none k)⌝ *
      coloringDS w cH x.cCfg x.G (Function.update x.χ x.ei.edge (some x.α)) ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (Function.update x.χ x.ei.edge (some x.α))
        ((x.U.erase (.edge x.ei)).erase (.edge x.ej)) idMap' ds'

theorem multiPrunePrePairProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fParDel fUDelEdge fUColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPrunePrePairProg fParDel fUDelEdge fUColSet))
    (isPriv : ℕ → Bool)
    (hParDel : OMeets (rdictOracle w dp isPriv) w p fParDel
      ((parDeleteSpec w).withCost fun _ _ => 35))
    (hUDelEdge : OMeets (rdictOracle w dp isPriv) w p fUDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hUColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPrunePrePairSpec w).withCost fun _ _ => 5650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hci hcj heiU hejU hene heiG hejG hkey hα1 hαk hmiss
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hei_lt : x.ei.edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ heiG)
  have hej_lt : x.ej.edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ hejG)
  have htag2_0 : SimpleTag2Empty x.cCfg.mode ds := by assumption
  sep_step from (x.ei.center, x.ei.leaf) with hpres_par
  have htag2_1 : SimpleTag2Empty x.cCfg.mode (Function.update ds (keyPar x.ei.center x.ei.leaf) none) :=
    fun hsimp k hk => by
      by_cases heq : k = keyPar x.ei.center x.ei.leaf
      · rw [heq, Function.update_self]
      · rw [Function.update_of_ne heq]; exact htag2_0 hsimp k hk
  sep_apply coloringDS_of_preservesNonPar hpres_par htag2_1
  sep_apply uCompDS_of_preservesNonPar hpres_par htag2_1
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap) with hdel1 hdel1_0 hdel1_1 hdel1_01 hpres1
  have hgei_eq : (⟨x.ei.center, x.ei.leaf, x.ei.edge, x.α⟩ : UEdge ℕ ℕ) = x.ei := by
    cases h : x.ei; simp only [h] at hci; simp [hci]
  rw [hgei_eq] at hdel1 hdel1_1
  have hd2_eq1 : d2 = 1 := by
    rcases hdel1_01 with h0 | h1
    · rw [h0] at hdel1; simp only [↓reduceIte] at hdel1
      exact absurd (hdel1.1 heiU) (by simp)
    · exact h1
  have hU1_eq : U' = x.U.erase (.edge x.ei) := hdel1_1 hd2_eq1
  rw [hU1_eq]
  have hej_U1 : UComponent.edge x.ej ∈ x.U.erase (.edge x.ei) :=
    Finset.mem_erase.mpr ⟨by simp [hene.symm], hejU⟩
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U.erase (.edge x.ei), idMap') with
    hdel2 hdel2_0 hdel2_1 hdel2_01 hpres2
  have hgej_eq : (⟨x.ej.center, x.ej.leaf, x.ej.edge, x.α⟩ : UEdge ℕ ℕ) = x.ej := by
    cases h : x.ej; simp only [h] at hcj; simp [hcj]
  rw [hgej_eq] at hdel2 hdel2_1
  have hd3_eq1 : d3 = 1 := by
    rcases hdel2_01 with h0 | h1
    · rw [h0] at hdel2; simp only [↓reduceIte] at hdel2
      exact absurd (hdel2.1 hej_U1) (by simp)
    · exact h1
  have hU2_eq : U'_1 = (x.U.erase (.edge x.ei)).erase (.edge x.ej) := hdel2_1 hd3_eq1
  rw [hU2_eq]
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, (x.U.erase (.edge x.ei)).erase (.edge x.ej), idMap'_1) with
    hpres3
  have hα_ne0 : x.α ≠ 0 := by omega
  simp only [hα_ne0, ↓reduceIte]
  have hpar_eq : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds_3 k =
      Function.update ds (keyPar x.ei.center x.ei.leaf) none k := by
    intro k hk
    rw [hpres3 k (by omega), ← hpres2 k (by omega), ← hpres1 k (by omega)]
  sep_step

/-! ### `multiPrunePreScanProg`: scan `es[0 .. cnt - 1]` and eliminate parallel pairs -/

/-- Scan `es[0 .. cnt - 1]` in `(ueU, ueV, ueE)`, tracking unmatched indices in `tag = 2` (`keyPar`)
and `aliveBuf` (`1` = alive, `0` = paired/removed). -/
wram_def multiPrunePreScanProg (fParLookup fParIns fPair : ℕ)
    (cH, uH, D, alpha, cnt, ueU, ueV, ueE, aliveBuf) {
  for t in 0 .. cnt {
    ui := mem[ueU + t]
    vi := mem[ueV + t]
    ei := mem[ueE + t]
    r := fParLookup(D, ui, vi)
    if r == 0 {
      d := fParIns(D, ui, vi, t)
      mem[aliveBuf + t] := 1
    } else {
      j := r - 1
      mem[aliveBuf + j] := 0
      uj := mem[ueU + j]
      vj := mem[ueV + j]
      ej := mem[ueE + j]
      d := fPair(cH, uH, D, alpha, ui, vi, ei, uj, vj, ej)
    }
  }
  return 0
}

structure MultiPreScanCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  α : ℕ
  es : List (UEdge ℕ ℕ)
  usL : List ℕ
  vsL : List ℕ
  esL : List ℕ

def multiPrunePreScanSpec (w : ℕ) : OSpec DictState MultiPreScanCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (aliveBuf : ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, x.α, x.es.length, ueU, ueV, ueE, aliveBuf] ∧
        x.cCfg.mode = .multi ∧
        x.G.IsSeparable x.cCfg.κ x.χ x.U ∧
        ParDictClean ds ∧
        x.es.Nodup ∧ x.es.toFinset = uEdgesOfColor x.U x.α ∧
        x.usL.length = x.cCfg.m ∧ x.vsL.length = x.cCfg.m ∧ x.esL.length = x.cCfg.m ∧
        (∀ (t : ℕ) (ht : t < x.es.length),
          x.es[t].color = x.α ∧
          x.usL.getD t 0 = x.es[t].center ∧ x.vsL.getD t 0 = x.es[t].leaf ∧
          x.esL.getD t 0 = x.es[t].edge)⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.list ueU x.usL * Assn.list ueV x.vsL * Assn.list ueE x.esL *
      Assn.free aliveBuf x.cCfg.m
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (aliveBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (aliveL : List ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, x.α, x.es.length, ueU, ueV, ueE, aliveBuf] ∧ r = 0 ∧
        MultiPreScanInv x.G x.cCfg.κ x.α x.cCfg.m x.χ x.U x.es x.es.length χ' U' aliveL ds'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      Assn.list ueU x.usL * Assn.list ueV x.vsL * Assn.list ueE x.esL *
      Assn.list aliveBuf aliveL

theorem multiPrunePreScanProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fParLookup fParIns fPair : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPrunePreScanProg fParLookup fParIns fPair))
    (isPriv : ℕ → Bool)
    (hParLookup : OMeets (rdictOracle w dp isPriv) w p fParLookup
      ((parLookupSpec w).withCost fun _ _ => 35))
    (hParIns : OMeets (rdictOracle w dp isPriv) w p fParIns
      ((parInsertSpec w).withCost fun _ _ => 35))
    (hPair : OMeets (rdictOracle w dp isPriv) w p fPair
      ((multiPrunePrePairSpec w).withCost fun _ _ => 5650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPrunePreScanSpec w).withCost fun x _ => 5800 * x.es.length + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hmode hsep hclean hes_nd hes_fin hus_len hvs_len hes_len hbuf
  sep_words
  have hm_pos : 1 ≤ x.cCfg.m := by assumption
  have hχ0 : x.G.IsPartialColoring x.cCfg.κ x.χ := by assumption
  have hW : ColoringWordOk w x.cCfg := by assumption
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hes_le_m : x.es.length ≤ x.cCfg.m := by
    rw [← List.toFinset_card_of_nodup hes_nd, hes_fin]
    have h1 : (uEdgesOfColor x.U x.α).card ≤ (uEdges x.U).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := card_uFans_add_card_uEdges x.U
    have h3 := hsep.card_le_card_edges
    rw [hE, Finset.card_range] at h3; omega
  have hinit_inv : MultiPreScanInv x.G x.cCfg.κ x.α x.cCfg.m x.χ x.U x.es 0 x.χ x.U
      (List.replicate x.cCfg.m 0) ds :=
    multiPreScanInv_init hχ0 hsep (fun e he => hes_fin ▸ List.mem_toFinset.mpr he) hclean
  unfold Assn.free
  sep_for (fun t (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × List ℕ × DictState ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let χC := st.1; let UC := st.2.1; let idC := st.2.2.1
    let aL := st.2.2.2.1; let dsC := st.2.2.2.2.1
    let r1 := st.2.2.2.2.2.1; let r2 := st.2.2.2.2.2.2.1; let r3 := st.2.2.2.2.2.2.2.1
    let r4 := st.2.2.2.2.2.2.2.2.1; let r5 := st.2.2.2.2.2.2.2.2.2.1
    let r6 := st.2.2.2.2.2.2.2.2.2.2.1; let r7 := st.2.2.2.2.2.2.2.2.2.2.2.1
    let r8 := st.2.2.2.2.2.2.2.2.2.2.2.2.1; let r9 := st.2.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨[cH, uH, x.cCfg.dictH, x.α, x.es.length, ueU, ueV, ueE, aliveBuf, t,
        r1, r2, r3, r4, r5, r6, r7, r8, r9],
      dsC,
      MultiPreScanInv x.G x.cCfg.κ x.α x.cCfg.m x.χ x.U x.es t χC UC aL dsC,
      5780 * (x.es.length - t) + 15,
      [coloringDS w cH x.cCfg x.G χC dsC,
       uCompDS w uH x.cCfg x.uCfg x.G χC UC idC dsC,
       Assn.list ueU x.usL, Assn.list ueV x.vsL, Assn.list ueE x.esL,
       Assn.list aliveBuf aL]⟩)
    with ⟨χC, UC, idC, aL, dsC, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
  · -- Loop body: `t < x.es.length`
    have hinv : MultiPreScanInv x.G x.cCfg.κ x.α x.cCfg.m x.χ x.U x.es t χC UC aL dsC := by assumption
    have hbt := hbuf t hhi
    have hui_eq : x.usL[t]'(by omega) = (x.es[t]'hhi).center := by
      have := hbt.2.1; rwa [List.getD_eq_getElem x.usL 0 (by omega)] at this
    have hvi_eq : x.vsL[t]'(by omega) = (x.es[t]'hhi).leaf := by
      have := hbt.2.2.1; rwa [List.getD_eq_getElem x.vsL 0 (by omega)] at this
    have hei_eq : x.esL[t]'(by omega) = (x.es[t]'hhi).edge := by
      have := hbt.2.2.2; rwa [List.getD_eq_getElem x.esL 0 (by omega)] at this
    have hei_U : UComponent.edge (x.es[t]'hhi) ∈ UC :=
      hinv.rem_mem _ (by rw [List.drop_eq_getElem_cons hhi]; exact List.mem_cons_self ..)
    have hei_val : x.G.IsUEdge x.cCfg.κ χC (x.es[t]'hhi) := hinv.sep.1 _ hei_U
    have hui_lt : (x.es[t]'hhi).center < x.cCfg.n :=
      hends_lt _ hei_val.1 _ (hei_val.2.1 ▸ Sym2.mem_mk_left _ _)
    have hkey_lt : 4 * min (x.es[t]'hhi).center (x.es[t]'hhi).leaf + 2 < 2 ^ w := by
      have := hW.key_lt
      have hmin : min (x.es[t]'hhi).center (x.es[t]'hhi).leaf < x.cCfg.n :=
        lt_of_le_of_lt (Nat.min_le_left _ _) hui_lt
      omega
    have hval_lt : ∀ val, dsC (keyPar (x.es[t]'hhi).center (x.es[t]'hhi).leaf) = some val →
        val + 1 < 2 ^ w := by
      intro val hv
      have hlt := ((hinv.par_dict _ _).1 val hv).1
      have := hW.m_lt; omega
    have hal_len : aL.length = x.cCfg.m := hinv.alive_len
    sep_words
    sep_step; rw [hui_eq] at hui; subst hui
    sep_step; rw [hvi_eq] at hvi; subst hvi
    sep_step; rw [hei_eq] at hei; subst hei
    sep_step from ((x.es[t]'hhi).center, (x.es[t]'hhi).leaf) with hr0 hr1
    sep_step
    · -- `r == 0`: unmatched, insert into `tag = 2` and set `aliveBuf[t] := 1`
      have hnone : dsC (keyPar (x.es[t]'hhi).center (x.es[t]'hhi).leaf) = none := hr0.mp hcond
      have hcapC : dsC (3, 1) = some x.cCfg.dictK := by assumption
      have hcap_ge : 16 * x.cCfg.m ≤ x.cCfg.dictK := by assumption
      have hfitC : DictColorsFit x.cCfg.mode x.cCfg.κ dsC := by assumption
      have hcrC : ColorInRange dsC (max (x.es[t]'hhi).center (x.es[t]'hhi).leaf) :=
        (hmode ▸ hfitC).colorInRange_of_multi _
      have hkfitC : DictKeysFit x.cCfg.mode x.cCfg.n dsC := by assumption
      have hkrC : KeyInRange dsC (4 * min (x.es[t]'hhi).center (x.es[t]'hhi).leaf + 2) :=
        (hmode ▸ hkfitC).keyInRange_of_multi _
      have hlive : ∃ K, dsC (3, 1) = some K ∧
          LiveTagCardLe (Function.update dsC (keyPar (x.es[t]'hhi).center (x.es[t]'hhi).leaf) (some t)) 2 (K / 8) := by
        refine ⟨x.cCfg.dictK, hcapC,
          liveTagCardLe_tag2_insert_of_uEdges hinv.only_kp ?_ hes_le_m hm_pos hcap_ge⟩
        intro a b hne
        cases hds : dsC (keyPar a b) with
        | none => exact absurd hds hne
        | some j =>
          obtain ⟨hjt, halj, hendj⟩ := (hinv.par_dict a b).1 j hds
          have hj_lt : j < x.es.length := by omega
          have hej_U : UComponent.edge (x.es[j]'hj_lt) ∈ UC :=
            (mem_uEdgesOfColor.mp (hinv.alive_valid j hjt halj)).1
          have hej_ends := (hinv.sep.1 _ hej_U).2.1
          rw [List.getD_eq_getElem x.es _ hj_lt] at hendj
          exact ⟨j, hj_lt, hendj.symm.trans hej_ends⟩
      sep_step from ((x.es[t]'hhi).center, (x.es[t]'hhi).leaf, t) with hpres_par
      sep_apply coloringDS_of_preservesNonPar_multi hpres_par hmode
      sep_apply uCompDS_of_preservesNonPar_multi hpres_par hmode
      sep_step
      exact multiPreScanInv_step_insert hinv hhi hes_le_m hbt.1 hnone
    · -- `r != 0`: parallel pair found at `j = r - 1`
      have hsome : dsC (keyPar (x.es[t]'hhi).center (x.es[t]'hhi).leaf) = some (r - 1) :=
        (hr1 (r - 1)).mp (by omega)
      have hjt : r - 1 < t := ((hinv.par_dict _ _).1 (r - 1) hsome).1
      have hj_lt : r - 1 < x.es.length := by omega
      have hbj := hbuf (r - 1) hj_lt
      have huj_eq : x.usL[r - 1]'(by omega) = (x.es[r - 1]'hj_lt).center := by
        have := hbj.2.1; rwa [List.getD_eq_getElem x.usL 0 (by omega)] at this
      have hvj_eq : x.vsL[r - 1]'(by omega) = (x.es[r - 1]'hj_lt).leaf := by
        have := hbj.2.2.1; rwa [List.getD_eq_getElem x.vsL 0 (by omega)] at this
      have hej_eq : x.esL[r - 1]'(by omega) = (x.es[r - 1]'hj_lt).edge := by
        have := hbj.2.2.2; rwa [List.getD_eq_getElem x.esL 0 (by omega)] at this
      have hstep_base := multiPreScanInv_step_pair hinv hes_nd hhi hes_le_m hbt.1 hsome
        (ds' := Function.update dsC (keyPar (x.es[t]'hhi).center (x.es[t]'hhi).leaf) none)
        (fun _ _ => rfl)
      sep_step
      sep_step
      sep_step; rw [huj_eq] at huj; subst huj
      sep_step; rw [hvj_eq] at hvj; subst hvj
      sep_step; rw [hej_eq] at hej; subst hej
      let pairCtx : MultiPrePairCtx :=
        ⟨x.cCfg, x.uCfg, x.G, χC, UC, idC, x.α, x.es[t]'hhi, x.es[r - 1]'hj_lt⟩
      have heic' : pairCtx.ei.color = pairCtx.α := hbt.1
      have hejc' : pairCtx.ej.color = pairCtx.α := hbj.1
      have hkey' : 4 * min pairCtx.ei.center pairCtx.ei.leaf + 2 < 2 ^ w := hkey_lt
      have heiU' : UComponent.edge pairCtx.ei ∈ pairCtx.U := hstep_base.2.1
      have hejU' : UComponent.edge pairCtx.ej ∈ pairCtx.U := hstep_base.2.2.1
      have hene' : pairCtx.ei ≠ pairCtx.ej := hstep_base.2.2.2.1
      have heiG' : pairCtx.ei.edge ∈ pairCtx.G.edges := hstep_base.2.2.2.2.1
      have hejG' : pairCtx.ej.edge ∈ pairCtx.G.edges := hstep_base.2.2.2.2.2.1
      have hα1' : 1 ≤ pairCtx.α := hstep_base.2.2.2.2.2.2.1
      have hαk' : pairCtx.α ≤ pairCtx.cCfg.κ := hstep_base.2.2.2.2.2.2.2.1
      have hmiss' : ∀ v ∈ pairCtx.G.ends pairCtx.ei.edge, pairCtx.α ∈ pairCtx.G.miss pairCtx.cCfg.κ pairCtx.χ v :=
        hstep_base.2.2.2.2.2.2.2.2.1
      sep_step from pairCtx
      exact (multiPreScanInv_step_pair hinv hes_nd hhi hes_le_m hbt.1 hsome (by assumption)).2.2.2.2.2.2.2.2.2
  · -- Loop exit: `t = x.es.length`
    sep_step

/-! ### `multiPrunePreCompactProg`: compact surviving u-edges and restore `ParDictClean` -/

/-- Compact surviving unmatched u-edges (`aliveBuf[t] == 1`) into `(ueU, ueV, ueE)[0 .. out - 1]`,
zero `(ueU, ueV, ueE)[out .. cnt - 1]` and `aliveBuf[0 .. cnt - 1]`, and delete all surviving
`keyPar` entries from `D` so `ParDictClean` is restored. -/
wram_def multiPrunePreCompactProg (fParDel : ℕ) (D, cnt, ueU, ueV, ueE, aliveBuf) {
  out := 0
  for t in 0 .. cnt {
    a := mem[aliveBuf + t]
    u := mem[ueU + t]
    v := mem[ueV + t]
    e := mem[ueE + t]
    mem[ueU + t] := 0
    mem[ueV + t] := 0
    mem[ueE + t] := 0
    if a == 1 {
      mem[aliveBuf + t] := 0
      d := fParDel(D, u, v)
      mem[ueU + out] := u
      mem[ueV + out] := v
      mem[ueE + out] := e
      out := out + 1
    }
  }
  return out
}

structure MultiPreCompactCtx where
  cCfg : ColoringCfg
  G : EdgeGraph ℕ ℕ
  es : List (UEdge ℕ ℕ)
  usL : List ℕ
  vsL : List ℕ
  esL : List ℕ
  aliveL : List ℕ

def multiPrunePreCompactSpec (w : ℕ) : OSpec DictState MultiPreCompactCtx where
  pre := fun x args ds =>
    ⨆ (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (aliveBuf : ℕ),
      ⌜args = [x.cCfg.dictH, x.es.length, ueU, ueV, ueE, aliveBuf] ∧
        x.es.length ≤ x.cCfg.m ∧
        x.usL.length = x.cCfg.m ∧ x.vsL.length = x.cCfg.m ∧ x.esL.length = x.cCfg.m ∧
        x.aliveL.length = x.cCfg.m ∧
        (∀ j, x.es.length ≤ j → j < x.cCfg.m →
          x.aliveL.getD j 0 = 0 ∧ x.usL.getD j 0 = 0 ∧ x.vsL.getD j 0 = 0 ∧ x.esL.getD j 0 = 0) ∧
        (∀ j < x.cCfg.m, x.aliveL.getD j 0 = 0 ∨ x.aliveL.getD j 0 = 1) ∧
        (∀ (t : ℕ) (ht : t < x.es.length),
          x.usL.getD t 0 = x.es[t].center ∧ x.vsL.getD t 0 = x.es[t].leaf ∧
          x.esL.getD t 0 = x.es[t].edge ∧
          4 * min x.es[t].center x.es[t].leaf + 2 < 2 ^ w) ∧
        (∀ (j₁ j₂ : ℕ) (h1 : j₁ < x.es.length) (h2 : j₂ < x.es.length),
          x.aliveL.getD j₁ 0 = 1 → x.aliveL.getD j₂ 0 = 1 → j₁ ≠ j₂ →
          x.G.ends (x.es[j₁]'h1).edge ≠ x.G.ends (x.es[j₂]'h2).edge) ∧
        (∀ (t : ℕ) (ht : t < x.es.length),
          x.aliveL.getD t 0 = 1 → x.G.ends (x.es[t]'ht).edge = s(x.es[t].center, x.es[t].leaf)) ∧
        ds (3, 0) = some x.cCfg.dictH ∧
        ParDictOnlyKeyPar ds ∧
        ParIdxInv x.G x.es x.aliveL x.es.length ds⌝ *
      Assn.list ueU x.usL * Assn.list ueV x.vsL * Assn.list ueE x.esL *
      Assn.list aliveBuf x.aliveL
  post := fun x args ds out ds' =>
    ⨆ (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (aliveBuf : ℕ)
      (usL' : List ℕ) (vsL' : List ℕ) (esL' : List ℕ),
      let es' := parOfAlive x.es x.aliveL x.es.length
      ⌜args = [x.cCfg.dictH, x.es.length, ueU, ueV, ueE, aliveBuf] ∧
        out = es'.length ∧
        DictPreservesNonPar ds ds' ∧ ParDictClean ds' ∧
        usL'.length = x.cCfg.m ∧ vsL'.length = x.cCfg.m ∧ esL'.length = x.cCfg.m ∧
        (∀ (k : ℕ) (hk : k < es'.length),
          usL'.getD k 0 = (es'[k]'hk).center ∧ vsL'.getD k 0 = (es'[k]'hk).leaf ∧
          esL'.getD k 0 = (es'[k]'hk).edge) ∧
        (∀ j, es'.length ≤ j → j < x.cCfg.m →
          usL'.getD j 0 = 0 ∧ vsL'.getD j 0 = 0 ∧ esL'.getD j 0 = 0)⌝ *
      Assn.list ueU usL' * Assn.list ueV vsL' * Assn.list ueE esL' *
      Assn.free aliveBuf x.cCfg.m

private theorem multiPreCompactInv_step_alive {G : EdgeGraph ℕ ℕ} {m : ℕ}
    {es : List (UEdge ℕ ℕ)} {aliveL usC vsC esC aC : List ℕ} {ds dsC ds' : DictState} {t : ℕ}
    (hes_le : es.length ≤ m) (ht : t < es.length)
    (hal_t : aliveL.getD t 0 = 1)
    (hends : ∀ i (hi : i < es.length), aliveL.getD i 0 = 1 →
      G.ends (es[i]'hi).edge = s((es[i]'hi).center, (es[i]'hi).leaf))
    (hnotpar : ∀ i j (hi : i < es.length) (hj : j < es.length),
      aliveL.getD i 0 = 1 → aliveL.getD j 0 = 1 → i ≠ j →
      G.ends (es[i]'hi).edge ≠ G.ends (es[j]'hj).edge)
    (hinv : MultiPreCompactInv G m es aliveL t usC vsC esC aC ds dsC)
    (hpres_step : DictPreservesNonPar dsC ds')
    (hds' : ds' = Function.update dsC (keyPar (es[t]'ht).center (es[t]'ht).leaf) none) :
    MultiPreCompactInv G m es aliveL (t + 1)
      ((usC.set t 0).set (parOfAlive es aliveL t).length (es[t]'ht).center)
      ((vsC.set t 0).set (parOfAlive es aliveL t).length (es[t]'ht).leaf)
      ((esC.set t 0).set (parOfAlive es aliveL t).length (es[t]'ht).edge)
      (aC.set t 0) ds ds' := by
  have hus_l := hinv.us_len; have hvs_l := hinv.vs_len
  have hes_l := hinv.es_len; have ha_l := hinv.a_len
  have hout_le : (parOfAlive es aliveL t).length ≤ t := parOfAlive_length_le es aliveL t
  have hpar_succ : parOfAlive es aliveL (t + 1) = parOfAlive es aliveL t ++ [es[t]'ht] :=
    parOfAlive_succ_one ht hal_t
  have hset_get : ∀ (xs : List ℕ) (v : ℕ), xs.length = m → ∀ j < m,
      ((xs.set t 0).set (parOfAlive es aliveL t).length v).getD j 0 =
        if j = (parOfAlive es aliveL t).length then v
        else if j = t then 0 else xs.getD j 0 := by
    intro xs v hxl j hj
    rw [List.getD_eq_getElem _ _ (by simp [hxl]; omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h1 : j = (parOfAlive es aliveL t).length
    · subst h1; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm h1), ite_eq_right h1]
      by_cases h2 : j = t
      · subst h2; simp [List.getElem_set_self]
      · simp [h2, List.getElem_set_ne (Ne.symm h2)]
  have ha_set : ∀ j < m, (aC.set t 0).getD j 0 = if j = t then 0 else aC.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [ha_l]; omega), List.getD_eq_getElem aC 0 (by omega)]
    by_cases h : j = t
    · subst h; simp [List.getElem_set_self]
    · simp [h, List.getElem_set_ne (Ne.symm h)]
  refine
    { t_le := by omega
      us_len := by simp [hus_l], vs_len := by simp [hvs_l], es_len := by simp [hes_l]
      a_len := by simp [ha_l]
      pres := dictPreservesNonPar_trans hinv.pres hpres_step
      only_kp := hds' ▸ hinv.only_kp.update_keyPar (es[t]'ht).center (es[t]'ht).leaf none
      par_rem := fun a b => by
        rw [hds']
        by_cases hk : keyPar a b = keyPar (es[t]'ht).center (es[t]'ht).leaf
        · rw [hk, Function.update_self]
          have hs : s(a, b) = s((es[t]'ht).center, (es[t]'ht).leaf) := (keyPar_eq_iff ..).mp hk
          refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hal heq => ?_⟩
          rw [ha_set j (by omega), ite_eq_right (by omega), hinv.a_eq_post j (by omega) (by omega)] at hal
          rw [List.getD_eq_getElem es _ hj2] at heq
          exact hnotpar j t hj2 ht hal hal_t (by omega) (heq.trans (hs.trans (hends t ht hal_t).symm))
        · rw [Function.update_of_ne hk]
          have hns : s(a, b) ≠ s((es[t]'ht).center, (es[t]'ht).leaf) :=
            fun h => hk ((keyPar_eq_iff ..).mpr h)
          refine ⟨fun j hj => ?_, fun h0 j hj1 hj2 hal => ?_⟩
          · obtain ⟨hjt, hjl, halj, hendj⟩ := (hinv.par_rem a b).1 j hj
            have hne_jt : j ≠ t := fun h => by
              rw [h, List.getD_eq_getElem es _ ht] at hendj
              exact hns (hendj.symm.trans (hends t ht hal_t))
            exact ⟨by omega, hjl, by rw [ha_set j (by omega), ite_eq_right hne_jt]; exact halj, hendj⟩
          · rw [ha_set j (by omega), ite_eq_right (by omega)] at hal
            exact (hinv.par_rem a b).2 h0 j (by omega) hj2 hal
      a_zero_pre := fun j hj => by
        rw [ha_set j (by omega)]
        by_cases h : j = t
        · simp [h]
        · rw [ite_eq_right h]; exact hinv.a_zero_pre j (by omega)
      a_eq_post := fun j hj1 hj2 => by
        rw [ha_set j hj2, ite_eq_right (by omega)]; exact hinv.a_eq_post j (by omega) hj2
      out_filled := fun k hk => by
        have hk_lt_m : k < m := by
          rw [hpar_succ, List.length_append, List.length_singleton] at hk; omega
        rw [hset_get usC _ hus_l k hk_lt_m, hset_get vsC _ hvs_l k hk_lt_m,
          hset_get esC _ hes_l k hk_lt_m]
        by_cases hkeq : k = (parOfAlive es aliveL t).length
        · subst hkeq
          simp only [↓reduceIte]
          have hget : (parOfAlive es aliveL (t + 1))[(parOfAlive es aliveL t).length]'hk =
              es[t]'ht := by simp [hpar_succ]
          rw [hget]; exact ⟨rfl, rfl, rfl⟩
        · have hk_old : k < (parOfAlive es aliveL t).length := by
            rw [hpar_succ, List.length_append, List.length_singleton] at hk; omega
          have hget : (parOfAlive es aliveL (t + 1))[k]'hk =
              (parOfAlive es aliveL t)[k]'hk_old := by
            simp only [hpar_succ, List.getElem_append_left hk_old]
          rw [ite_eq_right hkeq, ite_eq_right hkeq, ite_eq_right hkeq,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hget]
          exact hinv.out_filled k hk_old
      mid_zero := fun j hj1 hj2 => by
        rw [hpar_succ, List.length_append, List.length_singleton] at hj1
        have hj_ne_out : j ≠ (parOfAlive es aliveL t).length := by omega
        rw [hset_get usC _ hus_l j (by omega), hset_get vsC _ hvs_l j (by omega),
          hset_get esC _ hes_l j (by omega),
          ite_eq_right hj_ne_out, ite_eq_right hj_ne_out, ite_eq_right hj_ne_out]
        by_cases hjt : j = t
        · simp [hjt]
        · rw [ite_eq_right hjt, ite_eq_right hjt, ite_eq_right hjt]
          exact hinv.mid_zero j (by omega) (by omega)
      rem_filled := fun j hj1 hj2 => by
        rw [hset_get usC _ hus_l j (by omega), hset_get vsC _ hvs_l j (by omega),
          hset_get esC _ hes_l j (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hinv.rem_filled j (by omega) hj2
      tail_zero := fun j hj1 hj2 => by
        rw [hset_get usC _ hus_l j hj2, hset_get vsC _ hvs_l j hj2, hset_get esC _ hes_l j hj2,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hinv.tail_zero j hj1 hj2 }

private theorem multiPreCompactInv_step_dead {G : EdgeGraph ℕ ℕ} {m : ℕ}
    {es : List (UEdge ℕ ℕ)} {aliveL usC vsC esC aC : List ℕ} {ds dsC : DictState} {t : ℕ}
    (hes_le : es.length ≤ m) (ht : t < es.length)
    (hal_0 : aliveL.getD t 0 = 0)
    (hinv : MultiPreCompactInv G m es aliveL t usC vsC esC aC ds dsC) :
    MultiPreCompactInv G m es aliveL (t + 1)
      (usC.set t 0) (vsC.set t 0) (esC.set t 0) aC ds dsC := by
  have hus_l := hinv.us_len; have hvs_l := hinv.vs_len
  have hes_l := hinv.es_len; have ha_l := hinv.a_len
  have hout_le : (parOfAlive es aliveL t).length ≤ t := parOfAlive_length_le es aliveL t
  have hpar_eq : parOfAlive es aliveL (t + 1) = parOfAlive es aliveL t :=
    parOfAlive_succ_zero (by omega)
  have hset0 : ∀ (xs : List ℕ), xs.length = m → ∀ j < m,
      (xs.set t 0).getD j 0 = if j = t then 0 else xs.getD j 0 := by
    intro xs hxl j hj
    rw [List.getD_eq_getElem _ _ (by simp [hxl]; omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : j = t
    · subst h; simp [List.getElem_set_self]
    · simp [h, List.getElem_set_ne (Ne.symm h)]
  refine
    { t_le := by omega
      us_len := by simp [hus_l], vs_len := by simp [hvs_l], es_len := by simp [hes_l], a_len := ha_l
      pres := hinv.pres
      only_kp := hinv.only_kp
      par_rem := fun a b =>
        ⟨fun j hj => by
          obtain ⟨hjt, hjl, halj, hendj⟩ := (hinv.par_rem a b).1 j hj
          have hne_jt : j ≠ t := fun h => by
            subst h; rw [hinv.a_eq_post j le_rfl (by omega)] at halj; omega
          exact ⟨by omega, hjl, halj, hendj⟩,
         fun h0 j hj1 hj2 hal => (hinv.par_rem a b).2 h0 j (by omega) hj2 hal⟩
      a_zero_pre := fun j hj => by
        by_cases h : j = t
        · subst h; rw [hinv.a_eq_post j le_rfl (by omega)]; exact hal_0
        · exact hinv.a_zero_pre j (by omega)
      a_eq_post := fun j hj1 hj2 => hinv.a_eq_post j (by omega) hj2
      out_filled := fun k hk => by
        have hk' : k < (parOfAlive es aliveL t).length := by rw [← hpar_eq]; exact hk
        have hget : (parOfAlive es aliveL (t + 1))[k]'hk =
            (parOfAlive es aliveL t)[k]'hk' := by simp only [hpar_eq]
        rw [hset0 usC hus_l k (by omega), hset0 vsC hvs_l k (by omega), hset0 esC hes_l k (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hget]
        exact hinv.out_filled k hk'
      mid_zero := fun j hj1 hj2 => by
        rw [hpar_eq] at hj1
        rw [hset0 usC hus_l j (by omega), hset0 vsC hvs_l j (by omega), hset0 esC hes_l j (by omega)]
        by_cases h : j = t
        · simp [h]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
          exact hinv.mid_zero j hj1 (by omega)
      rem_filled := fun j hj1 hj2 => by
        rw [hset0 usC hus_l j (by omega), hset0 vsC hvs_l j (by omega), hset0 esC hes_l j (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hinv.rem_filled j (by omega) hj2
      tail_zero := fun j hj1 hj2 => by
        rw [hset0 usC hus_l j hj2, hset0 vsC hvs_l j hj2, hset0 esC hes_l j hj2,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hinv.tail_zero j hj1 hj2 }

theorem multiPrunePreCompactProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fParDel : ℕ}
    (hw : 1 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPrunePreCompactProg fParDel))
    (isPriv : ℕ → Bool)
    (hParDel : OMeets (rdictOracle w dp isPriv) w p fParDel
      ((parDeleteSpec w).withCost fun _ _ => 35)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPrunePreCompactSpec w).withCost fun x _ => 170 * x.es.length + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hes_le hus_len hvs_len hes_len hal_len htail hbin hbuf hnotpar hends hopen honly hpar
  sep_words
  have hinit : MultiPreCompactInv x.G x.cCfg.m x.es x.aliveL 0 x.usL x.vsL x.esL x.aliveL ds ds :=
    { t_le := Nat.zero_le _
      us_len := hus_len, vs_len := hvs_len, es_len := hes_len, a_len := hal_len
      pres := DictPreservesNonPar.refl ds
      only_kp := honly
      par_rem := fun a b =>
        ⟨fun j hj => ⟨Nat.zero_le _, (hpar a b).1 j hj⟩,
         fun h0 j _ hj hal => (hpar a b).2 h0 j hj hal⟩
      a_zero_pre := fun _ hj => by omega
      a_eq_post := fun _ _ _ => rfl
      out_filled := fun _ hk => by simp [parOfAlive_zero] at hk
      mid_zero := fun _ _ hj => by omega
      rem_filled := fun j _ hj2 => ⟨(hbuf j hj2).1, (hbuf j hj2).2.1, (hbuf j hj2).2.2.1⟩
      tail_zero := fun j hj1 hj2 => ⟨(htail j hj1 hj2).2.1, (htail j hj1 hj2).2.2.1, (htail j hj1 hj2).2.2.2⟩ }
  sep_step
  sep_for (fun t (st : List ℕ × List ℕ × List ℕ × List ℕ × DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let usC := st.1; let vsC := st.2.1; let esC := st.2.2.1; let aC := st.2.2.2.1
    let dsC := st.2.2.2.2.1
    let aT := st.2.2.2.2.2.1; let uT := st.2.2.2.2.2.2.1; let vT := st.2.2.2.2.2.2.2.1
    let eT := st.2.2.2.2.2.2.2.2.1; let dT := st.2.2.2.2.2.2.2.2.2
    ⟨[x.cCfg.dictH, x.es.length, ueU, ueV, ueE, aliveBuf,
        (parOfAlive x.es x.aliveL t).length, t, aT, uT, vT, eT, dT],
      dsC,
      MultiPreCompactInv x.G x.cCfg.m x.es x.aliveL t usC vsC esC aC ds dsC,
      155 * (x.es.length - t) + 15,
      [Assn.list ueU usC, Assn.list ueV vsC, Assn.list ueE esC, Assn.list aliveBuf aC]⟩)
    with ⟨usC, vsC, esC, aC, dsC, aT, uT, vT, eT, dT⟩
  · -- Loop body: `t < x.es.length`
    have hinv : MultiPreCompactInv x.G x.cCfg.m x.es x.aliveL t usC vsC esC aC ds dsC := by assumption
    have hus_l := hinv.us_len; have hvs_l := hinv.vs_len; have hes_l := hinv.es_len; have ha_l := hinv.a_len
    have hout_le_t : (parOfAlive x.es x.aliveL t).length ≤ t := parOfAlive_length_le x.es x.aliveL t
    have ha_get : aC[t]'(by omega) = x.aliveL.getD t 0 := by
      rw [← List.getD_eq_getElem aC 0 (by omega)]; exact hinv.a_eq_post t le_rfl (by omega)
    have hrem_t := hinv.rem_filled t le_rfl hhi
    have hu_get : usC[t]'(by omega) = (x.es[t]'hhi).center := by
      rw [← List.getD_eq_getElem usC 0 (by omega)]; exact hrem_t.1
    have hv_get : vsC[t]'(by omega) = (x.es[t]'hhi).leaf := by
      rw [← List.getD_eq_getElem vsC 0 (by omega)]; exact hrem_t.2.1
    have he_get : esC[t]'(by omega) = (x.es[t]'hhi).edge := by
      rw [← List.getD_eq_getElem esC 0 (by omega)]; exact hrem_t.2.2
    sep_step; rw [ha_get]
    sep_step; rw [hu_get]
    sep_step; rw [hv_get]
    sep_step; rw [he_get]
    sep_step
    sep_step
    sep_step
    sep_step
    · -- `a == 1`: surviving entry
      have hal_t : x.aliveL.getD t 0 = 1 := hcond
      have hkey_lt : 4 * min (x.es[t]'hhi).center (x.es[t]'hhi).leaf + 2 < 2 ^ w := (hbuf t hhi).2.2.2
      have hpar_succ := parOfAlive_succ_one hhi hal_t
      have hout_succ : (parOfAlive x.es x.aliveL (t + 1)).length = (parOfAlive x.es x.aliveL t).length + 1 := by
        rw [hpar_succ, List.length_append, List.length_singleton]
      have hout_lt_w : (parOfAlive x.es x.aliveL t).length + 1 < 2 ^ w := by
        have : x.es.length < 2 ^ w := by assumption
        omega
      have hopenC : dsC (3, 0) = some x.cCfg.dictH :=
        (hinv.pres (3, 0) (by decide)).trans hopen
      sep_step
      sep_step from ((x.es[t]'hhi).center, (x.es[t]'hhi).leaf) with hpres_step
      sep_step
      sep_step
      sep_step
      sep_step
      exact multiPreCompactInv_step_alive hes_le hhi hal_t hends hnotpar hinv hpres_step rfl
    · -- `a != 1`: dead entry (`a = 0`)
      have hal_0 : x.aliveL.getD t 0 = 0 := by
        rcases hbin t (by omega) with h0 | h1
        · exact h0
        · exact absurd h1 hcond
      have hpar_eq : parOfAlive x.es x.aliveL (t + 1) = parOfAlive x.es x.aliveL t :=
        parOfAlive_succ_zero hcond
      sep_step
      exact multiPreCompactInv_step_dead hes_le hhi hal_0 hinv
  · -- After loop: `t = x.es.length`
    have hinv : MultiPreCompactInv x.G x.cCfg.m x.es x.aliveL x.es.length usC vsC esC aC ds dsC := by
      assumption
    have hclean : ParDictClean dsC := fun k hk => by
      by_cases hex : ∃ a b : ℕ, k = keyPar a b
      · rcases hex with ⟨a, b, rfl⟩
        cases h : dsC (keyPar a b) with
        | none => rfl
        | some j =>
          obtain ⟨h1, h2, _, _⟩ := (hinv.par_rem a b).1 j h
          omega
      · exact hinv.only_kp k hk fun a b heq => hex ⟨a, b, heq⟩
    have ha_zero : aC = List.replicate x.cCfg.m 0 := by
      refine list_eq_replicate_zero hinv.a_len fun j hj => ?_
      by_cases hlt : j < x.es.length
      · exact hinv.a_zero_pre j hlt
      · rw [hinv.a_eq_post j (by omega) hj]; exact (htail j (by omega) hj).1
    have htail_end : ∀ j, (parOfAlive x.es x.aliveL x.es.length).length ≤ j → j < x.cCfg.m →
        usC.getD j 0 = 0 ∧ vsC.getD j 0 = 0 ∧ esC.getD j 0 = 0 := by
      intro j hj1 hj2
      by_cases hlt : j < x.es.length
      · exact hinv.mid_zero j hj1 hlt
      · exact hinv.tail_zero j (by omega) hj2
    have hpres_end : DictPreservesNonPar ds dsC := hinv.pres
    have hus_end : usC.length = x.cCfg.m := hinv.us_len
    have hvs_end : vsC.length = x.cCfg.m := hinv.vs_len
    have hes_end : esC.length = x.cCfg.m := hinv.es_len
    have hout_end := hinv.out_filled
    rw [ha_zero]
    unfold Assn.free
    sep_step

/-! ### `multiPrunePreProg`: full Step 0 of multigraph `Prune-Vizing-Fans` -/

/-- Full Step 0 of multigraph `Prune-Vizing-Fans`: snapshot `E_α(U)`, eliminate all parallel
`α`-primed u-edges, compact the surviving non-parallel u-edges into `(ueU, ueV, ueE)[0..out-1]`,
and return `out = |E_α(U')|`. -/
wram_def multiPrunePreProg (fCopyUEdges fPreScan fPreCompact : ℕ)
    (cH, uH, D, alpha, snapBuf, compBuf, ueU, ueV, ueE) {
  cnt := fCopyUEdges(uH, alpha, snapBuf, compBuf, ueU, ueV, ueE)
  d1 := fPreScan(cH, uH, D, alpha, cnt, ueU, ueV, ueE, snapBuf)
  out := fPreCompact(D, cnt, ueU, ueV, ueE, snapBuf)
  return out
}

structure MultiPrunePreCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  α : ℕ

/-- Postcondition bundle of `multiPrunePreProg` (Step 0, `vizing-for-multi.tex:137–138`). -/
structure MultiPrunePrePost (x : MultiPrunePreCtx) (χ' : ℕ → Option ℕ)
    (U' : Finset (UComponent ℕ ℕ)) (es' : List (UEdge ℕ ℕ)) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U'
  uEdges_sub : uEdges U' ⊆ uEdges x.U
  uFans_eq : uFans U' = uFans x.U
  no_parallel_α : ∀ e₁ ∈ uEdgesOfColor U' x.α, ∀ e₂ ∈ uEdgesOfColor U' x.α,
    e₁ ≠ e₂ → x.G.ends e₁.edge ≠ x.G.ends e₂.edge
  es_nodup : es'.Nodup
  es_finset : es'.toFinset = uEdgesOfColor U' x.α
  es_len_le : es'.length ≤ (uEdgesOfColor x.U x.α).card
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)
  pot_le : 3 * (uFans x.U).card + (uEdges x.U).card ≤
    3 * ((uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
      (uEdges U').card

def multiPrunePreSpec (w : ℕ) : OSpec DictState MultiPrunePreCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ) (compBuf : ℕ) (ueU : ℕ) (ueV : ℕ) (ueE : ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, x.α, snapBuf, compBuf, ueU, ueV, ueE] ∧
        x.cCfg.mode = .multi ∧
        x.G.IsSeparable x.cCfg.κ x.χ x.U ∧
        ParDictClean ds ∧ x.α ≤ x.uCfg.κ⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m
  post := fun x args _ out ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ) (compBuf : ℕ) (ueU : ℕ) (ueV : ℕ) (ueE : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (usL' : List ℕ) (vsL' : List ℕ) (esL' : List ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, x.α, snapBuf, compBuf, ueU, ueV, ueE] ∧
        ParDictClean ds' ∧
        usL'.length = x.cCfg.m ∧ vsL'.length = x.cCfg.m ∧ esL'.length = x.cCfg.m ∧
        (∀ j, out ≤ j → j < x.cCfg.m → usL'.getD j 0 = 0 ∧ vsL'.getD j 0 = 0 ∧ esL'.getD j 0 = 0) ∧
        ∃ es' : List (UEdge ℕ ℕ),
          out = es'.length ∧ MultiPrunePrePost x χ' U' es' ∧
          (∀ (k : ℕ) (hk : k < es'.length),
            (es'[k]'hk).color = x.α ∧
            usL'.getD k 0 = (es'[k]'hk).center ∧ vsL'.getD k 0 = (es'[k]'hk).leaf ∧
            esL'.getD k 0 = (es'[k]'hk).edge)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.list ueU usL' * Assn.list ueV vsL' * Assn.list ueE esL'

theorem multiPrunePreProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyUEdges fPreScan fPreCompact : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPrunePreProg fCopyUEdges fPreScan fPreCompact))
    (isPriv : ℕ → Bool)
    (hCopyUEdges : OMeets (rdictOracle w dp isPriv) w p fCopyUEdges
      (((copyUEdgesOfColorSpec w).withCost fun x _ =>
        220 * (uEdgesOfColor x.U x.α).card + 340).toOSpec DictState))
    (hPreScan : OMeets (rdictOracle w dp isPriv) w p fPreScan
      ((multiPrunePreScanSpec w).withCost fun x _ => 5800 * x.es.length + 40))
    (hPreCompact : OMeets (rdictOracle w dp isPriv) w p fPreCompact
      ((multiPrunePreCompactSpec w).withCost fun x _ => 170 * x.es.length + 40)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPrunePreSpec w).withCost fun x _ =>
        6200 * (uEdgesOfColor x.U x.α).card + 460) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hmode hsep hclean hα_le
  sep_words
  have hW : ColoringWordOk w x.cCfg := by assumption
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  let copyCtx : CopyUEdgesCtx := ⟨x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, ds, x.α⟩
  sep_step from copyCtx with hus_len hvs_len hes_len htail_z hex_es hcnt_eq
  dsimp only [copyCtx] at *
  subst hcnt_eq
  rcases hex_es with ⟨es, hes_len_eq, hes_nd, hes_fin, hes_buf⟩
  rw [← hes_len_eq]
  let scanCtx : MultiPreScanCtx :=
    ⟨x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.α, es, usL, vsL, esL⟩
  sep_step from scanCtx with hscan
  dsimp only [scanCtx] at hscan ⊢
  have hes_le_m : es.length ≤ x.cCfg.m := by
    rw [hes_len_eq]
    have h1 : (uEdgesOfColor x.U x.α).card ≤ (uEdges x.U).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := card_uFans_add_card_uEdges x.U
    have h3 := hsep.card_le_card_edges
    rw [hE, Finset.card_range] at h3; omega
  have htail_comp : ∀ j, es.length ≤ j → j < x.cCfg.m →
      aliveL.getD j 0 = 0 ∧ usL.getD j 0 = 0 ∧ vsL.getD j 0 = 0 ∧ esL.getD j 0 = 0 := by
    intro j hj1 hj2
    exact ⟨hscan.alive_tail j hj1 hj2, htail_z j (by omega) hj2⟩
  have hbuf_comp : ∀ (t : ℕ) (ht : t < es.length),
      usL.getD t 0 = es[t].center ∧ vsL.getD t 0 = es[t].leaf ∧ esL.getD t 0 = es[t].edge ∧
      4 * min es[t].center es[t].leaf + 2 < 2 ^ w := by
    intro t ht
    have hbt := hes_buf t ht
    have he_U : UComponent.edge (es[t]'ht) ∈ x.U :=
      (mem_uEdgesOfColor.mp (hes_fin ▸ List.mem_toFinset.mpr (List.getElem_mem ht))).1
    have he_val := hsep.1 _ he_U
    have hu_lt : (es[t]'ht).center < x.cCfg.n :=
      hends_lt _ he_val.1 _ (he_val.2.1 ▸ Sym2.mem_mk_left _ _)
    have hkey : 4 * min (es[t]'ht).center (es[t]'ht).leaf + 2 < 2 ^ w := by
      have := hW.key_lt
      have hmin : min (es[t]'ht).center (es[t]'ht).leaf < x.cCfg.n :=
        lt_of_le_of_lt (Nat.min_le_left _ _) hu_lt
      omega
    exact ⟨hbt.2.1, hbt.2.2.1, hbt.2.2.2, hkey⟩
  have hends_comp : ∀ (t : ℕ) (ht : t < es.length),
      aliveL.getD t 0 = 1 → x.G.ends (es[t]'ht).edge = s(es[t].center, es[t].leaf) := by
    intro t ht hal
    have he_U : UComponent.edge (es[t]'ht) ∈ U' := (mem_uEdgesOfColor.mp (hscan.alive_valid t ht hal)).1
    exact (hscan.sep.1 _ he_U).2.1
  let compCtx : MultiPreCompactCtx := ⟨x.cCfg, x.G, es, usL, vsL, esL, aliveL⟩
  have hal_len_c : compCtx.aliveL.length = compCtx.cCfg.m := hscan.alive_len
  have hal_bin_c : ∀ j < compCtx.cCfg.m, compCtx.aliveL.getD j 0 = 0 ∨ compCtx.aliveL.getD j 0 = 1 :=
    hscan.alive_bin
  have hnotpar_c := hscan.alive_not_par
  have honly_c := hscan.only_kp
  have hpar_c := hscan.par_dict
  sep_words
  sep_step from compCtx with hpres_comp hclean_end hus'_len hvs'_len hes'_len hout_fill htail_end
  dsimp only [compCtx] at *
  sep_apply coloringDS_of_preservesNonPar_multi hpres_comp hmode
  sep_apply uCompDS_of_preservesNonPar_multi hpres_comp hmode
  obtain ⟨hnd', hfin', hlen_le', hnopar', hcol'⟩ := parOfAlive_props hes_nd hes_fin hscan
  have hpost : MultiPrunePrePost x χ' U' (parOfAlive es aliveL es.length) :=
    ⟨hscan.isPartial, hscan.sep, hscan.uEdges_sub, hscan.uFans_eq, hnopar',
     hnd', hfin', hlen_le', hscan.uncol_le, hscan.colorCount_le, hscan.pot_le⟩
  have hex_es' : ∃ es' : List (UEdge ℕ ℕ),
      (parOfAlive es aliveL es.length).length = es'.length ∧ MultiPrunePrePost x χ' U' es' ∧
      (∀ (k : ℕ) (hk : k < es'.length),
        (es'[k]'hk).color = x.α ∧
        usL'.getD k 0 = (es'[k]'hk).center ∧ vsL'.getD k 0 = (es'[k]'hk).leaf ∧
        esL'.getD k 0 = (es'[k]'hk).edge) :=
    ⟨parOfAlive es aliveL es.length, rfl, hpost, fun k hk =>
      ⟨hcol' _ (List.getElem_mem hk), hout_fill k hk⟩⟩
  sep_step

end Vizing.MultiConstructProg
