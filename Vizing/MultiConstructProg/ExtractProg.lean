module

public import Vizing.DS9.UCompDelete
public import Vizing.DS9.UCompOps
public import Vizing.Sec7Prog.FanPoolInit
public import Vizing.Sec7Prog.PruneModel
public import Vizing.MultiConstruct.Main
public import Vizing.MultiConstructProg.InitUEdges

/-!
# U-Fan Extraction (`Vizing/MultiConstructProg/ExtractProg.lean`)

Implements and verifies extracting the pure u-fan collection `uFanCollection U` from a separable
collection `U` of u-edges and u-fans in `O(|uEdges U| + κ + 1)` oracle steps under
`rdictOracle w dp isPriv`, preserving `ParDictClean` and returning `snapBuf` zeroed:

* `deleteUEdgesOfColorProg` (`OMeets`, `1450 * (uEdgesOfColor U alpha).card + 160`): removes all
  `alpha`-primed u-edges from `U` via `uEdgesOfColorCopy` + `uDeleteById` + `zeroBuf1Prog`.
* `extractUFansProg` (`OMeets`, `1450 * (uEdges U).card + 190 * cCfg.κ + 40`): loops
  `alpha = 1 .. κ`, calling `deleteUEdgesOfColorProg`, producing `U' = uFanCollection U`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### `deleteUEdgesOfColorProg`: delete all `alpha`-primed u-edges from `U` -/

/-- Filter out all `alpha`-primed u-edges from `U`. -/
def eraseUEdgesOfColor (U : Finset (UComponent ℕ ℕ)) (alpha : ℕ) : Finset (UComponent ℕ ℕ) :=
  U.filter fun g => (match g with | .edge e => e.color != alpha | .fan _ => true) = true

/-- Copy all `alpha`-primed u-edge IDs into `snapBuf`, delete each via `uDeleteById`, and zero
`snapBuf[0..cnt-1]`. -/
wram_def deleteUEdgesOfColorProg (fCopyUE fDelById fZeroBuf1 : ℕ) (cH, uH, alpha, snapBuf) {
  cnt := fCopyUE(uH, alpha, snapBuf)
  for t in 0 .. cnt {
    id := mem[snapBuf + t]
    d1 := fDelById(cH, uH, id)
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  return 0
}

def deleteUEdgesOfColorSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, alpha) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ),
      ⌜args = [cH, uH, alpha, snapBuf] ∧ alpha ≤ uCfg.κ ∧ ParDictClean ds⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free snapBuf cCfg.m
  post := fun (cCfg, uCfg, G, χ, U, _, alpha) args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, alpha, snapBuf] ∧ r = 0 ∧ ParDictClean ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ (eraseUEdgesOfColor U alpha) idMap' ds' *
      Assn.free snapBuf cCfg.m

private theorem tail_zero_append_drop_replicate {ls : List ℕ} {m : ℕ} :
    ∀ j, ls.length ≤ j → j < (ls ++ (List.replicate m 0).drop ls.length).length →
      (ls ++ (List.replicate m 0).drop ls.length).getD j 0 = 0 := by
  intro j hj1 hj2
  rw [List.getD_eq_getElem _ _ hj2, List.getElem_append_right (by omega), List.getElem_drop,
    List.getElem_replicate]

private theorem erase_sdiff_take_succ {ls : List ℕ} {U : Finset (UComponent ℕ ℕ)}
    {getUE : ℕ → UEdge ℕ ℕ} {t : ℕ} (ht : t < ls.length) :
    (U \ ((ls.take t).map fun id => UComponent.edge (getUE id)).toFinset).erase
      (.edge (getUE (ls[t]'ht))) =
      U \ ((ls.take (t + 1)).map fun id => UComponent.edge (getUE id)).toFinset := by
  rw [List.take_succ_eq_append_getElem ht]
  ext g
  simp only [Finset.mem_erase, Finset.mem_sdiff, List.map_append, List.map_singleton,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.mem_union, Finset.mem_singleton]
  tauto

private theorem sdiff_take_length_eq_eraseUEdgesOfColor {ls : List ℕ}
    {U : Finset (UComponent ℕ ℕ)} {alpha : ℕ} {getUE : ℕ → UEdge ℕ ℕ}
    (hiff : ∀ e, (∃ a ∈ ls, getUE a = e) ↔ e ∈ uEdgesOfColor U alpha) :
    U \ ((ls.take ls.length).map fun id => UComponent.edge (getUE id)).toFinset =
      eraseUEdgesOfColor U alpha := by
  rw [List.take_length]
  ext g
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map, eraseUEdgesOfColor, Finset.mem_filter]
  cases g with
  | fan f => simp
  | edge e =>
    simp only [UComponent.edge.injEq, and_congr_right_iff]
    intro heU
    rw [hiff e, EdgeGraph.mem_uEdgesOfColor]
    simp [heU, bne_iff_ne]

theorem deleteUEdgesOfColorProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyUE fDelById fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (deleteUEdgesOfColorProg fCopyUE fDelById fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hCopyUE : OMeets (rdictOracle w dp isPriv) w p fCopyUE
      (((uEdgesOfColorCopySpec w).withCost fun (_, uCfg, _, _, _, idMap, _, alpha, _) _ =>
        30 * (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card + 55).toOSpec DictState))
    (hDelById : OMeets (rdictOracle w dp isPriv) w p fDelById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((deleteUEdgesOfColorSpec w).withCost fun (_, _, _, _, U, _, alpha) _ =>
        1450 * (uEdgesOfColor U alpha).card + 160) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, alpha⟩ with hα hClean
  sep_words
  have hu_m : uCfg.m = cCfg.m := by assumption
  -- Relate `bucketSet` cardinality to `(uEdgesOfColor U alpha).card`
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hUI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := by assumption
  have hUW : UCompWordOk w cCfg uCfg := by assumption
  have hbucket_card : (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card =
      (uEdgesOfColor U alpha).card := by
    have hnd := (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).nodup_toList
    have hfin := Finset.toList_toFinset (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha)
    obtain ⟨hnd_m, hfin_m, _⟩ := bucketIds_to_uEdgesOfColor hUI hnd hfin
    rw [← hfin_m, List.toFinset_card_of_nodup hnd_m, List.length_map, Finset.length_toList]
  have hbucket_le_m : (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card ≤ cCfg.m := by
    have hsub : bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha ⊆ Finset.range uCfg.m :=
      Finset.filter_subset _ _
    have h1 := Finset.card_le_card hsub; rw [Finset.card_range] at h1; omega
  sep_apply uCompDS_intro hUI hUW
  have hfree_eq : Assn.free snapBuf cCfg.m = Assn.list snapBuf (List.replicate cCfg.m 0) := rfl
  sep_apply hfree_eq
  have hrep_le : (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card ≤
      (List.replicate cCfg.m 0).length := by simp [hbucket_le_m]
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds, alpha, List.replicate cCfg.m 0)
  have hls_len : ls.length = (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card := by assumption
  have hls_nodup : ls.Nodup := by assumption
  have hls_set : ls.toFinset = bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha := by assumption
  have hls_card : ls.length = (uEdgesOfColor U alpha).card := hls_len.trans hbucket_card
  set buf := ls ++ (List.replicate cCfg.m 0).drop ls.length
  have hbuf_len : buf.length = cCfg.m := by
    simp [buf]; omega
  obtain ⟨_, hmap_fin, hget_id⟩ := bucketIds_to_uEdgesOfColor hUI hls_nodup hls_set
  set getUE := fun id => match idMap id with | some (.edge e) => e | _ => ⟨0, 0, 0, 0⟩
  have hinit_u : U = U \ ((ls.take 0).map fun id => UComponent.edge (getUE id)).toFinset := by simp
  have hinit_rem : ∀ (j : ℕ) (hj : j < ls.length), 0 ≤ j → idMap (ls[j]'hj) = idMap (ls[j]'hj) :=
    fun _ _ _ => rfl
  sep_for (fun t (s : Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × ℕ) =>
    let UC := s.1; let idMapC := s.2.1; let dsC := s.2.2.1; let idT := s.2.2.2.1; let d1T := s.2.2.2.2
    ⟨[cH, uH, alpha, snapBuf, ls.length, t, idT, d1T, 0],
      dsC,
      t ≤ ls.length ∧ ParDictClean dsC ∧
        UC = U \ ((ls.take t).map fun id => UComponent.edge (getUE id)).toFinset ∧
        (∀ (j : ℕ) (hj : j < ls.length), t ≤ j → idMapC (ls[j]'hj) = idMap (ls[j]'hj)),
      (1380 * (ls.length - t) + 25 * ls.length + 70 : ℤ),
      [coloringDS w cH cCfg G χ dsC,
       uCompDS w uH cCfg uCfg G χ UC idMapC dsC,
       Assn.list snapBuf buf]⟩)
    with ⟨UC, idMapC, dsC, idT, d1T⟩
  · -- Loop body: delete `ls[t]`
    have hCleanC : ParDictClean dsC := by assumption
    have hUC_eq : UC = U \ ((ls.take t).map fun id => UComponent.edge (getUE id)).toFinset := by assumption
    have hrem : ∀ (j : ℕ) (hj : j < ls.length), t ≤ j → idMapC (ls[j]'hj) = idMap (ls[j]'hj) := by assumption
    have ht_lt : t < ls.length := by assumption
    obtain ⟨hid_lt_u, hid_map, _⟩ := hget_id (ls[t]'ht_lt) (List.getElem_mem ht_lt)
    have hid_lt : ls[t]'ht_lt < cCfg.m := hu_m ▸ hid_lt_u
    have hidC_map : idMapC (ls[t]'ht_lt) = some (.edge (getUE (ls[t]'ht_lt))) :=
      (hrem t ht_lt le_rfl).trans hid_map
    have hbuf_get : buf[t]'(by omega) = ls[t]'ht_lt := List.getElem_append_left ht_lt
    sep_step
    rw [hbuf_get]
    sep_step from (cCfg, uCfg, G, χ, UC, idMapC)
    · have hpres : DictPreservesNonPsi dsC ds_1 := by assumption
      exact hCleanC.of_preservesNonPsi hpres
    · rw [hidC_map, hUC_eq]
      exact erase_sdiff_take_succ ht_lt
    · intro j hj1 hj2
      have hne : ls[j]'hj1 ≠ ls[t]'ht_lt := (List.Nodup.getElem_inj_iff hls_nodup).ne.mpr (by omega)
      rw [Function.update_of_ne hne]; exact hrem j hj1 (by omega)
  · -- Loop exit: zero `snapBuf[0..cnt-1]` and show `UC = eraseUEdgesOfColor U alpha`
    have hCleanC : ParDictClean dsC := by assumption
    have hUC_eq : UC = U \ ((ls.take ls.length).map fun id => UComponent.edge (getUE id)).toFinset := by assumption
    have htail_z : ∀ j, ls.length ≤ j → j < buf.length → buf.getD j 0 = 0 :=
      tail_zero_append_drop_replicate
    sep_step from (buf, ls.length)
    rw [hbuf_len, hUC_eq, sdiff_take_length_eq_eraseUEdgesOfColor (fun e => by
      rw [← hmap_fin, List.mem_toFinset, List.mem_map]; rfl)]
    sep_step

/-! ### `extractUFansProg`: delete all u-edges across colors `1 .. κ` -/

/-- Delete all u-edges of colors `1 .. κ` from `U`, leaving `uFanCollection U`. -/
wram_def extractUFansProg (fDelColor : ℕ) (cH, uH, kappa, snapBuf) {
  for i in 0 .. kappa {
    alpha := i + 1
    d := fDelColor(cH, uH, alpha, snapBuf)
  }
  return 0
}

def extractUFansSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ),
      ⌜args = [cH, uH, cCfg.κ, snapBuf] ∧
        (∀ e ∈ EdgeGraph.uEdges U, e.color ∈ Finset.Icc 1 cCfg.κ) ∧
        ParDictClean ds⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free snapBuf cCfg.m
  post := fun (cCfg, uCfg, G, χ, U, _) args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, cCfg.κ, snapBuf] ∧ r = 0 ∧ ParDictClean ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ (EdgeGraph.uFanCollection U) idMap' ds' *
      Assn.free snapBuf cCfg.m

private def keepAbove (U : Finset (UComponent ℕ ℕ)) (i : ℕ) : Finset (UComponent ℕ ℕ) :=
  U.filter fun g => (match g with | .edge e => decide (i < e.color) | .fan _ => true) = true

private theorem eraseUEdgesOfColor_keepAbove (U : Finset (UComponent ℕ ℕ)) (i : ℕ) :
    eraseUEdgesOfColor (keepAbove U i) (i + 1) = keepAbove U (i + 1) := by
  ext g
  simp only [eraseUEdgesOfColor, keepAbove, Finset.mem_filter]
  cases g with
  | fan f => simp
  | edge e =>
    simp only [decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

private theorem uEdgesOfColor_keepAbove (U : Finset (UComponent ℕ ℕ)) (i : ℕ) :
    uEdgesOfColor (keepAbove U i) (i + 1) = uEdgesOfColor U (i + 1) := by
  ext e
  simp only [EdgeGraph.mem_uEdgesOfColor, keepAbove, Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩

theorem extractUFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelColor : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extractUFansProg fDelColor))
    (isPriv : ℕ → Bool)
    (hDelColor : OMeets (rdictOracle w dp isPriv) w p fDelColor
      ((deleteUEdgesOfColorSpec w).withCost fun (_, _, _, _, U, _, alpha) _ =>
        1450 * (uEdgesOfColor U alpha).card + 160)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extractUFansSpec w).withCost fun (cCfg, _, _, _, U, _) _ =>
        1450 * (EdgeGraph.uEdges U).card + 190 * cCfg.κ + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hcols hClean
  sep_words
  have hu_κ : uCfg.κ = cCfg.κ := by assumption
  have hWc : ColoringWordOk w cCfg := by assumption
  have hkeep0 : U = keepAbove U 0 := by
    ext g; simp only [keepAbove, Finset.mem_filter]
    cases g with
    | fan f => simp
    | edge e =>
      simp only [decide_eq_true_eq, iff_self_and]
      intro hmem
      have hIcc := hcols e (EdgeGraph.mem_uEdges.mpr hmem)
      rw [Finset.mem_Icc] at hIcc; omega
  have hkeepκ : keepAbove U cCfg.κ = EdgeGraph.uFanCollection U := by
    ext g; simp only [keepAbove, Finset.mem_filter, EdgeGraph.mem_uFanCollection]
    cases g with
    | fan f => simp
    | edge e =>
      simp only [decide_eq_true_eq, reduceCtorEq, exists_false, and_false, iff_false, not_and, not_lt]
      intro hmem
      exact (Finset.mem_Icc.mp (hcols e (EdgeGraph.mem_uEdges.mpr hmem))).2
  let remSum : ℕ → ℕ := fun i => ∑ α ∈ Finset.Icc (i + 1) cCfg.κ, (uEdgesOfColor U α).card
  have hrem0 : remSum 0 = (EdgeGraph.uEdges U).card := by
    dsimp only [remSum]
    exact EdgeGraph.sum_card_uEdgesOfColor hcols
  have hremκ : remSum cCfg.κ = 0 := by
    dsimp only [remSum]
    have hemp : Finset.Icc (cCfg.κ + 1) cCfg.κ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
  have hrem_step : ∀ i < cCfg.κ, remSum i = (uEdgesOfColor U (i + 1)).card + remSum (i + 1) := by
    intro i hi
    dsimp only [remSum]
    have hsplit : Finset.Icc (i + 1) cCfg.κ = insert (i + 1) (Finset.Icc (i + 2) cCfg.κ) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  sep_for (fun i (s : Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × ℕ) =>
    let UC := s.1; let idMapC := s.2.1; let dsC := s.2.2.1; let aT := s.2.2.2.1; let dT := s.2.2.2.2
    ⟨[cH, uH, cCfg.κ, snapBuf, i, aT, dT],
      dsC,
      UC = keepAbove U i ∧ ParDictClean dsC,
      (1450 * remSum i + 180 * (cCfg.κ - i) + 20 : ℤ),
      [coloringDS w cH cCfg G χ dsC,
       uCompDS w uH cCfg uCfg G χ UC idMapC dsC,
       Assn.free snapBuf cCfg.m]⟩)
    with ⟨UC, idMapC, dsC, aT, dT⟩
  · -- Loop body: delete color `i + 1`
    have hUC_eq : UC = keepAbove U i := by assumption
    have hCleanC : ParDictClean dsC := by assumption
    have hi_lt : i < cCfg.κ := by assumption
    have hκ_lt : cCfg.κ + 1 < 2 ^ w := hWc.κ_lt
    have hi1_le : i + 1 ≤ uCfg.κ := by omega
    sep_step
    sep_step from (cCfg, uCfg, G, χ, UC, idMapC, i + 1)
    · have hs := hrem_step i hi_lt
      rw [hUC_eq, uEdgesOfColor_keepAbove]; omega
    · rw [hUC_eq, eraseUEdgesOfColor_keepAbove]
  · -- Loop exit (`i = cCfg.κ`): `UC = uFanCollection U`
    have hUC_eq : UC = keepAbove U cCfg.κ := by assumption
    have hCleanC : ParDictClean dsC := by assumption
    rw [hUC_eq, hkeepκ]
    sep_step

end Vizing.MultiConstructProg
