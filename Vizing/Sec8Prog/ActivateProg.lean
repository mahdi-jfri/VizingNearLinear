module

public import Vizing.Sec8Prog.PrimeStepProg
public import Vizing.Sec8Prog.AltPathEnd
public import Vizing.DS9.AltPathFlipU
public import Vizing.ColorUFans.Activate

/-!
# Algorithm 8 (`Activate-U-Fans`, Section 8.2 & Appendix A) as WordRAM programs

Implements and verifies Algorithm 8 (`Activate-U-Fans`, `color-ufans.tex:185-232`, Appendix A
Lemma A.8) faithfully matching `Vizing/ColorUFans/ActivateDefs.lean`, `ActivateStep.lean`, and
`Activate.lean` step by step:

* `activateDeleteDamaged`: queries `uFindComponent(uH, y, cDmg)`; if present at `idD`, removes it
  from `phiDS` when `phiLookupVert(inPhi, y) == idD + 1`, and deletes it from `UCompDS` via
  `uDeleteById` (`OMeets`, cost `cDel + 450`).
* `activateRemoveZ`: queries `phiLookupVert(inPhi, z)`; if present, removes that u-fan from
  `phiDS` ONLY without touching `UCompDS` (`MeetsPriv`, cost `360`).
* `activateStepProg`: executes one iteration of Algorithm 8 (`activateUFansStepK`) on a chosen
  primed u-fan `f ∈ Φ` at slot `id`, traversing `P_u` via `altPathEnd`, selecting `chosen ∈ {v, w} \ {z}`,
  flipping `P_chosen` via `altPathFlipU`, coloring `eChosen ← α'` via `uColSet`, deleting the
  unique damaged u-fan (if any) from `U` and `Φ` via `activateDeleteDamaged` (matching
  `activateUFansStepK_clean_iff`), and removing the `z`-fan (if any) from `Φ` via `activateRemoveZ`.
  Cost `≤ (2600 + cDel) * (G.activateUFansStepK cCfg.κ st f).2.2`.
* `activateUFansProg`: loops `while 0 < phiSize(phiH)` picking `id := phiGetFirst(phiH)` and
  calling `activateStepProg`, proving deterministic `OMeets` matching Lemma 8.9 (`|Φ₀| ≤ 3 * |C|`,
  `ExtendsTo`), Claim 8.11 (`|U₀| - 2 * |Φ₀| ≤ |U'| ≤ |U₀|`), and Lemma 8.10 (`O(m_α + m_β + |Φ₀|)`
  total steps via the dead `{α, β}`-edge potential `IsDeadABEdges`), leaving `Φ' = ∅`.

Departure from the paper: This file inherits the merge-blocking repair documented in
`ActivateDefs.lean` and `Activate.lean` (traversing `P_u` to `z` and removing any `z`-fan from `Φ`
only, giving `⌈μ / 3⌉` instead of `μ / 2` in Lemma 8.9 while restoring true `O(m / Δ)` runtime in
Lemma 8.10). See `corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9 and 8.10".
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### Helper lemmas for `Activate-U-Fans` -/

private theorem erase_fan_image_filter_colorAt {G : EdgeGraph ℕ ℕ} {κ y c : ℕ}
    {U : Finset (UFan ℕ ℕ)} (hS : IsStructurallySeparable G κ (U.image UComponent.fan))
    {gf : UFan ℕ ℕ} (hgU : gf ∈ U) (hgc : gf.colorAt y = some c) :
    (U.image UComponent.fan).erase (.fan gf) =
      (U.filter (fun g' => g'.colorAt y ≠ some c)).image UComponent.fan := by
  ext comp
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hne, g', hg'U, rfl⟩
    refine ⟨g', ⟨hg'U, fun h => hne ?_⟩, rfl⟩
    exact hS.2.2 y (.fan g') (Finset.mem_image_of_mem _ hg'U)
      (.fan gf) (Finset.mem_image_of_mem _ hgU) c h hgc
  · rintro ⟨g', ⟨hg'U, hnc⟩, rfl⟩
    refine ⟨fun h => hnc (UComponent.fan.inj h ▸ hgc), g', hg'U, rfl⟩

private theorem erase_fan_filter_colorAt {G : EdgeGraph ℕ ℕ} {κ y c : ℕ}
    {U Φ : Finset (UFan ℕ ℕ)} (hS : IsStructurallySeparable G κ (U.image UComponent.fan))
    (hΦU : Φ ⊆ U) {gf : UFan ℕ ℕ} (hgU : gf ∈ U) (hgc : gf.colorAt y = some c) :
    Φ.erase gf = Φ.filter (fun g' => g'.colorAt y ≠ some c) := by
  ext g'
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hg'Φ⟩
    refine ⟨hg'Φ, fun h => hne ?_⟩
    exact UComponent.fan.inj (hS.2.2 y (.fan g') (Finset.mem_image_of_mem _ (hΦU hg'Φ))
      (.fan gf) (Finset.mem_image_of_mem _ hgU) c h hgc)
  · rintro ⟨hg'Φ, hnc⟩
    exact ⟨fun h => hnc (h ▸ hgc), hg'Φ⟩

private theorem filter_colorAt_eq_self_of_not_mem {G : EdgeGraph ℕ ℕ} {κ y c : ℕ}
    {U Φ : Finset (UFan ℕ ℕ)} (hS : IsStructurallySeparable G κ (U.image UComponent.fan))
    (hΦU : Φ ⊆ U) {gf : UFan ℕ ℕ} (hgU : gf ∈ U) (hgc : gf.colorAt y = some c)
    (hgnot : gf ∉ Φ) :
    Φ.filter (fun g' => g'.colorAt y ≠ some c) = Φ := by
  refine Finset.filter_true_of_mem fun g' hg'Φ h => ?_
  have heq : g' = gf := UComponent.fan.inj
    (hS.2.2 y (.fan g') (Finset.mem_image_of_mem _ (hΦU hg'Φ))
      (.fan gf) (Finset.mem_image_of_mem _ hgU) c h hgc)
  exact hgnot (heq ▸ hg'Φ)

private theorem erase_eq_filter_not_mem_vertices {Φ : Finset (UFan ℕ ℕ)}
    (hdisj : ∀ g₁ ∈ Φ, ∀ g₂ ∈ Φ, g₁ ≠ g₂ → Disjoint g₁.vertices g₂.vertices)
    {z : ℕ} {gz : UFan ℕ ℕ} (hgz : gz ∈ Φ) (hz : z ∈ gz.vertices) :
    Φ.erase gz = Φ.filter (fun g => z ∉ g.vertices) := by
  ext g
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hgΦ⟩
    exact ⟨hgΦ, fun hzg => Finset.disjoint_left.mp (hdisj g hgΦ gz hgz hne) hzg hz⟩
  · rintro ⟨hgΦ, hnz⟩
    exact ⟨fun h => hnz (h ▸ hz), hgΦ⟩

private theorem fan_verts_lt_of_struct_sep {G : EdgeGraph ℕ ℕ} {κ n : ℕ}
    {U : Finset (UFan ℕ ℕ)}
    (hS : IsStructurallySeparable G κ (U.image UComponent.fan))
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n)
    {g : UFan ℕ ℕ} (hg : g ∈ U) :
    g.center < n ∧ g.leaf₁ < n ∧ g.leaf₂ < n := by
  have hst := hS.1 (.fan g) (Finset.mem_image_of_mem _ hg)
  obtain ⟨_, _, _, _, he1G, hend1, he2G, hend2, _, _⟩ := hst
  exact ⟨hends g.edge₁ he1G g.center (by rw [hend1]; exact Sym2.mem_mk_left _ _),
    hends g.edge₁ he1G g.leaf₁ (by rw [hend1]; exact Sym2.mem_mk_right _ _),
    hends g.edge₂ he2G g.leaf₂ (by rw [hend2]; exact Sym2.mem_mk_right _ _)⟩

/-! ### `activateDeleteDamaged`: delete unique component at `(y, cDmg)` from `U` and `Φ` -/

/-- Query `Find-Component_U(y, cDmg)`. If a u-fan is found at slot `idD`, remove it from `Φ`
(when `inPhi[y] == idD + 1`) and delete it from `U` via `uDeleteById`. -/
wram_def activateDeleteDamaged (fFind fPhiLookup fReadComp fPhiRem fDel : ℕ)
    (cH, uH, phiH, inPhi, recBuf, y, cDmg) {
  r := fFind(uH, y, cDmg)
  if 0 < r {
    idD := r - 1
    inP := fPhiLookup(inPhi, y)
    if inP == r {
      d := fReadComp(uH, idD, recBuf)
      uD := mem[recBuf + 1]
      vD := mem[recBuf + 2]
      wD := mem[recBuf + 3]
      d := fPhiRem(phiH, inPhi, idD, uD, vD, wD)
    }
    d := fDel(cH, uH, idD)
  }
  return 0
}

/-- Specification of `activateDeleteDamaged`. -/
def activateDeleteDamagedSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan ℕ ℕ) × Finset (UFan ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, Φ, idMap, rL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (y : ℕ) (cDmg : ℕ),
      ⌜args = [cH, uH, phiH, inPhi, recBuf, y, cDmg] ∧
        y < cCfg.n ∧ 1 ≤ cDmg ∧ cDmg ≤ cCfg.κ ∧ Φ ⊆ U ∧ rL.length = 8⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap Φ *
      Assn.list recBuf rL
  post := fun (cCfg, uCfg, G, χ, U, Φ, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (y : ℕ) (cDmg : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (rL' : List ℕ),
      let U' := U.filter (fun g => g.colorAt y ≠ some cDmg)
      let Φ' := Φ.filter (fun g => g.colorAt y ≠ some cDmg)
      ⌜args = [cH, uH, phiH, inPhi, recBuf, y, cDmg] ∧ v = 0 ∧
        rL'.length = 8 ∧ DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ (U'.image UComponent.fan) idMap' ds' *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap' Φ' *
      Assn.list recBuf rL'

theorem activateDeleteDamaged_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFind fPhiLookup fReadComp fPhiRem fDel cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateDeleteDamaged fFind fPhiLookup fReadComp fPhiRem fDel))
    (isPriv : ℕ → Bool)
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFind
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hPhiLookup : OMeets (rdictOracle w dp isPriv) w p fPhiLookup
      (((phiLookupVertSpec w).withCost fun _ _ => 20).toOSpec DictState))
    (hReadComp : OMeets (rdictOracle w dp isPriv) w p fReadComp
      (((uReadCompSpec w).withCost fun _ _ => 95).toOSpec DictState))
    (hPhiRem : OMeets (rdictOracle w dp isPriv) w p fPhiRem
      (((phiRemoveSpec w).withCost fun _ _ => 150).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDel
      ((uDeleteByIdSpec w).withCost fun _ _ => cDel)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activateDeleteDamagedSpec w).withCost fun _ _ => cDel + 450) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, Φ, idMap, rL⟩ with hy hc1 hc2 hΦU hrL
  sep_words
  have hWc : ColoringWordOk w cCfg := by assumption
  have hc_lt : cDmg < 2 ^ w := by have := hWc.κ_lt; omega
  sep_apply coloringDS_extract_ends_lt
  have hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n := by assumption
  sep_apply uCompDS_eq w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds
  have hI : UCompInv cCfg uCfg G (U.image UComponent.fan) idMap ds freshId freeTop compRecL freeL ownerL :=
    by assumption
  have hWu : UCompWordOk w cCfg uCfg := by assumption
  have hsep : IsStructurallySeparable G cCfg.κ (U.image UComponent.fan) := hI.struct_sep
  have hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := hI.id_inj
  have hw1 : 1 < 2 ^ w := by have := hWc.κ_lt; omega
  sep_apply uCompDS_intro hI hWu
  sep_apply phiDS_eq w phiH inPhi cCfg.m cCfg.n idMap Φ
  have hPhiI : PhiInv cCfg.m cCfg.n idMap Φ phiIds inPhiL := by assumption
  have hm_lt_w : cCfg.m < 2 ^ w := by assumption
  sep_apply phiDS_intro hPhiI hm_lt_w
  sep_step from (cCfg, uCfg, G, χ, U.image UComponent.fan, idMap) with _ hr_pos hr_zero hr
  sep_step
  · -- `0 < r`: unique damaged u-fan `gf ∈ U` at slot `idD = r - 1`
    have hr_pos' : 0 < (ds (keyPsi y cDmg)).elim 0 (· + 1) := by omega
    obtain ⟨g, hmap_g, hgU, hgc, hid_lt⟩ := hr_pos hr_pos'
    obtain ⟨gf, hgfU, rfl⟩ := Finset.mem_image.mp hgU
    have hmap_gf : idMap (r - 1) = some (.fan gf) := by rw [hr]; exact hmap_g
    have hid_lt' : r - 1 < cCfg.m := by rw [hr]; exact hid_lt
    have hgf_col : gf.colorAt y = some cDmg := hgc
    have hy_in_gf : y ∈ gf.vertices := EdgeGraph.IsUFan.mem_vertices_of_colorAt hgf_col
    have hverts_lt := fan_verts_lt_of_struct_sep hsep hends hgfU
    iterate 3 sep_step
    sep_step from (phiH, cCfg.m, cCfg.n, idMap, Φ) with hinP0 hinP_pos
    sep_step
    sep_step
    · -- `inP = r`: `gf ∈ Φ`, remove from `Φ` then delete from `U`
      have hinP_gt : 0 < inP := by omega
      obtain ⟨_, fanP, hfanPΦ, hmapP, _⟩ := hinP_pos hinP_gt
      have hgf_eq : fanP = gf := by
        have h1 : idMap (inP - 1) = some (.fan gf) := by rw [hcond_1]; exact hmap_gf
        rw [hmapP] at h1; exact UComponent.fan.inj (Option.some.inj h1)
      subst hgf_eq
      sep_step
      sep_step from (cCfg, uCfg, G, χ, U.image UComponent.fan, idMap, ds, rL)
      have hrec1 : ∀ h, (compRecord (idMap (r - 1)))[1]'h = fanP.center := fun _ => by
        simp only [hmap_gf]; rfl
      have hrec2 : ∀ h, (compRecord (idMap (r - 1)))[2]'h = fanP.leaf₁ := fun _ => by
        simp only [hmap_gf]; rfl
      have hrec3 : ∀ h, (compRecord (idMap (r - 1)))[3]'h = fanP.leaf₂ := fun _ => by
        simp only [hmap_gf]; rfl
      sep_step; sep_step; simp only [hrec1] at huD ⊢; subst huD
      sep_step; sep_step; simp only [hrec2] at hvD ⊢; subst hvD
      sep_step; sep_step; simp only [hrec3] at hwD ⊢; subst hwD
      sep_step from (cCfg.m, cCfg.n, idMap, Φ, fanP)
      sep_step from (cCfg, uCfg, G, χ, U.image UComponent.fan, idMap) with _ hpres
      rw [hmap_gf]; dsimp only
      rw [erase_fan_image_filter_colorAt hsep hgfU hgf_col]
      rw [erase_fan_filter_colorAt hsep hΦU hgfU hgf_col]
      have hagree : ∀ j g', g' ∈ Φ.filter (fun g' => g'.colorAt y ≠ some cDmg) →
          idMap j = some (.fan g') → Function.update idMap (r - 1) none j = some (.fan g') := by
        intro j g' hg' hj
        rw [Function.update_apply]
        split_ifs with hjeq
        · subst hjeq; rw [hmap_gf] at hj; cases hj
          exact absurd hgf_col (Finset.mem_filter.mp hg').2
        · exact hj
      sep_apply phiDS_of_idMap_agree
        (idMap' := Function.update idMap (r - 1) none) (hagree := hagree)
      sep_run
    · -- `inP ≠ r`: `gf ∉ Φ`, delete from `U` only
      have hgf_not_Φ : gf ∉ Φ := by
        intro hgfΦ
        have hy_u : y ∈ ufanVertices Φ := EdgeGraph.mem_ufanVertices.mpr ⟨gf, hgfΦ, hy_in_gf⟩
        have hinP_ne0 : inP ≠ 0 := fun h0 => (hinP0.mp h0) hy_u
        obtain ⟨_, fanP, hfanPΦ, hmapP, hy_fanP⟩ := hinP_pos (by omega)
        have hfanP_eq : fanP = gf := by
          by_contra hne
          exact Finset.disjoint_left.mp (hPhiI.disj fanP hfanPΦ gf hgfΦ hne) hy_fanP hy_in_gf
        subst hfanP_eq
        have hid_eq : inP - 1 = r - 1 := hinj (inP - 1) (r - 1) (.fan fanP) hmapP hmap_gf
        omega
      sep_step
      sep_step from (cCfg, uCfg, G, χ, U.image UComponent.fan, idMap) with _ hpres
      rw [hmap_gf]; dsimp only
      rw [erase_fan_image_filter_colorAt hsep hgfU hgf_col]
      have hΦ_eq : Φ.filter (fun g' => g'.colorAt y ≠ some cDmg) = Φ :=
        filter_colorAt_eq_self_of_not_mem hsep hΦU hgfU hgf_col hgf_not_Φ
      have hagree : ∀ j g', g' ∈ Φ →
          idMap j = some (.fan g') → Function.update idMap (r - 1) none j = some (.fan g') := by
        intro j g' hg' hj
        rw [Function.update_apply]
        split_ifs with hjeq
        · subst hjeq; rw [hmap_gf] at hj; cases hj; exact absurd hg' hgf_not_Φ
        · exact hj
      sep_apply phiDS_of_idMap_agree
        (idMap' := Function.update idMap (r - 1) none) (hagree := hagree)
      rw [← hΦ_eq]
      sep_run
  · -- `r = 0`: no component in `U` assigns `cDmg` at `y`
    have hr0 : (ds (keyPsi y cDmg)).elim 0 (· + 1) = 0 := by omega
    have hU_eq : U.filter (fun g => g.colorAt y ≠ some cDmg) = U :=
      Finset.filter_true_of_mem fun g hg => hr_zero hr0 (.fan g) (Finset.mem_image_of_mem _ hg)
    have hΦ_eq : Φ.filter (fun g => g.colorAt y ≠ some cDmg) = Φ :=
      Finset.filter_true_of_mem fun g hg => hr_zero hr0 (.fan g) (Finset.mem_image_of_mem _ (hΦU hg))
    rw [← hU_eq, ← hΦ_eq]
    sep_run

/-! ### `activateRemoveZ`: remove the unique `z`-fan (if any) from `Φ` ONLY -/

/-- Query `inPhi[z]`. If a u-fan in `Φ` contains `z`, remove it from `Φ` only, leaving `UCompDS`
untouched (`O(1)` deterministic, zero dictionary calls). -/
wram_def activateRemoveZ (fPhiLookup fReadComp fPhiRem : ℕ)
    (uH, phiH, inPhi, recBuf, z) {
  rZ := fPhiLookup(inPhi, z)
  if 0 < rZ {
    idZ := rZ - 1
    d := fReadComp(uH, idZ, recBuf)
    uZ := mem[recBuf + 1]
    vZ := mem[recBuf + 2]
    wZ := mem[recBuf + 3]
    d := fPhiRem(phiH, inPhi, idZ, uZ, vZ, wZ)
  }
  return 0
}

/-- Specification of `activateRemoveZ`. -/
def activateRemoveZSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan ℕ ℕ) × Finset (UFan ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      DictState × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, Φ, idMap, ds, rL) args =>
    ⨆ (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (z : ℕ),
      ⌜args = [uH, phiH, inPhi, recBuf, z] ∧ z < cCfg.n ∧ rL.length = 8 ∧ 1 < 2 ^ w ∧
        (∀ g ∈ Φ, g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n)⌝ *
      uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap Φ *
      Assn.list recBuf rL
  post := fun (cCfg, uCfg, G, χ, U, Φ, idMap, ds, _) args v =>
    ⨆ (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (z : ℕ) (rL' : List ℕ),
      let Φ' := Φ.filter (fun g => z ∉ g.vertices)
      ⌜args = [uH, phiH, inPhi, recBuf, z] ∧ v = 0 ∧ rL'.length = 8⌝ *
      uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap Φ' *
      Assn.list recBuf rL'

theorem activateRemoveZ_meetsPriv {w : ℕ} {p : Program}
    {f fPhiLookup fReadComp fPhiRem : ℕ}
    (hp : p.procs[f]? = some (activateRemoveZ fPhiLookup fReadComp fPhiRem))
    (hPhiLookup : MeetsPriv w p fPhiLookup ((phiLookupVertSpec w).withCost fun _ _ => 20))
    (hReadComp : MeetsPriv w p fReadComp ((uReadCompSpec w).withCost fun _ _ => 95))
    (hPhiRem : MeetsPriv w p fPhiRem ((phiRemoveSpec w).withCost fun _ _ => 150)) :
    MeetsPriv w p f ((activateRemoveZSpec w).withCost fun _ _ => 360) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hPhiLookup' := hPhiLookup isPriv
  have hReadComp' := hReadComp isPriv
  have hPhiRem' := hPhiRem isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, Φ, idMap, ds, rL⟩ with hz hrL hw1 hverts
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds
  have hI : UCompInv cCfg uCfg G (U.image UComponent.fan) idMap ds freshId freeTop compRecL freeL ownerL :=
    by assumption
  have hWu : UCompWordOk w cCfg uCfg := by assumption
  have hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := hI.id_inj
  sep_apply uCompDS_intro hI hWu
  sep_apply phiDS_eq w phiH inPhi cCfg.m cCfg.n idMap Φ
  have hPhiI : PhiInv cCfg.m cCfg.n idMap Φ phiIds inPhiL := by assumption
  have hm_lt_w : cCfg.m < 2 ^ w := by assumption
  sep_apply phiDS_intro hPhiI hm_lt_w
  sep_step from (phiH, cCfg.m, cCfg.n, idMap, Φ) with hr0 hr_pos
  sep_step
  · -- `0 < rZ`: unique `fanZ ∈ Φ` containing `z`
    obtain ⟨hid_lt, fanZ, hfanZΦ, hmapZ, hz_in⟩ := hr_pos hcond
    have hfv := hverts fanZ hfanZΦ
    iterate 3 sep_step
    sep_step from (cCfg, uCfg, G, χ, U.image UComponent.fan, idMap, ds, rL)
    have hrec1 : ∀ h, (compRecord (idMap (rZ - 1)))[1]'h = fanZ.center := fun _ => by
      simp only [hmapZ]; rfl
    have hrec2 : ∀ h, (compRecord (idMap (rZ - 1)))[2]'h = fanZ.leaf₁ := fun _ => by
      simp only [hmapZ]; rfl
    have hrec3 : ∀ h, (compRecord (idMap (rZ - 1)))[3]'h = fanZ.leaf₂ := fun _ => by
      simp only [hmapZ]; rfl
    sep_step; sep_step; simp only [hrec1] at huZ ⊢; subst huZ
    sep_step; sep_step; simp only [hrec2] at hvZ ⊢; subst hvZ
    sep_step; sep_step; simp only [hrec3] at hwZ ⊢; subst hwZ
    sep_step from (cCfg.m, cCfg.n, idMap, Φ, fanZ)
    rw [erase_eq_filter_not_mem_vertices hPhiI.disj hfanZΦ hz_in]
    sep_run
  · -- `rZ = 0`: `z ∉ ufanVertices Φ`
    have hz_not : z ∉ ufanVertices Φ := hr0.mp (by omega)
    have hΦ_eq : Φ.filter (fun g => z ∉ g.vertices) = Φ :=
      Finset.filter_true_of_mem fun g hg hzg => hz_not (EdgeGraph.mem_ufanVertices.mpr ⟨g, hg, hzg⟩)
    rw [← hΦ_eq]
    sep_run

/-! ### `activateStepProg`: one iteration of Algorithm 8 (`activateUFansStepK`) -/

/-- One iteration of Algorithm 8 (`Activate-U-Fans`, `color-ufans.tex:188-198`, with the
merge-blocking fix) on the primed u-fan `f ∈ Φ` stored at slot `id`. -/
wram_def activateStepProg
    (fReadComp fPhiRem fDel fAltEnd fFlipU fUColSet fDelDmg fRemZ : ℕ)
    (cH, uH, phiH, inPhi, recBuf, metaOut, id) {
  d := fReadComp(uH, id, recBuf)
  u := mem[recBuf + 1]
  v := mem[recBuf + 2]
  wv := mem[recBuf + 3]
  e1 := mem[recBuf + 4]
  e2 := mem[recBuf + 5]
  a := mem[recBuf + 6]
  b := mem[recBuf + 7]
  d := fPhiRem(phiH, inPhi, id, u, v, wv)
  d := fDel(cH, uH, id)
  z := fAltEnd(cH, u, a, b)
  chosen := v
  eChosen := e1
  if z == v {
    chosen := wv
    eChosen := e2
  }
  y := fFlipU(cH, uH, chosen, a, b, metaOut)
  d := fUColSet(cH, uH, eChosen, a)
  lenC := mem[metaOut + 1]
  cDmg := a
  if lenC % 2 == 1 {
    cDmg := b
  }
  d := fDelDmg(cH, uH, phiH, inPhi, recBuf, y, cDmg)
  d := fRemZ(uH, phiH, inPhi, recBuf, z)
  return 0
}

/-- Specification of `activateStepProg`: matches `EdgeGraph.activateUFansStepK` verbatim. -/
def activateStepProgSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UComponent ℕ ℕ)) × UFan ℕ ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, st, idMap, f, rL, mL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (metaOut : ℕ) (id : ℕ),
      ⌜args = [cH, uH, phiH, inPhi, recBuf, metaOut, id] ∧
        G.IsPartialColoring cCfg.κ st.coloring ∧
        G.IsSeparableUFans cCfg.κ st.coloring st.ufans ∧
        st.primed ⊆ st.ufans ∧ f ∈ st.primed ∧
        id < cCfg.m ∧ idMap id = some (.fan f) ∧
        rL.length = 8 ∧ mL.length = 6 ∧ 2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G st.coloring ds *
      uCompDS w uH cCfg uCfg G st.coloring (st.ufans.image UComponent.fan) idMap ds *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap st.primed *
      Assn.list recBuf rL *
      Assn.list metaOut mL
  post := fun (cCfg, uCfg, G, st, _, f, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (metaOut : ℕ) (id : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (rL' : List ℕ) (mL' : List ℕ),
      let r := G.activateUFansStepK cCfg.κ st f
      ⌜args = [cH, uH, phiH, inPhi, recBuf, metaOut, id] ∧ v = 0 ∧
        rL'.length = 8 ∧ mL'.length = 6 ∧ DictPreservesTagGe2 ds ds'⌝ *
      coloringDS w cH cCfg G r.1.coloring ds' *
      uCompDS w uH cCfg uCfg G r.1.coloring (r.1.ufans.image UComponent.fan) idMap' ds' *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap' r.1.primed *
      Assn.list recBuf rL' *
      Assn.list metaOut mL'

/-- Helper: extract endpoint-vertex `< n` bound for a maximal alternating path endpoint. -/
private theorem maxAltPathEnd_lt_n {G : EdgeGraph ℕ ℕ} {κ n a b x0 : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (ha : a ∈ Finset.Icc 1 κ) (hb : b ∈ Finset.Icc 1 κ)
    (hmiss : a ∈ G.miss κ χ x0 ∨ b ∈ G.miss κ χ x0)
    (hx0 : x0 < n) (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n) :
    G.maxAltPathEnd κ χ a b x0 < n := by
  have hP := G.maxAltPath_spec hχ ha hb hmiss
  by_cases hnil : G.maxAltPath κ χ a b x0 = []
  · have hEq := (hnil ▸ hP.1.1).eq_of_nil
    exact hEq ▸ hx0
  · obtain ⟨vs, hw, _, hlast, _⟩ := hP.1.1
    have hpos : 0 < (G.maxAltPath κ χ a b x0).length := List.length_pos_iff.mpr hnil
    have he := hw.2 ((G.maxAltPath κ χ a b x0).length - 1) (by omega)
    have hlast_eq : vs[(G.maxAltPath κ χ a b x0).length]'(by rw [hw.1]; omega) =
        G.maxAltPathEnd κ χ a b x0 := by
      have hne : vs ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      have hgl := List.getLast?_eq_some_getLast hne
      rw [hlast] at hgl
      have hge := Option.some.inj hgl
      rw [hge, List.getLast_eq_getElem]
      congr 1; rw [hw.1]; omega
    have hidx : vs[(G.maxAltPath κ χ a b x0).length - 1 + 1]'(by rw [hw.1]; omega) =
        G.maxAltPathEnd κ χ a b x0 := by
      convert hlast_eq using 2; omega
    have hy_in : G.maxAltPathEnd κ χ a b x0 ∈ G.ends ((G.maxAltPath κ χ a b x0)[(G.maxAltPath κ χ a b x0).length - 1]'(by omega)) := by
      rw [he.2, hidx]
      exact Sym2.mem_mk_right _ _
    exact hends _ he.1 _ hy_in

/-- Helper: `f.alpha` is missing at both endpoints of `eChosen` after flipping `P_chosen`. -/
private theorem activate_alpha_miss_after_flip {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ : ℕ → Option ℕ} {f : UFan ℕ ℕ}
    (hχ : G.IsPartialColoring κ χ) (hf : G.IsUFan κ χ f) :
    let z := G.maxAltPathEnd κ χ f.alpha f.beta f.center
    let useLeaf1 := z ≠ f.leaf₁
    let chosen := if useLeaf1 then f.leaf₁ else f.leaf₂
    let eChosen := if useLeaf1 then f.edge₁ else f.edge₂
    let Pchosen := G.maxAltPath κ χ f.alpha f.beta chosen
    let χ₁ := flipPath χ f.alpha f.beta Pchosen
    ∀ x ∈ G.ends eChosen, f.alpha ∈ G.miss κ χ₁ x := by
  intro z useLeaf1 chosen eChosen Pchosen χ₁ x hx
  have hα_Icc : f.alpha ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hact_eq : Function.update χ₁ eChosen (some f.alpha) = G.activateUFan κ χ f := by
    have h1 := activateUFansStepK_coloring_eq_activateUFan (st := ⟨χ, ∅, ∅⟩) hχ hf
    simpa [activateUFansStepK, z, useLeaf1, chosen, eChosen, Pchosen, χ₁] using h1
  have hext : G.ExtendsToEdge κ χ (Function.update χ₁ eChosen (some f.alpha)) eChosen := by
    rw [hact_eq]
    have hiff : z ≠ f.leaf₁ ↔ G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ ≠ f.center :=
      not_congr (maxAltPathEnd_eq_iff hχ hα_Icc hβ_Icc
        (Or.inl hf.2.2.2.2.2.2.2.2.2.2.1) (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1))
    rcases activateUFan_extends hχ hf with ⟨h1, hE⟩ | ⟨h1, hE⟩
    · have hz1 : z ≠ f.leaf₁ := hiff.mpr h1
      dsimp only [eChosen, useLeaf1]
      rw [ite_eq_left_iff.mpr fun h => absurd hz1 h]; exact hE
    · have hz1 : ¬ (z ≠ f.leaf₁) := fun h => hiff.mp h h1
      dsimp only [eChosen, useLeaf1]
      rw [ite_eq_right_iff.mpr fun h => absurd h hz1]; exact hE
  have heG : eChosen ∈ G.edges := by
    dsimp only [eChosen, useLeaf1]; split_ifs
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.1
  refine EdgeGraph.mem_miss.mpr ⟨Finset.mem_Icc.mp hα_Icc, fun e he hxe hc => ?_⟩
  by_cases hee : e = eChosen
  · subst hee
    have hnone : χ eChosen = none := by
      dsimp only [eChosen, useLeaf1]; split_ifs
      · exact hf.2.2.2.2.2.2.1
      · exact hf.2.2.2.2.2.2.2.2.2.1
    have : χ₁ eChosen = none := (flipPath_eq_none_iff _ _ _ _ _).mpr hnone
    rw [this] at hc; cases hc
  · have hχ' := hext.1
    have hc1 : Function.update χ₁ eChosen (some f.alpha) e = some f.alpha := by
      rw [Function.update_of_ne hee]; exact hc
    have hc2 : Function.update χ₁ eChosen (some f.alpha) eChosen = some f.alpha :=
      Function.update_self _ _ _
    exact hee (hχ'.eq_of_mem_ends_color he heG hxe hx hc1 hc2)

/-- Tail of `activateStepProg` after `cDmg` has been chosen (`fDelDmg`, `fRemZ`, `return 0`). -/
private def activateStepFinishStmt (fDelDmg fRemZ : ℕ) : Stmt :=
  .seq (.call 7 fDelDmg [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 18, .reg 20])
    (.seq (.call 7 fRemZ [.reg 1, .reg 2, .reg 3, .reg 4, .reg 15])
      (.ret (.const 0)))

/-- Tail of `activateStepProg` after `(chosen, eChosen)` has been chosen. -/
private def activateStepTailStmt (fFlipU fUColSet fDelDmg fRemZ : ℕ) : Stmt :=
  .seq (.call 18 fFlipU [.reg 0, .reg 1, .reg 16, .reg 13, .reg 14, .reg 5])
    (.seq (.call 7 fUColSet [.reg 0, .reg 1, .reg 17, .reg 13])
      (.seq (.assign 19 (.load (.bin .add (.reg 5) (.const 1))))
        (.seq (.assign 20 (.reg 13))
          (.seq (.cond (.bin .eq (.bin .mod (.reg 19) (.const 2)) (.const 1))
              (.assign 20 (.reg 14)) .nop)
            (activateStepFinishStmt fDelDmg fRemZ)))))

private theorem activateStep_finish_ose {w : ℕ} {dp : RDictProcs} {p : Program}
    {fDelDmg fRemZ cDel : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hDelDmg : OMeets (rdictOracle w dp isPriv) w p fDelDmg
      ((activateDeleteDamagedSpec w).withCost fun _ _ => cDel + 450))
    (hRemZ : OMeets (rdictOracle w dp isPriv) w p fRemZ
      (((activateRemoveZSpec w).withCost fun _ _ => 360).toOSpec DictState))
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {st : PrimeState ℕ ℕ}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {fan : UFan ℕ ℕ} {rL : List ℕ}
    {cH uH phiH inPhi recBuf metaOut id d0 d1 d2 d3 d4 d5 d6 d7 m0 m1 z chosen eChosen y lenP cDmg : ℕ}
    {mTail : List ℕ} {ds ds_cur : DictState} {cr : ℤ}
    (hU_sub : st.primed.erase fan ⊆ st.ufans.erase fan)
    (hU_eq : (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some cDmg) =
      (G.activateUFansStepK cCfg.κ st fan).1.ufans)
    (hΦ_eq : ((st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg)).filter
      (fun g => z ∉ g.vertices) = (G.activateUFansStepK cCfg.κ st fan).1.primed)
    (hvc : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg),
      g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n)
    (hy_lt : y < cCfg.n) (hz_lt : z < cCfg.n) (hcDmg1 : 1 ≤ cDmg) (hcDmg2 : cDmg ≤ cCfg.κ)
    (hmTail_len : mTail.length = 4) (hw2 : 2 < 2 ^ w)
    (hpres : DictPreservesTagGe2 ds ds_cur)
    (hcr : (cDel + 900 : ℤ) ≤ cr) :
    OSE (rdictOracle w dp isPriv) w p names
      [cH, uH, phiH, inPhi, recBuf, metaOut, id, d0, d1, d2, d3, d4, d5, d6, d7, z, chosen, eChosen,
        y, lenP, cDmg]
      ds_cur cr
      [Assn.list (metaOut + 1 + 1) mTail,
       Assn.list recBuf (compRecord (some (.fan fan))),
       phiDS w phiH inPhi cCfg.m cCfg.n (Function.update idMap id none) (st.primed.erase fan),
       metaOut ↦ y, metaOut + 1 ↦ lenP,
       coloringDS w cH cCfg G (G.activateUFansStepK cCfg.κ st fan).1.coloring ds_cur,
       uCompDS w uH cCfg uCfg G (G.activateUFansStepK cCfg.κ st fan).1.coloring
         ((st.ufans.erase fan).image UComponent.fan) (Function.update idMap id none) ds_cur]
      (activateStepFinishStmt fDelDmg fRemZ)
      (fun o _ ds' => (activateStepProgSpec w).post
        (cCfg, uCfg, G, st, idMap, fan, rL, m0 :: m1 :: mTail)
        [cH, uH, phiH, inPhi, recBuf, metaOut, id] ds o.value ds') := by
  unfold activateStepFinishStmt
  have hrec_len : (compRecord (some (.fan fan))).length = 8 := rfl
  sep_step from (cCfg, uCfg, G, (G.activateUFansStepK cCfg.κ st fan).1.coloring,
    st.ufans.erase fan, st.primed.erase fan, Function.update idMap id none,
    compRecord (some (.fan fan))) with _ hpres_del
  sep_step from (cCfg, uCfg, G, (G.activateUFansStepK cCfg.κ st fan).1.coloring,
    (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some cDmg),
    (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg), idMap', ds_1, rL') with _
  rw [hU_eq, hΦ_eq]
  have hmL_repack : (metaOut ↦ y) * (metaOut + 1 ↦ lenP) *
      Assn.list (metaOut + 1 + 1) mTail = Assn.list metaOut (y :: lenP :: mTail) := by
    simp [Assn.list, mul_assoc]
  sep_apply (show (metaOut ↦ y) * (metaOut + 1 ↦ lenP) *
      Assn.list (metaOut + 1 + 1) mTail ≤ Assn.list metaOut (y :: lenP :: mTail) * Assn.gc from
    hmL_repack ▸ Assn.le_mul_gc _)
  sep_run
  exact hpres.trans (DictPreservesTagGe2.of_nonPsi hpres_del)

private theorem activateStep_tail_ose {w : ℕ} {dp : RDictProcs} {p : Program}
    {fFlipU fUColSet fDelDmg fRemZ cDel : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hUColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hDelDmg : OMeets (rdictOracle w dp isPriv) w p fDelDmg
      ((activateDeleteDamagedSpec w).withCost fun _ _ => cDel + 450))
    (hRemZ : OMeets (rdictOracle w dp isPriv) w p fRemZ
      (((activateRemoveZSpec w).withCost fun _ _ => 360).toOSpec DictState))
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {st : PrimeState ℕ ℕ}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {fan : UFan ℕ ℕ} {rL : List ℕ}
    {cH uH phiH inPhi recBuf metaOut id d0 d1 d2 d3 d4 d5 m0 m1 : ℕ}
    {mTail : List ℕ} {ds ds_cur : DictState} {cr : ℤ}
    (hχ : G.IsPartialColoring cCfg.κ st.coloring)
    (hU : G.IsSeparableUFans cCfg.κ st.coloring st.ufans)
    (hΦU : st.primed ⊆ st.ufans) (hfanU : fan ∈ st.ufans)
    (hα1 : 1 ≤ fan.alpha) (hα2 : fan.alpha ≤ cCfg.κ)
    (hβ1 : 1 ≤ fan.beta) (hβ2 : fan.beta ≤ cCfg.κ) (hαβ : fan.alpha ≠ fan.beta)
    (hsep : IsStructurallySeparable G cCfg.κ (st.ufans.image UComponent.fan))
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n)
    (hz_lt : G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center < cCfg.n)
    (hch_lt : (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
        then fan.leaf₁ else fan.leaf₂) < cCfg.n)
    (hmiss_ch : fan.alpha ∈ G.miss cCfg.κ st.coloring
        (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂) ∨
      fan.beta ∈ G.miss cCfg.κ st.coloring
        (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂))
    (hech_G : (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
        then fan.edge₁ else fan.edge₂) ∈ G.edges)
    (hy_lt : G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta
        (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂) < cCfg.n)
    (hα_miss_ch : ∀ x ∈ G.ends
        (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.edge₁ else fan.edge₂),
      fan.alpha ∈ G.miss cCfg.κ
        (flipPath st.coloring fan.alpha fan.beta
          (G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta
            (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
              then fan.leaf₁ else fan.leaf₂))) x)
    (hmTail_len : mTail.length = 4) (hw2 : 2 < 2 ^ w)
    (hpres : DictPreservesTagGe2 ds ds_cur)
    (hcr : (5200 * (G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta
        (if G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂)).length + cDel + 6200 : ℤ) ≤ cr) :
    let z := G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center
    let chosen := if z ≠ fan.leaf₁ then fan.leaf₁ else fan.leaf₂
    let eChosen := if z ≠ fan.leaf₁ then fan.edge₁ else fan.edge₂
    OSE (rdictOracle w dp isPriv) w p names
      [cH, uH, phiH, inPhi, recBuf, metaOut, id, d0, d1, d2, d3, d4, d5, fan.alpha, fan.beta,
        z, chosen, eChosen, 0, 0, 0]
      ds_cur cr
      [Assn.list metaOut (m0 :: m1 :: mTail),
       Assn.list recBuf (compRecord (some (.fan fan))),
       phiDS w phiH inPhi cCfg.m cCfg.n (Function.update idMap id none) (st.primed.erase fan),
       uCompDS w uH cCfg uCfg G st.coloring ((st.ufans.erase fan).image UComponent.fan)
         (Function.update idMap id none) ds_cur,
       coloringDS w cH cCfg G st.coloring ds_cur]
      (activateStepTailStmt fFlipU fUColSet fDelDmg fRemZ)
      (fun o _ ds' => (activateStepProgSpec w).post
        (cCfg, uCfg, G, st, idMap, fan, rL, m0 :: m1 :: mTail)
        [cH, uH, phiH, inPhi, recBuf, metaOut, id] ds o.value ds') := by
  intro z chosen eChosen
  unfold activateStepTailStmt
  set Pchosen := G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta chosen
  set y := G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta chosen
  set χ₁ := flipPath st.coloring fan.alpha fan.beta Pchosen
  set χ' := Function.update χ₁ eChosen (some fan.alpha)
  have hα_miss_ch' : ∀ x ∈ G.ends eChosen, fan.alpha ∈ G.miss cCfg.κ χ₁ x := hα_miss_ch
  have hU'_eq : (st.ufans.erase fan).filter
      (fun g => g.colorAt y ≠ some (removedColorAtEnd fan.alpha fan.beta Pchosen.length)) =
      (G.activateUFansStepK cCfg.κ st fan).1.ufans := by
    ext g
    simp only [activateUFansStepK, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hgne, hgU⟩, hcol⟩
      exact ⟨hgU, (activateUFansStepK_clean_iff hχ hU hfanU hgU).mpr ⟨hgne, hcol⟩⟩
    · rintro ⟨hgU, hne, hval⟩
      have h := (activateUFansStepK_clean_iff hχ hU hfanU hgU).mp ⟨hne, hval⟩
      exact ⟨⟨h.1, hgU⟩, h.2⟩
  have hΦ'_eq : ((st.primed.erase fan).filter
      (fun g => g.colorAt y ≠ some (removedColorAtEnd fan.alpha fan.beta Pchosen.length))).filter
      (fun g => z ∉ g.vertices) =
      (G.activateUFansStepK cCfg.κ st fan).1.primed := by
    ext g
    simp only [activateUFansStepK, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨hgne, hgΦ⟩, hcol⟩, hnz⟩
      have h := (activateUFansStepK_clean_iff hχ hU hfanU (hΦU hgΦ)).mpr ⟨hgne, hcol⟩
      exact ⟨hgΦ, h.1, h.2, hnz⟩
    · rintro ⟨hgΦ, hne, hval, hnz⟩
      have h := (activateUFansStepK_clean_iff hχ hU hfanU (hΦU hgΦ)).mp ⟨hne, hval⟩
      exact ⟨⟨⟨h.1, hgΦ⟩, h.2⟩, hnz⟩
  have hverts_clean : ∀ g ∈ (st.primed.erase fan).filter
      (fun g => g.colorAt y ≠ some (removedColorAtEnd fan.alpha fan.beta Pchosen.length)),
      g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n := by
    intro g hg
    exact fan_verts_lt_of_struct_sep hsep hends
      (hΦU (Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1))
  simp only [Assn.list]
  sep_step from (cCfg, uCfg, G, st.coloring, (st.ufans.erase fan).image UComponent.fan,
    Function.update idMap id none, chosen, fan.alpha, fan.beta, m0, m1) with hpres_flip
  subst x
  sep_step from (cCfg, uCfg, G, χ₁, (st.ufans.erase fan).image UComponent.fan,
    Function.update idMap id none) with hpres_col
  have hpres_cur : DictPreservesTagGe2 ds ds_2 :=
    (hpres.trans (DictPreservesTagGe2.of_nonPhi hpres_flip)).trans
      (DictPreservesTagGe2.of_nonPhi hpres_col)
  have hupd_eq : Function.update χ₁ eChosen (if fan.alpha = 0 then none else some fan.alpha) = χ' := by
    rw [ite_eq_right_iff.mpr fun h => by omega]
  rw [hupd_eq]
  sep_step
  subst x_1
  sep_step
  sep_step
  · -- `Pchosen.length % 2 = 1`: `cDmg = fan.beta`
    sep_step
    have hrem_eq : fan.beta = removedColorAtEnd fan.alpha fan.beta Pchosen.length := by
      dsimp only [Pchosen, removedColorAtEnd] at *; split_ifs at * <;> omega
    have hU_b : (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some fan.beta) =
        (G.activateUFansStepK cCfg.κ st fan).1.ufans := by rw [hrem_eq]; exact hU'_eq
    have hΦ_b : ((st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.beta)).filter
        (fun g => z ∉ g.vertices) = (G.activateUFansStepK cCfg.κ st fan).1.primed := by
      rw [← hrem_eq] at hΦ'_eq; exact hΦ'_eq
    have hvc_b : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.beta),
        g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n := by
      rw [hrem_eq]; exact hverts_clean
    refine activateStep_finish_ose isPriv hDelDmg hRemZ (m0 := m0) (m1 := m1) (ds := ds)
      (hU_sub := Finset.erase_subset_erase fan hΦU) (hU_eq := hU_b) (hΦ_eq := hΦ_b)
      (hvc := hvc_b) hy_lt hz_lt hβ1 hβ2 hmTail_len hw2 hpres_cur ?_
    dsimp only [Pchosen] at hcr; omega
  · -- `Pchosen.length % 2 ≠ 1`: `cDmg = fan.alpha`
    sep_step
    have hrem_eq : fan.alpha = removedColorAtEnd fan.alpha fan.beta Pchosen.length := by
      dsimp only [Pchosen, removedColorAtEnd] at *; split_ifs at * <;> omega
    have hU_a : (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some fan.alpha) =
        (G.activateUFansStepK cCfg.κ st fan).1.ufans := by rw [hrem_eq]; exact hU'_eq
    have hΦ_a : ((st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.alpha)).filter
        (fun g => z ∉ g.vertices) = (G.activateUFansStepK cCfg.κ st fan).1.primed := by
      rw [← hrem_eq] at hΦ'_eq; exact hΦ'_eq
    have hvc_a : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.alpha),
        g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n := by
      rw [hrem_eq]; exact hverts_clean
    refine activateStep_finish_ose isPriv hDelDmg hRemZ (m0 := m0) (m1 := m1) (ds := ds)
      (hU_sub := Finset.erase_subset_erase fan hΦU) (hU_eq := hU_a) (hΦ_eq := hΦ_a)
      (hvc := hvc_a) hy_lt hz_lt hα1 hα2 hmTail_len hw2 hpres_cur ?_
    dsimp only [Pchosen] at hcr; omega

private theorem activate_cost_arith (cDel a b : ℕ) :
    (135 * a + 140) + (5200 * b + 2750) + (2 * cDel + 3800) ≤
      (2600 + cDel) * (a + 2 * b + 14) := by
  have h1 : 135 * a ≤ (2600 + cDel) * a := Nat.mul_le_mul_right a (by omega)
  have h2 : 5200 * b ≤ (2600 + cDel) * (2 * b) := by
    rw [show 5200 * b = 2600 * (2 * b) by ring]
    exact Nat.mul_le_mul_right (2 * b) (by omega)
  have h3 : 140 + 2750 + (2 * cDel + 3800) ≤ (2600 + cDel) * 14 := by omega
  calc (135 * a + 140) + (5200 * b + 2750) + (2 * cDel + 3800)
      = 135 * a + 5200 * b + (140 + 2750 + (2 * cDel + 3800)) := by ring
    _ ≤ (2600 + cDel) * a + (2600 + cDel) * (2 * b) + (2600 + cDel) * 14 :=
        Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = (2600 + cDel) * (a + 2 * b + 14) := by ring

theorem activateStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadComp fPhiRem fDel fAltEnd fFlipU fUColSet fDelDmg fRemZ cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (activateStepProg fReadComp fPhiRem fDel fAltEnd fFlipU fUColSet fDelDmg fRemZ))
    (isPriv : ℕ → Bool)
    (hReadComp : OMeets (rdictOracle w dp isPriv) w p fReadComp
      (((uReadCompSpec w).withCost fun _ _ => 95).toOSpec DictState))
    (hPhiRem : OMeets (rdictOracle w dp isPriv) w p fPhiRem
      (((phiRemoveSpec w).withCost fun _ _ => 150).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDel
      ((uDeleteByIdSpec w).withCost fun _ _ => cDel))
    (hAltEnd : OMeets (rdictOracle w dp isPriv) w p fAltEnd
      ((altPathEndSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b) := x
        135 * (G.maxAltPath cfg.κ χ a b x0).length + 140))
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hUColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hDelDmg : OMeets (rdictOracle w dp isPriv) w p fDelDmg
      ((activateDeleteDamagedSpec w).withCost fun _ _ => cDel + 450))
    (hRemZ : OMeets (rdictOracle w dp isPriv) w p fRemZ
      (((activateRemoveZSpec w).withCost fun _ _ => 360).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activateStepProgSpec w).withCost fun x _ =>
        let (cCfg, _, G, st, _, fan, _, _) := x
        (2600 + cDel) * (G.activateUFansStepK cCfg.κ st fan).2.2) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, st, idMap, fan, rL, mL⟩ with hχ hU hΦU hfanΦ hid hmap hrL hmL hw2
  sep_words
  have hfanU : fan ∈ st.ufans := hΦU hfanΦ
  have hfan_valid : G.IsUFan cCfg.κ st.coloring fan := hU.isUFan hfanU
  have hα_Icc : fan.alpha ∈ Finset.Icc 1 cCfg.κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hfan_valid.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : fan.beta ∈ Finset.Icc 1 cCfg.κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hfan_valid.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hα1 : 1 ≤ fan.alpha := (Finset.mem_Icc.mp hα_Icc).1
  have hα2 : fan.alpha ≤ cCfg.κ := (Finset.mem_Icc.mp hα_Icc).2
  have hβ1 : 1 ≤ fan.beta := (Finset.mem_Icc.mp hβ_Icc).1
  have hβ2 : fan.beta ≤ cCfg.κ := (Finset.mem_Icc.mp hβ_Icc).2
  have hαβ : fan.alpha ≠ fan.beta := hfan_valid.2.2.2.1
  sep_apply coloringDS_extract_ends_lt
  have hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n := by assumption
  sep_apply uCompDS_eq w uH cCfg uCfg G st.coloring (st.ufans.image UComponent.fan) idMap ds
  have hI : UCompInv cCfg uCfg G (st.ufans.image UComponent.fan) idMap ds freshId freeTop compRecL freeL ownerL :=
    by assumption
  have hWu : UCompWordOk w cCfg uCfg := by assumption
  have hsep : IsStructurallySeparable G cCfg.κ (st.ufans.image UComponent.fan) := hI.struct_sep
  have hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := hI.id_inj
  sep_apply uCompDS_intro hI hWu
  have hfv := fan_verts_lt_of_struct_sep hsep hends hfanU
  have hmiss_u : fan.alpha ∈ G.miss cCfg.κ st.coloring fan.center ∨
      fan.beta ∈ G.miss cCfg.κ st.coloring fan.center :=
    Or.inl hfan_valid.2.2.2.2.2.2.2.2.2.2.1
  have hΦU_er : st.primed.erase fan ⊆ st.ufans.erase fan := Finset.erase_subset_erase fan hΦU
  -- Read `fan` record into `recBuf` and unpack fields
  sep_step from (cCfg, uCfg, G, st.coloring, st.ufans.image UComponent.fan, idMap, ds, rL)
  have hrec1 : ∀ h, (compRecord (idMap id))[1]'h = fan.center := fun _ => by simp only [hmap]; rfl
  have hrec2 : ∀ h, (compRecord (idMap id))[2]'h = fan.leaf₁ := fun _ => by simp only [hmap]; rfl
  have hrec3 : ∀ h, (compRecord (idMap id))[3]'h = fan.leaf₂ := fun _ => by simp only [hmap]; rfl
  have hrec4 : ∀ h, (compRecord (idMap id))[4]'h = fan.edge₁ := fun _ => by simp only [hmap]; rfl
  have hrec5 : ∀ h, (compRecord (idMap id))[5]'h = fan.edge₂ := fun _ => by simp only [hmap]; rfl
  have hrec6 : ∀ h, (compRecord (idMap id))[6]'h = fan.alpha := fun _ => by simp only [hmap]; rfl
  have hrec7 : ∀ h, (compRecord (idMap id))[7]'h = fan.beta := fun _ => by simp only [hmap]; rfl
  sep_step; simp only [hrec1] at hu ⊢; subst hu
  sep_step; simp only [hrec2] at hv ⊢; subst hv
  sep_step; simp only [hrec3] at hwv ⊢; subst hwv
  sep_step; simp only [hrec4] at he1 ⊢; subst he1
  sep_step; simp only [hrec5] at he2 ⊢; subst he2
  sep_step; simp only [hrec6] at ha ⊢; subst ha
  sep_step; simp only [hrec7] at hb ⊢; subst hb
  -- Remove `fan` from `Φ` and delete `fan` from `U`
  sep_step from (cCfg.m, cCfg.n, idMap, st.primed, fan)
  sep_step from (cCfg, uCfg, G, st.coloring, st.ufans.image UComponent.fan, idMap) with _ hpres1
  rw [hmap]; dsimp only
  have hU_erase : (st.ufans.image UComponent.fan).erase (.fan fan) =
      (st.ufans.erase fan).image UComponent.fan := by
    rw [Finset.image_erase (fun _ _ h => UComponent.fan.inj h)]
  rw [hU_erase]
  have hagree1 : ∀ j g, g ∈ st.primed.erase fan →
      idMap j = some (.fan g) → Function.update idMap id none j = some (.fan g) := by
    intro j g hg hj
    rw [Function.update_apply]
    split_ifs with hjeq
    · subst hjeq; rw [hmap] at hj; cases hj; exact absurd rfl (Finset.mem_erase.mp hg).1
    · exact hj
  sep_apply phiDS_of_idMap_agree (idMap' := Function.update idMap id none) (hagree := hagree1)
  -- Traverse `P_u` via `altPathEnd`
  sep_step from (cCfg, G, st.coloring, fan.center, fan.alpha, fan.beta)
  subst hz
  set z := G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta fan.center
  have hz_lt : z < cCfg.n := maxAltPathEnd_lt_n hχ hα_Icc hβ_Icc
    (Or.inl hfan_valid.2.2.2.2.2.2.2.2.2.2.1) hfv.1 hends
  have hPu_len_def : (G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta fan.center).length =
      (G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta fan.center).length := rfl
  -- Choose `(chosen, eChosen)` depending on `z == v`
  set chosen := if z ≠ fan.leaf₁ then fan.leaf₁ else fan.leaf₂
  set eChosen := if z ≠ fan.leaf₁ then fan.edge₁ else fan.edge₂
  set Pchosen := G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta chosen
  set y := G.maxAltPathEnd cCfg.κ st.coloring fan.alpha fan.beta chosen
  set χ₁ := flipPath st.coloring fan.alpha fan.beta Pchosen
  set χ' := Function.update χ₁ eChosen (some fan.alpha)
  have hch_lt : chosen < cCfg.n := by
    dsimp only [chosen]; split_ifs
    · exact hfv.2.1
    · exact hfv.2.2
  have hβ_ch : fan.beta ∈ G.miss cCfg.κ st.coloring chosen := by
    dsimp only [chosen]; split_ifs
    · exact hfan_valid.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hfan_valid.2.2.2.2.2.2.2.2.2.2.2.2
  have hmiss_ch : fan.alpha ∈ G.miss cCfg.κ st.coloring chosen ∨
      fan.beta ∈ G.miss cCfg.κ st.coloring chosen := Or.inr hβ_ch
  have hech_G : eChosen ∈ G.edges := by
    dsimp only [eChosen]; split_ifs
    · exact hfan_valid.2.2.2.2.1
    · exact hfan_valid.2.2.2.2.2.2.2.1
  have hy_lt : y < cCfg.n := maxAltPathEnd_lt_n hχ hα_Icc hβ_Icc (Or.inr hβ_ch) hch_lt hends
  have hα_miss_ch : ∀ x ∈ G.ends eChosen, fan.alpha ∈ G.miss cCfg.κ χ₁ x :=
    activate_alpha_miss_after_flip hχ hfan_valid
  have hstep_cost_le :
      (135 * (G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta fan.center).length + 140) +
      (5200 * Pchosen.length + 2750) + (2 * cDel + 3800) ≤
      (2600 + cDel) * (G.activateUFansStepK cCfg.κ st fan).2.2 := by
    have hdef : (G.activateUFansStepK cCfg.κ st fan).2.2 =
        (G.maxAltPath cCfg.κ st.coloring fan.alpha fan.beta fan.center).length +
        2 * Pchosen.length + 14 := rfl
    rw [hdef]
    exact activate_cost_arith cDel _ _
  -- Split `mL = m0 :: m1 :: mTail` for `altPathFlipU`
  rcases mL with _ | ⟨m0, _ | ⟨m1, mTail⟩⟩
  · simp at hmL
  · simp at hmL
  · simp only [List.length_cons] at hmL
    have hmTail_len : mTail.length = 4 := by omega
    -- Execute `chosen := v; eChosen := e1; if z == v { chosen := wv; eChosen := e2 }`
    sep_step
    sep_step
    sep_step
    · -- Branch `z = fan.leaf₁`: `chosen = fan.leaf₂`, `eChosen = fan.edge₂`
      have hch_eq : fan.leaf₂ = chosen := by
        dsimp only [chosen]; rw [ite_eq_right_iff.mpr fun h => absurd (by omega) h]
      have hech_eq : fan.edge₂ = eChosen := by
        dsimp only [eChosen]; rw [ite_eq_right_iff.mpr fun h => absurd (by omega) h]
      sep_step; sep_step; sep_step
      rw [hch_eq, hech_eq]
      refine activateStep_tail_ose isPriv hFlipU hUColSet hDelDmg hRemZ (rL := rL) (ds := ds)
        hχ hU hΦU hfanU hα1 hα2 hβ1 hβ2 hαβ hsep hends hz_lt hch_lt hmiss_ch hech_G hy_lt
        hα_miss_ch hmTail_len hw2 (DictPreservesTagGe2.of_nonPsi hpres1) ?_
      dsimp only [Pchosen, chosen, z] at hstep_cost_le; omega
    · -- Branch `z ≠ fan.leaf₁`: `chosen = fan.leaf₁`, `eChosen = fan.edge₁`
      have hch_eq : fan.leaf₁ = chosen := by
        dsimp only [chosen]; rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
      have hech_eq : fan.edge₁ = eChosen := by
        dsimp only [eChosen]; rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
      sep_step
      rw [hch_eq, hech_eq]
      refine activateStep_tail_ose isPriv hFlipU hUColSet hDelDmg hRemZ (rL := rL) (ds := ds)
        hχ hU hΦU hfanU hα1 hα2 hβ1 hβ2 hαβ hsep hends hz_lt hch_lt hmiss_ch hech_G hy_lt
        hα_miss_ch hmTail_len hw2 (DictPreservesTagGe2.of_nonPsi hpres1) ?_
      dsimp only [Pchosen, chosen, z] at hstep_cost_le; omega

/-! ### `activateUFansProg`: full Algorithm 8 (`Activate-U-Fans`) -/

/-- **Algorithm 8 (`Activate-U-Fans(U, Φ)`, `color-ufans.tex:185-202`, Appendix A Lemma A.8)**
as a WordRAM procedure. Repeatedly picks a primed u-fan `id := phiGetFirst(phiH)` and runs
`activateStepProg` until `Φ = ∅`.

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-223`) as written fails the `O(m / Δ)`
bound of Lemma 8.10 due to path merging when coloring `(u, chosen) ← α'`. The procedure
`activateUFansProg` implements the merge-blocking repair (traversing `P_u` to its far endpoint `z`
and removing any `z`-fan from `Φ` only), restoring `O(m / Δ)` runtime (Lemma 8.10) while weakening
Lemma 8.9 from `μ / 2` to `⌈μ / 3⌉`. See `corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9
and 8.10". -/
wram_def activateUFansProg (fPhiSize fPhiFirst fActStep : ℕ) (cH, uH, sH) {
  phiH := mem[sH]
  inPhi := mem[sH + 1]
  recBuf := mem[sH + 5]
  metaOut := mem[sH + 6]
  sz := fPhiSize(phiH)
  while 0 < sz {
    id := fPhiFirst(phiH)
    d := fActStep(cH, uH, phiH, inPhi, recBuf, metaOut, id)
    sz := fPhiSize(phiH)
  }
  return 0
}

/-- Specification of `activateUFansProg`: bundles Lemma 8.9 (`|Φ₀| ≤ 3 * |C|`, `ExtendsTo`),
Claim 8.11 (`|U₀| - 2 * |Φ₀| ≤ |U'| ≤ |U₀|`), and `Φ' = ∅`. -/
def activateUFansSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × Sec8Cfg × EdgeGraph ℕ ℕ ×
      PrimeState ℕ ℕ × (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, sCfg, G, st₀, idMap₀, α, β) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ),
      ⌜args = [cH, uH, sH] ∧
        G.IsPartialColoring cCfg.κ st₀.coloring ∧
        G.IsSeparableUFans cCfg.κ st₀.coloring st₀.ufans ∧
        IsPrimedDisjoint α β st₀.ufans st₀.primed ∧
        2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G st₀.coloring ds *
      uCompDS w uH cCfg uCfg G st₀.coloring (st₀.ufans.image UComponent.fan) idMap₀ ds *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap₀ st₀.primed
  post := fun (cCfg, uCfg, sCfg, G, st₀, _, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (χ' : ℕ → Option ℕ) (U' : Finset (UFan ℕ ℕ))
      (C : Finset ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, sH] ∧ v = 0 ∧
        G.ExtendsTo cCfg.κ st₀.coloring χ' C ∧
        C ⊆ G.uncolored st₀.coloring ∧
        st₀.primed.card ≤ 3 * C.card ∧
        st₀.ufans.card - 2 * st₀.primed.card ≤ U'.card ∧
        U'.card + C.card ≤ st₀.ufans.card ∧
        G.IsSeparableUFans cCfg.κ χ' U' ∧
        DictPreservesTagGe2 ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' (U'.image UComponent.fan) idMap' ds' *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap' ∅

/-- Helper: any dead `{α, β}`-edge set has cardinality at most `m_α + m_β`. -/
private theorem deadABEdges_card_le {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {α β : ℕ}
    {Φ : Finset (UFan ℕ ℕ)} {D : Finset ℕ} (hD : G.IsDeadABEdges χ α β Φ D) :
    D.card ≤ G.colorCount χ α + G.colorCount χ β := by
  have hsub : D ⊆ G.colorClass χ α ∪ G.colorClass χ β := by
    intro e he
    have hab := hD.1 e he
    rw [Finset.mem_union, EdgeGraph.mem_colorClass, EdgeGraph.mem_colorClass]
    rcases hab.2 with ha | hb
    · exact Or.inl ⟨hab.1, ha⟩
    · exact Or.inr ⟨hab.1, hb⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Ghost atom carrying the `(U, C, D)` tuple inside `sep_while` so `sep_step` instantiates
`(U', C', D')` directly by structural atom matching before checking `uCompDS`. -/
private def actGhost (_U : Finset (UFan ℕ ℕ)) (_C _D : Finset ℕ) : Assn := 1

private instance {U : Finset (UFan ℕ ℕ)} {C D : Finset ℕ} : Affine (actGhost U C D) :=
  ⟨fun _ _ ⟨_, hc⟩ => by omega⟩

private theorem actGhost_attach (A : Assn) (U : Finset (UFan ℕ ℕ)) (C D : Finset ℕ) :
    A ≤ A * actGhost U C D * Assn.gc := by
  unfold actGhost; rw [mul_one]; exact Assn.le_mul_gc _

private theorem actGhost_update (U : Finset (UFan ℕ ℕ)) (C D : Finset ℕ)
    (U' : Finset (UFan ℕ ℕ)) (C' D' : Finset ℕ) :
    actGhost U C D ≤ actGhost U' C' D' * Assn.gc := by
  unfold actGhost; exact Assn.le_mul_gc _

/-- Loop invariant for `activateUFansProg` tracking Lemma 8.9, Claim 8.11, and Lemma 8.10's
dead `{α, β}`-edge potential `D`. -/
private structure ActLoopInv (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (st₀ : PrimeState ℕ ℕ)
    (α β mAB₀ : ℕ) (st : PrimeState ℕ ℕ) (C D : Finset ℕ) (rL mL : List ℕ)
    (ds₀ dsCur : DictState) : Prop where
  ext : G.ExtendsTo cCfg.κ st₀.coloring st.coloring C
  C_sub : C ⊆ G.uncolored st₀.coloring
  U_sep : G.IsSeparableUFans cCfg.κ st.coloring st.ufans
  Φ_disj : IsPrimedDisjoint α β st.ufans st.primed
  D_dead : G.IsDeadABEdges st.coloring α β st.primed D
  Φ_lo : st₀.primed.card ≤ st.primed.card + 3 * C.card
  C_Φ_le : C.card + st.primed.card ≤ st₀.primed.card
  U_lo : st₀.ufans.card - 2 * C.card ≤ st.ufans.card
  U_hi : st.ufans.card + C.card ≤ st₀.ufans.card
  mAB_eq : G.colorCount st.coloring α + G.colorCount st.coloring β = mAB₀ + C.card
  rL_len : rL.length = 8
  mL_len : mL.length = 6
  pres : DictPreservesTagGe2 ds₀ dsCur

/-- **Deterministic verification of `activateUFansProg` (Lemmas 8.9, 8.10, and Claim 8.11)**
under `rdictOracle w dp isPriv` for every `isPriv`, with exact cost
`(2600 + cDel) * (2 * (m_α + m_β) + 15 * |Φ₀|) + 120`.

Departure from the paper: Algorithm 8 (`color-ufans.tex:185-223`) as written fails the `O(m / Δ)`
bound of Lemma 8.10 due to path merging when coloring `(u, chosen) ← α'`. Under the merge-blocking
repair implemented by `activateUFansProg`, this theorem establishes the `O(m_α + m_β + |Φ₀|)`
runtime of Lemma 8.10 and Claim 8.11 while proving `⌈|Φ₀| / 3⌉` (`st₀.primed.card ≤ 3 * C.card`)
in place of `|Φ₀| / 2` in Lemma 8.9. See `corrections/paper.md`, "`Activate-U-Fans`, Lemmas 8.9
and 8.10". -/
theorem activateUFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPhiSize fPhiFirst fActStep cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateUFansProg fPhiSize fPhiFirst fActStep))
    (isPriv : ℕ → Bool)
    (hPhiSize : OMeets (rdictOracle w dp isPriv) w p fPhiSize
      (((phiSizeSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hPhiFirst : OMeets (rdictOracle w dp isPriv) w p fPhiFirst
      (((phiGetFirstSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hActStep : OMeets (rdictOracle w dp isPriv) w p fActStep
      ((activateStepProgSpec w).withCost fun x _ =>
        let (cCfg, _, G, st, _, fan, _, _) := x
        (2600 + cDel) * (G.activateUFansStepK cCfg.κ st fan).2.2)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + cDel) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, sCfg, G, st₀, idMap₀, α, β⟩ with hχ₀ hU₀ hΦ₀ hw2
  sep_words
  sep_apply sec8Scratch_eq w sH sCfg cCfg.m cCfg.n idMap₀ st₀.primed
  have hbU : bU.length = cCfg.m := by assumption
  have hbV : bV.length = cCfg.m := by assumption
  have hbW : bW.length = cCfg.m := by assumption
  have hrL : rL.length = 8 := by assumption
  have hmL : mL.length = 6 := by assumption
  have hcL : cL.length = 2 := by assumption
  sep_step; dsimp [Sec8Cfg.header] at hphiH; subst hphiH
  sep_step; dsimp [Sec8Cfg.header] at hinPhi; subst hinPhi
  sep_step; dsimp [Sec8Cfg.header] at hrecBuf; subst hrecBuf
  sep_step; dsimp [Sec8Cfg.header] at hmetaOut; subst hmetaOut
  sep_step from (sCfg.inPhi, cCfg.m, cCfg.n, idMap₀, st₀.primed) with hsz0
  set mAB₀ := G.colorCount st₀.coloring α + G.colorCount st₀.coloring β
  have hD₀ : G.IsDeadABEdges st₀.coloring α β st₀.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  sep_apply actGhost_attach (coloringDS w cH cCfg G st₀.coloring ds) st₀.ufans ∅ ∅
  sep_while
    (fun (s : (ℕ → Option ℕ) × Finset (UFan ℕ ℕ) × Finset (UFan ℕ ℕ) ×
        (ℕ → Option (UComponent ℕ ℕ)) × Finset ℕ × Finset ℕ ×
        List ℕ × List ℕ × DictState × ℕ × ℕ) =>
      let (χ_cur, U_cur, Φ_cur, idMap, C, D, rL_cur, mL_cur, dsCur, idv, dv) := s
      ⟨[cH, uH, sH, sCfg.phiH, sCfg.inPhi, sCfg.recBuf, sCfg.metaOut, Φ_cur.card, idv, dv],
       dsCur,
       ActLoopInv cCfg G st₀ α β mAB₀ ⟨χ_cur, U_cur, Φ_cur⟩ C D rL_cur mL_cur ds dsCur,
       (2600 + cDel) * (2 * (mAB₀ + st₀.primed.card - D.card) + 13 * Φ_cur.card) + 30,
       [actGhost U_cur C D,
        Assn.list sH sCfg.header,
        Assn.list sCfg.bufU bU,
        Assn.list sCfg.bufV bV,
        Assn.list sCfg.bufW bW,
        Assn.list sCfg.colBuf cL,
        coloringDS w cH cCfg G χ_cur dsCur,
        uCompDS w uH cCfg uCfg G χ_cur (U_cur.image UComponent.fan) idMap dsCur,
        phiDS w sCfg.phiH sCfg.inPhi cCfg.m cCfg.n idMap Φ_cur,
        Assn.list sCfg.recBuf rL_cur,
        Assn.list sCfg.metaOut mL_cur]⟩)
    (fun s => s.2.2.1.card)
    from (st₀.coloring, st₀.ufans, st₀.primed, idMap₀, ∅, ∅, rL, mL, ds, 0, 0)
    with ⟨χ_cur, U_cur, Φ_cur, idMap, C, D, rL_w, mL_w, dsCur, idv, dv⟩
  · -- Loop body (`0 < Φ_cur.card`)
    let st : PrimeState ℕ ℕ := ⟨χ_cur, U_cur, Φ_cur⟩
    have hinv : ActLoopInv cCfg G st₀ α β mAB₀ st C D rL_w mL_w ds dsCur := by assumption
    have hΦ_ne : Φ_cur.Nonempty := Finset.card_pos.mp hcond
    sep_step from (sCfg.inPhi, cCfg.m, cCfg.n, idMap, Φ_cur) with hid_lt hfan_ex
    obtain ⟨fan, hfanΦ, hmap_f⟩ := hfan_ex
    obtain ⟨r1, hr1_eq⟩ : ∃ r1, G.activateUFansStepK cCfg.κ st fan = r1 := ⟨_, rfl⟩
    have hstep := activateUFansStepK_spec hinv.ext.1 hinv.U_sep hinv.Φ_disj hinv.D_dead hfanΦ
    rw [hr1_eq] at hstep
    obtain ⟨hext1, heuncol1, hU1, hΦ1, hUdrop1, hUle1, hΦdrop1, hΦlt1, hcnt1, D1, hD1, hDlt1, hst1⟩ :=
      hstep
    have he_not_C : r1.2.1 ∉ C := by
      intro hmem
      have huncol := EdgeGraph.mem_uncolored.mp heuncol1
      exact hinv.ext.2.1 r1.2.1 hmem huncol.2
    have hC1_card : (insert r1.2.1 C).card = C.card + 1 := Finset.card_insert_of_notMem he_not_C
    have hext_new : G.ExtendsTo cCfg.κ st₀.coloring r1.1.coloring (insert r1.2.1 C) := by
      rw [show insert r1.2.1 C = C ∪ {r1.2.1} by rw [Finset.union_singleton]]
      exact hinv.ext.trans (fun e he => (EdgeGraph.mem_uncolored.mp (hinv.C_sub he)).1) hext1
    have hC1_sub : insert r1.2.1 C ⊆ G.uncolored st₀.coloring := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heC
      · exact (Finset.mem_sdiff.mp (hinv.ext.uncolored_subset heuncol1)).1
      · exact hinv.C_sub heC
    have hU_lt1 : r1.1.ufans.card + 1 ≤ U_cur.card := by
      have hfanU : fan ∈ U_cur := hinv.Φ_disj.1 hfanΦ
      have hsub : r1.1.ufans ⊆ U_cur.erase fan := by
        intro g hg
        rw [← hr1_eq] at hg
        simp only [activateUFansStepK, st, Finset.mem_filter] at hg
        exact Finset.mem_erase.mpr ⟨hg.2.1, hg.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hfanU] at hle
      have hpos : 0 < U_cur.card := Finset.card_pos.mpr ⟨fan, hfanU⟩
      omega
    have hD1_le : D1.card ≤ mAB₀ + st₀.primed.card := by
      have := deadABEdges_card_le hD1
      have := hinv.mAB_eq; have := hinv.C_Φ_le
      omega
    have hD_le : D.card ≤ mAB₀ + st₀.primed.card := by omega
    have hcr_step : (2600 + cDel) * r1.2.2 + 90 +
        ((2600 + cDel) * (2 * (mAB₀ + st₀.primed.card - D1.card) + 13 * r1.1.primed.card) + 30) ≤
        (2600 + cDel) * (2 * (mAB₀ + st₀.primed.card - D.card) + 13 * Φ_cur.card) + 30 := by
      have h1 : (2600 + cDel) * r1.2.2 ≤ (2600 + cDel) * (2 * (D1.card - D.card) + 12) :=
        Nat.mul_le_mul_left (2600 + cDel) hst1
      have h2 : (2600 + cDel) * (2 * (D1.card - D.card) + 12) + 90 ≤
          (2600 + cDel) * (2 * (D1.card - D.card) + 13) := by
        have h2_eq : (2600 + cDel) * (2 * (D1.card - D.card) + 13) =
            (2600 + cDel) * (2 * (D1.card - D.card) + 12) + (2600 + cDel) := by
          rw [show 2 * (D1.card - D.card) + 13 = (2 * (D1.card - D.card) + 12) + 1 by omega,
            Nat.mul_add, Nat.mul_one]
        omega
      have h3 : 2 * (D1.card - D.card) + 13 +
          (2 * (mAB₀ + st₀.primed.card - D1.card) + 13 * r1.1.primed.card) ≤
          2 * (mAB₀ + st₀.primed.card - D.card) + 13 * Φ_cur.card := by
        dsimp only [st] at hΦlt1; omega
      have h4 := Nat.mul_le_mul_left (2600 + cDel) h3
      rw [Nat.mul_add] at h4
      omega
    have hχ_c : G.IsPartialColoring cCfg.κ st.coloring := hinv.ext.1
    have hU_c : G.IsSeparableUFans cCfg.κ st.coloring st.ufans := hinv.U_sep
    have hΦU_c : st.primed ⊆ st.ufans := hinv.Φ_disj.1
    have hrL_c : rL_w.length = 8 := hinv.rL_len
    have hmL_c : mL_w.length = 6 := hinv.mL_len
    sep_step from (cCfg, uCfg, G, st, idMap, fan, rL_w, mL_w) with hrL1 hmL1 hpres_step
    rw [hr1_eq]
    sep_apply actGhost_update U_cur C D r1.1.ufans (insert r1.2.1 C) D1
    sep_step from (sCfg.inPhi, cCfg.m, cCfg.n, idMap', r1.1.primed) with hsz1
    · zify [hD_le, hD1_le] at hcr_step
      push_cast at hcr_step ⊢
      linarith
    · exact ⟨hext_new, hC1_sub, hU1, hΦ1, hD1,
        by have := hinv.Φ_lo; dsimp only [st] at this hΦdrop1 ⊢; omega,
        by have := hinv.C_Φ_le; dsimp only [st] at this hΦlt1 ⊢; omega,
        by have := hinv.U_lo; dsimp only [st] at this hUdrop1 ⊢; omega,
        by have := hinv.U_hi; dsimp only [st] at this ⊢; omega,
        by have := hinv.mAB_eq; dsimp only [st] at this hcnt1 ⊢; omega,
        hrL1, hmL1, hinv.pres.trans hpres_step⟩
  · -- Loop exit (`Φ_cur.card = 0`, so `Φ_cur = ∅`)
    have hinv : ActLoopInv cCfg G st₀ α β mAB₀ ⟨χ_cur, U_cur, Φ_cur⟩ C D rL_w mL_w ds dsCur := by
      assumption
    have hΦ_emp : Φ_cur = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hΦ_emp]
    sep_apply sec8Scratch_intro hbU hbV hbW hinv.rL_len hinv.mL_len hcL
    sep_run
    have hΦlo' : st₀.primed.card ≤ 3 * C.card := by
      have := hinv.Φ_lo; dsimp only at this; simp only [hΦ_emp, Finset.card_empty] at this; omega
    have hUlo' : st₀.ufans.card - 2 * st₀.primed.card ≤ U_cur.card := by
      have h1 := hinv.U_lo; have h2 := hinv.C_Φ_le
      dsimp only at h1 h2; simp only [hΦ_emp, Finset.card_empty] at h2; omega
    have hD_le : D.card ≤ mAB₀ + st₀.primed.card := by
      have h0 := deadABEdges_card_le hinv.D_dead
      have h1 := hinv.mAB_eq; have h2 := hinv.C_Φ_le
      dsimp only at h0 h1 h2; omega
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of sH
        (Assn.le_iSup_of χ_cur (Assn.le_iSup_of U_cur (Assn.le_iSup_of C
          (Assn.le_iSup_of idMap le_rfl))))))) le_rfl)
    simp only [mul_assoc]
    refine Assn.le_pure_mul ?_ ?_
    · exact ⟨trivial, trivial, hinv.ext, hinv.C_sub, hΦlo', hUlo', hinv.U_hi, hinv.U_sep, hinv.pres⟩
    · sep_entail
      have hnn : (0 : ℤ) ≤ (2600 + ↑cDel) * (2 * (↑mAB₀ + ↑st₀.primed.card - ↑D.card) + 13 * ↑(∅ : Finset (UFan ℕ ℕ)).card) := by
        apply mul_nonneg <;> omega
      omega
  · -- Initial invariant
    exact ⟨⟨hχ₀, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
      Finset.empty_subset _, hU₀, hΦ₀, hD₀, by simp, by simp, by simp, by simp, by simp [mAB₀],
      hrL, hmL, DictPreservesTagGe2.refl ds⟩

end Vizing.Sec8Prog
