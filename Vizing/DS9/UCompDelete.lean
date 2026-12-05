module

public import Vizing.DS9.UCompInsert

/-!
# U-component deletion (`Delete_U(g)`, Section 5.2 and Section 9)

Implements and verifies `O(1)` deletion of u-components from `UCompDS`
(`ds.tex`, Section 9):

* `colMissMem (fVSetMem) (cH, x, c)`: membership test `c ∈ (missVSetState cCfg G χ).S x`
  (`MeetsPriv`, `O(1)`).
* `uRestoreCbarOne (fColMissMem, fVSetIns) (cH, cbarH, x, c)`: restores `c` into `\overline{C}_U(x)`
  iff `c ∈ miss_χ(x) ∩ [cap(deg x)]` (`MeetsPriv`, `O(1)`, zero dictionary lookups).
* `uPushFreeId (uH, id)`: pushes a freed slot `id` onto the `freeId` stack (`MeetsPriv`, `O(1)`).
* `uDeleteById`: deletes live component at slot `id` in `O(1)` time (`OMeets`), working even in
  damaged states (requires only `coloringDS * uCompDS`, NOT `G.IsSeparable`).
* `uDeleteEdge` / `uDeleteFan`: thin `O(1)` wrappers proving Section 5.2's
  `EdgeGraph.IsDeleteResult U g` for a given u-edge or u-fan `g`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Extracting endpoint vertex bounds from `coloringDS` -/

/-- Extract `∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n` from `coloringDS`. -/
theorem coloringDS_extract_ends_lt {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} :
    coloringDS w cH cfg G χ ds ≤
      ⌜∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n⌝ * coloringDS w cH cfg G χ ds * Assn.gc := by
  conv_lhs => rw [coloringDS_eq]
  refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
    Assn.iSup_le_iff'.mpr fun degL => Assn.iSup_le_iff'.mpr fun activeL =>
    Assn.iSup_le_iff'.mpr fun phiL => Assn.iSup_le_iff'.mpr fun actLen => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  have hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n := by
    intro e he x hx
    have he_lt : e < cfg.m := by rw [hG.edges_eq] at he; exact Finset.mem_range.mp he
    have ⟨hu, hv, hend⟩ := hG.ends_eq e he_lt
    rw [hend, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hintro := coloringDS_intro (w := w) (cH := cH) hG hS hW
  simp only [mul_assoc] at hintro
  exact Assn.le_pure_mul hends_lt hintro

/-! ### `colMissMem` and `uRestoreCbarOne`: restore `\overline{C}_U(x)` without dict lookup -/

/-- Return `1` iff `c ∈ (missVSetState cfg G χ).S x`, else `0` (`O(1)`). -/
wram_def colMissMem (fVSetMem : ℕ) (cH, x, c) {
  missH := mem[cH + 14]
  r := fVSetMem(missH, x, c)
  return r
}

/-- Specification of `colMissMem`. -/
def colMissMemSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [cH, x, c] ∧ x < cfg.n⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args r => ⨆ (cH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [cH, x, c] ∧ (r = 1 ↔ c ∈ (missVSetState cfg G χ).S x) ∧ (r = 0 ∨ r = 1)⌝ *
    coloringDS w cH cfg G χ ds

theorem colMissMem_meetsPriv {w : ℕ} {p : Program} {f fVSetMem : ℕ} (hw : 14 < 2 ^ w)
    (hp : p.procs[f]? = some (colMissMem fVSetMem))
    (hVSetMem : MeetsPriv w p fVSetMem (vsetsMemSpec.withCost fun _ _ => 90)) :
    MeetsPriv w p f ((colMissMemSpec w).withCost fun _ _ => 115) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hVSetMem' := hVSetMem isPriv
  sep_enter ⟨cfg, G, χ, ds⟩ with hx
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hG : ColoringGraphInv cfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cfg := h_2
  have hx' : x < cfg.missVSetCfg.n := hx
  sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
  sep_step from (cfg.missVSetCfg, missVSetState cfg G χ) with hr
  sep_apply coloringDS_intro hG hS hW
  sep_step
  rw [hr]; by_cases hm : c ∈ (missVSetState cfg G χ).S x <;> simp [hm]

/-- Restore color `c` into `\overline{C}_U(x)` iff `c ∈ (missVSetState cCfg G χ).S x` (`O(1)`). -/
wram_def uRestoreCbarOne (fColMissMem fVSetIns : ℕ) (cH, cbarH, x, c) {
  m := fColMissMem(cH, x, c)
  if m == 0 {
    return 0
  } else {
    dummy := fVSetIns(cbarH, x, c)
    return 0
  }
}

/-- Specification of `uRestoreCbarOne`: operates on `coloringDS * vsets cbarH`. -/
def uRestoreCbarOneSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × VSetCfg × VSetState) where
  pre := fun (cCfg, G, χ, ds, vCfg, st) args => ⨆ (cH : ℕ) (cbarH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [cH, cbarH, x, c] ∧ x < cCfg.n ∧ x < vCfg.n⌝ *
    coloringDS w cH cCfg G χ ds * vsets cbarH vCfg st
  post := fun (cCfg, G, χ, ds, vCfg, st) args r =>
    ⨆ (cH : ℕ) (cbarH : ℕ) (x : ℕ) (c : ℕ) (st' : VSetState),
    ⌜args = [cH, cbarH, x, c] ∧ r = 0 ∧
      (c ∈ (missVSetState cCfg G χ).S x → st' = vsetsInsertState st x c) ∧
      (c ∉ (missVSetState cCfg G χ).S x → st' = st)⌝ *
    coloringDS w cH cCfg G χ ds * vsets cbarH vCfg st'

theorem uRestoreCbarOne_meetsPriv {w : ℕ} {p : Program} {f fColMissMem fVSetIns : ℕ}
    (hp : p.procs[f]? = some (uRestoreCbarOne fColMissMem fVSetIns))
    (hMissMem : MeetsPriv w p fColMissMem ((colMissMemSpec w).withCost fun _ _ => 115))
    (hVSetIns : MeetsPriv w p fVSetIns (vsetsInsertSpec.withCost fun _ _ => 130)) :
    MeetsPriv w p f ((uRestoreCbarOneSpec w).withCost fun _ _ => 270) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hMissMem' := hMissMem isPriv
  have hVSetIns' := hVSetIns isPriv
  sep_enter ⟨cCfg, G, χ, ds, vCfg, st⟩ with hx hxv
  sep_step from (cCfg, G, χ, ds) with hm1 hm01
  sep_step
  · have hnot : c ∉ (missVSetState cCfg G χ).S x := fun h => by have := hm1.mpr h; omega
    sep_apply (mul_comm (vsets cbarH vCfg st) (coloringDS w cH cCfg G χ ds))
    sep_step
    exact fun hm => absurd hm hnot
  · have hmem : c ∈ (missVSetState cCfg G χ).S x := hm1.mp (by omega)
    sep_step from (vCfg, st)
    sep_step
    exact fun hn => absurd hmem hn

/-! ### `uPushFreeId`: push freed slot `id` onto `freeId` stack -/

/-- Push slot `id` onto the `freeId` stack and increment `freeTop`. -/
wram_def uPushFreeId (uH, id) {
  ft := mem[uH + 1]
  fid := mem[uH + 3]
  mem[fid + ft] := id
  mem[uH + 1] := ft + 1
  return 0
}

/-- Specification of `uPushFreeId`. -/
def uPushFreeIdSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL) args =>
    ⨆ (uH : ℕ) (id : ℕ),
    ⌜args = [uH, id] ∧ id < freshId ∧ idMap id ≠ none ∧ UCompWordOk w cCfg uCfg ∧
      UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL⌝ *
    Assn.list uH (uCfg.header freshId freeTop) * Assn.list uCfg.freeId freeL
  post := fun (cCfg, uCfg, _, _, idMap, _, freshId, freeTop, _, _, _) args r =>
    ⨆ (uH : ℕ) (id : ℕ) (freeL' : List ℕ),
    ⌜args = [uH, id] ∧ r = 0 ∧
      freeTop + 1 ≤ freshId ∧ freeL'.length = cCfg.m ∧
      (freeL'.take (freeTop + 1)).Nodup ∧
      (∀ j, j ∈ freeL'.take (freeTop + 1) ↔
        j < freshId ∧ Function.update idMap id none j = none) ∧
      (∀ k, freeTop + 1 ≤ k → k < cCfg.m → freeL'.getD k 0 = 0)⌝ *
    Assn.list uH (uCfg.header freshId (freeTop + 1)) * Assn.list uCfg.freeId freeL'

theorem uPushFreeId_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some uPushFreeId) :
    MeetsPriv w p f ((uPushFreeIdSpec w).withCost fun _ _ => 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL⟩ with
    hid_lt hid_ne hW hI
  sep_words
  have hfree_len := hI.freeL_len
  have hcard_eq := hI.card_add_freeTop
  have hU_pos : 0 < U.card := by
    cases hm : idMap id with
    | none => exact absurd hm hid_ne
    | some g => exact Finset.card_pos.mpr ⟨g, hI.id_mem_U id g hm⟩
  have hft1_le : freeTop + 1 ≤ freshId := by omega
  have hft_lt_m : freeTop < cCfg.m := by have := hI.fresh_le; omega
  have hft1_lt_w : freeTop + 1 < 2 ^ w := by have := hW.rec_lt; have := hI.m_eq; omega
  sep_step; dsimp [UCompCfg.header] at hft; rcases hft.symm with rfl
  sep_step; dsimp [UCompCfg.header] at hfid; rcases hfid.symm with rfl
  sep_step; sep_step
  have hhdr_eq : (uCfg.header freshId freeTop).set 1 (freeTop + 1) =
      uCfg.header freshId (freeTop + 1) := by simp [UCompCfg.header]
  set freeL' := freeL.set freeTop id with hfreeL'_def
  have hfree'_len : freeL'.length = cCfg.m := by simp [hfreeL'_def, hfree_len]
  have htake_eq : freeL'.take (freeTop + 1) = freeL.take freeTop ++ [id] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hfree'_len]; omega)]
    have hprev : freeL'.take freeTop = freeL.take freeTop := by
      refine List.ext_getElem (by simp [hfreeL'_def]) fun i hi _ => ?_
      have hi_lt : i < freeTop := by simp [hfreeL'_def, hfree_len] at hi; omega
      simp [List.getElem_take, hfreeL'_def, List.getElem_set_ne (by omega : freeTop ≠ i)]
    have htop : freeL'[freeTop]'(by rw [hfree'_len]; omega) = id := by
      simp [hfreeL'_def]
    simp [hprev, htop]
  have hid_not_mem : id ∉ freeL.take freeTop := by
    intro hm; exact hid_ne ((hI.free_mem_iff id).mp hm).2
  have hfree'_nodup : (freeL'.take (freeTop + 1)).Nodup := by
    rw [htake_eq, List.nodup_append]
    exact ⟨hI.free_nodup, List.nodup_singleton id,
      fun a ha b hb heq => hid_not_mem (by rw [List.mem_singleton.mp hb] at heq; exact heq ▸ ha)⟩
  have hfree'_mem : ∀ j, j ∈ freeL'.take (freeTop + 1) ↔
      j < freshId ∧ Function.update idMap id none j = none := by
    intro j
    rw [htake_eq, List.mem_append, List.mem_singleton, hI.free_mem_iff]
    by_cases hji : j = id
    · subst hji; simp [hid_lt]
    · simp only [hji, or_false, Function.update_of_ne hji]
  have hfree'_zero : ∀ k, freeTop + 1 ≤ k → k < cCfg.m → freeL'.getD k 0 = 0 := by
    intro k hk1 hk2
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [hfreeL'_def, List.getElem_set_ne (by omega : freeTop ≠ k)]
    have := hI.free_zero k (by omega) hk2
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  rw [hhdr_eq]
  sep_step

/-! ### Pure `UCompInv` erasure lemmas -/

/-- Pure `UCompInv` preservation when erasing a live u-edge `ge` from slot `id`. -/
theorem UCompInv.erase_edge {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop id : ℕ} {compRecL freeL ownerL compRecL' freeL' ownerL' : List ℕ}
    {ge : UEdge ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    (hslot : idMap id = some (.edge ge))
    (hfreeTop'_le : freeTop + 1 ≤ freshId)
    (hfreeL'_len : freeL'.length = cCfg.m)
    (hfree'_nodup : (freeL'.take (freeTop + 1)).Nodup)
    (hfree'_mem : ∀ j, j ∈ freeL'.take (freeTop + 1) ↔
      j < freshId ∧ Function.update idMap id none j = none)
    (hfree'_zero : ∀ k, freeTop + 1 ≤ k → k < cCfg.m → freeL'.getD k 0 = 0)
    (hcompRecL'_len : compRecL'.length = 8 * cCfg.m)
    (hcompRecL'_eq : ∀ j < cCfg.m, ∀ k < 8,
      compRecL'.getD (8 * j + k) 0 =
        (compRecord (Function.update idMap id none j)).getD k 0)
    (hownerL'_len : ownerL'.length = cCfg.m)
    (hownerL'_eq : ∀ e' < cCfg.m,
      ownerL'.getD e' 0 = if e' = ge.edge then 0 else ownerL.getD e' 0) :
    UCompInv cCfg uCfg G (U.erase (.edge ge))
      (Function.update idMap id none)
      (Function.update ds (keyPsi ge.center ge.color) none)
      freshId (freeTop + 1) compRecL' freeL' ownerL' := by
  have hgU : UComponent.edge ge ∈ U := hI.id_mem_U id (.edge ge) hslot
  have hsep' : IsStructurallySeparable G cCfg.κ (U.erase (.edge ge)) :=
    ⟨fun g hg => hI.struct_sep.1 g (Finset.mem_of_mem_erase hg),
     fun g₁ hg₁ g₂ hg₂ hne =>
       hI.struct_sep.2.1 g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) hne,
     fun x g₁ hg₁ g₂ hg₂ c hc₁ hc₂ =>
       hI.struct_sep.2.2 x g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) c hc₁ hc₂⟩
  have hpres_e : DictPreservesNonPsi ds (Function.update ds (keyPsi ge.center ge.color) none) :=
    DictPreservesNonPsi.update_keyPsi ds ge.center ge.color none
  refine ⟨hI.m_eq, hI.κ_eq, hI.dict_eq, hI.dictK_eq, hI.edges_eq, hI.ends_lt, hsep',
    hI.fresh_le, hfreeTop'_le, ?_, ?_, ?_, ?_,
    hfreeL'_len, hfree'_nodup, hfree'_mem, hfree'_zero,
    hcompRecL'_len, hcompRecL'_eq, hownerL'_len, ?_, ?_, ?_,
    hpres_e.eq_dictHandle.trans hI.dictOpen,
    hpres_e.eq_dictCap.trans hI.dictCap,
    hI.dictCap_ge,
    hpres_e.preserves_tag2_empty hI.tag2_empty,
    hpres_e.preserves_dictColorsFit hI.dictColorsFit,
    hpres_e.preserves_dictKeysFit hI.dictKeysFit⟩
  · intro j hj
    by_cases hji : j = id
    · subst hji; simp
    · rw [Function.update_of_ne hji]; exact hI.id_ge_fresh j hj
  · intro j g hj
    by_cases hji : j = id
    · subst hji; simp at hj
    · rw [Function.update_of_ne hji] at hj
      refine Finset.mem_erase.mpr ⟨fun heq => hji (hI.id_inj j id g hj (heq ▸ hslot)),
        hI.id_mem_U j g hj⟩
  · intro g hg
    obtain ⟨hne, hg'⟩ := Finset.mem_erase.mp hg
    obtain ⟨j, hj_lt, hj_eq⟩ := hI.U_mem_id g hg'
    have hji : j ≠ id := fun h => hne (by subst h; rw [hslot] at hj_eq; exact (Option.some.inj hj_eq).symm)
    exact ⟨j, hj_lt, by rw [Function.update_of_ne hji]; exact hj_eq⟩
  · intro j₁ j₂ g h₁ h₂
    by_cases h1 : j₁ = id
    · subst h1; simp at h₁
    · by_cases h2 : j₂ = id
      · subst h2; simp at h₂
      · rw [Function.update_of_ne h1] at h₁; rw [Function.update_of_ne h2] at h₂
        exact hI.id_inj j₁ j₂ g h₁ h₂
  · intro e' he' j
    rw [hownerL'_eq e' he']
    by_cases heq : e' = ge.edge
    · subst heq; simp only [↓reduceIte, Nat.zero_ne_add_one, false_iff, not_exists, not_and]
      intro g hg hge'
      by_cases hji : j = id
      · subst hji; simp at hg
      · rw [Function.update_of_ne hji] at hg
        have hgU' := hI.id_mem_U j g hg
        have hne : g ≠ .edge ge := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
        exact Finset.disjoint_left.mp (hI.struct_sep.2.1 g hgU' (.edge ge) hgU hne)
          hge' (by simp [UComponent.edges, UEdge.edges])
    · simp only [heq, ↓reduceIte, hI.ownerL_pos e' he' j]
      constructor
      · rintro ⟨g, hg, hge'⟩
        have hji : j ≠ id := fun h => by
          subst h; rw [hslot] at hg; rcases Option.some.inj hg with rfl
          simp [UComponent.edges, UEdge.edges] at hge'; exact heq hge'
        exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hge'⟩
      · rintro ⟨g, hg, hge'⟩
        by_cases hji : j = id
        · subst hji; simp at hg
        · rw [Function.update_of_ne hji] at hg; exact ⟨g, hg, hge'⟩
  · intro e' he'
    rw [hownerL'_eq e' he']
    by_cases heq : e' = ge.edge
    · subst heq; simp only [↓reduceIte, true_iff]
      intro j g hg hge'
      by_cases hji : j = id
      · subst hji; simp at hg
      · rw [Function.update_of_ne hji] at hg
        have hne : g ≠ .edge ge := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
        exact Finset.disjoint_left.mp (hI.struct_sep.2.1 g (hI.id_mem_U j g hg) (.edge ge) hgU hne)
          hge' (by simp [UComponent.edges, UEdge.edges])
    · simp only [heq, ↓reduceIte, hI.ownerL_zero e' he']
      constructor
      · intro h0 j g hg
        by_cases hji : j = id
        · subst hji; simp at hg
        · rw [Function.update_of_ne hji] at hg; exact h0 j g hg
      · intro h0 j g hg
        by_cases hji : j = id
        · subst hji; rw [hslot] at hg; rcases Option.some.inj hg with rfl
          simp [UComponent.edges, UEdge.edges, heq]
        · exact h0 j g (by rw [Function.update_of_ne hji]; exact hg)
  · intro x c
    by_cases hkey : keyPsi x c = keyPsi ge.center ge.color
    · rcases keyPsi_inj hkey with ⟨rfl, rfl⟩
      rw [Function.update_self]
      refine ⟨(fun j h => by cases h), fun _ j g hg hgc => ?_⟩
      by_cases hji : j = id
      · subst hji; simp at hg
      · rw [Function.update_of_ne hji] at hg
        have hne : g ≠ .edge ge := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
        exact hne (hI.struct_sep.2.2 ge.center g (hI.id_mem_U j g hg) (.edge ge) hgU ge.color
          hgc (by simp [UComponent.colorAt, UEdge.colorAt]))
    · rw [Function.update_of_ne hkey]
      constructor
      · intro j hj
        obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
        have hji : j ≠ id := fun h => by
          subst h; rw [hslot] at hg; rcases Option.some.inj hg with rfl
          simp only [UComponent.colorAt, UEdge.colorAt] at hgc
          split_ifs at hgc with hxu; subst hxu; rcases Option.some.inj hgc with rfl; exact hkey rfl
        exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hgc⟩
      · intro hnone j g hg
        by_cases hji : j = id
        · subst hji; simp at hg
        · rw [Function.update_of_ne hji] at hg; exact (hI.psiDict x c).2 hnone j g hg

/-- Pure `UCompInv` preservation when erasing a live u-fan `gf` from slot `id`. -/
theorem UCompInv.erase_fan {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop id : ℕ} {compRecL freeL ownerL compRecL' freeL' ownerL' : List ℕ}
    {gf : UFan ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    (hslot : idMap id = some (.fan gf))
    (hfreeTop'_le : freeTop + 1 ≤ freshId)
    (hfreeL'_len : freeL'.length = cCfg.m)
    (hfree'_nodup : (freeL'.take (freeTop + 1)).Nodup)
    (hfree'_mem : ∀ j, j ∈ freeL'.take (freeTop + 1) ↔
      j < freshId ∧ Function.update idMap id none j = none)
    (hfree'_zero : ∀ k, freeTop + 1 ≤ k → k < cCfg.m → freeL'.getD k 0 = 0)
    (hcompRecL'_len : compRecL'.length = 8 * cCfg.m)
    (hcompRecL'_eq : ∀ j < cCfg.m, ∀ k < 8,
      compRecL'.getD (8 * j + k) 0 =
        (compRecord (Function.update idMap id none j)).getD k 0)
    (hownerL'_len : ownerL'.length = cCfg.m)
    (hownerL'_eq : ∀ e' < cCfg.m,
      ownerL'.getD e' 0 = if e' = gf.edge₁ ∨ e' = gf.edge₂ then 0 else ownerL.getD e' 0) :
    let ds' := Function.update
      (Function.update
        (Function.update ds (keyPsi gf.center gf.alpha) none)
        (keyPsi gf.leaf₁ gf.beta) none)
      (keyPsi gf.leaf₂ gf.beta) none
    UCompInv cCfg uCfg G (U.erase (.fan gf))
      (Function.update idMap id none) ds'
      freshId (freeTop + 1) compRecL' freeL' ownerL' := by
  intro ds'
  have hgU : UComponent.fan gf ∈ U := hI.id_mem_U id (.fan gf) hslot
  have hvalid := hI.struct_sep.1 (.fan gf) hgU
  have huv : gf.center ≠ gf.leaf₁ := hvalid.1
  have huw : gf.center ≠ gf.leaf₂ := hvalid.2.1
  have hsep' : IsStructurallySeparable G cCfg.κ (U.erase (.fan gf)) :=
    ⟨fun g hg => hI.struct_sep.1 g (Finset.mem_of_mem_erase hg),
     fun g₁ hg₁ g₂ hg₂ hne =>
       hI.struct_sep.2.1 g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) hne,
     fun x g₁ hg₁ g₂ hg₂ c hc₁ hc₂ =>
       hI.struct_sep.2.2 x g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) c hc₁ hc₂⟩
  have hpres_f : DictPreservesNonPsi ds ds' :=
    ((DictPreservesNonPsi.update_keyPsi ds gf.center gf.alpha none).trans
      (DictPreservesNonPsi.update_keyPsi _ gf.leaf₁ gf.beta none)).trans
      (DictPreservesNonPsi.update_keyPsi _ gf.leaf₂ gf.beta none)
  refine ⟨hI.m_eq, hI.κ_eq, hI.dict_eq, hI.dictK_eq, hI.edges_eq, hI.ends_lt, hsep',
    hI.fresh_le, hfreeTop'_le, ?_, ?_, ?_, ?_,
    hfreeL'_len, hfree'_nodup, hfree'_mem, hfree'_zero,
    hcompRecL'_len, hcompRecL'_eq, hownerL'_len, ?_, ?_, ?_,
    hpres_f.eq_dictHandle.trans hI.dictOpen,
    hpres_f.eq_dictCap.trans hI.dictCap,
    hI.dictCap_ge,
    hpres_f.preserves_tag2_empty hI.tag2_empty,
    hpres_f.preserves_dictColorsFit hI.dictColorsFit,
    hpres_f.preserves_dictKeysFit hI.dictKeysFit⟩
  · intro j hj
    by_cases hji : j = id
    · subst hji; simp
    · rw [Function.update_of_ne hji]; exact hI.id_ge_fresh j hj
  · intro j g hj
    by_cases hji : j = id
    · subst hji; simp at hj
    · rw [Function.update_of_ne hji] at hj
      refine Finset.mem_erase.mpr ⟨fun heq => hji (hI.id_inj j id g hj (heq ▸ hslot)),
        hI.id_mem_U j g hj⟩
  · intro g hg
    obtain ⟨hne, hg'⟩ := Finset.mem_erase.mp hg
    obtain ⟨j, hj_lt, hj_eq⟩ := hI.U_mem_id g hg'
    have hji : j ≠ id := fun h => hne (by subst h; rw [hslot] at hj_eq; exact (Option.some.inj hj_eq).symm)
    exact ⟨j, hj_lt, by rw [Function.update_of_ne hji]; exact hj_eq⟩
  · intro j₁ j₂ g h₁ h₂
    by_cases h1 : j₁ = id
    · subst h1; simp at h₁
    · by_cases h2 : j₂ = id
      · subst h2; simp at h₂
      · rw [Function.update_of_ne h1] at h₁; rw [Function.update_of_ne h2] at h₂
        exact hI.id_inj j₁ j₂ g h₁ h₂
  · intro e' he' j
    rw [hownerL'_eq e' he']
    by_cases heq : e' = gf.edge₁ ∨ e' = gf.edge₂
    · simp only [heq, ↓reduceIte, Nat.zero_ne_add_one, false_iff, not_exists, not_and]
      intro g hg hge'
      by_cases hji : j = id
      · subst hji; simp at hg
      · rw [Function.update_of_ne hji] at hg
        have hne : g ≠ .fan gf := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
        exact Finset.disjoint_left.mp (hI.struct_sep.2.1 g (hI.id_mem_U j g hg) (.fan gf) hgU hne)
          hge' (by simp [UComponent.edges, UFan.edges, heq])
    · simp only [heq, ↓reduceIte, hI.ownerL_pos e' he' j]
      constructor
      · rintro ⟨g, hg, hge'⟩
        have hji : j ≠ id := fun h => by
          subst h; rw [hslot] at hg; rcases Option.some.inj hg with rfl
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at hge'
          exact heq hge'
        exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hge'⟩
      · rintro ⟨g, hg, hge'⟩
        by_cases hji : j = id
        · subst hji; simp at hg
        · rw [Function.update_of_ne hji] at hg; exact ⟨g, hg, hge'⟩
  · intro e' he'
    rw [hownerL'_eq e' he']
    by_cases heq : e' = gf.edge₁ ∨ e' = gf.edge₂
    · simp only [heq, ↓reduceIte, true_iff]
      intro j g hg hge'
      by_cases hji : j = id
      · subst hji; simp at hg
      · rw [Function.update_of_ne hji] at hg
        have hne : g ≠ .fan gf := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
        exact Finset.disjoint_left.mp (hI.struct_sep.2.1 g (hI.id_mem_U j g hg) (.fan gf) hgU hne)
          hge' (by simp [UComponent.edges, UFan.edges, heq])
    · simp only [heq, ↓reduceIte, hI.ownerL_zero e' he']
      constructor
      · intro h0 j g hg
        by_cases hji : j = id
        · subst hji; simp at hg
        · rw [Function.update_of_ne hji] at hg; exact h0 j g hg
      · intro h0 j g hg
        by_cases hji : j = id
        · subst hji; rw [hslot] at hg; rcases Option.some.inj hg with rfl
          simp [UComponent.edges, UFan.edges, heq]
        · exact h0 j g (by rw [Function.update_of_ne hji]; exact hg)
  · intro x c
    dsimp only [ds']
    by_cases hkw : keyPsi x c = keyPsi gf.leaf₂ gf.beta
    · rcases keyPsi_inj hkw with ⟨rfl, rfl⟩
      rw [Function.update_self]
      refine ⟨(fun j h => by cases h), fun _ j g hg hgc => ?_⟩
      by_cases hji : j = id
      · subst hji; simp at hg
      · rw [Function.update_of_ne hji] at hg
        have hne : g ≠ .fan gf := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
        exact hne (hI.struct_sep.2.2 gf.leaf₂ g (hI.id_mem_U j g hg) (.fan gf) hgU gf.beta
          hgc (by simp [UComponent.colorAt, UFan.colorAt, huw.symm]))
    · rw [Function.update_of_ne hkw]
      by_cases hkv : keyPsi x c = keyPsi gf.leaf₁ gf.beta
      · rcases keyPsi_inj hkv with ⟨rfl, rfl⟩
        rw [Function.update_self]
        refine ⟨(fun j h => by cases h), fun _ j g hg hgc => ?_⟩
        by_cases hji : j = id
        · subst hji; simp at hg
        · rw [Function.update_of_ne hji] at hg
          have hne : g ≠ .fan gf := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
          exact hne (hI.struct_sep.2.2 gf.leaf₁ g (hI.id_mem_U j g hg) (.fan gf) hgU gf.beta
            hgc (by simp [UComponent.colorAt, UFan.colorAt, huv.symm]))
      · rw [Function.update_of_ne hkv]
        by_cases hku : keyPsi x c = keyPsi gf.center gf.alpha
        · rcases keyPsi_inj hku with ⟨rfl, rfl⟩
          rw [Function.update_self]
          refine ⟨(fun j h => by cases h), fun _ j g hg hgc => ?_⟩
          by_cases hji : j = id
          · subst hji; simp at hg
          · rw [Function.update_of_ne hji] at hg
            have hne : g ≠ .fan gf := fun h => hji (hI.id_inj j id g hg (h ▸ hslot))
            exact hne (hI.struct_sep.2.2 gf.center g (hI.id_mem_U j g hg) (.fan gf) hgU gf.alpha
              hgc (by simp [UComponent.colorAt, UFan.colorAt]))
        · rw [Function.update_of_ne hku]
          constructor
          · intro j hj
            obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
            have hji : j ≠ id := fun h => by
              subst h; rw [hslot] at hg; rcases Option.some.inj hg with rfl
              simp only [UComponent.colorAt, UFan.colorAt] at hgc
              split_ifs at hgc with hxu hxv
              · subst hxu; rcases Option.some.inj hgc with rfl; exact hku rfl
              · rcases hxv with rfl | rfl <;> (rcases Option.some.inj hgc with rfl)
                · exact hkv rfl
                · exact hkw rfl
            exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hgc⟩
          · intro hnone j g hg
            by_cases hji : j = id
            · subst hji; simp at hg
            · rw [Function.update_of_ne hji] at hg; exact (hI.psiDict x c).2 hnone j g hg

/-! ### `uDeleteById`: delete live component at slot `id` (`O(1)`, works in damaged states) -/

/-- Delete component at slot `id` from `UCompDS` (`O(1)`). Returns `0` if slot `id` is empty,
and `1` if a live u-edge or u-fan was deleted. Works even during damaged states. -/
wram_def uDeleteById (fWriteRec fPushFree fDllUnlink fIdxDel fDictDel fRestoreOne : ℕ)
    (cH, uH, id) {
  compRec := mem[uH + 2]
  base := compRec + 8 * id
  k := mem[base]
  if k == 0 {
    return 0
  }
  if k == 1 {
    u := mem[base + 1]
    e := mem[base + 4]
    alpha := mem[base + 6]
    dummy := fWriteRec(compRec, id, 0, 0, 0, 0, 0, 0, 0, 0)
    ow := mem[uH + 4]
    mem[ow + e] := 0
    dummy := fPushFree(uH, id)
    ueHead := mem[uH + 6]
    uePrev := mem[uH + 7]
    ueNext := mem[uH + 8]
    dummy := fDllUnlink(ueHead, uePrev, ueNext, alpha, id)
    dictH := mem[uH + 12]
    dummy := fDictDel(dictH, 4 * u + 1, alpha)
    cbarH := mem[uH + 9]
    dummy := fRestoreOne(cH, cbarH, u, alpha)
    return 1
  }
  u := mem[base + 1]
  v := mem[base + 2]
  wv := mem[base + 3]
  e1 := mem[base + 4]
  e2 := mem[base + 5]
  alpha := mem[base + 6]
  beta := mem[base + 7]
  dummy := fWriteRec(compRec, id, 0, 0, 0, 0, 0, 0, 0, 0)
  ow := mem[uH + 4]
  mem[ow + e1] := 0
  mem[ow + e2] := 0
  dummy := fPushFree(uH, id)
  af := mem[uH + 5]
  dummy := fIdxDel(af, id)
  dictH := mem[uH + 12]
  dummy := fDictDel(dictH, 4 * u + 1, alpha)
  dummy := fDictDel(dictH, 4 * v + 1, beta)
  dummy := fDictDel(dictH, 4 * wv + 1, beta)
  cbarH := mem[uH + 9]
  dummy := fRestoreOne(cH, cbarH, u, alpha)
  dummy := fRestoreOne(cH, cbarH, v, beta)
  dummy := fRestoreOne(cH, cbarH, wv, beta)
  return 1
}

/-- Specification of `uDeleteById`: deletes `idMap id` (if `some g`), returning `1` iff
`idMap id` was `some g` and `0` iff `idMap id = none`. Does not require `G.IsSeparable`. -/
def uDeleteByIdSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds => ⨆ (cH : ℕ) (uH : ℕ) (id : ℕ),
    ⌜args = [cH, uH, id] ∧ id < cCfg.m⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' => ⨆ (cH : ℕ) (uH : ℕ) (id : ℕ),
    let U' := match idMap id with | none => U | some g => U.erase g
    let idMap' := Function.update idMap id none
    ⌜args = [cH, uH, id] ∧
      r = (if (idMap id).isSome then 1 else 0) ∧
      (idMap id = none → ds' = ds) ∧
      DictPreservesNonPsi ds ds'⌝ *
    coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

theorem uDeleteById_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fWriteRec fPushFree fDllUnlink fIdxDel fRestoreOne : ℕ}
    (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (uDeleteById fWriteRec fPushFree fDllUnlink fIdxDel dp.fDelete fRestoreOne))
    (isPriv : ℕ → Bool)
    (hWrite : OMeets (rdictOracle w dp isPriv) w p fWriteRec
      ((uWriteCompRecSpec.withCost fun _ _ => 70).toOSpec DictState))
    (hPush : OMeets (rdictOracle w dp isPriv) w p fPushFree
      (((uPushFreeIdSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hUnlink : OMeets (rdictOracle w dp isPriv) w p fDllUnlink
      ((dllUnlinkSpec.withCost fun _ _ => 95).toOSpec DictState))
    (hIdxDel : OMeets (rdictOracle w dp isPriv) w p fIdxDel
      ((idxSetDeleteSpec.withCost fun _ _ => 100).toOSpec DictState))
    (hRestore : OMeets (rdictOracle w dp isPriv) w p fRestoreOne
      (((uRestoreCbarOneSpec w).withCost fun _ _ => 270).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hid
  sep_words
  sep_apply coloringDS_extract_ends_lt
  have hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n := by assumption
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := by assumption
  have hW : UCompWordOk w cCfg uCfg := by assumption
  have hrec_len := hI.compRecL_len
  have how_len := hI.ownerL_len
  have hget : ∀ j (hj : j < 8), compRecL[8 * id + j]'(by omega) = (compRecord (idMap id)).getD j 0 := by
    intro j hj
    have := hI.compRecL_eq id hid j hj
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step; subst hbase
  sep_step; subst hk
  have h0 : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
    simpa using hget 0 (by omega)
  sep_step
  · -- `k = 0`: `idMap id = none`
    have hnone : idMap id = none := by
      cases hm : idMap id with
      | none => rfl
      | some g => cases g <;> (rw [hm] at h0; simp [compRecord] at h0; omega)
    have hupd_eq : Function.update idMap id none = idMap := by
      rw [← hnone, Function.update_eq_self]
    have hU_eq : U = match idMap id with | none => U | some g => U.erase g := by rw [hnone]
    have hpres := DictPreservesNonPsi.refl ds
    sep_apply uCompDS_intro hI hW
    rw [hU_eq, ← hupd_eq]
    sep_step
  · -- `k ≠ 0`
    sep_step
    sep_step
    · -- `k = 1`: u-edge
      have hne_none : idMap id ≠ none := by
        intro h; rw [h] at h0; simp [compRecord] at h0; omega
      have hge_ex : ∃ ge, idMap id = some (.edge ge) := by
        cases hm : idMap id with
        | none => exact absurd hm hne_none
        | some g =>
          cases g with
          | edge ge => exact ⟨ge, rfl⟩
          | fan _ => rw [hm] at h0; simp [compRecord] at h0; omega
      obtain ⟨ge, hslot⟩ := hge_ex
      have hgU : UComponent.edge ge ∈ U := hI.id_mem_U id (.edge ge) hslot
      have hvalid := hI.struct_sep.1 (.edge ge) hgU
      have he_mem : ge.edge ∈ G.edges := hvalid.1
      have he_lt : ge.edge < cCfg.m := by rw [hI.edges_eq] at he_mem; exact Finset.mem_range.mp he_mem
      have hu_lt : ge.center < cCfg.n := hends_lt ge.edge hvalid.1 ge.center (hvalid.2.1 ▸ Sym2.mem_mk_left _ _)
      have hid_lt_fresh : id < freshId := by
        by_contra hge_f; rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
      have hid_lt_um : id < uCfg.m := by have := hI.m_eq; omega
      have h1 : compRecL[8 * id + 1]'(by omega) = ge.center := by
        have := hget 1 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h4 : compRecL[8 * id + 4]'(by omega) = ge.edge := by
        have := hget 4 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h6 : compRecL[8 * id + 6]'(by omega) = ge.color := by
        have := hget 6 (by omega); rw [hslot] at this; simpa [compRecord] using this
      sep_step; sep_step; rw [h1] at hu; rcases hu.symm with rfl
      sep_step; sep_step; rw [h4] at he; rcases he.symm with rfl
      sep_step; sep_step; rw [h6] at halpha; rcases halpha.symm with rfl
      sep_step; sep_step from compRecL with hcompRecL'_len hcompRecL'_eq
      sep_step; sep_step; dsimp [UCompCfg.header] at how; subst how
      sep_step; sep_step
      sep_step; sep_step from (cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL) with
        hft1_le hfree'_len hfree'_nodup hfree'_mem hfree'_zero
      sep_step; sep_step; dsimp [UCompCfg.header] at hueHead; subst hueHead
      sep_step; sep_step; dsimp [UCompCfg.header] at huePrev; subst huePrev
      sep_step; sep_step; dsimp [UCompCfg.header] at hueNext; subst hueNext
      have hα_ltK : ge.color < uCfg.κ + 1 := by have := hI.κ_eq; have := hvalid.2.2.2; omega
      have hbuck_eq : ueBucket uCfg.m idMap id = some ge.color := by
        simp [ueBucket, hid_lt_um, hslot]
      sep_step; sep_step from (uCfg.κ + 1, uCfg.m, ueBucket uCfg.m idMap)
      sep_step; sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
      have hkeyu : 4 * ge.center + 1 < 2 ^ w := by have := hW.key_lt; omega
      have hopen : ds (3, 0) = some uCfg.dictH := hI.dictOpen
      sep_step; sep_step from (uCfg.dictH, 4 * ge.center + 1, ge.color)
      have hpres : DictPreservesNonPsi ds (Function.update ds (keyPsi ge.center ge.color) none) :=
        DictPreservesNonPsi.update_keyPsi ds ge.center ge.color none
      sep_apply coloringDS_of_preservesNonPsi hpres
      sep_step; sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
      have hu' : ge.center < (uCfg.cbarVSetCfg cCfg.n).n := hu_lt
      sep_step; sep_step from (cCfg, G, χ, Function.update ds (keyPsi ge.center ge.color) none,
        uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U) with hst'_pos hst'_neg
      have hst'_eq : st' = if ge.color ∈ (missVSetState cCfg G χ).S ge.center
          then vsetsInsertState (cbarVSetState cCfg G χ U) ge.center ge.color
          else cbarVSetState cCfg G χ U := by
        split_ifs with hm
        · exact hst'_pos hm
        · exact hst'_neg hm
      have hcomp_eq : ∀ j < cCfg.m, ∀ k < 8,
          compRecL'.getD (8 * j + k) 0 = (compRecord (Function.update idMap id none j)).getD k 0 := by
        intro j hj k hk
        rw [hcompRecL'_eq j k (by rw [hrec_len]; omega) hk]
        by_cases hji : j = id
        · subst hji; simp [compRecord]
        · simp only [hji, ↓reduceIte, Function.update_of_ne hji]
          exact hI.compRecL_eq j hj k hk
      have how_eq : ∀ e' < cCfg.m,
          (ownerL.set ge.edge 0).getD e' 0 = if e' = ge.edge then 0 else ownerL.getD e' 0 := by
        intro e' he'
        rw [List.getD_eq_getElem _ _ (by simp [how_len]; omega)]
        by_cases h : e' = ge.edge
        · subst h; simp [List.getElem_set_self]
        · simp only [h, ↓reduceIte, List.getElem_set_ne (Ne.symm h)]
          rw [List.getD_eq_getElem _ _ (by rw [how_len]; omega)]
      have hI' := hI.erase_edge hslot hft1_le hfree'_len hfree'_nodup hfree'_mem hfree'_zero
        (by rw [hcompRecL'_len, hrec_len]) hcomp_eq (by simp [how_len]) how_eq
      have hfan_eq : fanIdSet uCfg.m idMap = fanIdSet uCfg.m (Function.update idMap id none) := by
        ext j; simp only [fanIdSet, Finset.mem_filter, Finset.mem_range]
        by_cases hji : j = id
        · subst hji; simp [hslot]
        · simp [Function.update_of_ne hji]
      have hue_eq : Function.update (ueBucket uCfg.m idMap) id none =
          ueBucket uCfg.m (Function.update idMap id none) := by
        funext j
        by_cases hji : j = id
        · subst hji; simp [ueBucket]
        · simp [ueBucket, Function.update_of_ne hji]
      have hcbar_eq : st' = cbarVSetState cCfg G χ (U.erase (.edge ge)) :=
        hst'_eq.trans (cbarVSetState_erase_edge (cCfg := cCfg) (G := G) (χ := χ) hI.struct_sep hgU hu_lt)
      have hU_eq : U.erase (.edge ge) = match idMap id with | none => U | some g => U.erase g := by rw [hslot]
      rw [hfan_eq, hue_eq, hcbar_eq]
      sep_apply uCompDS_intro hI' hW
      rw [hU_eq]
      sep_step
      simp [hslot]
    · -- `k = 2`: u-fan
      have hne_none : idMap id ≠ none := by
        intro h; rw [h] at h0; simp [compRecord] at h0; omega
      have hgf_ex : ∃ gf, idMap id = some (.fan gf) := by
        cases hm : idMap id with
        | none => exact absurd hm hne_none
        | some g =>
          cases g with
          | fan gf => exact ⟨gf, rfl⟩
          | edge _ => rw [hm] at h0; simp [compRecord] at h0; omega
      obtain ⟨gf, hslot⟩ := hgf_ex
      have hgU : UComponent.fan gf ∈ U := hI.id_mem_U id (.fan gf) hslot
      have hvalid := hI.struct_sep.1 (.fan gf) hgU
      have he1_mem : gf.edge₁ ∈ G.edges := hvalid.2.2.2.2.1
      have he2_mem : gf.edge₂ ∈ G.edges := hvalid.2.2.2.2.2.2.1
      have he1_lt : gf.edge₁ < cCfg.m := by rw [hI.edges_eq] at he1_mem; exact Finset.mem_range.mp he1_mem
      have he2_lt : gf.edge₂ < cCfg.m := by rw [hI.edges_eq] at he2_mem; exact Finset.mem_range.mp he2_mem
      have hu_lt : gf.center < cCfg.n :=
        hends_lt gf.edge₁ hvalid.2.2.2.2.1 gf.center (hvalid.2.2.2.2.2.1 ▸ Sym2.mem_mk_left _ _)
      have hv_lt : gf.leaf₁ < cCfg.n :=
        hends_lt gf.edge₁ hvalid.2.2.2.2.1 gf.leaf₁ (hvalid.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)
      have hw_lt : gf.leaf₂ < cCfg.n :=
        hends_lt gf.edge₂ hvalid.2.2.2.2.2.2.1 gf.leaf₂ (hvalid.2.2.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)
      have hid_lt_fresh : id < freshId := by
        by_contra hge_f; rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
      have hid_lt_um : id < uCfg.m := by have := hI.m_eq; omega
      have h1 : compRecL[8 * id + 1]'(by omega) = gf.center := by
        have := hget 1 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h2 : compRecL[8 * id + 2]'(by omega) = gf.leaf₁ := by
        have := hget 2 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h3 : compRecL[8 * id + 3]'(by omega) = gf.leaf₂ := by
        have := hget 3 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h4 : compRecL[8 * id + 4]'(by omega) = gf.edge₁ := by
        have := hget 4 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h5 : compRecL[8 * id + 5]'(by omega) = gf.edge₂ := by
        have := hget 5 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h6 : compRecL[8 * id + 6]'(by omega) = gf.alpha := by
        have := hget 6 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h7 : compRecL[8 * id + 7]'(by omega) = gf.beta := by
        have := hget 7 (by omega); rw [hslot] at this; simpa [compRecord] using this
      sep_step
      sep_step; rw [h1] at hu; rcases hu.symm with rfl
      sep_step; rw [h2] at hv; rcases hv.symm with rfl
      sep_step; rw [h3] at hwv; rcases hwv.symm with rfl
      sep_step; rw [h4] at he1; rcases he1.symm with rfl
      sep_step; rw [h5] at he2; rcases he2.symm with rfl
      sep_step; rw [h6] at halpha; rcases halpha.symm with rfl
      sep_step; rw [h7] at hbeta; rcases hbeta.symm with rfl
      sep_step from compRecL with hcompRecL'_len hcompRecL'_eq
      sep_step; dsimp [UCompCfg.header] at how; subst how
      sep_step; sep_step
      sep_step from (cCfg, uCfg, G, U, idMap, ds, freshId, freeTop, compRecL, freeL, ownerL) with
        hft1_le hfree'_len hfree'_nodup hfree'_mem hfree'_zero
      sep_step; dsimp [UCompCfg.header] at haf; subst haf
      sep_step from (uCfg.m, fanIdSet uCfg.m idMap)
      sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
      have hkeyu : 4 * gf.center + 1 < 2 ^ w := by have := hW.key_lt; omega
      have hkeyv : 4 * gf.leaf₁ + 1 < 2 ^ w := by have := hW.key_lt; omega
      have hkeyw : 4 * gf.leaf₂ + 1 < 2 ^ w := by have := hW.key_lt; omega
      have hopen0 : ds (3, 0) = some uCfg.dictH := hI.dictOpen
      have hopen1 : Function.update ds (4 * gf.center + 1, gf.alpha) none (3, 0) = some uCfg.dictH := by
        rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen0
      have hopen2 : Function.update (Function.update ds (4 * gf.center + 1, gf.alpha) none)
          (4 * gf.leaf₁ + 1, gf.beta) none (3, 0) = some uCfg.dictH := by
        rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen1
      sep_step from (uCfg.dictH, 4 * gf.center + 1, gf.alpha)
      sep_step from (uCfg.dictH, 4 * gf.leaf₁ + 1, gf.beta)
      sep_step from (uCfg.dictH, 4 * gf.leaf₂ + 1, gf.beta)
      set ds' := Function.update
        (Function.update (Function.update ds (keyPsi gf.center gf.alpha) none)
          (keyPsi gf.leaf₁ gf.beta) none)
        (keyPsi gf.leaf₂ gf.beta) none
      have hpres : DictPreservesNonPsi ds ds' :=
        (DictPreservesNonPsi.update_keyPsi ds gf.center gf.alpha none).trans
          ((DictPreservesNonPsi.update_keyPsi _ gf.leaf₁ gf.beta none).trans
            (DictPreservesNonPsi.update_keyPsi _ gf.leaf₂ gf.beta none))
      sep_apply coloringDS_of_preservesNonPsi hpres
      sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
      have hu' : gf.center < (uCfg.cbarVSetCfg cCfg.n).n := hu_lt
      have hv' : gf.leaf₁ < (uCfg.cbarVSetCfg cCfg.n).n := hv_lt
      have hw' : gf.leaf₂ < (uCfg.cbarVSetCfg cCfg.n).n := hw_lt
      sep_step from (cCfg, G, χ, ds', uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U) with hst1_pos hst1_neg
      sep_step from (cCfg, G, χ, ds', uCfg.cbarVSetCfg cCfg.n, st') with hst2_pos hst2_neg
      sep_step from (cCfg, G, χ, ds', uCfg.cbarVSetCfg cCfg.n, st'_1) with hst3_pos hst3_neg
      have hst1_eq : st' = if gf.alpha ∈ (missVSetState cCfg G χ).S gf.center
          then vsetsInsertState (cbarVSetState cCfg G χ U) gf.center gf.alpha
          else cbarVSetState cCfg G χ U := by
        split_ifs with hm <;> [exact hst1_pos hm; exact hst1_neg hm]
      have hst2_eq : st'_1 = if gf.beta ∈ (missVSetState cCfg G χ).S gf.leaf₁
          then vsetsInsertState st' gf.leaf₁ gf.beta else st' := by
        split_ifs with hm <;> [exact hst2_pos hm; exact hst2_neg hm]
      have hst3_eq : st'_2 = if gf.beta ∈ (missVSetState cCfg G χ).S gf.leaf₂
          then vsetsInsertState st'_1 gf.leaf₂ gf.beta else st'_1 := by
        split_ifs with hm <;> [exact hst3_pos hm; exact hst3_neg hm]
      have hcomp_eq : ∀ j < cCfg.m, ∀ k < 8,
          compRecL'.getD (8 * j + k) 0 = (compRecord (Function.update idMap id none j)).getD k 0 := by
        intro j hj k hk
        rw [hcompRecL'_eq j k (by rw [hrec_len]; omega) hk]
        by_cases hji : j = id
        · subst hji; simp [compRecord]
        · simp only [hji, ↓reduceIte, Function.update_of_ne hji]
          exact hI.compRecL_eq j hj k hk
      have how_eq : ∀ e' < cCfg.m,
          ((ownerL.set gf.edge₁ 0).set gf.edge₂ 0).getD e' 0 =
            if e' = gf.edge₁ ∨ e' = gf.edge₂ then 0 else ownerL.getD e' 0 := by
        intro e' he'
        rw [List.getD_eq_getElem _ _ (by simp [how_len]; omega)]
        by_cases h2' : e' = gf.edge₂
        · subst h2'; simp [List.getElem_set_self]
        · simp only [List.getElem_set_ne (Ne.symm h2')]
          by_cases h1' : e' = gf.edge₁
          · subst h1'; simp [List.getElem_set_self]
          · simp only [h1', h2', or_self, ↓reduceIte, List.getElem_set_ne (Ne.symm h1')]
            rw [List.getD_eq_getElem _ _ (by rw [how_len]; omega)]
      have hI' := hI.erase_fan hslot hft1_le hfree'_len hfree'_nodup hfree'_mem hfree'_zero
        (by rw [hcompRecL'_len, hrec_len]) hcomp_eq (by simp [how_len]) how_eq
      have hfan_eq : (fanIdSet uCfg.m idMap).erase id =
          fanIdSet uCfg.m (Function.update idMap id none) := by
        ext j; simp only [Finset.mem_erase, fanIdSet, Finset.mem_filter, Finset.mem_range]
        by_cases hji : j = id
        · subst hji; simp
        · simp [hji]
      have hue_eq : ueBucket uCfg.m idMap = ueBucket uCfg.m (Function.update idMap id none) := by
        funext j
        by_cases hji : j = id
        · subst hji; simp [ueBucket, hslot]
        · simp [ueBucket, Function.update_of_ne hji]
      have hcbar_eq : st'_2 = cbarVSetState cCfg G χ (U.erase (.fan gf)) := by
        rw [hst3_eq, hst2_eq, hst1_eq]
        exact cbarVSetState_erase_fan (cCfg := cCfg) (G := G) (χ := χ)
          hI.struct_sep hgU hu_lt hv_lt hw_lt
      have hU_eq : U.erase (.fan gf) = match idMap id with | none => U | some g => U.erase g := by rw [hslot]
      rw [hfan_eq, hue_eq, hcbar_eq]
      sep_apply uCompDS_intro hI' hW
      rw [hU_eq]
      sep_step
      simp [hslot]

/-! ### `uDeleteEdge` and `uDeleteFan`: value-based `Delete_U(g)` wrappers -/

/-- `Delete_U(g)` for a u-edge `ge = ⟨u, v, e, alpha⟩` (Section 5.2, Section 9). Returns `1` iff
`ge ∈ U` (removing it), and `0` otherwise. -/
wram_def uDeleteEdge (fReadOwner fMatchEdge fDeleteById : ℕ) (cH, uH, u, v, e, alpha) {
  ow := fReadOwner(uH, e)
  if ow == 0 {
    return 0
  }
  m := fMatchEdge(uH, ow - 1, u, v, e, alpha)
  if m == 0 {
    return 0
  }
  r := fDeleteById(cH, uH, ow - 1)
  return r
}

/-- Specification of `uDeleteEdge`: proves Section 5.2's `EdgeGraph.IsDeleteResult U (.edge ge)`. -/
def uDeleteEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ),
    ⌜args = [cH, uH, u, v, e, alpha] ∧ e < cCfg.m⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ)
      (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
    let ge : UEdge ℕ ℕ := ⟨u, v, e, alpha⟩
    ⌜args = [cH, uH, u, v, e, alpha] ∧
      EdgeGraph.IsDeleteResult U (.edge ge) (if r = 0 then none else some U') ∧
      (r = 0 → U' = U ∧ idMap' = idMap ∧ ds' = ds) ∧
      (r = 1 → U' = U.erase (.edge ge)) ∧ (r = 0 ∨ r = 1) ∧
      DictPreservesNonPsi ds ds'⌝ *
    coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

theorem uDeleteEdge_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fReadOwner fMatchEdge fDeleteById : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uDeleteEdge fReadOwner fMatchEdge fDeleteById))
    (isPriv : ℕ → Bool)
    (hReadOwner : OMeets (rdictOracle w dp isPriv) w p fReadOwner
      (((uReadOwnerSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hMatchEdge : OMeets (rdictOracle w dp isPriv) w p fMatchEdge
      (((uSlotMatchEdgeSpec w).withCost fun _ _ => 85).toOSpec DictState))
    (hDeleteById : OMeets (rdictOracle w dp isPriv) w p fDeleteById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with he
  sep_words
  have hS : IsStructurallySeparable G cCfg.κ U := by assumption
  have hid_mem_U : ∀ id g, idMap id = some g → g ∈ U := by assumption
  set ge : UEdge ℕ ℕ := ⟨u, v, e, alpha⟩
  have hpres0 := DictPreservesNonPsi.refl ds
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with how0 how_pos how_lt
  sep_step
  · have hnotU : UComponent.edge ge ∉ U := fun hm =>
      how0.mp hcond (.edge ge) hm (by simp [ge, UComponent.edges, UEdge.edges])
    have hres : EdgeGraph.IsDeleteResult U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
      simp only [↓reduceIte]; exact ⟨fun h => absurd h hnotU, fun _ => rfl⟩
    sep_step
  · have how_gt : 0 < ow := by wr_omega
    have hid_lt : ow - 1 < cCfg.m := how_lt how_gt
    sep_step
    sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with hm1 hm01
    sep_step
    · have hnot_slot : idMap (ow - 1) ≠ some (.edge ge) := fun h => by have := hm1.mpr h; omega
      obtain ⟨h, hslot, he_in_h⟩ := (how_pos (ow - 1)).mp (by omega)
      have hhU : h ∈ U := hid_mem_U (ow - 1) h hslot
      have hne : UComponent.edge ge ≠ h := fun heq => hnot_slot (heq ▸ hslot)
      have hnotU : UComponent.edge ge ∉ U := fun hm =>
        Finset.disjoint_left.mp (hS.2.1 (.edge ge) hm h hhU hne)
          (by simp [ge, UComponent.edges, UEdge.edges]) he_in_h
      have hres : EdgeGraph.IsDeleteResult U (.edge ge) (if (0 : ℕ) = 0 then none else some U) := by
        simp only [↓reduceIte]; exact ⟨fun h => absurd h hnotU, fun _ => rfl⟩
      sep_step
    · have hslot : idMap (ow - 1) = some (.edge ge) := hm1.mp (by omega)
      have hmemU : UComponent.edge ge ∈ U := hid_mem_U (ow - 1) (.edge ge) hslot
      sep_step
      sep_step from (cCfg, uCfg, G, χ, U, idMap) with hds_none hpres hr_eq
      have hU_eq : (match idMap (ow - 1) with | none => U | some g => U.erase g) = U.erase (.edge ge) := by
        rw [hslot]
      have hr1 : r = 1 := by rw [hr_eq]; simp [hslot]
      rw [hU_eq]
      have hres : EdgeGraph.IsDeleteResult U (.edge ge) (if r = 0 then none else some (U.erase (.edge ge))) := by
        rw [hr1]; simp only [one_ne_zero, ↓reduceIte]; exact ⟨fun _ => rfl, fun hn => absurd hmemU hn⟩
      sep_step
      exact fun _ => rfl

/-- `Delete_U(g)` for a u-fan `gf = ⟨u, v, wv, e1, e2, alpha, beta⟩` (Section 5.2, Section 9).
Returns `1` iff `gf ∈ U` (removing it), and `0` otherwise. -/
wram_def uDeleteFan (fReadOwner fMatchFan fDeleteById : ℕ)
    (cH, uH, u, v, wv, e1, e2, alpha, beta) {
  ow := fReadOwner(uH, e1)
  if ow == 0 {
    return 0
  }
  m := fMatchFan(uH, ow - 1, u, v, wv, e1, e2, alpha, beta)
  if m == 0 {
    return 0
  }
  r := fDeleteById(cH, uH, ow - 1)
  return r
}

/-- Specification of `uDeleteFan`: proves Section 5.2's `EdgeGraph.IsDeleteResult U (.fan gf)`. -/
def uDeleteFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ),
    ⌜args = [cH, uH, u, v, wv, e1, e2, alpha, beta] ∧ e1 < cCfg.m⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ)
      (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
    let gf : UFan ℕ ℕ := ⟨u, v, wv, e1, e2, alpha, beta⟩
    ⌜args = [cH, uH, u, v, wv, e1, e2, alpha, beta] ∧
      EdgeGraph.IsDeleteResult U (.fan gf) (if r = 0 then none else some U') ∧
      (r = 0 → U' = U ∧ idMap' = idMap ∧ ds' = ds) ∧
      (r = 1 → U' = U.erase (.fan gf)) ∧ (r = 0 ∨ r = 1) ∧
      DictPreservesNonPsi ds ds'⌝ *
    coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

theorem uDeleteFan_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fReadOwner fMatchFan fDeleteById : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uDeleteFan fReadOwner fMatchFan fDeleteById))
    (isPriv : ℕ → Bool)
    (hReadOwner : OMeets (rdictOracle w dp isPriv) w p fReadOwner
      (((uReadOwnerSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hMatchFan : OMeets (rdictOracle w dp isPriv) w p fMatchFan
      (((uSlotMatchFanSpec w).withCost fun _ _ => 130).toOSpec DictState))
    (hDeleteById : OMeets (rdictOracle w dp isPriv) w p fDeleteById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uDeleteFanSpec w).withCost fun _ _ => 1570) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with he1
  sep_words
  have hS : IsStructurallySeparable G cCfg.κ U := by assumption
  have hid_mem_U : ∀ id g, idMap id = some g → g ∈ U := by assumption
  set gf : UFan ℕ ℕ := ⟨u, v, wv, e1, e2, alpha, beta⟩
  have hpres0 := DictPreservesNonPsi.refl ds
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with how0 how_pos how_lt
  sep_step
  · have hnotU : UComponent.fan gf ∉ U := fun hm =>
      how0.mp hcond (.fan gf) hm (by simp [gf, UComponent.edges, UFan.edges])
    have hres : EdgeGraph.IsDeleteResult U (.fan gf) (if (0 : ℕ) = 0 then none else some U) := by
      simp only [↓reduceIte]; exact ⟨fun h => absurd h hnotU, fun _ => rfl⟩
    sep_step
  · have how_gt : 0 < ow := by wr_omega
    have hid_lt : ow - 1 < cCfg.m := how_lt how_gt
    sep_step
    sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with hm1 hm01
    sep_step
    · have hnot_slot : idMap (ow - 1) ≠ some (.fan gf) := fun h => by have := hm1.mpr h; omega
      obtain ⟨h, hslot, he_in_h⟩ := (how_pos (ow - 1)).mp (by omega)
      have hhU : h ∈ U := hid_mem_U (ow - 1) h hslot
      have hne : UComponent.fan gf ≠ h := fun heq => hnot_slot (heq ▸ hslot)
      have hnotU : UComponent.fan gf ∉ U := fun hm =>
        Finset.disjoint_left.mp (hS.2.1 (.fan gf) hm h hhU hne)
          (by simp [gf, UComponent.edges, UFan.edges]) he_in_h
      have hres : EdgeGraph.IsDeleteResult U (.fan gf) (if (0 : ℕ) = 0 then none else some U) := by
        simp only [↓reduceIte]; exact ⟨fun h => absurd h hnotU, fun _ => rfl⟩
      sep_step
    · have hslot : idMap (ow - 1) = some (.fan gf) := hm1.mp (by omega)
      have hmemU : UComponent.fan gf ∈ U := hid_mem_U (ow - 1) (.fan gf) hslot
      sep_step
      sep_step from (cCfg, uCfg, G, χ, U, idMap) with hds_none hpres hr_eq
      have hU_eq : (match idMap (ow - 1) with | none => U | some g => U.erase g) = U.erase (.fan gf) := by
        rw [hslot]
      have hr1 : r = 1 := by rw [hr_eq]; simp [hslot]
      rw [hU_eq]
      have hres : EdgeGraph.IsDeleteResult U (.fan gf) (if r = 0 then none else some (U.erase (.fan gf))) := by
        rw [hr1]; simp only [one_ne_zero, ↓reduceIte]; exact ⟨fun _ => rfl, fun hn => absurd hmemU hn⟩
      sep_step
      exact fun _ => rfl

end Vizing.DS9
