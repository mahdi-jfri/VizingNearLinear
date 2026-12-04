module

public import Vizing.DS9.UCompDef

/-!
# Section 9 u-component data structure: `O(m')` tag-1 dictionary clear (`uClearDict`)

Deletes every tag-1 (`ψ`) key belonging to `UCompDS` from the shared dictionary in `O(m')`
oracle steps, preserving all non-tag-1 entries (tags `0`, `2`, and bookkeeping tag `3`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-- Delete all tag-1 (`ψ`) keys of `UCompDS` from the shared dictionary in `O(m')` oracle time,
preserving all keys with tags `0`, `2`, and `3`. -/
wram_def uClearDict (fDictDel : ℕ) (uH) {
  freshId := mem[uH]
  compRec := mem[uH + 2]
  D := mem[uH + 12]
  for id in 0 .. freshId {
    base := compRec + 8 * id
    k := mem[base]
    if k == 1 {
      u := mem[base + 1]
      alpha := mem[base + 6]
      r := fDictDel(D, 4 * u + 1, alpha)
    } else {
      if k == 2 {
        u := mem[base + 1]
        v := mem[base + 2]
        wv := mem[base + 3]
        alpha := mem[base + 6]
        beta := mem[base + 7]
        r := fDictDel(D, 4 * u + 1, alpha)
        r := fDictDel(D, 4 * v + 1, beta)
        r := fDictDel(D, 4 * wv + 1, beta)
      }
    }
  }
  return 0
}

/-- Specification of `uClearDict`: removes every tag-1 key from `ds` while preserving all
non-tag-1 keys (`DictPreservesNonPsi ds ds'`), in `O(m')` oracle time. -/
def uClearDictSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, U, idMap, freshId, freeTop, compRecL, freeL, ownerL) args ds =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧
      UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
      UCompWordOk w cCfg uCfg⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.compRec compRecL
  post := fun (_, uCfg, _, _, _, freshId, freeTop, compRecL, _, _) args ds v ds' =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ v = 0 ∧
      DictPreservesNonPsi ds ds' ∧ (∀ k, k.1 % 4 = 1 → ds' k = none)⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.compRec compRecL

def psiDictSuffix (ds0 : DictState) (j : ℕ) : DictState :=
  fun k => if k.1 % 4 = 1 then
    match ds0 k with
    | some id => if j ≤ id then some id else none
    | none => none
  else ds0 k

theorem psiDictSuffix_zero (ds0 : DictState) :
    psiDictSuffix ds0 0 = ds0 := by
  funext k; unfold psiDictSuffix
  by_cases h : k.1 % 4 = 1
  · simp only [h, ↓reduceIte]; cases ds0 k <;> simp
  · simp [h]

theorem psiDictSuffix_preserves (ds0 : DictState) (j : ℕ) :
    DictPreservesNonPsi ds0 (psiDictSuffix ds0 j) := by
  intro k hk; unfold psiDictSuffix; simp [hk]

theorem psiDictSuffix_full {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds0 freshId freeTop compRecL freeL ownerL) :
    ∀ k, k.1 % 4 = 1 → psiDictSuffix ds0 freshId k = none := by
  intro k hk
  unfold psiDictSuffix
  simp only [hk, ↓reduceIte]
  cases hds : ds0 k with
  | none => rfl
  | some id =>
    have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
    rw [hk_eq] at hds
    obtain ⟨g, hslot, _⟩ := (hI.psiDict (k.1 / 4) k.2).1 id hds
    have hid_lt : id < freshId := by
      by_contra hge
      rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
    simp [Nat.not_le.mpr hid_lt]

private theorem psiDict_eq_of_colorAt {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id x c : ℕ} {compRecL freeL ownerL : List ℕ} {g : UComponent ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds0 freshId freeTop compRecL freeL ownerL)
    (hslot : idMap id = some g) (hgc : g.colorAt x = some c) :
    ds0 (keyPsi x c) = some id := by
  cases hds : ds0 (keyPsi x c) with
  | none => exact absurd hgc ((hI.psiDict x c).2 hds id g hslot)
  | some id' =>
    obtain ⟨g', hslot', hg'c⟩ := (hI.psiDict x c).1 id' hds
    have hgeq : g' = g :=
      hI.struct_sep.2.2 x g' (hI.id_mem_U id' g' hslot') g (hI.id_mem_U id g hslot) c hg'c hgc
    rw [hI.id_inj id' id g (hgeq ▸ hslot') hslot]

theorem psiDictSuffix_step_none {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds0 freshId freeTop compRecL freeL ownerL)
    (hslot : idMap id = none) :
    psiDictSuffix ds0 id = psiDictSuffix ds0 (id + 1) := by
  funext k; unfold psiDictSuffix
  by_cases hk : k.1 % 4 = 1
  · simp only [hk, ↓reduceIte]
    cases hds : ds0 k with
    | none => rfl
    | some j =>
      have hji : j ≠ id := by
        rintro rfl
        have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
        rw [hk_eq] at hds
        obtain ⟨g, hsm, _⟩ := (hI.psiDict (k.1 / 4) k.2).1 j hds
        rw [hslot] at hsm; cases hsm
      have hiff : id ≤ j ↔ id + 1 ≤ j := by omega
      simp [hiff]
  · simp [hk]

theorem psiDictSuffix_step_edge {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id : ℕ} {compRecL freeL ownerL : List ℕ} {ge : UEdge ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds0 freshId freeTop compRecL freeL ownerL)
    (hslot : idMap id = some (.edge ge)) :
    Function.update (psiDictSuffix ds0 id) (keyPsi ge.center ge.color) none =
      psiDictSuffix ds0 (id + 1) := by
  funext k
  by_cases hku : k = keyPsi ge.center ge.color
  · subst hku
    simp only [Function.update_self, psiDictSuffix, keyPsi_fst_mod, ↓reduceIte]
    have hds := psiDict_eq_of_colorAt (x := ge.center) (c := ge.color) hI hslot
      (by simp [UComponent.colorAt, UEdge.colorAt])
    simp [hds]
  · rw [Function.update_of_ne hku]
    unfold psiDictSuffix
    by_cases hk : k.1 % 4 = 1
    · simp only [hk, ↓reduceIte]
      cases hds : ds0 k with
      | none => rfl
      | some j =>
        have hji : j ≠ id := by
          rintro rfl
          have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
          rw [hk_eq] at hds
          obtain ⟨g, hsm, hgc⟩ := (hI.psiDict (k.1 / 4) k.2).1 j hds
          rw [hslot] at hsm; rcases Option.some.inj hsm with rfl
          simp only [UComponent.colorAt, UEdge.colorAt] at hgc
          split_ifs at hgc with h1
          have h2 := Option.some.inj hgc
          exact hku (hk_eq.trans (by rw [h1, h2]))
        have hiff : id ≤ j ↔ id + 1 ≤ j := by omega
        simp [hiff]
    · simp [hk]

theorem psiDictSuffix_step_fan {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id : ℕ} {compRecL freeL ownerL : List ℕ} {gf : UFan ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds0 freshId freeTop compRecL freeL ownerL)
    (hslot : idMap id = some (.fan gf)) :
    Function.update (Function.update (Function.update (psiDictSuffix ds0 id)
      (keyPsi gf.center gf.alpha) none)
      (keyPsi gf.leaf₁ gf.beta) none)
      (keyPsi gf.leaf₂ gf.beta) none =
      psiDictSuffix ds0 (id + 1) := by
  have hvalid := hI.struct_sep.1 (.fan gf) (hI.id_mem_U id (.fan gf) hslot)
  have huv := hvalid.1; have huw := hvalid.2.1
  funext k
  by_cases hkw : k = keyPsi gf.leaf₂ gf.beta
  · subst hkw
    simp only [Function.update_self, psiDictSuffix, keyPsi_fst_mod, ↓reduceIte]
    have hds := psiDict_eq_of_colorAt (x := gf.leaf₂) (c := gf.beta) hI hslot
      (by simp [UComponent.colorAt, UFan.colorAt, huw.symm])
    simp [hds]
  · rw [Function.update_of_ne hkw]
    by_cases hkv : k = keyPsi gf.leaf₁ gf.beta
    · subst hkv
      simp only [Function.update_self, psiDictSuffix, keyPsi_fst_mod, ↓reduceIte]
      have hds := psiDict_eq_of_colorAt (x := gf.leaf₁) (c := gf.beta) hI hslot
        (by simp [UComponent.colorAt, UFan.colorAt, huv.symm])
      simp [hds]
    · rw [Function.update_of_ne hkv]
      by_cases hku : k = keyPsi gf.center gf.alpha
      · subst hku
        simp only [Function.update_self, psiDictSuffix, keyPsi_fst_mod, ↓reduceIte]
        have hds := psiDict_eq_of_colorAt (x := gf.center) (c := gf.alpha) hI hslot
          (by simp [UComponent.colorAt, UFan.colorAt])
        simp [hds]
      · rw [Function.update_of_ne hku]
        unfold psiDictSuffix
        by_cases hk : k.1 % 4 = 1
        · simp only [hk, ↓reduceIte]
          cases hds : ds0 k with
          | none => rfl
          | some j =>
            have hji : j ≠ id := by
              rintro rfl
              have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
              rw [hk_eq] at hds
              obtain ⟨g, hsm, hgc⟩ := (hI.psiDict (k.1 / 4) k.2).1 j hds
              rw [hslot] at hsm; rcases Option.some.inj hsm with rfl
              simp only [UComponent.colorAt, UFan.colorAt] at hgc
              split_ifs at hgc with h1 h2
              · have hc := Option.some.inj hgc
                exact hku (hk_eq.trans (by rw [h1, hc]))
              · have hc := Option.some.inj hgc
                rcases h2 with h2 | h2
                · exact hkv (hk_eq.trans (by rw [h2, hc]))
                · exact hkw (hk_eq.trans (by rw [h2, hc]))
            have hiff : id ≤ j ↔ id + 1 ≤ j := by omega
            simp [hiff]
        · simp [hk]

theorem uClearDict_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uClearDict dp.fDelete))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uClearDictSpec w).withCost fun x _ => 110 * x.1.m + 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, U, idMap, fr0, freeTop, compRecL, freeL, ownerL⟩ with hI hW
  sep_words
  have hfresh_le := hI.fresh_le
  have hrec_len := hI.compRecL_len
  sep_step; dsimp [UCompCfg.header] at hfreshId; subst hfreshId
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step; dsimp [UCompCfg.header] at hD; subst hD
  have hds0 : ds = psiDictSuffix ds 0 := (psiDictSuffix_zero ds).symm
  sep_for (fun id (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[uH, freshId, uCfg.compRec, uCfg.dictH, id,
        s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2],
      psiDictSuffix ds id, id ≤ freshId, 95 * (freshId - id) + 12,
      [Assn.list uH (uCfg.header freshId freeTop),
        Assn.list uCfg.compRec compRecL]⟩)
    with ⟨base0, k0, u0, alpha0, r0, v0, wv0, beta0⟩
  · have hid_lt : id < cCfg.m := lt_of_lt_of_le hhi hfresh_le
    have hget : ∀ j (hj : j < 8), compRecL[8 * id + j]'(by omega) = (compRecord (idMap id)).getD j 0 := by
      intro j hj
      have := hI.compRecL_eq id hid_lt j hj
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have h0 : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
      simpa using hget 0 (by omega)
    have hopen_id : psiDictSuffix ds id (3, 0) = some uCfg.dictH :=
      (psiDictSuffix_preserves ds id).eq_dictHandle.trans hI.dictOpen
    sep_step; subst hbase
    sep_step; subst hk
    sep_step
    · -- `k == 1`: u-edge
      have hge_ex : ∃ ge, idMap id = some (.edge ge) := by
        cases hm : idMap id with
        | none => rw [hm] at h0; simp [compRecord] at h0; omega
        | some g =>
          cases g with
          | edge ge => exact ⟨ge, rfl⟩
          | fan _ => rw [hm] at h0; simp [compRecord] at h0; omega
      obtain ⟨ge, hslot⟩ := hge_ex
      have hvalid := hI.struct_sep.1 (.edge ge) (hI.id_mem_U id (.edge ge) hslot)
      have hu_lt : ge.center < cCfg.n :=
        hI.ends_lt ge.edge hvalid.1 ge.center (hvalid.2.1 ▸ Sym2.mem_mk_left _ _)
      have hkeyu : 4 * ge.center + 1 < 2 ^ w := by have := hW.key_lt; omega
      have hα_lt : ge.color < 2 ^ w := by have := hvalid.2.2.2; have := hI.κ_eq; have := hW.κ_lt; omega
      have h1 : compRecL[8 * id + 1]'(by omega) = ge.center := by
        have := hget 1 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h6 : compRecL[8 * id + 6]'(by omega) = ge.color := by
        have := hget 6 (by omega); rw [hslot] at this; simpa [compRecord] using this
      sep_step; rw [h1] at hu; rcases hu.symm with rfl
      sep_step; rw [h6] at halpha; rcases halpha.symm with rfl
      sep_step from (uCfg.dictH, 4 * ge.center + 1, ge.color)
      have hstep := psiDictSuffix_step_edge hI hslot
      change Function.update (psiDictSuffix ds id) (4 * ge.center + 1, ge.color) none =
        psiDictSuffix ds (id + 1) at hstep
      exact h_1.trans hstep
    · -- `k ≠ 1`
      sep_step
      · -- `k == 2`: u-fan
        have hgf_ex : ∃ gf, idMap id = some (.fan gf) := by
          cases hm : idMap id with
          | none => rw [hm] at h0; simp [compRecord] at h0; omega
          | some g =>
            cases g with
            | fan gf => exact ⟨gf, rfl⟩
            | edge _ => rw [hm] at h0; simp [compRecord] at h0; omega
        obtain ⟨gf, hslot⟩ := hgf_ex
        have hvalid := hI.struct_sep.1 (.fan gf) (hI.id_mem_U id (.fan gf) hslot)
        have hu_lt : gf.center < cCfg.n :=
          hI.ends_lt gf.edge₁ hvalid.2.2.2.2.1 gf.center (hvalid.2.2.2.2.2.1 ▸ Sym2.mem_mk_left _ _)
        have hv_lt : gf.leaf₁ < cCfg.n :=
          hI.ends_lt gf.edge₁ hvalid.2.2.2.2.1 gf.leaf₁ (hvalid.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)
        have hw_lt : gf.leaf₂ < cCfg.n :=
          hI.ends_lt gf.edge₂ hvalid.2.2.2.2.2.2.1 gf.leaf₂ (hvalid.2.2.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)
        have hkeyu : 4 * gf.center + 1 < 2 ^ w := by have := hW.key_lt; omega
        have hkeyv : 4 * gf.leaf₁ + 1 < 2 ^ w := by have := hW.key_lt; omega
        have hkeyw : 4 * gf.leaf₂ + 1 < 2 ^ w := by have := hW.key_lt; omega
        have hα_lt : gf.alpha < 2 ^ w := by
          have := hvalid.2.2.2.2.2.2.2.2.2.1; have := hI.κ_eq; have := hW.κ_lt; omega
        have hβ_lt : gf.beta < 2 ^ w := by
          have := hvalid.2.2.2.2.2.2.2.2.2.2.2; have := hI.κ_eq; have := hW.κ_lt; omega
        have hopen1 : Function.update (psiDictSuffix ds id) (4 * gf.center + 1, gf.alpha) none (3, 0) =
            some uCfg.dictH := by
          rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen_id
        have hopen2 : Function.update (Function.update (psiDictSuffix ds id)
            (4 * gf.center + 1, gf.alpha) none) (4 * gf.leaf₁ + 1, gf.beta) none (3, 0) =
            some uCfg.dictH := by
          rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen1
        have h1 : compRecL[8 * id + 1]'(by omega) = gf.center := by
          have := hget 1 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h2 : compRecL[8 * id + 2]'(by omega) = gf.leaf₁ := by
          have := hget 2 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h3 : compRecL[8 * id + 3]'(by omega) = gf.leaf₂ := by
          have := hget 3 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h6 : compRecL[8 * id + 6]'(by omega) = gf.alpha := by
          have := hget 6 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h7 : compRecL[8 * id + 7]'(by omega) = gf.beta := by
          have := hget 7 (by omega); rw [hslot] at this; simpa [compRecord] using this
        sep_step; rw [h1] at hu; rcases hu.symm with rfl
        sep_step; rw [h2] at hv; rcases hv.symm with rfl
        sep_step; rw [h3] at hwv; rcases hwv.symm with rfl
        sep_step; rw [h6] at halpha; rcases halpha.symm with rfl
        sep_step; rw [h7] at hbeta; rcases hbeta.symm with rfl
        sep_step from (uCfg.dictH, 4 * gf.center + 1, gf.alpha)
        sep_step from (uCfg.dictH, 4 * gf.leaf₁ + 1, gf.beta)
        sep_step from (uCfg.dictH, 4 * gf.leaf₂ + 1, gf.beta)
        have hstep := psiDictSuffix_step_fan hI hslot
        change Function.update (Function.update (Function.update (psiDictSuffix ds id)
          (4 * gf.center + 1, gf.alpha) none)
          (4 * gf.leaf₁ + 1, gf.beta) none)
          (4 * gf.leaf₂ + 1, gf.beta) none = psiDictSuffix ds (id + 1) at hstep
        exact h_1.trans hstep
      · -- `k = 0`: empty slot
        have hslot : idMap id = none := by
          cases hm : idMap id with
          | none => rfl
          | some g => cases g <;> (rw [hm] at h0; simp [compRecord] at h0; omega)
        rw [psiDictSuffix_step_none hI hslot]
        sep_run
  · have hpres := psiDictSuffix_preserves ds freshId
    have hnone := psiDictSuffix_full hI
    sep_run

end Vizing.DS9
