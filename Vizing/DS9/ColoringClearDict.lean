module

public import Vizing.DS9.ColoringSet

/-!
# Section 9 coloring data structure: `O(m')` tag-0 dictionary clear (`colClearDict`)

Deletes every tag-0 (`φ'`) key belonging to `ColoringDS` from the shared dictionary in `O(m')`
oracle steps, preserving all non-tag-0 entries (tags `1`, `2`, and bookkeeping tag `3`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-- Delete all tag-0 (`φ'`) keys of `ColoringDS` from the shared dictionary in `O(m')` oracle
time, preserving all keys with tags `1`, `2`, and `3`. -/
wram_def colClearDict (fDictDel : ℕ) (cH) {
  m := mem[cH + 1]
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  phiArr := mem[cH + 9]
  D := mem[cH + 15]
  for j in 0 .. m {
    c := mem[phiArr + j]
    if 0 < c {
      u := mem[uArr + j]
      v := mem[vArr + j]
      ku := 4 * u
      kv := 4 * v
      r := fDictDel(D, ku, c)
      r := fDictDel(D, kv, c)
    }
  }
  return 0
}

/-- Specification of `colClearDict`: removes every tag-0 key from `ds` while preserving all
non-tag-0 keys (`DictPreservesNonPhi ds ds'`), in `O(m')` oracle time. -/
def colClearDictSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cfg, G, χ, uL, vL, phiL, actLen) args ds => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧
      G.edges = Finset.range cfg.m ∧ G.IsPartialColoring cfg.κ χ ∧
      uL.length = cfg.m ∧ vL.length = cfg.m ∧ phiL.length = cfg.m ∧
      (∀ e < cfg.m, uL.getD e 0 < cfg.n ∧ vL.getD e 0 < cfg.n ∧
        G.ends e = s(uL.getD e 0, vL.getD e 0) ∧ phiL.getD e 0 = (χ e).getD 0) ∧
      PhiDictInv G χ ds ∧ ds (3, 0) = some cfg.dictH ∧
      ColoringWordOk w cfg⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL * Assn.list cfg.vArr vL * Assn.list cfg.phiArr phiL
  post := fun (cfg, _, _, uL, vL, phiL, actLen) args ds v ds' => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ v = 0 ∧
      DictPreservesNonPhi ds ds' ∧ (∀ k, k.1 % 4 = 0 → ds' k = none)⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL * Assn.list cfg.vArr vL * Assn.list cfg.phiArr phiL

def phiDictSuffix (ds0 : DictState) (j : ℕ) : DictState :=
  fun k => if k.1 % 4 = 0 then
    match ds0 k with
    | some e => if j ≤ e then some e else none
    | none => none
  else ds0 k

theorem phiDictSuffix_zero (ds0 : DictState) :
    phiDictSuffix ds0 0 = ds0 := by
  funext k; unfold phiDictSuffix
  by_cases h : k.1 % 4 = 0
  · simp only [h, ↓reduceIte]; cases ds0 k <;> simp
  · simp [h]

theorem phiDictSuffix_preserves (ds0 : DictState) (j : ℕ) :
    DictPreservesNonPhi ds0 (phiDictSuffix ds0 j) := by
  intro k hk; unfold phiDictSuffix; simp [hk]

theorem phiDictSuffix_full {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds0 : DictState}
    (hE : G.edges = Finset.range cfg.m) (hphi : PhiDictInv G χ ds0) :
    ∀ k, k.1 % 4 = 0 → phiDictSuffix ds0 cfg.m k = none := by
  intro k hk
  unfold phiDictSuffix
  simp only [hk, ↓reduceIte]
  cases hds : ds0 k with
  | none => rfl
  | some e =>
    have hk_eq : k = keyPhi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPhi]; omega) rfl
    rw [hk_eq] at hds
    have heE : e ∈ G.edges := ((hphi (k.1 / 4) k.2).1 e hds).1
    have he_lt : e < cfg.m := Finset.mem_range.mp (hE ▸ heE)
    simp [Nat.not_le.mpr he_lt]

theorem phiDictSuffix_step_none {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {ds0 : DictState} {j : ℕ}
    (hphi : PhiDictInv G χ ds0) (hchi : χ j = none) :
    phiDictSuffix ds0 j = phiDictSuffix ds0 (j + 1) := by
  funext k; unfold phiDictSuffix
  by_cases hk : k.1 % 4 = 0
  · simp only [hk, ↓reduceIte]
    cases hds : ds0 k with
    | none => rfl
    | some e =>
      have hej : e ≠ j := by
        rintro rfl
        have hk_eq : k = keyPhi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPhi]; omega) rfl
        rw [hk_eq] at hds
        have hc := ((hphi (k.1 / 4) k.2).1 e hds).2.2
        rw [hchi] at hc; cases hc
      have hiff : j ≤ e ↔ j + 1 ≤ e := by omega
      simp [hiff]
  · simp [hk]

private theorem phiDict_eq_of_mem {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {ds0 : DictState} {j x c : ℕ}
    (hproper : G.IsPartialColoring κ χ) (hphi : PhiDictInv G χ ds0)
    (hjE : j ∈ G.edges) (hxj : x ∈ G.ends j) (hchi : χ j = some c) :
    ds0 (keyPhi x c) = some j := by
  cases hds : ds0 (keyPhi x c) with
  | none => exact absurd hchi ((hphi x c).2 hds j hjE hxj)
  | some e' =>
    obtain ⟨he'E, hxe', hce'⟩ := (hphi x c).1 e' hds
    by_contra hne
    have he'ne : e' ≠ j := fun h => hne (by rw [h])
    exact hproper.2 e' he'E j hjE he'ne ⟨x, hxe', hxj⟩ c hce' hchi

theorem phiDictSuffix_step_some {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {ds0 : DictState} {j u v c : ℕ}
    (hproper : G.IsPartialColoring κ χ) (hphi : PhiDictInv G χ ds0)
    (hjE : j ∈ G.edges) (hend : G.ends j = s(u, v)) (hchi : χ j = some c) :
    Function.update (Function.update (phiDictSuffix ds0 j) (keyPhi u c) none) (keyPhi v c) none =
      phiDictSuffix ds0 (j + 1) := by
  funext k
  by_cases hkv : k = keyPhi v c
  · subst hkv
    simp only [Function.update_self, phiDictSuffix, keyPhi_fst_mod, ↓reduceIte]
    have hds : ds0 (keyPhi v c) = some j :=
      phiDict_eq_of_mem hproper hphi hjE (hend ▸ Sym2.mem_mk_right u v) hchi
    simp [hds]
  · rw [Function.update_of_ne hkv]
    by_cases hku : k = keyPhi u c
    · subst hku
      simp only [Function.update_self, phiDictSuffix, keyPhi_fst_mod, ↓reduceIte]
      have hds : ds0 (keyPhi u c) = some j :=
        phiDict_eq_of_mem hproper hphi hjE (hend ▸ Sym2.mem_mk_left u v) hchi
      simp [hds]
    · rw [Function.update_of_ne hku]
      unfold phiDictSuffix
      by_cases hk : k.1 % 4 = 0
      · simp only [hk, ↓reduceIte]
        cases hds : ds0 k with
        | none => rfl
        | some e =>
          have hej : e ≠ j := by
            rintro rfl
            have hk_eq : k = keyPhi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPhi]; omega) rfl
            rw [hk_eq] at hds
            obtain ⟨_, hmem, hc'⟩ := (hphi (k.1 / 4) k.2).1 e hds
            have hceq : k.2 = c := Option.some.inj (hc'.symm.trans hchi)
            rw [hend, Sym2.mem_iff] at hmem
            rcases hmem with hx | hx
            · exact hku (hk_eq.trans (by rw [hx, hceq]))
            · exact hkv (hk_eq.trans (by rw [hx, hceq]))
          have hiff : j ≤ e ↔ j + 1 ≤ e := by omega
          simp [hiff]
      · simp [hk]

theorem colClearDict_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colClearDict dp.fDelete))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colClearDictSpec w).withCost fun x _ => 65 * x.1.m + 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ, uL, vL, phiL, actLen⟩ with
    hE hproper hul hvl hpl hends hphi hopen hW
  sep_words
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  have hds0 : ds = phiDictSuffix ds 0 := (phiDictSuffix_zero ds).symm
  sep_for (fun j (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH,
        j, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2],
      phiDictSuffix ds j, j ≤ cfg.m, 50 * (cfg.m - j) + 12,
      [Assn.list cH (cfg.header actLen),
        Assn.list cfg.uArr uL, Assn.list cfg.vArr vL, Assn.list cfg.phiArr phiL]⟩)
    with ⟨c0, u0, v0, ku0, kv0, r0⟩
  · have hcj : phiL[j]'(by wr_omega) = (χ j).getD 0 := by
      have := (hends j hhi).2.2.2; rwa [List.getD_eq_getElem phiL 0 (by wr_omega)] at this
    sep_step; rw [hcj]
    sep_step
    · set cj := (χ j).getD 0 with hcj_def
      have hchi : χ j = some cj := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c, hc⟩
        · simp [hcj_def, h0] at hcond
        · simp [hcj_def, hc]
      have hjE : j ∈ G.edges := hE ▸ Finset.mem_range.mpr hhi
      have hcj_le : cj ≤ cfg.κ := (hproper.color_bounds hjE hchi).2
      have hcj_lt : cj < 2 ^ w := by have := hW.κ_lt; wr_omega
      obtain ⟨hu_lt, hv_lt, hend_j, _⟩ := hends j hhi
      have hue : ∀ h, uL[j]'h = uL.getD j 0 := fun h => (List.getD_eq_getElem uL 0 h).symm
      have hve : ∀ h, vL[j]'h = vL.getD j 0 := fun h => (List.getD_eq_getElem vL 0 h).symm
      have h4u_lt : 4 * uL.getD j 0 < 2 ^ w := by have := hW.key_lt; wr_omega
      have h4v_lt : 4 * vL.getD j 0 < 2 ^ w := by have := hW.key_lt; wr_omega
      have hopen_j : phiDictSuffix ds j (3, 0) = some cfg.dictH := by
        rw [(phiDictSuffix_preserves ds j).eq_dictHandle]; exact hopen
      have hopen_j' : Function.update (phiDictSuffix ds j) (keyPhi (uL.getD j 0) cj) none (3, 0) =
          some cfg.dictH := by
        rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp [keyPhi] at this; omega)]
        exact hopen_j
      sep_step; sep_step
      simp only [hue, hve]
      sep_step; sep_step
      sep_step from (cfg.dictH, 4 * uL.getD j 0, cj)
      sep_step from (cfg.dictH, 4 * vL.getD j 0, cj)
      have hstep := phiDictSuffix_step_some hproper hphi hjE hend_j hchi
      change Function.update (Function.update (phiDictSuffix ds j) (4 * uL.getD j 0, cj) none)
        (4 * vL.getD j 0, cj) none = phiDictSuffix ds (j + 1) at hstep
      exact h_1.trans hstep
    · have hchi_none : χ j = none := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c, hc⟩
        · exact h0
        · have := (hproper.color_bounds (hE ▸ Finset.mem_range.mpr hhi) hc).1
          simp [hc] at hcond; omega
      rw [phiDictSuffix_step_none hphi hchi_none]
      sep_run
  · have hpres := phiDictSuffix_preserves ds cfg.m
    have hnone := phiDictSuffix_full hE hphi
    sep_run

end Vizing.DS9
