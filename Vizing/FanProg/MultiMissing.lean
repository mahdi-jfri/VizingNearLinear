module

public import Vizing.DS9.UCompMulti
public import WordRAM.Syntax

/-!
# Multigraph `O(μ)` missing colors on `ColoringDS` (`colMultiMissingColors`)

Provides the `ColoringDS`-only counterpart of `uMultiMissingColors` (`Vizing/DS9/UCompMulti.lean`)
for Lemma A.3 (`multiVizingFanProg`, without a separable collection `U`):

* `colCopyFirstMiss (fCopyFirst) (cH, x, k, dst)`: reads `missH = mem[cH + 14]` and copies `k`
  distinct colors from `miss_χ(x) ∩ [cap(x)]` in `O(k + 1)` time (`MeetsPriv`).
* `colMultiScanLow (fLookup) (D, x, mu, d, dst)`: scans `c = 1 .. d + mu` for `mu` colors absent
  from `φ'_x` in `O(d + mu + 1)` oracle time (`OMeets`).
* `colMultiMissingColors`: returns `mu` distinct colors in `miss_χ(x)` into `dst[0 .. mu - 1]`
  in `140 * mu + 180` (`O(mu + 1)`) oracle steps (`OMeets`), requiring only `coloringDS` in
  `PaletteMode.multi`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `colCopyFirstMiss`: copy `k` distinct colors from `missSet` in `O(k + 1)` time -/

/-- Copy `k` distinct colors from `missSet(x)` of `ColoringDS` into `dst[0 .. k - 1]` in
`O(k + 1)` time. -/
wram_def colCopyFirstMiss (fCopyFirst : ℕ) (cH, x, k, dst) {
  missH := mem[cH + 14]
  r := fCopyFirst(missH, x, k, dst)
  return 0
}

/-- Specification of `colCopyFirstMiss`. -/
def colCopyFirstMissSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × ℕ × ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, ds, x, k, dstL) args => ⨆ (cH : ℕ) (dst : ℕ),
    ⌜args = [cH, x, k, dst] ∧ x ∈ activeVerts G cCfg.n ∧
      k ≤ ((missVSetState cCfg G χ).S x).card ∧ dstL.length = k⌝ *
    coloringDS w cH cCfg G χ ds * Assn.list dst dstL
  post := fun (cCfg, G, χ, ds, x, k, _) args v => ⨆ (cH : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [cH, x, k, dst] ∧ v = 0 ∧ outL.length = k ∧ outL.Nodup ∧
      (∀ c ∈ outL, c ∈ (missVSetState cCfg G χ).S x)⌝ *
    coloringDS w cH cCfg G χ ds * Assn.list dst outL

theorem colCopyFirstMiss_meetsPriv {w : ℕ} {p : Program} {f fCopyFirst : ℕ} (hw : 14 < 2 ^ w)
    (hp : p.procs[f]? = some (colCopyFirstMiss fCopyFirst))
    (hCopy : MeetsPriv w p fCopyFirst (vsetsCopyFirstSpec.withCost fun x _ => 40 * x.2.2.2.1 + 60)) :
    MeetsPriv w p f ((colCopyFirstMissSpec w).withCost fun x _ => 40 * x.2.2.2.2.2.1 + 90) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCopy' := hCopy isPriv
  sep_enter ⟨cCfg, G, χ, ds, x, k, dstL⟩ with hxA hk hdst_len
  sep_words
  sep_apply coloringDS_eq w cH cCfg G χ ds
  have hG : ColoringGraphInv cCfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cCfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cCfg := h_2
  have hxT : x ∈ (missVSetState cCfg G χ).T := hxA
  sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
  sep_step from (cCfg.missVSetCfg, missVSetState cCfg G χ, x, k, dstL) with hlen hnd hmem
  sep_apply coloringDS_intro hG hS hW
  sep_step

/-! ### `colMultiScanLow`: low-degree `O(d + μ)` scan for `μ` missing colors -/

/-- Set of colors in `1 .. k` absent from `φ'_x` in `ds`. -/
noncomputable def missDictSet (ds : DictState) (x k : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 k).filter (fun c => ds (keyPhi x c) = none)

/-- Prefix of up to `mu` colors collected by scanning `c = 1 .. k` for `ds (keyPhi x c) = none`. -/
noncomputable def scanMissPrefix (ds : DictState) (x mu : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    open Classical in
    let prev := scanMissPrefix ds x mu k
    if prev.length < mu ∧ ds (keyPhi x (k + 1)) = none then
      prev ++ [k + 1]
    else
      prev

private theorem scanMissPrefix_mem (ds : DictState) (x mu k : ℕ) :
    ∀ c ∈ scanMissPrefix ds x mu k,
      1 ≤ c ∧ c ≤ k ∧ ds (keyPhi x c) = none := by
  induction k with
  | zero => intro c hc; simp [scanMissPrefix] at hc
  | succ k ih =>
    intro c hc
    simp only [scanMissPrefix] at hc
    split_ifs at hc with h
    · rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · obtain ⟨h1, h2, h3⟩ := ih c hc
        exact ⟨h1, by omega, h3⟩
      · exact ⟨by omega, le_rfl, h.2⟩
    · obtain ⟨h1, h2, h3⟩ := ih c hc
      exact ⟨h1, by omega, h3⟩

private theorem scanMissPrefix_nodup (ds : DictState) (x mu k : ℕ) :
    (scanMissPrefix ds x mu k).Nodup := by
  induction k with
  | zero => simp [scanMissPrefix]
  | succ k ih =>
    simp only [scanMissPrefix]
    split_ifs with h
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      have hle := (scanMissPrefix_mem ds x mu k a ha).2.1
      omega
    · exact ih

private theorem missDictSet_succ (ds : DictState) (x k : ℕ) :
    missDictSet ds x (k + 1) =
      open Classical in
      if ds (keyPhi x (k + 1)) = none then
        insert (k + 1) (missDictSet ds x k)
      else missDictSet ds x k := by
  classical
  ext c
  split_ifs with h
  · simp only [missDictSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hphi⟩
      by_cases hck : c = k + 1
      · exact Or.inl hck
      · exact Or.inr ⟨⟨hc1, by omega⟩, hphi⟩
    · rintro (rfl | ⟨⟨hc1, hc2⟩, hphi⟩)
      · exact ⟨⟨by omega, le_rfl⟩, h⟩
      · exact ⟨⟨hc1, by omega⟩, hphi⟩
  · simp only [missDictSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hphi⟩
      by_cases hck : c = k + 1
      · subst hck; exact absurd hphi h
      · exact ⟨⟨hc1, by omega⟩, hphi⟩
    · rintro ⟨⟨hc1, hc2⟩, hphi⟩
      exact ⟨⟨hc1, by omega⟩, hphi⟩

private theorem length_scanMissPrefix (ds : DictState) (x mu k : ℕ) :
    (scanMissPrefix ds x mu k).length = min mu (missDictSet ds x k).card := by
  induction k with
  | zero =>
    have h0 : missDictSet ds x 0 = ∅ := by ext c; simp [missDictSet]
    simp [scanMissPrefix, h0]
  | succ k ih =>
    have hnot : k + 1 ∉ missDictSet ds x k := by
      intro hm; simp only [missDictSet, Finset.mem_filter, Finset.mem_Icc] at hm; omega
    rw [missDictSet_succ]
    simp only [scanMissPrefix]
    by_cases hok : ds (keyPhi x (k + 1)) = none
    · simp only [hok, ↓reduceIte, Finset.card_insert_of_notMem hnot, and_true]
      split_ifs with hlt
      · rw [List.length_append, List.length_singleton, ih]; omega
      · rw [ih]; omega
    · simp only [hok, and_false, ↓reduceIte]
      exact ih

/-- Scan colors `c = 1 .. d + mu` in `ds` and write the first `mu` colors absent from `φ'_x`
into `dst[0 .. mu - 1]` in `O(d + mu + 1)` oracle time. -/
wram_def colMultiScanLow (fLookup : ℕ) (D, x, mu, d, dst) {
  cnt := 0
  lim := d + mu
  for c0 in 0 .. lim {
    if cnt < mu {
      c := c0 + 1
      a := fLookup(D, 4 * x, c)
      if a == 0 {
        mem[dst + cnt] := c
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

/-- Specification of `colMultiScanLow`. -/
def colMultiScanLowSpec (w : ℕ) : OSpec DictState (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (x, mu, d, dstL) args ds => ⨆ (D : ℕ) (dst : ℕ),
    ⌜args = [D, x, mu, d, dst] ∧ dstL.length = mu ∧
      mu ≤ (missDictSet ds x (d + mu)).card ∧
      4 * x < 2 ^ w ∧ d + mu < 2 ^ w ∧ ds (3, 0) = some D ∧
      (∀ c, 1 ≤ c → c ≤ d + mu → ∀ v, ds (keyPhi x c) = some v → v + 1 < 2 ^ w)⌝ *
    Assn.list dst dstL
  post := fun (x, mu, d, _) args ds r ds' => ⨆ (D : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [D, x, mu, d, dst] ∧ r = mu ∧ ds' = ds ∧
      outL.length = mu ∧ outL.Nodup ∧
      (∀ c ∈ outL, 1 ≤ c ∧ c ≤ d + mu ∧ ds (keyPhi x c) = none)⌝ *
    Assn.list dst outL

private theorem set_append_drop_push' {pref dstL : List ℕ} {val : ℕ}
    (hlen : pref.length < dstL.length) :
    (pref ++ dstL.drop pref.length).set pref.length val =
      (pref ++ [val]) ++ dstL.drop (pref.length + 1) := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self,
    List.drop_eq_getElem_cons hlen, List.set_cons_zero, List.append_assoc]
  rfl

theorem colMultiScanLow_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 4 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colMultiScanLow dp.fLookup))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colMultiScanLowSpec w).withCost fun x _ => 70 * (x.2.2.1 + x.2.1) + 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨x, mu, d, dstL⟩ with hdst_len hcard hkey hlim hopen hval_phi
  sep_words
  sep_step; sep_step
  have h0_eq : dstL = scanMissPrefix ds x mu 0 ++ dstL.drop (scanMissPrefix ds x mu 0).length := by
    simp [scanMissPrefix]
  rw [h0_eq]
  sep_for (fun c0 (s : ℕ × ℕ) =>
    ⟨[D, x, mu, d, dst, (scanMissPrefix ds x mu c0).length, d + mu, c0, s.1, s.2],
      ds, c0 ≤ d + mu, 55 * (d + mu - c0) + 14,
      [Assn.list dst (scanMissPrefix ds x mu c0 ++ dstL.drop (scanMissPrefix ds x mu c0).length)]⟩)
    with ⟨ctmp, atmp⟩
  · have hlen_le : (scanMissPrefix ds x mu c0).length ≤ mu := by
      rw [length_scanMissPrefix]; exact min_le_left _ _
    have hcur_len : (scanMissPrefix ds x mu c0 ++ dstL.drop (scanMissPrefix ds x mu c0).length).length = mu := by
      simp [hdst_len]; omega
    sep_step
    · have hc01_lt : c0 + 1 < 2 ^ w := by wr_omega
      have hphi_lt : ∀ v, ds (keyPhi x (c0 + 1)) = some v → v + 1 < 2 ^ w :=
        hval_phi (c0 + 1) (by omega) (by omega)
      have htag0 : (keyPhi x (c0 + 1)).1 % 4 < 3 := by simp [keyPhi]
      sep_step
      sep_step from (D, keyPhi x (c0 + 1)) with ha_none ha_some
      sep_step
      · have hphi_none : ds (keyPhi x (c0 + 1)) = none := ha_none.mp hcond_1
        have hpush : scanMissPrefix ds x mu (c0 + 1) = scanMissPrefix ds x mu c0 ++ [c0 + 1] := by
          simp only [scanMissPrefix, hcond, hphi_none, and_self, ↓reduceIte]
        sep_step
        rw [set_append_drop_push' (by omega : (scanMissPrefix ds x mu c0).length < dstL.length),
          ← hpush]
        have hlen_next : (scanMissPrefix ds x mu (c0 + 1)).length = (scanMissPrefix ds x mu c0).length + 1 := by
          rw [hpush, List.length_append, List.length_singleton]
        sep_step
        rw [← hlen_next]
      · have hphi_ne : ds (keyPhi x (c0 + 1)) ≠ none := fun h => hcond_1 (ha_none.mpr h)
        have hkeep : scanMissPrefix ds x mu (c0 + 1) = scanMissPrefix ds x mu c0 := by
          simp only [scanMissPrefix, hphi_ne, and_false, ↓reduceIte]
        rw [← hkeep]
        sep_step
    · have hnot : ¬ (scanMissPrefix ds x mu c0).length < mu := by omega
      have hkeep : scanMissPrefix ds x mu (c0 + 1) = scanMissPrefix ds x mu c0 := by
        simp only [scanMissPrefix, hnot, false_and, ↓reduceIte]
      rw [← hkeep]
      sep_step
  · have hlen_end : (scanMissPrefix ds x mu (d + mu)).length = mu := by
      rw [length_scanMissPrefix, Nat.min_eq_left hcard]
    have hdrop_nil : dstL.drop (scanMissPrefix ds x mu (d + mu)).length = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hdrop_nil, List.append_nil]
    have hnd := scanMissPrefix_nodup ds x mu (d + mu)
    have hmem := scanMissPrefix_mem ds x mu (d + mu)
    sep_step

/-! ### `colMultiMissingColors`: `O(μ)` missing colors on `ColoringDS` without `U` -/

private theorem missDictSet_eq_miss_inter {cCfg : ColoringCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {ds : DictState} {x k : ℕ}
    (hphi : PhiDictInv G χ ds) (hk : k ≤ cCfg.κ) :
    missDictSet ds x k = G.miss cCfg.κ χ x ∩ Finset.Icc 1 k := by
  ext c
  simp only [missDictSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_inter, EdgeGraph.mem_miss]
  constructor
  · rintro ⟨⟨hc1, hck⟩, hphi_none⟩
    exact ⟨⟨⟨hc1, le_trans hck hk⟩, fun e heE hxe => (hphi x c).2 hphi_none e heE hxe⟩, hc1, hck⟩
  · rintro ⟨⟨_, hmiss⟩, hc1, hck⟩
    refine ⟨⟨hc1, hck⟩, ?_⟩
    cases h : ds (keyPhi x c) with
    | none => rfl
    | some e =>
      obtain ⟨heE, hxe, hce⟩ := (hphi x c).1 e h
      exact absurd hce (hmiss e heE hxe)

/-- Compute `mu` distinct missing colors at `x` into `dst[0 .. mu - 1]` in `O(mu + 1)` oracle time
using only `ColoringDS` (no `UCompDS` required). -/
wram_def colMultiMissingColors (fColDeg fColDictH fCopyMiss fScanLow : ℕ) (cH, x, mu, dst) {
  if mu == 0 {
    return 0
  }
  d := fColDeg(cH, x)
  if d < mu {
    D := fColDictH(cH)
    r := fScanLow(D, x, mu, d, dst)
    return 0
  } else {
    r := fCopyMiss(cH, x, mu, dst)
    return 0
  }
}

/-- Specification of `colMultiMissingColors`: returns `mu` distinct colors in `G.miss cCfg.κ χ x`
into `dst[0 .. mu - 1]` in `O(mu + 1)` oracle steps. -/
def colMultiMissingColorsSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, x, mu, dstL) args ds => ⨆ (cH : ℕ) (dst : ℕ),
    ⌜args = [cH, x, mu, dst] ∧ cCfg.mode = .multi ∧
      x < cCfg.n ∧ G.deg x + mu ≤ cCfg.κ ∧ dstL.length = mu⌝ *
    coloringDS w cH cCfg G χ ds * Assn.list dst dstL
  post := fun (cCfg, G, χ, x, mu, _) args ds r ds' => ⨆ (cH : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [cH, x, mu, dst] ∧ r = 0 ∧ ds' = ds ∧
      outL.length = mu ∧ outL.Nodup ∧
      outL.toFinset ⊆ G.miss cCfg.κ χ x ∧ outL.toFinset.card = mu⌝ *
    coloringDS w cH cCfg G χ ds * Assn.list dst outL

theorem colMultiMissingColors_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColDeg fColDictH fCopyMiss fScanLow : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colMultiMissingColors fColDeg fColDictH fCopyMiss fScanLow))
    (isPriv : ℕ → Bool)
    (hColDeg : OMeets (rdictOracle w dp isPriv) w p fColDeg
      (((colDegSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hColDictH : OMeets (rdictOracle w dp isPriv) w p fColDictH
      (((colDictHSpec w).withCost fun _ _ => 20).toOSpec DictState))
    (hCopyMiss : OMeets (rdictOracle w dp isPriv) w p fCopyMiss
      (((colCopyFirstMissSpec w).withCost fun x _ => 40 * x.2.2.2.2.2.1 + 90).toOSpec DictState))
    (hScanLow : OMeets (rdictOracle w dp isPriv) w p fScanLow
      ((colMultiScanLowSpec w).withCost fun x _ => 70 * (x.2.2.1 + x.2.1) + 50)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colMultiMissingColorsSpec w).withCost fun x _ => 140 * x.2.2.2.2.1 + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, x, mu, dstL⟩ with hmode hx hκ hdst_len
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hphi : PhiDictInv G χ ds := by assumption
  have hWcol : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hsep0 : G.IsSeparable cCfg.κ χ (∅ : Finset (UComponent ℕ ℕ)) :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  sep_step
  · have hnil : dstL = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hnd : dstL.Nodup := by rw [hnil]; exact List.nodup_nil
    have hsub : dstL.toFinset ⊆ G.miss cCfg.κ χ x := by rw [hnil]; simp
    have hcard : dstL.toFinset.card = mu := by rw [hnil, hcond]; simp
    sep_step
  · sep_step
    sep_step from (cCfg, G, χ, ds)
    sep_step
    · -- Low-degree regime: `G.deg x < mu`
      sep_step from (cCfg, G, χ, ds)
      have hmiss_eq : missDictSet ds x (G.deg x + mu) =
          G.miss cCfg.κ χ x ∩ Finset.Icc 1 (G.deg x + mu) :=
        missDictSet_eq_miss_inter hphi hκ
      have hcard_ge : mu ≤ (missDictSet ds x (G.deg x + mu)).card := by
        rw [hmiss_eq]
        have h := EdgeGraph.multi_claim_5_5_inter_deg_add_mu hproper hsep0 hκ
        simpa [assignedColors] using h
      have hkey_lt : 4 * x < 2 ^ w := by have := hWcol.key_lt; omega
      have hlim_lt : G.deg x + mu < 2 ^ w := by have := hWcol.κ_lt; omega
      have hval_phi : ∀ c, 1 ≤ c → c ≤ G.deg x + mu → ∀ v, ds (keyPhi x c) = some v → v + 1 < 2 ^ w := by
        intro c _ _ v hv
        have heE : v ∈ G.edges := ((hphi x c).1 v hv).1
        have hv_lt : v < cCfg.m := Finset.mem_range.mp (hE ▸ heE)
        have := hWcol.m_lt; omega
      sep_step from (x, mu, G.deg x, dstL) with hout_len hout_nd hout_mem
      have hsub : outL.toFinset ⊆ G.miss cCfg.κ χ x := by
        intro c hc
        have hcm := hout_mem c (List.mem_toFinset.mp hc)
        have hmem_m : c ∈ missDictSet ds x (G.deg x + mu) := by
          simp only [missDictSet, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hcm.1, hcm.2.1⟩, hcm.2.2⟩
        rw [hmiss_eq] at hmem_m
        exact (Finset.mem_inter.mp hmem_m).1
      have hcard_out : outL.toFinset.card = mu := by
        rw [List.toFinset_card_of_nodup hout_nd, hout_len]
      sep_step
    · -- High-degree regime: `mu ≤ G.deg x`
      have hdeg_pos : 0 < G.deg x := by omega
      have hxA : x ∈ activeVerts G cCfg.n := mem_activeVerts.mpr ⟨hx, hdeg_pos⟩
      have hmiss_eq : (missVSetState cCfg G χ).S x =
          G.miss cCfg.κ χ x ∩ Finset.Icc 1 (min (2 * G.deg x) cCfg.κ) := by
        simp only [missVSetState, hxA, ↓reduceIte, hmode, PaletteMode.cap]
      have hcard_ge : mu ≤ ((missVSetState cCfg G χ).S x).card := by
        rw [hmiss_eq]
        have h := EdgeGraph.multi_claim_5_5_inter_two_deg hproper hsep0 hκ
        have hmin : min (G.deg x) mu = mu := Nat.min_eq_right (by omega)
        rw [hmin] at h
        simpa [assignedColors] using h
      sep_step from (cCfg, G, χ, ds, x, mu, dstL) with hout_len hout_nd hout_mem
      have hsub : outL.toFinset ⊆ G.miss cCfg.κ χ x := by
        intro c hc
        have hcm := hout_mem c (List.mem_toFinset.mp hc)
        rw [hmiss_eq] at hcm
        exact (Finset.mem_inter.mp hcm).1
      have hcard_out : outL.toFinset.card = mu := by
        rw [List.toFinset_card_of_nodup hout_nd, hout_len]
      sep_step

end Vizing.FanProg
