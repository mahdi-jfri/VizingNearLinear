module

public import Vizing.DS9.UCompOps
public import Vizing.Multi.MultiUAvoid

/-!
# Multigraph `O(μ)` avoiding missing colors and parallel-edge dictionary wrappers

Implements and verifies the multigraph-specific Section 9 / Appendix A.1 data-structure
operations (`ds.tex`, `vizing-for-multi.tex`):

* `vsetsCopyFirst (h, u, k, dst)`: copy the first `k` distinct elements of `st.S u` into
  `dst[0 .. k - 1]` in `O(k + 1)` time (`MeetsPriv`).
* `colDeg (cH, x)` and `colDictH (cH)`: `O(1)` read helpers on `coloringDS` (`MeetsPriv`).
* `uCopyFirstCbar (fCopyFirst) (uH, x, k, dst)`: copy `k` distinct colors from `\overline{C}_U(x)`
  in `O(k + 1)` time (`MeetsPriv`).
* `uMultiScanLow (fLookup) (D, x, mu, d, dst)`: scan colors `1 .. d + mu` for `mu` colors absent
  from both `φ'_x` and `ψ_x` in `O(d + mu + 1)` oracle time (`OMeets`).
* `uMultiMissingColors`: returns `mu` distinct colors in `miss_χ(x) \ C_U(x)` into `dst[0 .. mu - 1]`
  in `O(mu + 1)` oracle time (`OMeets`), proving `EdgeGraph.IsMultiMissingColorsResult` via the
  two-regime `O(m)`-space restricted-palette theorem (`multi_claim_5_5_inter_two_deg` for `mu ≤ deg x`,
  `multi_claim_5_5_inter_deg_add_mu` for `deg x < mu`).
* `parLookup`, `parInsert`, `parDelete`: `O(1)` symmetric wrappers for the `tag = 2` multigraph
  parallel-edge dictionary `keyPar u v = (4 * min u v + 2, max u v)`, preserving both `PhiDictInv`
  and `PsiDictInv` (`OMeets`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `vsetsCopyFirst`: copy `k` distinct elements of `st.S u` in `O(k + 1)` time -/

/-- Copy the first `k` distinct 1-indexed colors of `st.S u` into `dst[0 .. k - 1]` in
`O(k + 1)` time. -/
wram_def vsetsCopyFirst (h, u, k, dst) {
  addrBase := mem[h + 2]
  b := mem[addrBase + u]
  for r in 0 .. k {
    c0 := mem[b + 2 + r]
    mem[dst + r] := c0 + 1
  }
  return 0
}

/-- Specification of `vsetsCopyFirst`: writes `k` distinct elements of `st.S u` into `dst`. -/
def vsetsCopyFirstSpec : Spec (VSetCfg × VSetState × ℕ × ℕ × List ℕ) where
  pre := fun (cfg, st, u, k, dstL) args => ⨆ (h : ℕ) (dst : ℕ),
    ⌜args = [h, u, k, dst] ∧ u ∈ st.T ∧ k ≤ (st.S u).card ∧ dstL.length = k⌝ *
    vsets h cfg st * Assn.list dst dstL
  post := fun (cfg, st, u, k, _) args v => ⨆ (h : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [h, u, k, dst] ∧ v = 0 ∧ outL.length = k ∧ outL.Nodup ∧
      (∀ c ∈ outL, c ∈ st.S u)⌝ *
    vsets h cfg st * Assn.list dst outL

private theorem set_map_take_append_drop {l dstL : List ℕ} {r : ℕ}
    (hr : r < l.length) (hrd : r < dstL.length) :
    ((l.take r).map (· + 1) ++ dstL.drop r).set r (l[r] + 1) =
      (l.take (r + 1)).map (· + 1) ++ dstL.drop (r + 1) := by
  have h1 : ((l.take r).map (· + 1)).length = r := by simp; omega
  rw [List.set_append_right _ _ (by omega), h1, Nat.sub_self,
    List.drop_eq_getElem_cons hrd, List.set_cons_zero,
    List.take_succ_eq_append_getElem hr, List.map_append, List.map_singleton, List.append_assoc]
  rfl

theorem vsetsCopyFirst_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some vsetsCopyFirst) :
    MeetsPriv w p f (vsetsCopyFirstSpec.withCost fun x _ => 40 * x.2.2.2.1 + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, st, u, k, dstL⟩ with hmT hk hdst_len
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  have hu : u < cfg.n := h_1.lt_n u (h_1.mem_ts_iff.mpr hmT)
  obtain ⟨ts₁, ts₂, hts, _, _, hbu⟩ := h_1.split_of_mem hmT
  have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
  have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
      vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
      idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) (shiftDown (st.S u)) *
      vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
    rw [hts, vsetsBlocks_split]
  have hpos : ∀ c ∈ st.S u, 1 ≤ c := fun c hc => (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) c hc).1
  sep_apply hsplit
  rw [← hbu']
  sep_apply idxSet_eq (addr[u]'(by wr_omega)) (st.cap u) (shiftDown (st.S u))
  sep_apply idxSetList_eq (addr[u]'(by wr_omega)) (st.cap u) l
  sep_words
  have hlen_l : l.length = (st.S u).card := by
    rw [← h_3.card_eq, h_2, card_shiftDown hpos]
  have hle_cap : l.length ≤ st.cap u := h_3.length_le
  have hel := h_3.elems_len
  sep_step; sep_step
  sep_for (fun r (c0tmp : ℕ) =>
    ⟨[h, u, k, dst, cfg.addrBase, addr[u]'(by wr_omega), r, c0tmp],
      (), r ≤ k, 25 * (k - r) + 12,
      [h ↦ ts.length, h + 1 ↦ blockSpan st.cap ts, h + 2 ↦ cfg.addrBase,
        h + 3 ↦ cfg.touchedBase, h + 4 ↦ cfg.poolBase,
        Assn.list cfg.addrBase addr, Assn.list cfg.touchedBase touched,
        vsetsBlocks cfg.poolBase st.cap st.S ts₁,
        addr[u]'(by wr_omega) ↦ l.length,
        addr[u]'(by wr_omega) + 1 ↦ st.cap u,
        Assn.list (addr[u]'(by wr_omega) + 2) elems,
        Assn.list (addr[u]'(by wr_omega) + 2 + st.cap u) pos,
        vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂,
        Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts),
        Assn.list dst ((l.take r).map (· + 1) ++ dstL.drop r)]⟩) with c0tmp
  · have hr_l : r < l.length := by wr_omega
    have hr_d : r < dstL.length := by wr_omega
    have hcur_len : ((l.take r).map (· + 1) ++ dstL.drop r).length = k := by simp; wr_omega
    have helem_r : elems[r]'(by wr_omega) = l[r]'hr_l := h_3.elems_getElem hr_l
    have hlr_lt : l[r]'hr_l < st.cap u := h_3.lt _ (List.getElem_mem hr_l)
    have hel1_lt : elems[r]'(by wr_omega) + 1 < 2 ^ w := by rw [helem_r]; wr_omega
    sep_step
    rw [helem_r]
    sep_step
    rw [set_map_take_append_drop hr_l hr_d]
  · have hout_eq : (l.take k).map (· + 1) ++ dstL.drop k = (l.take k).map (· + 1) := by
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    rw [hout_eq]
    have hout_len : ((l.take k).map (· + 1)).length = k := by simp; omega
    have hout_nd : ((l.take k).map (· + 1)).Nodup :=
      List.Nodup.map (fun _ _ heq => by omega) h_3.nodup.take
    have hout_mem : ∀ c ∈ (l.take k).map (· + 1), c ∈ st.S u := by
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      have hxl : x ∈ l.toFinset := List.mem_toFinset.mpr (List.mem_of_mem_take hx)
      rw [h_2, mem_shiftDown_iff hpos] at hxl
      exact hxl
    sep_apply idxSetList_intro h_3
    sep_apply idxSet_intro h_2
    rw [hbu']
    sep_apply hsplit.symm
    sep_apply vsets_intro h_1
    sep_step

/-! ### Thin `O(1)` `coloringDS` and `uCompDS` read helpers -/

/-- Read `G.deg x` from `coloringDS` in `O(1)` time. -/
wram_def colDeg (cH, x) {
  degArr := mem[cH + 7]
  d := mem[degArr + x]
  return d
}

/-- Specification of `colDeg`. -/
def colDegSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (x : ℕ),
    ⌜args = [cH, x] ∧ x < cfg.n⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args r => ⨆ (cH : ℕ) (x : ℕ),
    ⌜args = [cH, x] ∧ r = G.deg x⌝ * coloringDS w cH cfg G χ ds

theorem colDeg_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 7 < 2 ^ w)
    (hp : p.procs[f]? = some colDeg) :
    MeetsPriv w p f ((colDegSpec w).withCost fun _ _ => 25) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with hx
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hG : ColoringGraphInv cfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cfg := h_2
  have hdl := hG.degL_len
  sep_step; dsimp [ColoringCfg.header] at hdegArr; subst hdegArr
  sep_step
  have hd_eq : degL[x]'(by wr_omega) = G.deg x := by
    have := hG.degL_eq x hx; rwa [List.getD_eq_getElem degL 0 (by wr_omega)] at this
  sep_apply coloringDS_intro hG hS hW
  sep_step

/-- Read dictionary handle `cfg.dictH` from `coloringDS` in `O(1)` time. -/
wram_def colDictH (cH) {
  D := mem[cH + 15]
  return D
}

/-- Specification of `colDictH`. -/
def colDictHSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ),
    ⌜args = [cH]⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args r => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ r = cfg.dictH⌝ * coloringDS w cH cfg G χ ds

theorem colDictH_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some colDictH) :
    MeetsPriv w p f ((colDictHSpec w).withCost fun _ _ => 20) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hG : ColoringGraphInv cfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cfg := h_2
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  sep_apply coloringDS_intro hG hS hW
  sep_step

/-- Copy `k` distinct colors from `\overline{C}_U(x)` into `dst[0 .. k - 1]` in `O(k + 1)` time. -/
wram_def uCopyFirstCbar (fCopyFirst : ℕ) (uH, x, k, dst) {
  cbarH := mem[uH + 9]
  r := fCopyFirst(cbarH, x, k, dst)
  return 0
}

/-- Specification of `uCopyFirstCbar`. -/
def uCopyFirstCbarSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds, x, k, dstL) args => ⨆ (uH : ℕ) (dst : ℕ),
    ⌜args = [uH, x, k, dst] ∧ x ∈ activeVerts G cCfg.n ∧
      k ≤ ((cbarVSetState cCfg G χ U).S x).card ∧ dstL.length = k⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list dst dstL
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds, x, k, _) args v => ⨆ (uH : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [uH, x, k, dst] ∧ v = 0 ∧ outL.length = k ∧ outL.Nodup ∧
      (∀ c ∈ outL, c ∈ (cbarVSetState cCfg G χ U).S x)⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list dst outL

theorem uCopyFirstCbar_meetsPriv {w : ℕ} {p : Program} {f fCopyFirst : ℕ} (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some (uCopyFirstCbar fCopyFirst))
    (hCopy : MeetsPriv w p fCopyFirst (vsetsCopyFirstSpec.withCost fun x _ => 40 * x.2.2.2.1 + 60)) :
    MeetsPriv w p f ((uCopyFirstCbarSpec w).withCost fun x _ => 40 * x.2.2.2.2.2.2.2.2.1 + 90) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCopy' := hCopy isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds, x, k, dstL⟩ with hxA hk hdst_len
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hxT : x ∈ (cbarVSetState cCfg G χ U).T := hxA
  sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
  sep_step from (uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U, x, k, dstL) with hlen hnd hmem
  sep_apply uCompDS_intro hI hW
  sep_step

/-! ### `uMultiScanLow`: low-degree `O(d + μ)` scan for `μ` avoiding missing colors -/

/-- Set of colors in `1 .. k` that are absent from both `φ'_x` and `ψ_x` in `ds`. -/
noncomputable def avoidDictSet (ds : DictState) (x k : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 k).filter (fun c => ds (keyPhi x c) = none ∧ ds (keyPsi x c) = none)

/-- Prefix of up to `mu` colors collected by scanning `c = 1 .. k` for `ds (keyPhi x c) = none ∧
ds (keyPsi x c) = none`. -/
noncomputable def scanAvoidPrefix (ds : DictState) (x mu : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    open Classical in
    let prev := scanAvoidPrefix ds x mu k
    if prev.length < mu ∧ ds (keyPhi x (k + 1)) = none ∧ ds (keyPsi x (k + 1)) = none then
      prev ++ [k + 1]
    else
      prev

private theorem scanAvoidPrefix_mem (ds : DictState) (x mu k : ℕ) :
    ∀ c ∈ scanAvoidPrefix ds x mu k,
      1 ≤ c ∧ c ≤ k ∧ ds (keyPhi x c) = none ∧ ds (keyPsi x c) = none := by
  induction k with
  | zero => intro c hc; simp [scanAvoidPrefix] at hc
  | succ k ih =>
    intro c hc
    simp only [scanAvoidPrefix] at hc
    split_ifs at hc with h
    · rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := ih c hc
        exact ⟨h1, by omega, h3, h4⟩
      · exact ⟨by omega, le_rfl, h.2.1, h.2.2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih c hc
      exact ⟨h1, by omega, h3, h4⟩

private theorem scanAvoidPrefix_nodup (ds : DictState) (x mu k : ℕ) :
    (scanAvoidPrefix ds x mu k).Nodup := by
  induction k with
  | zero => simp [scanAvoidPrefix]
  | succ k ih =>
    simp only [scanAvoidPrefix]
    split_ifs with h
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      have hle := (scanAvoidPrefix_mem ds x mu k a ha).2.1
      omega
    · exact ih

private theorem avoidDictSet_succ (ds : DictState) (x k : ℕ) :
    avoidDictSet ds x (k + 1) =
      open Classical in
      if ds (keyPhi x (k + 1)) = none ∧ ds (keyPsi x (k + 1)) = none then
        insert (k + 1) (avoidDictSet ds x k)
      else avoidDictSet ds x k := by
  classical
  ext c
  split_ifs with h
  · simp only [avoidDictSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hphi, hpsi⟩
      by_cases hck : c = k + 1
      · exact Or.inl hck
      · exact Or.inr ⟨⟨hc1, by omega⟩, hphi, hpsi⟩
    · rintro (rfl | ⟨⟨hc1, hc2⟩, hphi, hpsi⟩)
      · exact ⟨⟨by omega, le_rfl⟩, h.1, h.2⟩
      · exact ⟨⟨hc1, by omega⟩, hphi, hpsi⟩
  · simp only [avoidDictSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hphi, hpsi⟩
      by_cases hck : c = k + 1
      · subst hck; exact absurd ⟨hphi, hpsi⟩ h
      · exact ⟨⟨hc1, by omega⟩, hphi, hpsi⟩
    · rintro ⟨⟨hc1, hc2⟩, hphi, hpsi⟩
      exact ⟨⟨hc1, by omega⟩, hphi, hpsi⟩

private theorem length_scanAvoidPrefix (ds : DictState) (x mu k : ℕ) :
    (scanAvoidPrefix ds x mu k).length = min mu (avoidDictSet ds x k).card := by
  induction k with
  | zero =>
    have h0 : avoidDictSet ds x 0 = ∅ := by
      ext c; simp [avoidDictSet]
    simp [scanAvoidPrefix, h0]
  | succ k ih =>
    have hnot : k + 1 ∉ avoidDictSet ds x k := by
      intro hm; simp only [avoidDictSet, Finset.mem_filter, Finset.mem_Icc] at hm; omega
    rw [avoidDictSet_succ]
    simp only [scanAvoidPrefix]
    by_cases hok : ds (keyPhi x (k + 1)) = none ∧ ds (keyPsi x (k + 1)) = none
    · simp only [hok, ↓reduceIte, Finset.card_insert_of_notMem hnot, and_true]
      split_ifs with hlt
      · rw [List.length_append, List.length_singleton, ih]
        omega
      · rw [ih]; omega
    · simp only [hok, and_false, ↓reduceIte]
      exact ih

/-- Scan colors `c = 1 .. d + mu` in `ds` and write the first `mu` colors absent from both
`φ'_x` and `ψ_x` into `dst[0 .. mu - 1]` in `O(d + mu + 1)` oracle time. -/
wram_def uMultiScanLow (fLookup : ℕ) (D, x, mu, d, dst) {
  cnt := 0
  lim := d + mu
  for c0 in 0 .. lim {
    if cnt < mu {
      c := c0 + 1
      a := fLookup(D, 4 * x, c)
      if a == 0 {
        b := fLookup(D, 4 * x + 1, c)
        if b == 0 {
          mem[dst + cnt] := c
          cnt := cnt + 1
        }
      }
    }
  }
  return cnt
}

/-- Specification of `uMultiScanLow`: pure dictionary + output-buffer scan (`O(d + mu + 1)`). -/
def uMultiScanLowSpec (w : ℕ) : OSpec DictState (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (x, mu, d, dstL) args ds => ⨆ (D : ℕ) (dst : ℕ),
    ⌜args = [D, x, mu, d, dst] ∧ dstL.length = mu ∧
      mu ≤ (avoidDictSet ds x (d + mu)).card ∧
      4 * x + 1 < 2 ^ w ∧ d + mu < 2 ^ w ∧ ds (3, 0) = some D ∧
      (∀ c, 1 ≤ c → c ≤ d + mu → ∀ v, ds (keyPhi x c) = some v → v + 1 < 2 ^ w) ∧
      (∀ c, 1 ≤ c → c ≤ d + mu → ∀ v, ds (keyPsi x c) = some v → v + 1 < 2 ^ w)⌝ *
    Assn.list dst dstL
  post := fun (x, mu, d, _) args ds r ds' => ⨆ (D : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [D, x, mu, d, dst] ∧ r = mu ∧ ds' = ds ∧
      outL.length = mu ∧ outL.Nodup ∧
      (∀ c ∈ outL, 1 ≤ c ∧ c ≤ d + mu ∧ ds (keyPhi x c) = none ∧ ds (keyPsi x c) = none)⌝ *
    Assn.list dst outL

private theorem set_append_drop_push {pref dstL : List ℕ} {val : ℕ}
    (hlen : pref.length < dstL.length) :
    (pref ++ dstL.drop pref.length).set pref.length val =
      (pref ++ [val]) ++ dstL.drop (pref.length + 1) := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self,
    List.drop_eq_getElem_cons hlen, List.set_cons_zero, List.append_assoc]
  rfl

theorem uMultiScanLow_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 4 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uMultiScanLow dp.fLookup))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uMultiScanLowSpec w).withCost fun x _ => 105 * (x.2.2.1 + x.2.1) + 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨x, mu, d, dstL⟩ with hdst_len hcard hkey hlim hopen hval_phi hval_psi
  sep_words
  sep_step; sep_step
  have h0_eq : dstL = scanAvoidPrefix ds x mu 0 ++ dstL.drop (scanAvoidPrefix ds x mu 0).length := by
    simp [scanAvoidPrefix]
  rw [h0_eq]
  sep_for (fun c0 (s : ℕ × ℕ × ℕ) =>
    ⟨[D, x, mu, d, dst, (scanAvoidPrefix ds x mu c0).length, d + mu, c0, s.1, s.2.1, s.2.2],
      ds, c0 ≤ d + mu, 90 * (d + mu - c0) + 14,
      [Assn.list dst (scanAvoidPrefix ds x mu c0 ++ dstL.drop (scanAvoidPrefix ds x mu c0).length)]⟩)
    with ⟨ctmp, atmp, btmp⟩
  · have hlen_le : (scanAvoidPrefix ds x mu c0).length ≤ mu := by
      rw [length_scanAvoidPrefix]; exact min_le_left _ _
    have hcur_len : (scanAvoidPrefix ds x mu c0 ++ dstL.drop (scanAvoidPrefix ds x mu c0).length).length = mu := by
      simp [hdst_len]; omega
    sep_step
    · -- Branch `cnt < mu`
      have hc01_lt : c0 + 1 < 2 ^ w := by wr_omega
      have hphi_lt : ∀ v, ds (keyPhi x (c0 + 1)) = some v → v + 1 < 2 ^ w :=
        hval_phi (c0 + 1) (by omega) (by omega)
      have hpsi_lt : ∀ v, ds (keyPsi x (c0 + 1)) = some v → v + 1 < 2 ^ w :=
        hval_psi (c0 + 1) (by omega) (by omega)
      have htag0 : (keyPhi x (c0 + 1)).1 % 4 < 3 := by simp [keyPhi]
      have htag1 : (keyPsi x (c0 + 1)).1 % 4 < 3 := by simp [keyPsi]
      sep_step
      sep_step from (D, keyPhi x (c0 + 1)) with ha_none ha_some
      sep_step
      · -- `a = 0`, so `ds (keyPhi x (c0 + 1)) = none`
        have hphi_none : ds (keyPhi x (c0 + 1)) = none := ha_none.mp hcond_1
        sep_step from (D, keyPsi x (c0 + 1)) with hb_none hb_some
        sep_step
        · -- `b = 0`, so `ds (keyPsi x (c0 + 1)) = none` -> push `c0 + 1`
          have hpsi_none : ds (keyPsi x (c0 + 1)) = none := hb_none.mp hcond_2
          have hpush : scanAvoidPrefix ds x mu (c0 + 1) = scanAvoidPrefix ds x mu c0 ++ [c0 + 1] := by
            simp only [scanAvoidPrefix, hcond, hphi_none, hpsi_none, and_self, ↓reduceIte]
          sep_step
          rw [set_append_drop_push (by omega : (scanAvoidPrefix ds x mu c0).length < dstL.length),
            ← hpush]
          have hlen_next : (scanAvoidPrefix ds x mu (c0 + 1)).length = (scanAvoidPrefix ds x mu c0).length + 1 := by
            rw [hpush, List.length_append, List.length_singleton]
          sep_step
          rw [← hlen_next]
        · -- `b ≠ 0`, so `ds (keyPsi x (c0 + 1)) ≠ none`
          have hpsi_ne : ds (keyPsi x (c0 + 1)) ≠ none := fun h => hcond_2 (hb_none.mpr h)
          have hkeep : scanAvoidPrefix ds x mu (c0 + 1) = scanAvoidPrefix ds x mu c0 := by
            simp only [scanAvoidPrefix, hpsi_ne, and_false, ↓reduceIte]
          rw [← hkeep]
          sep_step
      · -- `a ≠ 0`, so `ds (keyPhi x (c0 + 1)) ≠ none`
        have hphi_ne : ds (keyPhi x (c0 + 1)) ≠ none := fun h => hcond_1 (ha_none.mpr h)
        have hkeep : scanAvoidPrefix ds x mu (c0 + 1) = scanAvoidPrefix ds x mu c0 := by
          simp only [scanAvoidPrefix, hphi_ne, false_and, and_false, ↓reduceIte]
        rw [← hkeep]
        sep_step
    · -- Branch `¬ (cnt < mu)`
      have hnot : ¬ (scanAvoidPrefix ds x mu c0).length < mu := by omega
      have hkeep : scanAvoidPrefix ds x mu (c0 + 1) = scanAvoidPrefix ds x mu c0 := by
        simp only [scanAvoidPrefix, hnot, false_and, ↓reduceIte]
      rw [← hkeep]
      sep_step
  · have hlen_end : (scanAvoidPrefix ds x mu (d + mu)).length = mu := by
      rw [length_scanAvoidPrefix, Nat.min_eq_left hcard]
    have hdrop_nil : dstL.drop (scanAvoidPrefix ds x mu (d + mu)).length = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hdrop_nil, List.append_nil]
    have hnd := scanAvoidPrefix_nodup ds x mu (d + mu)
    have hmem := scanAvoidPrefix_mem ds x mu (d + mu)
    sep_step

/-! ### `uMultiMissingColors`: `O(μ)` avoiding missing colors in both regimes -/

private theorem avoidDictSet_eq_miss_sdiff {cCfg : ColoringCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState} {x k : ℕ}
    (hphi : PhiDictInv G χ ds)
    (hpsi : PsiDictInv idMap ds)
    (hid_mem : ∀ id g, idMap id = some g → g ∈ U)
    (hU_ex : ∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g)
    (hk : k ≤ cCfg.κ) :
    avoidDictSet ds x k = (G.miss cCfg.κ χ x ∩ Finset.Icc 1 k) \ assignedColors U x := by
  ext c
  simp only [avoidDictSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff,
    Finset.mem_inter, EdgeGraph.mem_miss]
  constructor
  · rintro ⟨⟨hc1, hck⟩, hphi_none, hpsi_none⟩
    refine ⟨⟨⟨⟨hc1, le_trans hck hk⟩, fun e heE hxe => (hphi x c).2 hphi_none e heE hxe⟩,
      hc1, hck⟩, fun hass => ?_⟩
    rw [mem_assignedColors] at hass
    obtain ⟨g, hgU, hgc⟩ := hass
    obtain ⟨id, _, hid⟩ := hU_ex g hgU
    exact (hpsi x c).2 hpsi_none id g hid hgc
  · rintro ⟨⟨⟨_, hmiss⟩, hc1, hck⟩, hnot_ass⟩
    refine ⟨⟨hc1, hck⟩, ?_, ?_⟩
    · cases h : ds (keyPhi x c) with
      | none => rfl
      | some e =>
        obtain ⟨heE, hxe, hce⟩ := (hphi x c).1 e h
        exact absurd hce (hmiss e heE hxe)
    · cases h : ds (keyPsi x c) with
      | none => rfl
      | some id =>
        obtain ⟨g, hid, hgc⟩ := (hpsi x c).1 id h
        exact absurd (mem_assignedColors.mpr ⟨g, hid_mem id g hid, hgc⟩) hnot_ass

/-- Compute `mu` distinct missing colors at `x` avoiding `C_U(x)` into `dst[0 .. mu - 1]` in
`O(mu + 1)` oracle time (Appendix A.1, `multi_claim_5_5_inter_two_deg` and
`multi_claim_5_5_inter_deg_add_mu`). -/
wram_def uMultiMissingColors (fColDeg fColDictH fCopyCbar fScanLow : ℕ) (cH, uH, x, mu, dst) {
  if mu == 0 {
    return 0
  }
  d := fColDeg(cH, x)
  if d < mu {
    D := fColDictH(cH)
    r := fScanLow(D, x, mu, d, dst)
    return 0
  } else {
    r := fCopyCbar(uH, x, mu, dst)
    return 0
  }
}

/-- Specification of `uMultiMissingColors`: proves Appendix A.1's
`EdgeGraph.IsMultiMissingColorsResult G cCfg.κ mu χ U x outL.toFinset` in `O(mu + 1)` time. -/
def uMultiMissingColorsSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, x, mu, dstL) args ds => ⨆ (cH : ℕ) (uH : ℕ) (dst : ℕ),
    ⌜args = [cH, uH, x, mu, dst] ∧ cCfg.mode = .multi ∧
      G.IsSeparable cCfg.κ χ U ∧ x < cCfg.n ∧ G.deg x + mu ≤ cCfg.κ ∧
      dstL.length = mu⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list dst dstL
  post := fun (cCfg, uCfg, G, χ, U, idMap, x, mu, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (dst : ℕ) (outL : List ℕ),
    ⌜args = [cH, uH, x, mu, dst] ∧ r = 0 ∧ ds' = ds ∧
      outL.length = mu ∧ outL.Nodup ∧
      G.IsMultiMissingColorsResult cCfg.κ mu χ U x outL.toFinset⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list dst outL

theorem uMultiMissingColors_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColDeg fColDictH fCopyCbar fScanLow : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uMultiMissingColors fColDeg fColDictH fCopyCbar fScanLow))
    (isPriv : ℕ → Bool)
    (hColDeg : OMeets (rdictOracle w dp isPriv) w p fColDeg
      (((colDegSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hColDictH : OMeets (rdictOracle w dp isPriv) w p fColDictH
      (((colDictHSpec w).withCost fun _ _ => 20).toOSpec DictState))
    (hCopyCbar : OMeets (rdictOracle w dp isPriv) w p fCopyCbar
      (((uCopyFirstCbarSpec w).withCost fun x _ => 40 * x.2.2.2.2.2.2.2.2.1 + 90).toOSpec DictState))
    (hScanLow : OMeets (rdictOracle w dp isPriv) w p fScanLow
      ((uMultiScanLowSpec w).withCost fun x _ => 105 * (x.2.2.1 + x.2.1) + 50)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uMultiMissingColorsSpec w).withCost fun x _ => 210 * x.2.2.2.2.2.2.2.1 + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, x, mu, dstL⟩ with hmode hsep hx hκ hdst_len
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hphi : PhiDictInv G χ ds := by assumption
  have hWcol : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hpsi : PsiDictInv idMap ds := by assumption
  have hWu : UCompWordOk w cCfg uCfg := by assumption
  have hum : uCfg.m = cCfg.m := by assumption
  have hid_mem : ∀ id g, idMap id = some g → g ∈ U := by assumption
  have hU_ex : ∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g := by assumption
  sep_step
  · -- `mu = 0`: trivially `outL = dstL = []`
    have hnil : dstL = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hres : G.IsMultiMissingColorsResult cCfg.κ mu χ U x dstL.toFinset := by
      subst hcond; rw [hnil]; simp [EdgeGraph.IsMultiMissingColorsResult]
    have hnd : dstL.Nodup := by rw [hnil]; exact List.nodup_nil
    sep_step
  · -- `0 < mu`
    sep_step
    sep_step from (cCfg, G, χ, ds)
    sep_step
    · -- Low-degree regime: `G.deg x < mu`
      sep_step from (cCfg, G, χ, ds)
      have havoid_eq : avoidDictSet ds x (G.deg x + mu) =
          (G.miss cCfg.κ χ x ∩ Finset.Icc 1 (G.deg x + mu)) \ assignedColors U x :=
        avoidDictSet_eq_miss_sdiff hphi hpsi hid_mem hU_ex hκ
      have hcard_ge : mu ≤ (avoidDictSet ds x (G.deg x + mu)).card := by
        rw [havoid_eq]
        exact EdgeGraph.multi_claim_5_5_inter_deg_add_mu hproper hsep hκ
      have hkey_lt : 4 * x + 1 < 2 ^ w := by have := hWcol.key_lt; omega
      have hlim_lt : G.deg x + mu < 2 ^ w := by have := hWcol.κ_lt; omega
      have hopen : ds (3, 0) = some cCfg.dictH := by assumption
      have hval_phi : ∀ c, 1 ≤ c → c ≤ G.deg x + mu → ∀ v, ds (keyPhi x c) = some v → v + 1 < 2 ^ w := by
        intro c _ _ v hv
        have heE : v ∈ G.edges := ((hphi x c).1 v hv).1
        have hv_lt : v < cCfg.m := Finset.mem_range.mp (hE ▸ heE)
        have := hWcol.m_lt; omega
      have hval_psi : ∀ c, 1 ≤ c → c ≤ G.deg x + mu → ∀ v, ds (keyPsi x c) = some v → v + 1 < 2 ^ w := by
        intro c _ _ v hv
        obtain ⟨g, hid, _⟩ := (hpsi x c).1 v hv
        have hgU : g ∈ U := hid_mem v g hid
        obtain ⟨id', hid'_lt, hid'⟩ := hU_ex g hgU
        have hid_inj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := by assumption
        have hv_eq : v = id' := hid_inj v id' g hid hid'
        have := hWcol.m_lt; omega
      sep_step from (x, mu, G.deg x, dstL) with hout_len hout_nd hout_mem
      have hres : G.IsMultiMissingColorsResult cCfg.κ mu χ U x outL.toFinset := by
        refine ⟨fun c hc => ?_, by rw [List.toFinset_card_of_nodup hout_nd, hout_len]⟩
        have hcm := hout_mem c (List.mem_toFinset.mp hc)
        have hmem_av : c ∈ avoidDictSet ds x (G.deg x + mu) := by
          simp only [avoidDictSet, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hcm.1, hcm.2.1⟩, hcm.2.2⟩
        rw [havoid_eq] at hmem_av
        exact Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl hmem_av
      sep_step
    · -- High-degree regime: `mu ≤ G.deg x`
      have hdeg_pos : 0 < G.deg x := by omega
      have hxA : x ∈ activeVerts G cCfg.n := mem_activeVerts.mpr ⟨hx, hdeg_pos⟩
      have hcbar_eq : (cbarVSetState cCfg G χ U).S x =
          (G.miss cCfg.κ χ x ∩ Finset.Icc 1 (min (2 * G.deg x) cCfg.κ)) \
            assignedColors U x := by
        simp only [cbarVSetState, hxA, ↓reduceIte, hmode, PaletteMode.cap]
      have hcard_ge : mu ≤ ((cbarVSetState cCfg G χ U).S x).card := by
        rw [hcbar_eq]
        have h := EdgeGraph.multi_claim_5_5_inter_two_deg hproper hsep hκ
        have hmin : min (G.deg x) mu = mu := Nat.min_eq_right (by omega)
        rwa [hmin] at h
      sep_step from (cCfg, uCfg, G, χ, U, idMap, ds, x, mu, dstL) with hout_len hout_nd hout_mem
      have hres : G.IsMultiMissingColorsResult cCfg.κ mu χ U x outL.toFinset := by
        refine ⟨fun c hc => ?_, by rw [List.toFinset_card_of_nodup hout_nd, hout_len]⟩
        have hcm := hout_mem c (List.mem_toFinset.mp hc)
        rw [hcbar_eq] at hcm
        exact Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl hcm
      sep_step

/-! ### Parallel-edge dictionary wrappers (`tag = 2`, `keyPar u v`) -/

/-- Updating only `tag = 2` (`keyPar`) keys preserves all non-parallel-edge keys (`tag ≠ 2`), in
particular all `φ'` (`tag = 0`) and `ψ` (`tag = 1`) entries. -/
def DictPreservesNonPar (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 ≠ 2 → ds' k = ds k

theorem DictPreservesNonPar.refl (ds : DictState) : DictPreservesNonPar ds ds :=
  fun _ _ => rfl

theorem DictPreservesNonPar.update_keyPar (ds : DictState) (u v : ℕ) (val : Option ℕ) :
    DictPreservesNonPar ds (Function.update ds (keyPar u v) val) := fun k hk => by
  by_cases h : k = keyPar u v
  · subst h
    have hmod : (keyPar u v).1 % 4 = 2 := by simp [keyPar]
    exact absurd hmod hk
  · rw [Function.update_of_ne h]

theorem DictPreservesNonPar.preserves_phiDict {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {ds ds' : DictState} (h : DictPreservesNonPar ds ds') (hphi : PhiDictInv G χ ds) :
    PhiDictInv G χ ds' := fun u c => by
  have heq : ds' (keyPhi u c) = ds (keyPhi u c) := h (keyPhi u c) (by simp [keyPhi])
  rw [heq]; exact hphi u c

theorem DictPreservesNonPar.preserves_psiDict {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {ds ds' : DictState} (h : DictPreservesNonPar ds ds') (hpsi : PsiDictInv idMap ds) :
    PsiDictInv idMap ds' := fun u c => by
  have heq : ds' (keyPsi u c) = ds (keyPsi u c) := h (keyPsi u c) (by simp [keyPsi])
  rw [heq]; exact hpsi u c

theorem DictPreservesNonPar.eq_dictHandle {ds ds' : DictState}
    (h : DictPreservesNonPar ds ds') : ds' (3, 0) = ds (3, 0) :=
  h (3, 0) (by decide)

theorem DictPreservesNonPar.eq_dictCap {ds ds' : DictState}
    (h : DictPreservesNonPar ds ds') : ds' (3, 1) = ds (3, 1) :=
  h (3, 1) (by decide)

theorem DictPreservesNonPar.eq_dictColors {ds ds' : DictState}
    (h : DictPreservesNonPar ds ds') : ds' keyDictColors = ds keyDictColors :=
  h keyDictColors (by decide)

theorem DictPreservesNonPar.preserves_dictColorsFit {mode : PaletteMode} {κ : ℕ}
    {ds ds' : DictState} (h : DictPreservesNonPar ds ds') (hfit : DictColorsFit mode κ ds) :
    DictColorsFit mode κ ds' :=
  hfit.of_eq_colors h.eq_dictColors

theorem DictPreservesNonPar.eq_dictKeys {ds ds' : DictState}
    (h : DictPreservesNonPar ds ds') : ds' keyDictKeys = ds keyDictKeys :=
  h keyDictKeys (by decide)

theorem DictPreservesNonPar.preserves_dictKeysFit {mode : PaletteMode} {n : ℕ}
    {ds ds' : DictState} (h : DictPreservesNonPar ds ds') (hfit : DictKeysFit mode n ds) :
    DictKeysFit mode n ds' :=
  hfit.of_eq_keys h.eq_dictKeys

theorem coloringDS_of_preservesNonPar {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds ds' : DictState} (h : DictPreservesNonPar ds ds')
    (htag2 : cfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none) :
    coloringDS w cH cfg G χ ds ≤ coloringDS w cH cfg G χ ds' * Assn.gc := by
  rw [coloringDS_eq]
  refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
    Assn.iSup_le_iff'.mpr fun degL => Assn.iSup_le_iff'.mpr fun activeL =>
    Assn.iSup_le_iff'.mpr fun phiL => Assn.iSup_le_iff'.mpr fun actLen => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  have hS' : ColoringStateInv cfg G χ phiL ds' :=
    { hS with
      phiDict := h.preserves_phiDict hS.phiDict
      dictOpen := h.eq_dictHandle.trans hS.dictOpen
      dictCap := h.eq_dictCap.trans hS.dictCap
      tag2_empty := htag2
      dictColorsFit := h.preserves_dictColorsFit hS.dictColorsFit
      dictKeysFit := h.preserves_dictKeysFit hS.dictKeysFit }
  have hintro := coloringDS_intro (w := w) (cH := cH) hG hS' hW
  simpa only [mul_assoc] using hintro

theorem coloringDS_of_preservesNonPar_multi {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds ds' : DictState} (h : DictPreservesNonPar ds ds')
    (hmode : cfg.mode = .multi) :
    coloringDS w cH cfg G χ ds ≤ coloringDS w cH cfg G χ ds' * Assn.gc :=
  coloringDS_of_preservesNonPar h (fun hsimp => nomatch hsimp.symm.trans hmode)

theorem uCompDS_of_preservesNonPar {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds ds' : DictState} (h : DictPreservesNonPar ds ds')
    (htag2 : cCfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none) :
    uCompDS w uH cCfg uCfg G χ U idMap ds ≤ uCompDS w uH cCfg uCfg G χ U idMap ds' * Assn.gc := by
  rw [uCompDS_eq]
  refine Assn.iSup_le_iff'.mpr fun freshId => Assn.iSup_le_iff'.mpr fun freeTop =>
    Assn.iSup_le_iff'.mpr fun compRecL => Assn.iSup_le_iff'.mpr fun freeL =>
    Assn.iSup_le_iff'.mpr fun ownerL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, hW⟩ => ?_
  have hI' : UCompInv cCfg uCfg G U idMap ds' freshId freeTop compRecL freeL ownerL :=
    { hI with
      psiDict := h.preserves_psiDict hI.psiDict
      dictOpen := h.eq_dictHandle.trans hI.dictOpen
      dictCap := h.eq_dictCap.trans hI.dictCap
      tag2_empty := htag2
      dictColorsFit := h.preserves_dictColorsFit hI.dictColorsFit
      dictKeysFit := h.preserves_dictKeysFit hI.dictKeysFit }
  have hintro := uCompDS_intro (w := w) (uH := uH) (χ := χ) hI' hW
  simpa only [mul_assoc] using hintro

theorem uCompDS_of_preservesNonPar_multi {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds ds' : DictState} (h : DictPreservesNonPar ds ds')
    (hmode : cCfg.mode = .multi) :
    uCompDS w uH cCfg uCfg G χ U idMap ds ≤ uCompDS w uH cCfg uCfg G χ U idMap ds' * Assn.gc :=
  uCompDS_of_preservesNonPar h (fun hsimp => nomatch hsimp.symm.trans hmode)

/-- Lookup the multigraph parallel-edge bucket entry for unordered pair `{u, v}` (`tag = 2`) in
`O(1)` oracle time. -/
wram_def parLookup (fLookup : ℕ) (D, u, v) {
  if u < v {
    r := fLookup(D, 4 * u + 2, v)
    return r
  } else {
    r := fLookup(D, 4 * v + 2, u)
    return r
  }
}

/-- Specification of `parLookup`: symmetric in `(u, v)`, returns `0` if absent or `val + 1` if
`ds (keyPar u v) = some val`. Requires the dictionary at handle `D` to be open. -/
def parLookupSpec (w : ℕ) : OSpec DictState (ℕ × ℕ) where
  pre := fun (u, v) args ds => ⨆ (D : ℕ),
    ⌜args = [D, u, v] ∧ ds (3, 0) = some D ∧ 4 * min u v + 2 < 2 ^ w ∧
      (∀ val, ds (keyPar u v) = some val → val + 1 < 2 ^ w)⌝
  post := fun (u, v) args ds r ds' => ⨆ (D : ℕ),
    ⌜args = [D, u, v] ∧ ds' = ds ∧
      (r = 0 ↔ ds (keyPar u v) = none) ∧
      (∀ val, r = val + 1 ↔ ds (keyPar u v) = some val)⌝

theorem parLookup_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 4 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (parLookup dp.fLookup))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f ((parLookupSpec w).withCost fun _ _ => 35) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨u, v⟩ with hopen hkey hval
  sep_words
  sep_step
  · have hkp : keyPar u v = (4 * u + 2, v) := by
      simp [keyPar, Nat.min_eq_left (le_of_lt hcond), Nat.max_eq_right (le_of_lt hcond)]
    have h4u : 4 * u + 2 < 2 ^ w := by rw [Nat.min_eq_left (le_of_lt hcond)] at hkey; exact hkey
    have hval' : ∀ val, ds (4 * u + 2, v) = some val → val + 1 < 2 ^ w := by rwa [← hkp]
    sep_step from (D, (4 * u + 2, v)) with h0 h1
    rw [← hkp] at h0 h1
    sep_step
  · have hle : v ≤ u := hcond
    have hkp : keyPar u v = (4 * v + 2, u) := by
      simp [keyPar, Nat.min_eq_right hle, Nat.max_eq_left hle]
    have h4v : 4 * v + 2 < 2 ^ w := by rw [Nat.min_eq_right hle] at hkey; exact hkey
    have hval' : ∀ val, ds (4 * v + 2, u) = some val → val + 1 < 2 ^ w := by rwa [← hkp]
    sep_step from (D, (4 * v + 2, u)) with h0 h1
    rw [← hkp] at h0 h1
    sep_step

/-- Insert `(keyPar u v, val)` into the shared dictionary (`tag = 2`) in `O(1)` oracle time,
preserving both `φ'` and `ψ`. -/
wram_def parInsert (fInsert : ℕ) (D, u, v, val) {
  if u < v {
    r := fInsert(D, 4 * u + 2, v, val)
    return 0
  } else {
    r := fInsert(D, 4 * v + 2, u, val)
    return 0
  }
}

/-- Specification of `parInsert`: updates `ds` at `keyPar u v` and preserves all non-parallel-edge
keys (`φ'` and `ψ`). Requires the dictionary at handle `D` to be open with tag-2 live-key count
after insertion within the `K / 8` per-tag budget. -/
def parInsertSpec (w : ℕ) : OSpec DictState (ℕ × ℕ × ℕ) where
  pre := fun (u, v, val) args ds => ⨆ (D : ℕ),
    ⌜args = [D, u, v, val] ∧ ds (3, 0) = some D ∧ 4 * min u v + 2 < 2 ^ w ∧
      ColorInRange ds (max u v) ∧ KeyInRange ds (4 * min u v + 2) ∧
      (∃ K, ds (3, 1) = some K ∧
        LiveTagCardLe (Function.update ds (keyPar u v) (some val)) 2 (K / 8))⌝
  post := fun (u, v, val) args ds r ds' => ⨆ (D : ℕ),
    ⌜args = [D, u, v, val] ∧ r = 0 ∧
      ds' = Function.update ds (keyPar u v) (some val) ∧
      DictPreservesNonPar ds ds'⌝

theorem parInsert_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 4 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (parInsert dp.fInsert))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f ((parInsertSpec w).withCost fun _ _ => 35) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hInsert := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨u, v, val⟩ with hopen hkey hcr hkr hcap
  sep_words
  sep_step
  · have hkp : keyPar u v = (4 * u + 2, v) := by
      simp [keyPar, Nat.min_eq_left (le_of_lt hcond), Nat.max_eq_right (le_of_lt hcond)]
    have h4u : 4 * u + 2 < 2 ^ w := by rw [Nat.min_eq_left (le_of_lt hcond)] at hkey; exact hkey
    have hcr' : ColorInRange ds v := by rwa [Nat.max_eq_right (le_of_lt hcond)] at hcr
    have hkr' : KeyInRange ds (4 * u + 2) := by rwa [Nat.min_eq_left (le_of_lt hcond)] at hkr
    have hcap' : ∃ K, ds (3, 1) = some K ∧
        LiveTagCardLe (Function.update ds (4 * u + 2, v) (some val)) ((4 * u + 2) % 4) (K / 8) := by
      rw [show (4 * u + 2) % 4 = 2 by omega, ← hkp]; exact hcap
    sep_step from (D, 4 * u + 2, v, val)
    rw [← hkp]
    have h1 := DictPreservesNonPar.update_keyPar ds u v (some val)
    sep_step
  · have hle : v ≤ u := hcond
    have hkp : keyPar u v = (4 * v + 2, u) := by
      simp [keyPar, Nat.min_eq_right hle, Nat.max_eq_left hle]
    have h4v : 4 * v + 2 < 2 ^ w := by rw [Nat.min_eq_right hle] at hkey; exact hkey
    have hcr' : ColorInRange ds u := by rwa [Nat.max_eq_left hle] at hcr
    have hkr' : KeyInRange ds (4 * v + 2) := by rwa [Nat.min_eq_right hle] at hkr
    have hcap' : ∃ K, ds (3, 1) = some K ∧
        LiveTagCardLe (Function.update ds (4 * v + 2, u) (some val)) ((4 * v + 2) % 4) (K / 8) := by
      rw [show (4 * v + 2) % 4 = 2 by omega, ← hkp]; exact hcap
    sep_step from (D, 4 * v + 2, u, val)
    rw [← hkp]
    have h1 := DictPreservesNonPar.update_keyPar ds u v (some val)
    sep_step

/-- Delete `keyPar u v` from the shared dictionary (`tag = 2`) in `O(1)` oracle time, preserving
both `φ'` and `ψ`. -/
wram_def parDelete (fDelete : ℕ) (D, u, v) {
  if u < v {
    r := fDelete(D, 4 * u + 2, v)
    return 0
  } else {
    r := fDelete(D, 4 * v + 2, u)
    return 0
  }
}

/-- Specification of `parDelete`: removes `keyPar u v` from `ds` and preserves all non-parallel-edge
keys (`φ'` and `ψ`). Requires the dictionary at handle `D` to be open. -/
def parDeleteSpec (w : ℕ) : OSpec DictState (ℕ × ℕ) where
  pre := fun (u, v) args ds => ⨆ (D : ℕ),
    ⌜args = [D, u, v] ∧ ds (3, 0) = some D ∧ 4 * min u v + 2 < 2 ^ w⌝
  post := fun (u, v) args ds r ds' => ⨆ (D : ℕ),
    ⌜args = [D, u, v] ∧ r = 0 ∧
      ds' = Function.update ds (keyPar u v) none ∧
      DictPreservesNonPar ds ds'⌝

theorem parDelete_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 4 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (parDelete dp.fDelete))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f ((parDeleteSpec w).withCost fun _ _ => 35) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDelete := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨u, v⟩ with hopen hkey
  sep_words
  sep_step
  · have hkp : keyPar u v = (4 * u + 2, v) := by
      simp [keyPar, Nat.min_eq_left (le_of_lt hcond), Nat.max_eq_right (le_of_lt hcond)]
    have h4u : 4 * u + 2 < 2 ^ w := by rw [Nat.min_eq_left (le_of_lt hcond)] at hkey; exact hkey
    sep_step from (D, 4 * u + 2, v)
    rw [← hkp]
    have h1 := DictPreservesNonPar.update_keyPar ds u v none
    sep_step
  · have hle : v ≤ u := hcond
    have hkp : keyPar u v = (4 * v + 2, u) := by
      simp [keyPar, Nat.min_eq_right hle, Nat.max_eq_left hle]
    have h4v : 4 * v + 2 < 2 ^ w := by rw [Nat.min_eq_right hle] at hkey; exact hkey
    sep_step from (D, 4 * v + 2, u)
    rw [← hkp]
    have h1 := DictPreservesNonPar.update_keyPar ds u v none
    sep_step

end Vizing.DS9
