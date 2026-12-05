module

public import Vizing.DS9.ColoringSet
public import Vizing.DS.ColorCount
public import Vizing.DS.VertexSets
public import WordRAM.Syntax

/-!
# Section 9 `ColoringDS` initialization and teardown sub-procedures

Splits `O(m' + κ)` initialization and zeroed teardown of `ColoringDS` (Section 9, `ds.tex`,
never scanning all of `V`) into small verified sub-procedures:

* `colInitEdges`: extracts local endpoints `uArr`, `vArr`, vertex degrees `degArr`, and active
  vertex list `activeArr` in `O(m')` time (`MeetsPriv`).
* `colInitColors`: populates `phiArr`, intrusive DLL buckets `χ^{-1}(c)`, and `colorCount`
  (using a temporary zeroed `cntBuf` returned zeroed) in `O(m' + κ)` time (`MeetsPriv`).
* `colInitDict`: populates the already-open shared dictionary `D` with `φ'` entries `(4*u, c) ↦ e`
  and `(4*v, c) ↦ e` for colored edges in `O(m')` oracle time (without calling `rdictInit`).
* `colClearDeg`: zeroes `degArr[active[i]]` and `activeArr[i]` for `i < actLen` in `O(m')` time
  (`MeetsPriv`, no `V` scan).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Helper: partial graph prefix and degree tracking for `colInitEdges` -/

/-- Prefix of the first `i` edges of `G`: `G.edges` restricted to `{0, …, i - 1}`. -/
def edgePrefix (G : EdgeGraph ℕ ℕ) (i : ℕ) : EdgeGraph ℕ ℕ where
  edges := (Finset.range i).filter (· ∈ G.edges)
  ends := G.ends
  loopless e he := G.loopless e (Finset.mem_filter.mp he).2

theorem edgePrefix_zero (G : EdgeGraph ℕ ℕ) : (edgePrefix G 0).edges = ∅ := by
  simp [edgePrefix]

theorem edgePrefix_full {G : EdgeGraph ℕ ℕ} {m : ℕ} (hE : G.edges = Finset.range m) :
    edgePrefix G m = G := by
  cases G with
  | mk edges ends loopless =>
    dsimp only at hE; subst hE
    simp only [edgePrefix, EdgeGraph.mk.injEq, and_true]
    ext e; simp

theorem deg_edgePrefix_zero (G : EdgeGraph ℕ ℕ) (u : ℕ) : (edgePrefix G 0).deg u = 0 := by
  simp [EdgeGraph.deg, EdgeGraph.incident, edgePrefix]

theorem deg_edgePrefix_succ {G : EdgeGraph ℕ ℕ} {m i u v : ℕ}
    (hE : G.edges = Finset.range m) (hi : i < m) (hends : G.ends i = s(u, v)) (x : ℕ) :
    (edgePrefix G (i + 1)).deg x =
      (edgePrefix G i).deg x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  have hiE : i ∈ G.edges := hE ▸ Finset.mem_range.mpr hi
  have huv : u ≠ v := G.ne_of_ends_eq hiE hends
  have hinc : (edgePrefix G (i + 1)).incident x =
      (if x = u ∨ x = v then {i} else ∅) ∪ (edgePrefix G i).incident x := by
    ext e
    simp only [EdgeGraph.mem_incident, edgePrefix, Finset.mem_filter, Finset.mem_range,
      Finset.mem_union]
    by_cases hei : e = i
    · subst hei
      have hxe : x ∈ G.ends e ↔ x = u ∨ x = v := by rw [hends, Sym2.mem_iff]
      split_ifs with h
      · simp [hiE, hxe.mpr h]
      · simp [hiE, hxe, h]
    · have hlt : e < i + 1 ↔ e < i := by omega
      split_ifs with h <;> simp [hei, hlt]
  have hdisj : Disjoint (if x = u ∨ x = v then ({i} : Finset ℕ) else ∅)
      ((edgePrefix G i).incident x) := by
    split_ifs
    · rw [Finset.disjoint_singleton_left]; simp [edgePrefix]
    · exact Finset.disjoint_empty_left _
  rw [EdgeGraph.deg, EdgeGraph.deg, hinc, Finset.card_union_of_disjoint hdisj]
  by_cases hxu : x = u
  · subst hxu; simp [huv, Nat.add_comm]
  · by_cases hxv : x = v
    · subst hxv; simp [hxu, Nat.add_comm]
    · simp [hxu, hxv]

/-- Invariant for the `colInitEdges` loop after processing `i` edges. -/
structure EdgeInitInv (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (i : ℕ)
    (uL vL degL activeL : List ℕ) (actLen : ℕ) : Prop where
  i_le : i ≤ cfg.m
  uL_len : uL.length = cfg.m
  vL_len : vL.length = cfg.m
  ends_done : ∀ e < i,
    uL.getD e 0 < cfg.n ∧ vL.getD e 0 < cfg.n ∧ G.ends e = s(uL.getD e 0, vL.getD e 0)
  degL_len : degL.length = cfg.n
  degL_eq : ∀ x < cfg.n, degL.getD x 0 = (edgePrefix G i).deg x
  activeL_len : activeL.length = 2 * cfg.m
  actLen_eq : actLen = (activeVerts (edgePrefix G i) cfg.n).card
  actLen_le : actLen ≤ 2 * i
  active_nodup : (activeL.take actLen).Nodup
  active_toFinset : (activeL.take actLen).toFinset = activeVerts (edgePrefix G i) cfg.n
  active_zero : ∀ k, actLen ≤ k → k < 2 * cfg.m → activeL.getD k 0 = 0

/-- Single-vertex update helper for `degL` and `activeL` when adding vertex `x < n`. -/
private theorem add_active_step {activeL : List ℕ} {actLen cap : ℕ} {S : Finset ℕ} {x : ℕ}
    (hlen : activeL.length = cap) (hlt : actLen < cap)
    (hnd : (activeL.take actLen).Nodup) (hfin : (activeL.take actLen).toFinset = S)
    (hzero : ∀ k, actLen ≤ k → k < cap → activeL.getD k 0 = 0) (hnot : x ∉ S) :
    ((activeL.set actLen x).take (actLen + 1)).Nodup ∧
    ((activeL.set actLen x).take (actLen + 1)).toFinset = insert x S ∧
    (∀ k, actLen + 1 ≤ k → k < cap → (activeL.set actLen x).getD k 0 = 0) := by
  have htake : (activeL.set actLen x).take (actLen + 1) = activeL.take actLen ++ [x] := by
    refine List.ext_getElem (by simp [hlen]; omega) fun j hj₁ hj₂ => ?_
    simp only [List.getElem_take, List.getElem_set]
    by_cases hja : j < actLen
    · rw [List.getElem_append_left (by simp [hlen]; omega)]
      simp [show actLen ≠ j by omega]
    · have hjeq : j = actLen := by simp [hlen] at hj₁; omega
      subst hjeq
      rw [List.getElem_append_right (by simp [hlen, Nat.le_of_lt hlt])]
      simp [hlen, Nat.le_of_lt hlt]
  have hx_not_take : x ∉ activeL.take actLen := fun hm =>
    hnot (hfin ▸ List.mem_toFinset.mpr hm)
  refine ⟨?_, ?_, ?_⟩
  · rw [htake, List.nodup_append]
    exact ⟨hnd, List.nodup_singleton x, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h => hx_not_take (h ▸ ha)⟩
  · rw [htake, List.toFinset_append, hfin, List.toFinset_cons, List.toFinset_nil]
    ext y; simp
  · intro k hk1 hk2
    rw [getD_set_eq]; simp only [show k ≠ actLen by omega, false_and, ↓reduceIte]
    exact hzero k (by omega) hk2

/-- Update `degL` and `activeL` for one endpoint `u < n` (helper for `colInitEdges`). -/
wram_def colAddVert (degArr, activeArr, actLen, u) {
  d := mem[degArr + u]
  if d == 0 {
    mem[activeArr + actLen] := u
    actLen := actLen + 1
  }
  mem[degArr + u] := d + 1
  return actLen
}

/-- Specification of `colAddVert`: increments `degL[u]` and appends `u` to `activeL` if `degL[u] = 0`. -/
def colAddVertSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (degL, activeL, actLen, u) args => ⨆ (degArr : ℕ) (activeArr : ℕ),
    ⌜args = [degArr, activeArr, actLen, u] ∧ u < degL.length ∧
      (degL.getD u 0 = 0 → actLen < activeL.length) ∧
      degL.getD u 0 + 1 < 2 ^ w ∧ actLen + 1 < 2 ^ w⌝ *
    Assn.list degArr degL * Assn.list activeArr activeL
  post := fun (degL, activeL, actLen, u) args actLen' => ⨆ (degArr : ℕ) (activeArr : ℕ),
    ⌜args = [degArr, activeArr, actLen, u] ∧
      actLen' = (if degL.getD u 0 = 0 then actLen + 1 else actLen)⌝ *
    Assn.list degArr (degL.set u (degL.getD u 0 + 1)) *
    Assn.list activeArr (if degL.getD u 0 = 0 then activeL.set actLen u else activeL)

theorem colAddVert_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some colAddVert) :
    MeetsPriv w p f ((colAddVertSpec w).withCost fun _ _ => 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨degL, activeL, actLen, u⟩ with hu hcap hd_lt ha_lt
  sep_words
  have hdu : degL[u]'hu = degL.getD u 0 := (List.getD_eq_getElem degL 0 hu).symm
  sep_step; sep_step
  · have hd0 : degL.getD u 0 = 0 := hdu.symm.trans hcond
    have halt : actLen < activeL.length := hcap hd0
    simp only [hd0, ↓reduceIte]
    sep_run
  · have hdne : degL.getD u 0 ≠ 0 := fun h0 => hcond (hdu.trans h0)
    simp only [hdne, ↓reduceIte]
    sep_run

/-! ### `colInitEdges`: extract subgraph endpoints, degrees, and active vertices -/

/-- Extract `uArr`, `vArr`, `degArr`, `activeArr`, and write `actLen` to `cH + 4` in `O(m')` time. -/
wram_def colInitEdges (fAddVert : ℕ) (cH, globalU, globalV, sub) {
  m := mem[cH + 1]
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  degArr := mem[cH + 7]
  activeArr := mem[cH + 8]
  actLen := 0
  for i in 0 .. m {
    gid := mem[sub + i]
    u := mem[globalU + gid]
    v := mem[globalV + gid]
    mem[uArr + i] := u
    mem[vArr + i] := v
    actLen := fAddVert(degArr, activeArr, actLen, u)
    actLen := fAddVert(degArr, activeArr, actLen, v)
  }
  mem[cH + 4] := actLen
  return actLen
}

/-- Specification of `colInitEdges`: builds `uArr`, `vArr`, `degArr`, `activeArr` and `actLen`
satisfying `ColoringGraphInv` from zeroed arrays in `O(m')` time (no scan of `V`). -/
def colInitEdgesSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, G, gU, gV, subL) args => ⨆ (cH : ℕ) (globalU : ℕ) (globalV : ℕ) (sub : ℕ),
    ⌜args = [cH, globalU, globalV, sub] ∧
      1 ≤ cfg.m ∧ 1 ≤ cfg.κ ∧ G.edges = Finset.range cfg.m ∧
      subL.length = cfg.m ∧ gU.length = gV.length ∧
      (∀ e < cfg.m, subL.getD e 0 < gU.length ∧
        gU.getD (subL.getD e 0) 0 < cfg.n ∧
        gV.getD (subL.getD e 0) 0 < cfg.n ∧
        G.ends e = s(gU.getD (subL.getD e 0) 0, gV.getD (subL.getD e 0) 0)) ∧
      2 * cfg.m + 1 < 2 ^ w ∧ cfg.n < 2 ^ w⌝ *
    Assn.list cH (cfg.header 0) *
    Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m *
    Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m) *
    Assn.list globalU gU * Assn.list globalV gV * Assn.list sub subL
  post := fun (cfg, G, gU, gV, subL) args actLen =>
    ⨆ (cH : ℕ) (globalU : ℕ) (globalV : ℕ) (sub : ℕ)
      (uL : List ℕ) (vL : List ℕ) (degL : List ℕ) (activeL : List ℕ),
      ⌜args = [cH, globalU, globalV, sub] ∧
        ColoringGraphInv cfg G uL vL degL activeL actLen⌝ *
      Assn.list cH (cfg.header actLen) *
      Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
      Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL *
      Assn.list globalU gU * Assn.list globalV gV * Assn.list sub subL

private theorem edgeInitInv_step {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {i u v : ℕ}
    {uL vL degL activeL : List ℕ} {actLen : ℕ}
    (hE : G.edges = Finset.range cfg.m) (hi : i < cfg.m)
    (hu : u < cfg.n) (hv : v < cfg.n) (hends : G.ends i = s(u, v))
    (hI : EdgeInitInv cfg G i uL vL degL activeL actLen) :
    let act1 := if degL.getD u 0 = 0 then actLen + 1 else actLen
    let deg1 := degL.set u (degL.getD u 0 + 1)
    let active1 := if degL.getD u 0 = 0 then activeL.set actLen u else activeL
    let act2 := if deg1.getD v 0 = 0 then act1 + 1 else act1
    let deg2 := deg1.set v (deg1.getD v 0 + 1)
    let active2 := if deg1.getD v 0 = 0 then active1.set act1 v else active1
    EdgeInitInv cfg G (i + 1) (uL.set i u) (vL.set i v) deg2 active2 act2 := by
  intro act1 deg1 active1 act2 deg2 active2
  have hiE : i ∈ G.edges := hE ▸ Finset.mem_range.mpr hi
  have huv : u ≠ v := G.ne_of_ends_eq hiE hends
  have hdl := hI.degL_len; have hal := hI.activeL_len
  have hdeg1_eq : ∀ x < cfg.n, deg1.getD x 0 = (edgePrefix G i).deg x + (if x = u then 1 else 0) := by
    intro x hx
    dsimp only [deg1]; rw [getD_set_eq]
    by_cases hxu : x = u
    · subst hxu; simp only [hdl, hu, and_true, ↓reduceIte, hI.degL_eq x hx]
    · simp only [hxu, false_and, ↓reduceIte, Nat.add_zero, hI.degL_eq x hx]
  have hdeg2_eq : ∀ x < cfg.n, deg2.getD x 0 = (edgePrefix G (i + 1)).deg x := by
    intro x hx
    dsimp only [deg2]; rw [getD_set_eq, deg_edgePrefix_succ hE hi hends x]
    by_cases hxv : x = v
    · subst hxv
      have hd1len : deg1.length = cfg.n := by simp [deg1, hdl]
      simp only [hd1len, hv, and_true, ↓reduceIte, hdeg1_eq x hx]
    · simp only [hxv, false_and, ↓reduceIte, hdeg1_eq x hx]; omega
  have hact1_props : (active1.take act1).Nodup ∧
      (active1.take act1).toFinset = insert u (activeVerts (edgePrefix G i) cfg.n) ∧
      (∀ k, act1 ≤ k → k < 2 * cfg.m → active1.getD k 0 = 0) ∧
      active1.length = 2 * cfg.m ∧ act1 ≤ 2 * i + 1 := by
    by_cases hdu0 : degL.getD u 0 = 0
    · have hu_not : u ∉ activeVerts (edgePrefix G i) cfg.n := by
        rw [mem_activeVerts, ← hI.degL_eq u hu]; omega
      have hstep := add_active_step hal (by have := hI.actLen_le; omega) hI.active_nodup
        hI.active_toFinset hI.active_zero hu_not
      simp only [act1, active1, hdu0, ↓reduceIte]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2, by simp [hal], by have := hI.actLen_le; omega⟩
    · have hu_mem : u ∈ activeVerts (edgePrefix G i) cfg.n := by
        rw [mem_activeVerts, ← hI.degL_eq u hu]; exact ⟨hu, by omega⟩
      simp only [act1, active1, hdu0, ↓reduceIte]
      exact ⟨hI.active_nodup, by rw [hI.active_toFinset, Finset.insert_eq_of_mem hu_mem],
        hI.active_zero, hal, by have := hI.actLen_le; omega⟩
  have hS_next : activeVerts (edgePrefix G (i + 1)) cfg.n =
      insert v (insert u (activeVerts (edgePrefix G i) cfg.n)) := by
    ext x
    simp only [mem_activeVerts, Finset.mem_insert, deg_edgePrefix_succ hE hi hends x]
    by_cases hxv : x = v
    · subst hxv; simp [hv]
    · by_cases hxu : x = u
      · subst hxu; simp [hu, huv]
      · simp [hxv, hxu]
  have hact2_props : (active2.take act2).Nodup ∧
      (active2.take act2).toFinset = activeVerts (edgePrefix G (i + 1)) cfg.n ∧
      (∀ k, act2 ≤ k → k < 2 * cfg.m → active2.getD k 0 = 0) ∧
      active2.length = 2 * cfg.m ∧ act2 ≤ 2 * (i + 1) := by
    rw [hS_next]
    by_cases hdv0 : deg1.getD v 0 = 0
    · have hv_not : v ∉ insert u (activeVerts (edgePrefix G i) cfg.n) := by
        simp only [Finset.mem_insert, mem_activeVerts, not_or]
        have hdv' := hdeg1_eq v hv
        simp only [huv.symm, ↓reduceIte, Nat.add_zero] at hdv'
        exact ⟨huv.symm, fun h => by omega⟩
      have hstep := add_active_step hact1_props.2.2.2.1 (by omega) hact1_props.1
        hact1_props.2.1 hact1_props.2.2.1 hv_not
      simp only [act2, active2, hdv0, ↓reduceIte]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2, by simp [hact1_props.2.2.2.1], by omega⟩
    · have hv_mem : v ∈ insert u (activeVerts (edgePrefix G i) cfg.n) := by
        rw [Finset.mem_insert]; right
        have hdv' := hdeg1_eq v hv
        simp only [huv.symm, ↓reduceIte, Nat.add_zero] at hdv'
        exact mem_activeVerts.mpr ⟨hv, by omega⟩
      simp only [act2, active2, hdv0, ↓reduceIte]
      exact ⟨hact1_props.1, by rw [hact1_props.2.1, Finset.insert_eq_of_mem hv_mem],
        hact1_props.2.2.1, hact1_props.2.2.2.1, by omega⟩
  have hcard : act2 = (activeVerts (edgePrefix G (i + 1)) cfg.n).card := by
    rw [← hact2_props.2.1, List.toFinset_card_of_nodup hact2_props.1, List.length_take,
      hact2_props.2.2.2.1]
    omega
  refine ⟨by omega, by simp [hI.uL_len], by simp [hI.vL_len], ?_,
    by simp [deg2, deg1, hdl], hdeg2_eq, hact2_props.2.2.2.1, hcard, hact2_props.2.2.2.2,
    hact2_props.1, hact2_props.2.1, hact2_props.2.2.1⟩
  intro e he
  rw [getD_set_eq, getD_set_eq]
  by_cases hei : e = i
  · subst hei; simp [hI.uL_len, hI.vL_len, hi, hu, hv, hends]
  · simp only [hei, false_and, ↓reduceIte]; exact hI.ends_done e (by omega)

theorem colInitEdges_meetsPriv {w : ℕ} {p : Program} {f fAddVert : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (colInitEdges fAddVert))
    (hAdd : MeetsPriv w p fAddVert ((colAddVertSpec w).withCost fun _ _ => 50)) :
    MeetsPriv w p f ((colInitEdgesSpec w).withCost fun x _ => 170 * x.1.m + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hAdd' := hAdd isPriv
  sep_enter ⟨cfg, G, gU, gV, subL⟩ with hm1 hκ1 hE hsubL hgUV hends hm2w hn2w
  sep_words
  rw [Assn.free, Assn.free, Assn.free, Assn.free]
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [ColoringCfg.header] at hdegArr; subst hdegArr
  sep_step; dsimp [ColoringCfg.header] at hactiveArr; subst hactiveArr
  sep_step
  have hI0 : EdgeInitInv cfg G 0 (List.replicate cfg.m 0) (List.replicate cfg.m 0)
      (List.replicate cfg.n 0) (List.replicate (2 * cfg.m) 0) 0 := by
    have hact0 : activeVerts (edgePrefix G 0) cfg.n = ∅ := by
      ext x; simp [activeVerts, deg_edgePrefix_zero]
    refine ⟨Nat.zero_le _, by simp, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
      by simp, fun x hx => by rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate, deg_edgePrefix_zero],
      by simp, by simp [hact0], le_rfl, by simp, by simp [hact0],
      fun k _ hk => by rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]⟩
  sep_for (fun i (s : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, globalU, globalV, sub, cfg.m, cfg.uArr, cfg.vArr, cfg.degArr, cfg.activeArr,
        s.2.2.2.2.1, i, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2],
      (),
      EdgeInitInv cfg G i s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1,
      155 * (cfg.m - i) + 25,
      [Assn.list cH (cfg.header 0),
        Assn.list cfg.uArr s.1, Assn.list cfg.vArr s.2.1,
        Assn.list cfg.degArr s.2.2.1, Assn.list cfg.activeArr s.2.2.2.1,
        Assn.list globalU gU, Assn.list globalV gV, Assn.list sub subL]⟩)
    with ⟨uL, vL, degL, activeL, actLen, gid0, u0, v0⟩
  · -- Loop body for edge `i`
    obtain ⟨hgid_lt, hu_lt, hv_lt, hend_i⟩ := hends i hhi
    have hgid_eq : ∀ h, subL[i]'h = subL.getD i 0 := fun h => (List.getD_eq_getElem subL 0 h).symm
    have hu_eq : ∀ h1 h2, gU[subL[i]'h1]'h2 = gU.getD (subL.getD i 0) 0 := fun h1 h2 => by
      rw [← List.getD_eq_getElem gU 0 h2, hgid_eq h1]
    have hv_eq : ∀ h1 h2, gV[subL[i]'h1]'h2 = gV.getD (subL.getD i 0) 0 := fun h1 h2 => by
      rw [← List.getD_eq_getElem gV 0 h2, hgid_eq h1]
    have hdl := hinv.degL_len; have hal := hinv.activeL_len
    have hul := hinv.uL_len; have hvl := hinv.vL_len
    have hdeg_le : ∀ x < cfg.n, degL.getD x 0 ≤ i := by
      intro x hx
      rw [hinv.degL_eq x hx, EdgeGraph.deg]
      calc ((edgePrefix G i).incident x).card ≤ (edgePrefix G i).edges.card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (Finset.range i).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = i := Finset.card_range i
    have hu_deg_lt : degL.getD (gU.getD (subL.getD i 0) 0) 0 + 1 < 2 ^ w := by
      have := hdeg_le _ hu_lt; wr_omega
    have hv_deg_lt : (degL.set (gU.getD (subL.getD i 0) 0)
        (degL.getD (gU.getD (subL.getD i 0) 0) 0 + 1)).getD (gV.getD (subL.getD i 0) 0) 0 + 1 < 2 ^ w := by
      rw [getD_set_eq]
      split_ifs
      · have := hdeg_le _ hu_lt; wr_omega
      · have := hdeg_le _ hv_lt; wr_omega
    have ha_lt1 : actLen < 2 * cfg.m := by have := hinv.actLen_le; wr_omega
    have ha_lt2 : (if degL.getD (gU.getD (subL.getD i 0) 0) 0 = 0 then actLen + 1 else actLen) < 2 * cfg.m := by
      split_ifs <;> (have := hinv.actLen_le; wr_omega)
    have hu_eq' : ∀ h, gU[subL.getD i 0]'h = gU.getD (subL.getD i 0) 0 :=
      fun h => (List.getD_eq_getElem gU 0 h).symm
    have hv_eq' : ∀ h, gV[subL.getD i 0]'h = gV.getD (subL.getD i 0) 0 :=
      fun h => (List.getD_eq_getElem gV 0 h).symm
    sep_step; simp only [hgid_eq] at *
    sep_step; simp only [hu_eq'] at *
    sep_step; simp only [hv_eq'] at *
    sep_step; sep_step
    sep_step from (degL, activeL, actLen, gU.getD (subL.getD i 0) 0)
    sep_step from (degL.set (gU.getD (subL.getD i 0) 0) (degL.getD (gU.getD (subL.getD i 0) 0) 0 + 1),
      if degL.getD (gU.getD (subL.getD i 0) 0) 0 = 0 then activeL.set actLen (gU.getD (subL.getD i 0) 0) else activeL,
      if degL.getD (gU.getD (subL.getD i 0) 0) 0 = 0 then actLen + 1 else actLen,
      gV.getD (subL.getD i 0) 0)
    · intro _; split_ifs <;> (simp [hal]; have := hinv.actLen_le; omega)
    · subst_vars; exact edgeInitInv_step hE hhi hu_lt hv_lt hend_i hinv
  · -- After loop: write `mem[cH + 4] := actLen` and return `actLen`
    have hhdr_set : (cfg.header 0).set 4 actLen = cfg.header actLen := rfl
    sep_step
    rw [hhdr_set]
    sep_run
    have hfull := edgePrefix_full hE
    refine ⟨hm1, hκ1, hE, hinv.uL_len, hinv.vL_len, hinv.ends_done,
      hinv.degL_len, fun u hu => by rw [hinv.degL_eq u hu, hfull],
      hinv.activeL_len, by rw [hinv.actLen_eq, hfull],
      by have := hinv.actLen_le; exact this,
      hinv.active_nodup, by rw [hinv.active_toFinset, hfull], hinv.active_zero⟩

/-! ### `colInitColors`: populate `phiArr`, `dllBuckets`, and `colorCount` -/

/-- Populate `phiArr`, `ccHead/Prev/Next`, and `colorCount` from `colIn` using zeroed temporary
`cntBuf[0..κ-1]` (which is zeroed again before returning), in `O(m' + κ)` time. -/
wram_def colInitColors (fPrepend fCCInit fZero : ℕ) (cH, colIn, cntBuf) {
  m := mem[cH + 1]
  κ := mem[cH + 2]
  phiArr := mem[cH + 9]
  ccHead := mem[cH + 10]
  ccPrev := mem[cH + 11]
  ccNext := mem[cH + 12]
  ccBase := mem[cH + 13]
  for i in 0 .. m {
    c := mem[colIn + i]
    mem[phiArr + i] := c
    r := fPrepend(ccHead, ccPrev, ccNext, c, i)
    if 0 < c {
      mem[cntBuf + (c - 1)] := mem[cntBuf + (c - 1)] + 1
    }
  }
  r := fCCInit(ccBase, κ, m, cntBuf)
  r := fZero(cntBuf, κ)
  return 0
}

/-- Prefix bucket map after inserting edges `0 .. i - 1`. -/
def colBucketPrefix (i : ℕ) (χ : ℕ → Option ℕ) (e : ℕ) : Option ℕ :=
  if e < i then some ((χ e).getD 0) else none

/-- Prefix count of color `c0 + 1` among edges `0 .. i - 1`. -/
def colCountPrefix (i : ℕ) (χ : ℕ → Option ℕ) (c0 : ℕ) : ℕ :=
  ((Finset.range i).filter fun e => χ e = some (c0 + 1)).card

theorem colCountPrefix_full {G : EdgeGraph ℕ ℕ} {m : ℕ} {χ : ℕ → Option ℕ}
    (hE : G.edges = Finset.range m) (c0 : ℕ) :
    colCountPrefix m χ c0 = colCountFn G χ c0 := by
  simp [colCountPrefix, colCountFn, EdgeGraph.colorCount, EdgeGraph.colorClass, hE]

/-- Specification of `colInitColors`: initializes `phiArr`, `dllBuckets`, and `colorCount` from
`colInL`, returning temporary `cntBuf` zeroed (`Assn.free cntBuf cfg.κ`) in `O(m' + κ)` time. -/
def colInitColorsSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × List ℕ × ℕ) where
  pre := fun (cfg, G, χ, colInL, actLen) args => ⨆ (cH : ℕ) (colIn : ℕ) (cntBuf : ℕ),
    ⌜args = [cH, colIn, cntBuf] ∧
      1 ≤ cfg.m ∧ 1 ≤ cfg.κ ∧ G.edges = Finset.range cfg.m ∧
      G.IsPartialColoring cfg.κ χ ∧
      colInL.length = cfg.m ∧ (∀ e < cfg.m, colInL.getD e 0 = (χ e).getD 0) ∧
      ColoringWordOk w cfg⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.free cfg.phiArr cfg.m *
    Assn.free cfg.ccHead (cfg.κ + 1) * Assn.free cfg.ccPrev cfg.m * Assn.free cfg.ccNext cfg.m *
    Assn.free cfg.ccBase (3 * cfg.κ + cfg.m + 4) *
    Assn.list colIn colInL * Assn.free cntBuf cfg.κ
  post := fun (cfg, G, χ, colInL, actLen) args v =>
    ⨆ (cH : ℕ) (colIn : ℕ) (cntBuf : ℕ) (phiL : List ℕ),
      ⌜args = [cH, colIn, cntBuf] ∧ v = 0 ∧
        phiL.length = cfg.m ∧ (∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0)⌝ *
      Assn.list cH (cfg.header actLen) *
      Assn.list cfg.phiArr phiL *
      dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
      colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
      Assn.list colIn colInL * Assn.free cntBuf cfg.κ

theorem colInitColors_meetsPriv {w : ℕ} {p : Program} {f fPrepend fCCInit fZero : ℕ}
    (hw : 13 < 2 ^ w)
    (hp : p.procs[f]? = some (colInitColors fPrepend fCCInit fZero))
    (hPrepend : MeetsPriv w p fPrepend ((dllPrependSpec w).withCost fun _ _ => 65))
    (hCCInit : MeetsPriv w p fCCInit (colorCountInitSpec.withCost fun x _ =>
      160 * x.2.length + 95 * maxCount x.2.length (fun c => x.2.getD c 0) + 230))
    (hZero : MeetsPriv w p fZero (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14)) :
    MeetsPriv w p f ((colInitColorsSpec w).withCost fun x _ =>
      210 * x.1.m + 185 * x.1.κ + 350) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hPrepend' := hPrepend isPriv
  have hCCInit' := hCCInit isPriv
  have hZero' := hZero isPriv
  sep_enter ⟨cfg, G, χ, colInL, actLen⟩ with hm1 hκ1 hE hproper hcolLen hcolEq hW
  sep_words
  sep_apply dllBuckets_of_free cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m
  have hfree_phi : Assn.free cfg.phiArr cfg.m = Assn.list cfg.phiArr (List.replicate cfg.m 0) := rfl
  have hfree_cnt : Assn.free cntBuf cfg.κ = Assn.list cntBuf (List.replicate cfg.κ 0) := rfl
  rw [hfree_phi, hfree_cnt]
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at hκ; subst hκ
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_step; dsimp [ColoringCfg.header] at hccHead; subst hccHead
  sep_step; dsimp [ColoringCfg.header] at hccPrev; subst hccPrev
  sep_step; dsimp [ColoringCfg.header] at hccNext; subst hccNext
  sep_step; dsimp [ColoringCfg.header] at hccBase; subst hccBase
  have hcb0 : (fun _ => (none : Option ℕ)) = colBucketPrefix 0 χ := by
    funext e; simp [colBucketPrefix]
  rw [hcb0]
  have hcnt0 : (List.replicate cfg.κ 0) = (List.range cfg.κ).map (colCountPrefix 0 χ) := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    simp [colCountPrefix]
  rw [hcnt0]
  sep_for (fun i (s : List ℕ × ℕ × ℕ) =>
    ⟨[cH, colIn, cntBuf, cfg.m, cfg.κ, cfg.phiArr, cfg.ccHead, cfg.ccPrev, cfg.ccNext, cfg.ccBase,
        i, s.2.1, s.2.2],
      (),
      i ≤ cfg.m ∧ s.1.length = cfg.m ∧ (∀ e < i, s.1.getD e 0 = (χ e).getD 0),
      105 * (cfg.m - i) + 185 * cfg.κ + 95 * cfg.m + 290,
      [Assn.list cH (cfg.header actLen),
        Assn.list cfg.phiArr s.1,
        dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucketPrefix i χ),
        Assn.free cfg.ccBase (3 * cfg.κ + cfg.m + 4),
        Assn.list colIn colInL,
        Assn.list cntBuf ((List.range cfg.κ).map (colCountPrefix i χ))]⟩)
    with ⟨phiL, ctmp, rtmp⟩
  · -- Loop body for edge `i`
    have hci : colInL[i]'(by wr_omega) = (χ i).getD 0 := by
      have := hcolEq i hhi; rwa [List.getD_eq_getElem colInL 0 (by wr_omega)] at this
    have hc_le : (χ i).getD 0 ≤ cfg.κ := by
      rcases Option.eq_none_or_eq_some (χ i) with h0 | ⟨c, hc⟩
      · simp [h0]
      · simp only [hc, Option.getD_some]
        exact (hproper.color_bounds (hE ▸ Finset.mem_range.mpr hhi) hc).2
    have hcb_none : colBucketPrefix i χ i = none := by simp [colBucketPrefix]
    have hcb_upd : Function.update (colBucketPrefix i χ) i (some ((χ i).getD 0)) =
        colBucketPrefix (i + 1) χ := by
      funext e; simp only [colBucketPrefix]
      by_cases hei : e = i
      · subst hei; simp
      · rw [Function.update_of_ne hei]; simp only [colBucketPrefix, show e < i + 1 ↔ e < i by omega]
    have hphi_step : ∀ e < i + 1, (phiL.set i ((χ i).getD 0)).getD e 0 = (χ e).getD 0 := by
      intro e he
      rw [getD_set_eq]
      by_cases hei : e = i
      · subst hei; simp only [hinv_1, hhi, and_true, ↓reduceIte]
      · simp only [hei, false_and, ↓reduceIte]; exact hinv_2 e (by omega)
    have hm_lt : cfg.m < 2 ^ w := hW.m_lt
    sep_step; rw [hci]
    sep_step
    sep_step from (cfg.κ + 1, cfg.m, colBucketPrefix i χ)
    rw [hcb_upd]
    sep_step
    · -- `0 < (χ i).getD 0`: increment `cntBuf[(χ i).getD 0 - 1]`
      set ci := (χ i).getD 0 with hci_def
      have hchi_some : χ i = some ci := by
        rcases Option.eq_none_or_eq_some (χ i) with h0 | ⟨c, hc⟩
        · simp [hci_def, h0] at hcond
        · simp [hci_def, hc]
      have hc0_lt : ci - 1 < cfg.κ := by omega
      have hcnt_le : colCountPrefix i χ (ci - 1) ≤ i := by
        calc colCountPrefix i χ (ci - 1) ≤ (Finset.range i).card :=
              Finset.card_filter_le _ _
          _ = i := Finset.card_range i
      have hcnt_lt_w : colCountPrefix i χ (ci - 1) + 1 < 2 ^ w := by wr_omega
      have hset_cnt : ((List.range cfg.κ).map (colCountPrefix i χ)).set (ci - 1)
            (colCountPrefix i χ (ci - 1) + 1) =
          (List.range cfg.κ).map (colCountPrefix (i + 1) χ) := by
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
        rw [List.getElem_set]
        simp only [List.getElem_map, List.getElem_range, colCountPrefix, Finset.range_add_one,
          Finset.filter_insert]
        by_cases hjc : j = ci - 1
        · subst hjc
          have hceq : ci - 1 + 1 = ci := by omega
          simp only [↓reduceIte, hchi_some, hceq]
          rw [Finset.card_insert_of_notMem (by simp)]
        · have hcne : ¬(ci = j + 1) := by omega
          simp only [Ne.symm hjc, ↓reduceIte, hchi_some, Option.some.injEq, hcne]
      sep_run
      · simp only [List.getElem_map, List.getElem_range]; exact hcnt_lt_w
      · simpa only [List.getElem_map, List.getElem_range] using hset_cnt
    · -- `(χ i).getD 0 = 0`: `cntBuf` unchanged
      have hchi_none : χ i = none := by
        rcases Option.eq_none_or_eq_some (χ i) with h0 | ⟨c, hc⟩
        · exact h0
        · have := (hproper.color_bounds (hE ▸ Finset.mem_range.mpr hhi) hc).1
          simp [hc] at hcond; omega
      have hcnt_same : (List.range cfg.κ).map (colCountPrefix i χ) =
          (List.range cfg.κ).map (colCountPrefix (i + 1) χ) := by
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
        simp [colCountPrefix, Finset.range_add_one, Finset.filter_insert, hchi_none]
      rw [hcnt_same]
      sep_run
  · -- After loop: call `colorCountInit` and `arrZero`
    have hcb_full : colBucketPrefix cfg.m χ = colBucket cfg.m χ := rfl
    rw [hcb_full]
    let cntL := (List.range cfg.κ).map (colCountPrefix cfg.m χ)
    have hcntL_len : cntL.length = cfg.κ := by simp [cntL]
    have hcntL_getD : ∀ c0, cntL.getD c0 0 = if c0 < cfg.κ then colCountFn G χ c0 else 0 := by
      intro c0
      by_cases hc : c0 < cfg.κ
      · rw [List.getD_eq_getElem cntL 0 (by simp [cntL, hc])]
        simp [cntL, hc, colCountPrefix_full hE]
      · rw [List.getD_eq_default cntL 0 (by simp [cntL]; omega)]; simp [hc]
    have hcntL_le : ∀ c < cntL.length, cntL.getD c 0 ≤ cfg.m := by
      intro c hc; rw [hcntL_len] at hc; rw [hcntL_getD c]; simp only [hc, ↓reduceIte]
      simp only [colCountFn, EdgeGraph.colorCount]
      calc (G.colorClass χ (c + 1)).card ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = cfg.m := by rw [hE, Finset.card_range]
    have hmax_le : maxCount cntL.length (fun c => cntL.getD c 0) ≤ cfg.m :=
      maxCount_le_of_forall hcntL_le
    sep_step from (cfg.m, cntL)
    sep_step from cntL
    have hcc_congr : colorCount cfg.ccBase cfg.κ cfg.m (fun c => cntL.getD c 0) =
        colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) := by
      have hge_eq : ∀ v, countGE cfg.κ (fun c => cntL.getD c 0) v = countGE cfg.κ (colCountFn G χ) v := by
        intro v; unfold countGE; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> rintro ⟨hc, hle⟩ <;> refine ⟨hc, ?_⟩
        · have h := hcntL_getD c; simp only [hc, ↓reduceIte] at h; rwa [← h]
        · have h := hcntL_getD c; simp only [hc, ↓reduceIte] at h; rwa [h]
      unfold colorCount
      congr 1; funext cntA; congr 1; funext ord; congr 1; funext pos; congr 1; funext ge
      have hiff : ColorCountInv cfg.κ cfg.m (fun c => cntL.getD c 0) cntA ord pos ge ↔
          ColorCountInv cfg.κ cfg.m (colCountFn G χ) cntA ord pos ge := by
        constructor <;> intro hI
        · exact {
            cntL_len := hI.cntL_len, ord_len := hI.ord_len, pos_len := hI.pos_len, ge_len := hI.ge_len,
            cnt_le := fun c hc => by have := hI.cnt_le c hc; rw [hcntL_getD c] at this; simpa [hc] using this,
            cntL_eq := fun c hc => by have := hI.cntL_eq c hc; rw [hcntL_getD c] at this; simpa [hc] using this,
            ord_lt := hI.ord_lt, pos_lt := hI.pos_lt, ord_pos := hI.ord_pos, pos_ord := hI.pos_ord,
            ge_eq := fun v hv => by rw [hI.ge_eq v hv, hge_eq v],
            ord_bucket := fun i hi v hv => by
              have hb := hI.ord_bucket i hi v hv
              have ho := hI.ord_lt i hi
              rw [hge_eq v, hcntL_getD (ord.getD i 0)] at hb
              simp only [ho, ↓reduceIte] at hb
              exact hb }
        · exact {
            cntL_len := hI.cntL_len, ord_len := hI.ord_len, pos_len := hI.pos_len, ge_len := hI.ge_len,
            cnt_le := fun c hc => by rw [hcntL_getD c]; simpa [hc] using hI.cnt_le c hc,
            cntL_eq := fun c hc => by rw [hcntL_getD c]; simpa [hc] using hI.cntL_eq c hc,
            ord_lt := hI.ord_lt, pos_lt := hI.pos_lt, ord_pos := hI.ord_pos, pos_ord := hI.pos_ord,
            ge_eq := fun v hv => by rw [hI.ge_eq v hv, hge_eq v],
            ord_bucket := fun i hi v hv => by
              have hb := hI.ord_bucket i hi v hv
              have ho := hI.ord_lt i hi
              rw [hge_eq v, hcntL_getD (ord.getD i 0)]
              simp only [ho, ↓reduceIte]
              exact hb }
      simp only [hiff]
    rw [hcntL_len] at *
    rw [hcc_congr]
    sep_run

/-! ### `colInitDict`: populate `φ'` entries in an already-open dictionary -/

/-- Insert `(4*u, c) ↦ e` and `(4*v, c) ↦ e` for every colored edge into the already-open shared
dictionary `D` in `O(m')` oracle time. -/
wram_def colInitDict (fDictIns : ℕ) (cH) {
  m := mem[cH + 1]
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  phiArr := mem[cH + 9]
  D := mem[cH + 15]
  for i in 0 .. m {
    c := mem[phiArr + i]
    if 0 < c {
      u := mem[uArr + i]
      v := mem[vArr + i]
      r := fDictIns(D, 4 * u, c, i)
      r := fDictIns(D, 4 * v, c, i)
    }
  }
  return 0
}

/-- Specification of `colInitDict`: requires the shared dictionary to be open at `cfg.dictH` with
capacity `cfg.dictK ≥ 16 * cfg.m` and no live `φ'` (`tag = 0`) keys; populates `PhiDictInv G χ ds'`
while preserving all non-`φ'` keys (`DictPreservesNonPhi ds ds'`), in `O(m')` oracle time. -/
def colInitDictSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cfg, G, χ, uL, vL, phiL, actLen) args ds => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧
      1 ≤ cfg.m ∧ G.edges = Finset.range cfg.m ∧ G.IsPartialColoring cfg.κ χ ∧
      uL.length = cfg.m ∧ vL.length = cfg.m ∧ phiL.length = cfg.m ∧
      (∀ e < cfg.m, uL.getD e 0 < cfg.n ∧ vL.getD e 0 < cfg.n ∧
        G.ends e = s(uL.getD e 0, vL.getD e 0) ∧ phiL.getD e 0 = (χ e).getD 0) ∧
      ColoringWordOk w cfg ∧
      ds (3, 0) = some cfg.dictH ∧
      ds (3, 1) = some cfg.dictK ∧ 16 * cfg.m ≤ cfg.dictK ∧
      (∀ k, k.1 % 4 = 0 → ds k = none) ∧
      DictColorsFit cfg.mode cfg.κ ds ∧
      DictKeysFit cfg.mode cfg.n ds⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL * Assn.list cfg.vArr vL * Assn.list cfg.phiArr phiL
  post := fun (cfg, G, χ, uL, vL, phiL, actLen) args ds r ds' => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ r = 0 ∧
      PhiDictInv G χ ds' ∧ DictPreservesNonPhi ds ds'⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL * Assn.list cfg.vArr vL * Assn.list cfg.phiArr phiL

theorem colInitDict_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colInitDict dp.fInsert))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colInitDictSpec w).withCost fun x _ => 65 * x.1.m + 55) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ, uL, vL, phiL, actLen⟩ with
    hm1 hE hproper hul hvl hpl hends hW hopen hK0 hKm hempty0 hfit hkfit
  sep_words
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  have hI0 : PhiDictInv (edgePrefix G 0) χ ds := by
    intro u c
    refine ⟨fun _ h => ?_, fun _ e he => by simp [edgePrefix] at he⟩
    rw [hempty0 (keyPhi u c) (keyPhi_fst_mod u c)] at h; cases h
  have hpres0 : DictPreservesNonPhi ds ds := DictPreservesNonPhi.refl ds
  sep_for (fun i (s : DictState × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH, i,
        s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2],
      s.1,
      i ≤ cfg.m ∧ PhiDictInv (edgePrefix G i) χ s.1 ∧ DictPreservesNonPhi ds s.1,
      45 * (cfg.m - i) + 4,
      [Assn.list cH (cfg.header actLen),
        Assn.list cfg.uArr uL, Assn.list cfg.vArr vL, Assn.list cfg.phiArr phiL]⟩)
    with ⟨dsCur, ctmp, utmp, vtmp, rtmp⟩
  · -- Loop body for edge `i`
    obtain ⟨hu_lt, hv_lt, hend_i, hphi_i⟩ := hends i hhi
    have hpe : phiL[i]'(by wr_omega) = (χ i).getD 0 := by
      rwa [List.getD_eq_getElem phiL 0 (by wr_omega)] at hphi_i
    have hiE : i ∈ G.edges := hE ▸ Finset.mem_range.mpr hhi
    sep_step; rw [hpe]
    sep_step
    · -- `0 < (χ i).getD 0`
      have hchi : χ i = some ((χ i).getD 0) := by
        rcases Option.eq_none_or_eq_some (χ i) with h0 | ⟨c, hc⟩
        · simp [h0] at hcond
        · simp [hc]
      have hue : ∀ h, uL[i]'h = uL.getD i 0 := fun h => (List.getD_eq_getElem uL 0 h).symm
      have hve : ∀ h, vL[i]'h = vL.getD i 0 := fun h => (List.getD_eq_getElem vL 0 h).symm
      have h4u : 4 * uL.getD i 0 < 2 ^ w := by have := hW.key_lt; wr_omega
      have h4v : 4 * vL.getD i 0 < 2 ^ w := by have := hW.key_lt; wr_omega
      have htag_u : (4 * uL.getD i 0) % 4 < 3 := by omega
      have htag_v : (4 * vL.getD i 0) % 4 < 3 := by omega
      have hopen_cur : dsCur (3, 0) = some cfg.dictH := hinv_2.eq_dictHandle.trans hopen
      have hK_cur : dsCur (3, 1) = some cfg.dictK := hinv_2.eq_dictCap.trans hK0
      have hpres_u := DictPreservesNonPhi.update_keyPhi dsCur (uL.getD i 0) ((χ i).getD 0) (some i)
      have hopen_u : Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i) (3, 0) =
          some cfg.dictH := by
        simpa [keyPhi] using hpres_u.eq_dictHandle.trans hopen_cur
      have hK_u : Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i) (3, 1) =
          some cfg.dictK := by
        simpa [keyPhi] using hpres_u.eq_dictCap.trans hK_cur
      have hfit_cur : DictColorsFit cfg.mode cfg.κ dsCur := hinv_2.preserves_dictColorsFit hfit
      have hcr1 : ColorInRange dsCur ((χ i).getD 0) :=
        hfit_cur.colorInRange_of_le (hproper.color_bounds hiE hchi).2
      have hcr2 : ColorInRange
          (Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i)) ((χ i).getD 0) :=
        colorInRange_of_eq_colors (by simpa [keyPhi] using hpres_u.eq_dictColors) hcr1
      have hkfit_cur : DictKeysFit cfg.mode cfg.n dsCur := hinv_2.preserves_dictKeysFit hkfit
      have hkr1 : KeyInRange dsCur (4 * uL.getD i 0) :=
        hkfit_cur.keyInRange_four_mul hu_lt
      have hkr2 : KeyInRange
          (Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i)) (4 * vL.getD i 0) :=
        keyInRange_of_eq_keys (by simpa [keyPhi] using hpres_u.eq_dictKeys)
          (hkfit_cur.keyInRange_four_mul hv_lt)
      have h2m : 2 * cfg.m ≤ cfg.dictK / 8 := by omega
      have hlive1 : LiveTagCardLe
          (Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i))
          ((4 * uL.getD i 0) % 4) (cfg.dictK / 8) := by
        rw [show (4 * uL.getD i 0) % 4 = 0 by omega]
        refine liveTagCardLe_mono h2m (liveTagCardLe_tag0_of_edges (G := G) (uL := uL) (vL := vL)
          (χ := χ) (fun e' he' => (hends e' he').2.2.1) fun u' c' hne => ?_)
        by_cases hk : keyPhi u' c' = (4 * uL.getD i 0, (χ i).getD 0)
        · obtain ⟨rfl, rfl⟩ := keyPhi_inj hk
          exact ⟨i, hhi, hend_i ▸ Sym2.mem_mk_left _ _, hchi⟩
        · rw [Function.update_of_ne hk] at hne
          rcases Option.eq_none_or_eq_some (dsCur (keyPhi u' c')) with h0 | ⟨e', he'⟩
          · exact absurd h0 hne
          · obtain ⟨he'P, hu'e', hce'⟩ := (hinv_1 u' c').1 e' he'
            exact ⟨e', Finset.mem_range.mp (hE ▸ (Finset.mem_filter.mp he'P).2), hu'e', hce'⟩
      have hlive2 : LiveTagCardLe
          (Function.update (Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i))
            (4 * vL.getD i 0, (χ i).getD 0) (some i))
          ((4 * vL.getD i 0) % 4) (cfg.dictK / 8) := by
        rw [show (4 * vL.getD i 0) % 4 = 0 by omega]
        refine liveTagCardLe_mono h2m (liveTagCardLe_tag0_of_edges (G := G) (uL := uL) (vL := vL)
          (χ := χ) (fun e' he' => (hends e' he').2.2.1) fun u' c' hne => ?_)
        by_cases hkv : keyPhi u' c' = (4 * vL.getD i 0, (χ i).getD 0)
        · obtain ⟨rfl, rfl⟩ := keyPhi_inj hkv
          exact ⟨i, hhi, hend_i ▸ Sym2.mem_mk_right _ _, hchi⟩
        · rw [Function.update_of_ne hkv] at hne
          by_cases hku : keyPhi u' c' = (4 * uL.getD i 0, (χ i).getD 0)
          · obtain ⟨rfl, rfl⟩ := keyPhi_inj hku
            exact ⟨i, hhi, hend_i ▸ Sym2.mem_mk_left _ _, hchi⟩
          · rw [Function.update_of_ne hku] at hne
            rcases Option.eq_none_or_eq_some (dsCur (keyPhi u' c')) with h0 | ⟨e', he'⟩
            · exact absurd h0 hne
            · obtain ⟨he'P, hu'e', hce'⟩ := (hinv_1 u' c').1 e' he'
              exact ⟨e', Finset.mem_range.mp (hE ▸ (Finset.mem_filter.mp he'P).2), hu'e', hce'⟩
      have hcap1 : ∃ K', dsCur (3, 1) = some K' ∧
          LiveTagCardLe (Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i))
            ((4 * uL.getD i 0) % 4) (K' / 8) := ⟨cfg.dictK, hK_cur, hlive1⟩
      have hcap2 : ∃ K', Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i) (3, 1) = some K' ∧
          LiveTagCardLe
            (Function.update (Function.update dsCur (4 * uL.getD i 0, (χ i).getD 0) (some i))
              (4 * vL.getD i 0, (χ i).getD 0) (some i))
            ((4 * vL.getD i 0) % 4) (K' / 8) := ⟨cfg.dictK, hK_u, hlive2⟩
      sep_step; sep_step
      simp only [hue, hve]
      sep_step from (cfg.dictH, 4 * uL.getD i 0, (χ i).getD 0, i)
      sep_step from (cfg.dictH, 4 * vL.getD i 0, (χ i).getD 0, i)
      · -- `PhiDictInv (edgePrefix G (i + 1)) χ ds'`
        rw [h_1]
        intro x c
        let ds1 := Function.update dsCur (keyPhi (uL.getD i 0) ((χ i).getD 0)) (some i)
        let ds2 := Function.update ds1 (keyPhi (vL.getD i 0) ((χ i).getD 0)) (some i)
        change (∀ e', ds2 (keyPhi x c) = some e' → e' ∈ (edgePrefix G (i + 1)).edges ∧
            x ∈ (edgePrefix G (i + 1)).ends e' ∧ χ e' = some c) ∧
          (ds2 (keyPhi x c) = none → ∀ e' ∈ (edgePrefix G (i + 1)).edges,
            x ∈ (edgePrefix G (i + 1)).ends e' → χ e' ≠ some c)
        constructor
        · intro e' hget
          dsimp only [ds2] at hget
          by_cases hxv : keyPhi x c = keyPhi (vL.getD i 0) ((χ i).getD 0)
          · rw [hxv, Function.update_self, Option.some.injEq] at hget; subst hget
            obtain ⟨rfl, rfl⟩ := keyPhi_inj hxv
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiE⟩,
              hend_i ▸ Sym2.mem_mk_right _ _, hchi⟩
          · rw [Function.update_of_ne hxv] at hget
            dsimp only [ds1] at hget
            by_cases hxu : keyPhi x c = keyPhi (uL.getD i 0) ((χ i).getD 0)
            · rw [hxu, Function.update_self, Option.some.injEq] at hget; subst hget
              obtain ⟨rfl, rfl⟩ := keyPhi_inj hxu
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiE⟩,
                hend_i ▸ Sym2.mem_mk_left _ _, hchi⟩
            · rw [Function.update_of_ne hxu] at hget
              obtain ⟨he', hxe', hce'⟩ := (hinv_1 x c).1 e' hget
              have ⟨he'_lt, he'_G⟩ := Finset.mem_filter.mp he'
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp he'_lt; omega),
                he'_G⟩, hxe', hce'⟩
        · intro hnone e' he' hxe' hce'
          dsimp only [ds2] at hnone
          have ⟨he'_lt, he'_G⟩ := Finset.mem_filter.mp he'
          have he'_lt' := Finset.mem_range.mp he'_lt
          by_cases hxv : keyPhi x c = keyPhi (vL.getD i 0) ((χ i).getD 0)
          · rw [hxv, Function.update_self] at hnone; cases hnone
          · rw [Function.update_of_ne hxv] at hnone
            dsimp only [ds1] at hnone
            by_cases hxu : keyPhi x c = keyPhi (uL.getD i 0) ((χ i).getD 0)
            · rw [hxu, Function.update_self] at hnone; cases hnone
            · rw [Function.update_of_ne hxu] at hnone
              by_cases hei' : e' = i
              · subst hei'
                have hcc : c = (χ e').getD 0 := Option.some.inj (hce'.symm.trans hchi)
                change x ∈ G.ends e' at hxe'
                rw [hend_i, Sym2.mem_iff] at hxe'
                rcases hxe' with rfl | rfl
                · exact hxu (by rw [hcc])
                · exact hxv (by rw [hcc])
              · exact (hinv_1 x c).2 hnone e'
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he'_G⟩) hxe' hce'
      · rw [h_1]
        exact (hinv_2.trans hpres_u).trans
          (DictPreservesNonPhi.update_keyPhi _ (vL.getD i 0) ((χ i).getD 0) (some i))
    · -- `(χ i).getD 0 = 0`: edge `i` is uncolored
      have hchi_none : χ i = none := by
        rcases Option.eq_none_or_eq_some (χ i) with h0 | ⟨c, hc⟩
        · exact h0
        · have := (hproper.color_bounds hiE hc).1; simp [hc] at hcond; omega
      sep_run
      intro x c
      refine ⟨fun e' hget => ?_, fun hnone e' he' hxe' hce' => ?_⟩
      · obtain ⟨he', hxe', hce'⟩ := (hinv_1 x c).1 e' hget
        have ⟨he'_lt, he'_G⟩ := Finset.mem_filter.mp he'
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp he'_lt; omega),
          he'_G⟩, hxe', hce'⟩
      · have ⟨he'_lt, he'_G⟩ := Finset.mem_filter.mp he'
        have he'_lt' := Finset.mem_range.mp he'_lt
        by_cases hei' : e' = i
        · subst hei'; rw [hchi_none] at hce'; cases hce'
        · exact (hinv_1 x c).2 hnone e'
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he'_G⟩) hxe' hce'
  · -- After loop
    rw [edgePrefix_full hE] at hinv_1
    sep_run

/-! ### `colClearDeg`: zero `degArr` and `activeArr` over active vertices in `O(m')` time -/

/-- Zero `degArr[active[i]]` and `activeArr[i]` for `i = 0 .. actLen - 1`, never scanning all of `V`. -/
wram_def colClearDeg (cH) {
  actLen := mem[cH + 4]
  degArr := mem[cH + 7]
  activeArr := mem[cH + 8]
  for i in 0 .. actLen {
    u := mem[activeArr + i]
    mem[degArr + u] := 0
    mem[activeArr + i] := 0
  }
  return 0
}

/-- Specification of `colClearDeg`: returns `Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m)`
in `O(m')` time. -/
def colClearDegSpec :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cfg, G, uL, vL, degL, activeL, actLen) args => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ ColoringGraphInv cfg G uL vL degL activeL actLen⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL
  post := fun (cfg, _, _, _, _, _, actLen) args v => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ v = 0⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m)

private def degClearedPrefix (G : EdgeGraph ℕ ℕ) (n : ℕ) (activeL : List ℕ) (actLen i : ℕ) : List ℕ :=
  (List.range n).map fun u => if u ∈ (activeL.take actLen).drop i then G.deg u else 0

private def activeClearedPrefix (activeL : List ℕ) (i : ℕ) : List ℕ :=
  List.replicate i 0 ++ activeL.drop i

theorem colClearDeg_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some colClearDeg) :
    MeetsPriv w p f (colClearDegSpec.withCost fun x _ => 65 * x.1.m + 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, uL, vL, degL, activeL, actLen0⟩ with hG
  sep_words
  have hdl := hG.degL_len; have hal := hG.activeL_len; have hle := hG.actLen_le
  have hdeg0 : degL = degClearedPrefix G cfg.n activeL actLen0 0 := by
    refine List.ext_getElem (by simp [degClearedPrefix, hdl]) fun u hu₁ hu₂ => ?_
    have hun : u < cfg.n := by wr_omega
    simp only [degClearedPrefix, List.getElem_map, List.getElem_range, List.drop_zero]
    have hdu := hG.degL_eq u hun
    rw [List.getD_eq_getElem degL 0 hu₁] at hdu
    rw [hdu]
    by_cases hm : u ∈ activeL.take actLen0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hnot : u ∉ activeVerts G cfg.n := by rw [← hG.active_toFinset, List.mem_toFinset]; exact hm
      simp only [mem_activeVerts, hun, true_and, Nat.pos_iff_ne_zero, not_not] at hnot
      exact hnot
  have hact0 : activeL = activeClearedPrefix activeL 0 := by simp [activeClearedPrefix]
  sep_step; dsimp [ColoringCfg.header] at hactLen; subst hactLen
  sep_step; dsimp [ColoringCfg.header] at hdegArr; subst hdegArr
  sep_step; dsimp [ColoringCfg.header] at hactiveArr; subst hactiveArr
  rw [hdeg0, hact0]
  sep_for (fun i (utmp : ℕ) =>
    ⟨[cH, actLen, cfg.degArr, cfg.activeArr, i, utmp], (), i ≤ actLen, 22 * (actLen - i) + 4,
      [Assn.list cH (cfg.header actLen),
        Assn.list cfg.degArr (degClearedPrefix G cfg.n activeL actLen i),
        Assn.list cfg.activeArr (activeClearedPrefix activeL i)]⟩) with utmp
  · have hi_len : i < activeL.length := by wr_omega
    have hu_mem : activeL[i]'hi_len ∈ activeL.take actLen := by
      have : activeL[i]'hi_len = (activeL.take actLen)[i]'(by simp [hal]; wr_omega) := by simp
      rw [this]; exact List.getElem_mem _
    have hu_lt : activeL[i]'hi_len < cfg.n :=
      (mem_activeVerts.mp (hG.active_toFinset ▸ List.mem_toFinset.mpr hu_mem)).1
    have hget_a : (activeClearedPrefix activeL i)[i]'(by simp [activeClearedPrefix, hal]; wr_omega) =
        activeL[i]'hi_len := by
      simp only [activeClearedPrefix]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_drop, Nat.add_zero]
    have hset_a : (activeClearedPrefix activeL i).set i 0 =
        activeClearedPrefix activeL (i + 1) := by
      refine List.ext_getElem (by simp [activeClearedPrefix, hal]; omega) fun j hj₁ hj₂ => ?_
      rw [List.getElem_set]
      simp only [activeClearedPrefix]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; rw [List.getElem_append_left (by simp), List.getElem_replicate]
      · simp only [Ne.symm hji, ↓reduceIte]
        by_cases hlt : j < i
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp; omega),
            List.getElem_replicate, List.getElem_replicate]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate, List.getElem_drop]
          congr 1; omega
    have hset_d : (degClearedPrefix G cfg.n activeL actLen i).set (activeL[i]'hi_len) 0 =
        degClearedPrefix G cfg.n activeL actLen (i + 1) := by
      refine List.ext_getElem (by simp [degClearedPrefix]) fun x hx₁ hx₂ => ?_
      rw [List.getElem_set]
      simp only [degClearedPrefix, List.getElem_map, List.getElem_range]
      have hdrop : (activeL.take actLen).drop i =
          activeL[i]'hi_len :: (activeL.take actLen).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hal]; wr_omega)]; simp
      have hnot_tail : activeL[i]'hi_len ∉ (activeL.take actLen).drop (i + 1) := by
        have hnd' := hG.active_nodup.drop (i := i)
        rw [hdrop] at hnd'
        exact fun hm => (List.pairwise_cons.mp hnd').1 _ hm rfl
      by_cases hxu : activeL[i]'hi_len = x
      · subst hxu; simp [hnot_tail]
      · simp [hxu, hdrop, Ne.symm hxu]
    have hlen_a : (activeClearedPrefix activeL i).length = 2 * cfg.m := by
      simp [activeClearedPrefix, hal]; wr_omega
    have hlen_d : (degClearedPrefix G cfg.n activeL actLen i).length = cfg.n := by
      simp [degClearedPrefix]
    sep_step
    rw [hget_a] at hu; subst hu
    sep_run
  · have hdeg_end : degClearedPrefix G cfg.n activeL actLen actLen = List.replicate cfg.n 0 := by
      refine List.ext_getElem (by simp [degClearedPrefix]) fun x hx₁ hx₂ => ?_
      simp only [degClearedPrefix, List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [List.drop_of_length_le (by simp [hal, hle])]; simp
    have hact_end : activeClearedPrefix activeL actLen = List.replicate (2 * cfg.m) 0 := by
      refine List.ext_getElem (by simp [activeClearedPrefix, hal]; wr_omega) fun j hj₁ hj₂ => ?_
      simp only [activeClearedPrefix, List.getElem_replicate]
      by_cases hja : j < actLen
      · rw [List.getElem_append_left (by simp [hja]), List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_drop]
        have hj' : actLen + (j - actLen) = j := by omega
        simp only [hj']
        have hj_lt : j < 2 * cfg.m := by simpa using hj₂
        have h0 := hG.active_zero j (by omega) hj_lt
        rwa [List.getD_eq_getElem activeL 0 (by omega)] at h0
    rw [hdeg_end, hact_end, ← Assn.free, ← Assn.free]
    sep_run

end Vizing.DS9
