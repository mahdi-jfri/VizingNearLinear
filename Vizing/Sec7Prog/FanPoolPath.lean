module

public import Vizing.Sec7Prog.FanPoolInit
public import Vizing.Sec7Prog.FanPoolDelete

/-!
# `FanPool` Prefix-Path Operations and Full Teardown (`Vizing/Sec7Prog/FanPoolPath.lean`)

Implements and verifies:
1. `fanPathExtendProg` (`O(1)`): appends a single edge `eNew ∉ S` to `pref F` and inserts it into
   the edge-indexed doubly-linked list `S` (`edgeFan`, `edgeFromV`, `edgePrevE`, `edgeNextE`).
2. `fanPathClearProg` (`O(|pref F| + 1)`): removes all edges of `pref F` from `S`, zeroing their
   4 edge-indexed entries and resetting `fanRec[12 * fid + 8 .. 11]` to `(0, F.center, 0, 0)`.
3. `fanPoolClearAllProg` (`O(|S| + fb + lb + 1)`): clears all remaining paths, deletes all live
   fans, and runs `fanPoolClearEmptyProg`, returning `fanPoolFree * Assn.free snapBuf cfg.m`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM
open scoped WordRAM.Sep

/-! ### Pure `walkVerticesFrom` / `pathEnd` append lemmas -/

private theorem walkVerticesFrom_append_edge {G : EdgeGraph ℕ ℕ} {u y eNew : ℕ} {P : List ℕ}
    (hw : G.WalkVertices P (walkVerticesFrom G u P))
    (he : eNew ∈ G.edges) (hends : G.ends eNew = s(pathEnd G u P, y)) :
    walkVerticesFrom G u (P ++ [eNew]) = walkVerticesFrom G u P ++ [y] ∧
    pathEnd G u (P ++ [eNew]) = y ∧
    G.WalkVertices (P ++ [eNew]) (walkVerticesFrom G u P ++ [y]) ∧
    (walkVerticesFrom G u P).getD P.length 0 = pathEnd G u P := by
  induction P generalizing u with
  | nil =>
    have hu : u ∈ G.ends eNew := by rw [hends]; exact Sym2.mem_mk_left _ _
    have hoth : G.otherEnd hu = y := G.otherEnd_eq_of_ends_eq hu hends
    simp only [List.nil_append, walkVerticesFrom, pathEnd, hu, ↓reduceDIte, hoth, List.length_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    refine ⟨rfl, trivial, ⟨by simp, fun i hi => ?_⟩, trivial⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    simpa using ⟨he, hends⟩
  | cons e rest ih =>
    have hstep0 := hw.2 0 (by simp)
    have hlen : (walkVerticesFrom G u (e :: rest)).length = rest.length + 2 := by
      have := hw.1; simp at this; omega
    have hu : u ∈ G.ends e := by
      by_contra h
      simp [walkVerticesFrom, h] at hlen
    simp only [walkVerticesFrom, hu, ↓reduceDIte] at hw ⊢
    simp only [pathEnd, hu, ↓reduceDIte] at hends ⊢
    have hw_tail : G.WalkVertices rest (walkVerticesFrom G (G.otherEnd hu) rest) := by
      refine ⟨by have := hw.1; simp at this ⊢; omega, fun i hi => ?_⟩
      have hsi := hw.2 (i + 1) (by simp; omega)
      simpa using hsi
    obtain ⟨hwalk_app, hend_app, hwf_app, hget_last⟩ := ih hw_tail hends
    simp only [List.cons_append, walkVerticesFrom, pathEnd, hu, ↓reduceDIte]
    refine ⟨by rw [hwalk_app], hend_app, ⟨by have := hwf_app.1; simp at this ⊢; omega, fun i hi => ?_⟩, ?_⟩
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hlen_w : 0 < (walkVerticesFrom G (G.otherEnd hu) rest).length := by
          have := hw_tail.1; omega
        have hhead_w : (walkVerticesFrom G (G.otherEnd hu) rest ++ [y])[0]'(by simp) =
            (walkVerticesFrom G (G.otherEnd hu) rest)[0]'hlen_w :=
          List.getElem_append_left hlen_w
        simp only [List.getElem_cons_succ, hhead_w]
        simpa [walkVerticesFrom, hu] using hstep0
      | succ r =>
        have hr : r < (rest ++ [eNew]).length := by simp at hi ⊢; omega
        simpa using hwf_app.2 r hr
    · simp only [List.length_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      simpa [List.getD_eq_getElem?_getD] using hget_last

private theorem set_fanRec_3 {m : ℕ} {xs : List ℕ} {fid v8 v9 v11 : ℕ}
    (hlen : xs.length = 12 * m) (hfid : fid < m) :
    ∀ f' j, f' < m → j < 12 →
      (((xs.set (12 * fid + 8) v8).set (12 * fid + 9) v9).set (12 * fid + 11) v11).getD
          (12 * f' + j) 0 =
        if f' = fid then
          if j = 8 then v8 else if j = 9 then v9 else if j = 11 then v11
          else xs.getD (12 * f' + j) 0
        else xs.getD (12 * f' + j) 0 := by
  intro f' j hf' hj
  rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getD_eq_getElem xs 0 (by omega)]
  by_cases hf : f' = fid
  · subst hf; simp only [↓reduceIte]
    by_cases h11 : j = 11
    · subst h11; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h9 : j = 9
      · subst h9; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        by_cases h8 : j = 8
        · subst h8; simp [List.getElem_set_self]
        · simp [h8, h9, h11, List.getElem_set_ne (by omega : 12 * f' + 8 ≠ 12 * f' + j)]
  · simp only [hf, ↓reduceIte]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]

private theorem set_fanRec_4 {m : ℕ} {xs : List ℕ} {fid v8 v9 v10 v11 : ℕ}
    (hlen : xs.length = 12 * m) (hfid : fid < m) :
    ∀ f' j, f' < m → j < 12 →
      ((((xs.set (12 * fid + 8) v8).set (12 * fid + 9) v9).set (12 * fid + 10) v10).set
          (12 * fid + 11) v11).getD (12 * f' + j) 0 =
        if f' = fid then
          if j = 8 then v8 else if j = 9 then v9 else if j = 10 then v10
          else if j = 11 then v11 else xs.getD (12 * f' + j) 0
        else xs.getD (12 * f' + j) 0 := by
  intro f' j hf' hj
  rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getD_eq_getElem xs 0 (by omega)]
  by_cases hf : f' = fid
  · subst hf; simp only [↓reduceIte]
    by_cases h11 : j = 11
    · subst h11; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h10 : j = 10
      · subst h10; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        by_cases h9 : j = 9
        · subst h9; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega)]
          by_cases h8 : j = 8
          · subst h8; simp [List.getElem_set_self]
          · simp [h8, h9, h10, h11, List.getElem_set_ne (by omega : 12 * f' + 8 ≠ 12 * f' + j)]
  · simp only [hf, ↓reduceIte]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

private theorem set_fanRec_4_alt {m : ℕ} {xs : List ℕ} {fid v8 v9 v10 v11 : ℕ}
    (hlen : xs.length = 12 * m) (hfid : fid < m) :
    ∀ f' j, f' < m → j < 12 →
      ((((xs.set (12 * fid + 10) v10).set (12 * fid + 8) v8).set (12 * fid + 9) v9).set
          (12 * fid + 11) v11).getD (12 * f' + j) 0 =
        if f' = fid then
          if j = 8 then v8 else if j = 9 then v9 else if j = 10 then v10
          else if j = 11 then v11 else xs.getD (12 * f' + j) 0
        else xs.getD (12 * f' + j) 0 := by
  intro f' j hf' hj
  rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getD_eq_getElem xs 0 (by omega)]
  by_cases hf : f' = fid
  · subst hf; simp only [↓reduceIte]
    by_cases h11 : j = 11
    · subst h11; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h9 : j = 9
      · subst h9; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        by_cases h8 : j = 8
        · subst h8; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega)]
          by_cases h10 : j = 10
          · subst h10; simp [List.getElem_set_self]
          · simp [h8, h9, h10, h11, List.getElem_set_ne (by omega : 12 * f' + 10 ≠ 12 * f' + j)]
  · simp only [hf, ↓reduceIte]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]

/-! ### `fanPathExtendProg`: `O(1)` edge append to `pref F` and `S` -/

/-- Append edge `eNew` (going from `x = pathEnd G F.center (pref F)` to `y`) to `pref F`
for live fan `fid`. -/
wram_def fanPathExtendProg (fpH, fid, eNew, x, y) {
  rec := mem[fpH + 6]
  base := rec + 12 * fid
  plen := mem[base + 8]
  lastE := mem[base + 11]
  ef := mem[fpH + 13]
  efv := mem[fpH + 14]
  eprev := mem[fpH + 15]
  enext := mem[fpH + 16]
  mem[ef + eNew] := fid + 1
  mem[efv + eNew] := x
  mem[eprev + eNew] := lastE
  mem[enext + eNew] := 0
  if 0 < plen {
    prevE := lastE - 1
    mem[enext + prevE] := eNew + 1
  } else {
    mem[base + 10] := eNew + 1
  }
  mem[base + 8] := plen + 1
  mem[base + 9] := y
  mem[base + 11] := eNew + 1
  return 0
}

def fanPathExtendSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × VizingFan ℕ ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args =>
    ⨆ (fpH : ℕ) (fid : ℕ) (eNew : ℕ) (x : ℕ) (y : ℕ),
      ⌜args = [fpH, fid, eNew, x, y] ∧
        fid < cfg.m ∧ fanMap fid = some F ∧
        eNew < cfg.m ∧ eNew ∉ S ∧
        x = pathEnd G F.center (pref F) ∧ G.ends eNew = s(x, y)⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args r =>
    ⨆ (fpH : ℕ) (fid : ℕ) (eNew : ℕ) (x : ℕ) (y : ℕ),
      ⌜args = [fpH, fid, eNew, x, y] ∧ r = 0⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap (Function.update pref F (pref F ++ [eNew]))
        (insert eNew S) fb lb

private theorem fanPoolInv_extend {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ} {F : VizingFan ℕ ℕ} {fid eNew x y : ℕ}
    {fanRecL' edgeNextEL' : List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes)
    (hfid_m : fid < cfg.m) (hfid_some : fanMap fid = some F)
    (he_lt : eNew < cfg.m) (he_not : eNew ∉ S)
    (hx : x = pathEnd G F.center (pref F)) (hends : G.ends eNew = s(x, y))
    (hrec'_len : fanRecL'.length = 12 * cfg.m)
    (hrec'_eq : ∀ f' j, f' < cfg.m → j < 12 →
      fanRecL'.getD (12 * f' + j) 0 =
        if f' = fid then
          (fanRecWords G ((nodes fid).headD 0 + 1) (pref F ++ [eNew]) (some F)).getD j 0
        else fanRecL.getD (12 * f' + j) 0)
    (henext'_len : edgeNextEL'.length = cfg.m)
    (henext'_eq : ∀ e < cfg.m,
      edgeNextEL'.getD e 0 =
        if e = eNew then 0
        else if (pref F).getLast? = some e then eNew + 1
        else edgeNextEL.getD e 0) :
    FanPoolInv cfg G ℱ fanMap (Function.update pref F (pref F ++ [eNew])) (insert eNew S)
      fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL' fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      (edgeFanL.set eNew (fid + 1)) (edgeFromVL.set eNew x)
      (edgePrevEL.set eNew (match (pref F).getLast? with | none => 0 | some e => e + 1))
      edgeNextEL' nodes := by
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hfid_some
  have he_memG : eNew ∈ G.edges := by rw [hI.edges_eq]; exact Finset.mem_range.mpr he_lt
  have he_not_pref : ∀ F' ∈ ℱ, eNew ∉ pref F' := fun F' hF' hm =>
    he_not (hI.S_eq ▸ Finset.mem_biUnion.mpr ⟨F', hF', List.mem_toFinset.mpr hm⟩)
  have ⟨hwalk_app, hend_app, hwf_app, hget_last⟩ :=
    walkVerticesFrom_append_edge (hI.pref_walk F hF_mem) he_memG (hx ▸ hends)
  refine
    { edges_eq := hI.edges_eq
      fans_valid := hI.fans_valid
      fans_disj := hI.fans_disj
      fanFresh_le := hI.fanFresh_le
      fanFreeTop_le := hI.fanFreeTop_le
      fan_ge_fresh := hI.fan_ge_fresh
      fan_mem_F := hI.fan_mem_F
      F_mem_fan := hI.F_mem_fan
      fan_inj := hI.fan_inj
      fanFreeL_len := hI.fanFreeL_len
      fanFree_nodup := hI.fanFree_nodup
      fanFree_mem_iff := hI.fanFree_mem_iff
      fanFree_zero := hI.fanFree_zero
      leafFresh_le := hI.leafFresh_le
      leafFreeTop_le := hI.leafFreeTop_le
      leafFreeL_len := hI.leafFreeL_len
      leafFree_nodup := hI.leafFree_nodup
      leafFree_zero := hI.leafFree_zero
      nodes_none := hI.nodes_none
      nodes_len := hI.nodes_len
      nodes_lt := hI.nodes_lt
      nodes_nodup := hI.nodes_nodup
      nodes_disj := hI.nodes_disj
      leafFree_mem_iff := hI.leafFree_mem_iff
      leafPoolL_len := hI.leafPoolL_len
      leafPool_live := hI.leafPool_live
      leafPool_zero := hI.leafPool_zero
      fanRecL_len := hrec'_len
      fanRecL_eq := fun f' hf' j hj => by
        rw [hrec'_eq f' j hf' hj]
        by_cases h : f' = fid
        · subst h; simp [hfid_some]
        · simp only [h, ↓reduceIte]
          rw [hI.fanRecL_eq f' hf' j hj]
          cases hm : fanMap f' with
          | none => rfl
          | some F' =>
            have hne : F' ≠ F := fun heq => h (hI.fan_inj f' fid F' hm (heq ▸ hfid_some))
            simp [Function.update_of_ne hne]
      vFanIdL_len := hI.vFanIdL_len
      vFanPosL_len := hI.vFanPosL_len
      vFan_center := hI.vFan_center
      vFan_leaf := hI.vFan_leaf
      vFan_zero := hI.vFan_zero
      S_eq := by
        ext e; simp only [Finset.mem_insert, hI.S_eq, Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · rintro (rfl | ⟨F', hF', hm⟩)
          · exact ⟨F, hF_mem, by simp⟩
          · by_cases h : F' = F
            · subst h; exact ⟨F', hF', by simp [hm]⟩
            · exact ⟨F', hF', by rw [Function.update_of_ne h]; exact hm⟩
        · rintro ⟨F', hF', hm⟩
          by_cases h : F' = F
          · subst h; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm' | rfl
            · exact Or.inr ⟨F', hF', hm'⟩
            · exact Or.inl rfl
          · rw [Function.update_of_ne h] at hm; exact Or.inr ⟨F', hF', hm⟩
      pref_edges := fun F' hF' e he => by
        by_cases h : F' = F
        · subst h; simp only [Function.update_self, List.mem_append, List.mem_singleton] at he
          rcases he with he' | rfl
          · exact hI.pref_edges F' hF' e he'
          · exact he_lt
        · rw [Function.update_of_ne h] at he; exact hI.pref_edges F' hF' e he
      pref_nodup := fun F' hF' => by
        by_cases h : F' = F
        · subst h; simp only [Function.update_self, List.nodup_append, List.nodup_singleton,
            List.mem_singleton, true_and]
          exact ⟨hI.pref_nodup F' hF', fun a ha _ hb => by subst hb; exact fun heq => he_not_pref F' hF' (heq ▸ ha)⟩
        · rw [Function.update_of_ne h]; exact hI.pref_nodup F' hF'
      pref_walk := fun F' hF' => by
        by_cases h : F' = F
        · subst h; simp only [Function.update_self, hwalk_app]; exact hwf_app
        · rw [Function.update_of_ne h]; exact hI.pref_walk F' hF'
      pref_disj := fun F₁ h1 F₂ h2 hne => by
        by_cases h1F : F₁ = F
        · subst h1F; simp only [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at he1 he2
          rcases he1 with he1' | rfl
          · exact Finset.disjoint_left.mp (hI.pref_disj F₁ h1 F₂ h2 hne)
              (List.mem_toFinset.mpr he1') (List.mem_toFinset.mpr he2)
          · exact he_not_pref F₂ h2 he2
        · by_cases h2F : F₂ = F
          · subst h2F; simp only [Function.update_self, Function.update_of_ne h1F]
            rw [Finset.disjoint_left]
            intro e he1 he2
            simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at he1 he2
            rcases he2 with he2' | rfl
            · exact Finset.disjoint_left.mp (hI.pref_disj F₁ h1 F₂ h2 hne)
                (List.mem_toFinset.mpr he1) (List.mem_toFinset.mpr he2')
            · exact he_not_pref F₁ h1 he1
          · rw [Function.update_of_ne h1F, Function.update_of_ne h2F]
            exact hI.pref_disj F₁ h1 F₂ h2 hne
      edgeFanL_len := by simp [hI.edgeFanL_len]
      edgeFromVL_len := by simp [hI.edgeFromVL_len]
      edgePrevEL_len := by simp [hI.edgePrevEL_len]
      edgeNextEL_len := henext'_len
      edge_live := fun f' hf' F' hF' k hk => by
        by_cases hf : f' = fid
        · subst hf; rw [hfid_some] at hF'; injection hF' with hF'; subst hF'
          simp only [Function.update_self, List.length_append, List.length_singleton] at hk ⊢
          by_cases hke : k = (pref F).length
          · subst hke
            have hek : (pref F ++ [eNew])[(pref F).length]'(by simp) = eNew := by simp
            simp only [hek, hwalk_app, show ¬ ((pref F).length + 1 < (pref F).length + 1) by omega,
              ↓reduceDIte]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFanL_len]; omega), List.getElem_set_self]
            · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFromVL_len]; omega), List.getElem_set_self,
                hx, ← hget_last]
              have hwl : (pref F).length < (walkVerticesFrom G F.center (pref F)).length := by
                have := (hI.pref_walk F hF_mem).1; omega
              rw [List.getD_eq_getElem (walkVerticesFrom G F.center (pref F) ++ [y]) 0 (by simp; omega),
                List.getElem_append_left hwl, ← List.getD_eq_getElem _ 0 hwl]
            · rw [List.getD_eq_getElem _ _ (by simp [hI.edgePrevEL_len]; omega), List.getElem_set_self]
              by_cases h0 : 0 < (pref F).length
              · simp only [h0, ↓reduceDIte, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by omega : (pref F).length - 1 < (pref F).length),
                  List.getElem_append_left (by omega : (pref F).length - 1 < (pref F).length)]
              · have hnil : pref F = [] := List.eq_nil_of_length_eq_zero (by omega)
                simp [hnil]
            · rw [henext'_eq eNew he_lt]; simp
          · have hk_lt : k < (pref F).length := by omega
            have hek : (pref F ++ [eNew])[k]'(by simp; omega) = (pref F)[k]'hk_lt :=
              List.getElem_append_left hk_lt
            set ek := (pref F)[k]'hk_lt with hek_def
            have hek_lt : ek < cfg.m := hI.pref_edges F hF_mem ek (List.getElem_mem hk_lt)
            have hek_ne : ek ≠ eNew := fun h => he_not_pref F hF_mem (h ▸ List.getElem_mem hk_lt)
            have hprev := hI.edge_live f' hf' F hfid_some k hk_lt
            simp only [hek, hwalk_app]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFanL_len]; omega),
                List.getElem_set_ne (Ne.symm hek_ne),
                ← List.getD_eq_getElem edgeFanL 0 (by rw [hI.edgeFanL_len]; omega)]
              exact hprev.1
            · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFromVL_len]; omega),
                List.getElem_set_ne (Ne.symm hek_ne),
                ← List.getD_eq_getElem edgeFromVL 0 (by rw [hI.edgeFromVL_len]; omega), hprev.2.1]
              have hwl : k < (walkVerticesFrom G F.center (pref F)).length := by
                have := (hI.pref_walk F hF_mem).1; omega
              rw [List.getD_eq_getElem _ _ hwl, List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_append_left hwl]
            · rw [List.getD_eq_getElem _ _ (by simp [hI.edgePrevEL_len]; omega),
                List.getElem_set_ne (Ne.symm hek_ne),
                ← List.getD_eq_getElem edgePrevEL 0 (by rw [hI.edgePrevEL_len]; omega), hprev.2.2.1]
              by_cases h0 : 0 < k
              · simp only [h0, ↓reduceDIte, List.getElem_append_left (by omega : k - 1 < (pref F).length)]
              · simp [h0]
            · rw [henext'_eq ek hek_lt, ite_eq_right (fun h => absurd h hek_ne)]
              by_cases hk1 : k + 1 < (pref F).length
              · have hne_last : (pref F).getLast? ≠ some ek := by
                  rw [List.getLast?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega : (pref F).length - 1 < (pref F).length)]
                  intro h
                  have heq_e := Option.some.inj h
                  have hinj := List.nodup_iff_injective_getElem.mp (hI.pref_nodup F hF_mem)
                  have hfin := hinj (a₁ := ⟨(pref F).length - 1, by omega⟩) (a₂ := ⟨k, hk_lt⟩) heq_e
                  have : (pref F).length - 1 = k := congrArg Fin.val hfin
                  omega
                simp only [hne_last, ↓reduceIte, show k + 1 < (pref F).length + 1 by omega, ↓reduceDIte,
                  List.getElem_append_left hk1]
                simpa [hk1] using hprev.2.2.2
              · have hkl : k = (pref F).length - 1 := by omega
                have his_last : (pref F).getLast? = some ek := by
                  rw [List.getLast?_eq_getElem?,
                    List.getElem?_eq_getElem (by omega : (pref F).length - 1 < (pref F).length)]
                  congr 1; simp [hek_def, hkl]
                simp only [his_last, ↓reduceIte, show k + 1 < (pref F).length + 1 by omega, ↓reduceDIte]
                have hget_last_e : (pref F ++ [eNew])[k + 1]'(by simp; omega) = eNew := by
                  have : k + 1 = (pref F).length := by omega
                  simp [this]
                rw [hget_last_e]
        · have hneF : F' ≠ F := fun h => hf (hI.fan_inj f' fid F' hF' (h ▸ hfid_some))
          simp only [Function.update_of_ne hneF] at hk ⊢
          set ek := (pref F')[k]'hk with hek_def
          have hF'm : F' ∈ ℱ := hI.fan_mem_F f' F' hF'
          have hek_lt : ek < cfg.m := hI.pref_edges F' hF'm ek (List.getElem_mem hk)
          have hek_ne : ek ≠ eNew := fun h => he_not_pref F' hF'm (h ▸ List.getElem_mem hk)
          have hek_not_last : (pref F).getLast? ≠ some ek := by
            intro h
            have hmF : ek ∈ pref F := List.mem_of_getLast? h
            exact Finset.disjoint_left.mp (hI.pref_disj F hF_mem F' hF'm (Ne.symm hneF))
              (List.mem_toFinset.mpr hmF) (List.mem_toFinset.mpr (List.getElem_mem hk))
          have hprev := hI.edge_live f' hf' F' hF' k hk
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFanL_len]; omega),
              List.getElem_set_ne (Ne.symm hek_ne),
              ← List.getD_eq_getElem edgeFanL 0 (by rw [hI.edgeFanL_len]; omega)]
            exact hprev.1
          · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFromVL_len]; omega),
              List.getElem_set_ne (Ne.symm hek_ne),
              ← List.getD_eq_getElem edgeFromVL 0 (by rw [hI.edgeFromVL_len]; omega)]
            exact hprev.2.1
          · rw [List.getD_eq_getElem _ _ (by simp [hI.edgePrevEL_len]; omega),
              List.getElem_set_ne (Ne.symm hek_ne),
              ← List.getD_eq_getElem edgePrevEL 0 (by rw [hI.edgePrevEL_len]; omega)]
            exact hprev.2.2.1
          · rw [henext'_eq ek hek_lt, ite_eq_right (fun h => absurd h hek_ne),
              ite_eq_right (fun h => absurd h hek_not_last)]
            exact hprev.2.2.2
      edge_zero := fun e he hnot => by
        rw [Finset.mem_insert] at hnot; push Not at hnot
        have hnot_last : (pref F).getLast? ≠ some e := fun h =>
          hnot.2 (hI.S_eq ▸ Finset.mem_biUnion.mpr ⟨F, hF_mem, List.mem_toFinset.mpr (List.mem_of_getLast? h)⟩)
        have hprev := hI.edge_zero e he hnot.2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFanL_len]; omega),
            List.getElem_set_ne (Ne.symm hnot.1),
            ← List.getD_eq_getElem edgeFanL 0 (by rw [hI.edgeFanL_len]; omega)]
          exact hprev.1
        · rw [List.getD_eq_getElem _ _ (by simp [hI.edgeFromVL_len]; omega),
            List.getElem_set_ne (Ne.symm hnot.1),
            ← List.getD_eq_getElem edgeFromVL 0 (by rw [hI.edgeFromVL_len]; omega)]
          exact hprev.2.1
        · rw [List.getD_eq_getElem _ _ (by simp [hI.edgePrevEL_len]; omega),
            List.getElem_set_ne (Ne.symm hnot.1),
            ← List.getD_eq_getElem edgePrevEL 0 (by rw [hI.edgePrevEL_len]; omega)]
          exact hprev.2.2.1
        · rw [henext'_eq e he, ite_eq_right (fun h => absurd h hnot.1),
            ite_eq_right (fun h => absurd h hnot_last)]
          exact hprev.2.2.2 }

theorem fanPathExtendProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanPathExtendProg) :
    MeetsPriv w p f ((fanPathExtendSpec w).withCost fun _ _ => 170) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, F⟩ with hfid_m hfid_some he_lt he_not hx hends
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have h12_lt : 12 < 2 ^ w := by omega
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hfid_some
  have he_memG : eNew ∈ G.edges := by rw [hI.edges_eq]; exact Finset.mem_range.mpr he_lt
  have he_not_pref : eNew ∉ pref F := fun hm =>
    he_not (hI.S_eq ▸ Finset.mem_biUnion.mpr ⟨F, hF_mem, List.mem_toFinset.mpr hm⟩)
  have hplen_lt_m : (pref F).length < cfg.m := by
    have hsub : insert eNew (pref F).toFinset ⊆ Finset.range cfg.m := by
      intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finset.mem_range.mpr he_lt
      · exact Finset.mem_range.mpr (hI.pref_edges F hF_mem e (List.mem_toFinset.mp he'))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using he_not_pref),
      List.toFinset_card_of_nodup (hI.pref_nodup F hF_mem), Finset.card_range] at hcard
    omega
  have hplen1_lt : (pref F).length + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have hfid1_lt : fid + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have he1_lt : eNew + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have h12fid_lt : 12 * fid + 12 < 2 ^ w := by have := hW.rec_lt; omega
  have hrec_len := hI.fanRecL_len
  have hef_len := hI.edgeFanL_len
  have hefv_len := hI.edgeFromVL_len
  have heprev_len := hI.edgePrevEL_len
  have henext_len := hI.edgeNextEL_len
  have hrec_plen : fanRecL[12 * fid + 8]'(by omega) = (pref F).length := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 8 (by omega)]
    simp [hfid_some, fanRecWords]
  have hrec_lastE : fanRecL[12 * fid + 11]'(by omega) =
      match (pref F).getLast? with | none => 0 | some e => e + 1 := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 11 (by omega)]
    simp [hfid_some, fanRecWords]; rfl
  have ⟨_, hend_app, _, _⟩ :=
    walkVerticesFrom_append_edge (hI.pref_walk F hF_mem) he_memG (hx ▸ hends)
  sep_step; dsimp [FanPoolCfg.header] at hrec; subst hrec
  sep_step; subst hbase
  sep_step; rw [hrec_plen] at hplen; subst hplen
  sep_step; rw [hrec_lastE] at hlastE; subst hlastE
  sep_step; dsimp [FanPoolCfg.header] at hef; subst hef
  sep_step; dsimp [FanPoolCfg.header] at hefv; subst hefv
  sep_step; dsimp [FanPoolCfg.header] at heprev; subst heprev
  sep_step; dsimp [FanPoolCfg.header] at henext; subst henext
  sep_step; sep_step; sep_step; sep_step
  sep_step
  · -- `0 < (pref F).length`: link previous tail edge to `eNew`
    have hpos : 0 < (pref F).length := by wr_omega
    have hne_nil : pref F ≠ [] := List.ne_nil_of_length_pos hpos
    set prev := (pref F).getLast hne_nil with hprev_def
    have hlast_some : (pref F).getLast? = some prev := List.getLast?_eq_some_getLast hne_nil
    have hprev_lt : prev < cfg.m := hI.pref_edges F hF_mem prev (List.getLast_mem hne_nil)
    have hprev_ne : prev ≠ eNew := fun h => he_not_pref (h ▸ List.getLast_mem hne_nil)
    rw [hlast_some]; dsimp only
    sep_step
    sep_step; subst hprevE; rw [Nat.add_sub_cancel]
    sep_step
    sep_step; sep_step; sep_step
    have hrec'_eq : ∀ f' j, f' < cfg.m → j < 12 →
        (((fanRecL.set (12 * fid + 8) ((pref F).length + 1)).set (12 * fid + 9) y).set
          (12 * fid + 11) (eNew + 1)).getD (12 * f' + j) 0 =
          if f' = fid then
            (fanRecWords G ((nodes fid).headD 0 + 1) (pref F ++ [eNew]) (some F)).getD j 0
          else fanRecL.getD (12 * f' + j) 0 := by
      intro f' j hf' hj
      rw [set_fanRec_3 hrec_len hfid_m f' j hf' hj]
      by_cases hf : f' = fid
      · subst hf; simp only [↓reduceIte]
        have hhead_app : (pref F ++ [eNew]).head? = (pref F).head? := by
          cases hpF : pref F with
          | nil => exact absurd hpF hne_nil
          | cons a rest => rfl
        have hlast_app : (pref F ++ [eNew]).getLast? = some eNew := by simp
        have hold := hI.fanRecL_eq f' hf' j hj
        by_cases h8 : j = 8
        · subst h8; simp [fanRecWords]
        · by_cases h9 : j = 9
          · subst h9; simp [fanRecWords, hend_app]
          · by_cases h11 : j = 11
            · subst h11; simp [fanRecWords, hlast_app]
            · simp only [h8, h9, h11, ↓reduceIte, hold, hfid_some]
              interval_cases j <;> first | contradiction | simp [fanRecWords, hhead_app]
      · simp [hf]
    have henext'_eq : ∀ e < cfg.m,
        ((edgeNextEL.set eNew 0).set prev (eNew + 1)).getD e 0 =
          if e = eNew then 0
          else if (pref F).getLast? = some e then eNew + 1
          else edgeNextEL.getD e 0 := by
      intro e he
      rw [List.getD_eq_getElem _ _ (by simp [henext_len]; omega), hlast_some]
      by_cases h1 : e = eNew
      · subst h1; simp [List.getElem_set_ne hprev_ne, List.getElem_set_self]
      · by_cases h2 : e = prev
        · subst h2; simp [h1, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h1),
            List.getD_eq_getElem edgeNextEL 0 (by rw [henext_len]; exact he)]
          simp [h1, Ne.symm h2]
    have hI' := fanPoolInv_extend hI hfid_m hfid_some he_lt he_not hx hends
      (by simp [hrec_len]) hrec'_eq (by simp [henext_len]) henext'_eq
    rw [hlast_some] at hI'
    sep_apply fanPoolDS_intro hI' hW hfB hlB
    sep_step
  · -- `(pref F).length = 0`: set `pathFirstE`
    have hplen0 : (pref F).length = 0 := by wr_omega
    have hnil : pref F = [] := List.eq_nil_of_length_eq_zero hplen0
    have hlast_none : (pref F).getLast? = none := by simp [hnil]
    rw [hlast_none]
    sep_step
    sep_step; sep_step; sep_step
    have hrec'_eq : ∀ f' j, f' < cfg.m → j < 12 →
        ((((fanRecL.set (12 * fid + 10) (eNew + 1)).set (12 * fid + 8) ((pref F).length + 1)).set
          (12 * fid + 9) y).set (12 * fid + 11) (eNew + 1)).getD (12 * f' + j) 0 =
          if f' = fid then
            (fanRecWords G ((nodes fid).headD 0 + 1) (pref F ++ [eNew]) (some F)).getD j 0
          else fanRecL.getD (12 * f' + j) 0 := by
      intro f' j hf' hj
      rw [set_fanRec_4_alt hrec_len hfid_m f' j hf' hj]
      by_cases hf : f' = fid
      · subst hf; simp only [↓reduceIte]
        have hold := hI.fanRecL_eq f' hf' j hj
        by_cases h8 : j = 8
        · subst h8; simp [fanRecWords, hnil]
        · by_cases h9 : j = 9
          · subst h9; simp [fanRecWords, hend_app]
          · by_cases h10 : j = 10
            · subst h10; simp [fanRecWords, hnil]
            · by_cases h11 : j = 11
              · subst h11; simp [fanRecWords, hnil]
              · simp only [h8, h9, h10, h11, ↓reduceIte, hold, hfid_some]
                interval_cases j <;> first | contradiction | simp [fanRecWords]
      · simp [hf]
    have henext'_eq : ∀ e < cfg.m,
        (edgeNextEL.set eNew 0).getD e 0 =
          if e = eNew then 0
          else if (pref F).getLast? = some e then eNew + 1
          else edgeNextEL.getD e 0 := by
      intro e he
      rw [List.getD_eq_getElem _ _ (by simp [henext_len]; omega), hlast_none]
      by_cases h1 : e = eNew
      · subst h1; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm h1), List.getD_eq_getElem edgeNextEL 0 (by rw [henext_len]; exact he)]
        simp [h1]
    have hI' := fanPoolInv_extend hI hfid_m hfid_some he_lt he_not hx hends
      (by simp [hrec_len]) hrec'_eq (by simp [henext_len]) henext'_eq
    rw [hlast_none] at hI'
    sep_apply fanPoolDS_intro hI' hW hfB hlB
    sep_step

/-! ### `fanPathClearProg`: `O(|pref F| + 1)` path clearing -/

/-- Remove all edges of `pref F` from `S`, zeroing their 4 edge-indexed entries and resetting
`fanRec[12 * fid + 8 .. 11]` to `(0, F.center, 0, 0)`. -/
wram_def fanPathClearProg (fpH, fid) {
  rec := mem[fpH + 6]
  base := rec + 12 * fid
  u := mem[base + 1]
  plen := mem[base + 8]
  cur := mem[base + 10]
  ef := mem[fpH + 13]
  efv := mem[fpH + 14]
  eprev := mem[fpH + 15]
  enext := mem[fpH + 16]
  for t in 0 .. plen {
    e := cur - 1
    nxt := mem[enext + e]
    mem[ef + e] := 0
    mem[efv + e] := 0
    mem[eprev + e] := 0
    mem[enext + e] := 0
    cur := nxt
  }
  mem[base + 8] := 0
  mem[base + 9] := u
  mem[base + 10] := 0
  mem[base + 11] := 0
  return 0
}

def fanPathClearSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × VizingFan ℕ ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, fid] ∧ fid < cfg.m ∧ fanMap fid = some F⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args r =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, fid] ∧ r = 0⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap (Function.update pref F [])
        (S \ (pref F).toFinset) fb lb

/-- Loop invariant for `fanPathClearProg` after clearing the first `t` edges of `P = pref F`. -/
structure ClearPathInv (m : ℕ) (P : List ℕ) (ef0 efv0 eprev0 enext0 : List ℕ)
    (t cur : ℕ) (efL efvL eprevL enextL : List ℕ) : Prop where
  t_le : t ≤ P.length
  cur_eq : cur = if t < P.length then P.getD t 0 + 1 else 0
  ef_len : efL.length = m
  efv_len : efvL.length = m
  eprev_len : eprevL.length = m
  enext_len : enextL.length = m
  zeroed : ∀ i < t, let e := P.getD i 0
    efL.getD e 0 = 0 ∧ efvL.getD e 0 = 0 ∧ eprevL.getD e 0 = 0 ∧ enextL.getD e 0 = 0
  other : ∀ e < m, e ∉ P.take t →
    efL.getD e 0 = ef0.getD e 0 ∧ efvL.getD e 0 = efv0.getD e 0 ∧
    eprevL.getD e 0 = eprev0.getD e 0 ∧ enextL.getD e 0 = enext0.getD e 0

private theorem clearPathInv_step {m : ℕ} {P : List ℕ}
    {ef0 efv0 eprev0 enext0 efL efvL eprevL enextL : List ℕ} {t cur : ℕ}
    (hP_lt : ∀ e ∈ P, e < m) (hP_nd : P.Nodup)
    (hinv : ClearPathInv m P ef0 efv0 eprev0 enext0 t cur efL efvL eprevL enextL)
    (ht : t < P.length) :
    let e := P.getD t 0
    let nxt := if t + 1 < P.length then P.getD (t + 1) 0 + 1 else 0
    ClearPathInv m P ef0 efv0 eprev0 enext0 (t + 1) nxt
      (efL.set e 0) (efvL.set e 0) (eprevL.set e 0) (enextL.set e 0) := by
  set e := P.getD t 0 with he_def
  have he_eq : e = P[t]'ht := List.getD_eq_getElem P 0 ht
  have he_lt : e < m := hP_lt e (he_eq ▸ List.getElem_mem ht)
  have htake : P.take (t + 1) = P.take t ++ [e] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, he_eq]
  refine
    { t_le := by omega
      cur_eq := rfl
      ef_len := by simp [hinv.ef_len]
      efv_len := by simp [hinv.efv_len]
      eprev_len := by simp [hinv.eprev_len]
      enext_len := by simp [hinv.enext_len]
      zeroed := fun i hi => by
        by_cases hit : i = t
        · subst hit; rw [← he_def]
          exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinv.ef_len]; omega), List.getElem_set_self],
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.efv_len]; omega), List.getElem_set_self],
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.eprev_len]; omega), List.getElem_set_self],
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.enext_len]; omega), List.getElem_set_self]⟩
        · have hi_lt : i < t := by omega
          set ei := P.getD i 0
          have hei_eq : ei = P[i]'(by omega) := List.getD_eq_getElem P 0 (by omega)
          have hei_lt : ei < m := hP_lt ei (hei_eq ▸ List.getElem_mem (by omega))
          have hne : ei ≠ e := by
            intro h
            have hinj := List.nodup_iff_injective_getElem.mp hP_nd
            have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨t, ht⟩) (by simpa [← hei_eq, ← he_eq] using h)
            exact hit (by simpa using congrArg Fin.val hfin)
          have hprev := hinv.zeroed i hi_lt
          exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinv.ef_len]; omega),
                List.getElem_set_ne (Ne.symm hne),
                ← List.getD_eq_getElem efL 0 (by rw [hinv.ef_len]; omega)]; exact hprev.1,
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.efv_len]; omega),
                List.getElem_set_ne (Ne.symm hne),
                ← List.getD_eq_getElem efvL 0 (by rw [hinv.efv_len]; omega)]; exact hprev.2.1,
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.eprev_len]; omega),
                List.getElem_set_ne (Ne.symm hne),
                ← List.getD_eq_getElem eprevL 0 (by rw [hinv.eprev_len]; omega)]; exact hprev.2.2.1,
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.enext_len]; omega),
                List.getElem_set_ne (Ne.symm hne),
                ← List.getD_eq_getElem enextL 0 (by rw [hinv.enext_len]; omega)]; exact hprev.2.2.2⟩
      other := fun e' he' hnot => by
        rw [htake, List.mem_append, List.mem_singleton] at hnot; push Not at hnot
        have hprev := hinv.other e' he' hnot.1
        exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinv.ef_len]; omega),
              List.getElem_set_ne (Ne.symm hnot.2),
              ← List.getD_eq_getElem efL 0 (by rw [hinv.ef_len]; omega)]; exact hprev.1,
          by rw [List.getD_eq_getElem _ _ (by simp [hinv.efv_len]; omega),
              List.getElem_set_ne (Ne.symm hnot.2),
              ← List.getD_eq_getElem efvL 0 (by rw [hinv.efv_len]; omega)]; exact hprev.2.1,
          by rw [List.getD_eq_getElem _ _ (by simp [hinv.eprev_len]; omega),
              List.getElem_set_ne (Ne.symm hnot.2),
              ← List.getD_eq_getElem eprevL 0 (by rw [hinv.eprev_len]; omega)]; exact hprev.2.2.1,
          by rw [List.getD_eq_getElem _ _ (by simp [hinv.enext_len]; omega),
              List.getElem_set_ne (Ne.symm hnot.2),
              ← List.getD_eq_getElem enextL 0 (by rw [hinv.enext_len]; omega)]; exact hprev.2.2.2⟩ }

private theorem fanPoolInv_clearPath {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ} {F : VizingFan ℕ ℕ} {fid : ℕ}
    {fanRecL' efL' efvL' eprevL' enextL' : List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes)
    (hfid_m : fid < cfg.m) (hfid_some : fanMap fid = some F)
    (hClear : ClearPathInv cfg.m (pref F) edgeFanL edgeFromVL edgePrevEL edgeNextEL
      (pref F).length 0 efL' efvL' eprevL' enextL')
    (hrec'_len : fanRecL'.length = 12 * cfg.m)
    (hrec'_eq : ∀ f' j, f' < cfg.m → j < 12 →
      fanRecL'.getD (12 * f' + j) 0 =
        if f' = fid then (fanRecWords G ((nodes fid).headD 0 + 1) [] (some F)).getD j 0
        else fanRecL.getD (12 * f' + j) 0) :
    FanPoolInv cfg G ℱ fanMap (Function.update pref F []) (S \ (pref F).toFinset)
      fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL' fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      efL' efvL' eprevL' enextL' nodes := by
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hfid_some
  refine
    { edges_eq := hI.edges_eq
      fans_valid := hI.fans_valid
      fans_disj := hI.fans_disj
      fanFresh_le := hI.fanFresh_le
      fanFreeTop_le := hI.fanFreeTop_le
      fan_ge_fresh := hI.fan_ge_fresh
      fan_mem_F := hI.fan_mem_F
      F_mem_fan := hI.F_mem_fan
      fan_inj := hI.fan_inj
      fanFreeL_len := hI.fanFreeL_len
      fanFree_nodup := hI.fanFree_nodup
      fanFree_mem_iff := hI.fanFree_mem_iff
      fanFree_zero := hI.fanFree_zero
      leafFresh_le := hI.leafFresh_le
      leafFreeTop_le := hI.leafFreeTop_le
      leafFreeL_len := hI.leafFreeL_len
      leafFree_nodup := hI.leafFree_nodup
      leafFree_zero := hI.leafFree_zero
      nodes_none := hI.nodes_none
      nodes_len := hI.nodes_len
      nodes_lt := hI.nodes_lt
      nodes_nodup := hI.nodes_nodup
      nodes_disj := hI.nodes_disj
      leafFree_mem_iff := hI.leafFree_mem_iff
      leafPoolL_len := hI.leafPoolL_len
      leafPool_live := hI.leafPool_live
      leafPool_zero := hI.leafPool_zero
      fanRecL_len := hrec'_len
      fanRecL_eq := fun f' hf' j hj => by
        rw [hrec'_eq f' j hf' hj]
        by_cases h : f' = fid
        · subst h; simp [hfid_some]
        · simp only [h, ↓reduceIte]
          rw [hI.fanRecL_eq f' hf' j hj]
          cases hm : fanMap f' with
          | none => rfl
          | some F' =>
            have hne : F' ≠ F := fun heq => h (hI.fan_inj f' fid F' hm (heq ▸ hfid_some))
            simp [Function.update_of_ne hne]
      vFanIdL_len := hI.vFanIdL_len
      vFanPosL_len := hI.vFanPosL_len
      vFan_center := hI.vFan_center
      vFan_leaf := hI.vFan_leaf
      vFan_zero := hI.vFan_zero
      S_eq := by
        ext e; simp only [Finset.mem_sdiff, hI.S_eq, Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · rintro ⟨⟨F', hF', hm⟩, hnot⟩
          have hne : F' ≠ F := fun h => hnot (h ▸ hm)
          exact ⟨F', hF', by rw [Function.update_of_ne hne]; exact hm⟩
        · rintro ⟨F', hF', hm⟩
          have hne : F' ≠ F := fun h => by subst h; simp at hm
          rw [Function.update_of_ne hne] at hm
          exact ⟨⟨F', hF', hm⟩, fun hmF =>
            Finset.disjoint_left.mp (hI.pref_disj F hF_mem F' hF' (Ne.symm hne))
              (List.mem_toFinset.mpr hmF) (List.mem_toFinset.mpr hm)⟩
      pref_edges := fun F' hF' e he => by
        by_cases h : F' = F
        · subst h; simp at he
        · rw [Function.update_of_ne h] at he; exact hI.pref_edges F' hF' e he
      pref_nodup := fun F' hF' => by
        by_cases h : F' = F
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hI.pref_nodup F' hF'
      pref_walk := fun F' hF' => by
        by_cases h : F' = F
        · subst h; simp [walkVerticesFrom]; exact ⟨rfl, fun _ h => by simp at h⟩
        · rw [Function.update_of_ne h]; exact hI.pref_walk F' hF'
      pref_disj := fun F₁ h1 F₂ h2 hne => by
        by_cases h1F : F₁ = F
        · subst h1F; simp
        · by_cases h2F : F₂ = F
          · subst h2F; simp
          · rw [Function.update_of_ne h1F, Function.update_of_ne h2F]
            exact hI.pref_disj F₁ h1 F₂ h2 hne
      edgeFanL_len := hClear.ef_len
      edgeFromVL_len := hClear.efv_len
      edgePrevEL_len := hClear.eprev_len
      edgeNextEL_len := hClear.enext_len
      edge_live := fun f' hf' F' hF' k hk => by
        have hne : f' ≠ fid := fun h => by
          subst h; rw [hfid_some] at hF'; injection hF' with hF'; subst hF'; simp at hk
        have hneF : F' ≠ F := fun h => hne (hI.fan_inj f' fid F' hF' (h ▸ hfid_some))
        simp only [Function.update_of_ne hneF] at hk ⊢
        set ek := (pref F')[k]'hk
        have hF'm : F' ∈ ℱ := hI.fan_mem_F f' F' hF'
        have hek_lt : ek < cfg.m := hI.pref_edges F' hF'm ek (List.getElem_mem hk)
        have hek_not : ek ∉ (pref F).take (pref F).length := by
          rw [List.take_length]
          exact fun hm => Finset.disjoint_left.mp (hI.pref_disj F hF_mem F' hF'm (Ne.symm hneF))
            (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr (List.getElem_mem hk))
        have ho := hClear.other ek hek_lt hek_not
        have hprev := hI.edge_live f' hf' F' hF' k hk
        exact ⟨ho.1.trans hprev.1, ho.2.1.trans hprev.2.1,
          ho.2.2.1.trans hprev.2.2.1, ho.2.2.2.trans hprev.2.2.2⟩
      edge_zero := fun e he hnot => by
        by_cases hm : e ∈ pref F
        · rw [List.mem_iff_getElem] at hm
          obtain ⟨i, hi, rfl⟩ := hm
          have hget : (pref F).getD i 0 = (pref F)[i]'hi := List.getD_eq_getElem (pref F) 0 hi
          rw [← hget]; exact hClear.zeroed i hi
        · have hnotS : e ∉ S := fun hmS => hnot (Finset.mem_sdiff.mpr ⟨hmS, by simpa using hm⟩)
          have hnotT : e ∉ (pref F).take (pref F).length := by rwa [List.take_length]
          have ho := hClear.other e he hnotT
          have hprev := hI.edge_zero e he hnotS
          exact ⟨ho.1.trans hprev.1, ho.2.1.trans hprev.2.1,
            ho.2.2.1.trans hprev.2.2.1, ho.2.2.2.trans hprev.2.2.2⟩ }

theorem fanPathClearProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanPathClearProg) :
    MeetsPriv w p f ((fanPathClearSpec w).withCost fun x _ =>
      85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length + 145) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, F⟩ with hfid_m hfid_some
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have h12_lt : 12 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hfid_some
  have hrec_len := hI.fanRecL_len
  have h12fid_lt : 12 * fid + 12 < 2 ^ w := by have := hW.rec_lt; omega
  have hrec_u : fanRecL[12 * fid + 1]'(by omega) = F.center := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 1 (by omega)]
    simp [hfid_some, fanRecWords]
  have hrec_plen : fanRecL[12 * fid + 8]'(by omega) = (pref F).length := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 8 (by omega)]
    simp [hfid_some, fanRecWords]
  have hrec_first : fanRecL[12 * fid + 10]'(by omega) =
      if 0 < (pref F).length then (pref F).getD 0 0 + 1 else 0 := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 10 (by omega)]
    simp only [hfid_some, fanRecWords, List.getD_eq_getElem?_getD]
    cases hpF : pref F with
    | nil => rfl
    | cons a rest => rfl
  sep_step; dsimp [FanPoolCfg.header] at hrec; subst hrec
  sep_step; subst hbase
  sep_step; rw [hrec_u] at hu; subst hu
  sep_step; rw [hrec_plen] at hplen; subst hplen
  sep_step; rw [hrec_first] at hcur; subst hcur
  sep_step; dsimp [FanPoolCfg.header] at hef; subst hef
  sep_step; dsimp [FanPoolCfg.header] at hefv; subst hefv
  sep_step; dsimp [FanPoolCfg.header] at heprev; subst heprev
  sep_step; dsimp [FanPoolCfg.header] at henext; subst henext
  have hinit_inv : ClearPathInv cfg.m (pref F) edgeFanL edgeFromVL edgePrevEL edgeNextEL
      0 (if 0 < (pref F).length then (pref F).getD 0 0 + 1 else 0)
      edgeFanL edgeFromVL edgePrevEL edgeNextEL :=
    { t_le := Nat.zero_le _
      cur_eq := rfl
      ef_len := hI.edgeFanL_len
      efv_len := hI.edgeFromVL_len
      eprev_len := hI.edgePrevEL_len
      enext_len := hI.edgeNextEL_len
      zeroed := fun _ h => by omega
      other := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩ }
  sep_for (fun t (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    ⟨[fpH, fid, cfg.fanRec, cfg.fanRec + 12 * fid, F.center, (pref F).length, st.1,
        cfg.edgeFan, cfg.edgeFromV, cfg.edgePrevE, cfg.edgeNextE, t, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      (),
      ClearPathInv cfg.m (pref F) edgeFanL edgeFromVL edgePrevEL edgeNextEL
        t st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1,
      70 * ((pref F).length - t) + 55,
      [Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop),
       Assn.list cfg.fanRec fanRecL, Assn.list cfg.fanFree fanFreeL,
       Assn.list cfg.leafPool leafPoolL, Assn.list cfg.leafFree leafFreeL,
       idxSet cfg.activeFans cfg.m (liveFanIds cfg.m fanMap),
       Assn.list cfg.vFanId vFanIdL, Assn.list cfg.vFanPos vFanPosL,
       Assn.list cfg.edgeFan st.2.1, Assn.list cfg.edgeFromV st.2.2.1,
       Assn.list cfg.edgePrevE st.2.2.2.1, Assn.list cfg.edgeNextE st.2.2.2.2.1]⟩)
    with ⟨curC, efCur, efvCur, eprevCur, enextCur, eTmp, nxtTmp⟩
  · -- Loop body: `t < (pref F).length`
    have hinv_c : ClearPathInv cfg.m (pref F) edgeFanL edgeFromVL edgePrevEL edgeNextEL
        t curC efCur efvCur eprevCur enextCur := by assumption
    have hcur_c : curC = (pref F).getD t 0 + 1 := by
      have := hinv_c.cur_eq; simp only [hhi, ↓reduceIte] at this; exact this
    set e := (pref F).getD t 0 with he_def
    have he_eq : e = (pref F)[t]'hhi := List.getD_eq_getElem (pref F) 0 hhi
    have he_lt : e < cfg.m := hI.pref_edges F hF_mem e (he_eq ▸ List.getElem_mem hhi)
    have he_not_take : e ∉ (pref F).take t := by
      intro hm
      rw [List.mem_iff_getElem] at hm
      obtain ⟨j, hj, hjeq⟩ := hm
      have hj_lt : j < t := by simp at hj; omega
      rw [List.getElem_take] at hjeq
      have hinj := List.nodup_iff_injective_getElem.mp (hI.pref_nodup F hF_mem)
      have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, hhi⟩) (hjeq.trans he_eq)
      have : j = t := congrArg Fin.val hfin
      omega
    have hef_len := hinv_c.ef_len
    have hefv_len := hinv_c.efv_len
    have heprev_len := hinv_c.eprev_len
    have henext_len := hinv_c.enext_len
    have hnxt_eq : enextCur[e]'(by omega) =
        if t + 1 < (pref F).length then (pref F).getD (t + 1) 0 + 1 else 0 := by
      rw [← List.getD_eq_getElem enextCur 0 (by omega),
        (hinv_c.other e he_lt he_not_take).2.2.2]
      have hl := (hI.edge_live fid hfid_m F hfid_some t hhi).2.2.2
      rw [← he_eq] at hl; rw [hl]
      by_cases ht1 : t + 1 < (pref F).length
      · simp only [ht1, ↓reduceDIte, ↓reduceIte, List.getD_eq_getElem (pref F) 0 ht1]
      · simp only [ht1, ↓reduceDIte, ↓reduceIte]
    rw [hcur_c]
    sep_step
    sep_step; rw [hnxt_eq]
    sep_step; sep_step; sep_step; sep_step
    sep_step
    exact clearPathInv_step (hI.pref_edges F hF_mem) (hI.pref_nodup F hF_mem) hinv_c hhi
  · -- After loop: `t = (pref F).length`
    have hinv_end : ClearPathInv cfg.m (pref F) edgeFanL edgeFromVL edgePrevEL edgeNextEL
        (pref F).length curC efCur efvCur eprevCur enextCur := by assumption
    have hcur0 : curC = 0 := by have := hinv_end.cur_eq; simpa using this
    sep_step; sep_step; sep_step; sep_step
    have hrec'_eq : ∀ f' j, f' < cfg.m → j < 12 →
        ((((fanRecL.set (12 * fid + 8) 0).set (12 * fid + 9) F.center).set
          (12 * fid + 10) 0).set (12 * fid + 11) 0).getD (12 * f' + j) 0 =
          if f' = fid then (fanRecWords G ((nodes fid).headD 0 + 1) [] (some F)).getD j 0
          else fanRecL.getD (12 * f' + j) 0 := by
      intro f' j hf' hj
      rw [set_fanRec_4 hrec_len hfid_m f' j hf' hj]
      by_cases hf : f' = fid
      · subst hf; simp only [↓reduceIte]
        have hold := hI.fanRecL_eq f' hf' j hj
        by_cases h8 : j = 8
        · subst h8; simp [fanRecWords]
        · by_cases h9 : j = 9
          · subst h9; simp [fanRecWords, pathEnd]
          · by_cases h10 : j = 10
            · subst h10; simp [fanRecWords]
            · by_cases h11 : j = 11
              · subst h11; simp [fanRecWords]
              · simp only [h8, h9, h10, h11, ↓reduceIte, hold, hfid_some]
                interval_cases j <;> first | contradiction | simp [fanRecWords]
      · simp [hf]
    have hClear0 : ClearPathInv cfg.m (pref F) edgeFanL edgeFromVL edgePrevEL edgeNextEL
        (pref F).length 0 efCur efvCur eprevCur enextCur := by rwa [← hcur0]
    have hI' := fanPoolInv_clearPath hI hfid_m hfid_some hClear0 (by simp [hrec_len]) hrec'_eq
    sep_apply fanPoolDS_intro hI' hW hfB hlB
    sep_step

/-! ### `fanPoolClearAllProg`: full teardown of any `FanPool` back to `fanPoolFree` -/

/-- Tear down an arbitrary `FanPool` (clearing every remaining prefix path, deleting every live
fan, zeroing `snapBuf`, and calling `fanPoolClearEmptyProg`) back to `fanPoolFree`. -/
wram_def fanPoolClearAllProg (fCopyIds fPathClear fDelete fClearEmpty fZeroBuf1 : ℕ)
    (fpH, snapBuf) {
  cnt := fCopyIds(fpH, snapBuf)
  for t in 0 .. cnt {
    fid := mem[snapBuf + t]
    d1 := fPathClear(fpH, fid)
    d2 := fDelete(fpH, fid)
  }
  d3 := fZeroBuf1(snapBuf, cnt)
  d4 := fClearEmpty(fpH)
  return 0
}

def fanPoolClearAllSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb) args =>
    ⨆ (fpH : ℕ) (snapBuf : ℕ),
      ⌜args = [fpH, snapBuf]⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb *
      Assn.free snapBuf cfg.m
  post := fun (cfg, _, _, _, _, _, _, _) args r =>
    ⨆ (fpH : ℕ) (snapBuf : ℕ),
      ⌜args = [fpH, snapBuf] ∧ r = 0⌝ *
      fanPoolFree fpH cfg *
      Assn.free snapBuf cfg.m

/-- Loop invariant for `fanPoolClearAllProg` after deleting the first `t` IDs in `ids`. -/
structure ClearAllInv (m : ℕ) (ids : List ℕ) (ℱ0 : Finset (VizingFan ℕ ℕ))
    (fanMap0 : ℕ → Option (VizingFan ℕ ℕ)) (pref0 : VizingFan ℕ ℕ → List ℕ)
    (t : ℕ) (ℱC : Finset (VizingFan ℕ ℕ)) (fanMapC : ℕ → Option (VizingFan ℕ ℕ))
    (prefC : VizingFan ℕ ℕ → List ℕ) (SC : Finset ℕ) : Prop where
  t_le : t ≤ ids.length
  map_rem : ∀ j, fanMapC j = if j ∈ ids.take t then none else fanMap0 j
  F_card : ℱC.card = ids.length - t
  F_sub : ℱC ⊆ ℱ0
  F_sum_le : ∑ F' ∈ ℱC, F'.leaves.length ≤ ∑ F' ∈ ℱ0, F'.leaves.length
  pref_eq : ∀ F' ∈ ℱC, prefC F' = pref0 F'
  S_eq : SC = ℱC.biUnion fun F' => (prefC F').toFinset
  S_card_eq : SC.card = ∑ F' ∈ ℱC, (prefC F').length

theorem fanPoolClearAllProg_meetsPriv {w : ℕ} {p : Program}
    {f fCopyIds fPathClear fDelete fClearEmpty fZeroBuf1 : ℕ}
    (hp : p.procs[f]? = some (fanPoolClearAllProg fCopyIds fPathClear fDelete fClearEmpty fZeroBuf1))
    (hCopyIds : MeetsPriv w p fCopyIds
      ((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55))
    (hPathClear : MeetsPriv w p fPathClear
      ((fanPathClearSpec w).withCost fun x _ =>
        85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length + 145))
    (hDelete : MeetsPriv w p fDelete
      ((fanPoolDeleteSpec w).withCost fun x _ => 125 * x.2.2.2.2.2.2.2.2.leaves.length + 450))
    (hClearEmpty : MeetsPriv w p fClearEmpty
      ((fanPoolClearEmptySpec w).withCost fun x _ =>
        25 * (x.2.2.2.2.2.1 + x.2.2.2.2.2.2) + 580))
    (hZeroBuf1 : MeetsPriv w p fZeroBuf1
      (zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20)) :
    MeetsPriv w p f ((fanPoolClearAllSpec w).withCost fun x _ =>
      85 * x.2.2.2.2.2.1.card + 150 * x.2.2.2.2.2.2.2 + 720 * x.2.2.2.2.2.2.1 + 760) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCopyIds' := hCopyIds isPriv
  have hPathClear' := hPathClear isPriv
  have hDelete' := hDelete isPriv
  have hClearEmpty' := hClearEmpty isPriv
  have hZeroBuf1' := hZeroBuf1 isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb⟩
  -- Extract initial `FanPool` bounds (`ℱ.card ≤ fb`, `∑ |F| ≤ lb`, `S.card = ∑ |pref F|`).
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI0 : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hF_le_fb : ℱ.card ≤ fb := by have := hI0.card_add_fanFreeTop; omega
  have hSum_le_lb : ∑ F' ∈ ℱ, F'.leaves.length ≤ lb := by
    have := hI0.sum_leaves_add_leafFreeTop; omega
  have hS_card0 : S.card = ∑ F' ∈ ℱ, (pref F').length := by
    rw [hI0.S_eq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun F' hF' => List.toFinset_card_of_nodup (hI0.pref_nodup F' hF')
    · intro F1 h1 F2 h2 hne; exact hI0.pref_disj F1 h1 F2 h2 hne
  have h1_lt : 1 < 2 ^ w := by have := hW.hdr_lt; omega
  sep_apply fanPoolDS_intro hI0 hW hfB hlB
  sep_words
  unfold Assn.free
  have hF_le_m : ℱ.card ≤ cfg.m := by have := hI0.card_add_fanFreeTop; have := hI0.fanFresh_le; omega
  have hrep_len : ℱ.card ≤ (List.replicate cfg.m 0).length := by simp [hF_le_m]
  sep_step from (cfg, G, ℱ, fanMap, pref, S, fb, lb, List.replicate cfg.m 0)
  have hls_len : ls.length = ℱ.card := by assumption
  have hls_nd : ls.Nodup := by assumption
  have hls_fin : ls.toFinset = liveFanIds cfg.m fanMap := by assumption
  set ys' := ls ++ (List.replicate cfg.m 0).drop ls.length with hys'_def
  have hys_len : ys'.length = cfg.m := by simp [hys'_def, hls_len, hF_le_m]
  have hys_z : ∀ j, ℱ.card ≤ j → j < cfg.m → ys'.getD j 0 = 0 := by
    intro j hj1 hj2
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [hys'_def, List.getElem_append_right (by omega : ls.length ≤ j),
      List.getElem_drop, List.getElem_replicate]
  have hinit_inv : ClearAllInv cfg.m ls ℱ fanMap pref 0 ℱ fanMap pref S :=
    { t_le := Nat.zero_le _
      map_rem := fun j => by simp
      F_card := by omega
      F_sub := Finset.Subset.rfl
      F_sum_le := le_rfl
      pref_eq := fun _ _ => rfl
      S_eq := hI0.S_eq
      S_card_eq := hS_card0 }
  rw [hls_len]
  sep_for (fun t (st : Finset (VizingFan ℕ ℕ) × (ℕ → Option (VizingFan ℕ ℕ)) ×
      (VizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ × ℕ) =>
    ⟨[fpH, snapBuf, ℱ.card, t, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2, 0, 0],
      (),
      ClearAllInv cfg.m ls ℱ fanMap pref t st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      85 * st.2.2.2.1.card + 125 * (∑ F' ∈ st.1, F'.leaves.length) + 630 * st.1.card +
        25 * ℱ.card + 25 * (fb + lb) + 620,
      [fanPoolDS w fpH cfg G st.1 st.2.1 st.2.2.1 st.2.2.2.1 fb lb,
       Assn.list snapBuf ys']⟩)
    with ⟨ℱC, fanMapC, prefC, SC, fidTmp, d1Tmp, d2Tmp⟩
  · -- Loop body: `t < ℱ.card`
    have hinv_c : ClearAllInv cfg.m ls ℱ fanMap pref t ℱC fanMapC prefC SC := by assumption
    set fid := ys'[t]'(by omega) with hfid_def
    have hfid_ids : fid = ls[t]'(by omega) := by
      simp [hys'_def, hfid_def, List.getElem_append_left (by omega : t < ls.length)]
    have hfid_mem_ids : fid ∈ ls := hfid_ids ▸ List.getElem_mem (by omega)
    have hfid_live : fid ∈ liveFanIds cfg.m fanMap := by
      rw [← hls_fin, List.mem_toFinset]; exact hfid_mem_ids
    obtain ⟨hfid_m, F, hF_some0⟩ := mem_liveFanIds.mp hfid_live
    have hfid_not_take : fid ∉ ls.take t := by
      intro hm; rw [List.mem_iff_getElem] at hm; obtain ⟨j, hj, hjeq⟩ := hm
      have hj_lt : j < t := by simp [hls_len] at hj; omega
      rw [List.getElem_take] at hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hls_nd
      have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, by omega⟩) (hjeq.trans hfid_ids)
      have : j = t := congrArg Fin.val hfin
      omega
    have hF_someC : fanMapC fid = some F := by
      rw [hinv_c.map_rem fid, ite_eq_right (fun h => absurd h hfid_not_take)]; exact hF_some0
    -- Extract `F ∈ ℱC` from `fanPoolDS`.
    sep_apply fanPoolDS_eq w fpH cfg G ℱC fanMapC prefC SC fb lb
    have hIC := h_4
    have hF_memC : F ∈ ℱC := hIC.fan_mem_F fid F hF_someC
    have hpref_sub : (prefC F).toFinset ⊆ SC := by
      rw [hIC.S_eq]; exact Finset.subset_biUnion_of_mem (fun F' => (prefC F').toFinset) hF_memC
    have hS_split : (SC \ (prefC F).toFinset).card + (prefC F).length = SC.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hpref_sub
      rwa [List.toFinset_card_of_nodup (hIC.pref_nodup F hF_memC)] at h1
    have hSum_split : (∑ F' ∈ ℱC.erase F, F'.leaves.length) + F.leaves.length =
        ∑ F' ∈ ℱC, F'.leaves.length := Finset.sum_erase_add _ _ hF_memC
    have hCard_split : (ℱC.erase F).card + 1 = ℱC.card := by
      have := Finset.card_erase_of_mem hF_memC
      have hpos : 0 < ℱC.card := Finset.card_pos.mpr ⟨F, hF_memC⟩
      omega
    have hpref_disjC := hIC.pref_disj
    have hpref_ndC := hIC.pref_nodup
    sep_apply fanPoolDS_intro hIC (by assumption) (by assumption) (by assumption)
    sep_step
    sep_step from (cfg, G, ℱC, fanMapC, prefC, SC, fb, lb, F)
    sep_step from (cfg, G, ℱC, fanMapC, Function.update prefC F [], SC \ (prefC F).toFinset, fb, lb, F)
    have htake1 : ls.take (t + 1) = ls.take t ++ [fid] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, ← hfid_ids]
    have hnext : ClearAllInv cfg.m ls ℱ fanMap pref (t + 1)
        (ℱC.erase F) (Function.update fanMapC fid none) (Function.update prefC F [])
        (SC \ (prefC F).toFinset) :=
      { t_le := by omega
        map_rem := fun j => by
          rw [htake1]
          by_cases h : j = fid
          · subst h; simp
          · rw [Function.update_of_ne h, hinv_c.map_rem j]; simp [h]
        F_card := by have := hinv_c.F_card; omega
        F_sub := Finset.Subset.trans (Finset.erase_subset _ _) hinv_c.F_sub
        F_sum_le := by have := hinv_c.F_sum_le; omega
        pref_eq := fun F' hF' => by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hF'
          rw [Function.update_of_ne hne]; exact hinv_c.pref_eq F' hmem
        S_eq := by
          ext e; simp only [Finset.mem_sdiff, hinv_c.S_eq, Finset.mem_biUnion, Finset.mem_erase,
            List.mem_toFinset]
          constructor
          · rintro ⟨⟨F', hF', hm⟩, hnot⟩
            have hne : F' ≠ F := fun h => hnot (h ▸ hm)
            exact ⟨F', ⟨hne, hF'⟩, by rw [Function.update_of_ne hne]; exact hm⟩
          · rintro ⟨F', ⟨hne, hF'⟩, hm⟩
            rw [Function.update_of_ne hne] at hm
            exact ⟨⟨F', hF', hm⟩, fun hmF =>
              Finset.disjoint_left.mp (hpref_disjC F hF_memC F' hF' (Ne.symm hne))
                (List.mem_toFinset.mpr hmF) (List.mem_toFinset.mpr hm)⟩
        S_card_eq := by
          have h1 : ∑ F' ∈ ℱC.erase F, (Function.update prefC F [] F').length =
              ∑ F' ∈ ℱC.erase F, (prefC F').length :=
            Finset.sum_congr rfl fun F' hF' => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hF').1]
          rw [h1]
          have h2 : (∑ F' ∈ ℱC.erase F, (prefC F').length) + (prefC F).length =
              ∑ F' ∈ ℱC, (prefC F').length := Finset.sum_erase_add _ _ hF_memC
          have := hinv_c.S_card_eq
          omega }
    exact hnext
  · -- After loop: `t = ℱ.card`, so `ℱC = ∅`
    have hinv_end : ClearAllInv cfg.m ls ℱ fanMap pref ℱ.card ℱC fanMapC prefC SC := by assumption
    have hℱ_empty : ℱC = ∅ := Finset.card_eq_zero.mp (by have := hinv_end.F_card; omega)
    have hzero_len : ℱ.card ≤ ys'.length := by omega
    have hys'_z' : ∀ j, ℱ.card ≤ j → j < ys'.length → ys'.getD j 0 = 0 := fun j h1 h2 =>
      hys_z j h1 (by omega)
    sep_step from (ys', ℱ.card)
    rw [hys_len, hℱ_empty]
    sep_step from (cfg, G, fanMapC, prefC, SC, fb, lb)
    unfold Assn.free
    sep_step

end Vizing.Sec7Prog
