module

public import Vizing.DS9.UCompDef
public import Vizing.DS9.ColoringDef

/-!
# Helper queries and pure invariant lemmas for `UCompDS` insertion and deletion

Shared low-level `MeetsPriv` query helpers and pure mathematical lemmas used by
`Vizing/DS9/UCompInsert.lean` and `Vizing/DS9/UCompDelete.lean`:

* `colCheckEnds (cH, e, u, v)`: returns `1` iff `G.ends e = s(u, v)`, else `0` (`MeetsPriv`, `45`).
* `uReadOwner (uH, e)`: returns `edgeOwner[e]` (`0` if unowned, `id + 1` if owned by slot `id`)
  (`MeetsPriv`, `25`).
* `uSlotMatchEdge (uH, id, u, v, e, alpha)`: returns `1` iff `idMap id = some (.edge ⟨u, v, e, alpha⟩)`
  (`MeetsPriv`, `80`).
* `uSlotMatchFan (uH, id, u, v, w, e1, e2, alpha, beta)`: returns `1` iff
  `idMap id = some (.fan ⟨u, v, w, e1, e2, alpha, beta⟩)` (`MeetsPriv`, `115`).
* Pure lemmas: `card_lt_of_unowned_edge`, `UCompInv.insert_edge`, `UCompInv.insert_fan`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `colCheckEnds`: check whether `G.ends e = s(u, v)` -/

/-- Return `1` iff edge `e` has endpoints `{u, v}`, else `0`. -/
wram_def colCheckEnds (cH, e, u, v) {
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  eu := mem[uArr + e]
  ev := mem[vArr + e]
  if eu == u {
    if ev == v {
      return 1
    }
  }
  if eu == v {
    if ev == u {
      return 1
    }
  }
  return 0
}

/-- Specification of `colCheckEnds`: returns `1` if `G.ends e = s(u, v)` and `0` otherwise. -/
def colCheckEndsSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [cH, e, u, v] ∧ e < cfg.m⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args r => ⨆ (cH : ℕ) (e : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [cH, e, u, v] ∧ (r = 1 ↔ G.ends e = s(u, v)) ∧ (r = 0 ∨ r = 1)⌝ *
    coloringDS w cH cfg G χ ds

theorem colCheckEnds_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some colCheckEnds) :
    MeetsPriv w p f ((colCheckEndsSpec w).withCost fun _ _ => 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hG : ColoringGraphInv cfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cfg := h_2
  have huL_len := hG.uL_len
  have hvL_len := hG.vL_len
  have hends := hG.ends_eq e he
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hends
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; sep_step
  sep_apply coloringDS_intro hG hS hW
  sep_step
  · sep_step
    · have hok : G.ends e = s(u, v) := hends.2.2.trans (by rw [hcond, hcond_1])
      sep_step
    · sep_step; sep_step
      · sep_step
        sep_step
        have hno : G.ends e ≠ s(u, v) := by
          intro h; rw [hends.2.2, Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd h2 hcond_1
          · exact absurd h2 hcond_3
        sep_step
      · sep_step
        have hno : G.ends e ≠ s(u, v) := by
          intro h; rw [hends.2.2, Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h2 hcond_1
          · exact absurd h1 hcond_2
        sep_step; simp [hno]
  · sep_step; sep_step
    · sep_step
      · have hok : G.ends e = s(u, v) := hends.2.2.trans (by rw [hcond_1, hcond_2, Sym2.eq_swap])
        sep_step
      · sep_step
        have hno : G.ends e ≠ s(u, v) := by
          intro h; rw [hends.2.2, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hcond
          · exact absurd h2 hcond_2
        sep_step; simp [hno]
    · sep_step
      have hno : G.ends e ≠ s(u, v) := by
        intro h; rw [hends.2.2, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hcond
        · exact absurd h1 hcond_1
      sep_step

/-! ### `uReadOwner`: read `edgeOwner[e]` -/

/-- Return `edgeOwner[e]` (`0` if unowned, `id + 1` if edge `e` belongs to live component `id`). -/
wram_def uReadOwner (uH, e) {
  ow := mem[uH + 4]
  r := mem[ow + e]
  return r
}

/-- Specification of `uReadOwner`: returns `0` iff no live component owns `e`, and `id + 1` iff
slot `id < cCfg.m` holds a component `g ∈ U` with `e ∈ g.edges`. -/
def uReadOwnerSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args => ⨆ (uH : ℕ) (e : ℕ),
    ⌜args = [uH, e] ∧ e < cCfg.m⌝ * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r => ⨆ (uH : ℕ) (e : ℕ),
    ⌜args = [uH, e] ∧
      (r = 0 ↔ ∀ g ∈ U, e ∉ g.edges) ∧
      (∀ id, r = id + 1 ↔ ∃ g, idMap id = some g ∧ e ∈ g.edges) ∧
      (0 < r → r - 1 < cCfg.m)⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uReadOwner_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some uReadOwner) :
    MeetsPriv w p f ((uReadOwnerSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩ with he
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have how_len := hI.ownerL_len
  sep_step; dsimp [UCompCfg.header] at how; subst how
  sep_step
  have hget : ownerL.getD e 0 = ownerL[e]'(by wr_omega) :=
    List.getD_eq_getElem ownerL 0 (by wr_omega)
  have hzero : ownerL[e]'(by wr_omega) = 0 ↔ ∀ g ∈ U, e ∉ g.edges := by
    rw [← hget, hI.ownerL_zero e he]
    constructor
    · intro h0 g hgU
      obtain ⟨id, _, hid⟩ := hI.U_mem_id g hgU
      exact h0 id g hid
    · intro h0 id g hid
      exact h0 g (hI.id_mem_U id g hid)
  have hpos : ∀ id, ownerL[e]'(by wr_omega) = id + 1 ↔ ∃ g, idMap id = some g ∧ e ∈ g.edges := by
    intro id; rw [← hget]; exact hI.ownerL_pos e he id
  have hlt : 0 < ownerL[e]'(by wr_omega) → ownerL[e]'(by wr_omega) - 1 < cCfg.m := by
    intro hgt
    have heq : ownerL[e]'(by wr_omega) = (ownerL[e]'(by wr_omega) - 1) + 1 := by omega
    obtain ⟨g, hid, _⟩ := (hpos _).mp heq
    by_contra hge
    have hge_f : ownerL[e]'(by wr_omega) - 1 ≥ freshId := by have := hI.fresh_le; omega
    rw [hI.id_ge_fresh _ hge_f] at hid; cases hid
  sep_apply uCompDS_intro hI hW
  sep_step

/-! ### `uSlotMatchEdge` and `uSlotMatchFan`: compare slot `id` against a component -/

/-- Return `1` iff slot `id` stores the exact u-edge `⟨u, v, e, alpha⟩`, else `0`. -/
wram_def uSlotMatchEdge (uH, id, u, v, e, alpha) {
  compRec := mem[uH + 2]
  base := compRec + 8 * id
  w0 := mem[base]
  if w0 == 1 {
    w1 := mem[base + 1]
    if w1 == u {
      w2 := mem[base + 2]
      if w2 == v {
        w4 := mem[base + 4]
        if w4 == e {
          w6 := mem[base + 6]
          if w6 == alpha {
            return 1
          }
        }
      }
    }
  }
  return 0
}

/-- Specification of `uSlotMatchEdge`: returns `1` iff `idMap id = some (.edge ⟨u, v, e, alpha⟩)`
and `0` otherwise. -/
def uSlotMatchEdgeSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args =>
    ⨆ (uH : ℕ) (id : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ),
    ⌜args = [uH, id, u, v, e, alpha] ∧ id < cCfg.m⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r =>
    ⨆ (uH : ℕ) (id : ℕ) (u : ℕ) (v : ℕ) (e : ℕ) (alpha : ℕ),
    ⌜args = [uH, id, u, v, e, alpha] ∧
      (r = 1 ↔ idMap id = some (.edge ⟨u, v, e, alpha⟩)) ∧ (r = 0 ∨ r = 1)⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uSlotMatchEdge_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some uSlotMatchEdge) :
    MeetsPriv w p f ((uSlotMatchEdgeSpec w).withCost fun _ _ => 85) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩ with hid
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hlen := hI.compRecL_len
  have hrec := fun j (hj : j < 8) => hI.compRecL_eq id hid j hj
  have hget : ∀ j (hj : j < 8), compRecL[8 * id + j]'(by omega) = (compRecord (idMap id)).getD j 0 := by
    intro j hj
    have := hrec j hj
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step; subst hbase
  sep_step; subst hw0
  have h0 : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
    simpa using hget 0 (by omega)
  sep_step
  · sep_step; sep_step; subst hw1
    have h1 := hget 1 (by omega)
    sep_step
    · sep_step; sep_step; subst hw2
      have h2 := hget 2 (by omega)
      sep_step
      · sep_step; sep_step; subst hw4
        have h4 := hget 4 (by omega)
        sep_step
        · sep_step; sep_step; subst hw6
          have h6 := hget 6 (by omega)
          sep_step
          · sep_apply uCompDS_intro hI hW
            sep_step
            refine ⟨fun _ => ?_, fun _ => rfl⟩
            cases hm : idMap id with
            | none => rw [hm] at h0; simp [compRecord] at h0; omega
            | some g =>
              cases g with
              | fan _ => rw [hm] at h0; simp [compRecord] at h0; omega
              | edge ge =>
                rw [hm] at h1 h2 h4 h6
                simp only [compRecord, List.getD_cons_zero, List.getD_cons_succ] at h1 h2 h4 h6
                cases ge; simp only at h1 h2 h4 h6
                have hc1 : u = _ := hcond_1.symm.trans h1
                have hc2 : v = _ := hcond_2.symm.trans h2
                have hc4 : e = _ := hcond_3.symm.trans h4
                have hc6 : alpha = _ := hcond_4.symm.trans h6
                rw [hc1, hc2, hc4, hc6]
          · sep_step; sep_apply uCompDS_intro hI hW; sep_step
            refine ⟨fun h => by omega, fun hm => ?_⟩
            rw [hm] at h6; simp [compRecord] at h6; omega
        · sep_step; sep_apply uCompDS_intro hI hW; sep_step
          refine ⟨fun h => by omega, fun hm => ?_⟩
          rw [hm] at h4; simp [compRecord] at h4; omega
      · sep_step; sep_apply uCompDS_intro hI hW; sep_step
        refine ⟨fun h => by omega, fun hm => ?_⟩
        rw [hm] at h2; simp [compRecord] at h2; omega
    · sep_step; sep_apply uCompDS_intro hI hW; sep_step
      refine ⟨fun h => by omega, fun hm => ?_⟩
      rw [hm] at h1; simp [compRecord] at h1; omega
  · sep_step; sep_apply uCompDS_intro hI hW; sep_step
    refine ⟨fun h => by omega, fun hm => ?_⟩
    rw [hm] at h0; simp [compRecord] at h0; omega

/-- Return `1` iff slot `id` stores the exact u-fan `⟨u, v, w, e1, e2, alpha, beta⟩`, else `0`. -/
wram_def uSlotMatchFan (uH, id, u, v, wv, e1, e2, alpha, beta) {
  compRec := mem[uH + 2]
  base := compRec + 8 * id
  w0 := mem[base]
  if w0 == 2 {
    w1 := mem[base + 1]
    if w1 == u {
      w2 := mem[base + 2]
      if w2 == v {
        w3 := mem[base + 3]
        if w3 == wv {
          w4 := mem[base + 4]
          if w4 == e1 {
            w5 := mem[base + 5]
            if w5 == e2 {
              w6 := mem[base + 6]
              if w6 == alpha {
                w7 := mem[base + 7]
                if w7 == beta {
                  return 1
                }
              }
            }
          }
        }
      }
    }
  }
  return 0
}

/-- Specification of `uSlotMatchFan`: returns `1` iff
`idMap id = some (.fan ⟨u, v, wv, e1, e2, alpha, beta⟩)` and `0` otherwise. -/
def uSlotMatchFanSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args =>
    ⨆ (uH : ℕ) (id : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ),
    ⌜args = [uH, id, u, v, wv, e1, e2, alpha, beta] ∧ id < cCfg.m⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r =>
    ⨆ (uH : ℕ) (id : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ) (alpha : ℕ) (beta : ℕ),
    ⌜args = [uH, id, u, v, wv, e1, e2, alpha, beta] ∧
      (r = 1 ↔ idMap id = some (.fan ⟨u, v, wv, e1, e2, alpha, beta⟩)) ∧ (r = 0 ∨ r = 1)⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uSlotMatchFan_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some uSlotMatchFan) :
    MeetsPriv w p f ((uSlotMatchFanSpec w).withCost fun _ _ => 130) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩ with hid
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hlen := hI.compRecL_len
  have hrec := fun j (hj : j < 8) => hI.compRecL_eq id hid j hj
  have hget : ∀ j (hj : j < 8), compRecL[8 * id + j]'(by omega) = (compRecord (idMap id)).getD j 0 := by
    intro j hj
    have := hrec j hj
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step; subst hbase
  sep_step; subst hw0
  have h0 : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
    simpa using hget 0 (by omega)
  sep_step
  · sep_step; sep_step; subst hw1
    have h1 := hget 1 (by omega)
    sep_step
    · sep_step; sep_step; subst hw2
      have h2 := hget 2 (by omega)
      sep_step
      · sep_step; sep_step; subst hw3
        have h3 := hget 3 (by omega)
        sep_step
        · sep_step; sep_step; subst hw4
          have h4 := hget 4 (by omega)
          sep_step
          · sep_step; sep_step; subst hw5
            have h5 := hget 5 (by omega)
            sep_step
            · sep_step; sep_step; subst hw6
              have h6 := hget 6 (by omega)
              sep_step
              · sep_step; sep_step; subst hw7
                have h7 := hget 7 (by omega)
                sep_step
                · sep_apply uCompDS_intro hI hW; sep_step
                  refine ⟨fun _ => ?_, fun _ => rfl⟩
                  cases hm : idMap id with
                  | none => rw [hm] at h0; simp [compRecord] at h0; omega
                  | some g =>
                    cases g with
                    | edge _ => rw [hm] at h0; simp [compRecord] at h0; omega
                    | fan gf =>
                      rw [hm] at h1 h2 h3 h4 h5 h6 h7
                      simp only [compRecord, List.getD_cons_zero, List.getD_cons_succ] at h1 h2 h3 h4 h5 h6 h7
                      cases gf; simp only at h1 h2 h3 h4 h5 h6 h7
                      have hc1 : u = _ := hcond_1.symm.trans h1
                      have hc2 : v = _ := hcond_2.symm.trans h2
                      have hc3 : wv = _ := hcond_3.symm.trans h3
                      have hc4 : e1 = _ := hcond_4.symm.trans h4
                      have hc5 : e2 = _ := hcond_5.symm.trans h5
                      have hc6 : alpha = _ := hcond_6.symm.trans h6
                      have hc7 : beta = _ := hcond_7.symm.trans h7
                      rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
                · sep_step; sep_apply uCompDS_intro hI hW; sep_step
                  refine ⟨fun h => by omega, fun hm => ?_⟩
                  rw [hm] at h7; simp [compRecord] at h7; omega
              · sep_step; sep_apply uCompDS_intro hI hW; sep_step
                refine ⟨fun h => by omega, fun hm => ?_⟩
                rw [hm] at h6; simp [compRecord] at h6; omega
            · sep_step; sep_apply uCompDS_intro hI hW; sep_step
              refine ⟨fun h => by omega, fun hm => ?_⟩
              rw [hm] at h5; simp [compRecord] at h5; omega
          · sep_step; sep_apply uCompDS_intro hI hW; sep_step
            refine ⟨fun h => by omega, fun hm => ?_⟩
            rw [hm] at h4; simp [compRecord] at h4; omega
        · sep_step; sep_apply uCompDS_intro hI hW; sep_step
          refine ⟨fun h => by omega, fun hm => ?_⟩
          rw [hm] at h3; simp [compRecord] at h3; omega
      · sep_step; sep_apply uCompDS_intro hI hW; sep_step
        refine ⟨fun h => by omega, fun hm => ?_⟩
        rw [hm] at h2; simp [compRecord] at h2; omega
    · sep_step; sep_apply uCompDS_intro hI hW; sep_step
      refine ⟨fun h => by omega, fun hm => ?_⟩
      rw [hm] at h1; simp [compRecord] at h1; omega
  · sep_step; sep_apply uCompDS_intro hI hW; sep_step
    refine ⟨fun h => by omega, fun hm => ?_⟩
    rw [hm] at h0; simp [compRecord] at h0; omega

/-! ### Pure cardinality and `UCompInv` insertion lemmas -/

/-- If `e ∈ G.edges` is not contained in any component of a structurally separable collection `U`,
then `U.card < G.edges.card`. -/
theorem card_lt_of_unowned_edge {G : EdgeGraph ℕ ℕ} {κ e : ℕ} {U : Finset (UComponent ℕ ℕ)}
    (hS : IsStructurallySeparable G κ U) (he : e ∈ G.edges) (hunowned : ∀ g ∈ U, e ∉ g.edges) :
    U.card < G.edges.card := by
  have hsub : U.biUnion (fun g => g.edges) ⊆ G.edges.erase e := by
    intro e' he'
    rw [Finset.mem_biUnion] at he'
    obtain ⟨g, hgU, hge'⟩ := he'
    refine Finset.mem_erase.mpr ⟨fun h => hunowned g hgU (h ▸ hge'), ?_⟩
    exact (IsStructurallyValid.edges_subset (hS.1 g hgU)) hge'
  have hdisj : Set.PairwiseDisjoint (U : Set (UComponent ℕ ℕ)) (fun g => g.edges) :=
    fun g₁ hg₁ g₂ hg₂ hne => hS.2.1 g₁ hg₁ g₂ hg₂ hne
  have hsum : U.card ≤ (U.biUnion (fun g => g.edges)).card := by
    rw [Finset.card_biUnion hdisj]
    calc U.card = ∑ _g ∈ U, 1 := by simp
      _ ≤ ∑ g ∈ U, g.edges.card := Finset.sum_le_sum fun g _ =>
        Finset.one_le_card.mpr (by cases g <;> simp [UComponent.edges, UFan.edges, UEdge.edges])
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem he] at hcard_le
  have hpos : 0 < G.edges.card := Finset.card_pos.mpr ⟨e, he⟩
  omega

/-- Pure `UCompInv` preservation when inserting a new u-edge `ge` into slot `id` (either popped
from `freeL` or allocated at `freshId`). -/
theorem UCompInv.insert_edge {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop id freshId' freeTop' : ℕ} {compRecL freeL ownerL compRecL' freeL' ownerL' : List ℕ}
    {ge : UEdge ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    (hvalid : IsStructurallyValid G cCfg.κ (.edge ge))
    (hunowned : ∀ g ∈ U, ge.edge ∉ g.edges)
    (hpsi_none : ds (keyPsi ge.center ge.color) = none)
    (hid_lt_fresh' : id < freshId') (hfresh'_le : freshId' ≤ cCfg.m)
    (hfreeTop'_le : freeTop' ≤ freshId')
    (hid_none : idMap id = none)
    (hid_ge' : ∀ j ≥ freshId', j ≠ id → idMap j = none)
    (hU_lt' : ∀ g ∈ U, ∃ j < freshId', j ≠ id ∧ idMap j = some g)
    (hfreeL'_len : freeL'.length = cCfg.m)
    (hfree'_nodup : (freeL'.take freeTop').Nodup)
    (hfree'_mem : ∀ j, j ∈ freeL'.take freeTop' ↔
      j < freshId' ∧ Function.update idMap id (some (.edge ge)) j = none)
    (hfree'_zero : ∀ k, freeTop' ≤ k → k < cCfg.m → freeL'.getD k 0 = 0)
    (hcompRecL'_len : compRecL'.length = 8 * cCfg.m)
    (hcompRecL'_eq : ∀ j < cCfg.m, ∀ k < 8,
      compRecL'.getD (8 * j + k) 0 =
        (compRecord (Function.update idMap id (some (.edge ge)) j)).getD k 0)
    (hownerL'_len : ownerL'.length = cCfg.m)
    (hownerL'_eq : ∀ e' < cCfg.m,
      ownerL'.getD e' 0 = if e' = ge.edge then id + 1 else ownerL.getD e' 0) :
    UCompInv cCfg uCfg G (insert (.edge ge) U)
      (Function.update idMap id (some (.edge ge)))
      (Function.update ds (keyPsi ge.center ge.color) (some id))
      freshId' freeTop' compRecL' freeL' ownerL' := by
  have hnot_mem : UComponent.edge ge ∉ U := fun h =>
    hunowned (.edge ge) h (by simp [UComponent.edges, UEdge.edges])
  have hna : ge.color ∉ assignedColors U ge.center :=
    (hI.psi_none_iff_not_assigned ge.center ge.color).mp hpsi_none
  have hsep' : IsStructurallySeparable G cCfg.κ (insert (.edge ge) U) := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hgU
      · exact hvalid
      · exact hI.struct_sep.1 g hgU
    · intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | h2
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]; intro e' he'
        simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
        subst he'; exact hunowned g₂ h2
      · rw [Finset.disjoint_right]; intro e' he'
        simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
        subst he'; exact hunowned g₁ h1
      · exact hI.struct_sep.2.1 g₁ h1 g₂ h2 hne
    · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | h2
      · rfl
      · exfalso
        simp only [UComponent.colorAt, UEdge.colorAt] at hc₁
        split_ifs at hc₁ with hxu
        subst hxu; rcases Option.some.inj hc₁ with rfl
        exact hna (mem_assignedColors.mpr ⟨g₂, h2, hc₂⟩)
      · exfalso
        simp only [UComponent.colorAt, UEdge.colorAt] at hc₂
        split_ifs at hc₂ with hxu
        subst hxu; rcases Option.some.inj hc₂ with rfl
        exact hna (mem_assignedColors.mpr ⟨g₁, h1, hc₁⟩)
      · exact hI.struct_sep.2.2 x g₁ h1 g₂ h2 c hc₁ hc₂
  have hpres_e : DictPreservesNonPsi ds (Function.update ds (keyPsi ge.center ge.color) (some id)) :=
    DictPreservesNonPsi.update_keyPsi ds ge.center ge.color (some id)
  refine ⟨hI.m_eq, hI.κ_eq, hI.dict_eq, hI.dictK_eq, hI.edges_eq, hI.ends_lt, hsep',
    hfresh'_le, hfreeTop'_le, ?_, ?_, ?_, ?_,
    hfreeL'_len, hfree'_nodup, hfree'_mem, hfree'_zero,
    hcompRecL'_len, hcompRecL'_eq, hownerL'_len, ?_, ?_, ?_,
    hpres_e.eq_dictHandle.trans hI.dictOpen,
    hpres_e.eq_dictCap.trans hI.dictCap,
    hI.dictCap_ge,
    hpres_e.preserves_tag2_empty hI.tag2_empty,
    hpres_e.preserves_dictColorsFit hI.dictColorsFit,
    hpres_e.preserves_dictKeysFit hI.dictKeysFit⟩
  · intro j hj
    have hne : j ≠ id := by omega
    rw [Function.update_of_ne hne]; exact hid_ge' j hj hne
  · intro j g hj
    by_cases hji : j = id
    · subst hji; rw [Function.update_self] at hj; rcases Option.some.inj hj with rfl
      exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hji] at hj
      exact Finset.mem_insert_of_mem (hI.id_mem_U j g hj)
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgU
    · exact ⟨id, hid_lt_fresh', by simp⟩
    · obtain ⟨j, hj_lt, hj_ne, hj_eq⟩ := hU_lt' g hgU
      exact ⟨j, hj_lt, by rw [Function.update_of_ne hj_ne]; exact hj_eq⟩
  · intro j₁ j₂ g h₁ h₂
    by_cases h1 : j₁ = id <;> by_cases h2 : j₂ = id
    · exact h1.trans h2.symm
    · subst h1; rw [Function.update_self] at h₁; rw [Function.update_of_ne h2] at h₂
      rcases Option.some.inj h₁ with rfl
      exact absurd (hI.id_mem_U j₂ _ h₂) hnot_mem
    · subst h2; rw [Function.update_self] at h₂; rw [Function.update_of_ne h1] at h₁
      rcases Option.some.inj h₂ with rfl
      exact absurd (hI.id_mem_U j₁ _ h₁) hnot_mem
    · rw [Function.update_of_ne h1] at h₁; rw [Function.update_of_ne h2] at h₂
      exact hI.id_inj j₁ j₂ g h₁ h₂
  · intro e' he' j
    rw [hownerL'_eq e' he']
    by_cases heq : e' = ge.edge
    · subst heq; simp only [↓reduceIte, Nat.add_right_cancel_iff]
      constructor
      · rintro rfl; exact ⟨.edge ge, by simp, by simp [UComponent.edges, UEdge.edges]⟩
      · rintro ⟨g, hg, hge'⟩
        by_cases hji : j = id
        · exact hji.symm
        · rw [Function.update_of_ne hji] at hg
          exact absurd hge' (hunowned g (hI.id_mem_U j g hg))
    · simp only [heq, ↓reduceIte, hI.ownerL_pos e' he' j]
      constructor
      · rintro ⟨g, hg, hge'⟩
        have hji : j ≠ id := fun h => by subst h; rw [hid_none] at hg; cases hg
        exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hge'⟩
      · rintro ⟨g, hg, hge'⟩
        by_cases hji : j = id
        · subst hji; rw [Function.update_self] at hg; rcases Option.some.inj hg with rfl
          simp [UComponent.edges, UEdge.edges] at hge'; exact absurd hge' heq
        · rw [Function.update_of_ne hji] at hg; exact ⟨g, hg, hge'⟩
  · intro e' he'
    rw [hownerL'_eq e' he']
    by_cases heq : e' = ge.edge
    · subst heq; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
        not_forall, Classical.not_not]
      exact ⟨id, .edge ge, by simp, by simp [UComponent.edges, UEdge.edges]⟩
    · simp only [heq, ↓reduceIte, hI.ownerL_zero e' he']
      constructor
      · intro h0 j g hg
        by_cases hji : j = id
        · subst hji; rw [Function.update_self] at hg; rcases Option.some.inj hg with rfl
          simp [UComponent.edges, UEdge.edges, heq]
        · rw [Function.update_of_ne hji] at hg; exact h0 j g hg
      · intro h0 j g hg
        have hji : j ≠ id := fun h => by subst h; rw [hid_none] at hg; cases hg
        exact h0 j g (by rw [Function.update_of_ne hji]; exact hg)
  · intro x c
    by_cases hkey : keyPsi x c = keyPsi ge.center ge.color
    · have hxc : x = ge.center ∧ c = ge.color := keyPsi_inj hkey
      rcases hxc with ⟨rfl, rfl⟩
      rw [Function.update_self]
      constructor
      · intro j hj; rcases Option.some.inj hj with rfl
        exact ⟨.edge ge, by simp, by simp [UComponent.colorAt, UEdge.colorAt]⟩
      · intro h; cases h
    · rw [Function.update_of_ne hkey]
      constructor
      · intro j hj
        obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
        have hji : j ≠ id := fun h => by subst h; rw [hid_none] at hg; cases hg
        exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hgc⟩
      · intro hnone j g hg
        by_cases hji : j = id
        · subst hji; rw [Function.update_self] at hg; rcases Option.some.inj hg with rfl
          intro hgc; simp only [UComponent.colorAt, UEdge.colorAt] at hgc
          split_ifs at hgc with hxu
          subst hxu; rcases Option.some.inj hgc with rfl; exact hkey rfl
        · rw [Function.update_of_ne hji] at hg
          exact (hI.psiDict x c).2 hnone j g hg

/-- Pure `UCompInv` preservation when inserting a new u-fan `gf` into slot `id`. -/
theorem UCompInv.insert_fan {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop id freshId' freeTop' : ℕ} {compRecL freeL ownerL compRecL' freeL' ownerL' : List ℕ}
    {gf : UFan ℕ ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    (hvalid : IsStructurallyValid G cCfg.κ (.fan gf))
    (hunowned1 : ∀ g ∈ U, gf.edge₁ ∉ g.edges) (hunowned2 : ∀ g ∈ U, gf.edge₂ ∉ g.edges)
    (hpsi_u : ds (keyPsi gf.center gf.alpha) = none)
    (hpsi_v : ds (keyPsi gf.leaf₁ gf.beta) = none)
    (hpsi_w : ds (keyPsi gf.leaf₂ gf.beta) = none)
    (hid_lt_fresh' : id < freshId') (hfresh'_le : freshId' ≤ cCfg.m)
    (hfreeTop'_le : freeTop' ≤ freshId')
    (hid_none : idMap id = none)
    (hid_ge' : ∀ j ≥ freshId', j ≠ id → idMap j = none)
    (hU_lt' : ∀ g ∈ U, ∃ j < freshId', j ≠ id ∧ idMap j = some g)
    (hfreeL'_len : freeL'.length = cCfg.m)
    (hfree'_nodup : (freeL'.take freeTop').Nodup)
    (hfree'_mem : ∀ j, j ∈ freeL'.take freeTop' ↔
      j < freshId' ∧ Function.update idMap id (some (.fan gf)) j = none)
    (hfree'_zero : ∀ k, freeTop' ≤ k → k < cCfg.m → freeL'.getD k 0 = 0)
    (hcompRecL'_len : compRecL'.length = 8 * cCfg.m)
    (hcompRecL'_eq : ∀ j < cCfg.m, ∀ k < 8,
      compRecL'.getD (8 * j + k) 0 =
        (compRecord (Function.update idMap id (some (.fan gf)) j)).getD k 0)
    (hownerL'_len : ownerL'.length = cCfg.m)
    (hownerL'_eq : ∀ e' < cCfg.m,
      ownerL'.getD e' 0 = if e' = gf.edge₁ ∨ e' = gf.edge₂ then id + 1 else ownerL.getD e' 0) :
    let ds' := Function.update
      (Function.update
        (Function.update ds (keyPsi gf.center gf.alpha) (some id))
        (keyPsi gf.leaf₁ gf.beta) (some id))
      (keyPsi gf.leaf₂ gf.beta) (some id)
    UCompInv cCfg uCfg G (insert (.fan gf) U)
      (Function.update idMap id (some (.fan gf))) ds'
      freshId' freeTop' compRecL' freeL' ownerL' := by
  intro ds'
  have huv : gf.center ≠ gf.leaf₁ := hvalid.1
  have huw : gf.center ≠ gf.leaf₂ := hvalid.2.1
  have hvw : gf.leaf₁ ≠ gf.leaf₂ := hvalid.2.2.1
  have hnot_mem : UComponent.fan gf ∉ U := fun h =>
    hunowned1 (.fan gf) h (by simp [UComponent.edges, UFan.edges])
  have hna_u : gf.alpha ∉ assignedColors U gf.center :=
    (hI.psi_none_iff_not_assigned gf.center gf.alpha).mp hpsi_u
  have hna_v : gf.beta ∉ assignedColors U gf.leaf₁ :=
    (hI.psi_none_iff_not_assigned gf.leaf₁ gf.beta).mp hpsi_v
  have hna_w : gf.beta ∉ assignedColors U gf.leaf₂ :=
    (hI.psi_none_iff_not_assigned gf.leaf₂ gf.beta).mp hpsi_w
  have hsep' : IsStructurallySeparable G cCfg.κ (insert (.fan gf) U) := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hgU
      · exact hvalid
      · exact hI.struct_sep.1 g hgU
    · intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | h2
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]; intro e' he'
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl
        · exact hunowned1 g₂ h2
        · exact hunowned2 g₂ h2
      · rw [Finset.disjoint_right]; intro e' he'
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl
        · exact hunowned1 g₁ h1
        · exact hunowned2 g₁ h1
      · exact hI.struct_sep.2.1 g₁ h1 g₂ h2 hne
    · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | h2
      · rfl
      · exfalso
        simp only [UComponent.colorAt, UFan.colorAt] at hc₁
        split_ifs at hc₁ with hxu hxv
        · subst hxu; rcases Option.some.inj hc₁ with rfl
          exact hna_u (mem_assignedColors.mpr ⟨g₂, h2, hc₂⟩)
        · rcases hxv with rfl | rfl <;> (rcases Option.some.inj hc₁ with rfl)
          · exact hna_v (mem_assignedColors.mpr ⟨g₂, h2, hc₂⟩)
          · exact hna_w (mem_assignedColors.mpr ⟨g₂, h2, hc₂⟩)
      · exfalso
        simp only [UComponent.colorAt, UFan.colorAt] at hc₂
        split_ifs at hc₂ with hxu hxv
        · subst hxu; rcases Option.some.inj hc₂ with rfl
          exact hna_u (mem_assignedColors.mpr ⟨g₁, h1, hc₁⟩)
        · rcases hxv with rfl | rfl <;> (rcases Option.some.inj hc₂ with rfl)
          · exact hna_v (mem_assignedColors.mpr ⟨g₁, h1, hc₁⟩)
          · exact hna_w (mem_assignedColors.mpr ⟨g₁, h1, hc₁⟩)
      · exact hI.struct_sep.2.2 x g₁ h1 g₂ h2 c hc₁ hc₂
  have hpres_f : DictPreservesNonPsi ds ds' :=
    ((DictPreservesNonPsi.update_keyPsi ds gf.center gf.alpha (some id)).trans
      (DictPreservesNonPsi.update_keyPsi _ gf.leaf₁ gf.beta (some id))).trans
      (DictPreservesNonPsi.update_keyPsi _ gf.leaf₂ gf.beta (some id))
  refine ⟨hI.m_eq, hI.κ_eq, hI.dict_eq, hI.dictK_eq, hI.edges_eq, hI.ends_lt, hsep',
    hfresh'_le, hfreeTop'_le, ?_, ?_, ?_, ?_,
    hfreeL'_len, hfree'_nodup, hfree'_mem, hfree'_zero,
    hcompRecL'_len, hcompRecL'_eq, hownerL'_len, ?_, ?_, ?_,
    hpres_f.eq_dictHandle.trans hI.dictOpen,
    hpres_f.eq_dictCap.trans hI.dictCap,
    hI.dictCap_ge,
    hpres_f.preserves_tag2_empty hI.tag2_empty,
    hpres_f.preserves_dictColorsFit hI.dictColorsFit,
    hpres_f.preserves_dictKeysFit hI.dictKeysFit⟩
  · intro j hj
    have hne : j ≠ id := by omega
    rw [Function.update_of_ne hne]; exact hid_ge' j hj hne
  · intro j g hj
    by_cases hji : j = id
    · subst hji; rw [Function.update_self] at hj; rcases Option.some.inj hj with rfl
      exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hji] at hj
      exact Finset.mem_insert_of_mem (hI.id_mem_U j g hj)
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgU
    · exact ⟨id, hid_lt_fresh', by simp⟩
    · obtain ⟨j, hj_lt, hj_ne, hj_eq⟩ := hU_lt' g hgU
      exact ⟨j, hj_lt, by rw [Function.update_of_ne hj_ne]; exact hj_eq⟩
  · intro j₁ j₂ g h₁ h₂
    by_cases h1 : j₁ = id <;> by_cases h2 : j₂ = id
    · exact h1.trans h2.symm
    · subst h1; rw [Function.update_self] at h₁; rw [Function.update_of_ne h2] at h₂
      rcases Option.some.inj h₁ with rfl
      exact absurd (hI.id_mem_U j₂ _ h₂) hnot_mem
    · subst h2; rw [Function.update_self] at h₂; rw [Function.update_of_ne h1] at h₁
      rcases Option.some.inj h₂ with rfl
      exact absurd (hI.id_mem_U j₁ _ h₁) hnot_mem
    · rw [Function.update_of_ne h1] at h₁; rw [Function.update_of_ne h2] at h₂
      exact hI.id_inj j₁ j₂ g h₁ h₂
  · intro e' he' j
    rw [hownerL'_eq e' he']
    by_cases heq : e' = gf.edge₁ ∨ e' = gf.edge₂
    · simp only [heq, ↓reduceIte, Nat.add_right_cancel_iff]
      constructor
      · rintro rfl
        refine ⟨.fan gf, by simp, ?_⟩
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton]
        exact heq
      · rintro ⟨g, hg, hge'⟩
        by_cases hji : j = id
        · exact hji.symm
        · rw [Function.update_of_ne hji] at hg
          rcases heq with rfl | rfl
          · exact absurd hge' (hunowned1 g (hI.id_mem_U j g hg))
          · exact absurd hge' (hunowned2 g (hI.id_mem_U j g hg))
    · simp only [heq, ↓reduceIte, hI.ownerL_pos e' he' j]
      constructor
      · rintro ⟨g, hg, hge'⟩
        have hji : j ≠ id := fun h => by subst h; rw [hid_none] at hg; cases hg
        exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hge'⟩
      · rintro ⟨g, hg, hge'⟩
        by_cases hji : j = id
        · subst hji; rw [Function.update_self] at hg; rcases Option.some.inj hg with rfl
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at hge'
          exact absurd hge' heq
        · rw [Function.update_of_ne hji] at hg; exact ⟨g, hg, hge'⟩
  · intro e' he'
    rw [hownerL'_eq e' he']
    by_cases heq : e' = gf.edge₁ ∨ e' = gf.edge₂
    · simp only [heq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
        not_forall, Classical.not_not]
      exact ⟨id, .fan gf, by simp, by simp [UComponent.edges, UFan.edges, heq]⟩
    · simp only [heq, ↓reduceIte, hI.ownerL_zero e' he']
      constructor
      · intro h0 j g hg
        by_cases hji : j = id
        · subst hji; rw [Function.update_self] at hg; rcases Option.some.inj hg with rfl
          simp [UComponent.edges, UFan.edges, heq]
        · rw [Function.update_of_ne hji] at hg; exact h0 j g hg
      · intro h0 j g hg
        have hji : j ≠ id := fun h => by subst h; rw [hid_none] at hg; cases hg
        exact h0 j g (by rw [Function.update_of_ne hji]; exact hg)
  · intro x c
    dsimp only [ds']
    by_cases hkw : keyPsi x c = keyPsi gf.leaf₂ gf.beta
    · rcases keyPsi_inj hkw with ⟨rfl, rfl⟩
      rw [Function.update_self]
      refine ⟨fun j hj => ?_, fun h => by cases h⟩
      rcases Option.some.inj hj with rfl
      exact ⟨.fan gf, by simp, by simp [UComponent.colorAt, UFan.colorAt, huw.symm, hvw.symm]⟩
    · rw [Function.update_of_ne hkw]
      by_cases hkv : keyPsi x c = keyPsi gf.leaf₁ gf.beta
      · rcases keyPsi_inj hkv with ⟨rfl, rfl⟩
        rw [Function.update_self]
        refine ⟨fun j hj => ?_, fun h => by cases h⟩
        rcases Option.some.inj hj with rfl
        exact ⟨.fan gf, by simp, by simp [UComponent.colorAt, UFan.colorAt, huv.symm]⟩
      · rw [Function.update_of_ne hkv]
        by_cases hku : keyPsi x c = keyPsi gf.center gf.alpha
        · rcases keyPsi_inj hku with ⟨rfl, rfl⟩
          rw [Function.update_self]
          refine ⟨fun j hj => ?_, fun h => by cases h⟩
          rcases Option.some.inj hj with rfl
          exact ⟨.fan gf, by simp, by simp [UComponent.colorAt, UFan.colorAt]⟩
        · rw [Function.update_of_ne hku]
          constructor
          · intro j hj
            obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
            have hji : j ≠ id := fun h => by subst h; rw [hid_none] at hg; cases hg
            exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, hgc⟩
          · intro hnone j g hg
            by_cases hji : j = id
            · subst hji; rw [Function.update_self] at hg; rcases Option.some.inj hg with rfl
              intro hgc; simp only [UComponent.colorAt, UFan.colorAt] at hgc
              split_ifs at hgc with hxu hxv
              · subst hxu; rcases Option.some.inj hgc with rfl; exact hku rfl
              · rcases hxv with rfl | rfl <;> (rcases Option.some.inj hgc with rfl)
                · exact hkv rfl
                · exact hkw rfl
            · rw [Function.update_of_ne hji] at hg
              exact (hI.psiDict x c).2 hnone j g hg

end Vizing.DS9
