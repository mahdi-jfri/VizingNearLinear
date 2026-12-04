module

public import Vizing.Sec8Prog.ModelBridge
public import Vizing.DS.IdxSetBasic
public import Vizing.DS9.UCompOps
public import WordRAM.Syntax

/-!
# Primed-set (`phiDS`), active-fan lookup (`uFanGet`), and array-zeroing procedures

All procedures in this file depend only on `Vizing/DS/IdxSetBasic.lean` and
`Vizing/DS9/UCompDef.lean`, and are proved under `MeetsPriv` (uniformly over every private region
`isPriv`, transferring directly into `rdictOracle`):

* `uFanGet (fIdxGet) (uH, r)`: reads the `r`-th active u-fan ID from `activeFans` inside `uCompDS`
  in `O(1)` time (both `Finset` and ordered-list forms for uniform sampling).
* `phiSize (fIdxSize) (phiH)`: returns `|Φ|` in `O(1)` time.
* `phiGetFirst (fIdxGet) (phiH)`: returns an active u-fan ID in `Φ` (at index `0`) in `O(1)` time.
* `phiInsert (fIdxIns) (phiH, inPhi, id, u, v, w)`: inserts a vertex-disjoint u-fan into `phiDS`
  in `O(1)` time.
* `phiRemove (fIdxDel) (phiH, inPhi, id, u, v, w)`: removes a u-fan from `phiDS` in `O(1)` time.
* `phiCheckTouched (inPhi, u, v, w, yu, yv, yw)`: tests `Disjoint {u, v, w, yu, yv, yw} (ufanVertices Φ)`
  in `O(1)` time (Line 53 of Algorithm 7).
* `phiLookupVert (inPhi, z)`: returns `inPhi[z]` (`0` or `id + 1` for the unique u-fan in `Φ`
  containing `z`) in `O(1)` time (merge-blocking check of Algorithm 8).
* `zeroArray (a, len)`: zeroes `a[0..len-1]` back to `Assn.free a len` in `O(len + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.Sec8Prog

open Vizing.DS9 Vizing.EdgeGraph

/-! ### `uFanGet`: `r`-th active u-fan ID from `uCompDS` -/

/-- Return the `r`-th live u-fan ID stored in `activeFans` of `UCompDS` in `O(1)` time. -/
wram_def uFanGet (fIdxGet : ℕ) (uH, r) {
  af := mem[uH + 5]
  id := fIdxGet(af, r)
  return id
}

/-- Specification of `uFanGet` (`Finset` view): returns an active u-fan ID in `fanIdSet`. -/
def uFanGetSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args => ⨆ (uH : ℕ) (r : ℕ),
    ⌜args = [uH, r] ∧ r < (fanIdSet uCfg.m idMap).card⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args id => ⨆ (uH : ℕ) (r : ℕ),
    ⌜args = [uH, r] ∧ id ∈ fanIdSet uCfg.m idMap ∧ id < uCfg.m ∧
      ∃ f, idMap id = some (.fan f) ∧ .fan f ∈ U⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uFanGet_meetsPriv {w : ℕ} {p : Program} {f fIdxGet : ℕ}
    (hp : p.procs[f]? = some (uFanGet fIdxGet))
    (hIdxGet : MeetsPriv w p fIdxGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsPriv w p f ((uFanGetSpec w).withCost fun _ _ => 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxGet' := hIdxGet isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩ with hr
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  sep_step; dsimp [UCompCfg.header] at haf; subst haf
  sep_step from (uCfg.m, fanIdSet uCfg.m idMap) with hid_mem
  obtain ⟨hid_lt, fan, hfan⟩ := mem_fanIdSet.mp hid_mem
  have hfanU : UComponent.fan fan ∈ U := hI.id_mem_U id (.fan fan) hfan
  sep_apply uCompDS_intro hI hW
  sep_run
  exact ⟨fan, hfan, hfanU⟩

/-- Ordered-list view of `uCompDS` for uniform sampling: fixes the internal list `l` of
`activeFans` so `uFanGet(uH, r)` returns `l.getD r 0` for every `r < l.length`. -/
def uCompDSList (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) (l : List ℕ) : Assn :=
  ⨆ (freshId : ℕ) (freeTop : ℕ) (compRecL : List ℕ) (freeL : List ℕ) (ownerL : List ℕ),
    ⌜UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
     UCompWordOk w cCfg uCfg ∧ l.toFinset = fanIdSet uCfg.m idMap ∧ l.Nodup⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.compRec compRecL *
    Assn.list uCfg.freeId freeL *
    Assn.list uCfg.edgeOwner ownerL *
    idxSetList uCfg.activeFans uCfg.m l *
    dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap) *
    vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U)

theorem uCompDS_to_list (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) :
    uCompDS w uH cCfg uCfg G χ U idMap ds ≤
      ⨆ (l : List ℕ), uCompDSList w uH cCfg uCfg G χ U idMap ds l := by
  intro h c H
  rw [uCompDS_eq] at H
  obtain ⟨freshId, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨freeTop, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  obtain ⟨compRecL, H3⟩ := (Assn.iSup_apply _ _ _).mp H2
  obtain ⟨freeL, H4⟩ := (Assn.iSup_apply _ _ _).mp H3
  obtain ⟨ownerL, H5⟩ := (Assn.iSup_apply _ _ _).mp H4
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H6, Hcbar⟩ := H5
  obtain ⟨h3, h4, c3, c4, hd34, rfl, rfl, H7, Hdll⟩ := H6
  obtain ⟨h5, h6, c5, c6, hd56, rfl, rfl, H8, Hidx⟩ := H7
  obtain ⟨l, Hl⟩ := (Assn.iSup_apply _ _ _).mp Hidx
  obtain ⟨hl_fin, Hlist⟩ := Assn.pure_mul_apply.mp Hl
  have hnd : l.Nodup := by
    obtain ⟨elems, He⟩ := (Assn.iSup_apply _ _ _).mp Hlist
    obtain ⟨pos, Hp⟩ := (Assn.iSup_apply _ _ _).mp He
    obtain ⟨_, _, _, _, _, _, _, Hpa, _⟩ := Hp
    obtain ⟨_, _, _, _, _, _, _, Hpc, _⟩ := Hpa
    obtain ⟨_, _, _, _, _, _, _, Hpe, _⟩ := Hpc
    exact (Assn.pure_mul_apply.mp Hpe).1.nodup
  obtain ⟨h7, h8, c7, c8, hd78, rfl, rfl, H9, Hown⟩ := H8
  obtain ⟨h9, h10, c9, c10, hd910, rfl, rfl, H10, Hfree⟩ := H9
  obtain ⟨h11, h12, c11, c12, hd1112, rfl, rfl, H11, Hcomp⟩ := H10
  obtain ⟨⟨hI, hW⟩, Hhdr⟩ := Assn.pure_mul_apply.mp H11
  refine (Assn.iSup_apply _ _ _).mpr ⟨l, ?_⟩
  refine (Assn.iSup_apply _ _ _).mpr ⟨freshId, (Assn.iSup_apply _ _ _).mpr ⟨freeTop,
    (Assn.iSup_apply _ _ _).mpr ⟨compRecL, (Assn.iSup_apply _ _ _).mpr ⟨freeL,
    (Assn.iSup_apply _ _ _).mpr ⟨ownerL, ?_⟩⟩⟩⟩⟩
  refine ⟨_, h2, _, c2, hd12, rfl, rfl,
    ⟨_, h4, _, c4, hd34, rfl, rfl,
      ⟨_, h6, _, c6, hd56, rfl, rfl,
        ⟨_, h8, _, c8, hd78, rfl, rfl,
          ⟨_, h10, _, c10, hd910, rfl, rfl,
            ⟨_, h12, _, c12, hd1112, rfl, rfl,
              Assn.pure_mul_apply.mpr ⟨⟨hI, hW, hl_fin, hnd⟩, Hhdr⟩, Hcomp⟩,
            Hfree⟩,
          Hown⟩,
        Hlist⟩,
      Hdll⟩,
    Hcbar⟩

theorem uCompDSList_to_uCompDS (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) (l : List ℕ) :
    uCompDSList w uH cCfg uCfg G χ U idMap ds l ≤
      uCompDS w uH cCfg uCfg G χ U idMap ds := by
  intro h c H
  obtain ⟨freshId, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨freeTop, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  obtain ⟨compRecL, H3⟩ := (Assn.iSup_apply _ _ _).mp H2
  obtain ⟨freeL, H4⟩ := (Assn.iSup_apply _ _ _).mp H3
  obtain ⟨ownerL, H5⟩ := (Assn.iSup_apply _ _ _).mp H4
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H6, Hcbar⟩ := H5
  obtain ⟨h3, h4, c3, c4, hd34, rfl, rfl, H7, Hdll⟩ := H6
  obtain ⟨h5, h6, c5, c6, hd56, rfl, rfl, H8, Hlist⟩ := H7
  obtain ⟨h7, h8, c7, c8, hd78, rfl, rfl, H9, Hown⟩ := H8
  obtain ⟨h9, h10, c9, c10, hd910, rfl, rfl, H10, Hfree⟩ := H9
  obtain ⟨h11, h12, c11, c12, hd1112, rfl, rfl, H11, Hcomp⟩ := H10
  obtain ⟨⟨hI, hW, hl_fin, _⟩, Hhdr⟩ := Assn.pure_mul_apply.mp H11
  rw [uCompDS_eq]
  refine (Assn.iSup_apply _ _ _).mpr ⟨freshId, (Assn.iSup_apply _ _ _).mpr ⟨freeTop,
    (Assn.iSup_apply _ _ _).mpr ⟨compRecL, (Assn.iSup_apply _ _ _).mpr ⟨freeL,
    (Assn.iSup_apply _ _ _).mpr ⟨ownerL, ?_⟩⟩⟩⟩⟩
  refine ⟨_, h2, _, c2, hd12, rfl, rfl,
    ⟨_, h4, _, c4, hd34, rfl, rfl,
      ⟨_, h6, _, c6, hd56, rfl, rfl,
        ⟨_, h8, _, c8, hd78, rfl, rfl,
          ⟨_, h10, _, c10, hd910, rfl, rfl,
            ⟨_, h12, _, c12, hd1112, rfl, rfl,
              Assn.pure_mul_apply.mpr ⟨⟨hI, hW⟩, Hhdr⟩, Hcomp⟩,
            Hfree⟩,
          Hown⟩,
        (Assn.iSup_apply _ _ _).mpr ⟨l, Assn.pure_mul_apply.mpr ⟨hl_fin, Hlist⟩⟩⟩,
      Hdll⟩,
    Hcbar⟩

theorem uCompDSList_eq (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) (l : List ℕ) :
    uCompDSList w uH cCfg uCfg G χ U idMap ds l =
      ⨆ (freshId : ℕ) (freeTop : ℕ) (compRecL : List ℕ) (freeL : List ℕ) (ownerL : List ℕ),
        ⌜UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
         UCompWordOk w cCfg uCfg ∧ l.toFinset = fanIdSet uCfg.m idMap ∧ l.Nodup⌝ *
        Assn.list uH (uCfg.header freshId freeTop) *
        Assn.list uCfg.compRec compRecL *
        Assn.list uCfg.freeId freeL *
        Assn.list uCfg.edgeOwner ownerL *
        idxSetList uCfg.activeFans uCfg.m l *
        dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap) *
        vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U) := rfl

/-- Ordered-list specification of `uFanGet`: returns `l.getD r 0` and restores `uCompDS`. -/
def uFanGetListSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds, l) args => ⨆ (uH : ℕ) (r : ℕ),
    ⌜args = [uH, r] ∧ r < l.length⌝ *
    uCompDSList w uH cCfg uCfg G χ U idMap ds l
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds, l) args id => ⨆ (uH : ℕ) (r : ℕ),
    ⌜args = [uH, r] ∧ id = l.getD r 0 ∧ id ∈ fanIdSet uCfg.m idMap ∧ id < uCfg.m ∧
      ∃ f, idMap id = some (.fan f) ∧ .fan f ∈ U⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uFanGet_meetsListPriv {w : ℕ} {p : Program} {f fIdxGet : ℕ}
    (hp : p.procs[f]? = some (uFanGet fIdxGet))
    (hIdxGet : MeetsPriv w p fIdxGet (idxSetGetListSpec.withCost fun _ _ => 14)) :
    MeetsPriv w p f ((uFanGetListSpec w).withCost fun _ _ => 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxGet' := hIdxGet isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds, l⟩ with hr
  sep_words
  sep_apply uCompDSList_eq w uH cCfg uCfg G χ U idMap ds l
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hl_fin : l.toFinset = fanIdSet uCfg.m idMap := h_2
  sep_step; dsimp [UCompCfg.header] at haf; subst haf
  sep_step from (uCfg.m, l)
  have hid_mem : l.getD r 0 ∈ fanIdSet uCfg.m idMap := by
    rw [← hl_fin, List.getD_eq_getElem _ _ hr]
    exact List.mem_toFinset.mpr (List.getElem_mem hr)
  obtain ⟨hid_lt, fan, hfan⟩ := mem_fanIdSet.mp hid_mem
  have hfanU : UComponent.fan fan ∈ U := hI.id_mem_U (l.getD r 0) (.fan fan) hfan
  sep_apply idxSet_intro hl_fin
  sep_apply uCompDS_intro hI hW
  sep_run
  exact ⟨fan, hfan, hfanU⟩

/-! ### `phiSize` and `phiGetFirst` -/

/-- Return `|Φ|` from `phiDS` in `O(1)` time. -/
wram_def phiSize (fIdxSize : ℕ) (phiH) {
  sz := fIdxSize(phiH)
  return sz
}

def phiSizeSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ)) × Finset (UFan ℕ ℕ)) where
  pre := fun (inPhi, m, n, idMap, Φ) args => ⨆ (phiH : ℕ),
    ⌜args = [phiH]⌝ * phiDS w phiH inPhi m n idMap Φ
  post := fun (inPhi, m, n, idMap, Φ) args r => ⨆ (phiH : ℕ),
    ⌜args = [phiH] ∧ r = Φ.card⌝ * phiDS w phiH inPhi m n idMap Φ

theorem phiSize_meetsPriv {w : ℕ} {p : Program} {f fIdxSize : ℕ}
    (hp : p.procs[f]? = some (phiSize fIdxSize))
    (hIdxSize : MeetsPriv w p fIdxSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPriv w p f ((phiSizeSpec w).withCost fun _ _ => 25) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxSize' := hIdxSize isPriv
  sep_enter ⟨inPhi, m, n, idMap, Φ⟩
  sep_apply phiDS_eq w phiH inPhi m n idMap Φ
  have hI : PhiInv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hcard := hI.card_eq
  sep_step from (m, phiIds)
  sep_apply phiDS_intro hI hm
  sep_run

/-- Return the ID of an arbitrary u-fan in non-empty `Φ` (index `0` of `phiSet`) in `O(1)` time. -/
wram_def phiGetFirst (fIdxGet : ℕ) (phiH) {
  id := fIdxGet(phiH, 0)
  return id
}

def phiGetFirstSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ)) × Finset (UFan ℕ ℕ)) where
  pre := fun (inPhi, m, n, idMap, Φ) args => ⨆ (phiH : ℕ),
    ⌜args = [phiH] ∧ Φ.Nonempty⌝ * phiDS w phiH inPhi m n idMap Φ
  post := fun (inPhi, m, n, idMap, Φ) args id => ⨆ (phiH : ℕ),
    ⌜args = [phiH] ∧ id < m ∧ ∃ fan ∈ Φ, idMap id = some (.fan fan)⌝ *
    phiDS w phiH inPhi m n idMap Φ

theorem phiGetFirst_meetsPriv {w : ℕ} {p : Program} {f fIdxGet : ℕ}
    (hp : p.procs[f]? = some (phiGetFirst fIdxGet))
    (hIdxGet : MeetsPriv w p fIdxGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsPriv w p f ((phiGetFirstSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxGet' := hIdxGet isPriv
  sep_enter ⟨inPhi, m, n, idMap, Φ⟩ with hne
  sep_apply phiDS_eq w phiH inPhi m n idMap Φ
  have hI : PhiInv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hpos : 0 < phiIds.card := by rw [hI.card_eq]; exact Finset.card_pos.mpr hne
  sep_step from (m, phiIds) with hid_mem
  have hid_lt : id < m := Finset.mem_range.mp (hI.ids_sub hid_mem)
  obtain ⟨fan, hfanΦ, hfanMap⟩ := hI.id_mem id hid_mem
  sep_apply phiDS_intro hI hm
  sep_run
  exact ⟨fan, hfanΦ, hfanMap⟩

/-! ### `phiInsert` and `phiRemove` -/

/-- Insert u-fan `(u, v, w)` with live ID `id` into `phiDS` in `O(1)` time. -/
wram_def phiInsert (fIdxIns : ℕ) (phiH, inPhi, id, u, v, wv) {
  r := fIdxIns(phiH, id)
  val := id + 1
  mem[inPhi + u] := val
  mem[inPhi + v] := val
  mem[inPhi + wv] := val
  return 0
}

def phiInsertSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ)) × Finset (UFan ℕ ℕ) × UFan ℕ ℕ) where
  pre := fun (m, n, idMap, Φ, fan) args => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧
      id < m ∧ idMap id = some (.fan fan) ∧
      fan.center < n ∧ fan.leaf₁ < n ∧ fan.leaf₂ < n ∧
      (∀ g ∈ Φ, Disjoint fan.vertices g.vertices)⌝ *
    phiDS w phiH inPhi m n idMap Φ
  post := fun (m, n, idMap, Φ, fan) args r => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧ r = 0⌝ *
    phiDS w phiH inPhi m n idMap (insert fan Φ)

theorem phiInsert_meetsPriv {w : ℕ} {p : Program} {f fIdxIns : ℕ}
    (hp : p.procs[f]? = some (phiInsert fIdxIns))
    (hIdxIns : MeetsPriv w p fIdxIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f ((phiInsertSpec w).withCost fun _ _ => 110) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxIns' := hIdxIns isPriv
  sep_enter ⟨m, n, idMap, Φ, fan⟩ with hid hmap hu hv hwv hdisj
  sep_words
  sep_apply phiDS_eq w phiH inPhi m n idMap Φ
  have hI : PhiInv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  have hI' := hI.insert_fan hid hmap hu hv hwv hdisj
  sep_step from (m, phiIds)
  sep_step
  sep_step; sep_step; sep_step
  sep_apply phiDS_intro hI' hm
  sep_run

/-- Remove u-fan `(u, v, w)` with ID `id` from `phiDS` in `O(1)` time. -/
wram_def phiRemove (fIdxDel : ℕ) (phiH, inPhi, id, u, v, wv) {
  r := fIdxDel(phiH, id)
  mem[inPhi + u] := 0
  mem[inPhi + v] := 0
  mem[inPhi + wv] := 0
  return 0
}

def phiRemoveSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ)) × Finset (UFan ℕ ℕ) × UFan ℕ ℕ) where
  pre := fun (m, n, idMap, Φ, fan) args => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧
      fan ∈ Φ ∧ idMap id = some (.fan fan) ∧
      fan.center < n ∧ fan.leaf₁ < n ∧ fan.leaf₂ < n ∧
      (∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂)⌝ *
    phiDS w phiH inPhi m n idMap Φ
  post := fun (m, n, idMap, Φ, fan) args r => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧ r = 0⌝ *
    phiDS w phiH inPhi m n idMap (Φ.erase fan)

theorem phiRemove_meetsPriv {w : ℕ} {p : Program} {f fIdxDel : ℕ}
    (hp : p.procs[f]? = some (phiRemove fIdxDel))
    (hIdxDel : MeetsPriv w p fIdxDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    MeetsPriv w p f ((phiRemoveSpec w).withCost fun _ _ => 150) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxDel' := hIdxDel isPriv
  sep_enter ⟨m, n, idMap, Φ, fan⟩ with hfanΦ hmap hu hv hwv hinj
  sep_words
  sep_apply phiDS_eq w phiH inPhi m n idMap Φ
  have hI : PhiInv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  obtain ⟨id', hid', hmap'⟩ := hI.fan_mem fan hfanΦ
  have hid_eq : id = id' := hinj id id' (.fan fan) hmap hmap'
  have hid_mem : id ∈ phiIds := hid_eq ▸ hid'
  have hI' := hI.erase_fan hid_mem hfanΦ hmap hu hv hwv
  sep_step from (m, phiIds)
  sep_step; sep_step; sep_step
  sep_apply phiDS_intro hI' hm
  sep_run

/-! ### `phiCheckTouched` and `phiLookupVert` -/

/-- Check whether all 6 vertices `{u, v, w, yu, yv, yw}` are absent from `inPhi` (`O(1)` time),
implementing Line 53 of Algorithm 7 (`Prime-U-Fans`). Returns `1` iff disjoint from `V(Φ)`. -/
wram_def phiCheckTouched (inPhi, u, v, wv, yu, yv, yw) {
  if 0 < mem[inPhi + u] { return 0 }
  if 0 < mem[inPhi + v] { return 0 }
  if 0 < mem[inPhi + wv] { return 0 }
  if 0 < mem[inPhi + yu] { return 0 }
  if 0 < mem[inPhi + yv] { return 0 }
  if 0 < mem[inPhi + yw] { return 0 }
  return 1
}

def phiCheckTouchedSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ)) × Finset (UFan ℕ ℕ) ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (phiH, m, n, idMap, Φ, u, v, wv, yu, yv, yw) args => ⨆ (inPhi : ℕ),
    ⌜args = [inPhi, u, v, wv, yu, yv, yw] ∧
      u < n ∧ v < n ∧ wv < n ∧ yu < n ∧ yv < n ∧ yw < n ∧ 1 < 2 ^ w⌝ *
    phiDS w phiH inPhi m n idMap Φ
  post := fun (phiH, m, n, idMap, Φ, u, v, wv, yu, yv, yw) args r => ⨆ (inPhi : ℕ),
    ⌜args = [inPhi, u, v, wv, yu, yv, yw] ∧
      (r = 1 ↔ Disjoint ({u, v, wv, yu, yv, yw} : Finset ℕ) (ufanVertices Φ)) ∧
      (r = 0 ∨ r = 1)⌝ *
    phiDS w phiH inPhi m n idMap Φ

theorem phiCheckTouched_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some phiCheckTouched) :
    MeetsPriv w p f ((phiCheckTouchedSpec w).withCost fun _ _ => 80) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨phiH, m, n, idMap, Φ, u, v, wv, yu, yv, yw⟩ with hu hv hwv hyu hyv hyw hw1
  sep_words
  sep_apply phiDS_eq w phiH inPhi m n idMap Φ
  have hI : PhiInv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  have hmem_iff : ∀ x (hx : x < n), inPhiL[x]'(by omega) = 0 ↔ x ∉ ufanVertices Φ := fun x hx => by
    have := hI.inPhi_zero x hx
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have hdisj_iff : Disjoint ({u, v, wv, yu, yv, yw} : Finset ℕ) (ufanVertices Φ) ↔
      u ∉ ufanVertices Φ ∧ v ∉ ufanVertices Φ ∧ wv ∉ ufanVertices Φ ∧
      yu ∉ ufanVertices Φ ∧ yv ∉ ufanVertices Φ ∧ yw ∉ ufanVertices Φ := by
    simp [Finset.disjoint_left]
  sep_step
  · sep_apply phiDS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff u hu).mpr hall.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phiDS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff v hv).mpr hall.2.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phiDS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff wv hwv).mpr hall.2.2.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phiDS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff yu hyu).mpr hall.2.2.2.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phiDS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff yv hyv).mpr hall.2.2.2.2.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phiDS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff yw hyw).mpr hall.2.2.2.2.2) (by omega)⟩
  sep_step
  sep_apply phiDS_intro hI hm
  sep_run
  rw [hdisj_iff]
  exact ⟨fun _ => ⟨(hmem_iff u hu).mp (by omega), (hmem_iff v hv).mp (by omega),
    (hmem_iff wv hwv).mp (by omega), (hmem_iff yu hyu).mp (by omega),
    (hmem_iff yv hyv).mp (by omega), (hmem_iff yw hyw).mp (by omega)⟩, fun _ => rfl⟩

/-- Query `inPhi[z]` in `O(1)` time: returns `0` iff `z ∉ ufanVertices Φ`, and `id + 1` iff
`id` is the unique live ID of the u-fan in `Φ` containing `z`. -/
wram_def phiLookupVert (inPhi, z) {
  r := mem[inPhi + z]
  return r
}

def phiLookupVertSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ)) × Finset (UFan ℕ ℕ)) where
  pre := fun (phiH, m, n, idMap, Φ) args => ⨆ (inPhi : ℕ) (z : ℕ),
    ⌜args = [inPhi, z] ∧ z < n⌝ * phiDS w phiH inPhi m n idMap Φ
  post := fun (phiH, m, n, idMap, Φ) args r => ⨆ (inPhi : ℕ) (z : ℕ),
    ⌜args = [inPhi, z] ∧
      (r = 0 ↔ z ∉ ufanVertices Φ) ∧
      (0 < r → r - 1 < m ∧ ∃ fan ∈ Φ, idMap (r - 1) = some (.fan fan) ∧ z ∈ fan.vertices)⌝ *
    phiDS w phiH inPhi m n idMap Φ

theorem phiLookupVert_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some phiLookupVert) :
    MeetsPriv w p f ((phiLookupVertSpec w).withCost fun _ _ => 20) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨phiH, m, n, idMap, Φ⟩ with hz
  sep_words
  sep_apply phiDS_eq w phiH inPhi m n idMap Φ
  have hI : PhiInv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  have h0 : inPhiL[z]'(by omega) = 0 ↔ z ∉ ufanVertices Φ := by
    have := hI.inPhi_zero z hz; rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have hpos : 0 < inPhiL[z]'(by omega) →
      inPhiL[z]'(by omega) - 1 < m ∧
      ∃ fan ∈ Φ, idMap (inPhiL[z]'(by omega) - 1) = some (.fan fan) ∧ z ∈ fan.vertices := by
    intro hp_z
    have heq : inPhiL.getD z 0 = (inPhiL[z]'(by omega) - 1) + 1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; omega
    obtain ⟨hid, fan, hfanΦ, hmap, hzf⟩ := (hI.inPhi_pos z hz _).mp heq
    exact ⟨Finset.mem_range.mp (hI.ids_sub hid), fan, hfanΦ, hmap, hzf⟩
  sep_step
  sep_apply phiDS_intro hI hm
  sep_run

/-! ### `zeroArray`: zero an arbitrary `len`-word array back to `Assn.free` -/

/-- Zero `len` contiguous words starting at `a`, returning `Assn.free a len` in `O(len + 1)` time. -/
wram_def zeroArray (a, len) {
  for i in 0 .. len {
    mem[a + i] := 0
  }
  return 0
}

def zeroArraySpec : Spec (List ℕ) where
  pre := fun xs args => ⨆ (a : ℕ), ⌜args = [a, xs.length]⌝ * Assn.list a xs
  post := fun xs args r => ⨆ (a : ℕ), ⌜args = [a, xs.length] ∧ r = 0⌝ * Assn.free a xs.length

private theorem set_zero_prefix {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 = List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  by_cases hji : i = j
  · subst hji
    simp only [↓reduceIte]
    rw [List.getElem_append_left (by simp), List.getElem_replicate]
  · simp only [hji, ↓reduceIte]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate, List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_drop]
      congr 1; omega

theorem zeroArray_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some zeroArray) :
    MeetsPriv w p f (zeroArraySpec.withCost fun xs _ => 20 * xs.length + 18) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter xs
  sep_words
  sep_for fun i =>
    ⟨[a, xs.length, i], (), i ≤ xs.length, 10 * (xs.length - i) + 4,
      [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩
  · sep_run
    exact set_zero_prefix hhi
  · rw [List.drop_of_length_le (by wr_omega), List.append_nil]
    change OSE _ _ _ _ _ _ _ [Assn.free a xs.length] _ _
    sep_run

end Vizing.Sec8Prog
