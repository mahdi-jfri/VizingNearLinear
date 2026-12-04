module

public import Vizing.Sec7Prog.FanPoolInit
public import Vizing.Sec7Prog.FanPoolInsert
public import Vizing.Sec7Prog.FanPoolDelete
public import Vizing.Sec7Prog.FanPoolCopy
public import Vizing.MultiConstruct.UpdatePath
public import WordRAM.Syntax

/-!
# Multigraph `FanPool` bridge (`Vizing/MultiConstructProg/MultiFanPoolDef.lean`)

Reuses `Vizing.Sec7Prog.FanPool` (`FanPoolInit`, `FanPoolInsert`, `FanPoolDelete`, `FanPoolCopy`,
`FanPoolPath`) verbatim for multigraph Vizing fans by mapping each `MultiVizingFan ℕ ℕ` into a
`VizingFan ℕ ℕ` storing `(vertex, edge, parent)` in its leaf records (`toPoolFan`), paired with a
`3 * m`-word metadata array `metaBuf` caching `(vizingCol, repeatIdx, isTriv)` per fan slot `fid`.

This avoids storing `μ` colors per leaf across `ℱ` (which would take `Θ(m · μ)` space, violating
linear space) while keeping `O(1)` access to `multiVizingColor`, `multiRepeatIndex`, and
`IsTrivial` for every stored fan.

Provides:
* `toPoolFan`, `poolSet`, `poolMap`, `multiFanMeta` and their pure bridge lemmas.
* `multiFanPoolDS` and `multiFanPoolFree` separation-logic assertions (`Affine`, `NoDebt`,
  `AtomWords`, `eq`/`intro`/`mono_bounds`).
* `multiFanPoolInsertProg` (`MeetsPriv`, `O(|F| + 1)`): inserts `F` into `FanPool` and records its
  3-word metadata in `metaBuf`.
* `multiFanPoolDeleteProg` (`MeetsPriv`, `O(|F| + 1)`): deletes `fid` from `FanPool` and zeroes its
  3-word metadata in `metaBuf`.
* `multiFanReadMetaProg` (`MeetsPriv`, `O(1)`): reads `metaBuf[3 * fid + fld]`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.Sec7Prog

namespace Vizing.MultiConstructProg

/-! ### Pure encoding of `MultiVizingFan ℕ ℕ` into `VizingFan ℕ ℕ` -/

/-- Project a `MultiVizingFan ℕ ℕ` into a `VizingFan ℕ ℕ` storing `(vertex, edge, parent)` in each
leaf record, so `Sec7Prog.FanPool` stores the tree structure of `F` verbatim. -/
def toPoolFan (F : MultiVizingFan ℕ ℕ) : VizingFan ℕ ℕ :=
  ⟨F.center, F.prime, F.leaves.map fun l => ⟨l.vertex, l.edge, l.parent⟩⟩

@[simp] theorem toPoolFan_center (F : MultiVizingFan ℕ ℕ) : (toPoolFan F).center = F.center := rfl
@[simp] theorem toPoolFan_prime (F : MultiVizingFan ℕ ℕ) : (toPoolFan F).prime = F.prime := rfl
@[simp] theorem toPoolFan_leaves_length (F : MultiVizingFan ℕ ℕ) :
    (toPoolFan F).leaves.length = F.leaves.length := by
  simp [toPoolFan]

@[simp] theorem toPoolFan_leafVertices (F : MultiVizingFan ℕ ℕ) :
    (toPoolFan F).leafVertices = F.leafVertices := by
  simp [toPoolFan, VizingFan.leafVertices, MultiVizingFan.leafVertices, List.map_map,
    Function.comp_def]

@[simp] theorem toPoolFan_leafEdges (F : MultiVizingFan ℕ ℕ) :
    (toPoolFan F).leafEdges = F.leafEdges := by
  simp [toPoolFan, VizingFan.leafEdges, MultiVizingFan.leafEdges, List.map_map,
    Function.comp_def]

@[simp] theorem toPoolFan_leafColors (F : MultiVizingFan ℕ ℕ) :
    (toPoolFan F).leafColors = F.leaves.map (·.parent) := by
  simp [toPoolFan, VizingFan.leafColors, List.map_map, Function.comp_def]

@[simp] theorem toPoolFan_vertices (F : MultiVizingFan ℕ ℕ) :
    (toPoolFan F).vertices = F.vertices := by
  simp [VizingFan.vertices, MultiVizingFan.vertices]

theorem toPoolFan_vertexDisjoint_iff (F₁ F₂ : MultiVizingFan ℕ ℕ) :
    (toPoolFan F₁).VertexDisjoint (toPoolFan F₂) ↔ F₁.VertexDisjoint F₂ := by
  simp [VizingFan.VertexDisjoint, MultiVizingFan.VertexDisjoint]

theorem toPoolFan_inj_of_disj {ℱ : Finset (MultiVizingFan ℕ ℕ)}
    (hdisj : MultiFansVertexDisjoint ℱ) {F₁ F₂ : MultiVizingFan ℕ ℕ}
    (h1 : F₁ ∈ ℱ) (h2 : F₂ ∈ ℱ) (heq : toPoolFan F₁ = toPoolFan F₂) : F₁ = F₂ := by
  by_contra hne
  have hc : F₁.center = F₂.center := congrArg VizingFan.center heq
  exact hdisj F₁ h1 F₂ h2 hne F₁.center (by simp [MultiVizingFan.vertices])
    (by rw [hc]; simp [MultiVizingFan.vertices])

theorem toPoolFan_valid_of_isMultiVizingFan {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {κ μ : ℕ} {χ : ℕ → Option ℕ} {F : MultiVizingFan ℕ ℕ}
    (hE : G.edges = Finset.range cfg.m)
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n)
    (hF : G.IsMultiVizingFan κ μ χ F) : FanPoolValidFan cfg (toPoolFan F) := by
  refine ⟨by simp [toPoolFan, hF.nonempty], ?_, ?_, ?_⟩
  · rw [toPoolFan_vertices, MultiVizingFan.vertices, List.nodup_cons]
    exact ⟨hF.center_not_mem, hF.leaves_nodup⟩
  · intro v hv
    rw [toPoolFan_vertices, MultiVizingFan.vertices, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have h0 := hF.leaf_edges_mem (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty))
        (List.getElem_mem (List.length_pos_iff.mpr hF.nonempty))
      exact hends _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
    · rw [MultiVizingFan.leafVertices, List.mem_map] at hv
      obtain ⟨l, hl, rfl⟩ := hv
      have hle := hF.leaf_edges_mem l hl
      exact hends _ hle.1 _ (hle.2 ▸ Sym2.mem_mk_right _ _)
  · intro l hl
    simp only [toPoolFan, List.mem_map] at hl
    obtain ⟨ml, hml, rfl⟩ := hl
    have hmem := (hF.leaf_edges_mem ml hml).1
    rw [hE] at hmem
    exact Finset.mem_range.mp hmem

/-- Image of a set of multigraph fans under `toPoolFan`. -/
def poolSet (ℱ : Finset (MultiVizingFan ℕ ℕ)) : Finset (VizingFan ℕ ℕ) :=
  ℱ.image toPoolFan

/-- Image of a multigraph fan-slot map under `toPoolFan`. -/
def poolMap (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)) : ℕ → Option (VizingFan ℕ ℕ) :=
  fun fid => (fanMap fid).map toPoolFan

@[simp] theorem poolSet_empty : poolSet ∅ = ∅ := Finset.image_empty _

@[simp] theorem poolMap_none : poolMap (fun _ => none) = (fun _ => none) := rfl

theorem poolSet_insert (F : MultiVizingFan ℕ ℕ) (ℱ : Finset (MultiVizingFan ℕ ℕ)) :
    poolSet (insert F ℱ) = insert (toPoolFan F) (poolSet ℱ) :=
  Finset.image_insert toPoolFan F ℱ

theorem poolSet_erase {ℱ : Finset (MultiVizingFan ℕ ℕ)} (hdisj : MultiFansVertexDisjoint ℱ)
    {F : MultiVizingFan ℕ ℕ} (hF : F ∈ ℱ) :
    poolSet (ℱ.erase F) = (poolSet ℱ).erase (toPoolFan F) := by
  ext P
  simp only [poolSet, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨F', ⟨hne, hmem⟩, rfl⟩
    refine ⟨fun heq => hne (toPoolFan_inj_of_disj hdisj hmem hF heq), F', hmem, rfl⟩
  · rintro ⟨hne, F', hmem, rfl⟩
    exact ⟨F', ⟨fun h => hne (h ▸ rfl), hmem⟩, rfl⟩

theorem poolMap_update_some (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)) (fid : ℕ)
    (F : MultiVizingFan ℕ ℕ) :
    poolMap (Function.update fanMap fid (some F)) =
      Function.update (poolMap fanMap) fid (some (toPoolFan F)) := by
  funext j
  by_cases hj : j = fid
  · subst hj; simp [poolMap]
  · simp [poolMap, hj]

theorem poolMap_update_none (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)) (fid : ℕ) :
    poolMap (Function.update fanMap fid none) = Function.update (poolMap fanMap) fid none := by
  funext j
  by_cases hj : j = fid
  · subst hj; simp [poolMap]
  · simp [poolMap, hj]

theorem poolSet_card_eq {ℱ : Finset (MultiVizingFan ℕ ℕ)} (hdisj : MultiFansVertexDisjoint ℱ) :
    (poolSet ℱ).card = ℱ.card :=
  Finset.card_image_of_injOn fun _ h1 _ h2 heq => toPoolFan_inj_of_disj hdisj h1 h2 heq

theorem sum_leaves_poolSet {ℱ : Finset (MultiVizingFan ℕ ℕ)} (hdisj : MultiFansVertexDisjoint ℱ) :
    (∑ P ∈ poolSet ℱ, P.leaves.length) = ∑ F ∈ ℱ, F.leaves.length := by
  unfold poolSet
  rw [Finset.sum_image fun _ h1 _ h2 heq => toPoolFan_inj_of_disj hdisj h1 h2 heq]
  simp [toPoolFan_leaves_length]

theorem poolSet_disj {ℱ : Finset (MultiVizingFan ℕ ℕ)} (hdisj : MultiFansVertexDisjoint ℱ) :
    FansVertexDisjoint (poolSet ℱ) := by
  intro P₁ h1 P₂ h2 hne
  simp only [poolSet, Finset.mem_image] at h1 h2
  obtain ⟨F₁, hF1, rfl⟩ := h1
  obtain ⟨F₂, hF2, rfl⟩ := h2
  exact (toPoolFan_vertexDisjoint_iff F₁ F₂).mpr
    (hdisj F₁ hF1 F₂ hF2 (fun h => hne (h ▸ rfl)))

/-! ### Canonical 3-word fan metadata `(vizingCol, repeatIdx, isTriv)` -/

/-- Canonical 3-word metadata cached per stored multigraph Vizing fan `F`:
`(vizingCol, repeatIdx, isTriv)`:
* when `F.IsTrivial G κ χ`: `(G.multiVizingColor κ χ F, F.leaves.length - 1, 1)`;
* when `¬ F.IsTrivial G κ χ`: `(multiRepeatColor F, multiRepeatIndex F, 0)`. -/
noncomputable def multiFanMeta (G : EdgeGraph ℕ ℕ) (κ : ℕ) (χ : ℕ → Option ℕ)
    (F : MultiVizingFan ℕ ℕ) : ℕ × ℕ × ℕ :=
  if F.IsTrivial G κ χ then
    (G.multiVizingColor κ χ F, F.leaves.length - 1, 1)
  else
    (multiRepeatColor F, multiRepeatIndex F, 0)

/-- `multiFanMeta` depends on `χ` only through `G.miss κ χ F.center`, so any coloring update
preserving `miss(F.center)` leaves `multiFanMeta` unchanged. -/
theorem multiFanMeta_of_miss_eq {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ χ' : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} (hmiss : G.miss κ χ' F.center = G.miss κ χ F.center) :
    multiFanMeta G κ χ' F = multiFanMeta G κ χ F := by
  have hiff : F.IsTrivial G κ χ' ↔ F.IsTrivial G κ χ := by
    simp only [MultiVizingFan.IsTrivial, hmiss]
  by_cases ht : F.IsTrivial G κ χ
  · have ht' : F.IsTrivial G κ χ' := hiff.mpr ht
    simp only [multiFanMeta, ht, ht', ↓reduceIte, EdgeGraph.multiVizingColor]
    have hne : (F.lastColors ∩ G.miss κ χ F.center).Nonempty := ht
    have hne' : (F.lastColors ∩ G.miss κ χ' F.center).Nonempty := ht'
    simp only [hne, hne', ↓reduceDIte]
    congr 1; congr 1; rw [hmiss]
  · have ht' : ¬ F.IsTrivial G κ χ' := fun h => ht (hiff.mp h)
    simp only [multiFanMeta, ht, ht', ↓reduceIte]

theorem multiVizingColor_eq_multiRepeatColor {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingColor κ χ F = multiRepeatColor F := by
  simp only [EdgeGraph.multiVizingColor, multiRepeatColor, MultiVizingFan.IsTrivial] at hnt ⊢
  rw [dite_eq_right_of_eq_false (eq_false hnt)]

theorem multiVizingRepeatIndex_eq_multiRepeatIndex {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingRepeatIndex κ χ F = multiRepeatIndex F := by
  simp only [EdgeGraph.multiVizingRepeatIndex, multiRepeatIndex,
    multiVizingColor_eq_multiRepeatColor hnt]

/-! ### `multiFanPoolDS` and `multiFanPoolFree` assertions -/

/-- Pure invariant connecting `ℱ`, `fanMap`, `meta`, `pref`, `pPref`, and `metaL`. -/
structure MultiMetaInv (cfg : FanPoolCfg)
    (ℱ : Finset (MultiVizingFan ℕ ℕ))
    (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ))
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ)
    (pref : MultiVizingFan ℕ ℕ → List ℕ)
    (pPref : VizingFan ℕ ℕ → List ℕ)
    (metaL : List ℕ) : Prop where
  fans_disj : MultiFansVertexDisjoint ℱ
  pref_eq : ∀ F ∈ ℱ, pPref (toPoolFan F) = pref F
  F_mem_fan : ∀ F ∈ ℱ, ∃ fid < cfg.m, fanMap fid = some F
  fan_mem_F : ∀ fid F, fanMap fid = some F → F ∈ ℱ ∧ fid < cfg.m
  fan_inj : ∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂
  metaL_len : metaL.length = 3 * cfg.m
  meta_live : ∀ fid < cfg.m, ∀ F, fanMap fid = some F →
    metaL.getD (3 * fid) 0 = (fMeta F).1 ∧
    metaL.getD (3 * fid + 1) 0 = (fMeta F).2.1 ∧
    metaL.getD (3 * fid + 2) 0 = (fMeta F).2.2
  meta_zero : ∀ fid < cfg.m, fanMap fid = none →
    metaL.getD (3 * fid) 0 = 0 ∧
    metaL.getD (3 * fid + 1) 0 = 0 ∧
    metaL.getD (3 * fid + 2) 0 = 0

theorem MultiMetaInv.empty (cfg : FanPoolCfg)
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) :
    MultiMetaInv cfg ∅ (fun _ => none) fMeta (fun _ => []) (fun _ => [])
      (List.replicate (3 * cfg.m) 0) :=
  { fans_disj := fun _ h => absurd h (Finset.notMem_empty _)
    pref_eq := fun _ h => absurd h (Finset.notMem_empty _)
    F_mem_fan := fun _ h => absurd h (Finset.notMem_empty _)
    fan_mem_F := fun _ _ h => by cases h
    fan_inj := fun _ _ _ h => by cases h
    metaL_len := by simp
    meta_live := fun _ _ _ h => by cases h
    meta_zero := fun fid hfid _ => by
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]) }

/-- Separation-logic assertion owning `Sec7Prog.fanPoolDS` (storing `poolSet ℱ`) together with
the `3 * cfg.m`-word metadata array `metaBuf`. -/
def multiFanPoolDS (w fpH metaBuf : ℕ) (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (MultiVizingFan ℕ ℕ))
    (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ))
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ)
    (pref : MultiVizingFan ℕ ℕ → List ℕ) (S : Finset ℕ)
    (fanBound leafBound : ℕ) : Assn :=
  ⨆ (metaL : List ℕ) (pPref : VizingFan ℕ ℕ → List ℕ),
    ⌜MultiMetaInv cfg ℱ fanMap fMeta pref pPref metaL⌝ *
    fanPoolDS w fpH cfg G (poolSet ℱ) (poolMap fanMap) pPref S fanBound leafBound *
    Assn.list metaBuf metaL

/-- Zeroed memory footprint of `multiFanPoolDS`. -/
def multiFanPoolFree (fpH metaBuf : ℕ) (cfg : FanPoolCfg) : Assn :=
  fanPoolFree fpH cfg * Assn.free metaBuf (3 * cfg.m)

theorem multiFanPoolDS_eq (w fpH metaBuf : ℕ) (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (MultiVizingFan ℕ ℕ))
    (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ))
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ)
    (pref : MultiVizingFan ℕ ℕ → List ℕ) (S : Finset ℕ)
    (fanBound leafBound : ℕ) :
    multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound =
    ⨆ (metaL : List ℕ) (pPref : VizingFan ℕ ℕ → List ℕ),
      ⌜MultiMetaInv cfg ℱ fanMap fMeta pref pPref metaL⌝ *
      fanPoolDS w fpH cfg G (poolSet ℱ) (poolMap fanMap) pPref S fanBound leafBound *
      Assn.list metaBuf metaL := rfl

theorem multiFanPoolDS_intro {w fpH metaBuf : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ} {pref : MultiVizingFan ℕ ℕ → List ℕ}
    {pPref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fanBound leafBound : ℕ}
    {metaL : List ℕ}
    (hM : MultiMetaInv cfg ℱ fanMap fMeta pref pPref metaL) :
    fanPoolDS w fpH cfg G (poolSet ℱ) (poolMap fanMap) pPref S fanBound leafBound *
      Assn.list metaBuf metaL ≤
    multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine Assn.le_iSup_of metaL (Assn.le_iSup_of pPref ?_)
  rw [mul_assoc]
  intro h c hhc
  exact ⟨Heap.empty, h, 0, c, Heap.disjoint_empty_left _, Heap.empty_union _, by omega,
    ⟨hM, rfl, rfl⟩, hhc⟩

theorem noDebt_multiFanPoolDS (w fpH metaBuf : ℕ) (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (MultiVizingFan ℕ ℕ)) (fanMap : ℕ → Option (MultiVizingFan ℕ ℕ))
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) (pref : MultiVizingFan ℕ ℕ → List ℕ)
    (S : Finset ℕ) (fanBound leafBound : ℕ) :
    (multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound).NoDebt := by
  unfold multiFanPoolDS
  refine Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => ?_
  exact ((Assn.noDebt_pure _).mul (noDebt_fanPoolDS w fpH cfg G _ _ _ _ _ _)).mul
    (Assn.noDebt_list _ _)

instance Affine.multiFanPoolDS {w fpH metaBuf : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ} {pref : MultiVizingFan ℕ ℕ → List ℕ}
    {S : Finset ℕ} {fanBound leafBound : ℕ} :
    Affine (multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound) :=
  ⟨noDebt_multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound⟩

theorem WordFact.multiFanPoolDS {w fpH metaBuf : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ} {pref : MultiVizingFan ℕ ℕ → List ℕ}
    {S : Finset ℕ} {fanBound leafBound : ℕ} :
    WordFact w (multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound)
      (FanPoolWordOk w cfg ∧ G.edges = Finset.range cfg.m ∧
       MultiFansVertexDisjoint ℱ ∧
       (∀ fid F, fanMap fid = some F → F ∈ ℱ ∧ fid < cfg.m) ∧
       (∀ F ∈ ℱ, ∃ fid < cfg.m, fanMap fid = some F) ∧
       (∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂)) := by
  refine WordFact.iSup fun metaL => WordFact.iSup fun pPref => ?_
  have hwf := ((WordFact.pure (w := w) (MultiMetaInv cfg ℱ fanMap fMeta pref pPref metaL)).mul
    (WordFact.fanPoolDS (w := w) (fpH := fpH) (cfg := cfg) (G := G)
      (ℱ := poolSet ℱ) (fanMap := poolMap fanMap) (pref := pPref) (S := S)
      (fanBound := fanBound) (leafBound := leafBound))).mul (WordFact.list metaBuf metaL)
  refine hwf.mono ?_
  rintro ⟨⟨hM, hW, hE, _, _, _, _, _, _⟩, _⟩
  exact ⟨hW, hE, hM.fans_disj, hM.fan_mem_F, hM.F_mem_fan, hM.fan_inj⟩

instance AtomWords.multiFanPoolDS {w fpH metaBuf : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ} {pref : MultiVizingFan ℕ ℕ → List ℕ}
    {S : Finset ℕ} {fanBound leafBound : ℕ} :
    AtomWords w (multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fanBound leafBound)
      (FanPoolWordOk w cfg ∧ G.edges = Finset.range cfg.m ∧
       MultiFansVertexDisjoint ℱ ∧
       (∀ fid F, fanMap fid = some F → F ∈ ℱ ∧ fid < cfg.m) ∧
       (∀ F ∈ ℱ, ∃ fid < cfg.m, fanMap fid = some F) ∧
       (∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂)) :=
  ⟨WordFact.multiFanPoolDS⟩

theorem multiFanPoolDS_mono_bounds {w fpH metaBuf : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ} {pref : MultiVizingFan ℕ ℕ → List ℕ}
    {S : Finset ℕ} {fb₁ fb₂ lb₁ lb₂ : ℕ} (hfb : fb₁ ≤ fb₂) (hlb : lb₁ ≤ lb₂) :
    multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb₁ lb₁ ≤
      multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb₂ lb₂ * Assn.gc := by
  rw [multiFanPoolDS_eq]
  refine Assn.iSup_le_iff'.mpr fun metaL => Assn.iSup_le_iff'.mpr fun pPref => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hM => ?_
  calc fanPoolDS w fpH cfg G (poolSet ℱ) (poolMap fanMap) pPref S fb₁ lb₁ * Assn.list metaBuf metaL
      ≤ (fanPoolDS w fpH cfg G (poolSet ℱ) (poolMap fanMap) pPref S fb₂ lb₂ * Assn.gc) *
          Assn.list metaBuf metaL :=
        Assn.mul_le_mul_of_le (fanPoolDS_mono_bounds hfb hlb) le_rfl
    _ = (fanPoolDS w fpH cfg G (poolSet ℱ) (poolMap fanMap) pPref S fb₂ lb₂ *
          Assn.list metaBuf metaL) * Assn.gc := by ac_rfl
    _ ≤ (multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb₂ lb₂ * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le (multiFanPoolDS_intro hM) le_rfl
    _ = multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb₂ lb₂ * Assn.gc := by
        rw [mul_assoc, Assn.gc_mul_gc]

/-- Transition an empty `fanPoolDS * Assn.free metaBuf (3 * m)` to an empty `multiFanPoolDS`. -/
theorem multiFanPoolDS_of_empty {w fpH metaBuf : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) :
    fanPoolDS w fpH cfg G ∅ (fun _ => none) (fun _ => []) ∅ 0 0 *
      Assn.free metaBuf (3 * cfg.m) ≤
    multiFanPoolDS w fpH metaBuf cfg G ∅ (fun _ => none) fMeta (fun _ => []) ∅ 0 0 * Assn.gc := by
  unfold Assn.free
  simpa only [poolSet_empty, poolMap_none] using
    multiFanPoolDS_intro (w := w) (fpH := fpH) (metaBuf := metaBuf) (G := G)
      (S := ∅) (fanBound := 0) (leafBound := 0) (MultiMetaInv.empty cfg fMeta)

/-! ### `multiFanPoolInsertProg`: insert a multigraph fan and store its 3-word metadata -/

/-- Insert a multigraph Vizing fan `F` into `FanPool` and write its 3-word metadata
`(vizingCol, repeatIdx, isTriv)` into `metaBuf[3 * fid .. 3 * fid + 2]`. -/
wram_def multiFanPoolInsertProg (fFanIns : ℕ)
    (fpH, metaBuf, u, alpha, k, vBuf, eBuf, pBuf, vizingCol, repeatIdx, isTriv) {
  fid := fFanIns(fpH, u, alpha, k, vBuf, eBuf, pBuf)
  off := 3 * fid
  mem[metaBuf + off] := vizingCol
  mem[metaBuf + off + 1] := repeatIdx
  mem[metaBuf + off + 2] := isTriv
  return fid
}

/-- Context for `multiFanPoolInsertSpec`. -/
structure MultiFanInsertCtx where
  cfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  F : MultiVizingFan ℕ ℕ
  vsL : List ℕ
  esL : List ℕ
  psL : List ℕ
  vizingCol : ℕ
  repeatIdx : ℕ
  isTriv : ℕ

/-- Specification of `multiFanPoolInsertProg`. -/
def multiFanPoolInsertSpec (w : ℕ) : Spec MultiFanInsertCtx where
  pre := fun x args =>
    ⨆ (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [fpH, metaBuf, x.F.center, x.F.prime, x.F.leaves.length,
          vBuf, eBuf, pBuf, x.vizingCol, x.repeatIdx, x.isTriv] ∧
        FanPoolValidFan x.cfg (toPoolFan x.F) ∧
        (∀ F' ∈ x.ℱ, x.F.VertexDisjoint F') ∧
        x.ℱ.card < x.cfg.m ∧
        (∑ F' ∈ x.ℱ, F'.leaves.length) + x.F.leaves.length ≤ 2 * x.cfg.m ∧
        x.F.leaves.length ≤ x.vsL.length ∧ x.F.leaves.length ≤ x.esL.length ∧
        x.F.leaves.length ≤ x.psL.length ∧
        (∀ (i : ℕ) (hi : i < x.F.leaves.length),
          x.vsL.getD i 0 = x.F.leaves[i].vertex ∧
          x.esL.getD i 0 = x.F.leaves[i].edge ∧
          x.psL.getD i 0 = x.F.leaves[i].parent)⌝ *
      multiFanPoolDS w fpH metaBuf x.cfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.list vBuf x.vsL * Assn.list eBuf x.esL * Assn.list pBuf x.psL
  post := fun x args fid =>
    ⨆ (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [fpH, metaBuf, x.F.center, x.F.prime, x.F.leaves.length,
          vBuf, eBuf, pBuf, x.vizingCol, x.repeatIdx, x.isTriv] ∧
        fid < x.cfg.m ∧ x.fanMap fid = none⌝ *
      multiFanPoolDS w fpH metaBuf x.cfg x.G (insert x.F x.ℱ)
        (Function.update x.fanMap fid (some x.F))
        (Function.update x.fMeta x.F (x.vizingCol, x.repeatIdx, x.isTriv))
        (Function.update x.pref x.F []) x.S (x.fb + 1) (x.lb + x.F.leaves.length) *
      Assn.list vBuf x.vsL * Assn.list eBuf x.esL * Assn.list pBuf x.psL

private theorem set_meta_3 {m : ℕ} {xs : List ℕ} {fid a b c : ℕ}
    (hlen : xs.length = 3 * m) (hfid : fid < m) :
    ∀ f' < m,
      let xs' := ((xs.set (3 * fid) a).set (3 * fid + 1) b).set (3 * fid + 2) c
      xs'.getD (3 * f') 0 = (if f' = fid then a else xs.getD (3 * f') 0) ∧
      xs'.getD (3 * f' + 1) 0 = (if f' = fid then b else xs.getD (3 * f' + 1) 0) ∧
      xs'.getD (3 * f' + 2) 0 = (if f' = fid then c else xs.getD (3 * f' + 2) 0) := by
  intro f' hf'
  have hlen' : (((xs.set (3 * fid) a).set (3 * fid + 1) b).set (3 * fid + 2) c).length = 3 * m := by
    simp [hlen]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : f' = fid
    · subst h; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_self]; simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : f' = fid
    · subst h; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : f' = fid
    · subst h; rw [List.getElem_set_self]; simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]

theorem multiFanPoolInsertProg_meetsPriv {w : ℕ} {p : Program} {f fFanIns : ℕ}
    (hp : p.procs[f]? = some (multiFanPoolInsertProg fFanIns))
    (hFanIns : MeetsPriv w p fFanIns
      ((fanPoolInsertSpec w).withCost fun x _ => 195 * x.2.2.2.2.2.2.2.2.1.leaves.length + 470)) :
    MeetsPriv w p f ((multiFanPoolInsertSpec w).withCost fun x _ =>
      195 * x.F.leaves.length + 540) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hFanIns' := hFanIns isPriv
  sep_enter x with hvalid hdisj hcard hsum hvs hes hps hbuf
  sep_words
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.cfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.cfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hW : FanPoolWordOk w x.cfg := by assumption
  have hF_not_mem : x.F ∉ x.ℱ := fun hm =>
    hdisj x.F hm x.F.center (by simp [MultiVizingFan.vertices]) (by simp [MultiVizingFan.vertices])
  have hdisj_pool : ∀ P ∈ poolSet x.ℱ, (toPoolFan x.F).VertexDisjoint P := by
    intro P hP
    simp only [poolSet, Finset.mem_image] at hP
    obtain ⟨F', hF', rfl⟩ := hP
    exact (toPoolFan_vertexDisjoint_iff x.F F').mpr (hdisj F' hF')
  have hcard_pool : (poolSet x.ℱ).card < x.cfg.m := by
    rw [poolSet_card_eq hM.fans_disj]; exact hcard
  have hsum_pool : (∑ P ∈ poolSet x.ℱ, P.leaves.length) + (toPoolFan x.F).leaves.length ≤ 2 * x.cfg.m := by
    rw [sum_leaves_poolSet hM.fans_disj, toPoolFan_leaves_length]; exact hsum
  have hbuf_pool : ∀ (i : ℕ) (hi : i < (toPoolFan x.F).leaves.length),
      x.vsL.getD i 0 = (toPoolFan x.F).leaves[i].vertex ∧
      x.esL.getD i 0 = (toPoolFan x.F).leaves[i].edge ∧
      x.psL.getD i 0 = (toPoolFan x.F).leaves[i].color := by
    intro i hi
    have hi' : i < x.F.leaves.length := by simpa using hi
    simpa [toPoolFan] using hbuf i hi'
  have hlen_pool : (toPoolFan x.F).leaves.length = x.F.leaves.length := toPoolFan_leaves_length x.F
  have hvs' : (toPoolFan x.F).leaves.length ≤ x.vsL.length := by omega
  have hes' : (toPoolFan x.F).leaves.length ≤ x.esL.length := by omega
  have hps' : (toPoolFan x.F).leaves.length ≤ x.psL.length := by omega
  sep_step from (x.cfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb,
      toPoolFan x.F, x.vsL, x.esL, x.psL)
  have hfid_lt : fid < x.cfg.m := by assumption
  have hpool_none : poolMap x.fanMap fid = none := by assumption
  have hfan_none : x.fanMap fid = none := by
    cases h : x.fanMap fid with
    | none => rfl
    | some F' => simp [poolMap, h] at hpool_none
  have h3_lt : 3 < 2 ^ w := by have := hW.hdr_lt; omega
  have hmeta_len : metaL.length = 3 * x.cfg.m := hM.metaL_len
  have hoff_lt : 3 * fid < 2 ^ w := by have := hW.rec_lt; omega
  sep_step
  sep_step
  sep_step
  sep_step
  have hdisj' : MultiFansVertexDisjoint (insert x.F x.ℱ) := by
    intro F₁ h1 F₂ h2 hne
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdisj F₂ h2'
    · exact (hdisj F₁ h1').symm
    · exact hM.fans_disj F₁ h1' F₂ h2' hne
  have hM' : MultiMetaInv x.cfg (insert x.F x.ℱ) (Function.update x.fanMap fid (some x.F))
      (Function.update x.fMeta x.F (x.vizingCol, x.repeatIdx, x.isTriv))
      (Function.update x.pref x.F []) (Function.update pPref (toPoolFan x.F) [])
      (((metaL.set (3 * fid) x.vizingCol).set (3 * fid + 1) x.repeatIdx).set (3 * fid + 2) x.isTriv) := by
    refine
      { fans_disj := hdisj'
        pref_eq := fun F hF => by
          rcases Finset.mem_insert.mp hF with rfl | hF'
          · simp
          · have hne : F ≠ x.F := fun h => hF_not_mem (h ▸ hF')
            have hne_p : toPoolFan F ≠ toPoolFan x.F := fun h =>
              hne (toPoolFan_inj_of_disj hdisj' (Finset.mem_insert_of_mem hF')
                (Finset.mem_insert_self _ _) h)
            rw [Function.update_of_ne hne_p, Function.update_of_ne hne]
            exact hM.pref_eq F hF'
        F_mem_fan := fun F hF => by
          rcases Finset.mem_insert.mp hF with rfl | hF'
          · exact ⟨fid, hfid_lt, by simp⟩
          · obtain ⟨j, hj, hjm⟩ := hM.F_mem_fan F hF'
            have hne : j ≠ fid := fun h => by rw [h, hfan_none] at hjm; cases hjm
            exact ⟨j, hj, by rw [Function.update_of_ne hne]; exact hjm⟩
        fan_mem_F := fun j F hj => by
          by_cases h : j = fid
          · subst h; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
            exact ⟨Finset.mem_insert_self _ _, hfid_lt⟩
          · rw [Function.update_of_ne h] at hj
            obtain ⟨h1, h2⟩ := hM.fan_mem_F j F hj
            exact ⟨Finset.mem_insert_of_mem h1, h2⟩
        fan_inj := fun j₁ j₂ F h1 h2 => by
          by_cases hj1 : j₁ = fid <;> by_cases hj2 : j₂ = fid
          · omega
          · subst hj1; simp only [Function.update_self, Option.some.injEq] at h1; subst h1
            rw [Function.update_of_ne hj2] at h2
            exact absurd (hM.fan_mem_F j₂ x.F h2).1 hF_not_mem
          · subst hj2; simp only [Function.update_self, Option.some.injEq] at h2; subst h2
            rw [Function.update_of_ne hj1] at h1
            exact absurd (hM.fan_mem_F j₁ x.F h1).1 hF_not_mem
          · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
            exact hM.fan_inj j₁ j₂ F h1 h2
        metaL_len := by simp [hmeta_len]
        meta_live := fun j hj F hF => by
          have hset := set_meta_3 hmeta_len hfid_lt j hj (a := x.vizingCol) (b := x.repeatIdx)
            (c := x.isTriv)
          by_cases h : j = fid
          · subst h; simp only [Function.update_self, Option.some.injEq] at hF; subst hF
            simpa using hset
          · rw [Function.update_of_ne h] at hF
            have hneF : F ≠ x.F := fun he => hF_not_mem (he ▸ (hM.fan_mem_F j F hF).1)
            rw [Function.update_of_ne hneF]
            simp only [h, ↓reduceIte] at hset
            rw [hset.1, hset.2.1, hset.2.2]
            exact hM.meta_live j hj F hF
        meta_zero := fun j hj hnone => by
          have hne : j ≠ fid := fun h => by subst h; simp at hnone
          rw [Function.update_of_ne hne] at hnone
          have hset := set_meta_3 hmeta_len hfid_lt j hj (a := x.vizingCol) (b := x.repeatIdx)
            (c := x.isTriv)
          simp only [hne, ↓reduceIte] at hset
          rw [hset.1, hset.2.1, hset.2.2]
          exact hM.meta_zero j hj hnone }
  rw [← poolSet_insert, ← poolMap_update_some, hlen_pool]
  sep_apply multiFanPoolDS_intro hM'
  sep_step

/-! ### `multiFanPoolDeleteProg`: delete a multigraph fan and zero its 3-word metadata -/

/-- Delete fan `fid` (whose prefix path is empty) from `FanPool` and zero `metaBuf[3*fid..3*fid+2]`. -/
wram_def multiFanPoolDeleteProg (fFanDel : ℕ) (fpH, metaBuf, fid) {
  d := fFanDel(fpH, fid)
  off := 3 * fid
  mem[metaBuf + off] := 0
  mem[metaBuf + off + 1] := 0
  mem[metaBuf + off + 2] := 0
  return 0
}

/-- Specification of `multiFanPoolDeleteProg`. -/
def multiFanPoolDeleteSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (MultiVizingFan ℕ ℕ) ×
      (ℕ → Option (MultiVizingFan ℕ ℕ)) × (MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) ×
      (MultiVizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ × MultiVizingFan ℕ ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, fMeta, pref, S, fb, lb, F) args =>
    ⨆ (fpH : ℕ) (metaBuf : ℕ) (fid : ℕ),
      ⌜args = [fpH, metaBuf, fid] ∧
        fid < cfg.m ∧ fanMap fid = some F ∧ pref F = []⌝ *
      multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, fMeta, pref, S, fb, lb, F) args r =>
    ⨆ (fpH : ℕ) (metaBuf : ℕ) (fid : ℕ),
      ⌜args = [fpH, metaBuf, fid] ∧ r = 0⌝ *
      multiFanPoolDS w fpH metaBuf cfg G (ℱ.erase F) (Function.update fanMap fid none) fMeta pref S
        fb lb

theorem multiFanPoolDeleteProg_meetsPriv {w : ℕ} {p : Program} {f fFanDel : ℕ}
    (hp : p.procs[f]? = some (multiFanPoolDeleteProg fFanDel))
    (hFanDel : MeetsPriv w p fFanDel
      ((fanPoolDeleteSpec w).withCost fun x _ => 125 * x.2.2.2.2.2.2.2.2.leaves.length + 450)) :
    MeetsPriv w p f ((multiFanPoolDeleteSpec w).withCost fun x _ =>
      125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hFanDel' := hFanDel isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, fMeta, pref, S, fb, lb, F⟩ with hfid_lt hFmap hpref0
  sep_words
  sep_apply multiFanPoolDS_eq w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb lb
  have hM : MultiMetaInv cfg ℱ fanMap fMeta pref pPref metaL := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hF_mem : F ∈ ℱ := (hM.fan_mem_F fid F hFmap).1
  have hpool_map : poolMap fanMap fid = some (toPoolFan F) := by simp [poolMap, hFmap]
  have hppref0 : pPref (toPoolFan F) = [] := by rw [hM.pref_eq F hF_mem, hpref0]
  sep_step from (cfg, G, poolSet ℱ, poolMap fanMap, pPref, S, fb, lb, toPoolFan F)
  have h3_lt : 3 < 2 ^ w := by have := hW.hdr_lt; omega
  have hmeta_len : metaL.length = 3 * cfg.m := hM.metaL_len
  have hoff_lt : 3 * fid < 2 ^ w := by have := hW.rec_lt; omega
  sep_step
  sep_step
  sep_step
  sep_step
  have hM' : MultiMetaInv cfg (ℱ.erase F) (Function.update fanMap fid none) fMeta pref pPref
      (((metaL.set (3 * fid) 0).set (3 * fid + 1) 0).set (3 * fid + 2) 0) := by
    refine
      { fans_disj := fun F₁ h1 F₂ h2 hne =>
          hM.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
        pref_eq := fun F' hF' => hM.pref_eq F' (Finset.mem_of_mem_erase hF')
        F_mem_fan := fun F' hF' => by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hF'
          obtain ⟨j, hj, hjm⟩ := hM.F_mem_fan F' hmem
          have hjne : j ≠ fid := fun h => hne (Option.some.inj (hjm.symm.trans (h ▸ hFmap)))
          exact ⟨j, hj, by rw [Function.update_of_ne hjne]; exact hjm⟩
        fan_mem_F := fun j F' hj => by
          have hjne : j ≠ fid := fun h => by subst h; simp at hj
          rw [Function.update_of_ne hjne] at hj
          obtain ⟨hmem, hlt⟩ := hM.fan_mem_F j F' hj
          have hneF : F' ≠ F := fun h => hjne (hM.fan_inj j fid F (h ▸ hj) hFmap)
          exact ⟨Finset.mem_erase.mpr ⟨hneF, hmem⟩, hlt⟩
        fan_inj := fun j₁ j₂ F' h1 h2 => by
          have h1n : j₁ ≠ fid := fun h => by subst h; simp at h1
          have h2n : j₂ ≠ fid := fun h => by subst h; simp at h2
          rw [Function.update_of_ne h1n] at h1; rw [Function.update_of_ne h2n] at h2
          exact hM.fan_inj j₁ j₂ F' h1 h2
        metaL_len := by simp [hmeta_len]
        meta_live := fun j hj F' hF' => by
          have hjne : j ≠ fid := fun h => by subst h; simp at hF'
          rw [Function.update_of_ne hjne] at hF'
          have hset := set_meta_3 hmeta_len hfid_lt j hj (a := 0) (b := 0) (c := 0)
          simp only [hjne, ↓reduceIte] at hset
          rw [hset.1, hset.2.1, hset.2.2]
          exact hM.meta_live j hj F' hF'
        meta_zero := fun j hj hnone => by
          have hset := set_meta_3 hmeta_len hfid_lt j hj (a := 0) (b := 0) (c := 0)
          by_cases h : j = fid
          · subst h; simpa using hset
          · rw [Function.update_of_ne h] at hnone
            simp only [h, ↓reduceIte] at hset
            rw [hset.1, hset.2.1, hset.2.2]
            exact hM.meta_zero j hj hnone }
  rw [← poolSet_erase hM.fans_disj hF_mem, ← poolMap_update_none]
  sep_apply multiFanPoolDS_intro hM'
  sep_step
  simp only [toPoolFan_leaves_length]; omega

/-! ### `multiFanReadMetaProg`: `O(1)` read of `(vizingCol, repeatIdx, isTriv)` -/

/-- Read metadata field `fld ∈ {0, 1, 2}` of fan slot `fid` from `metaBuf`. -/
wram_def multiFanReadMetaProg (metaBuf, fid, fld) {
  v := mem[metaBuf + 3 * fid + fld]
  return v
}

/-- Specification of `multiFanReadMetaProg`. -/
def multiFanReadMetaSpec (w : ℕ) :
    Spec (ℕ × FanPoolCfg × EdgeGraph ℕ ℕ × Finset (MultiVizingFan ℕ ℕ) ×
      (ℕ → Option (MultiVizingFan ℕ ℕ)) × (MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) ×
      (MultiVizingFan ℕ ℕ → List ℕ) × Finset ℕ × ℕ × ℕ × MultiVizingFan ℕ ℕ × ℕ) where
  pre := fun (fpH, cfg, G, ℱ, fanMap, fMeta, pref, S, fb, lb, F, fld) args =>
    ⨆ (metaBuf : ℕ) (fid : ℕ),
      ⌜args = [metaBuf, fid, fld] ∧
        fid < cfg.m ∧ fanMap fid = some F ∧ fld < 3⌝ *
      multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb lb
  post := fun (fpH, cfg, G, ℱ, fanMap, fMeta, pref, S, fb, lb, F, fld) args r =>
    ⨆ (metaBuf : ℕ) (fid : ℕ),
      ⌜args = [metaBuf, fid, fld] ∧
        r = (if fld = 0 then (fMeta F).1 else if fld = 1 then (fMeta F).2.1 else (fMeta F).2.2)⌝ *
      multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb lb

theorem multiFanReadMetaProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some multiFanReadMetaProg) :
    MeetsPriv w p f ((multiFanReadMetaSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨fpH, cfg, G, ℱ, fanMap, fMeta, pref, S, fb, lb, F, fld⟩ with hfid_lt hFmap hfld
  sep_words
  sep_apply multiFanPoolDS_eq w fpH metaBuf cfg G ℱ fanMap fMeta pref S fb lb
  have hM : MultiMetaInv cfg ℱ fanMap fMeta pref pPref metaL := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have h3_lt : 3 < 2 ^ w := by have := hW.hdr_lt; omega
  have hmeta_len : metaL.length = 3 * cfg.m := hM.metaL_len
  have hml := hM.meta_live fid hfid_lt F hFmap
  have hv_eq : metaL[3 * fid + fld]'(by omega) =
      (if fld = 0 then (fMeta F).1 else if fld = 1 then (fMeta F).2.1 else (fMeta F).2.2) := by
    have hget : metaL[3 * fid + fld]'(by omega) = metaL.getD (3 * fid + fld) 0 :=
      (List.getD_eq_getElem metaL 0 (by omega)).symm
    rw [hget]
    rcases (by omega : fld = 0 ∨ fld = 1 ∨ fld = 2) with rfl | rfl | rfl
    · simpa using hml.1
    · simpa using hml.2.1
    · simpa using hml.2.2
  sep_step
  rw [hv_eq] at hv
  sep_apply multiFanPoolDS_intro hM
  sep_step

/-- Congruence of `multiFanPoolDS` in the prefix map `pref`: if two prefix maps agree on all live
fans `F ∈ ℱ`, they denote the exact same `multiFanPoolDS` assertion (allowing `Prune-Vizing-Fans`'s
`∀ F ∈ ℱ, pref F = []` output to feed `Reduce-U-Edges`'s `fun _ => []` precondition directly). -/
theorem multiFanPoolDS_pref_congr {w fpH metaBuf : ℕ} {cfg : FanPoolCfg}
    {G : EdgeGraph ℕ ℕ} {ℱ : Finset (MultiVizingFan ℕ ℕ)}
    {fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {pref₁ pref₂ : MultiVizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fb lb : ℕ}
    (hag : ∀ F ∈ ℱ, pref₁ F = pref₂ F) :
    multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref₁ S fb lb =
      multiFanPoolDS w fpH metaBuf cfg G ℱ fanMap fMeta pref₂ S fb lb := by
  unfold multiFanPoolDS
  congr 1; funext pPref
  congr 1; funext metaL
  congr 1; congr 1; congr 1
  ext
  constructor <;> intro hM
  · exact { hM with pref_eq := fun F hF => (hM.pref_eq F hF).trans (hag F hF) }
  · exact { hM with pref_eq := fun F hF => (hM.pref_eq F hF).trans (hag F hF).symm }

end Vizing.MultiConstructProg
