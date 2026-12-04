module

public import Vizing.DS9.ColoringDef
public import Vizing.DS.IdxSetBasic
public import Vizing.ConstructUFans.UpdatePath

/-!
# Section 7 `FanPool` and `PathS`: representation, layout, and pure invariants

Defines the linear-space data structure shared by `Prune-Vizing-Fans` (Section 7.1) and
`Reduce-U-Edges` / `Update-Path` (Section 7.2):

* `FanPoolCfg`: fixed memory layout (`17`-word header at `fpH`, `12 * m` fan records, `m` fan
  free-ID stack, `8 * m` recycled singly-linked leaf pool for `2 * m` nodes, `2 * m` leaf
  free-node stack, `2 * m + 2` `idxSet` `activeFans`, `2 * n` reusable zeroed vertex-to-fan
  arrays `vFanId`/`vFanPos`, and `4 * m` edge-indexed prefix-path arrays
  `edgeFan`/`edgeFromV`/`edgePrevE`/`edgeNextE`).
* `FanPoolInv`: pure invariant connecting all arrays, the live slot bijection `fanMap`, the
  active fan set `ℱ`, the singly-linked leaf node lists `nodes`, the vertex-to-fan maps, and the
  edge-disjoint prefix paths `pref` / `S`.
* `fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound` and `fanPoolFree fpH cfg`:
  separation-logic assertions for the live and zeroed states, with `Affine`, `NoDebt`, and
  `AtomWords` instances and `eq`/`intro` lemmas.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.Sec7Prog

/-! ### Layout configuration and word-size bounds -/

/-- Fixed memory layout of `FanPool` + `PathS` (all addresses fixed at initialization). -/
structure FanPoolCfg where
  n : ℕ
  m : ℕ
  fanRec : ℕ       -- `12 * m` words (`12` words per fan slot)
  fanFree : ℕ      -- `m` words (free fan-slot stack)
  leafPool : ℕ     -- `8 * m` words (`4` words per node, capacity `2 * m` nodes)
  leafFree : ℕ     -- `2 * m` words (free leaf-node stack)
  activeFans : ℕ   -- `2 * m + 2` words (`idxSet` of live fan slot IDs)
  vFanId : ℕ       -- `n` words (reusable zeroed: `fid + 1` or `0`)
  vFanPos : ℕ      -- `n` words (reusable zeroed: `0` for center/absent, `q + 1` for leaf `q`)
  edgeFan : ℕ      -- `m` words (`fid + 1` if `e ∈ P_F`, else `0`)
  edgeFromV : ℕ    -- `m` words (start vertex `x` of `e` along `P_F`, else `0`)
  edgePrevE : ℕ    -- `m` words (previous edge `+ 1` on `P_F`, else `0`)
  edgeNextE : ℕ    -- `m` words (next edge `+ 1` on `P_F`, else `0`)

/-- The 17-word header stored at `fpH .. fpH + 16`. -/
def FanPoolCfg.header (cfg : FanPoolCfg)
    (fanFresh fanFreeTop leafFresh leafFreeTop : ℕ) : List ℕ :=
  [cfg.n, cfg.m, fanFresh, fanFreeTop, leafFresh, leafFreeTop,
   cfg.fanRec, cfg.fanFree, cfg.leafPool, cfg.leafFree, cfg.activeFans,
   cfg.vFanId, cfg.vFanPos, cfg.edgeFan, cfg.edgeFromV, cfg.edgePrevE, cfg.edgeNextE]

@[simp, sep_len] theorem FanPoolCfg.header_length (cfg : FanPoolCfg)
    (fanFresh fanFreeTop leafFresh leafFreeTop : ℕ) :
    (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop).length = 17 := rfl

/-- Word-size preconditions for `FanPool`: all offsets (`12 * m`, `8 * m`, `2 * m + 2`), vertex
indices (`n`), and header indices (`17`) fit in `w`-bit words. -/
structure FanPoolWordOk (w : ℕ) (cfg : FanPoolCfg) : Prop where
  m_pos : 1 ≤ cfg.m
  rec_lt : 12 * cfg.m + 2 < 2 ^ w
  n_lt : cfg.n < 2 ^ w
  hdr_lt : 17 < 2 ^ w

/-! ### Record encoding and active slot set -/

/-- Set of live fan slot IDs in `{0, …, m - 1}`. -/
def liveFanIds (m : ℕ) (fanMap : ℕ → Option (VizingFan ℕ ℕ)) : Finset ℕ :=
  (Finset.range m).filter fun fid => (fanMap fid).isSome

@[simp] theorem mem_liveFanIds {m : ℕ} {fanMap : ℕ → Option (VizingFan ℕ ℕ)} {fid : ℕ} :
    fid ∈ liveFanIds m fanMap ↔ fid < m ∧ ∃ F, fanMap fid = some F := by
  simp only [liveFanIds, Finset.mem_filter, Finset.mem_range, Option.isSome_iff_exists]

/-- 12-word memory encoding of a fan slot `fid`. -/
def fanRecWords (G : EdgeGraph ℕ ℕ) (headNode : ℕ) (P : List ℕ) :
    Option (VizingFan ℕ ℕ) → List ℕ
  | none => List.replicate 12 0
  | some F =>
    let firstV := match F.leaves with | [] => 0 | l :: _ => l.vertex
    let firstE := match F.leaves with | [] => 0 | l :: _ => l.edge
    let pFirst := match P.head? with | none => 0 | some e => e + 1
    let pLast := match P.getLast? with | none => 0 | some e => e + 1
    [1, F.center, F.prime, F.leaves.length, headNode, firstV, firstE,
     F.lastColor, P.length, pathEnd G F.center P, pFirst, pLast]

@[simp, sep_len] theorem fanRecWords_length (G : EdgeGraph ℕ ℕ) (headNode : ℕ) (P : List ℕ)
    (o : Option (VizingFan ℕ ℕ)) : (fanRecWords G headNode P o).length = 12 := by
  cases o <;> rfl

/-- Validity of a Vizing fan's structural fields for storage in `FanPool` (nonempty, distinct
vertices all `< n`, edges all `< m`). -/
def FanPoolValidFan (cfg : FanPoolCfg) (F : VizingFan ℕ ℕ) : Prop :=
  F.leaves ≠ [] ∧
  F.vertices.Nodup ∧
  (∀ v ∈ F.vertices, v < cfg.n) ∧
  (∀ l ∈ F.leaves, l.edge < cfg.m)

theorem FanPoolValidFan.of_isVizingFan {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ : ℕ → Option ℕ} {F : VizingFan ℕ ℕ}
    (hE : G.edges = Finset.range cfg.m)
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n)
    (hF : G.IsVizingFan κ χ F) : FanPoolValidFan cfg F := by
  have hne : F.leaves ≠ [] := hF.nonempty
  have hnd : F.vertices.Nodup := by
    rw [VizingFan.vertices, List.nodup_cons]
    exact ⟨hF.center_not_mem, hF.leaves_nodup⟩
  have hv_lt : ∀ v ∈ F.vertices, v < cfg.n := by
    intro v hv
    rw [VizingFan.vertices, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have h0 := hF.leaf_edges_mem (F.leaves[0]'(List.length_pos_iff.mpr hne))
        (List.getElem_mem (List.length_pos_iff.mpr hne))
      exact hends _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
    · rw [VizingFan.leafVertices, List.mem_map] at hv
      obtain ⟨l, hl, rfl⟩ := hv
      have hle := hF.leaf_edges_mem l hl
      exact hends _ hle.1 _ (hle.2 ▸ Sym2.mem_mk_right _ _)
  have he_lt : ∀ l ∈ F.leaves, l.edge < cfg.m := fun l hl => by
    have hmem := (hF.leaf_edges_mem l hl).1
    rw [hE] at hmem
    exact Finset.mem_range.mp hmem
  exact ⟨hne, hnd, hv_lt, he_lt⟩

/-! ### Full pure invariant `FanPoolInv` -/

/-- Pure invariant of `FanPool` + `PathS` relating raw memory arrays, the live slot map `fanMap`,
active fan set `ℱ`, leaf-node lists `nodes`, and prefix paths `pref` / `S`. -/
structure FanPoolInv (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (VizingFan ℕ ℕ)) (fanMap : ℕ → Option (VizingFan ℕ ℕ))
    (pref : VizingFan ℕ ℕ → List ℕ) (S : Finset ℕ)
    (fanFresh fanFreeTop leafFresh leafFreeTop : ℕ)
    (fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ)
    (nodes : ℕ → List ℕ) : Prop where
  edges_eq : G.edges = Finset.range cfg.m
  -- Structural validity & vertex disjointness of `ℱ`
  fans_valid : ∀ F ∈ ℱ, FanPoolValidFan cfg F
  fans_disj : FansVertexDisjoint ℱ
  -- Bijection between live slots `< fanFresh ≤ m` and `ℱ`
  fanFresh_le : fanFresh ≤ cfg.m
  fanFreeTop_le : fanFreeTop ≤ fanFresh
  fan_ge_fresh : ∀ fid ≥ fanFresh, fanMap fid = none
  fan_mem_F : ∀ fid F, fanMap fid = some F → F ∈ ℱ
  F_mem_fan : ∀ F ∈ ℱ, ∃ fid < fanFresh, fanMap fid = some F
  fan_inj : ∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂
  -- `fanFree` stack tracks exactly the `none` fan slots `< fanFresh`
  fanFreeL_len : fanFreeL.length = cfg.m
  fanFree_nodup : (fanFreeL.take fanFreeTop).Nodup
  fanFree_mem_iff : ∀ fid, fid ∈ fanFreeL.take fanFreeTop ↔ fid < fanFresh ∧ fanMap fid = none
  fanFree_zero : ∀ k, fanFreeTop ≤ k → k < cfg.m → fanFreeL.getD k 0 = 0
  -- Leaf node pool (`2 * m` nodes, `4` words each) and `leafFree` stack
  leafFresh_le : leafFresh ≤ 2 * cfg.m
  leafFreeTop_le : leafFreeTop ≤ leafFresh
  leafFreeL_len : leafFreeL.length = 2 * cfg.m
  leafFree_nodup : (leafFreeL.take leafFreeTop).Nodup
  leafFree_zero : ∀ k, leafFreeTop ≤ k → k < 2 * cfg.m → leafFreeL.getD k 0 = 0
  nodes_none : ∀ fid, fanMap fid = none → nodes fid = []
  nodes_len : ∀ fid F, fanMap fid = some F → (nodes fid).length = F.leaves.length
  nodes_lt : ∀ fid < cfg.m, ∀ nid ∈ nodes fid, nid < leafFresh
  nodes_nodup : ∀ fid < cfg.m, (nodes fid).Nodup
  nodes_disj : ∀ fid₁ < cfg.m, ∀ fid₂ < cfg.m, fid₁ ≠ fid₂ →
    ∀ nid, nid ∈ nodes fid₁ → nid ∉ nodes fid₂
  leafFree_mem_iff : ∀ nid, nid ∈ leafFreeL.take leafFreeTop ↔
    nid < leafFresh ∧ ∀ fid < cfg.m, nid ∉ nodes fid
  leafPoolL_len : leafPoolL.length = 8 * cfg.m
  leafPool_live : ∀ fid < cfg.m, ∀ F, fanMap fid = some F →
    ∀ (i : ℕ) (hi : i < F.leaves.length),
      let nid := (nodes fid).getD i 0
      leafPoolL.getD (4 * nid) 0 = F.leaves[i].vertex ∧
      leafPoolL.getD (4 * nid + 1) 0 = F.leaves[i].edge ∧
      leafPoolL.getD (4 * nid + 2) 0 = F.leaves[i].color ∧
      leafPoolL.getD (4 * nid + 3) 0 =
        if i + 1 < F.leaves.length then (nodes fid).getD (i + 1) 0 + 1 else 0
  leafPool_zero : ∀ nid < 2 * cfg.m, (∀ fid < cfg.m, nid ∉ nodes fid) →
    ∀ j < 4, leafPoolL.getD (4 * nid + j) 0 = 0
  -- `fanRec` array (`12 * m` words)
  fanRecL_len : fanRecL.length = 12 * cfg.m
  fanRecL_eq : ∀ fid < cfg.m, ∀ j < 12,
    fanRecL.getD (12 * fid + j) 0 =
      (fanRecWords G ((nodes fid).headD 0 + 1)
        (match fanMap fid with | none => [] | some F => pref F) (fanMap fid)).getD j 0
  -- Vertex-to-fan arrays `vFanId`, `vFanPos` (`n` words each)
  vFanIdL_len : vFanIdL.length = cfg.n
  vFanPosL_len : vFanPosL.length = cfg.n
  vFan_center : ∀ fid < cfg.m, ∀ F, fanMap fid = some F →
    vFanIdL.getD F.center 0 = fid + 1 ∧ vFanPosL.getD F.center 0 = 0
  vFan_leaf : ∀ fid < cfg.m, ∀ F, fanMap fid = some F →
    ∀ (q : ℕ) (hq : q < F.leaves.length),
      vFanIdL.getD F.leaves[q].vertex 0 = fid + 1 ∧
      vFanPosL.getD F.leaves[q].vertex 0 = q + 1
  vFan_zero : ∀ x < cfg.n, (∀ F ∈ ℱ, x ∉ F.vertices) →
    vFanIdL.getD x 0 = 0 ∧ vFanPosL.getD x 0 = 0
  -- Prefix paths `pref` and edge-indexed `S` arrays (`m` words each)
  S_eq : S = ℱ.biUnion fun F => (pref F).toFinset
  pref_edges : ∀ F ∈ ℱ, ∀ e ∈ pref F, e < cfg.m
  pref_nodup : ∀ F ∈ ℱ, (pref F).Nodup
  pref_walk : ∀ F ∈ ℱ, G.WalkVertices (pref F) (walkVerticesFrom G F.center (pref F))
  pref_disj : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Disjoint (pref F₁).toFinset (pref F₂).toFinset
  edgeFanL_len : edgeFanL.length = cfg.m
  edgeFromVL_len : edgeFromVL.length = cfg.m
  edgePrevEL_len : edgePrevEL.length = cfg.m
  edgeNextEL_len : edgeNextEL.length = cfg.m
  edge_live : ∀ fid < cfg.m, ∀ F, fanMap fid = some F →
    ∀ (k : ℕ) (hk : k < (pref F).length),
      let e := (pref F)[k]
      edgeFanL.getD e 0 = fid + 1 ∧
      edgeFromVL.getD e 0 = (walkVerticesFrom G F.center (pref F)).getD k 0 ∧
      edgePrevEL.getD e 0 = (if hk0 : 0 < k then (pref F)[k - 1]'(by omega) + 1 else 0) ∧
      edgeNextEL.getD e 0 =
        (if hk1 : k + 1 < (pref F).length then (pref F)[k + 1]'hk1 + 1 else 0)
  edge_zero : ∀ e < cfg.m, e ∉ S →
    edgeFanL.getD e 0 = 0 ∧ edgeFromVL.getD e 0 = 0 ∧
    edgePrevEL.getD e 0 = 0 ∧ edgeNextEL.getD e 0 = 0

/-! ### Basic pure properties of `FanPoolInv` -/

theorem FanPoolInv.empty {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    (hE : G.edges = Finset.range cfg.m) :
    FanPoolInv cfg G ∅ (fun _ => none) (fun _ => []) ∅ 0 0 0 0
      (List.replicate (12 * cfg.m) 0) (List.replicate cfg.m 0)
      (List.replicate (8 * cfg.m) 0) (List.replicate (2 * cfg.m) 0)
      (List.replicate cfg.n 0) (List.replicate cfg.n 0)
      (List.replicate cfg.m 0) (List.replicate cfg.m 0)
      (List.replicate cfg.m 0) (List.replicate cfg.m 0) (fun _ => []) := by
  refine
    { edges_eq := hE
      fans_valid := fun _ h => absurd h (Finset.notMem_empty _)
      fans_disj := fun _ h => absurd h (Finset.notMem_empty _)
      fanFresh_le := Nat.zero_le _
      fanFreeTop_le := le_rfl
      fan_ge_fresh := fun _ _ => rfl
      fan_mem_F := fun _ _ h => by cases h
      F_mem_fan := fun _ h => absurd h (Finset.notMem_empty _)
      fan_inj := fun _ _ _ h => by cases h
      fanFreeL_len := by simp
      fanFree_nodup := by simp
      fanFree_mem_iff := fun _ => by simp
      fanFree_zero := fun k _ hk => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      leafFresh_le := Nat.zero_le _
      leafFreeTop_le := le_rfl
      leafFreeL_len := by simp
      leafFree_nodup := by simp
      leafFree_zero := fun k _ hk => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      nodes_none := fun _ _ => rfl
      nodes_len := fun _ _ h => by cases h
      nodes_lt := fun _ _ _ h => by simp at h
      nodes_nodup := fun _ _ => List.nodup_nil
      nodes_disj := fun _ _ _ _ _ _ h => by simp at h
      leafFree_mem_iff := fun _ => by simp
      leafPoolL_len := by simp
      leafPool_live := fun _ _ _ h => by cases h
      leafPool_zero := fun nid hnid _ j hj => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      fanRecL_len := by simp
      fanRecL_eq := fun fid hfid j hj => by
        dsimp only [fanRecWords]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_replicate, List.getElem_replicate]
      vFanIdL_len := by simp
      vFanPosL_len := by simp
      vFan_center := fun _ _ _ h => by cases h
      vFan_leaf := fun _ _ _ h => by cases h
      vFan_zero := fun x hx _ => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]; exact ⟨rfl, rfl⟩
      S_eq := by simp
      pref_edges := fun _ h => absurd h (Finset.notMem_empty _)
      pref_nodup := fun _ h => absurd h (Finset.notMem_empty _)
      pref_walk := fun _ h => absurd h (Finset.notMem_empty _)
      pref_disj := fun _ h => absurd h (Finset.notMem_empty _)
      edgeFanL_len := by simp
      edgeFromVL_len := by simp
      edgePrevEL_len := by simp
      edgeNextEL_len := by simp
      edge_live := fun _ _ _ h => by cases h
      edge_zero := fun e he _ => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
        exact ⟨rfl, rfl, rfl, rfl⟩ }

theorem FanPoolInv.card_liveFanIds_eq {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes) :
    (liveFanIds cfg.m fanMap).card = ℱ.card := by
  refine Finset.card_bij (fun fid _ => (fanMap fid).getD ⟨0, 0, []⟩) ?_ ?_ ?_
  · intro fid hfid
    obtain ⟨_, F, hF⟩ := mem_liveFanIds.mp hfid
    simpa [hF] using hI.fan_mem_F fid F hF
  · intro fid₁ h1 fid₂ h2 heq
    obtain ⟨_, F₁, hF₁⟩ := mem_liveFanIds.mp h1
    obtain ⟨_, F₂, hF₂⟩ := mem_liveFanIds.mp h2
    simp only [hF₁, hF₂, Option.getD_some] at heq
    subst heq; exact hI.fan_inj fid₁ fid₂ F₁ hF₁ hF₂
  · intro F hF
    obtain ⟨fid, hfid, hm⟩ := hI.F_mem_fan F hF
    exact ⟨fid, mem_liveFanIds.mpr ⟨by have := hI.fanFresh_le; omega, F, hm⟩, by simp [hm]⟩

theorem FanPoolInv.card_add_fanFreeTop {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes) :
    ℱ.card + fanFreeTop = fanFresh := by
  have h1 : (liveFanIds cfg.m fanMap).card = ℱ.card := hI.card_liveFanIds_eq
  have h2 : (fanFreeL.take fanFreeTop).toFinset.card = fanFreeTop := by
    rw [List.toFinset_card_of_nodup hI.fanFree_nodup, List.length_take]
    have := hI.fanFreeL_len; have := hI.fanFreeTop_le; have := hI.fanFresh_le; omega
  have hdisj : Disjoint (liveFanIds cfg.m fanMap) (fanFreeL.take fanFreeTop).toFinset := by
    rw [Finset.disjoint_left]
    intro fid hfid hfree
    obtain ⟨_, F, hF⟩ := mem_liveFanIds.mp hfid
    have hnone := (hI.fanFree_mem_iff fid).mp (List.mem_toFinset.mp hfree)
    rw [hF] at hnone; cases hnone.2
  have hunion : liveFanIds cfg.m fanMap ∪ (fanFreeL.take fanFreeTop).toFinset =
      Finset.range fanFresh := by
    ext fid
    simp only [Finset.mem_union, mem_liveFanIds, List.mem_toFinset, hI.fanFree_mem_iff,
      Finset.mem_range]
    constructor
    · rintro (⟨_, F, hF⟩ | ⟨hlt, _⟩)
      · by_contra hge; rw [hI.fan_ge_fresh fid (by omega)] at hF; cases hF
      · exact hlt
    · intro hlt
      cases hm : fanMap fid with
      | none => exact Or.inr ⟨hlt, rfl⟩
      | some F => exact Or.inl ⟨by have := hI.fanFresh_le; omega, F, rfl⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, h1, h2] at hcard
  exact hcard.symm

theorem FanPoolInv.sum_leaves_add_leafFreeTop {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes) :
    (∑ F ∈ ℱ, F.leaves.length) + leafFreeTop = leafFresh := by
  let liveNodes : Finset ℕ := (liveFanIds cfg.m fanMap).biUnion fun fid => (nodes fid).toFinset
  have hlive_card : liveNodes.card = ∑ F ∈ ℱ, F.leaves.length := by
    rw [Finset.card_biUnion]
    · have h1 : ∑ fid ∈ liveFanIds cfg.m fanMap, (nodes fid).toFinset.card =
          ∑ fid ∈ liveFanIds cfg.m fanMap, ((fanMap fid).getD ⟨0, 0, []⟩).leaves.length := by
        refine Finset.sum_congr rfl fun fid hfid => ?_
        obtain ⟨hlt, F, hF⟩ := mem_liveFanIds.mp hfid
        rw [List.toFinset_card_of_nodup (hI.nodes_nodup fid hlt), hI.nodes_len fid F hF, hF]
        rfl
      rw [h1]
      refine Finset.sum_bij (fun fid _ => (fanMap fid).getD ⟨0, 0, []⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro fid hfid
        obtain ⟨_, F, hF⟩ := mem_liveFanIds.mp hfid
        simpa [hF] using hI.fan_mem_F fid F hF
      · intro f1 h1 f2 h2 heq
        obtain ⟨_, F1, hF1⟩ := mem_liveFanIds.mp h1
        obtain ⟨_, F2, hF2⟩ := mem_liveFanIds.mp h2
        simp only [hF1, hF2, Option.getD_some] at heq
        subst heq; exact hI.fan_inj f1 f2 F1 hF1 hF2
      · intro F hF
        obtain ⟨fid, hfid, hm⟩ := hI.F_mem_fan F hF
        exact ⟨fid, mem_liveFanIds.mpr ⟨by have := hI.fanFresh_le; omega, F, hm⟩, by simp [hm]⟩
    · intro f1 h1 f2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro nid hn1 hn2
      exact hI.nodes_disj f1 (mem_liveFanIds.mp h1).1 f2 (mem_liveFanIds.mp h2).1 hne
        nid (List.mem_toFinset.mp hn1) (List.mem_toFinset.mp hn2)
  have hfree_card : (leafFreeL.take leafFreeTop).toFinset.card = leafFreeTop := by
    rw [List.toFinset_card_of_nodup hI.leafFree_nodup, List.length_take]
    have := hI.leafFreeL_len; have := hI.leafFreeTop_le; have := hI.leafFresh_le; omega
  have hdisj : Disjoint liveNodes (leafFreeL.take leafFreeTop).toFinset := by
    rw [Finset.disjoint_left]
    intro nid hn1 hn2
    obtain ⟨fid, hfid, hnid⟩ := Finset.mem_biUnion.mp hn1
    have hnot := ((hI.leafFree_mem_iff nid).mp (List.mem_toFinset.mp hn2)).2
      fid (mem_liveFanIds.mp hfid).1
    exact hnot (List.mem_toFinset.mp hnid)
  have hunion : liveNodes ∪ (leafFreeL.take leafFreeTop).toFinset = Finset.range leafFresh := by
    ext nid
    simp only [Finset.mem_union, liveNodes, Finset.mem_biUnion, mem_liveFanIds,
      List.mem_toFinset, hI.leafFree_mem_iff, Finset.mem_range]
    constructor
    · rintro (⟨fid, ⟨hfid, _⟩, hnid⟩ | ⟨hlt, _⟩)
      · exact hI.nodes_lt fid hfid nid hnid
      · exact hlt
    · intro hlt
      by_cases hex : ∃ fid < cfg.m, nid ∈ nodes fid
      · obtain ⟨fid, hfid, hnid⟩ := hex
        cases hm : fanMap fid with
        | none => rw [hI.nodes_none fid hm] at hnid; simp at hnid
        | some F => exact Or.inl ⟨fid, ⟨hfid, F, hm⟩, hnid⟩
      · push Not at hex
        exact Or.inr ⟨hlt, hex⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, hlive_card, hfree_card] at hcard
  exact hcard.symm

/-! ### Separation-logic assertions `fanPoolDS` and `fanPoolFree` -/

/-- Zeroed memory footprint of `FanPool` + `PathS` (returned on teardown). -/
def fanPoolFree (fpH : ℕ) (cfg : FanPoolCfg) : Assn :=
  Assn.free fpH 17 *
  Assn.free cfg.fanRec (12 * cfg.m) *
  Assn.free cfg.fanFree cfg.m *
  Assn.free cfg.leafPool (8 * cfg.m) *
  Assn.free cfg.leafFree (2 * cfg.m) *
  Assn.free cfg.activeFans (2 * cfg.m + 2) *
  Assn.free cfg.vFanId cfg.n *
  Assn.free cfg.vFanPos cfg.n *
  Assn.free cfg.edgeFan cfg.m *
  Assn.free cfg.edgeFromV cfg.m *
  Assn.free cfg.edgePrevE cfg.m *
  Assn.free cfg.edgeNextE cfg.m

/-- Bundled internal witness state of `fanPoolDS`. Using a single `⨆ (raw : FanPoolRaw)` instead of
15 nested `⨆`s avoids `O(2^15)` kernel unfolding blowup whenever `fanPoolDS` appears in a
separation-logic proof, while `fanPoolDS_eq` preserves the expanded 15-binder interface. -/
structure FanPoolRaw where
  fanFresh : ℕ
  fanFreeTop : ℕ
  leafFresh : ℕ
  leafFreeTop : ℕ
  fanRecL : List ℕ
  fanFreeL : List ℕ
  leafPoolL : List ℕ
  leafFreeL : List ℕ
  vFanIdL : List ℕ
  vFanPosL : List ℕ
  edgeFanL : List ℕ
  edgeFromVL : List ℕ
  edgePrevEL : List ℕ
  edgeNextEL : List ℕ
  nodes : ℕ → List ℕ

/-- Live separation-logic assertion of `FanPool` + `PathS` at header `fpH`, tracking allocation
watermarks `fanFresh ≤ fanBound` and `leafFresh ≤ leafBound` so teardown costs
`O(fanBound + leafBound + |S| + ∑_{F ∈ ℱ} |F| + 1)`. -/
def fanPoolDS (w fpH : ℕ) (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (VizingFan ℕ ℕ)) (fanMap : ℕ → Option (VizingFan ℕ ℕ))
    (pref : VizingFan ℕ ℕ → List ℕ) (S : Finset ℕ)
    (fanBound leafBound : ℕ) : Assn :=
  ⨆ (raw : FanPoolRaw),
    ⌜FanPoolInv cfg G ℱ fanMap pref S raw.fanFresh raw.fanFreeTop raw.leafFresh raw.leafFreeTop
        raw.fanRecL raw.fanFreeL raw.leafPoolL raw.leafFreeL raw.vFanIdL raw.vFanPosL
        raw.edgeFanL raw.edgeFromVL raw.edgePrevEL raw.edgeNextEL raw.nodes ∧
      FanPoolWordOk w cfg ∧
      raw.fanFresh ≤ fanBound ∧ raw.leafFresh ≤ leafBound⌝ *
    Assn.list fpH (cfg.header raw.fanFresh raw.fanFreeTop raw.leafFresh raw.leafFreeTop) *
    Assn.list cfg.fanRec raw.fanRecL *
    Assn.list cfg.fanFree raw.fanFreeL *
    Assn.list cfg.leafPool raw.leafPoolL *
    Assn.list cfg.leafFree raw.leafFreeL *
    idxSet cfg.activeFans cfg.m (liveFanIds cfg.m fanMap) *
    Assn.list cfg.vFanId raw.vFanIdL *
    Assn.list cfg.vFanPos raw.vFanPosL *
    Assn.list cfg.edgeFan raw.edgeFanL *
    Assn.list cfg.edgeFromV raw.edgeFromVL *
    Assn.list cfg.edgePrevE raw.edgePrevEL *
    Assn.list cfg.edgeNextE raw.edgeNextEL

theorem fanPoolDS_eq (w fpH : ℕ) (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (VizingFan ℕ ℕ)) (fanMap : ℕ → Option (VizingFan ℕ ℕ))
    (pref : VizingFan ℕ ℕ → List ℕ) (S : Finset ℕ) (fanBound leafBound : ℕ) :
    fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound =
    ⨆ (fanFresh : ℕ) (fanFreeTop : ℕ) (leafFresh : ℕ) (leafFreeTop : ℕ)
      (fanRecL : List ℕ) (fanFreeL : List ℕ) (leafPoolL : List ℕ) (leafFreeL : List ℕ)
      (vFanIdL : List ℕ) (vFanPosL : List ℕ)
      (edgeFanL : List ℕ) (edgeFromVL : List ℕ) (edgePrevEL : List ℕ) (edgeNextEL : List ℕ)
      (nodes : ℕ → List ℕ),
      ⌜FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
          fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
          edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes ∧
        FanPoolWordOk w cfg ∧
        fanFresh ≤ fanBound ∧ leafFresh ≤ leafBound⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop) *
      Assn.list cfg.fanRec fanRecL *
      Assn.list cfg.fanFree fanFreeL *
      Assn.list cfg.leafPool leafPoolL *
      Assn.list cfg.leafFree leafFreeL *
      idxSet cfg.activeFans cfg.m (liveFanIds cfg.m fanMap) *
      Assn.list cfg.vFanId vFanIdL *
      Assn.list cfg.vFanPos vFanPosL *
      Assn.list cfg.edgeFan edgeFanL *
      Assn.list cfg.edgeFromV edgeFromVL *
      Assn.list cfg.edgePrevE edgePrevEL *
      Assn.list cfg.edgeNextE edgeNextEL := by
  unfold fanPoolDS
  refine le_antisymm ?_ ?_
  · refine iSup_le fun raw => ?_
    exact Assn.le_iSup_of raw.fanFresh (Assn.le_iSup_of raw.fanFreeTop (Assn.le_iSup_of raw.leafFresh
      (Assn.le_iSup_of raw.leafFreeTop (Assn.le_iSup_of raw.fanRecL (Assn.le_iSup_of raw.fanFreeL
      (Assn.le_iSup_of raw.leafPoolL (Assn.le_iSup_of raw.leafFreeL (Assn.le_iSup_of raw.vFanIdL
      (Assn.le_iSup_of raw.vFanPosL (Assn.le_iSup_of raw.edgeFanL (Assn.le_iSup_of raw.edgeFromVL
      (Assn.le_iSup_of raw.edgePrevEL (Assn.le_iSup_of raw.edgeNextEL
      (Assn.le_iSup_of raw.nodes le_rfl))))))))))))))
  · refine iSup_le fun fanFresh => iSup_le fun fanFreeTop => iSup_le fun leafFresh =>
      iSup_le fun leafFreeTop => iSup_le fun fanRecL => iSup_le fun fanFreeL =>
      iSup_le fun leafPoolL => iSup_le fun leafFreeL => iSup_le fun vFanIdL =>
      iSup_le fun vFanPosL => iSup_le fun edgeFanL => iSup_le fun edgeFromVL =>
      iSup_le fun edgePrevEL => iSup_le fun edgeNextEL => iSup_le fun nodes => ?_
    exact Assn.le_iSup_of ⟨fanFresh, fanFreeTop, leafFresh, leafFreeTop,
      fanRecL, fanFreeL, leafPoolL, leafFreeL, vFanIdL, vFanPosL,
      edgeFanL, edgeFromVL, edgePrevEL, edgeNextEL, nodes⟩ le_rfl

theorem fanPoolDS_intro {w fpH : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fanBound leafBound : ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes)
    (hW : FanPoolWordOk w cfg)
    (hfB : fanFresh ≤ fanBound) (hlB : leafFresh ≤ leafBound) :
    Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop) *
    Assn.list cfg.fanRec fanRecL *
    Assn.list cfg.fanFree fanFreeL *
    Assn.list cfg.leafPool leafPoolL *
    Assn.list cfg.leafFree leafFreeL *
    idxSet cfg.activeFans cfg.m (liveFanIds cfg.m fanMap) *
    Assn.list cfg.vFanId vFanIdL *
    Assn.list cfg.vFanPos vFanPosL *
    Assn.list cfg.edgeFan edgeFanL *
    Assn.list cfg.edgeFromV edgeFromVL *
    Assn.list cfg.edgePrevE edgePrevEL *
    Assn.list cfg.edgeNextE edgeNextEL ≤
      fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound * Assn.gc := by
  unfold fanPoolDS
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ⟨fanFresh, fanFreeTop, leafFresh, leafFreeTop,
    fanRecL, fanFreeL, leafPoolL, leafFreeL, vFanIdL, vFanPosL,
    edgeFanL, edgeFromVL, edgePrevEL, edgeNextEL, nodes⟩ le_rfl)
  simp only [mul_assoc]
  exact Assn.le_pure_mul ⟨hI, hW, hfB, hlB⟩ le_rfl

theorem noDebt_fanPoolFree (fpH : ℕ) (cfg : FanPoolCfg) :
    Assn.NoDebt (fanPoolFree fpH cfg) := by
  unfold fanPoolFree
  exact (((((((((((Assn.noDebt_free _ _).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)

instance Affine.fanPoolFree {fpH : ℕ} {cfg : FanPoolCfg} :
    Affine (fanPoolFree fpH cfg) :=
  ⟨noDebt_fanPoolFree fpH cfg⟩

theorem noDebt_fanPoolDS (w fpH : ℕ) (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ℱ : Finset (VizingFan ℕ ℕ)) (fanMap : ℕ → Option (VizingFan ℕ ℕ))
    (pref : VizingFan ℕ ℕ → List ℕ) (S : Finset ℕ) (fanBound leafBound : ℕ) :
    Assn.NoDebt (fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound) := by
  unfold fanPoolDS
  refine Assn.noDebt_iSup fun _ => ?_
  exact ((((((((((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (noDebt_idxSet _ _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.fanPoolDS {w fpH : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fanBound leafBound : ℕ} :
    Affine (fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound) :=
  ⟨noDebt_fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound⟩

theorem fanPoolDS_mono_bounds {w fpH : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fb₁ fb₂ lb₁ lb₂ : ℕ} (hfb : fb₁ ≤ fb₂) (hlb : lb₁ ≤ lb₂) :
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb₁ lb₁ ≤
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb₂ lb₂ * Assn.gc := by
  conv_lhs => unfold fanPoolDS
  refine Assn.iSup_le_iff'.mpr fun raw => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, hW, h1, h2⟩ => ?_
  simpa only [mul_assoc] using fanPoolDS_intro hI hW (le_trans h1 hfb) (le_trans h2 hlb)

theorem WordFact.fanPoolDS {w fpH : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fanBound leafBound : ℕ} :
    WordFact w (fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound)
      (FanPoolWordOk w cfg ∧ G.edges = Finset.range cfg.m ∧
       (∀ F ∈ ℱ, FanPoolValidFan cfg F) ∧ FansVertexDisjoint ℱ ∧
       (∀ fid F, fanMap fid = some F → F ∈ ℱ ∧ fid < cfg.m) ∧
       (∀ F ∈ ℱ, ∃ fid < cfg.m, fanMap fid = some F) ∧
       (∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂) ∧
       (liveFanIds cfg.m fanMap).card = ℱ.card) := by
  refine WordFact.iSup fun raw => ?_
  have hwf :=
    ((((((((((((WordFact.pure (w := w)
        (FanPoolInv cfg G ℱ fanMap pref S raw.fanFresh raw.fanFreeTop raw.leafFresh raw.leafFreeTop
          raw.fanRecL raw.fanFreeL raw.leafPoolL raw.leafFreeL raw.vFanIdL raw.vFanPosL
          raw.edgeFanL raw.edgeFromVL raw.edgePrevEL raw.edgeNextEL raw.nodes ∧
         FanPoolWordOk w cfg ∧ raw.fanFresh ≤ fanBound ∧ raw.leafFresh ≤ leafBound)).mul
      (WordFact.list fpH (cfg.header raw.fanFresh raw.fanFreeTop raw.leafFresh raw.leafFreeTop))).mul
      (WordFact.list cfg.fanRec raw.fanRecL)).mul
      (WordFact.list cfg.fanFree raw.fanFreeL)).mul
      (WordFact.list cfg.leafPool raw.leafPoolL)).mul
      (WordFact.list cfg.leafFree raw.leafFreeL)).mul
      (WordFact.idxSet cfg.activeFans cfg.m (liveFanIds cfg.m fanMap))).mul
      (WordFact.list cfg.vFanId raw.vFanIdL)).mul
      (WordFact.list cfg.vFanPos raw.vFanPosL)).mul
      (WordFact.list cfg.edgeFan raw.edgeFanL)).mul
      (WordFact.list cfg.edgeFromV raw.edgeFromVL)).mul
      (WordFact.list cfg.edgePrevE raw.edgePrevEL)).mul
      (WordFact.list cfg.edgeNextE raw.edgeNextEL)
  refine hwf.mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, hW, _, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨hW, hI.edges_eq, hI.fans_valid, hI.fans_disj, ?_, ?_, hI.fan_inj, hI.card_liveFanIds_eq⟩
  · intro fid F hF
    refine ⟨hI.fan_mem_F fid F hF, ?_⟩
    by_contra hge
    have hge' : raw.fanFresh ≤ fid := by have := hI.fanFresh_le; omega
    rw [hI.fan_ge_fresh fid hge'] at hF; cases hF
  · intro F hF
    obtain ⟨fid, hfid, hm⟩ := hI.F_mem_fan F hF
    exact ⟨fid, by have := hI.fanFresh_le; omega, hm⟩

instance AtomWords.fanPoolDS {w fpH : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fanBound leafBound : ℕ} :
    AtomWords w (fanPoolDS w fpH cfg G ℱ fanMap pref S fanBound leafBound)
      (FanPoolWordOk w cfg ∧ G.edges = Finset.range cfg.m ∧
       (∀ F ∈ ℱ, FanPoolValidFan cfg F) ∧ FansVertexDisjoint ℱ ∧
       (∀ fid F, fanMap fid = some F → F ∈ ℱ ∧ fid < cfg.m) ∧
       (∀ F ∈ ℱ, ∃ fid < cfg.m, fanMap fid = some F) ∧
       (∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂) ∧
       (liveFanIds cfg.m fanMap).card = ℱ.card) :=
  ⟨WordFact.fanPoolDS⟩

end Vizing.Sec7Prog
