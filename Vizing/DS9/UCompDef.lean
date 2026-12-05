module

public import Vizing.DS9.ColoringSet
public import Vizing.Coloring.UComponent

/-!
# Section 9 u-component data structure (`UCompDS`): representation and pure invariants

Defines the memory layout, separation-logic assertion `uCompDS`, and pure invariant preservation
lemmas for the Section 9 u-component data structure (`ds.tex`, Section 9):

* `IsStructurallyValid` / `IsStructurallySeparable`: structural separability (edge-disjointness
  and distinct assigned colors `c_g(x)`) decoupled from `χ`-validity so `UCompDS` remains well-formed
  during transient damaged states (e.g. right after `altPathFlipU`, before deleting the ≤ 2 damaged
  components).
* `UCompCfg` (13-word header at `uH`), `compRecord` (8-word slot per ID `< m`), `fanIdSet`,
  `ueBucket`, `cbarVSetState` (`\overline{C}_U(x) = (miss_χ(x) ∩ [cap(x)]) \ C_U(x)`),
  `PsiDictInv` (dictionary `tag = 1` keys `(4 * u + 1, c) ↦ id`), and `DictPreservesNonPsi`.
* `uCompDS w uH cCfg uCfg G χ U idMap ds`: separation-logic assertion owning the header,
  `compRec[8 * m]`, `freeId[m]`, `edgeOwner[m]`, `idxSet activeFans`, `dllBuckets ueHead/Prev/Next`,
  and `vsets cbarH`.
* Pure transition lemmas for `uColSet`, `uInsertEdge`, `uInsertFan`, and `uDeleteById`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Structural validity and separability (preserved across damaged states) -/

/-- Structural validity of a u-component `g` independent of the current coloring `χ`: valid graph
edges with matching endpoints, distinct vertices/colors for a u-fan, and assigned colors in `[κ]`. -/
def IsStructurallyValid (G : EdgeGraph ℕ ℕ) (κ : ℕ) : UComponent ℕ ℕ → Prop
  | .edge e =>
      e.edge ∈ G.edges ∧ G.ends e.edge = s(e.center, e.leaf) ∧ 1 ≤ e.color ∧ e.color ≤ κ
  | .fan f =>
      f.center ≠ f.leaf₁ ∧ f.center ≠ f.leaf₂ ∧ f.leaf₁ ≠ f.leaf₂ ∧ f.alpha ≠ f.beta ∧
      f.edge₁ ∈ G.edges ∧ G.ends f.edge₁ = s(f.center, f.leaf₁) ∧
      f.edge₂ ∈ G.edges ∧ G.ends f.edge₂ = s(f.center, f.leaf₂) ∧
      1 ≤ f.alpha ∧ f.alpha ≤ κ ∧ 1 ≤ f.beta ∧ f.beta ≤ κ

theorem IsStructurallyValid.of_isUComponent {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {g : UComponent ℕ ℕ} (hg : G.IsUComponent κ χ g) : IsStructurallyValid G κ g := by
  cases g with
  | edge e =>
    obtain ⟨heG, hend, _, hmiss⟩ := hg
    have hcb := (EdgeGraph.mem_miss.mp hmiss).1
    exact ⟨heG, hend, hcb.1, hcb.2⟩
  | fan f =>
    obtain ⟨h1, h2, h3, h4, he1, hend1, _, he2, hend2, _, hma, hmb1, _⟩ := hg
    have hca := (EdgeGraph.mem_miss.mp hma).1
    have hcb := (EdgeGraph.mem_miss.mp hmb1).1
    exact ⟨h1, h2, h3, h4, he1, hend1, he2, hend2, hca.1, hca.2, hcb.1, hcb.2⟩

theorem UComponent.edges_nonempty {g : UComponent ℕ ℕ} : g.edges.Nonempty := by
  cases g with
  | edge e => exact ⟨e.edge, Finset.mem_singleton_self _⟩
  | fan f => exact ⟨f.edge₁, Finset.mem_insert_self _ _⟩

theorem IsStructurallyValid.edges_subset {G : EdgeGraph ℕ ℕ} {κ : ℕ} {g : UComponent ℕ ℕ}
    (hg : IsStructurallyValid G κ g) : g.edges ⊆ G.edges := by
  cases g with
  | edge e => intro x hx; rw [UComponent.edges, UEdge.edges, Finset.mem_singleton] at hx; subst hx; exact hg.1
  | fan f =>
    intro x hx; rw [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hg.2.2.2.2.1
    · exact hg.2.2.2.2.2.2.1

theorem IsStructurallyValid.fan_edges_ne {G : EdgeGraph ℕ ℕ} {κ : ℕ} {f : UFan ℕ ℕ}
    (hf : IsStructurallyValid G κ (.fan f)) : f.edge₁ ≠ f.edge₂ := by
  intro heq
  have h1 := hf.2.2.2.2.2.1
  have h2 := hf.2.2.2.2.2.2.2.1
  rw [heq, h2] at h1
  exact hf.2.2.1 (Sym2.congr_right.mp h1).symm

theorem IsStructurallyValid.colorAt_bounds {G : EdgeGraph ℕ ℕ} {κ : ℕ} {g : UComponent ℕ ℕ}
    (hg : IsStructurallyValid G κ g) {x c : ℕ} (hc : g.colorAt x = some c) :
    1 ≤ c ∧ c ≤ κ := by
  cases g with
  | edge e =>
    simp only [UComponent.colorAt, UEdge.colorAt] at hc
    split_ifs at hc; cases hc; exact ⟨hg.2.2.1, hg.2.2.2⟩
  | fan f =>
    simp only [UComponent.colorAt, UFan.colorAt] at hc
    split_ifs at hc
    · cases hc; exact ⟨hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1⟩
    · cases hc; exact ⟨hg.2.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Structural separability of a collection `U`: every component is structurally valid, components
are pairwise edge-disjoint, and distinct components assign distinct colors at each vertex. -/
def IsStructurallySeparable (G : EdgeGraph ℕ ℕ) (κ : ℕ) (U : Finset (UComponent ℕ ℕ)) : Prop :=
  (∀ g ∈ U, IsStructurallyValid G κ g) ∧
  (∀ g₁ ∈ U, ∀ g₂ ∈ U, g₁ ≠ g₂ → Disjoint g₁.edges g₂.edges) ∧
  (∀ x : ℕ, ∀ g₁ ∈ U, ∀ g₂ ∈ U, ∀ c : ℕ,
    g₁.colorAt x = some c → g₂.colorAt x = some c → g₁ = g₂)

theorem isSeparable_iff_structurally {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} :
    G.IsSeparable κ χ U ↔ IsStructurallySeparable G κ U ∧ ∀ g ∈ U, G.IsUComponent κ χ g := by
  constructor
  · intro hU
    exact ⟨⟨fun g hg => IsStructurallyValid.of_isUComponent (hU.1 g hg), hU.2.1, hU.2.2⟩, hU.1⟩
  · rintro ⟨hS, hV⟩
    exact ⟨hV, hS.2.1, hS.2.2⟩

theorem IsStructurallySeparable.empty (G : EdgeGraph ℕ ℕ) (κ : ℕ) :
    IsStructurallySeparable G κ ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _),
   fun _ h => absurd h (Finset.notMem_empty _),
   fun _ _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsStructurallySeparable.erase {G : EdgeGraph ℕ ℕ} {κ : ℕ} {U : Finset (UComponent ℕ ℕ)}
    (hS : IsStructurallySeparable G κ U) (g : UComponent ℕ ℕ) :
    IsStructurallySeparable G κ (U.erase g) :=
  ⟨fun g' hg' => hS.1 g' (Finset.mem_of_mem_erase hg'),
   fun g₁ hg₁ g₂ hg₂ hne => hS.2.1 g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) hne,
   fun x g₁ hg₁ g₂ hg₂ c hc₁ hc₂ =>
     hS.2.2 x g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) c hc₁ hc₂⟩

/-- A structurally separable collection `U` has cardinality at most `|G.edges|`. -/
theorem IsStructurallySeparable.card_le_edges {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {U : Finset (UComponent ℕ ℕ)} (hS : IsStructurallySeparable G κ U) :
    U.card ≤ G.edges.card := by
  have h1 : U.card ≤ (U.biUnion UComponent.edges).card := by
    rw [Finset.card_biUnion (fun g₁ hg₁ g₂ hg₂ hne => hS.2.1 g₁ hg₁ g₂ hg₂ hne)]
    calc U.card = ∑ _g ∈ U, 1 := by simp
      _ ≤ ∑ g ∈ U, g.edges.card := Finset.sum_le_sum fun g _ =>
            Finset.card_pos.mpr UComponent.edges_nonempty
  have hsub : U.biUnion UComponent.edges ⊆ G.edges := by
    intro e he
    obtain ⟨g, hgU, heg⟩ := Finset.mem_biUnion.mp he
    exact (hS.1 g hgU).edges_subset heg
  exact le_trans h1 (Finset.card_le_card hsub)

/-! ### `UCompCfg`, record encoding, and dictionary/set states -/

/-- Memory layout configuration of `UCompDS` (all pointer addresses fixed at initialization). -/
structure UCompCfg where
  m : ℕ
  κ : ℕ
  compRec : ℕ      -- `8 * m` words
  freeId : ℕ       -- `m` words
  edgeOwner : ℕ    -- `m` words
  activeFans : ℕ   -- `2 * m + 2` words (`idxSet`)
  ueHead : ℕ       -- `κ + 1` words (`dllBuckets` heads)
  uePrev : ℕ       -- `m` words (`dllBuckets` prev)
  ueNext : ℕ       -- `m` words (`dllBuckets` next)
  cbarH : ℕ        -- `5` words (`vsets` header)
  addrCbar : ℕ     -- `n` words (reusable zeroed array)
  touchedCbar : ℕ  -- `2 * m` words (`vsets` touched stack)
  poolCbar : ℕ     -- `12 * m` words (`vsets` pool)
  dictH : ℕ        -- shared dictionary handle `D`
  /-- Capacity `K` of the shared dynamic dictionary (`ds (3, 1) = some dictK`, ghost field not
  stored in the 13-word RAM header). -/
  dictK : ℕ

/-- The `VSetCfg` of `cbarSet` (`\overline{C}_U(x)`) for vertex universe `n`. -/
def UCompCfg.cbarVSetCfg (uCfg : UCompCfg) (n : ℕ) : VSetCfg where
  n := n
  maxT := 2 * uCfg.m
  poolCap := 12 * uCfg.m
  addrBase := uCfg.addrCbar
  touchedBase := uCfg.touchedCbar
  poolBase := uCfg.poolCbar

/-- The 13-word header stored at `uH .. uH + 12`. -/
def UCompCfg.header (uCfg : UCompCfg) (freshId freeTop : ℕ) : List ℕ :=
  [freshId, freeTop, uCfg.compRec, uCfg.freeId, uCfg.edgeOwner, uCfg.activeFans,
   uCfg.ueHead, uCfg.uePrev, uCfg.ueNext, uCfg.cbarH, uCfg.m, uCfg.κ, uCfg.dictH]

@[simp, sep_len] theorem UCompCfg.header_length (uCfg : UCompCfg) (freshId freeTop : ℕ) :
    (uCfg.header freshId freeTop).length = 13 := rfl

/-- 8-word memory encoding of a component slot (`kind = 0` empty, `1` u-edge, `2` u-fan). -/
def compRecord : Option (UComponent ℕ ℕ) → List ℕ
  | none => [0, 0, 0, 0, 0, 0, 0, 0]
  | some (.edge e) => [1, e.center, e.leaf, 0, e.edge, 0, e.color, 0]
  | some (.fan f) => [2, f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂, f.alpha, f.beta]

@[simp, sep_len] theorem compRecord_length (x : Option (UComponent ℕ ℕ)) :
    (compRecord x).length = 8 := by
  cases x with
  | none => rfl
  | some g => cases g <;> rfl

/-- Set of live u-fan IDs in `{0, …, m - 1}` stored in `activeFans`. -/
def fanIdSet (m : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ)) : Finset ℕ :=
  (Finset.range m).filter fun id =>
    (match idMap id with
    | some (.fan _) => true
    | _ => false) = true

@[simp] theorem mem_fanIdSet {m : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)} {id : ℕ} :
    id ∈ fanIdSet m idMap ↔ id < m ∧ ∃ f, idMap id = some (.fan f) := by
  simp only [fanIdSet, Finset.mem_filter, Finset.mem_range]
  cases h : idMap id with
  | none => simp
  | some g => cases g <;> simp

/-- Bucket assignment of live u-edge IDs in `ueHead/Prev/Next`: u-edge `e` sits in bucket
`e.color`; unused slots and u-fans sit in `none`. -/
def ueBucket (m : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ)) (id : ℕ) : Option ℕ :=
  if id < m then
    match idMap id with
    | some (.edge e) => some e.color
    | _ => none
  else none

/-- `VSetState` representing `\overline{C}_U(u) = (miss_χ(u) ∩ [cap(u)]) \ C_U(u)` for all
active vertices `u`. -/
def cbarVSetState (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ)
    (U : Finset (UComponent ℕ ℕ)) : VSetState where
  T := activeVerts G cCfg.n
  cap u := cCfg.mode.cap cCfg.κ (G.deg u)
  S u := if u ∈ activeVerts G cCfg.n then
      (G.miss cCfg.κ χ u ∩ Finset.Icc 1 (cCfg.mode.cap cCfg.κ (G.deg u))) \ assignedColors U u
    else ∅

theorem cbarVSetState_empty (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) :
    cbarVSetState cCfg G χ ∅ = missVSetState cCfg G χ := by
  simp [cbarVSetState, missVSetState, assignedColors]

/-- Dictionary invariant for `ψ` (`tag = 1` keys `(4 * u + 1, c)`): stores `some id` iff live
component `id` has `idMap id = some g` and `g.colorAt u = some c`. -/
def PsiDictInv (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) : Prop :=
  ∀ u c,
    (∀ id, ds (keyPsi u c) = some id → ∃ g, idMap id = some g ∧ g.colorAt u = some c) ∧
    (ds (keyPsi u c) = none → ∀ id g, idMap id = some g → g.colorAt u ≠ some c)

/-- A dictionary update preserves all keys outside `tag = 1` (`ψ`), in particular all `φ'`
(`tag = 0`) and multigraph parallel-edge (`tag = 2`) entries. -/
def DictPreservesNonPsi (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 ≠ 1 → ds k = ds' k

theorem DictPreservesNonPsi.refl (ds : DictState) : DictPreservesNonPsi ds ds :=
  fun _ _ => rfl

theorem DictPreservesNonPsi.trans {ds₁ ds₂ ds₃ : DictState}
    (h₁ : DictPreservesNonPsi ds₁ ds₂) (h₂ : DictPreservesNonPsi ds₂ ds₃) :
    DictPreservesNonPsi ds₁ ds₃ :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem DictPreservesNonPsi.update_keyPsi (ds : DictState) (u c : ℕ) (v : Option ℕ) :
    DictPreservesNonPsi ds (Function.update ds (keyPsi u c) v) := by
  intro k hk
  have hne : k ≠ keyPsi u c := by
    intro h; rw [h] at hk; simp [keyPsi] at hk
  exact (Function.update_of_ne hne v ds).symm

theorem DictPreservesNonPsi.preserves_phiDict {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {ds ds' : DictState} (hpres : DictPreservesNonPsi ds ds') (hphi : PhiDictInv G χ ds) :
    PhiDictInv G χ ds' := by
  intro u c
  have heq : ds' (keyPhi u c) = ds (keyPhi u c) :=
    (hpres (keyPhi u c) (by simp [keyPhi])).symm
  rw [heq]; exact hphi u c

theorem DictPreservesNonPsi.eq_dictHandle {ds ds' : DictState}
    (hpres : DictPreservesNonPsi ds ds') : ds' (3, 0) = ds (3, 0) :=
  (hpres (3, 0) (by decide)).symm

theorem DictPreservesNonPsi.eq_dictCap {ds ds' : DictState}
    (hpres : DictPreservesNonPsi ds ds') : ds' (3, 1) = ds (3, 1) :=
  (hpres (3, 1) (by decide)).symm

theorem DictPreservesNonPsi.eq_dictColors {ds ds' : DictState}
    (hpres : DictPreservesNonPsi ds ds') : ds' keyDictColors = ds keyDictColors :=
  (hpres keyDictColors (by decide)).symm

theorem DictPreservesNonPsi.preserves_dictColorsFit {mode : PaletteMode} {κ : ℕ}
    {ds ds' : DictState} (hpres : DictPreservesNonPsi ds ds')
    (hfit : DictColorsFit mode κ ds) : DictColorsFit mode κ ds' :=
  hfit.of_eq_colors hpres.eq_dictColors

theorem DictPreservesNonPsi.eq_dictKeys {ds ds' : DictState}
    (hpres : DictPreservesNonPsi ds ds') : ds' keyDictKeys = ds keyDictKeys :=
  (hpres keyDictKeys (by decide)).symm

theorem DictPreservesNonPsi.preserves_dictKeysFit {mode : PaletteMode} {n : ℕ}
    {ds ds' : DictState} (hpres : DictPreservesNonPsi ds ds')
    (hfit : DictKeysFit mode n ds) : DictKeysFit mode n ds' :=
  hfit.of_eq_keys hpres.eq_dictKeys

theorem DictPreservesNonPsi.preserves_tag2_empty {ds ds' : DictState} {P : Prop}
    (hpres : DictPreservesNonPsi ds ds') (htag2 : P → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none) :
    P → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none :=
  fun hp k hk => (hpres k (by omega)).symm.trans (htag2 hp k hk)

/-- For any structurally separable collection `U` in a graph with `G.edges = Finset.range m`,
any dictionary state whose live tag-1 (`ψ`) keys all satisfy `∃ g ∈ U, g.colorAt u = some c`
has at most `2 * m` live tag-1 keys (`≤ 1` per u-edge, `≤ 3 ≤ 4` per u-fan of 2 distinct edges,
summed over pairwise edge-disjoint components). -/
theorem liveTagCardLe_tag1_of_sep {G : EdgeGraph ℕ ℕ} {κ m : ℕ}
    {U : Finset (UComponent ℕ ℕ)} {ds : DictState}
    (hE : G.edges = Finset.range m)
    (hS : IsStructurallySeparable G κ U)
    (hlive : ∀ u c, ds (keyPsi u c) ≠ none → ∃ g ∈ U, g.colorAt u = some c) :
    LiveTagCardLe ds 1 (2 * m) := by
  let compKeys : UComponent ℕ ℕ → Finset (ℕ × ℕ)
    | .edge e => {keyPsi e.center e.color}
    | .fan f => {keyPsi f.center f.alpha, keyPsi f.leaf₁ f.beta, keyPsi f.leaf₂ f.beta}
  refine liveTagCardLe_of_finset (U.biUnion compKeys) ?_ ?_
  · calc (U.biUnion compKeys).card
        ≤ ∑ g ∈ U, (compKeys g).card := Finset.card_biUnion_le
      _ ≤ ∑ g ∈ U, 2 * g.edges.card := by
          refine Finset.sum_le_sum fun g hgU => ?_
          cases g with
          | edge e =>
            simp [compKeys, UComponent.edges, UEdge.edges]
          | fan f =>
            have hne := (hS.1 (.fan f) hgU).fan_edges_ne
            have hed : (UComponent.fan f).edges.card = 2 := by
              simp [UComponent.edges, UFan.edges, Finset.card_pair hne]
            rw [hed]
            have h3 : (compKeys (.fan f)).card ≤ 3 := by
              dsimp [compKeys]
              calc ({keyPsi f.center f.alpha, keyPsi f.leaf₁ f.beta, keyPsi f.leaf₂ f.beta} :
                      Finset (ℕ × ℕ)).card
                  ≤ ({keyPsi f.leaf₁ f.beta, keyPsi f.leaf₂ f.beta} : Finset (ℕ × ℕ)).card + 1 :=
                    Finset.card_insert_le _ _
                _ ≤ (({keyPsi f.leaf₂ f.beta} : Finset (ℕ × ℕ)).card + 1) + 1 := by
                    have := Finset.card_insert_le (keyPsi f.leaf₁ f.beta) {keyPsi f.leaf₂ f.beta}
                    omega
                _ = 3 := by simp
            omega
      _ = 2 * ∑ g ∈ U, g.edges.card := (Finset.mul_sum ..).symm
      _ = 2 * (U.biUnion UComponent.edges).card := by
          rw [Finset.card_biUnion (fun g₁ hg₁ g₂ hg₂ hne => hS.2.1 g₁ hg₁ g₂ hg₂ hne)]
      _ ≤ 2 * G.edges.card := by
          have hsub : U.biUnion UComponent.edges ⊆ G.edges := by
            intro e he
            obtain ⟨g, hgU, heg⟩ := Finset.mem_biUnion.mp he
            exact (hS.1 g hgU).edges_subset heg
          exact Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      _ = 2 * m := by rw [hE, Finset.card_range]
  · intro k hk1 hne
    have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
    rw [hk_eq] at hne ⊢
    obtain ⟨g, hgU, hgc⟩ := hlive (k.1 / 4) k.2 hne
    refine Finset.mem_biUnion.mpr ⟨g, hgU, ?_⟩
    cases g with
    | edge e =>
      simp only [UComponent.colorAt, UEdge.colorAt] at hgc
      split_ifs at hgc with h1
      · have hc := Option.some.inj hgc
        simp [compKeys, h1, hc]
    | fan f =>
      simp only [UComponent.colorAt, UFan.colorAt] at hgc
      split_ifs at hgc with h1 h2
      · have hc := Option.some.inj hgc
        simp [compKeys, h1, hc]
      · have hc := Option.some.inj hgc
        rcases h2 with h2 | h2 <;> simp [compKeys, h2, hc]

theorem DictPreservesNonPhi.preserves_psiDict {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {ds ds' : DictState} (hpres : DictPreservesNonPhi ds ds') (hpsi : PsiDictInv idMap ds) :
    PsiDictInv idMap ds' := by
  intro u c
  have heq : ds' (keyPsi u c) = ds (keyPsi u c) :=
    hpres (keyPsi u c) (by simp [keyPsi])
  rw [heq]; exact hpsi u c

/-! ### Full `UCompDS` invariant and separation-logic assertion -/

/-- Full pure invariant of `UCompDS` relating raw memory arrays, the live ID bijection `idMap`,
the abstract collection `U`, and dictionary state `ds`. -/
structure UCompInv (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (U : Finset (UComponent ℕ ℕ)) (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState)
    (freshId freeTop : ℕ) (compRecL freeL ownerL : List ℕ) : Prop where
  m_eq : uCfg.m = cCfg.m
  κ_eq : uCfg.κ = cCfg.κ
  dict_eq : uCfg.dictH = cCfg.dictH
  dictK_eq : uCfg.dictK = cCfg.dictK
  edges_eq : G.edges = Finset.range cCfg.m
  ends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n
  struct_sep : IsStructurallySeparable G cCfg.κ U
  -- Bijection between live IDs `< freshId` and `U`
  fresh_le : freshId ≤ cCfg.m
  freeTop_le : freeTop ≤ freshId
  id_ge_fresh : ∀ id ≥ freshId, idMap id = none
  id_mem_U : ∀ id g, idMap id = some g → g ∈ U
  U_mem_id : ∀ g ∈ U, ∃ id < freshId, idMap id = some g
  id_inj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂
  -- `freeId` stack tracks exactly the `none` IDs below `freshId`
  freeL_len : freeL.length = cCfg.m
  free_nodup : (freeL.take freeTop).Nodup
  free_mem_iff : ∀ id, id ∈ freeL.take freeTop ↔ id < freshId ∧ idMap id = none
  free_zero : ∀ k, freeTop ≤ k → k < cCfg.m → freeL.getD k 0 = 0
  -- `compRec` array stores `compRecord (idMap id)` in `8 * id .. 8 * id + 7`
  compRecL_len : compRecL.length = 8 * cCfg.m
  compRecL_eq : ∀ id < cCfg.m, ∀ j < 8,
    compRecL.getD (8 * id + j) 0 = (compRecord (idMap id)).getD j 0
  -- `edgeOwner` array stores `id + 1` for edges of live component `id`, else `0`
  ownerL_len : ownerL.length = cCfg.m
  ownerL_pos : ∀ e < cCfg.m, ∀ id,
    ownerL.getD e 0 = id + 1 ↔ ∃ g, idMap id = some g ∧ e ∈ g.edges
  ownerL_zero : ∀ e < cCfg.m,
    ownerL.getD e 0 = 0 ↔ ∀ id g, idMap id = some g → e ∉ g.edges
  -- Dictionary `tag = 1` invariant, open-dictionary handle/capacity, and tag-2 simple invariant
  psiDict : PsiDictInv idMap ds
  dictOpen : ds (3, 0) = some uCfg.dictH
  dictCap : ds (3, 1) = some uCfg.dictK
  dictCap_ge : 16 * cCfg.m ≤ uCfg.dictK
  tag2_empty : cCfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none
  dictColorsFit : DictColorsFit cCfg.mode cCfg.κ ds
  dictKeysFit : DictKeysFit cCfg.mode cCfg.n ds

/-- Word-size bounds needed by `UCompDS` operations. -/
structure UCompWordOk (w : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) : Prop where
  key_lt : 4 * cCfg.n + 2 < 2 ^ w
  rec_lt : 8 * uCfg.m < 2 ^ w
  κ_lt : uCfg.κ + 1 < 2 ^ w
  pool_pos : 0 < uCfg.poolCbar

/-- Full separation-logic assertion of `UCompDS` at header `uH` for coloring config `cCfg`,
u-component config `uCfg`, graph `G`, partial coloring `χ`, collection `U`, live ID map `idMap`,
and dictionary state `ds`. -/
def uCompDS (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) : Assn :=
  ⨆ (freshId : ℕ) (freeTop : ℕ) (compRecL : List ℕ) (freeL : List ℕ) (ownerL : List ℕ),
    ⌜UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
     UCompWordOk w cCfg uCfg⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.compRec compRecL *
    Assn.list uCfg.freeId freeL *
    Assn.list uCfg.edgeOwner ownerL *
    idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap) *
    dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap) *
    vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U)

theorem uCompDS_eq (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) :
    uCompDS w uH cCfg uCfg G χ U idMap ds =
      ⨆ (freshId : ℕ) (freeTop : ℕ) (compRecL : List ℕ) (freeL : List ℕ) (ownerL : List ℕ),
        ⌜UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
         UCompWordOk w cCfg uCfg⌝ *
        Assn.list uH (uCfg.header freshId freeTop) *
        Assn.list uCfg.compRec compRecL *
        Assn.list uCfg.freeId freeL *
        Assn.list uCfg.edgeOwner ownerL *
        idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap) *
        dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap) *
        vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U) := rfl

theorem uCompDS_intro {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {ds : DictState} {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    (hW : UCompWordOk w cCfg uCfg) :
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.compRec compRecL *
    Assn.list uCfg.freeId freeL *
    Assn.list uCfg.edgeOwner ownerL *
    idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap) *
    dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap) *
    vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U) ≤
      uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of freshId (Assn.le_iSup_of freeTop
    (Assn.le_iSup_of compRecL (Assn.le_iSup_of freeL (Assn.le_iSup_of ownerL le_rfl)))))
  rw [Assn.pure_of_holds ⟨hI, hW⟩, one_mul]

theorem noDebt_uCompDS (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) :
    Assn.NoDebt (uCompDS w uH cCfg uCfg G χ U idMap ds) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
      (((((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (noDebt_idxSet _ _ _)).mul
        (noDebt_dllBuckets _ _ _ _ _ _)).mul (noDebt_vsets _ _ _)

instance Affine.uCompDS {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState} :
    Affine (uCompDS w uH cCfg uCfg G χ U idMap ds) :=
  ⟨noDebt_uCompDS w uH cCfg uCfg G χ U idMap ds⟩

theorem WordFact.uCompDS {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState} :
    WordFact w (uCompDS w uH cCfg uCfg G χ U idMap ds)
      (IsStructurallySeparable G cCfg.κ U ∧ PsiDictInv idMap ds ∧ UCompWordOk w cCfg uCfg ∧
       uCfg.m = cCfg.m ∧ uCfg.κ = cCfg.κ ∧ uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
       (∀ id g, idMap id = some g → g ∈ U) ∧
       (∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g) ∧
       (∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂) ∧
       uH + 13 ≤ 2 ^ w ∧
       ds (3, 0) = some uCfg.dictH ∧ ds (3, 1) = some uCfg.dictK ∧ 16 * cCfg.m ≤ uCfg.dictK ∧
       SimpleTag2Empty cCfg.mode ds ∧ DictColorsFit cCfg.mode cCfg.κ ds ∧
       DictKeysFit cCfg.mode cCfg.n ds) := by
  refine WordFact.iSup fun freshId => WordFact.iSup fun freeTop =>
    WordFact.iSup fun compRecL => WordFact.iSup fun freeL => WordFact.iSup fun ownerL => ?_
  have hwf :=
    (((((((WordFact.pure (w := w)
        (UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
         UCompWordOk w cCfg uCfg)).mul
      (WordFact.list uH (uCfg.header freshId freeTop))).mul
      (WordFact.list uCfg.compRec compRecL)).mul
      (WordFact.list uCfg.freeId freeL)).mul
      (WordFact.list uCfg.edgeOwner ownerL)).mul
      (WordFact.idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap))).mul
      (WordFact.dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m
        (ueBucket uCfg.m idMap))).mul
      (WordFact.vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U))
  refine hwf.mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨hI, hW⟩, hhdr, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨hI.struct_sep, hI.psiDict, hW, hI.m_eq, hI.κ_eq, hI.dict_eq, hI.dictK_eq, hI.id_mem_U,
    ?_, hI.id_inj, ?_, hI.dictOpen, hI.dictCap, hI.dictCap_ge, hI.tag2_empty, hI.dictColorsFit,
    hI.dictKeysFit⟩
  · intro g hgU; obtain ⟨id, hid, hm⟩ := hI.U_mem_id g hgU
    exact ⟨id, lt_of_lt_of_le hid hI.fresh_le, hm⟩
  · have := hhdr (by simp [UCompCfg.header]); simpa [UCompCfg.header] using this

instance AtomWords.uCompDS {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState} :
    AtomWords w (uCompDS w uH cCfg uCfg G χ U idMap ds)
      (IsStructurallySeparable G cCfg.κ U ∧ PsiDictInv idMap ds ∧ UCompWordOk w cCfg uCfg ∧
       uCfg.m = cCfg.m ∧ uCfg.κ = cCfg.κ ∧ uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
       (∀ id g, idMap id = some g → g ∈ U) ∧
       (∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g) ∧
       (∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂) ∧
       uH + 13 ≤ 2 ^ w ∧
       ds (3, 0) = some uCfg.dictH ∧ ds (3, 1) = some uCfg.dictK ∧ 16 * cCfg.m ≤ uCfg.dictK ∧
       SimpleTag2Empty cCfg.mode ds ∧ DictColorsFit cCfg.mode cCfg.κ ds ∧
       DictKeysFit cCfg.mode cCfg.n ds) :=
  ⟨WordFact.uCompDS⟩

/-! ### Pure helper lemmas for `UCompDS` queries and updates -/

/-- `UCompInv.card_eq`: `U.card + freeTop = freshId`. -/
theorem UCompInv.card_add_freeTop {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL) :
    U.card + freeTop = freshId := by
  let liveIds : Finset ℕ := (Finset.range freshId).filter fun id => (idMap id).isSome
  let freeIds : Finset ℕ := (Finset.range freshId).filter fun id => idMap id = none
  have hpart : liveIds.card + freeIds.card = freshId := by
    have hdisj : Disjoint liveIds freeIds := by
      rw [Finset.disjoint_left]
      intro id h1 h2
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2
      simp [hb] at ha
    have hunion : liveIds ∪ freeIds = Finset.range freshId := by
      ext id; simp only [liveIds, freeIds, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases idMap id <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hfree_eq : freeIds = (freeL.take freeTop).toFinset := by
    ext id; simp only [freeIds, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact (hI.free_mem_iff id).symm
  have hfree_card : freeIds.card = freeTop := by
    rw [hfree_eq, List.toFinset_card_of_nodup hI.free_nodup, List.length_take, hI.freeL_len]
    have := hI.fresh_le; have := hI.freeTop_le; omega
  have hlive_card : liveIds.card = U.card := by
    refine Finset.card_bij (fun id h => (idMap id).get (Finset.mem_filter.mp h).2) ?_ ?_ ?_
    · intro id h
      have hsome := (Finset.mem_filter.mp h).2
      exact hI.id_mem_U id _ (Option.some_get hsome).symm
    · intro id₁ h₁ id₂ h₂ heq
      have hs1 := (Finset.mem_filter.mp h₁).2
      have hs2 := (Finset.mem_filter.mp h₂).2
      exact hI.id_inj id₁ id₂ _ (Option.some_get hs1).symm (heq ▸ (Option.some_get hs2).symm)
    · intro g hgU
      obtain ⟨id, hid, hm⟩ := hI.U_mem_id g hgU
      refine ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hid, by simp [hm]⟩, ?_⟩
      simp [hm]
  omega

/-- Under `UCompInv`, `ds (keyPsi x c) = none` iff `c ∉ assignedColors U x`. -/
theorem UCompInv.psi_none_iff_not_assigned {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    (x c : ℕ) :
    ds (keyPsi x c) = none ↔ c ∉ assignedColors U x := by
  rw [mem_assignedColors]; push Not
  constructor
  · intro hnone g hgU
    obtain ⟨id, _, hm⟩ := hI.U_mem_id g hgU
    exact (hI.psiDict x c).2 hnone id g hm
  · intro hall
    rcases Option.eq_none_or_eq_some (ds (keyPsi x c)) with h0 | ⟨id, hid⟩
    · exact h0
    · obtain ⟨g, hm, hgc⟩ := (hI.psiDict x c).1 id hid
      exact absurd hgc (hall g (hI.id_mem_U id g hm))

/-- Under `UCompInv`, if `ds (keyPsi x c) = some id` then `id < cCfg.m` (hence `id + 1 < 2 ^ w`). -/
theorem UCompInv.psi_val_lt {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    {x c id : ℕ} (hget : ds (keyPsi x c) = some id) : id < cCfg.m := by
  obtain ⟨g, hm, _⟩ := (hI.psiDict x c).1 id hget
  by_contra hge
  have := hI.id_ge_fresh id (by have := hI.fresh_le; omega)
  rw [this] at hm; cases hm

private theorem miss_update_of_not_mem {G : EdgeGraph ℕ ℕ} {κ e x : ℕ} {χ : ℕ → Option ℕ}
    {val : Option ℕ} (hx : x ∉ G.ends e) :
    G.miss κ (Function.update χ e val) x = G.miss κ χ x := by
  ext c; simp only [EdgeGraph.mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e' _ => forall_congr' fun hxe' => ?_
  have hne : e' ≠ e := fun h => hx (h ▸ hxe')
  rw [Function.update_of_ne hne]

/-- Updating `cbarVSetState` when edge `e` (with `χ e = some cOld`) is uncolored (`none`):
for each endpoint `x ∈ {u, v}`, insert `cOld` iff `cOld ∉ assignedColors U x`. -/
theorem cbarVSetState_update_none {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {e u v cOld : ℕ}
    (hproper : G.IsPartialColoring cCfg.κ χ) (he : e ∈ G.edges) (hend : G.ends e = s(u, v))
    (hce : χ e = some cOld) (hu : u < cCfg.n) (hv : v < cCfg.n) :
    let st0 := cbarVSetState cCfg G χ U
    let st1 := if cOld ∉ assignedColors U u then vsetsInsertState st0 u cOld else st0
    let st2 := if cOld ∉ assignedColors U v then vsetsInsertState st1 v cOld else st1
    st2 = cbarVSetState cCfg G (Function.update χ e none) U := by
  intro st0 st1 st2
  have huA : u ∈ activeVerts G cCfg.n := mem_activeVerts_of_edge he (hend ▸ Sym2.mem_mk_left u v) hu
  have hvA : v ∈ activeVerts G cCfg.n := mem_activeVerts_of_edge he (hend ▸ Sym2.mem_mk_right u v) hv
  have hst1_T : st1.T = activeVerts G cCfg.n := by
    dsimp only [st1, st0, vsetsInsertState]; split_ifs <;> rfl
  have hst1_cap : st1.cap = fun x => cCfg.mode.cap cCfg.κ (G.deg x) := by
    dsimp only [st1, st0, vsetsInsertState]; split_ifs <;> rfl
  have hst1_S : ∀ x, st1.S x =
      if x = u ∧ cOld ∉ assignedColors U u ∧ 1 ≤ cOld ∧ cOld ≤ cCfg.mode.cap cCfg.κ (G.deg u)
      then insert cOld (st0.S u) else st0.S x := by
    intro x; dsimp only [st1]
    by_cases hna : cOld ∉ assignedColors U u
    · simp only [hna, not_false_eq_true, true_and, ↓reduceIte, vsetsInsertState, st0, cbarVSetState, huA]
      by_cases hbounds : 1 ≤ cOld ∧ cOld ≤ cCfg.mode.cap cCfg.κ (G.deg u)
      · simp only [hbounds, and_self, ↓reduceIte]
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [hxu]
      · simp only [hbounds, and_false, ↓reduceIte]
    · simp [hna]
  have hst2_T : st2.T = activeVerts G cCfg.n := by
    dsimp only [st2, vsetsInsertState]; split_ifs <;> exact hst1_T
  have hst2_cap : st2.cap = fun x => cCfg.mode.cap cCfg.κ (G.deg x) := by
    dsimp only [st2, vsetsInsertState]; split_ifs <;> exact hst1_cap
  have hcb := hproper.color_bounds he hce
  have hst2_S : ∀ x, st2.S x =
      if x = v ∧ cOld ∉ assignedColors U v ∧ 1 ≤ cOld ∧ cOld ≤ cCfg.mode.cap cCfg.κ (G.deg v)
      then insert cOld (st1.S v) else st1.S x := by
    intro x; dsimp only [st2]
    by_cases hna : cOld ∉ assignedColors U v
    · simp only [hna, not_false_eq_true, true_and, ↓reduceIte, vsetsInsertState, hst1_T, hst1_cap, hvA]
      by_cases hbounds : 1 ≤ cOld ∧ cOld ≤ cCfg.mode.cap cCfg.κ (G.deg v)
      · simp only [hbounds, and_self, ↓reduceIte]
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [hxv]
      · simp only [hbounds, and_false, ↓reduceIte]
    · simp [hna]
  have hS2 : st2.S = (cbarVSetState cCfg G (Function.update χ e none) U).S := by
    funext x
    rw [hst2_S x]
    have huv : u ≠ v := G.ne_of_ends_eq he hend
    by_cases hxA : x ∈ activeVerts G cCfg.n
    · by_cases hxv : x = v
      · rcases hxv with rfl
        have hvu : x ≠ u := huv.symm
        have hmx := miss_update_none_of_mem hproper he (hend ▸ Sym2.mem_mk_right u x) hce
        simp only [true_and, hst1_S, hvu, false_and, ↓reduceIte, st0, cbarVSetState, hxA, hmx]
        by_cases hna : cOld ∉ assignedColors U x <;> by_cases hcap : cOld ≤ cCfg.mode.cap cCfg.κ (G.deg x)
        · simp only [hna, hcb.1, hcap, not_false_eq_true, and_self, ↓reduceIte]
          ext c; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc]
          constructor
          · rintro (rfl | ⟨⟨hm, hIcc⟩, hna'⟩)
            · exact ⟨⟨Or.inl rfl, hcb.1, hcap⟩, hna⟩
            · exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
          · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hm, hIcc⟩, hna'⟩
        · simp only [hna, hcb.1, hcap, and_false, ↓reduceIte]
          ext c; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hm, hIcc⟩, hna'⟩; exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
          · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
            · omega
            · exact ⟨⟨hm, hIcc⟩, hna'⟩
        · simp only [hna, false_and, ↓reduceIte]
          ext c; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hm, hIcc⟩, hna'⟩; exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
          · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
            · exact absurd hna' hna
            · exact ⟨⟨hm, hIcc⟩, hna'⟩
        · simp only [hna, false_and, ↓reduceIte]
          ext c; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hm, hIcc⟩, hna'⟩; exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
          · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
            · omega
            · exact ⟨⟨hm, hIcc⟩, hna'⟩
      · simp only [hxv, false_and, ↓reduceIte, hst1_S]
        by_cases hxu : x = u
        · rcases hxu with rfl
          have hmx := miss_update_none_of_mem hproper he (hend ▸ Sym2.mem_mk_left x v) hce
          simp only [true_and, st0, cbarVSetState, hxA, ↓reduceIte, hmx]
          by_cases hna : cOld ∉ assignedColors U x <;> by_cases hcap : cOld ≤ cCfg.mode.cap cCfg.κ (G.deg x)
          · simp only [hna, hcb.1, hcap, not_false_eq_true, and_self, ↓reduceIte]
            ext c; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc]
            constructor
            · rintro (rfl | ⟨⟨hm, hIcc⟩, hna'⟩)
              · exact ⟨⟨Or.inl rfl, hcb.1, hcap⟩, hna⟩
              · exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
            · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨hm, hIcc⟩, hna'⟩
          · simp only [hna, hcb.1, hcap, and_false, ↓reduceIte]
            ext c; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hm, hIcc⟩, hna'⟩; exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
            · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
              · omega
              · exact ⟨⟨hm, hIcc⟩, hna'⟩
          · simp only [hna, false_and, ↓reduceIte]
            ext c; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hm, hIcc⟩, hna'⟩; exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
            · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
              · exact absurd hna' hna
              · exact ⟨⟨hm, hIcc⟩, hna'⟩
          · simp only [hna, false_and, ↓reduceIte]
            ext c; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hm, hIcc⟩, hna'⟩; exact ⟨⟨Or.inr hm, hIcc⟩, hna'⟩
            · rintro ⟨⟨rfl | hm, hIcc⟩, hna'⟩
              · omega
              · exact ⟨⟨hm, hIcc⟩, hna'⟩
        · have hxnot : x ∉ G.ends e := by rw [hend, Sym2.mem_iff]; exact fun h => h.elim hxu hxv
          simp only [hxu, false_and, ↓reduceIte, st0, cbarVSetState, hxA,
            miss_update_of_not_mem hxnot]
    · have hxu : x ≠ u := fun h => hxA (h ▸ huA)
      have hxv : x ≠ v := fun h => hxA (h ▸ hvA)
      simp only [hxv, false_and, ↓reduceIte, hst1_S, hxu, st0, cbarVSetState, hxA]
  rcases st2 with ⟨T2, cap2, S2⟩
  dsimp only [cbarVSetState] at hst2_T hst2_cap hS2 ⊢
  rw [hst2_T, hst2_cap, hS2]

/-- Updating `cbarVSetState` when an uncolored edge `e` is colored with `cNew`:
delete `cNew` from both `u` and `v`. -/
theorem cbarVSetState_update_some {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {e u v cNew : ℕ}
    (_hproper : G.IsPartialColoring cCfg.κ χ) (he : e ∈ G.edges) (hend : G.ends e = s(u, v))
    (hnone : χ e = none) (hu : u < cCfg.n) (hv : v < cCfg.n) :
    vsetsDeleteState (vsetsDeleteState (cbarVSetState cCfg G χ U) u cNew) v cNew =
      cbarVSetState cCfg G (Function.update χ e (some cNew)) U := by
  have huA : u ∈ activeVerts G cCfg.n := mem_activeVerts_of_edge he (hend ▸ Sym2.mem_mk_left u v) hu
  have hvA : v ∈ activeVerts G cCfg.n := mem_activeVerts_of_edge he (hend ▸ Sym2.mem_mk_right u v) hv
  have huv : u ≠ v := G.ne_of_ends_eq he hend
  unfold vsetsDeleteState cbarVSetState
  dsimp only
  simp only [huA, ↓reduceIte]
  congr 1; funext x
  by_cases hxA : x ∈ activeVerts G cCfg.n
  · by_cases hxv : x = v
    · rcases hxv with rfl
      have hmx := miss_update_some_of_mem (κ := cCfg.κ) (cNew := cNew) he (hend ▸ Sym2.mem_mk_right u x) hnone
      simp only [Function.update_self, Function.update_of_ne huv.symm, hxA, ↓reduceIte, hmx]
      ext c; simp [and_assoc, and_left_comm]
    · rw [Function.update_of_ne hxv]
      by_cases hxu : x = u
      · rcases hxu with rfl
        have hmx := miss_update_some_of_mem (κ := cCfg.κ) (cNew := cNew) he (hend ▸ Sym2.mem_mk_left x v) hnone
        simp only [Function.update_self, hxA, ↓reduceIte, hmx]
        ext c; simp [and_assoc, and_left_comm]
      · rw [Function.update_of_ne hxu]
        have hxnot : x ∉ G.ends e := by rw [hend, Sym2.mem_iff]; exact fun h => h.elim hxu hxv
        simp only [hxA, ↓reduceIte, miss_update_of_not_mem hxnot]
  · have hxu : x ≠ u := fun h => hxA (h ▸ huA)
    have hxv : x ≠ v := fun h => hxA (h ▸ hvA)
    rw [Function.update_of_ne hxv, Function.update_of_ne hxu]
    simp only [hxA, ↓reduceIte]

/-- Updating `cbarVSetState` when inserting a u-edge `e = (u, v, α)` into `U`: delete `α` from `u`. -/
theorem cbarVSetState_insert_edge {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {e : UEdge ℕ ℕ}
    (he : e.edge ∈ G.edges) (hend : G.ends e.edge = s(e.center, e.leaf)) (hu : e.center < cCfg.n) :
    vsetsDeleteState (cbarVSetState cCfg G χ U) e.center e.color =
      cbarVSetState cCfg G χ (insert (.edge e) U) := by
  have huA : e.center ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge he (hend ▸ Sym2.mem_mk_left _ _) hu
  unfold vsetsDeleteState cbarVSetState
  simp only [huA, ↓reduceIte]
  congr 1; funext x
  by_cases hxu : x = e.center
  · rcases hxu with rfl
    simp only [Function.update_self, huA, ↓reduceIte]
    ext c
    simp only [Finset.mem_erase, Finset.mem_sdiff, mem_assignedColors, Finset.mem_insert]
    constructor
    · rintro ⟨hce, hmiss, hnot⟩
      refine ⟨hmiss, fun ⟨g, hg, hgc⟩ => ?_⟩
      rcases hg with rfl | hgU
      · simp [UComponent.colorAt, UEdge.colorAt] at hgc; exact hce hgc.symm
      · exact hnot ⟨g, hgU, hgc⟩
    · rintro ⟨hmiss, hnot⟩
      refine ⟨fun hce => hnot ⟨.edge e, Or.inl rfl, by simp [UComponent.colorAt, UEdge.colorAt, hce]⟩,
        hmiss, fun ⟨g, hgU, hgc⟩ => hnot ⟨g, Or.inr hgU, hgc⟩⟩
  · rw [Function.update_of_ne hxu]
    by_cases hxA : x ∈ activeVerts G cCfg.n
    · simp only [hxA, ↓reduceIte]
      ext c; simp only [Finset.mem_sdiff, mem_assignedColors, Finset.mem_insert]
      constructor
      · rintro ⟨hmiss, hnot⟩
        refine ⟨hmiss, fun ⟨g, hg, hgc⟩ => ?_⟩
        rcases hg with rfl | hgU
        · simp [UComponent.colorAt, UEdge.colorAt, hxu] at hgc
        · exact hnot ⟨g, hgU, hgc⟩
      · rintro ⟨hmiss, hnot⟩
        exact ⟨hmiss, fun ⟨g, hgU, hgc⟩ => hnot ⟨g, Or.inr hgU, hgc⟩⟩
    · simp only [hxA, ↓reduceIte]

/-- Updating `cbarVSetState` when inserting a u-fan `f = (u, v, w, α, β)` into `U`:
delete `α` from `u`, `β` from `v`, and `β` from `w`. -/
theorem cbarVSetState_insert_fan {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {f : UFan ℕ ℕ}
    (hf : IsStructurallyValid G cCfg.κ (.fan f))
    (hu : f.center < cCfg.n) (hv : f.leaf₁ < cCfg.n) (hw : f.leaf₂ < cCfg.n) :
    vsetsDeleteState (vsetsDeleteState (vsetsDeleteState (cbarVSetState cCfg G χ U)
      f.center f.alpha) f.leaf₁ f.beta) f.leaf₂ f.beta =
      cbarVSetState cCfg G χ (insert (.fan f) U) := by
  have huA : f.center ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge hf.2.2.2.2.1 (hf.2.2.2.2.2.1 ▸ Sym2.mem_mk_left _ _) hu
  have hvA : f.leaf₁ ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge hf.2.2.2.2.1 (hf.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _) hv
  have hwA : f.leaf₂ ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge hf.2.2.2.2.2.2.1 (hf.2.2.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _) hw
  have huv := hf.1; have huw := hf.2.1; have hvw := hf.2.2.1
  unfold vsetsDeleteState cbarVSetState
  dsimp only
  simp only [huA, ↓reduceIte]
  congr 1; funext x
  by_cases hxw : x = f.leaf₂
  · rcases hxw with rfl
    simp only [Function.update_self, Function.update_of_ne hvw.symm, Function.update_of_ne huw.symm,
      hwA, ↓reduceIte]
    ext c; simp only [Finset.mem_erase, Finset.mem_sdiff, mem_assignedColors, Finset.mem_insert]
    constructor
    · rintro ⟨hcb, hmiss, hnot⟩
      refine ⟨hmiss, fun ⟨g, hg, hgc⟩ => ?_⟩
      rcases hg with rfl | hgU
      · simp [UComponent.colorAt, UFan.colorAt, huw.symm] at hgc; exact hcb hgc.symm
      · exact hnot ⟨g, hgU, hgc⟩
    · rintro ⟨hmiss, hnot⟩
      refine ⟨fun hcb => hnot ⟨.fan f, Or.inl rfl, by simp [UComponent.colorAt, UFan.colorAt, huw.symm, hcb]⟩,
        hmiss, fun ⟨g, hgU, hgc⟩ => hnot ⟨g, Or.inr hgU, hgc⟩⟩
  · rw [Function.update_of_ne hxw]
    by_cases hxv : x = f.leaf₁
    · rcases hxv with rfl
      simp only [Function.update_self, Function.update_of_ne huv.symm, hvA, ↓reduceIte]
      ext c; simp only [Finset.mem_erase, Finset.mem_sdiff, mem_assignedColors, Finset.mem_insert]
      constructor
      · rintro ⟨hcb, hmiss, hnot⟩
        refine ⟨hmiss, fun ⟨g, hg, hgc⟩ => ?_⟩
        rcases hg with rfl | hgU
        · simp [UComponent.colorAt, UFan.colorAt, huv.symm] at hgc; exact hcb hgc.symm
        · exact hnot ⟨g, hgU, hgc⟩
      · rintro ⟨hmiss, hnot⟩
        refine ⟨fun hcb => hnot ⟨.fan f, Or.inl rfl, by simp [UComponent.colorAt, UFan.colorAt, huv.symm, hcb]⟩,
          hmiss, fun ⟨g, hgU, hgc⟩ => hnot ⟨g, Or.inr hgU, hgc⟩⟩
    · rw [Function.update_of_ne hxv]
      by_cases hxu : x = f.center
      · rcases hxu with rfl
        simp only [Function.update_self, huA, ↓reduceIte]
        ext c; simp only [Finset.mem_erase, Finset.mem_sdiff, mem_assignedColors, Finset.mem_insert]
        constructor
        · rintro ⟨hca, hmiss, hnot⟩
          refine ⟨hmiss, fun ⟨g, hg, hgc⟩ => ?_⟩
          rcases hg with rfl | hgU
          · simp [UComponent.colorAt, UFan.colorAt] at hgc; exact hca hgc.symm
          · exact hnot ⟨g, hgU, hgc⟩
        · rintro ⟨hmiss, hnot⟩
          refine ⟨fun hca => hnot ⟨.fan f, Or.inl rfl, by simp [UComponent.colorAt, UFan.colorAt, hca]⟩,
            hmiss, fun ⟨g, hgU, hgc⟩ => hnot ⟨g, Or.inr hgU, hgc⟩⟩
      · rw [Function.update_of_ne hxu]
        by_cases hxA : x ∈ activeVerts G cCfg.n
        · simp only [hxA, ↓reduceIte]
          ext c; simp only [Finset.mem_sdiff, mem_assignedColors, Finset.mem_insert]
          constructor
          · rintro ⟨hmiss, hnot⟩
            refine ⟨hmiss, fun ⟨g, hg, hgc⟩ => ?_⟩
            rcases hg with rfl | hgU
            · simp [UComponent.colorAt, UFan.colorAt, hxu, hxv, hxw] at hgc
            · exact hnot ⟨g, hgU, hgc⟩
          · rintro ⟨hmiss, hnot⟩
            exact ⟨hmiss, fun ⟨g, hgU, hgc⟩ => hnot ⟨g, Or.inr hgU, hgc⟩⟩
        · simp only [hxA, ↓reduceIte]

/-- Updating `cbarVSetState` when erasing a u-edge `e ∈ U`: re-insert `e.color` at `e.center` iff
`e.color ∈ (missVSetState cCfg G χ).S e.center`. -/
theorem cbarVSetState_erase_edge {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {e : UEdge ℕ ℕ}
    (hS : IsStructurallySeparable G cCfg.κ U) (hmem : .edge e ∈ U) (hu : e.center < cCfg.n) :
    let st0 := cbarVSetState cCfg G χ U
    (if e.color ∈ (missVSetState cCfg G χ).S e.center then vsetsInsertState st0 e.center e.color else st0) =
      cbarVSetState cCfg G χ (U.erase (.edge e)) := by
  intro st0
  have heV := hS.1 (.edge e) hmem
  have huA : e.center ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge heV.1 (heV.2.1 ▸ Sym2.mem_mk_left _ _) hu
  have hnot_other : e.color ∉ assignedColors (U.erase (.edge e)) e.center := by
    rw [mem_assignedColors]; rintro ⟨g, hg, hgc⟩
    have heq := hS.2.2 e.center g (Finset.mem_of_mem_erase hg) (.edge e) hmem e.color hgc
      (by simp [UComponent.colorAt, UEdge.colorAt])
    exact (Finset.ne_of_mem_erase hg) heq
  have hassign_other : ∀ x ≠ e.center, assignedColors (U.erase (.edge e)) x = assignedColors U x := by
    intro x hxu; ext c; simp only [mem_assignedColors, Finset.mem_erase]
    constructor
    · rintro ⟨g, ⟨_, hgU⟩, hgc⟩; exact ⟨g, hgU, hgc⟩
    · rintro ⟨g, hgU, hgc⟩
      refine ⟨g, ⟨?_, hgU⟩, hgc⟩
      rintro rfl; simp [UComponent.colorAt, UEdge.colorAt, hxu] at hgc
  by_cases hmiss : e.color ∈ (missVSetState cCfg G χ).S e.center
  · have hIcc : 1 ≤ e.color ∧ e.color ≤ cCfg.mode.cap cCfg.κ (G.deg e.center) := by
      simp only [missVSetState, huA, ↓reduceIte, Finset.mem_inter, Finset.mem_Icc] at hmiss
      exact hmiss.2
    simp only [hmiss, ↓reduceIte, vsetsInsertState, st0, cbarVSetState, huA, hIcc, and_self]
    congr 1; funext x
    by_cases hxu : x = e.center
    · rcases hxu with rfl
      simp only [Function.update_self, huA, ↓reduceIte]
      simp only [missVSetState, huA, ↓reduceIte] at hmiss
      ext c; simp only [Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨hm, hna⟩)
        · exact ⟨hmiss, hnot_other⟩
        · exact ⟨hm, fun h => hna (by
            rw [mem_assignedColors] at h ⊢; obtain ⟨g, hg, hgc⟩ := h
            exact ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)⟩
      · rintro ⟨hm, hna⟩
        by_cases hce : c = e.color
        · exact Or.inl hce
        · right; refine ⟨hm, fun h => hna ?_⟩
          rw [mem_assignedColors] at h ⊢; obtain ⟨g, hgU, hgc⟩ := h
          refine ⟨g, Finset.mem_erase.mpr ⟨?_, hgU⟩, hgc⟩
          rintro rfl; simp [UComponent.colorAt, UEdge.colorAt] at hgc; exact hce hgc.symm
    · rw [Function.update_of_ne hxu]
      by_cases hxA : x ∈ activeVerts G cCfg.n
      · simp only [hxA, ↓reduceIte, hassign_other x hxu]
      · simp only [hxA, ↓reduceIte]
  · simp only [hmiss, ↓reduceIte, st0, cbarVSetState]
    congr 1; funext x
    by_cases hxu : x = e.center
    · rcases hxu with rfl
      simp only [huA, ↓reduceIte]
      simp only [missVSetState, huA, ↓reduceIte] at hmiss
      ext c; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hm, hna⟩
        exact ⟨hm, fun h => hna (by
          rw [mem_assignedColors] at h ⊢; obtain ⟨g, hg, hgc⟩ := h
          exact ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)⟩
      · rintro ⟨hm, hna⟩
        refine ⟨hm, fun h => hna ?_⟩
        rw [mem_assignedColors] at h ⊢; obtain ⟨g, hgU, hgc⟩ := h
        refine ⟨g, Finset.mem_erase.mpr ⟨?_, hgU⟩, hgc⟩
        rintro rfl; simp [UComponent.colorAt, UEdge.colorAt] at hgc
        exact hmiss (hgc ▸ hm)
    · by_cases hxA : x ∈ activeVerts G cCfg.n
      · simp only [hxA, ↓reduceIte, hassign_other x hxu]
      · simp only [hxA, ↓reduceIte]

/-- Updating `cbarVSetState` when erasing a u-fan `f ∈ U`: re-insert `f.alpha` at `f.center`,
`f.beta` at `f.leaf₁`, and `f.beta` at `f.leaf₂` iff present in `missVSetState`. -/
theorem cbarVSetState_erase_fan {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {f : UFan ℕ ℕ}
    (hS : IsStructurallySeparable G cCfg.κ U) (hmem : .fan f ∈ U)
    (hu : f.center < cCfg.n) (hv : f.leaf₁ < cCfg.n) (hw : f.leaf₂ < cCfg.n) :
    let st0 := cbarVSetState cCfg G χ U
    let st1 := if f.alpha ∈ (missVSetState cCfg G χ).S f.center then vsetsInsertState st0 f.center f.alpha else st0
    let st2 := if f.beta ∈ (missVSetState cCfg G χ).S f.leaf₁ then vsetsInsertState st1 f.leaf₁ f.beta else st1
    let st3 := if f.beta ∈ (missVSetState cCfg G χ).S f.leaf₂ then vsetsInsertState st2 f.leaf₂ f.beta else st2
    st3 = cbarVSetState cCfg G χ (U.erase (.fan f)) := by
  intro st0 st1 st2 st3
  have hf := hS.1 (.fan f) hmem
  have huv := hf.1; have huw := hf.2.1; have hvw := hf.2.2.1
  have huA : f.center ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge hf.2.2.2.2.1 (hf.2.2.2.2.2.1 ▸ Sym2.mem_mk_left _ _) hu
  have hvA : f.leaf₁ ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge hf.2.2.2.2.1 (hf.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _) hv
  have hwA : f.leaf₂ ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge hf.2.2.2.2.2.2.1 (hf.2.2.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _) hw
  have hstep_ins : ∀ (st : VSetState) (z c : ℕ) (hzA : z ∈ activeVerts G cCfg.n),
      st.T = activeVerts G cCfg.n → st.cap = (fun x => cCfg.mode.cap cCfg.κ (G.deg x)) →
      let st' := if c ∈ (missVSetState cCfg G χ).S z then vsetsInsertState st z c else st
      st'.T = activeVerts G cCfg.n ∧ st'.cap = (fun x => cCfg.mode.cap cCfg.κ (G.deg x)) ∧
      (∀ x, st'.S x = if x = z ∧ c ∈ (missVSetState cCfg G χ).S z then insert c (st.S z) else st.S x) := by
    intro st z c hzA hT hcap; dsimp only
    by_cases hm : c ∈ (missVSetState cCfg G χ).S z
    · have hIcc : 1 ≤ c ∧ c ≤ cCfg.mode.cap cCfg.κ (G.deg z) := by
        simp only [missVSetState, hzA, ↓reduceIte, Finset.mem_inter, Finset.mem_Icc] at hm; exact hm.2
      simp only [hm, and_true, ↓reduceIte, vsetsInsertState, hT, hcap, hzA, hIcc, and_self]
      refine ⟨trivial, trivial, fun x => ?_⟩
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz]
    · simp only [hm, ↓reduceIte]; exact ⟨hT, hcap, fun _ => by simp⟩
  have h1 := hstep_ins st0 f.center f.alpha huA rfl rfl
  have h2 := hstep_ins st1 f.leaf₁ f.beta hvA h1.1 h1.2.1
  have h3 := hstep_ins st2 f.leaf₂ f.beta hwA h2.1 h2.2.1
  have h1S : ∀ x, st1.S x = if x = f.center ∧ f.alpha ∈ (missVSetState cCfg G χ).S f.center
      then insert f.alpha (st0.S f.center) else st0.S x := h1.2.2
  have h2S : ∀ x, st2.S x = if x = f.leaf₁ ∧ f.beta ∈ (missVSetState cCfg G χ).S f.leaf₁
      then insert f.beta (st1.S f.leaf₁) else st1.S x := h2.2.2
  have h3S : ∀ x, st3.S x = if x = f.leaf₂ ∧ f.beta ∈ (missVSetState cCfg G χ).S f.leaf₂
      then insert f.beta (st2.S f.leaf₂) else st2.S x := h3.2.2
  have hnot_other : ∀ z c, (UComponent.fan f).colorAt z = some c →
      c ∉ assignedColors (U.erase (.fan f)) z := by
    intro z c hfc
    rw [mem_assignedColors]; rintro ⟨g, hg, hgc⟩
    exact (Finset.ne_of_mem_erase hg) (hS.2.2 z g (Finset.mem_of_mem_erase hg) (.fan f) hmem c hgc hfc)
  have hpt : ∀ z c, z ∈ activeVerts G cCfg.n → (UComponent.fan f).colorAt z = some c →
      (if c ∈ (missVSetState cCfg G χ).S z then insert c (st0.S z) else st0.S z) =
        (cbarVSetState cCfg G χ (U.erase (.fan f))).S z := by
    intro z c hzA hfc
    have hno := hnot_other z c hfc
    by_cases hm : c ∈ (missVSetState cCfg G χ).S z
    · simp only [hm, ↓reduceIte, st0, cbarVSetState, hzA]
      simp only [missVSetState, hzA, ↓reduceIte] at hm
      ext k; simp only [Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨hk, hna⟩)
        · exact ⟨hm, hno⟩
        · exact ⟨hk, fun h => hna (by
            rw [mem_assignedColors] at h ⊢; obtain ⟨g, hg, hgc⟩ := h
            exact ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)⟩
      · rintro ⟨hk, hna⟩
        by_cases hkc : k = c
        · exact Or.inl hkc
        · right; refine ⟨hk, fun h => hna ?_⟩
          rw [mem_assignedColors] at h ⊢; obtain ⟨g, hgU, hgc⟩ := h
          refine ⟨g, Finset.mem_erase.mpr ⟨?_, hgU⟩, hgc⟩
          rintro rfl; rw [hfc] at hgc; exact hkc (Option.some.inj hgc.symm)
    · simp only [hm, ↓reduceIte, st0, cbarVSetState, hzA]
      simp only [missVSetState, hzA, ↓reduceIte] at hm
      ext k; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hk, hna⟩
        exact ⟨hk, fun h => hna (by
          rw [mem_assignedColors] at h ⊢; obtain ⟨g, hg, hgc⟩ := h
          exact ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)⟩
      · rintro ⟨hk, hna⟩
        refine ⟨hk, fun h => hna ?_⟩
        rw [mem_assignedColors] at h ⊢; obtain ⟨g, hgU, hgc⟩ := h
        refine ⟨g, Finset.mem_erase.mpr ⟨?_, hgU⟩, hgc⟩
        rintro rfl; rw [hfc] at hgc
        exact hm (Option.some.inj hgc ▸ hk)
  have hT3 : st3.T = activeVerts G cCfg.n := h3.1
  have hcap3 : st3.cap = fun x => cCfg.mode.cap cCfg.κ (G.deg x) := h3.2.1
  have hS3 : st3.S = (cbarVSetState cCfg G χ (U.erase (.fan f))).S := by
    funext x
    rw [h3S x]
    by_cases hxw : x = f.leaf₂
    · rcases hxw with rfl
      simp only [h2S, h1S, true_and, hvw.symm, huw.symm, false_and, ↓reduceIte]
      have h3' := hpt f.leaf₂ f.beta hwA (by simp [UComponent.colorAt, UFan.colorAt, huw.symm])
      exact h3'
    · simp only [hxw, false_and, ↓reduceIte, h2S]
      by_cases hxv : x = f.leaf₁
      · rcases hxv with rfl
        simp only [h1S, true_and, huv.symm, false_and, ↓reduceIte]
        have h2' := hpt f.leaf₁ f.beta hvA (by simp [UComponent.colorAt, UFan.colorAt, huv.symm])
        exact h2'
      · simp only [hxv, false_and, ↓reduceIte, h1S]
        by_cases hxu : x = f.center
        · rcases hxu with rfl
          simp only [true_and]
          have h1' := hpt f.center f.alpha huA (by simp [UComponent.colorAt, UFan.colorAt])
          exact h1'
        · simp only [hxu, false_and, ↓reduceIte]
          by_cases hxA : x ∈ activeVerts G cCfg.n
          · simp only [st0, cbarVSetState, hxA, ↓reduceIte]
            ext k; simp only [Finset.mem_sdiff, mem_assignedColors, Finset.mem_erase]
            constructor
            · rintro ⟨hk, hna⟩; exact ⟨hk, fun ⟨g, ⟨_, hgU⟩, hgc⟩ => hna ⟨g, hgU, hgc⟩⟩
            · rintro ⟨hk, hna⟩
              refine ⟨hk, fun ⟨g, hgU, hgc⟩ => hna ⟨g, ⟨?_, hgU⟩, hgc⟩⟩
              rintro rfl; simp [UComponent.colorAt, UFan.colorAt, hxu, hxv, hxw] at hgc
          · simp only [st0, cbarVSetState, hxA, ↓reduceIte]
  rcases st3 with ⟨T3, cap3, S3⟩
  dsimp only [cbarVSetState] at hT3 hcap3 hS3 ⊢
  rw [hT3, hcap3, hS3]

end Vizing.DS9