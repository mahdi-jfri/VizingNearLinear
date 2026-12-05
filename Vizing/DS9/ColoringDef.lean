module

public import Vizing.DS9.IntrusiveDLLDef
public import Vizing.DS9.DictKeys
public import Vizing.Coloring.Basic
public import Vizing.Bipartite.Basic
public import Vizing.DS.VertexSetsBasic
public import Vizing.DS.ColorCountDef

/-!
# Section 9 `ColoringDS`: representation, memory layout, and invariants

Formalizes the edge-coloring data structure of Section 9 (`ds.tex`, "Implementing an Edge
Coloring"), supporting both simple graphs (`cap(u) = deg(u) + 1`)
and loopless multigraphs (`cap(u) = min(2 * deg(u), κ)`):

* `PaletteMode`: `.simple` vs. `.multi` palette capacity mode.
* `ColoringCfg`: fixed-size memory layout (16-word header, local edge arrays `uArr`/`vArr`,
  reusable `O(n)` `degArr` and `addrMiss`, `activeArr`, `phiArr`, intrusive DLL buckets
  `ccHead`/`ccPrev`/`ccNext` for `χ^{-1}(c)`, `colorCount` for least-common colors, and `VertexSets`
  `missSet` for `miss_χ(u) ∩ [cap(u)]`, plus shared dictionary handle `dictH` and ghost capacity
  `dictK`).
* `PhiDictInv`: invariant relating `φ'_u(c)` to tagged keys `(4 * u, c)` in `DictState`.
* `SimpleTag2Empty`, `colReadyState`, `dictReadyState`: mode-aware static dictionary invariants
  (recording empty tag `2` in `.simple` mode and connecting directly to `dictCleanState`).
* `coloringDS w cH cfg G χ ds`: separation-logic assertion owning the full `ColoringDS` memory,
  with `Affine`, `AtomWords`, and pure state-transition lemmas for uncoloring and coloring an edge.
* Linear space bound: total pool span `∑_{u ∈ active} (2 * cap(u) + 2) ≤ 12 * m` in both simple
  and multigraph modes (`sum_missPool_le`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Palette mode and graph helpers -/

/-- Palette capacity mode for `missSet` and `cbarSet`:
* `.simple`: `cap(u) = deg(u) + 1` (Section 9, simple graphs).
* `.multi`: `cap(u) = min (2 * deg(u)) κ` (Appendix A, multigraphs in `O(m)` space; see
  `corrections/paper.md`, "Section 9 for multigraphs"). -/
inductive PaletteMode where
  | simple
  | multi
  deriving DecidableEq

/-- Encode `PaletteMode` as a machine word (`0` = simple, `1` = multi). -/
def PaletteMode.toNat : PaletteMode → ℕ
  | .simple => 0
  | .multi => 1

/-- Restricted palette capacity `cap(u)` for a vertex of degree `degU` with total palette `κ`. -/
def PaletteMode.cap (mode : PaletteMode) (κ degU : ℕ) : ℕ :=
  match mode with
  | .simple => degU + 1
  | .multi => min (2 * degU) κ

/-- Construct an `EdgeGraph ℕ ℕ` from equal-length endpoint lists `uL, vL` with no self-loops. -/
def natEdgeGraph (uL vL : List ℕ) (_hlen : uL.length = vL.length)
    (hloop : ∀ e < uL.length, uL.getD e 0 ≠ vL.getD e 0) : EdgeGraph ℕ ℕ where
  edges := Finset.range uL.length
  ends e := s(uL.getD e 0, vL.getD e 0)
  loopless e he := by
    rw [Sym2.mk_isDiag_iff]
    exact hloop e (Finset.mem_range.mp he)

/-- Active vertices of `G` in `{0, …, n - 1}`: vertices with positive degree in `G`. -/
def activeVerts (G : EdgeGraph ℕ ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun u => 0 < G.deg u

@[simp] theorem mem_activeVerts {G : EdgeGraph ℕ ℕ} {n u : ℕ} :
    u ∈ activeVerts G n ↔ u < n ∧ 0 < G.deg u := by
  simp [activeVerts]

theorem mem_activeVerts_of_edge {G : EdgeGraph ℕ ℕ} {n e u : ℕ}
    (he : e ∈ G.edges) (hu : u ∈ G.ends e) (hun : u < n) : u ∈ activeVerts G n := by
  rw [mem_activeVerts]
  refine ⟨hun, Finset.card_pos.mpr ⟨e, EdgeGraph.mem_incident.mpr ⟨he, hu⟩⟩⟩

/-- Handshaking lemma on `{0, …, n - 1}`: when every edge has endpoints `< n`,
`∑ u ∈ activeVerts G n, G.deg u = 2 * G.edges.card`. -/
theorem sum_deg_activeVerts {G : EdgeGraph ℕ ℕ} {n : ℕ}
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n) :
    ∑ u ∈ activeVerts G n, G.deg u = 2 * G.edges.card := by
  have hzero : ∑ u ∈ Finset.range n, G.deg u = ∑ u ∈ activeVerts G n, G.deg u := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
    simp only [activeVerts, Finset.mem_filter, hu, true_and, Nat.pos_iff_ne_zero, not_not] at hnot
    exact hnot
  rw [← hzero]
  simp only [EdgeGraph.deg, EdgeGraph.incident, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ G.edges,
      (∑ u ∈ Finset.range n, if u ∈ G.ends e then 1 else 0) = 2 := by
    intro e he
    have hcard : (G.ends e).toFinset.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag _ (G.loopless e he)
    have hsub : (G.ends e).toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.mpr (hends e he v (Sym2.mem_toFinset.mp hv))
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range n).filter (fun u => u ∈ G.ends e) = (G.ends e).toFinset := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Sym2.mem_toFinset]
      exact ⟨fun h => h.2, fun hv => ⟨hends e he v hv, hv⟩⟩
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.card_eq_sum_ones]

/-- Number of active vertices is at most `2 * |E(G)|`. -/
theorem card_activeVerts_le {G : EdgeGraph ℕ ℕ} {n : ℕ}
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n) :
    (activeVerts G n).card ≤ 2 * G.edges.card := by
  calc (activeVerts G n).card
      = ∑ _u ∈ activeVerts G n, 1 := by simp
    _ ≤ ∑ u ∈ activeVerts G n, G.deg u :=
        Finset.sum_le_sum fun u hu => (mem_activeVerts.mp hu).2
    _ = 2 * G.edges.card := sum_deg_activeVerts hends

/-- Unified linear-space pool bound for `VertexSets`: in both simple and multigraph modes,
`∑_{u ∈ activeVerts G n} (2 * mode.cap κ (G.deg u) + 2) ≤ 12 * |E(G)|`. -/
theorem sum_missPool_le {G : EdgeGraph ℕ ℕ} {n κ : ℕ} (mode : PaletteMode)
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n) :
    ∑ u ∈ activeVerts G n, (2 * mode.cap κ (G.deg u) + 2) ≤ 12 * G.edges.card := by
  have hsum := sum_deg_activeVerts hends
  have hcard := card_activeVerts_le hends
  cases mode with
  | simple =>
    have h1 : ∀ u ∈ activeVerts G n, 2 * PaletteMode.cap .simple κ (G.deg u) + 2 =
        2 * G.deg u + 4 := fun u _ => by simp only [PaletteMode.cap]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      smul_eq_mul, hsum]
    omega
  | multi =>
    have h1 : ∀ u ∈ activeVerts G n, 2 * PaletteMode.cap .multi κ (G.deg u) + 2 ≤
        4 * G.deg u + 2 := fun u _ => by
      simp only [PaletteMode.cap]
      have := min_le_left (2 * G.deg u) κ
      omega
    calc ∑ u ∈ activeVerts G n, (2 * PaletteMode.cap .multi κ (G.deg u) + 2)
        ≤ ∑ u ∈ activeVerts G n, (4 * G.deg u + 2) := Finset.sum_le_sum h1
      _ = 4 * (∑ u ∈ activeVerts G n, G.deg u) + (activeVerts G n).card * 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      _ ≤ 12 * G.edges.card := by rw [hsum]; omega

/-! ### `ColoringDS` layout, state projections, and invariants -/

/-- Memory layout configuration of `ColoringDS`. -/
structure ColoringCfg where
  n : ℕ
  m : ℕ
  κ : ℕ
  mode : PaletteMode
  uArr : ℕ
  vArr : ℕ
  degArr : ℕ
  activeArr : ℕ
  phiArr : ℕ
  ccHead : ℕ
  ccPrev : ℕ
  ccNext : ℕ
  ccBase : ℕ
  missH : ℕ
  addrMiss : ℕ
  touchedMiss : ℕ
  poolMiss : ℕ
  dictH : ℕ
  /-- Capacity `K` of the shared dynamic dictionary (`ds (3, 1) = some dictK`, ghost field not
  stored in the 16-word RAM header). -/
  dictK : ℕ

/-- The `VSetCfg` of `missSet` inside `ColoringDS`. -/
def ColoringCfg.missVSetCfg (cfg : ColoringCfg) : VSetCfg where
  n := cfg.n
  maxT := 2 * cfg.m
  poolCap := 12 * cfg.m
  addrBase := cfg.addrMiss
  touchedBase := cfg.touchedMiss
  poolBase := cfg.poolMiss

/-- The 16-word header list stored at `cH .. cH + 15`. -/
def ColoringCfg.header (cfg : ColoringCfg) (actLen : ℕ) : List ℕ :=
  [cfg.n, cfg.m, cfg.κ, cfg.mode.toNat, actLen,
   cfg.uArr, cfg.vArr, cfg.degArr, cfg.activeArr, cfg.phiArr,
   cfg.ccHead, cfg.ccPrev, cfg.ccNext, cfg.ccBase, cfg.missH, cfg.dictH]

@[simp, sep_len] theorem ColoringCfg.header_length (cfg : ColoringCfg) (actLen : ℕ) :
    (cfg.header actLen).length = 16 := rfl

/-- Bucket assignment for `χ^{-1}(c)`: edge `e < m` sits in bucket `0` if uncolored or `c` if
colored `some c`; indices `e ≥ m` are in `none`. -/
def colBucket (m : ℕ) (χ : ℕ → Option ℕ) (e : ℕ) : Option ℕ :=
  if e < m then some ((χ e).getD 0) else none

/-- 0-based color-count function passed to `colorCount`: `c0 ↦ |χ^{-1}(c0 + 1)|`. -/
def colCountFn (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (c0 : ℕ) : ℕ :=
  G.colorCount χ (c0 + 1)

/-- `VSetState` representing `miss_χ(u) ∩ [cap(u)]` for all active vertices `u`. -/
def missVSetState (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) : VSetState where
  T := activeVerts G cfg.n
  cap u := cfg.mode.cap cfg.κ (G.deg u)
  S u := if u ∈ activeVerts G cfg.n then
      G.miss cfg.κ χ u ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u))
    else ∅

/-- Dictionary invariant for `φ'`: tagged key `(4 * u, c)` stores `some e` iff `e ∈ G.edges` is
incident to `u` and has `χ e = some c`. -/
def PhiDictInv (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (ds : DictState) : Prop :=
  ∀ u c,
    (∀ e, ds (keyPhi u c) = some e → e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = some c) ∧
    (ds (keyPhi u c) = none → ∀ e ∈ G.edges, u ∈ G.ends e → χ e ≠ some c)

/-- Graph-part invariant of `ColoringDS` (unchanged by edge recolorings). -/
structure ColoringGraphInv (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (uL vL degL activeL : List ℕ) (actLen : ℕ) : Prop where
  m_pos : 1 ≤ cfg.m
  κ_pos : 1 ≤ cfg.κ
  edges_eq : G.edges = Finset.range cfg.m
  uL_len : uL.length = cfg.m
  vL_len : vL.length = cfg.m
  ends_eq : ∀ e < cfg.m,
    uL.getD e 0 < cfg.n ∧ vL.getD e 0 < cfg.n ∧ G.ends e = s(uL.getD e 0, vL.getD e 0)
  degL_len : degL.length = cfg.n
  degL_eq : ∀ u < cfg.n, degL.getD u 0 = G.deg u
  activeL_len : activeL.length = 2 * cfg.m
  actLen_eq : actLen = (activeVerts G cfg.n).card
  actLen_le : actLen ≤ 2 * cfg.m
  active_nodup : (activeL.take actLen).Nodup
  active_toFinset : (activeL.take actLen).toFinset = activeVerts G cfg.n
  active_zero : ∀ i, actLen ≤ i → i < 2 * cfg.m → activeL.getD i 0 = 0

/-- Compatibility of an optional dictionary color bound with `ColoringDS`/`UCompDS`:
whenever `ds keyDictColors = some κB`, the mode is `.simple` and `κ ≤ κB`. -/
def DictColorsFit (mode : PaletteMode) (κ : ℕ) (ds : DictState) : Prop :=
  ∀ κB, ds keyDictColors = some κB → mode = .simple ∧ κ ≤ κB

theorem dictColorsFit_of_none {mode : PaletteMode} {κ : ℕ} {ds : DictState}
    (h : ds keyDictColors = none) : DictColorsFit mode κ ds :=
  fun _ hsome => by rw [h] at hsome; cases hsome

theorem dictColorsFit_of_clean {mode : PaletteMode} {κ D K : ℕ} {ds : DictState}
    (h : dictCleanState D K ds) : DictColorsFit mode κ ds :=
  dictColorsFit_of_none h.colors_none

theorem DictColorsFit.colorInRange_of_le {mode : PaletteMode} {κ : ℕ} {ds : DictState}
    (h : DictColorsFit mode κ ds) {c : ℕ} (hc : c ≤ κ) : ColorInRange ds c :=
  fun κB hκB => le_trans hc (h κB hκB).2

theorem DictColorsFit.colors_none_of_multi {κ : ℕ} {ds : DictState}
    (h : DictColorsFit .multi κ ds) : ds keyDictColors = none := by
  cases hcol : ds keyDictColors with
  | none => rfl
  | some κB => exact absurd (h κB hcol).1 (by decide)

theorem DictColorsFit.colorInRange_of_multi {κ : ℕ} {ds : DictState}
    (h : DictColorsFit .multi κ ds) (k2 : ℕ) : ColorInRange ds k2 :=
  colorInRange_of_none h.colors_none_of_multi k2

theorem DictColorsFit.of_eq_colors {mode : PaletteMode} {κ : ℕ} {ds ds' : DictState}
    (heq : ds' keyDictColors = ds keyDictColors) (h : DictColorsFit mode κ ds) :
    DictColorsFit mode κ ds' :=
  fun κB hκB => h κB (heq ▸ hκB)

theorem DictColorsFit.update_of_tag_lt_three {mode : PaletteMode} {κ : ℕ} {ds : DictState}
    (h : DictColorsFit mode κ ds) {k : ℕ × ℕ} (hk : k.1 % 4 < 3) (v : Option ℕ) :
    DictColorsFit mode κ (Function.update ds k v) := by
  have hne : keyDictColors ≠ k := fun heq => by subst heq; simp [keyDictColors] at hk
  exact h.of_eq_colors (Function.update_of_ne hne v ds)

/-- Compatibility of an optional dictionary key bound with `ColoringDS`/`UCompDS`:
whenever `ds keyDictKeys = some B`, the mode is `.simple` and `4 * n ≤ B`. -/
def DictKeysFit (mode : PaletteMode) (n : ℕ) (ds : DictState) : Prop :=
  ∀ B, ds keyDictKeys = some B → mode = .simple ∧ 4 * n ≤ B

theorem dictKeysFit_of_none {mode : PaletteMode} {n : ℕ} {ds : DictState}
    (h : ds keyDictKeys = none) : DictKeysFit mode n ds :=
  fun _ hsome => by rw [h] at hsome; cases hsome

theorem dictKeysFit_of_clean {mode : PaletteMode} {n D K : ℕ} {ds : DictState}
    (h : dictCleanState D K ds) : DictKeysFit mode n ds :=
  dictKeysFit_of_none h.keys_none

theorem DictKeysFit.keyInRange_of_lt {mode : PaletteMode} {n : ℕ} {ds : DictState}
    (h : DictKeysFit mode n ds) {u t : ℕ} (hu : u < n) (ht : t < 4) :
    KeyInRange ds (4 * u + t) :=
  fun B hB => by have := (h B hB).2; omega

theorem DictKeysFit.keyInRange_four_mul {mode : PaletteMode} {n : ℕ} {ds : DictState}
    (h : DictKeysFit mode n ds) {u : ℕ} (hu : u < n) :
    KeyInRange ds (4 * u) :=
  h.keyInRange_of_lt hu (t := 0) (by omega)

theorem DictKeysFit.keys_none_of_multi {n : ℕ} {ds : DictState}
    (h : DictKeysFit .multi n ds) : ds keyDictKeys = none := by
  cases hkeys : ds keyDictKeys with
  | none => rfl
  | some B => exact absurd (h B hkeys).1 (by decide)

theorem DictKeysFit.keyInRange_of_multi {n : ℕ} {ds : DictState}
    (h : DictKeysFit .multi n ds) (k1 : ℕ) : KeyInRange ds k1 :=
  keyInRange_of_none h.keys_none_of_multi k1

theorem DictKeysFit.of_eq_keys {mode : PaletteMode} {n : ℕ} {ds ds' : DictState}
    (heq : ds' keyDictKeys = ds keyDictKeys) (h : DictKeysFit mode n ds) :
    DictKeysFit mode n ds' :=
  fun B hB => h B (heq ▸ hB)

theorem DictKeysFit.update_of_tag_lt_three {mode : PaletteMode} {n : ℕ} {ds : DictState}
    (h : DictKeysFit mode n ds) {k : ℕ × ℕ} (hk : k.1 % 4 < 3) (v : Option ℕ) :
    DictKeysFit mode n (Function.update ds k v) := by
  have hne : keyDictKeys ≠ k := fun heq => by subst heq; simp [keyDictKeys] at hk
  exact h.of_eq_keys (Function.update_of_ne hne v ds)

/-- Coloring-part invariant of `ColoringDS` (updated by edge recolorings). Records that the shared
dictionary is open at handle `cfg.dictH` with capacity `cfg.dictK ≥ 16 * cfg.m`, that in
`PaletteMode.simple` no tag-`2` key is live, and that any active color or key bound fits `cfg`. -/
structure ColoringStateInv (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (phiL : List ℕ) (ds : DictState) : Prop where
  proper : G.IsPartialColoring cfg.κ χ
  phiL_len : phiL.length = cfg.m
  phiL_eq : ∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0
  phiDict : PhiDictInv G χ ds
  dictOpen : ds (3, 0) = some cfg.dictH
  dictCap : ds (3, 1) = some cfg.dictK
  dictCap_ge : 16 * cfg.m ≤ cfg.dictK
  tag2_empty : cfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none
  dictColorsFit : DictColorsFit cfg.mode cfg.κ ds
  dictKeysFit : DictKeysFit cfg.mode cfg.n ds

/-- In `PaletteMode.simple`, no tag-`2` dictionary key is live (used as a named `Prop` in
`WordFact`/`AtomWords` so downstream `tauto` calls do not split on top-level implications). -/
def SimpleTag2Empty (mode : PaletteMode) (ds : DictState) : Prop :=
  mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none

/-- Mode-aware dictionary precondition/postcondition for `ColoringDS` (`colInit`/`colClear`):
open at `(D, K)`, no live tag-`0` (`φ'`) keys, and in `.simple` mode no live tag-`2` keys. -/
def colReadyState (mode : PaletteMode) (D K : ℕ) (ds : DictState) : Prop :=
  ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
  (∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds k = none) ∧
  (mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none)

/-- Mode-aware dictionary precondition/postcondition for the full `DS9` pair (`ds9Init`/`ds9Clear`):
open at `(D, K)`, no live tag-`0` (`φ'`) or tag-`1` (`ψ`) keys, and in `.simple` mode no live
tag-`2` keys. Equivalent to `dictCleanState D K ds` when `mode = .simple`. -/
def dictReadyState (mode : PaletteMode) (D K : ℕ) (ds : DictState) : Prop :=
  ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
  (∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds k = none) ∧
  (∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none) ∧
  (mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none)

theorem colReadyState_of_clean {mode : PaletteMode} {D K : ℕ} {ds : DictState}
    (h : dictCleanState D K ds) : colReadyState mode D K ds :=
  ⟨h.open_eq, h.cap_eq, h.tag0_empty, fun _ => h.tag2_empty⟩

theorem dictReadyState_of_clean {mode : PaletteMode} {D K : ℕ} {ds : DictState}
    (h : dictCleanState D K ds) : dictReadyState mode D K ds :=
  ⟨h.open_eq, h.cap_eq, h.tag0_empty, h.tag1_empty, fun _ => h.tag2_empty⟩

theorem dictReadyState.to_colReadyState {mode : PaletteMode} {D K : ℕ} {ds : DictState}
    (h : dictReadyState mode D K ds) : colReadyState mode D K ds :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem dictReadyState_simple_iff {D K : ℕ} {ds : DictState} :
    (dictReadyState .simple D K ds ∧ ds keyDictColors = none ∧ ds keyDictKeys = none) ↔
      dictCleanState D K ds :=
  ⟨fun ⟨h, hcol, hkeys⟩ =>
     dictCleanState_of_tags h.1 h.2.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.2 rfl) hcol hkeys,
   fun h => ⟨dictReadyState_of_clean h, h.colors_none, h.keys_none⟩⟩

theorem dictCleanState_of_colReadyState_simple {D K : ℕ} {ds : DictState}
    (h : colReadyState .simple D K ds) (h1 : ∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none)
    (hcol : ds keyDictColors = none) (hkeys : ds keyDictKeys = none) :
    dictCleanState D K ds :=
  dictCleanState_of_tags h.1 h.2.1 h.2.2.1 h1 (h.2.2.2 rfl) hcol hkeys

theorem dictCleanState_of_dictReadyState_multi {D K : ℕ} {ds : DictState}
    (h : dictReadyState .multi D K ds) (h2 : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none)
    (hcol : ds keyDictColors = none) (hkeys : ds keyDictKeys = none) :
    dictCleanState D K ds :=
  dictCleanState_of_tags h.1 h.2.1 h.2.2.1 h.2.2.2.1 h2 hcol hkeys

/-- Word-size preconditions for `ColoringDS`: all vertex keys `4 * u + 2`, edge IDs `e + 1`,
colors `c + 1`, and pool pointers fit in `w`-bit words. -/
structure ColoringWordOk (w : ℕ) (cfg : ColoringCfg) : Prop where
  key_lt : 4 * cfg.n + 2 < 2 ^ w
  m_lt : cfg.m < 2 ^ w
  κ_lt : cfg.κ + 1 < 2 ^ w
  one_lt : 1 < 2 ^ w
  pool_pos : 0 < cfg.poolMiss

/-- Full separation-logic assertion of `ColoringDS` at header `cH` for graph `G`, partial coloring
`χ`, and dictionary state `ds`. -/
def coloringDS (w cH : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ)
    (ds : DictState) : Assn :=
  ⨆ (uL : List ℕ) (vL : List ℕ) (degL : List ℕ) (activeL : List ℕ) (phiL : List ℕ) (actLen : ℕ),
    ⌜ColoringGraphInv cfg G uL vL degL activeL actLen ∧
     ColoringStateInv cfg G χ phiL ds ∧
     ColoringWordOk w cfg⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL *
    Assn.list cfg.vArr vL *
    Assn.list cfg.degArr degL *
    Assn.list cfg.activeArr activeL *
    Assn.list cfg.phiArr phiL *
    dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
    colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
    vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)

theorem coloringDS_eq (w cH : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ)
    (ds : DictState) :
    coloringDS w cH cfg G χ ds =
      ⨆ (uL : List ℕ) (vL : List ℕ) (degL : List ℕ) (activeL : List ℕ) (phiL : List ℕ) (actLen : ℕ),
        ⌜ColoringGraphInv cfg G uL vL degL activeL actLen ∧
         ColoringStateInv cfg G χ phiL ds ∧
         ColoringWordOk w cfg⌝ *
        Assn.list cH (cfg.header actLen) *
        Assn.list cfg.uArr uL *
        Assn.list cfg.vArr vL *
        Assn.list cfg.degArr degL *
        Assn.list cfg.activeArr activeL *
        Assn.list cfg.phiArr phiL *
        dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
        colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
        vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ) := rfl

theorem coloringDS_intro {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} {uL vL degL activeL phiL : List ℕ} {actLen : ℕ}
    (hG : ColoringGraphInv cfg G uL vL degL activeL actLen)
    (hS : ColoringStateInv cfg G χ phiL ds) (hW : ColoringWordOk w cfg) :
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL *
    Assn.list cfg.vArr vL *
    Assn.list cfg.degArr degL *
    Assn.list cfg.activeArr activeL *
    Assn.list cfg.phiArr phiL *
    dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
    colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
    vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ) ≤
      coloringDS w cH cfg G χ ds * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of uL (Assn.le_iSup_of vL (Assn.le_iSup_of degL
    (Assn.le_iSup_of activeL (Assn.le_iSup_of phiL (Assn.le_iSup_of actLen le_rfl))))))
  rw [Assn.pure_of_holds ⟨hG, hS, hW⟩, one_mul]

theorem noDebt_coloringDS (w cH : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) : Assn.NoDebt (coloringDS w cH cfg G χ ds) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
      (((((((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (noDebt_dllBuckets _ _ _ _ _ _)).mul
        (noDebt_colorCount _ _ _ _)).mul (noDebt_vsets _ _ _)

instance Affine.coloringDS {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} : Affine (coloringDS w cH cfg G χ ds) :=
  ⟨noDebt_coloringDS w cH cfg G χ ds⟩

theorem WordFact.coloringDS {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} :
    WordFact w (coloringDS w cH cfg G χ ds)
      (G.IsPartialColoring cfg.κ χ ∧ PhiDictInv G χ ds ∧ ColoringWordOk w cfg ∧
       G.edges = Finset.range cfg.m ∧ 1 ≤ cfg.m ∧ 1 ≤ cfg.κ ∧
       cfg.dictH < 2 ^ w ∧ cH + 16 ≤ 2 ^ w ∧
       ds (3, 0) = some cfg.dictH ∧ ds (3, 1) = some cfg.dictK ∧ 16 * cfg.m ≤ cfg.dictK ∧
       SimpleTag2Empty cfg.mode ds ∧ DictColorsFit cfg.mode cfg.κ ds ∧
       DictKeysFit cfg.mode cfg.n ds) := by
  refine WordFact.iSup fun uL => WordFact.iSup fun vL => WordFact.iSup fun degL =>
    WordFact.iSup fun activeL => WordFact.iSup fun phiL => WordFact.iSup fun actLen => ?_
  have hwf :=
    ((((((((WordFact.pure (w := w)
        (ColoringGraphInv cfg G uL vL degL activeL actLen ∧
         ColoringStateInv cfg G χ phiL ds ∧
         ColoringWordOk w cfg)).mul
      (WordFact.list cH (cfg.header actLen))).mul
      (WordFact.list cfg.uArr uL)).mul
      (WordFact.list cfg.vArr vL)).mul
      (WordFact.list cfg.degArr degL)).mul
      (WordFact.list cfg.activeArr activeL)).mul
      (WordFact.list cfg.phiArr phiL)).mul
      (WordFact.dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ))).mul
      (WordFact.colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ))
  refine (hwf.mul (WordFact.vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ))).mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG, hS, hW⟩, hHdrEnd, hHdrWords⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
  have h16 : cH + 16 ≤ 2 ^ w := hHdrEnd (by simp [ColoringCfg.header])
  have hD : cfg.dictH < 2 ^ w := hHdrWords cfg.dictH (by simp [ColoringCfg.header])
  exact ⟨hS.proper, hS.phiDict, hW, hG.edges_eq, hG.m_pos, hG.κ_pos, hD, h16,
    hS.dictOpen, hS.dictCap, hS.dictCap_ge, hS.tag2_empty, hS.dictColorsFit, hS.dictKeysFit⟩

instance AtomWords.coloringDS {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} :
    AtomWords w (coloringDS w cH cfg G χ ds)
      (G.IsPartialColoring cfg.κ χ ∧ PhiDictInv G χ ds ∧ ColoringWordOk w cfg ∧
       G.edges = Finset.range cfg.m ∧ 1 ≤ cfg.m ∧ 1 ≤ cfg.κ ∧
       cfg.dictH < 2 ^ w ∧ cH + 16 ≤ 2 ^ w ∧
       ds (3, 0) = some cfg.dictH ∧ ds (3, 1) = some cfg.dictK ∧ 16 * cfg.m ≤ cfg.dictK ∧
       SimpleTag2Empty cfg.mode ds ∧ DictColorsFit cfg.mode cfg.κ ds ∧
       DictKeysFit cfg.mode cfg.n ds) :=
  ⟨WordFact.coloringDS⟩

/-- Any dictionary state whose live `tag = 0` (`φ'`) keys all come from endpoints of colored edges
`e < m` has at most `2 * m` live keys of tag `0` (hence `≤ K / 8` whenever `16 * m ≤ K`). -/
theorem liveTagCardLe_tag0_of_edges {G : EdgeGraph ℕ ℕ} {m : ℕ} {uL vL : List ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState}
    (hends : ∀ e < m, G.ends e = s(uL.getD e 0, vL.getD e 0))
    (hdom : ∀ u c, ds (keyPhi u c) ≠ none → ∃ e < m, u ∈ G.ends e ∧ χ e = some c) :
    LiveTagCardLe ds 0 (2 * m) := by
  let f : ℕ → Finset (ℕ × ℕ) := fun e =>
    match χ e with
    | none => ∅
    | some c => {keyPhi (uL.getD e 0) c, keyPhi (vL.getD e 0) c}
  let S : Finset (ℕ × ℕ) := (Finset.range m).biUnion f
  have hcard : S.card ≤ 2 * m := by
    calc S.card ≤ ∑ e ∈ Finset.range m, (f e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Finset.range m, 2 := Finset.sum_le_sum fun e _ => by
            dsimp only [f]
            cases χ e with
            | none => simp
            | some c => exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * m := by simp [Nat.mul_comm]
  refine liveTagCardLe_of_finset S hcard fun ⟨k1, k2⟩ hmod hne => ?_
  have hk1 : k1 = 4 * (k1 / 4) := by omega
  have hphi_ne : ds (keyPhi (k1 / 4) k2) ≠ none := by
    simpa [keyPhi, ← hk1] using hne
  obtain ⟨e, he, hu_mem, hce⟩ := hdom (k1 / 4) k2 hphi_ne
  rw [hends e he, Sym2.mem_iff] at hu_mem
  refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr he, ?_⟩
  simp only [f, hce, Finset.mem_insert, Finset.mem_singleton]
  rcases hu_mem with hu | hu
  · left; exact Prod.ext (by dsimp [keyPhi]; rw [← hu]; exact hk1) rfl
  · right; exact Prod.ext (by dsimp [keyPhi]; rw [← hu]; exact hk1) rfl

/-! ### Pure coloring-update helper lemmas -/

theorem bucketSet_colBucket_eq_colorClass {G : EdgeGraph ℕ ℕ} {m : ℕ} {χ : ℕ → Option ℕ}
    (hE : G.edges = Finset.range m) {c : ℕ} (hc : 1 ≤ c) :
    bucketSet m (colBucket m χ) c = G.colorClass χ c := by
  ext e
  simp only [mem_bucketSet, colBucket, EdgeGraph.mem_colorClass, hE, Finset.mem_range]
  constructor
  · rintro ⟨he, hcb⟩
    simp only [he, ↓reduceIte, Option.some.injEq] at hcb
    refine ⟨he, ?_⟩
    rcases Option.eq_none_or_eq_some (χ e) with h | ⟨c', h⟩
    · simp [h] at hcb; omega
    · simp only [h, Option.getD_some] at hcb; rw [h, hcb]
  · rintro ⟨he, hce⟩
    simp [he, hce]

theorem bucketSet_colBucket_zero_eq_uncolored {G : EdgeGraph ℕ ℕ} {m κ : ℕ} {χ : ℕ → Option ℕ}
    (hE : G.edges = Finset.range m) (hχ : G.IsPartialColoring κ χ) :
    bucketSet m (colBucket m χ) 0 = G.uncolored χ := by
  ext e
  simp only [mem_bucketSet, colBucket, EdgeGraph.mem_uncolored, hE, Finset.mem_range]
  constructor
  · rintro ⟨he, hcb⟩
    simp only [he, ↓reduceIte, Option.some.injEq] at hcb
    refine ⟨he, ?_⟩
    rcases Option.eq_none_or_eq_some (χ e) with h | ⟨c', h⟩
    · exact h
    · simp only [h, Option.getD_some] at hcb
      have := (hχ.color_bounds (hE ▸ Finset.mem_range.mpr he) h).1
      omega
  · rintro ⟨he, hce⟩
    simp [he, hce]

theorem colBucket_update (m : ℕ) (χ : ℕ → Option ℕ) {e : ℕ} (he : e < m) (val : Option ℕ) :
    colBucket m (Function.update χ e val) = Function.update (colBucket m χ) e (some (val.getD 0)) := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [colBucket, he]
  · simp [colBucket, Function.update_of_ne h]

theorem colorCount_update_none {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {e cOld : ℕ} (he : e ∈ G.edges) (hce : χ e = some cOld) :
    ∀ c, G.colorCount (Function.update χ e none) c =
      if c = cOld then G.colorCount χ c - 1 else G.colorCount χ c := by
  intro c
  simp only [EdgeGraph.colorCount, EdgeGraph.colorClass]
  by_cases hcc : c = cOld
  · subst hcc
    simp only [↓reduceIte]
    have hmem : e ∈ G.edges.filter (fun e' => χ e' = some c) :=
      Finset.mem_filter.mpr ⟨he, hce⟩
    rw [← Finset.card_erase_of_mem hmem]
    congr 1; ext e'
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases he' : e' = e
    · subst he'; simp
    · simp [he']
  · simp only [hcc, ↓reduceIte]
    congr 1; ext e'
    simp only [Finset.mem_filter]
    by_cases he' : e' = e
    · subst he'; simp [hce, Ne.symm hcc]
    · simp [Function.update_of_ne he']

theorem colorCount_update_some {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {e cNew : ℕ} (he : e ∈ G.edges) (hnone : χ e = none) :
    ∀ c, G.colorCount (Function.update χ e (some cNew)) c =
      if c = cNew then G.colorCount χ c + 1 else G.colorCount χ c := by
  intro c
  simp only [EdgeGraph.colorCount, EdgeGraph.colorClass]
  by_cases hcc : c = cNew
  · subst hcc
    simp only [↓reduceIte]
    have hnot : e ∉ G.edges.filter (fun e' => χ e' = some c) := by simp [hnone]
    rw [← Finset.card_insert_of_notMem hnot]
    congr 1; ext e'
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases he' : e' = e
    · subst he'; simp [he]
    · simp [he']
  · simp only [hcc, ↓reduceIte]
    congr 1; ext e'
    simp only [Finset.mem_filter]
    by_cases he' : e' = e
    · subst he'; simp [hnone, Ne.symm hcc]
    · simp [Function.update_of_ne he']

theorem colCountFn_update_none {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {e cOld : ℕ} (he : e ∈ G.edges) (hce : χ e = some cOld) :
    colCountFn G (Function.update χ e none) =
      Function.update (colCountFn G χ) (cOld - 1) (colCountFn G χ (cOld - 1) - 1) := by
  have hcpos := (hχ.color_bounds he hce).1
  funext c0
  simp only [colCountFn]
  rw [colorCount_update_none he hce (c0 + 1)]
  by_cases h : c0 = cOld - 1
  · subst h; rw [Function.update_self, show cOld - 1 + 1 = cOld by omega]; simp only [↓reduceIte]
  · rw [Function.update_of_ne h]
    have hne : c0 + 1 ≠ cOld := by omega
    simp only [hne, ↓reduceIte]; rfl

theorem colCountFn_update_some {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {e cNew : ℕ} (he : e ∈ G.edges) (hnone : χ e = none) (hcpos : 1 ≤ cNew) :
    colCountFn G (Function.update χ e (some cNew)) =
      Function.update (colCountFn G χ) (cNew - 1) (colCountFn G χ (cNew - 1) + 1) := by
  funext c0
  simp only [colCountFn]
  rw [colorCount_update_some he hnone (c0 + 1)]
  by_cases h : c0 = cNew - 1
  · subst h; rw [Function.update_self, show cNew - 1 + 1 = cNew by omega]; simp only [↓reduceIte]
  · rw [Function.update_of_ne h]
    have hne : c0 + 1 ≠ cNew := by omega
    simp only [hne, ↓reduceIte]; rfl

theorem miss_update_none_of_mem {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {e x cOld : ℕ}
    (he : e ∈ G.edges) (hx : x ∈ G.ends e) (hce : χ e = some cOld) :
    G.miss κ (Function.update χ e none) x = insert cOld (G.miss κ χ x) := by
  have hcB := hχ.color_bounds he hce
  ext c
  simp only [EdgeGraph.mem_miss, Finset.mem_insert]
  constructor
  · rintro ⟨hc, hall⟩
    by_cases hcc : c = cOld
    · exact Or.inl hcc
    · refine Or.inr ⟨hc, fun e' he' hxe' hc' => ?_⟩
      by_cases hee : e' = e
      · subst hee; rw [hce] at hc'; exact hcc (Option.some.inj hc').symm
      · exact hall e' he' hxe' (by rwa [Function.update_of_ne hee])
  · rintro (rfl | ⟨hc, hall⟩)
    · refine ⟨hcB, fun e' he' hxe' hc' => ?_⟩
      by_cases hee : e' = e
      · subst hee; simp at hc'
      · rw [Function.update_of_ne hee] at hc'
        exact hχ.2 e he e' he' (Ne.symm hee) ⟨x, hx, hxe'⟩ c hce hc'
    · refine ⟨hc, fun e' he' hxe' hc' => ?_⟩
      by_cases hee : e' = e
      · subst hee; simp at hc'
      · rw [Function.update_of_ne hee] at hc'
        exact hall e' he' hxe' hc'

theorem miss_update_some_of_mem {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {e x cNew : ℕ} (he : e ∈ G.edges) (hx : x ∈ G.ends e) (hnone : χ e = none) :
    G.miss κ (Function.update χ e (some cNew)) x = (G.miss κ χ x).erase cNew := by
  ext c
  simp only [EdgeGraph.mem_miss, Finset.mem_erase]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨fun hcc => hall e he hx (by simp [hcc]), hc, fun e' he' hxe' hc' => ?_⟩
    by_cases hee : e' = e
    · subst hee; rw [hnone] at hc'; cases hc'
    · exact hall e' he' hxe' (by rwa [Function.update_of_ne hee])
  · rintro ⟨hne, hc, hall⟩
    refine ⟨hc, fun e' he' hxe' hc' => ?_⟩
    by_cases hee : e' = e
    · subst hee; simp only [Function.update_self, Option.some.injEq] at hc'; exact hne hc'.symm
    · rw [Function.update_of_ne hee] at hc'; exact hall e' he' hxe' hc'

theorem PhiDictInv.update_none {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ} {ds : DictState}
    (hχ : G.IsPartialColoring κ χ) (hD : PhiDictInv G χ ds)
    {e u v cOld : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hce : χ e = some cOld) :
    PhiDictInv G (Function.update χ e none)
      (Function.update (Function.update ds (keyPhi u cOld) none) (keyPhi v cOld) none) := by
  intro x c
  constructor
  · intro e' hget
    by_cases hxv : keyPhi x c = keyPhi v cOld
    · rw [hxv, Function.update_self] at hget; cases hget
    · rw [Function.update_of_ne hxv] at hget
      by_cases hxu : keyPhi x c = keyPhi u cOld
      · rw [hxu, Function.update_self] at hget; cases hget
      · rw [Function.update_of_ne hxu] at hget
        obtain ⟨he', hxe', hce'⟩ := (hD x c).1 e' hget
        have hne : e' ≠ e := by
          intro heq; subst heq
          have hcc : c = cOld := Option.some.inj (hce'.symm.trans hce)
          rw [hends, Sym2.mem_iff] at hxe'
          rcases hxe' with rfl | rfl
          · exact hxu (by rw [hcc])
          · exact hxv (by rw [hcc])
        exact ⟨he', hxe', by rwa [Function.update_of_ne hne]⟩
  · intro hnone e' he' hxe' hc'
    by_cases hee : e' = e
    · subst hee; simp at hc'
    · rw [Function.update_of_ne hee] at hc'
      by_cases hxv : keyPhi x c = keyPhi v cOld
      · obtain ⟨rfl, rfl⟩ := keyPhi_inj hxv
        exact hχ.2 e he e' he' (Ne.symm hee) ⟨x, hends ▸ Sym2.mem_mk_right _ _, hxe'⟩ c hce hc'
      · rw [Function.update_of_ne hxv] at hnone
        by_cases hxu : keyPhi x c = keyPhi u cOld
        · obtain ⟨rfl, rfl⟩ := keyPhi_inj hxu
          exact hχ.2 e he e' he' (Ne.symm hee) ⟨x, hends ▸ Sym2.mem_mk_left _ _, hxe'⟩ c hce hc'
        · rw [Function.update_of_ne hxu] at hnone
          exact (hD x c).2 hnone e' he' hxe' hc'

theorem PhiDictInv.update_some {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {ds : DictState}
    (hD : PhiDictInv G χ ds) {e u v cNew : ℕ}
    (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none) :
    PhiDictInv G (Function.update χ e (some cNew))
      (Function.update (Function.update ds (keyPhi u cNew) (some e)) (keyPhi v cNew) (some e)) := by
  intro x c
  constructor
  · intro e' hget
    by_cases hxv : keyPhi x c = keyPhi v cNew
    · rw [hxv, Function.update_self, Option.some.injEq] at hget
      subst hget; obtain ⟨rfl, rfl⟩ := keyPhi_inj hxv
      exact ⟨he, hends ▸ Sym2.mem_mk_right _ _, by simp⟩
    · rw [Function.update_of_ne hxv] at hget
      by_cases hxu : keyPhi x c = keyPhi u cNew
      · rw [hxu, Function.update_self, Option.some.injEq] at hget
        subst hget; obtain ⟨rfl, rfl⟩ := keyPhi_inj hxu
        exact ⟨he, hends ▸ Sym2.mem_mk_left _ _, by simp⟩
      · rw [Function.update_of_ne hxu] at hget
        obtain ⟨he', hxe', hce'⟩ := (hD x c).1 e' hget
        have hne : e' ≠ e := fun heq => by subst heq; rw [hnone] at hce'; cases hce'
        exact ⟨he', hxe', by rwa [Function.update_of_ne hne]⟩
  · intro hnone' e' he' hxe' hc'
    by_cases hxv : keyPhi x c = keyPhi v cNew
    · rw [hxv, Function.update_self] at hnone'; cases hnone'
    · rw [Function.update_of_ne hxv] at hnone'
      by_cases hxu : keyPhi x c = keyPhi u cNew
      · rw [hxu, Function.update_self] at hnone'; cases hnone'
      · rw [Function.update_of_ne hxu] at hnone'
        by_cases hee : e' = e
        · subst hee
          simp only [Function.update_self, Option.some.injEq] at hc'
          rw [hends, Sym2.mem_iff] at hxe'
          rcases hxe' with rfl | rfl
          · exact hxu (by rw [hc'])
          · exact hxv (by rw [hc'])
        · rw [Function.update_of_ne hee] at hc'
          exact (hD x c).2 hnone' e' he' hxe' hc'

private theorem vsetsInsertState_T (st : VSetState) (u c : ℕ) :
    (vsetsInsertState st u c).T = st.T := by
  unfold vsetsInsertState; split_ifs <;> rfl

private theorem vsetsInsertState_cap (st : VSetState) (u c : ℕ) :
    (vsetsInsertState st u c).cap = st.cap := by
  unfold vsetsInsertState; split_ifs <;> rfl

private theorem vsetsInsertState_S (st : VSetState) (u c x : ℕ) :
    (vsetsInsertState st u c).S x =
      if x = u ∧ u ∈ st.T ∧ 1 ≤ c ∧ c ≤ st.cap u then insert c (st.S x) else st.S x := by
  unfold vsetsInsertState
  by_cases hcond : u ∈ st.T ∧ 1 ≤ c ∧ c ≤ st.cap u
  · simp only [hcond, ↓reduceIte, and_true]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu]
  · simp only [hcond, ↓reduceIte, and_false]

theorem missVSetState_update_none {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring cfg.κ χ) {e u v cOld : ℕ}
    (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hce : χ e = some cOld)
    (hu : u < cfg.n) (hv : v < cfg.n) :
    missVSetState cfg G (Function.update χ e none) =
      vsetsInsertState (vsetsInsertState (missVSetState cfg G χ) u cOld) v cOld := by
  have huA : u ∈ activeVerts G cfg.n := mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_left _ _) hu
  have hvA : v ∈ activeVerts G cfg.n := mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_right _ _) hv
  have huv : u ≠ v := G.ne_of_ends_eq he hends
  have hcpos : 1 ≤ cOld := (hχ.color_bounds he hce).1
  cases hL : vsetsInsertState (vsetsInsertState (missVSetState cfg G χ) u cOld) v cOld with
  | mk T cap S =>
    have hT : T = activeVerts G cfg.n := by
      have := congrArg VSetState.T hL; rw [vsetsInsertState_T, vsetsInsertState_T] at this; exact this.symm
    have hcap : cap = fun x => cfg.mode.cap cfg.κ (G.deg x) := by
      have := congrArg VSetState.cap hL; rw [vsetsInsertState_cap, vsetsInsertState_cap] at this; exact this.symm
    have hS : ∀ x, S x = (if x ∈ activeVerts G cfg.n then
        G.miss cfg.κ (Function.update χ e none) x ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg x)) else ∅) := by
      intro x
      have hSx := congrArg (fun st => st.S x) hL
      rw [vsetsInsertState_S, vsetsInsertState_T, vsetsInsertState_cap, vsetsInsertState_S] at hSx
      dsimp only at hSx; rw [← hSx]; dsimp only [missVSetState]
      by_cases hxv : x = v
      · subst hxv
        simp only [hvA, huv.symm, false_and, ↓reduceIte, hcpos, true_and]
        rw [miss_update_none_of_mem hχ he (hends ▸ Sym2.mem_mk_right _ _) hce]
        ext c
        by_cases hc : cOld ≤ cfg.mode.cap cfg.κ (G.deg x)
        · simp only [hc, ↓reduceIte, Finset.mem_insert, Finset.mem_inter, Finset.mem_Icc]
          constructor
          · rintro (rfl | ⟨hm, h1, h2⟩)
            · exact ⟨Or.inl rfl, hcpos, hc⟩
            · exact ⟨Or.inr hm, h1, h2⟩
          · rintro ⟨rfl | hm, h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hm, h1, h2⟩
        · simp only [hc, ↓reduceIte, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
          constructor
          · rintro ⟨hm, h1, h2⟩; exact ⟨Or.inr hm, h1, h2⟩
          · rintro ⟨rfl | hm, h1, h2⟩
            · exact absurd h2 hc
            · exact ⟨hm, h1, h2⟩
      · simp only [hxv, false_and, ↓reduceIte]
        by_cases hxu : x = u
        · subst hxu
          simp only [huA, ↓reduceIte, hcpos, true_and]
          rw [miss_update_none_of_mem hχ he (hends ▸ Sym2.mem_mk_left _ _) hce]
          ext c
          by_cases hc : cOld ≤ cfg.mode.cap cfg.κ (G.deg x)
          · simp only [hc, ↓reduceIte, Finset.mem_insert, Finset.mem_inter, Finset.mem_Icc]
            constructor
            · rintro (rfl | ⟨hm, h1, h2⟩)
              · exact ⟨Or.inl rfl, hcpos, hc⟩
              · exact ⟨Or.inr hm, h1, h2⟩
            · rintro ⟨rfl | hm, h1, h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hm, h1, h2⟩
          · simp only [hc, ↓reduceIte, Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
            constructor
            · rintro ⟨hm, h1, h2⟩; exact ⟨Or.inr hm, h1, h2⟩
            · rintro ⟨rfl | hm, h1, h2⟩
              · exact absurd h2 hc
              · exact ⟨hm, h1, h2⟩
        · simp only [hxu, false_and, ↓reduceIte]
          have hnot : x ∉ G.ends e := by rw [hends, Sym2.mem_iff]; push Not; exact ⟨hxu, hxv⟩
          rw [EdgeGraph.miss_update_of_not_mem hnot]
    simp only [missVSetState, VSetState.mk.injEq]
    exact ⟨hT.symm, hcap.symm, funext fun x => (hS x).symm⟩

theorem missVSetState_update_some {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {e u v cNew : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    (hu : u < cfg.n) (hv : v < cfg.n) :
    missVSetState cfg G (Function.update χ e (some cNew)) =
      vsetsDeleteState (vsetsDeleteState (missVSetState cfg G χ) u cNew) v cNew := by
  have huA : u ∈ activeVerts G cfg.n := mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_left _ _) hu
  have hvA : v ∈ activeVerts G cfg.n := mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_right _ _) hv
  have huv : u ≠ v := G.ne_of_ends_eq he hends
  simp only [missVSetState, vsetsDeleteState, VSetState.mk.injEq, true_and]
  funext x
  by_cases hxv : x = v
  · subst hxv
    simp only [hvA, ↓reduceIte, Function.update_self]
    rw [Function.update_of_ne huv.symm, miss_update_some_of_mem he (hends ▸ Sym2.mem_mk_right _ _) hnone]
    have hxv' : x < cfg.n ∧ 0 < G.deg x := mem_activeVerts.mp hvA
    ext c; simp [hxv', and_left_comm]
  · rw [Function.update_of_ne hxv]
    by_cases hxu : x = u
    · subst hxu
      simp only [huA, ↓reduceIte, Function.update_self]
      rw [miss_update_some_of_mem he (hends ▸ Sym2.mem_mk_left _ _) hnone]
      ext c; simp [and_left_comm]
    · rw [Function.update_of_ne hxu]
      have hnot : x ∉ G.ends e := by rw [hends, Sym2.mem_iff]; push Not; exact ⟨hxu, hxv⟩
      rw [EdgeGraph.miss_update_of_not_mem hnot]

end Vizing.DS9
