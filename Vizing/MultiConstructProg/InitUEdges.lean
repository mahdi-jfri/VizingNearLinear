module

public import Vizing.Sec7Prog.InitUEdges
public import Vizing.DS9.UCompMulti

/-!
# Multigraph u-edge initialization and parallel-edge dictionary invariants (`Vizing/MultiConstructProg/InitUEdges.lean`)

Provides:
* `ParDictClean ds`: all `tag = 2` keys (`k.1 % 4 = 2`) in `ds` are absent (`none`).
* `ParDictOnlyKeyPar ds`: every live `tag = 2` key in `ds` has canonical unordered-pair form
  `keyPar u v`.
* `ParDictInv G S ds`: the `tag = 2` keys in `ds` index the edges of `S` by unordered endpoint
  pair `G.ends e = s(u, v)` (valid whenever no two distinct edges of `S` are parallel) and no
  non-`keyPar` `tag = 2` key is present.
* Preservation lemmas under `DictPreservesNonPhi`, `DictPreservesNonPsi`, `parInsert`, `parDelete`,
  and tag-`2` capacity lemmas (`LiveTagCardLe ... 2 (K / 8)`) for `parInsertSpec` (see
  `README.md`, "The dictionaries").
* **`multiInitUEdgesProg_omeets` (`multi_lemma_7_14_prog`)**: reuses `Vizing.Sec7Prog.initUEdgesProg`
  directly under multigraph hypotheses (`cCfg.mode = .multi`, `∀ x y, G.mult x y ≤ mu`,
  `∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ`), building a separable collection `U'` of
  `|G.uncolored χ|` u-edges (and `0` u-fans) with all colors in `[1, κ]` in `1100 * cCfg.m + 40`
  (`O(m')`) oracle steps while preserving `ParDictClean`.

Note: in `Vizing/MultiConstruct/Main.lean`, `multiConstructUFans` passes `singleOfMultiOracle clrs`
to `initUEdgesFrom`. On `UCompDS`, `uMissingColor` (`Vizing/DS9/UCompOps.lean`) already returns a
valid color in `miss_χ(u) \ C_U(u)` in `O(1)` deterministic time in `.multi` palette mode
(`cbarVSetState_nonempty_of_active`), so reusing `Sec7Prog.initUEdgesProg` matches `multi_lemma_7_14`
in `O(m')` steps without spending `O(μ)` per edge via `uMultiMissingColors` (which is used in
`uAvoidingMultiVizingFanProg` where `μ` distinct colors are required).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.Sec7Prog

namespace Vizing.MultiConstructProg

/-! ### Parallel-edge dictionary invariants (`tag = 2`, `keyPar`) -/

/-- All `tag = 2` keys in `ds` are absent (`none`). -/
def ParDictClean (ds : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none

/-- Every live `tag = 2` key in `ds` has the canonical unordered-pair form `keyPar u v`. -/
def ParDictOnlyKeyPar (ds : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 = 2 → (∀ u v : ℕ, k ≠ keyPar u v) → ds k = none

/-- The `tag = 2` entries of `ds` track the edges of `S` by their unordered endpoint pair
`G.ends e = s(u, v)` (assuming no two distinct edges of `S` are parallel), and all non-`keyPar`
keys of tag `2` are absent. -/
def ParDictInv (G : EdgeGraph ℕ ℕ) (S : Finset ℕ) (ds : DictState) : Prop :=
  (∀ u v : ℕ,
    (∀ e, ds (keyPar u v) = some e → e ∈ S ∧ G.ends e = s(u, v)) ∧
    (ds (keyPar u v) = none → ∀ e ∈ S, G.ends e ≠ s(u, v))) ∧
  ParDictOnlyKeyPar ds

theorem keyPar_mod_four (u v : ℕ) : (keyPar u v).1 % 4 = 2 := by
  simp [keyPar]

theorem ParDictClean.keyPar_none {ds : DictState} (hc : ParDictClean ds) (u v : ℕ) :
    ds (keyPar u v) = none :=
  hc (keyPar u v) (keyPar_mod_four u v)

theorem ParDictClean.onlyKeyPar {ds : DictState} (hc : ParDictClean ds) :
    ParDictOnlyKeyPar ds := fun k hk _ => hc k hk

theorem ParDictOnlyKeyPar.of_preservesNonPhi {ds ds' : DictState}
    (h : DictPreservesNonPhi ds ds') (ho : ParDictOnlyKeyPar ds) : ParDictOnlyKeyPar ds' :=
  fun k hk hne => by rw [h k (by omega)]; exact ho k hk hne

theorem ParDictOnlyKeyPar.of_preservesNonPsi {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') (ho : ParDictOnlyKeyPar ds) : ParDictOnlyKeyPar ds' :=
  fun k hk hne => by rw [← h k (by omega)]; exact ho k hk hne

theorem ParDictOnlyKeyPar.update_keyPar {ds : DictState}
    (ho : ParDictOnlyKeyPar ds) (u v : ℕ) (val : Option ℕ) :
    ParDictOnlyKeyPar (Function.update ds (keyPar u v) val) := fun k hk hne => by
  rw [Function.update_of_ne (hne u v)]
  exact ho k hk hne

theorem ParDictInv.lookup_some {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds : DictState}
    (hp : ParDictInv G S ds) {u v e : ℕ} (h : ds (keyPar u v) = some e) :
    e ∈ S ∧ G.ends e = s(u, v) :=
  (hp.1 u v).1 e h

theorem ParDictInv.lookup_none {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds : DictState}
    (hp : ParDictInv G S ds) {u v : ℕ} (h : ds (keyPar u v) = none) :
    ∀ e ∈ S, G.ends e ≠ s(u, v) :=
  (hp.1 u v).2 h

theorem parDictInv_empty_iff (G : EdgeGraph ℕ ℕ) (ds : DictState) :
    ParDictInv G ∅ ds ↔ ParDictClean ds := by
  constructor
  · rintro ⟨h1, h2⟩ k hk
    by_cases hex : ∃ u v : ℕ, k = keyPar u v
    · rcases hex with ⟨u, v, rfl⟩
      cases hds : ds (keyPar u v) with
      | none => rfl
      | some e => exact absurd ((h1 u v).1 e hds).1 (Finset.notMem_empty e)
    · exact h2 k hk fun u v h => hex ⟨u, v, h⟩
  · intro hc
    refine ⟨fun u v => ⟨fun e he => by rw [hc.keyPar_none u v] at he; exact absurd he (by simp),
      fun _ e he => absurd he (Finset.notMem_empty e)⟩, hc.onlyKeyPar⟩

theorem keyPar_eq_iff (u₁ v₁ u₂ v₂ : ℕ) :
    keyPar u₁ v₁ = keyPar u₂ v₂ ↔ s(u₁, v₁) = s(u₂, v₂) := by
  simp only [keyPar, Prod.mk.injEq, Sym2.eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hmin : min u₁ v₁ = min u₂ v₂ := by omega
    by_cases h1le : u₁ ≤ v₁ <;> by_cases h2le : u₂ ≤ v₂
    · simp only [Nat.min_eq_left h1le, Nat.min_eq_left h2le] at hmin
      simp only [Nat.max_eq_right h1le, Nat.max_eq_right h2le] at h2
      exact Or.inl ⟨hmin, h2⟩
    · simp only [Nat.min_eq_left h1le, Nat.min_eq_right (Nat.le_of_not_ge h2le)] at hmin
      simp only [Nat.max_eq_right h1le, Nat.max_eq_left (Nat.le_of_not_ge h2le)] at h2
      exact Or.inr ⟨hmin, h2⟩
    · simp only [Nat.min_eq_right (Nat.le_of_not_ge h1le), Nat.min_eq_left h2le] at hmin
      simp only [Nat.max_eq_left (Nat.le_of_not_ge h1le), Nat.max_eq_right h2le] at h2
      exact Or.inr ⟨h2, hmin⟩
    · simp only [Nat.min_eq_right (Nat.le_of_not_ge h1le),
        Nat.min_eq_right (Nat.le_of_not_ge h2le)] at hmin
      simp only [Nat.max_eq_left (Nat.le_of_not_ge h1le),
        Nat.max_eq_left (Nat.le_of_not_ge h2le)] at h2
      exact Or.inl ⟨h2, hmin⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨by rw [Nat.min_comm], by rw [Nat.max_comm]⟩

theorem dictPreservesNonPar_trans {ds₁ ds₂ ds₃ : DictState}
    (h12 : DictPreservesNonPar ds₁ ds₂) (h23 : DictPreservesNonPar ds₂ ds₃) :
    DictPreservesNonPar ds₁ ds₃ := fun k hk =>
  (h23 k hk).trans (h12 k hk)

theorem ParDictClean.of_preservesNonPhi {ds ds' : DictState}
    (h : DictPreservesNonPhi ds ds') (hc : ParDictClean ds) : ParDictClean ds' := fun k hk => by
  rw [h k (by omega)]
  exact hc k hk

theorem ParDictClean.of_preservesNonPsi {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') (hc : ParDictClean ds) : ParDictClean ds' := fun k hk => by
  rw [← h k (by omega)]
  exact hc k hk

theorem ParDictInv.of_preservesNonPhi {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds ds' : DictState}
    (h : DictPreservesNonPhi ds ds') (hp : ParDictInv G S ds) : ParDictInv G S ds' :=
  ⟨fun u v => by rw [h (keyPar u v) (by rw [keyPar_mod_four]; omega)]; exact hp.1 u v,
   hp.2.of_preservesNonPhi h⟩

theorem ParDictInv.of_preservesNonPsi {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') (hp : ParDictInv G S ds) : ParDictInv G S ds' :=
  ⟨fun u v => by rw [← h (keyPar u v) (by rw [keyPar_mod_four]; omega)]; exact hp.1 u v,
   hp.2.of_preservesNonPsi h⟩

theorem ParDictInv.insert_edge {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds : DictState}
    (hp : ParDictInv G S ds) {e u v : ℕ}
    (hend : G.ends e = s(u, v)) :
    ParDictInv G (insert e S) (Function.update ds (keyPar u v) (some e)) := by
  refine ⟨fun a b => ?_, hp.2.update_keyPar u v (some e)⟩
  by_cases hk : keyPar a b = keyPar u v
  · rw [hk, Function.update_self]
    have hs : s(a, b) = s(u, v) := (keyPar_eq_iff a b u v).mp hk
    refine ⟨fun e' he' => ?_, fun h => by cases h⟩
    injection he' with hEq
    subst hEq
    exact ⟨Finset.mem_insert_self e S, hend.trans hs.symm⟩
  · rw [Function.update_of_ne hk]
    have hns : s(a, b) ≠ s(u, v) := fun h => hk ((keyPar_eq_iff a b u v).mpr h)
    refine ⟨fun e' he' => ?_, fun h0 e' he' => ?_⟩
    · obtain ⟨hmem, heq⟩ := (hp.1 a b).1 e' he'
      exact ⟨Finset.mem_insert_of_mem hmem, heq⟩
    · rcases Finset.mem_insert.mp he' with rfl | hmem
      · rw [hend]; exact hns.symm
      · exact (hp.1 a b).2 h0 e' hmem

theorem ParDictInv.erase_edge {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds : DictState}
    (hp : ParDictInv G S ds) {e u v : ℕ}
    (hend : G.ends e = s(u, v))
    (huniq : ∀ e' ∈ S, G.ends e' = s(u, v) → e' = e) :
    ParDictInv G (S.erase e) (Function.update ds (keyPar u v) none) := by
  refine ⟨fun a b => ?_, hp.2.update_keyPar u v none⟩
  by_cases hk : keyPar a b = keyPar u v
  · rw [hk, Function.update_self]
    have hs : s(a, b) = s(u, v) := (keyPar_eq_iff a b u v).mp hk
    refine ⟨fun _ h => absurd h (by simp), fun _ e' he' heq => ?_⟩
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he'
    exact hne (huniq e' hmem (heq.trans hs))
  · rw [Function.update_of_ne hk]
    have hns : s(a, b) ≠ s(u, v) := fun h => hk ((keyPar_eq_iff a b u v).mpr h)
    refine ⟨fun e' he' => ?_, fun h0 e' he' => (hp.1 a b).2 h0 e' (Finset.mem_of_mem_erase he')⟩
    obtain ⟨hmem, heq⟩ := (hp.1 a b).1 e' he'
    have hne : e' ≠ e := fun h => hns (heq.symm.trans (h ▸ hend))
    exact ⟨Finset.mem_erase.mpr ⟨hne, hmem⟩, heq⟩

/-! ### Tag-`2` live-key capacity lemmas for `parInsertSpec` -/

/-- Canonical `keyPar` associated to an unordered pair `p : Sym2 ℕ`. -/
private noncomputable def keyParOfSym2 (p : Sym2 ℕ) : ℕ × ℕ :=
  keyPar (Classical.choose (Sym2.exists.mp ⟨p, rfl⟩))
    (Classical.choose (Classical.choose_spec (Sym2.exists.mp ⟨p, rfl⟩)))

private theorem keyParOfSym2_mk (u v : ℕ) : keyParOfSym2 s(u, v) = keyPar u v := by
  unfold keyParOfSym2
  rw [keyPar_eq_iff]
  exact (Classical.choose_spec (Classical.choose_spec (Sym2.exists.mp ⟨s(u, v), rfl⟩))).symm

/-- Under `ParDictInv G S ds` with `S.card + 1 ≤ M`, inserting `(keyPar u v, some val)` keeps the
number of live `tag = 2` keys at most `M`. -/
theorem ParDictInv.liveTagCardLe_insert {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds : DictState}
    (hp : ParDictInv G S ds) {M u v val : ℕ} (hM : S.card + 1 ≤ M) :
    LiveTagCardLe (Function.update ds (keyPar u v) (some val)) 2 M := by
  classical
  let K : Finset (ℕ × ℕ) := insert (keyPar u v) (S.image fun e => keyParOfSym2 (G.ends e))
  refine ⟨K.toList, K.nodup_toList, ?_, ?_⟩
  · rw [Finset.length_toList]
    have h1 : K.card ≤ (S.image fun e => keyParOfSym2 (G.ends e)).card + 1 := Finset.card_insert_le _ _
    have h2 : (S.image fun e => keyParOfSym2 (G.ends e)).card ≤ S.card := Finset.card_image_le
    omega
  · intro k hk hne
    rw [Finset.mem_toList]
    by_cases hk_eq : k = keyPar u v
    · exact hk_eq ▸ Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hk_eq] at hne
      by_cases hex : ∃ a b : ℕ, k = keyPar a b
      · rcases hex with ⟨a, b, rfl⟩
        cases hds : ds (keyPar a b) with
        | none => exact absurd hds hne
        | some e =>
          obtain ⟨heS, hend⟩ := hp.lookup_some hds
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, heS, ?_⟩)
          rw [hend, keyParOfSym2_mk]
      · exact absurd (hp.2 k hk fun a b h => hex ⟨a, b, h⟩) hne

/-- Under `ParDictInv G S ds` with `S ⊆ Finset.range m`, `1 ≤ m`, and `16 * m ≤ K`, inserting
`(keyPar u v, some val)` satisfies the `K / 8` tag-`2` budget of the shared dictionary. -/
theorem ParDictInv.liveTagCardLe_insert_cap {G : EdgeGraph ℕ ℕ} {S : Finset ℕ} {ds : DictState}
    (hp : ParDictInv G S ds) {m K u v val : ℕ}
    (hsub : S ⊆ Finset.range m) (hm : 1 ≤ m) (hK : 16 * m ≤ K) :
    LiveTagCardLe (Function.update ds (keyPar u v) (some val)) 2 (K / 8) := by
  have hcard : S.card ≤ m := by
    have := Finset.card_le_card hsub; rwa [Finset.card_range] at this
  exact hp.liveTagCardLe_insert (by omega)

/-- Tag-`2` capacity bound for Step 0 (`multiPrunePreScanProg`): if every live `tag = 2` key is
`keyPar (es[j].center) (es[j].leaf)` for some `j < es.length` with `es.length ≤ m`, `1 ≤ m`, and
`16 * m ≤ K`, inserting `(keyPar u v, some val)` stays within `K / 8`. -/
theorem liveTagCardLe_tag2_insert_of_uEdges {es : List (UEdge ℕ ℕ)} {ds : DictState}
    {m K u v val : ℕ}
    (honly : ParDictOnlyKeyPar ds)
    (hdom : ∀ a b, ds (keyPar a b) ≠ none →
      ∃ j, ∃ hj : j < es.length, s(a, b) = s((es[j]'hj).center, (es[j]'hj).leaf))
    (hlen : es.length ≤ m) (hm : 1 ≤ m) (hK : 16 * m ≤ K) :
    LiveTagCardLe (Function.update ds (keyPar u v) (some val)) 2 (K / 8) := by
  classical
  let ks : Finset (ℕ × ℕ) :=
    insert (keyPar u v) ((es.map fun e => keyPar e.center e.leaf).toFinset)
  refine ⟨ks.toList, ks.nodup_toList, ?_, ?_⟩
  · rw [Finset.length_toList]
    have h1 : ks.card ≤ (es.map fun e => keyPar e.center e.leaf).toFinset.card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (es.map fun e => keyPar e.center e.leaf).toFinset.card ≤ es.length := by
      have := List.toFinset_card_le (es.map fun e => keyPar e.center e.leaf)
      simpa using this
    omega
  · intro k hk hne
    rw [Finset.mem_toList]
    by_cases hk_eq : k = keyPar u v
    · exact hk_eq ▸ Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hk_eq] at hne
      by_cases hex : ∃ a b : ℕ, k = keyPar a b
      · rcases hex with ⟨a, b, rfl⟩
        obtain ⟨j, hj, hsym⟩ := hdom a b hne
        refine Finset.mem_insert_of_mem ?_
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨es[j]'hj, List.getElem_mem hj, ((keyPar_eq_iff ..).mpr hsym).symm⟩
      · exact absurd (honly k hk fun a b h => hex ⟨a, b, h⟩) hne

/-! ### Multigraph Lemma 7.14 (`multiInitUEdgesSpec`, reusing `Sec7Prog.initUEdgesProg`) -/

/-- For every active vertex `x` of a multigraph with multiplicity bound `mu` and `deg x + mu ≤ κ`,
we have `1 ≤ mu` and `deg x + 1 ≤ κ`. -/
theorem active_deg_succ_le_kappa {G : EdgeGraph ℕ ℕ} {n κ mu : ℕ}
    (hμ : ∀ x y : ℕ, G.mult x y ≤ mu)
    (hdeg : ∀ x < n, G.deg x + mu ≤ κ)
    {x : ℕ} (hx : x ∈ activeVerts G n) :
    G.deg x + 1 ≤ κ := by
  obtain ⟨hx_lt, hdeg_pos⟩ := mem_activeVerts.mp hx
  obtain ⟨e, he_inc⟩ := Finset.card_pos.mp hdeg_pos
  obtain ⟨he_mem, hx_end⟩ := EdgeGraph.mem_incident.mp he_inc
  set y := G.otherEnd hx_end
  have hend : G.ends e = s(x, y) := (G.otherEnd_spec hx_end).symm
  have hmu_pos : 1 ≤ mu :=
    le_trans (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he_mem, hend⟩⟩) (hμ x y)
  have := hdeg x hx_lt
  omega

/-- Specification of multigraph u-edge initialization (Lemma 7.14 in Appendix A.3): transforms
`U = ∅` (with clean `tag = 2` parallel-edge dictionary) into a separable collection `U'` of
`|G.uncolored χ|` u-edges and `0` u-fans with colors in `[1, κ]`, preserving `ParDictClean`. -/
def multiInitUEdgesSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, mu) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, cCfg.m] ∧
        cCfg.mode = .multi ∧
        (∀ x y : ℕ, G.mult x y ≤ mu) ∧
        (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
        ParDictClean ds⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds
  post := fun (cCfg, uCfg, G, χ, _, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, cCfg.m] ∧ r = 0 ∧
        G.IsSeparable cCfg.κ χ U' ∧
        EdgeGraph.uFans U' = ∅ ∧
        (EdgeGraph.uEdges U').image UEdge.edge = G.uncolored χ ∧
        (EdgeGraph.uEdges U').card = (G.uncolored χ).card ∧
        (∀ e ∈ EdgeGraph.uEdges U', e.color ∈ Finset.Icc 1 cCfg.κ) ∧
        DictPreservesNonPsi ds ds' ∧
        ParDictClean ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ U' idMap' ds'

/-- **Multigraph Lemma 7.14 (WordRAM form):** reusing `Sec7Prog.initUEdgesProg` directly builds the
initial separable collection of `|G.uncolored χ|` u-edges in `1100 * cCfg.m + 40` (`O(m')`) oracle
steps under `rdictOracle w dp isPriv`, preserving `ParDictClean`. -/
theorem multiInitUEdgesProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColGet fFirstEnd fOtherEnd fUMissing fUInsertEdge : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (initUEdgesProg fColGet fFirstEnd fOtherEnd fUMissing fUInsertEdge))
    (isPriv : ℕ → Bool)
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hFirstEnd : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMissing
      (((uMissingColorSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hUIns : OMeets (rdictOracle w dp isPriv) w p fUInsertEdge
      ((uInsertEdgeSpec w).withCost fun _ _ => 860)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiInitUEdgesSpec w).withCost fun x _ => 1100 * x.1.m + 40) := by
  have hbase := initUEdgesProg_omeets hf hp isPriv hColGet hFirstEnd hOtherEnd hUMiss hUIns
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  rw [OMeets, hO] at hbase ⊢
  obtain ⟨body, hbody, htri⟩ := hbase
  refine ⟨body, hbody, ?_⟩
  rintro ⟨cCfg, uCfg, G, χ, idMap, mu⟩ args ds₀ st ds ω h hfH c hP hd hin hok hw
  rcases hP with ⟨h₁, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, hspec⟩
  simp only [OSpec.withCost, multiInitUEdgesSpec] at hspec
  rcases hspec with ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, hI, hCr⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨uH, hI⟩
  rcases hI with ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', hI1', huds⟩
  rcases hI1' with ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', hP0, hcds⟩
  rcases hP0 with ⟨⟨hargs, _hmode, hμ, hdeg, hclean⟩, rfl, hcP⟩
  have hdeg_act : ∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ :=
    fun _ hx => active_deg_succ_le_kappa hμ hdeg hx
  have hpre : (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
      ((initUEdgesSpec w).withCost fun x _ => 1100 * x.1.m + 40).pre
        (cCfg, uCfg, G, χ, idMap) args ds₀) st.regs ds h c := by
    refine ⟨Heap.empty, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, ?_⟩
    simp only [OSpec.withCost, initUEdgesSpec]
    refine ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, ?_, hCr⟩
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH le_rfl) hA cA ?_
    refine ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', ?_, huds⟩
    refine ⟨Heap.empty, hI4, cI3, cI4, hdisj2, hun2, hc2', ?_, hcds⟩
    exact ⟨⟨hargs, hdeg_act⟩, rfl, hcP⟩
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htri (cCfg, uCfg, G, χ, idMap) args ds₀ st ds ω h hfH c hpre hd hin hok hw
  refine ⟨o, st', ds', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  simp only [OSpec.withCost, initUEdgesSpec, multiInitUEdgesSpec] at hq ⊢
  rcases hq with ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, hPost, hGC⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨uH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨U', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨idMap', hPost⟩
  rcases hPost with ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', hP1', huds'⟩
  rcases hP1' with ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', hQ, hcds'⟩
  rcases hQ with ⟨⟨hargs', hr0, hsep', hfans', himg', hcard', hcols', hpres'⟩, rfl, hcQ⟩
  refine ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, ?_, hGC⟩
  refine Assn.le_iSup_of cH' (Assn.le_iSup_of uH' (Assn.le_iSup_of U'
    (Assn.le_iSup_of idMap' le_rfl))) hM cM ?_
  refine ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', ?_, huds'⟩
  refine ⟨Heap.empty, hP4, cP3, cP4, hdisj2, hun2, hc2'', ?_, hcds'⟩
  exact ⟨⟨hargs', hr0, hsep', hfans', himg', hcard', hcols', hpres', hclean.of_preservesNonPsi hpres'⟩,
    rfl, hcQ⟩

/-- Alias naming `multiInitUEdgesProg_omeets` after multigraph Lemma 7.14. -/
abbrev multi_lemma_7_14_prog := @multiInitUEdgesProg_omeets

end Vizing.MultiConstructProg
