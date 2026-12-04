module

public import Vizing.Sec7Prog.InitUEdges
public import Vizing.Sec7Prog.FanPoolInit
public import Vizing.DS9.UCompDelete

/-!
# Scratch layout, `FanPool` scratch initialization, and u-edge stripping (`Vizing/Sec7Prog/ConstructHelpers.lean`)

Helper procedures and linear-space scratch layout for Algorithm 4 (`Construct-U-Fans`, Lemma 6.2):

* `FanPoolCfg.ofScratch`, `constructScratchSize` (`33 * m + 2 * n + 4 * κ + 30` words, `O(n + m)`),
  `fanPoolFree_ofScratch_eq`, `constructScratch_eq`: contiguous zeroed scratch region layout.
* `fanPoolInitScratchProg` (`MeetsPriv`, `300` steps): computes all 11 `FanPool` sub-pointers from
  `(fpH, n, m)` using additions and initializes `FanPool` via `fanPoolInitProg`.
* `uStripUEdgesColorProg` (`OMeets`, `1460 * |E_α(U)| + 180` steps): removes all `α`-primed u-edges
  from `UCompDS` using `uEdgesOfColorCopy`, `uDeleteById`, and `zeroBuf1Prog`.
* `uStripUEdgesProg` (`OMeets`, `1460 * |uEdges U| + 210 * κ + 80` steps): strips all u-edges across
  colors `1 .. κ`, leaving `uFanCollection U` in `UCompDS`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### Contiguous linear-space scratch layout for `Construct-U-Fans` -/

/-- Contiguous `FanPool` layout starting at header address `base` (`29 * m + 2 * n + 19` words). -/
def FanPoolCfg.ofScratch (base n m : ℕ) : FanPoolCfg where
  n := n
  m := m
  fanRec := base + 17
  fanFree := base + 17 + 12 * m
  leafPool := base + 17 + 13 * m
  leafFree := base + 17 + 21 * m
  activeFans := base + 17 + 23 * m
  vFanId := base + 19 + 25 * m
  vFanPos := base + 19 + 25 * m + n
  edgeFan := base + 19 + 25 * m + 2 * n
  edgeFromV := base + 19 + 26 * m + 2 * n
  edgePrevE := base + 19 + 27 * m + 2 * n
  edgeNextE := base + 19 + 28 * m + 2 * n

/-- Total size in words of the contiguous scratch region for `constructUFansProg`:
`33 * m + 2 * n + 4 * κ + 30` (`O(n + m)` when `κ ≤ m + 1`). -/
def constructScratchSize (n m κ : ℕ) : ℕ :=
  33 * m + 2 * n + 4 * κ + 30

private theorem free_split_eq {a s₁ s₂ s a' : ℕ} (hs : s = s₁ + s₂) (ha : a' = a + s₁) :
    Assn.free a s = Assn.free a s₁ * Assn.free a' s₂ := by
  rw [hs, ha, Assn.free_add']

/-- Split `Assn.free base (29 * m + 2 * n + 19)` into `fanPoolFree base (FanPoolCfg.ofScratch base n m)`. -/
theorem fanPoolFree_ofScratch_eq (base n m : ℕ) :
    Assn.free base (29 * m + 2 * n + 19) = fanPoolFree base (FanPoolCfg.ofScratch base n m) := by
  unfold fanPoolFree FanPoolCfg.ofScratch; dsimp only
  rw [free_split_eq (s₁ := 28 * m + 2 * n + 19) (s₂ := m) (a' := base + 19 + 28 * m + 2 * n) (by omega) (by omega),
      free_split_eq (s₁ := 27 * m + 2 * n + 19) (s₂ := m) (a' := base + 19 + 27 * m + 2 * n) (by omega) (by omega),
      free_split_eq (s₁ := 26 * m + 2 * n + 19) (s₂ := m) (a' := base + 19 + 26 * m + 2 * n) (by omega) (by omega),
      free_split_eq (s₁ := 25 * m + 2 * n + 19) (s₂ := m) (a' := base + 19 + 25 * m + 2 * n) (by omega) (by omega),
      free_split_eq (s₁ := 25 * m + n + 19) (s₂ := n) (a' := base + 19 + 25 * m + n) (by omega) (by omega),
      free_split_eq (s₁ := 25 * m + 19) (s₂ := n) (a' := base + 19 + 25 * m) (by omega) (by omega),
      free_split_eq (s₁ := 23 * m + 17) (s₂ := 2 * m + 2) (a' := base + 17 + 23 * m) (by omega) (by omega),
      free_split_eq (s₁ := 21 * m + 17) (s₂ := 2 * m) (a' := base + 17 + 21 * m) (by omega) (by omega),
      free_split_eq (s₁ := 13 * m + 17) (s₂ := 8 * m) (a' := base + 17 + 13 * m) (by omega) (by omega),
      free_split_eq (s₁ := 12 * m + 17) (s₂ := m) (a' := base + 17 + 12 * m) (by omega) (by omega),
      free_split_eq (s₁ := 17) (s₂ := 12 * m) (a' := base + 17) (by omega) (by omega)]

/-- Split `Assn.free base (constructScratchSize n m κ)` into `fanPoolFree` plus all ten scratch
buffers used by `pruneVizingFansProg`, `reduceUEdgesProg`, and `uStripUEdgesProg`. -/
theorem constructScratch_eq (base n m κ : ℕ) :
    let s0 := base + 29 * m + 2 * n + 19
    Assn.free base (constructScratchSize n m κ) =
      Assn.free base (29 * m + 2 * n + 19) *
      Assn.free s0 m *
      Assn.free (s0 + m) 8 *
      Assn.free (s0 + m + 8) m *
      Assn.free (s0 + 2 * m + 8) m *
      Assn.free (s0 + 3 * m + 8) m *
      Assn.free (s0 + 4 * m + 8) κ *
      Assn.free (s0 + 4 * m + 8 + κ) κ *
      Assn.free (s0 + 4 * m + 8 + 2 * κ) κ *
      Assn.free (s0 + 4 * m + 8 + 3 * κ) (κ + 1) *
      Assn.free (s0 + 4 * m + 9 + 4 * κ) 2 := by
  dsimp only; unfold constructScratchSize
  rw [free_split_eq (s₁ := 33 * m + 2 * n + 4 * κ + 28) (s₂ := 2)
        (a' := base + 29 * m + 2 * n + 19 + 4 * m + 9 + 4 * κ) (by omega) (by omega),
      free_split_eq (s₁ := 33 * m + 2 * n + 3 * κ + 27) (s₂ := κ + 1)
        (a' := base + 29 * m + 2 * n + 19 + 4 * m + 8 + 3 * κ) (by omega) (by omega),
      free_split_eq (s₁ := 33 * m + 2 * n + 2 * κ + 27) (s₂ := κ)
        (a' := base + 29 * m + 2 * n + 19 + 4 * m + 8 + 2 * κ) (by omega) (by omega),
      free_split_eq (s₁ := 33 * m + 2 * n + κ + 27) (s₂ := κ)
        (a' := base + 29 * m + 2 * n + 19 + 4 * m + 8 + κ) (by omega) (by omega),
      free_split_eq (s₁ := 33 * m + 2 * n + 27) (s₂ := κ)
        (a' := base + 29 * m + 2 * n + 19 + 4 * m + 8) (by omega) (by omega),
      free_split_eq (s₁ := 32 * m + 2 * n + 27) (s₂ := m)
        (a' := base + 29 * m + 2 * n + 19 + 3 * m + 8) (by omega) (by omega),
      free_split_eq (s₁ := 31 * m + 2 * n + 27) (s₂ := m)
        (a' := base + 29 * m + 2 * n + 19 + 2 * m + 8) (by omega) (by omega),
      free_split_eq (s₁ := 30 * m + 2 * n + 27) (s₂ := m)
        (a' := base + 29 * m + 2 * n + 19 + m + 8) (by omega) (by omega),
      free_split_eq (s₁ := 30 * m + 2 * n + 19) (s₂ := 8)
        (a' := base + 29 * m + 2 * n + 19 + m) (by omega) (by omega),
      free_split_eq (s₁ := 29 * m + 2 * n + 19) (s₂ := m)
        (a' := base + 29 * m + 2 * n + 19) (by omega) (by omega)]

/-! ### `fanPoolInitScratchProg`: 3-argument scratch initializer for `FanPool` -/

/-- Initialize `FanPoolCfg.ofScratch fpH n m` from `Assn.free fpH (29 * m + 2 * n + 19)` using
only additions and a single call to `fanPoolInitProg`. -/
wram_def fanPoolInitScratchProg (fFPInit : ℕ) (fpH, n, m) {
  fanRec := fpH + 17
  m2 := m + m
  m4 := m2 + m2
  m8 := m4 + m4
  m12 := m8 + m4
  fanFree := fanRec + m12
  leafPool := fanFree + m
  leafFree := leafPool + m8
  activeFans := leafFree + m2
  vFanId := activeFans + m2
  vFanId := vFanId + 2
  vFanPos := vFanId + n
  edgeFan := vFanPos + n
  edgeFromV := edgeFan + m
  edgePrevE := edgeFromV + m
  edgeNextE := edgePrevE + m
  d := fFPInit(fpH, n, m, fanRec, fanFree, leafPool, leafFree, activeFans,
    vFanId, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE)
  return 0
}

def fanPoolInitScratchSpec (w : ℕ) : Spec (ℕ × ℕ × EdgeGraph ℕ ℕ) where
  pre := fun (n, m, G) args => ⨆ (fpH : ℕ),
    let cfg := FanPoolCfg.ofScratch fpH n m
    ⌜args = [fpH, n, m] ∧ FanPoolWordOk w cfg ∧ G.edges = Finset.range m⌝ *
    Assn.free fpH (29 * m + 2 * n + 19)
  post := fun (n, m, G) args r => ⨆ (fpH : ℕ),
    let cfg := FanPoolCfg.ofScratch fpH n m
    ⌜args = [fpH, n, m] ∧ r = 0⌝ *
    fanPoolDS w fpH cfg G ∅ (fun _ => none) (fun _ => []) ∅ 0 0

theorem fanPoolInitScratchProg_meetsPriv {w : ℕ} {p : Program} {f fFPInit : ℕ}
    (hp : p.procs[f]? = some (fanPoolInitScratchProg fFPInit))
    (hFPInit : MeetsPriv w p fFPInit ((fanPoolInitSpec w).withCost fun _ _ => 170)) :
    MeetsPriv w p f ((fanPoolInitScratchSpec w).withCost fun _ _ => 300) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hFPInit' := hFPInit isPriv
  sep_enter ⟨n, m, G⟩ with hW hE
  sep_apply (show Assn.free fpH (29 * m + 2 * n + 19) =
    Assn.list fpH (List.replicate (29 * m + 2 * n + 19) 0) from rfl)
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hrec_lt : 12 * m + 2 < 2 ^ w := hW.rec_lt
  have hm_pos : 1 ≤ m := hW.m_pos
  have hend_le : fpH + (29 * m + 2 * n + 19) ≤ 2 ^ w := by
    have hmem : List.replicate (29 * m + 2 * n + 19) 0 ≠ [] →
        fpH + (List.replicate (29 * m + 2 * n + 19) 0).length ≤ 2 ^ w := by assumption
    have hne : List.replicate (29 * m + 2 * n + 19) 0 ≠ [] := by simp
    have := hmem hne; simp at this; exact this
  sep_apply (show Assn.list fpH (List.replicate (29 * m + 2 * n + 19) 0) =
    Assn.free fpH (29 * m + 2 * n + 19) from rfl)
  sep_apply fanPoolFree_ofScratch_eq fpH n m
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (FanPoolCfg.ofScratch fpH n m, G)
  · sep_step
  all_goals (dsimp only [FanPoolCfg.ofScratch]; omega)

/-! ### `uStripUEdgesColorProg`: remove all `α`-primed u-edges from `UCompDS` -/

/-- Remove all `α`-primed u-edges from `UCompDS` using `snapBuf`, returning `snapBuf` zeroed. -/
wram_def uStripUEdgesColorProg (fCopyColor fDelById fZeroBuf1 : ℕ) (cH, uH, alpha, snapBuf) {
  cnt := fCopyColor(uH, alpha, snapBuf)
  for t in 0 .. cnt {
    id := mem[snapBuf + t]
    d := fDelById(cH, uH, id)
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  return 0
}

/-- Decidable `Bool` predicate keeping all u-fans and all u-edges of color `≠ α`. -/
def stripColorPred (α : ℕ) : UComponent ℕ ℕ → Bool
  | .edge e => decide (e.color ≠ α)
  | .fan _ => true

/-- Removing all `α`-primed u-edges from a collection `U`. -/
def stripColorUEdges (U : Finset (UComponent ℕ ℕ)) (α : ℕ) : Finset (UComponent ℕ ℕ) :=
  U.filter fun g => stripColorPred α g = true

private theorem uEdges_stripColorUEdges (U : Finset (UComponent ℕ ℕ)) (α : ℕ) :
    EdgeGraph.uEdges (stripColorUEdges U α) =
      (EdgeGraph.uEdges U).filter (fun e => e.color ≠ α) := by
  ext e; simp [EdgeGraph.mem_uEdges, stripColorUEdges, stripColorPred]

private theorem card_uEdges_stripColorUEdges_add (U : Finset (UComponent ℕ ℕ)) (α : ℕ) :
    (EdgeGraph.uEdges (stripColorUEdges U α)).card + (EdgeGraph.uEdgesOfColor U α).card =
      (EdgeGraph.uEdges U).card := by
  rw [uEdges_stripColorUEdges]
  have hEq : EdgeGraph.uEdgesOfColor U α = (EdgeGraph.uEdges U).filter (fun e => e.color = α) := by
    ext e; simp [EdgeGraph.mem_uEdgesOfColor, EdgeGraph.mem_uEdges]
  rw [hEq, add_comm]
  exact Finset.card_filter_add_card_filter_not (p := fun e : UEdge ℕ ℕ => e.color = α)

private theorem mem_bucketSet_ueBucket_iff {m : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {α id : ℕ} :
    id ∈ bucketSet m (ueBucket m idMap) α ↔
      id < m ∧ ∃ e, idMap id = some (.edge e) ∧ e.color = α := by
  rw [mem_bucketSet]
  constructor
  · rintro ⟨hlt, hbk⟩
    refine ⟨hlt, ?_⟩
    unfold ueBucket at hbk; simp only [hlt, ↓reduceIte] at hbk
    match h : idMap id with
    | none => simp [h] at hbk
    | some (.fan _) => simp [h] at hbk
    | some (.edge e) => simp only [h, Option.some.injEq] at hbk; exact ⟨e, rfl, hbk⟩
  · rintro ⟨hlt, e, hmap, hcol⟩
    exact ⟨hlt, by unfold ueBucket; simp [hlt, hmap, hcol]⟩

private theorem bucketSet_ueBucket_card {m : ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {α : ℕ}
    (h1 : ∀ id g, idMap id = some g → g ∈ U)
    (h2 : ∀ g ∈ U, ∃ id < m, idMap id = some g)
    (h3 : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂) :
    (bucketSet m (ueBucket m idMap) α).card = (EdgeGraph.uEdgesOfColor U α).card := by
  refine Finset.card_bij (fun id _ =>
    match idMap id with | some (.edge e) => e | _ => ⟨0, 0, 0, 0⟩) ?_ ?_ ?_
  · intro id hid
    obtain ⟨_, e, hmap, hcol⟩ := mem_bucketSet_ueBucket_iff.mp hid
    simp only [hmap]
    exact EdgeGraph.mem_uEdgesOfColor.mpr ⟨h1 id (.edge e) hmap, hcol⟩
  · intro id₁ hid₁ id₂ hid₂ heq
    obtain ⟨_, e₁, hmap₁, _⟩ := mem_bucketSet_ueBucket_iff.mp hid₁
    obtain ⟨_, e₂, hmap₂, _⟩ := mem_bucketSet_ueBucket_iff.mp hid₂
    simp only [hmap₁, hmap₂] at heq
    subst heq
    exact h3 id₁ id₂ (.edge e₁) hmap₁ hmap₂
  · intro e he
    rcases EdgeGraph.mem_uEdgesOfColor.mp he with ⟨heU, hcol⟩
    obtain ⟨id, hlt, hmap⟩ := h2 (.edge e) heU
    exact ⟨id, mem_bucketSet_ueBucket_iff.mpr ⟨hlt, e, hmap, hcol⟩, by simp [hmap]⟩

def uStripUEdgesColorSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, α) args ds => ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ),
    ⌜args = [cH, uH, α, snapBuf] ∧ α ≤ uCfg.κ⌝ *
    coloringDS w cH cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ U idMap ds *
    Assn.free snapBuf cCfg.m
  post := fun (cCfg, uCfg, G, χ, U, _, α) args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, α, snapBuf] ∧ r = 0⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ (stripColorUEdges U α) idMap' ds' *
      Assn.free snapBuf cCfg.m

private def stripColorLoopInv (U₀ : Finset (UComponent ℕ ℕ))
    (idMap₀ : ℕ → Option (UComponent ℕ ℕ)) (ls : List ℕ) (t : ℕ)
    (Ucur : Finset (UComponent ℕ ℕ)) (idMapCur : ℕ → Option (UComponent ℕ ℕ)) : Prop :=
  (∀ i < ls.length, t ≤ i → idMapCur (ls[i]!) = idMap₀ (ls[i]!)) ∧
  Ucur = U₀.filter (fun g => ∀ i < t, idMap₀ (ls[i]!) ≠ some g)

theorem uStripUEdgesColorProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyColor fDelById fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uStripUEdgesColorProg fCopyColor fDelById fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hCopy : OMeets (rdictOracle w dp isPriv) w p fCopyColor
      (((uEdgesOfColorCopySpec w).withCost fun (_, uCfg, _, _, _, idMap, _, alpha, _) _ =>
        30 * (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card + 55).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDelById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uStripUEdgesColorSpec w).withCost fun (_, _, _, _, U, _, α) _ =>
        1460 * (EdgeGraph.uEdgesOfColor U α).card + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, α⟩ with hα_le
  sep_words
  have hum_eq : uCfg.m = cCfg.m := by assumption
  have h1 : ∀ id g, idMap id = some g → g ∈ U := by assumption
  have h2 : ∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g := by assumption
  have h3 : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := by assumption
  have hbk_card : (bucketSet uCfg.m (ueBucket uCfg.m idMap) α).card =
      (EdgeGraph.uEdgesOfColor U α).card := by
    rw [hum_eq]; exact bucketSet_ueBucket_card h1 h2 h3
  have hbk_le_m : (bucketSet uCfg.m (ueBucket uCfg.m idMap) α).card ≤ cCfg.m := by
    have hsub : bucketSet uCfg.m (ueBucket uCfg.m idMap) α ⊆ Finset.range uCfg.m :=
      Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc; omega
  have hrep_eq : Assn.free snapBuf cCfg.m = Assn.list snapBuf (List.replicate cCfg.m 0) := rfl
  sep_apply hrep_eq
  have hle_rep : (bucketSet uCfg.m (ueBucket uCfg.m idMap) α).card ≤ (List.replicate cCfg.m 0).length := by
    simp [hbk_le_m]
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds, α, List.replicate cCfg.m 0)
    with hls_len hls_nd hls_fin
  rw [hls_len, hbk_card]
  set cnt0 := (EdgeGraph.uEdgesOfColor U α).card with hcnt0_def
  set snapL := ls ++ (List.replicate cCfg.m 0).drop cnt0 with hsnapL_def
  have hsnap_len : snapL.length = cCfg.m := by simp [hsnapL_def, hls_len, hbk_card, hcnt0_def]; omega
  have hsnap_z : ∀ j, cnt0 ≤ j → j < snapL.length → snapL.getD j 0 = 0 := by
    intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]
    simp only [hsnapL_def, List.getElem_append_right (by omega : ls.length ≤ j),
      List.getElem_drop, List.getElem_replicate]
  have hls_mem_info : ∀ (i : ℕ) (hi : i < ls.length),
      ls[i]'hi < cCfg.m ∧ ∃ e, idMap (ls[i]'hi) = some (.edge e) ∧ e.color = α := by
    intro i hi
    have hmem : ls[i]'hi ∈ bucketSet uCfg.m (ueBucket uCfg.m idMap) α := by
      rw [← hls_fin]; exact List.mem_toFinset.mpr (List.getElem_mem hi)
    obtain ⟨hlt, e, hmap, hcol⟩ := mem_bucketSet_ueBucket_iff.mp hmem
    exact ⟨hum_eq ▸ hlt, e, hmap, hcol⟩
  have hinit : stripColorLoopInv U idMap ls 0 U idMap :=
    ⟨fun _ _ _ => rfl, by ext g; simp⟩
  sep_for (fun t (st : Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      DictState × ℕ × ℕ) =>
    ⟨[cH, uH, α, snapBuf, cnt0, t, st.2.2.2.1, st.2.2.2.2, 0],
      st.2.2.1,
      stripColorLoopInv U idMap ls t st.1 st.2.1,
      1380 * (cnt0 - t) + 25 * cnt0 + 40,
      [coloringDS w cH cCfg G χ st.2.2.1,
       uCompDS w uH cCfg uCfg G χ st.1 st.2.1 st.2.2.1,
       Assn.list snapBuf snapL]⟩)
    with ⟨Ucur, idMapCur, dsCur, idTmp, dTmp⟩
  · -- Loop body: `t < cnt0`
    have hinvC : stripColorLoopInv U idMap ls t Ucur idMapCur := by assumption
    have ht_ls : t < ls.length := by omega
    have hsnap_t : snapL[t]'(by omega) = ls[t]'ht_ls := by
      simp [hsnapL_def, List.getElem_append_left ht_ls]
    obtain ⟨hid_lt, e_t, hmap0_t, _⟩ := hls_mem_info t ht_ls
    have hmapC_t : idMapCur (ls[t]'ht_ls) = some (.edge e_t) := by
      have := hinvC.1 t ht_ls le_rfl
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht_ls, Option.getD_some] at this
      rw [this, hmap0_t]
    sep_step; rw [hsnap_t]
    sep_step from (cCfg, uCfg, G, χ, Ucur, idMapCur)
    rw [hmapC_t]; dsimp only
    have hnext_inv : stripColorLoopInv U idMap ls (t + 1)
        (Ucur.erase (.edge e_t)) (Function.update idMapCur (ls[t]'ht_ls) none) := by
      refine ⟨?_, ?_⟩
      · intro i hi hti
        have hne_i : i ≠ t := by omega
        have hne_id : ls[i]'hi ≠ ls[t]'ht_ls := fun heq => hne_i (by
          have hfin := (List.nodup_iff_injective_getElem.mp hls_nd)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨t, ht_ls⟩) heq
          exact congrArg Fin.val hfin)
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rw [Function.update_of_ne hne_id]
        have := hinvC.1 i hi (by omega)
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
      · ext g
        rw [Finset.mem_erase, hinvC.2, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hgU, hall⟩
          refine ⟨hgU, fun i hi => ?_⟩
          by_cases hit : i = t
          · subst hit
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht_ls,
              Option.getD_some, hmap0_t]
            intro h; exact hne (Option.some.inj h).symm
          · exact hall i (by omega)
        · rintro ⟨hgU, hall⟩
          refine ⟨?_, hgU, fun i hi => hall i (by omega)⟩
          have ht' := hall t (by omega)
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht_ls,
            Option.getD_some, hmap0_t] at ht'
          intro h; exact ht' (congrArg some h.symm)
    exact hnext_inv
  · -- After loop: `Ucur = stripColorUEdges U α` and zero `snapBuf`
    have hinvEnd : stripColorLoopInv U idMap ls cnt0 Ucur idMapCur := by assumption
    have hU_eq : Ucur = stripColorUEdges U α := by
      rw [hinvEnd.2]; ext g
      unfold stripColorUEdges
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun hgU => ?_
      cases g with
      | fan f =>
        simp only [stripColorPred, iff_true]
        intro i hi
        have hi' : i < ls.length := by omega
        obtain ⟨_, e_i, hmap_i, _⟩ := hls_mem_info i hi'
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi',
          Option.getD_some, hmap_i]
        simp
      | edge e =>
        simp only [stripColorPred, decide_eq_true_eq]
        constructor
        · intro hall hcol
          obtain ⟨id, hlt, hmap⟩ := h2 (.edge e) hgU
          have hmem : id ∈ ls := by
            rw [← List.mem_toFinset, hls_fin]
            exact mem_bucketSet_ueBucket_iff.mpr ⟨hum_eq.symm ▸ hlt, e, hmap, hcol⟩
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          have hbad := hall i (by omega)
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            Option.getD_some, heq, hmap] at hbad
          exact hbad rfl
        · intro hne i hi
          have hi' : i < ls.length := by omega
          obtain ⟨_, e_i, hmap_i, hcol_i⟩ := hls_mem_info i hi'
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi',
            Option.getD_some, hmap_i]
          intro heq
          rcases Option.some.inj heq with heq'
          cases heq'
          exact hne hcol_i
    rw [hU_eq]
    have hle_snap : cnt0 ≤ snapL.length := by omega
    sep_step from (snapL, cnt0)
    rw [hsnap_len]
    sep_step

/-! ### `uStripUEdgesProg`: strip all u-edges across colors `1 .. κ`, leaving `uFanCollection U` -/

/-- Decidable `Bool` predicate keeping all u-fans and all u-edges of color `≥ α`. -/
def geColorPred (α : ℕ) : UComponent ℕ ℕ → Bool
  | .edge e => decide (α ≤ e.color)
  | .fan _ => true

/-- Strip all u-edges of colors `1 .. kappa` from `UCompDS`, leaving `uFanCollection U`. -/
wram_def uStripUEdgesProg (fStripColor : ℕ) (cH, uH, kappa, snapBuf) {
  kp1 := kappa + 1
  for alpha in 1 .. kp1 {
    d := fStripColor(cH, uH, alpha, snapBuf)
  }
  return 0
}

def uStripUEdgesSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds => ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ),
    ⌜args = [cH, uH, cCfg.κ, snapBuf] ∧
      (∀ e ∈ EdgeGraph.uEdges U, e.color ∈ Finset.Icc 1 cCfg.κ)⌝ *
    coloringDS w cH cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ U idMap ds *
    Assn.free snapBuf cCfg.m
  post := fun (cCfg, uCfg, G, χ, U, _) args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (snapBuf : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, cCfg.κ, snapBuf] ∧ r = 0⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ (EdgeGraph.uFanCollection U) idMap' ds' *
      Assn.free snapBuf cCfg.m

theorem uStripUEdgesProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fStripColor : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uStripUEdgesProg fStripColor))
    (isPriv : ℕ → Bool)
    (hStripColor : OMeets (rdictOracle w dp isPriv) w p fStripColor
      ((uStripUEdgesColorSpec w).withCost fun (_, _, _, _, U, _, α) _ =>
        1460 * (EdgeGraph.uEdgesOfColor U α).card + 180)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uStripUEdgesSpec w).withCost fun (cCfg, _, _, _, U, _) _ =>
        1460 * (EdgeGraph.uEdges U).card + 220 * cCfg.κ + 80) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hcols
  sep_words
  have hκ_eq : uCfg.κ = cCfg.κ := by assumption
  have hcW : ColoringWordOk w cCfg := by assumption
  have hκ1_lt : cCfg.κ + 1 < 2 ^ w := hcW.κ_lt
  have hκ_pos : 1 ≤ cCfg.κ := by assumption
  sep_step; subst hkp1
  have hinit_eq : U = U.filter (fun g => geColorPred 1 g = true) := by
    ext g; simp only [Finset.mem_filter, iff_self_and]
    intro hg; cases g with
    | fan _ => rfl
    | edge e =>
      simp only [geColorPred, decide_eq_true_eq]
      exact (Finset.mem_Icc.mp (hcols e (EdgeGraph.mem_uEdges.mpr hg))).1
  sep_for (fun alpha (st : Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      DictState × ℕ) =>
    ⟨[cH, uH, cCfg.κ, snapBuf, cCfg.κ + 1, alpha, st.2.2.2],
      st.2.2.1,
      1 ≤ alpha ∧ alpha ≤ cCfg.κ + 1 ∧ st.1 = U.filter (fun g => geColorPred alpha g = true),
      (1460 : ℤ) * (EdgeGraph.uEdges st.1).card + 205 * (cCfg.κ + 1 - alpha) + 30,
      [coloringDS w cH cCfg G χ st.2.2.1,
       uCompDS w uH cCfg uCfg G χ st.1 st.2.1 st.2.2.1,
       Assn.free snapBuf cCfg.m]⟩)
    with ⟨Ucur, idMapCur, dsCur, dTmp⟩
  · -- Loop body: `1 ≤ alpha < cCfg.κ + 1`
    have hα_ge : 1 ≤ alpha := by assumption
    have hUcur_eq : Ucur = U.filter (fun g => geColorPred alpha g = true) := by assumption
    have hα_le_u : alpha ≤ uCfg.κ := by rw [hκ_eq]; omega
    have hcard_add := card_uEdges_stripColorUEdges_add Ucur alpha
    have hnext_eq : stripColorUEdges Ucur alpha =
        U.filter (fun g => geColorPred (alpha + 1) g = true) := by
      rw [hUcur_eq]; ext g
      unfold stripColorUEdges
      simp only [Finset.mem_filter]
      cases g with
      | fan _ => simp [stripColorPred, geColorPred]
      | edge e =>
        simp only [stripColorPred, geColorPred, decide_eq_true_eq, and_assoc]
        refine and_congr_right fun _ => ?_; omega
    sep_step from (cCfg, uCfg, G, χ, Ucur, idMapCur, alpha)
  · -- After loop: `alpha = cCfg.κ + 1`, so `Ucur = uFanCollection U`
    have hUend_eq : Ucur = U.filter (fun g => geColorPred (cCfg.κ + 1) g = true) := by assumption
    have hU_fans : Ucur = EdgeGraph.uFanCollection U := by
      rw [hUend_eq]; ext g
      simp only [EdgeGraph.uFanCollection, Finset.mem_filter]
      refine and_congr_right fun hg => ?_
      cases g with
      | fan _ => simp [EdgeGraph.isFanComponent, geColorPred]
      | edge e =>
        have hle := (Finset.mem_Icc.mp (hcols e (EdgeGraph.mem_uEdges.mpr hg))).2
        simp [EdgeGraph.isFanComponent, geColorPred]; omega
    rw [hU_fans]
    sep_step
  · rw [← hinit_eq]; omega

end Vizing.Sec7Prog
