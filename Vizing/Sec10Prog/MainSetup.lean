module

public import Vizing.Sec10Prog.WrapUpProg
public import Vizing.Sec10Prog.Module
public import Vizing.Pipeline.Input
public import Vizing.Pipeline.Output
public import Vizing.Prob.OFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setup, `log2WordProg`, top-level `Euler-Color` `OMeetsP` lift, and linear-space config

Provides the building blocks used by `Vizing/Sec10Prog/MainProg.lean`:
* `initRangeProg`, `initRangeSpec`, `initRangeCost`, `initRangeProg_meetsPriv`, `initRangeMod`:
  deterministic `O(m)` helper initializing `mem[dst + i] := i`.
* `log2WordProg`, `log2WordSpec`, `log2WordCost`, `log2WordProg_meetsPriv`, `log2WordMod`, and
  `linearWordSize_encodeGraph_eq`: deterministic `O(log x + 1)` helper computing `Nat.log 2 x`
  so `vizingMainProg` can compute `bWord = linearWordSize cProg (encodeGraph n es) / 2` from
  `(n, m)` and `cProg`.
* `EulerTopInput`, `eulerTopOSpec`, `eulerWhpConst`, `eulerColorProg_top_omeetsP`:
  lifts `eulerColorProg_lemma_10_4` to a unified `OMeetsP` judgment on `DS9.DictState`
  with static dictionary handle `dictH` and clean-dictionary invariant `dictCleanInv dictH K`.
* `MainCfg`, `MainCfg.algSpace`, `MainCfg.dictCap`, `MainCfg.dictMemSize`, `MainCfg.totalSpace`,
  `MainCfg.mainIsPriv`, `MainCfg.effDictCap`, `MainCfg.wordBound`, `MainCfg.mainLinearWordC`,
  `MainCfg.mainLinearWordC_bounds`: linear-space `O(n + m)` address layout (algorithm
  workspace `[0, algSpace n m)` plus single shared dictionary `[algSpace n m, totalSpace n m)`).
* `SimpleGraphInput`, `SimpleGraphInput.enc`, `SimpleGraphInput.IsValidColoring`, and heap/coloring
  helper lemmas.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### `initRangeProg`: initialize `mem[dst + i] := i` in `O(m)` time -/

/-- Fill `mem[dst .. dst + len - 1]` with `0, 1, ..., len - 1` and return `0`. -/
wram_def initRangeProg (dst, len) {
  for i in 0 .. len {
    mem[dst + i] := i
  }
  return 0
}

/-- Specification of `initRangeProg`: overwrites a buffer `buf` at `dst` with `List.range buf.length`. -/
def initRangeSpec (w : ℕ) : Spec (List ℕ) where
  pre buf args := ⨆ dst : ℕ,
    ⌜args = [dst, buf.length] ∧ 1 < 2 ^ w ∧ dst + buf.length < 2 ^ w⌝ *
    Assn.list dst buf
  post buf args r := ⨆ dst : ℕ,
    ⌜args = [dst, buf.length] ∧ r = 0⌝ *
    Assn.list dst (List.range buf.length)

/-- Explicit step bound for `initRangeProg`. -/
def initRangeCost (m : ℕ) : ℕ := 20 * m + 15

private theorem list_set_range_append_drop {buf : List ℕ} {i : ℕ} (hi : i < buf.length) :
    (List.range i ++ buf.drop i).set i i = List.range (i + 1) ++ buf.drop (i + 1) := by
  rw [List.set_append]
  simp only [List.length_range, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.range_succ, List.append_assoc,
    List.singleton_append]

/-- `initRangeProg` runs in at most `20 * m + 15` steps, respecting every private memory region. -/
theorem initRangeProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initRangeProg) :
    MeetsPriv w p f ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length) := by
  intro isPriv
  sep_enter buf with hw1 hdst
  sep_for fun i =>
    ⟨[dst, buf.length, i], (), i ≤ buf.length, 10 * (buf.length - i) + 4,
      [Assn.list dst (List.range i ++ buf.drop i)]⟩
  · sep_run
    exact list_set_range_append_drop hhi
  · sep_run
  · unfold initRangeCost; omega

/-- WordRAM module providing `initRangeProg`. -/
def initRangeMod : Module String := ⟨[("initRange", fun _ => initRangeProg)]⟩

/-! ### `log2WordProg`: compute `Nat.log 2 x` in `O(log x + 1)` time -/

/-- Compute `Nat.log 2 x` by repeated halving, using zero memory. -/
wram_def log2WordProg (x) {
  r := 0
  while 1 < x {
    x := x / 2
    r := r + 1
  }
  return r
}

/-- Specification of `log2WordProg`: returns `Nat.log 2 x` with zero memory footprint. -/
def log2WordSpec (w : ℕ) : Spec ℕ where
  pre x args := ⌜args = [x] ∧ 2 < 2 ^ w ∧ x < 2 ^ w⌝
  post x args r := ⌜args = [x] ∧ r = Nat.log 2 x⌝

/-- Explicit step bound for `log2WordProg`. -/
def log2WordCost (x : ℕ) : ℕ := 20 * Nat.log 2 x + 15

/-- `log2WordProg` runs in at most `20 * Nat.log 2 x + 15` steps, respecting every private memory
region. -/
theorem log2WordProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some log2WordProg) :
    MeetsPriv w p f ((log2WordSpec w).withCost fun x _ => log2WordCost x) := by
  intro isPriv
  sep_enter x with hw2 hx
  sep_step
  sep_while (fun q : ℕ × ℕ =>
    ⟨[q.1, q.2], (), q.1 ≤ x ∧ q.2 + Nat.log 2 q.1 = Nat.log 2 x, 20 * Nat.log 2 q.1 + 10, []⟩)
    (fun q => q.1) from (x, 0) with ⟨cur, acc⟩
  · have hlog_step : Nat.log 2 cur = Nat.log 2 (cur / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by norm_num) (by omega)
    have hlog_le : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
    sep_run
  · have hlog0 : Nat.log 2 cur = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    sep_run
  · unfold log2WordCost; omega

/-- WordRAM module providing `log2WordProg`. -/
def log2WordMod : Module String := ⟨[("log2Word", fun _ => log2WordProg)]⟩

private theorem foldr_max_flatMap_fin_le {n : ℕ} (es : List (Fin n × Fin n)) :
    (es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).foldr max 0 ≤ n := by
  induction es with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons]
    have h1 : (hd.1 : ℕ) < n := hd.1.isLt
    have h2 : (hd.2 : ℕ) < n := hd.2.isLt
    omega

/-- Exact formula for `linearWordSize c (encodeGraph n es)` in terms of `n`, `m = es.length`, and
`c`, matching the arithmetic performed inside `vizingMainProg`. -/
theorem linearWordSize_encodeGraph_eq (c n : ℕ) (es : List (Fin n × Fin n)) :
    linearWordSize c (encodeGraph n es) =
      Nat.log 2 (2 * es.length + max n es.length + 4) + 1 + c := by
  unfold linearWordSize
  have hlen : (encodeGraph n es).length = 2 * es.length + 2 := length_encodeGraph n es
  have hfold : (encodeGraph n es).foldr max 0 = max n es.length := by
    unfold encodeGraph
    simp only [List.foldr_cons]
    have hle := foldr_max_flatMap_fin_le es
    omega
  rw [hlen, hfold]
  have hsum : 2 * es.length + 2 + max n es.length + 2 = 2 * es.length + max n es.length + 4 := by
    omega
  rw [hsum]

/-! ### Top-level `OMeetsP` lift of `eulerColorProg_lemma_10_4` -/

/-- Top-level input bundle for `eulerColorProg` on the full graph (`sub = List.range m`, `col = 0`). -/
structure EulerTopInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es

/-- Top-level separation-logic `OSpec` for `eulerColorProg` on the full graph under the shared
dictionary invariant `dictCleanInv dictH K`. -/
def eulerTopOSpec (cfg : ExtendToCfg) (K w : ℕ) :
    OSpec DS9.DictState EulerTopInput where
  pre x args ds :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        dictCleanInv dictH K ds ∧ 16 * m + cfg.dictCapConst ≤ K ∧
        G.IsSimple ∧ eulerWordBound cfg x.n m < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)
  post x args _ r ds' :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ) (col' : List ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        r = Δ + 1 ∧ dictCleanInv dictH K ds' ∧ col'.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
        (G.uncolored (colOfList m col')).card ≤ ceilDiv m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m col')).card = 0)⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col' *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)

/-- High-probability step constant for `eulerColorProg` at confidence parameter `d`. -/
def eulerWhpConst (cfg : ExtendToCfg) (d : ℕ) : ℕ :=
  max eulerDetCnode (1204 * eulerProgCeul cfg * (d + 2))

theorem simple_maxDeg_le_card {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es} :
    (EdgeGraph.ofEdgeList es hloop).maxDeg ≤ es.length := by
  refine Finset.sup_le fun v _ => ?_
  calc (EdgeGraph.ofEdgeList es hloop).deg v
      = ((EdgeGraph.ofEdgeList es hloop).incident v).card := rfl
    _ ≤ (EdgeGraph.ofEdgeList es hloop).edges.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = es.length := by simp [EdgeGraph.ofEdgeList]

private theorem simple_maxDeg_lt_n_of_pos {n : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} (hsimp : (EdgeGraph.ofEdgeList es hloop).IsSimple)
    (hΔ : 1 ≤ (EdgeGraph.ofEdgeList es hloop).maxDeg) :
    (EdgeGraph.ofEdgeList es hloop).maxDeg + 1 ≤ n := by
  set G := EdgeGraph.ofEdgeList es hloop
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : G.maxDeg = 0 := by simp [EdgeGraph.maxDeg, hemp]
    omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ hne G.deg
  have hdeg_eq : G.deg v = G.maxDeg := hv.symm
  let f : Fin es.length → Fin n := fun e =>
    if he : v ∈ G.ends e then G.otherEnd he else v
  have hinj : Set.InjOn f (G.incident v : Set (Fin es.length)) := by
    intro e₁ he₁ e₂ he₂ hfeq
    have h1 : v ∈ G.ends e₁ := (EdgeGraph.mem_incident.mp he₁).2
    have h2 : v ∈ G.ends e₂ := (EdgeGraph.mem_incident.mp he₂).2
    simp only [f, h1, h2, ↓reduceDIte] at hfeq
    apply hsimp e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _)
    rw [← EdgeGraph.otherEnd_spec h1, ← EdgeGraph.otherEnd_spec h2, hfeq]
  have himg_sub : (G.incident v).image f ⊆ Finset.univ.erase v := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    have hv_mem : v ∈ G.ends e := (EdgeGraph.mem_incident.mp he).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    simp only [f, hv_mem, ↓reduceDIte]
    exact EdgeGraph.otherEnd_ne (EdgeGraph.mem_incident.mp he).1 hv_mem
  have hcard_le : G.deg v ≤ n - 1 := by
    calc G.deg v = ((G.incident v).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card himg_sub
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hn1 : 1 ≤ n := by have := v.isLt; omega
  omega

private theorem eulerColorPost_le_eulerTopPost (cfg : ExtendToCfg) (K w : ℕ)
    (x : EulerTopInput) {eP sP cP headP degP_ptr vScrP poolP dictH : ℕ}
    (args : List ℕ)
    (hargs0 : args = [2 * x.es.length + 1, eP, x.n, x.es.length, sP, x.es.length,
      cP, headP, degP_ptr, vScrP, poolP, dictH])
    (ds₀ : DS9.DictState) (r : ℕ) (ds' : DS9.DictState) :
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let xE : EulerColorInput := ⟨x.n, x.es, x.hloop, List.range m, List.replicate m 0, G.maxDeg⟩
    (eulerColorOSpec cfg K w).post xE args ds₀ r ds' ≤
      (eulerTopOSpec cfg K w).post x args ds₀ r ds' * Assn.gc := by
  intro m G xE
  have hxG : xE.graph = G := by
    have hfin : subFinset x.es (List.range m) = Finset.univ := by
      ext e; simp [mem_subFinset_iff, e.isLt, m]
    dsimp only [EulerColorInput.graph, subEdgeGraph, EdgeGraph.restrict, EdgeGraph.ofEdgeList, xE]
    congr 1
  dsimp only [eulerColorOSpec, eulerTopOSpec]
  refine iSup_le fun ctr => iSup_le fun eP' => iSup_le fun sP' => iSup_le fun cP' =>
    iSup_le fun headP' => iSup_le fun degP' => iSup_le fun vScrP' => iSup_le fun poolP' =>
    iSup_le fun dictH' => iSup_le fun col' => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hpost => ?_
  rcases hpost with ⟨hargs, hr, hDs', hAgr, hpart', hcard', hle2'⟩
  have hctr : ctr = 2 * m + 1 := by
    rw [hargs0] at hargs
    exact (List.cons.inj hargs).1.symm
  have hpool : xE.poolLen cfg =
      eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth G.maxDeg) := by
    simp [EulerColorInput.poolLen, xE, m]
  have hcol'_len : col'.length = m := by
    have h1 := hAgr.1
    dsimp only [xE] at h1
    rw [List.length_replicate] at h1
    exact h1.symm
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine Assn.le_iSup_of eP' (Assn.le_iSup_of sP' (Assn.le_iSup_of cP'
    (Assn.le_iSup_of headP' (Assn.le_iSup_of degP' (Assn.le_iSup_of vScrP'
      (Assn.le_iSup_of poolP' (Assn.le_iSup_of dictH' (Assn.le_iSup_of col' ?_))))))))
  have hr' : r = G.maxDeg + 1 := by rw [← hxG]; exact hr
  have hpart'' : G.IsPartialColoring (G.maxDeg + 1) (colOfList m col') := by
    rw [← hxG]; exact hpart'
  have hcard'' : (G.uncolored (colOfList m col')).card ≤ ceilDiv m G.maxDeg := by
    rw [← hxG]; simpa [xE, m] using hcard'
  have hle2'' : G.maxDeg ≤ 2 → (G.uncolored (colOfList m col')).card = 0 := by
    rw [← hxG]; exact hle2'
  have hargs' : args = [2 * m + 1, eP', x.n, m, sP', m, cP', headP', degP', vScrP', poolP',
      dictH'] := by
    rw [← hctr]; simpa [xE, m] using hargs
  rw [hpool]
  dsimp only [xE]
  exact Assn.le_pure_mul ⟨hargs', hr', hDs', hcol'_len, hpart'', hcard'', hle2''⟩ le_rfl

/-- **High-probability `OMeetsP` lift of Lemma 10.4 (`eulerColorProg_lemma_10_4`)** for top-level
calls on simple graphs: for every confidence parameter `d : ℕ`, `eulerColorProg`
produces a partial `(Δ + 1)`-edge coloring leaving `≤ ⌈m / Δ⌉` uncolored edges (`0` if `Δ ≤ 2`)
within `eulerWhpConst cfg d * (m * Nat.log 2 (max n 2) + 1)` oracle steps, failing with
probability at most `(((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹` (and `0` if `Δ ≤ 2`).

Departure from the paper: This theorem derives the `O(d m log n)` high-probability bound for all
simple graphs from the explicit exponential tail of `eulerColorProg_lemma_10_4` (since the
`O(m log Δ)` high-probability claim of Lemma 10.4 fails when `m` is small next to `n`), and
inherits the `Δ(H) ≤ 2` base case, `s ≤ 3` uncolored classes, and conditional-tail domination proof
of `eulerColorProg`. See `corrections/paper.md`, "Lemma 10.4, small `m`", "The Euler partition, the
degree bound", and "Lemma 10.4, independence". -/
theorem eulerColorProg_top_omeetsP {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {degP baseP prepP postP extP self : ℕ}
    (hOself : O.call self = none)
    (hproc : p.procs[self]? = some (eulerColorProg degP baseP prepP postP extP self))
    (hdeg : MeetsPriv w p degP ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length))
    (hdeg_no : p.NoOracle O degP)
    (hbase : MeetsPriv w p baseP
      ((baseCaseColorSpec w).withCost fun x _ => baseCaseColorCost x.2.2.1.length))
    (hbase_no : p.NoOracle O baseP)
    (hprep : MeetsPriv w p prepP
      ((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length))
    (hprep_no : p.NoOracle O prepP)
    (hpost : MeetsPriv w p postP ((eulerPostCombSpec w).withCost fun x _ =>
      eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
        (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)))
    (hpost_no : p.NoOracle O postP)
    (hext : ExtendToMeetsTail cfg K O w p extP)
    (d : ℕ) :
    OMeetsP O w p self
      ((eulerTopOSpec cfg K w).withCost fun x _ =>
        eulerWhpConst cfg d * (x.es.length * Nat.log 2 (max x.n 2) + 1))
      (fun x _ _ =>
        if (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg ≤ 2 then 0
        else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) := by
  refine OMeetsP.of_body hOself hproc fun x args ds₀ => ?_
  set m := x.es.length
  set G := EdgeGraph.ofEdgeList x.es x.hloop
  set Δ := G.maxDeg
  set T := eulerWhpConst cfg d * (m * Nat.log 2 (max x.n 2) + 1)
  set Qtop := fun (o : Outcome) (_ : Regs) (ds' : DS9.DictState) =>
    (eulerTopOSpec cfg K w).post x args ds₀ o.value ds'
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨⟨hregs, rfl⟩, hrest⟩ := Assn.pure_mul_apply.mp hpre
  have hP := Assn.mul_credits_apply.mp hrest
  dsimp only [eulerTopOSpec] at hP
  rw [Assn.iSup_apply] at hP; obtain ⟨eP, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨sP, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨cP, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨headP, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨degP_ptr, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨vScrP, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨poolP, hP⟩ := hP
  rw [Assn.iSup_apply] at hP; obtain ⟨dictH, hP⟩ := hP
  simp only [mul_assoc] at hP
  obtain ⟨⟨hargs, hDs, hCap, hsimp, hwb⟩, hheap⟩ := Assn.pure_mul_apply.mp hP
  have hzc : Assn.ZeroCredit
      (Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list sP (List.range m) *
          (Assn.list cP (List.replicate m 0) *
            (Assn.list headP (List.replicate (x.n + 1) 0) *
              (Assn.list degP_ptr (List.replicate x.n 0) *
                (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                  Assn.list poolP (List.replicate
                    (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)) 0))))))) :=
    Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
      (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
          (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
            (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
              (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))))))
  have hc_sub : c - (T : ℤ) = 0 := hzc h (c - (T : ℤ)) hheap
  have hheap' : (Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate
        (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)) 0)) h (c - (T : ℤ)) := by
    simpa only [mul_assoc] using hheap
  have h104 := eulerColorProg_lemma_10_4 (cfg := cfg) (K := K)
    hOself hproc hdeg hdeg_no hbase hbase_no hprep hprep_no hpost hpost_no hext
    x.es x.hloop hsimp hDs hCap hwb (by omega : c - (T : ℤ) ≤ 0) (hargs ▸ hregs) hheap' hd hin hok hw
  set xE : EulerColorInput := ⟨x.n, x.es, x.hloop, List.range m, List.replicate m 0, Δ⟩
  set Qeul := fun (o : Outcome) (_ : Regs) (ds' : DS9.DictState) =>
    (eulerColorOSpec cfg K w).post xE
      [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ds o.value ds'
  have hcost_le : ∀ ω, costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qtop st ds hf ω ≤
      costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qeul st ds hf ω := fun ω =>
    costOfO_mono_post fun o _ ds' => by
      dsimp only [Qeul, Qtop]
      rw [← hargs]
      exact eulerColorPost_le_eulerTopPost cfg K w x args hargs ds o.value ds'
  by_cases hΔ2 : Δ ≤ 2
  · simp only [hΔ2, ↓reduceIte]
    have hlog1 : 1 ≤ Nat.log 2 (max x.n 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hT_ge : eulerDetCnode * (m + 1) ≤ T := by
      have hm_le : m + 1 ≤ m * Nat.log 2 (max x.n 2) + 1 := by
        have := Nat.mul_le_mul_left m hlog1; omega
      exact Nat.mul_le_mul (le_max_left _ _) hm_le
    refine le_of_eq (measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty)
    have hcω : costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qtop st ds hf ω ≤
        (T : ENNReal) :=
      le_trans (hcost_le ω) (le_trans (h104.1 hΔ2 ω) (by exact_mod_cast hT_ge))
    exact hω ((oEndsOk_of_costOfO_le_nat hcω).mono_credits (by omega))
  · simp only [hΔ2, ↓reduceIte]
    have hΔ3 : 3 ≤ Δ := by omega
    have hΔm : Δ ≤ m := simple_maxDeg_le_card
    have hΔlt : Δ + 1 ≤ x.n := simple_maxDeg_lt_n_of_pos hsimp (by dsimp only [Δ, G] at hΔ3; omega)
    have hn4 : 4 ≤ x.n := by omega
    have hΔn : Δ ≤ x.n := by omega
    have hmax_n : max x.n 2 = x.n := Nat.max_eq_left (by omega)
    obtain ⟨hT₀_le, htail⟩ := h104.2 hΔ3
    have harith := lemma_10_4_general_whp_arith (C_eul := eulerProgCeul cfg) (d := d)
      hΔ3 hΔm hn4 hΔn hT₀_le
    set δ := 200 * ((d + 2 : ℕ) : ℝ) * (Real.log (x.n : ℝ) / (Real.log (Δ : ℝ) / Real.log 2))
    set D_eul := eulerDetBound eulerDetCnode m Δ
    set Sα := ∑ i : Fin (eulerTreeNodes x.es x.hloop (List.range m)).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop (List.range m)) i
    set Sratio := 2 * ∑ i : Fin (eulerTreeNodes x.es x.hloop (List.range m)).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop (List.range m)) i /
        eulerTreeBeta (eulerTreeNodes x.es x.hloop (List.range m)) i
    set T₀ := eulerT0 cfg.C4 m Δ (D_eul : ℝ) Sα Sratio
    have hbud : (1 + δ) * (2 * T₀) ≤ ((T + 1 : ℕ) : ℝ) := by
      have h1 : (1 + δ) * (2 * T₀) ≤
          ((1204 * eulerProgCeul cfg * (d + 2) : ℕ) : ℝ) * ((m * Nat.log 2 x.n + 1 : ℕ) : ℝ) :=
        harith.2.2
      have h2 : 1204 * eulerProgCeul cfg * (d + 2) * (m * Nat.log 2 x.n + 1) ≤ T := by
        dsimp only [T, eulerWhpConst]
        rw [hmax_n]
        exact Nat.mul_le_mul_right _ (le_max_right _ _)
      have h2R : ((1204 * eulerProgCeul cfg * (d + 2) : ℕ) : ℝ) * ((m * Nat.log 2 x.n + 1 : ℕ) : ℝ) ≤
          (T : ℝ) := by exact_mod_cast h2
      push_cast; linarith
    have hsub : {ω | ¬ OEndsOk O w p ω (eulerColorProg degP baseP prepP postP extP self) Qtop st ds hf c} ⊆
        {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
          costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qeul st ds hf ω} := by
      intro ω hω
      by_contra hlt
      rw [Set.mem_ofPred_eq, not_le] at hlt
      have hlt' : costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qtop st ds hf ω <
          ENNReal.ofReal ((1 + δ) * (2 * T₀)) := lt_of_le_of_lt (hcost_le ω) hlt
      have hfin : costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qtop st ds hf ω < ⊤ :=
        lt_trans hlt' ENNReal.ofReal_lt_top
      obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp hfin
      rw [costOfO_eq_nat_iff.mpr hk] at hlt'
      have hlt_T1 : (k : ENNReal) < ((T + 1 : ℕ) : ENNReal) :=
        lt_of_lt_of_le hlt' (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hbud)
      have hk_lt : k < T + 1 := by exact_mod_cast hlt_T1
      exact hω (hk.to_oEndsOk (by omega))
    have hmeas_le : coins {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
          costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qeul st ds hf ω} ≤
        (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top coins _)]
      have hreal : coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
            costOfO O w p (eulerColorProg degP baseP prepP postP extP self) Qeul st ds hf ω} ≤
          (((max x.n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
        le_trans (htail δ harith.1) harith.2.1
      have hpos : (0 : ℝ) < ((max x.n 2 : ℕ) : ℝ) ^ (d + 2) :=
        pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
      have hcast : ENNReal.ofReal ((((max x.n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) =
          (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      rw [← hcast]
      exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hreal)
    exact le_trans (measure_mono hsub) hmeas_le

/-! ### Top-level configuration and linear space bounds -/

/-- Configuration for `vizingMainProg`, bundling the configurations of `Extend-To` (Lemma 10.2),
batch Lemma 4.2 coloring (`VizingColorRemainingCfg`), and the dictionary minimum capacity `dpKMin`. -/
structure MainCfg where
  extCfg : ExtendToGenCfg
  vCfg : VizingColorRemainingCfg
  /-- Minimum dictionary capacity (`dp.kMin`, e.g., `DictWrap.rdictKMin = 2 ^ 69`). -/
  dpKMin : ℕ
  hdpKMin : 2 ≤ dpKMin

def MainCfg.wrapCfg (mCfg : MainCfg) : WrapUpCfg :=
  ⟨mCfg.extCfg, mCfg.vCfg⟩

def MainCfg.vertArrays (mCfg : MainCfg) : ℕ :=
  mCfg.wrapCfg.vertArrays

/-- Linear slope of the shared edge-scratch / recursion-pool arena at `poolP`. -/
def MainCfg.poolSlope (mCfg : MainCfg) : ℕ :=
  max (3 * eulerPoolB mCfg.extCfg.toExtendToCfg)
    (max mCfg.extCfg.toExtendToCfg.scratchSlope mCfg.vCfg.scratchSlope)

/-- Constant offset of the shared edge-scratch / recursion-pool arena at `poolP`. -/
def MainCfg.poolConst (mCfg : MainCfg) : ℕ :=
  max (eulerPoolC0 mCfg.extCfg.toExtendToCfg)
    (max mCfg.extCfg.toExtendToCfg.scratchConst mCfg.vCfg.scratchConst)

/-- Size of the shared zeroed edge-scratch / recursion-pool arena at `poolP`. -/
def MainCfg.poolCap (mCfg : MainCfg) (m : ℕ) : ℕ :=
  mCfg.poolSlope * m + mCfg.poolConst

theorem MainCfg.eulerPool_le_poolCap (mCfg : MainCfg) (m : ℕ) :
    3 * eulerPoolB mCfg.extCfg.toExtendToCfg * m + eulerPoolC0 mCfg.extCfg.toExtendToCfg ≤
      mCfg.poolCap m := by
  unfold MainCfg.poolCap MainCfg.poolSlope MainCfg.poolConst
  have h1 := Nat.mul_le_mul_right m (le_max_left (3 * eulerPoolB mCfg.extCfg.toExtendToCfg)
    (max mCfg.extCfg.toExtendToCfg.scratchSlope mCfg.vCfg.scratchSlope))
  have h2 := le_max_left (eulerPoolC0 mCfg.extCfg.toExtendToCfg)
    (max mCfg.extCfg.toExtendToCfg.scratchConst mCfg.vCfg.scratchConst)
  omega

theorem MainCfg.wrapEdgeScratch_le_poolCap (mCfg : MainCfg) (m : ℕ) :
    mCfg.wrapCfg.edgeScratchSize m ≤ mCfg.poolCap m := by
  unfold MainCfg.poolCap MainCfg.poolSlope MainCfg.poolConst MainCfg.wrapCfg
    WrapUpCfg.edgeScratchSize ExtendToCfg.edgeScratchSize VizingColorRemainingCfg.edgeScratchSize
  dsimp only
  have hs1 : mCfg.extCfg.toExtendToCfg.scratchSlope * m ≤
      max (3 * eulerPoolB mCfg.extCfg.toExtendToCfg)
        (max mCfg.extCfg.toExtendToCfg.scratchSlope mCfg.vCfg.scratchSlope) * m :=
    Nat.mul_le_mul_right m (le_trans (le_max_left _ _) (le_max_right _ _))
  have hs2 : mCfg.vCfg.scratchSlope * m ≤
      max (3 * eulerPoolB mCfg.extCfg.toExtendToCfg)
        (max mCfg.extCfg.toExtendToCfg.scratchSlope mCfg.vCfg.scratchSlope) * m :=
    Nat.mul_le_mul_right m (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc1 : mCfg.extCfg.toExtendToCfg.scratchConst ≤
      max (eulerPoolC0 mCfg.extCfg.toExtendToCfg)
        (max mCfg.extCfg.toExtendToCfg.scratchConst mCfg.vCfg.scratchConst) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc2 : mCfg.vCfg.scratchConst ≤
      max (eulerPoolC0 mCfg.extCfg.toExtendToCfg)
        (max mCfg.extCfg.toExtendToCfg.scratchConst mCfg.vCfg.scratchConst) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  omega

/-- Combined dictionary capacity constant covering both `Extend-To` and Lemma 4.2. -/
def MainCfg.dictCapConst (mCfg : MainCfg) : ℕ :=
  max mCfg.extCfg.toExtendToCfg.dictCapConst mCfg.vCfg.dictCapConst

/-- Dictionary capacity opened by `vizingMainProg` when `m ≥ 1`:
`max (16 * m + dictCapConst) dpKMin`. -/
def MainCfg.dictCap (mCfg : MainCfg) (m : ℕ) : ℕ :=
  max (16 * m + mCfg.dictCapConst) mCfg.dpKMin

/-- Private memory footprint (in words) of the single shared dictionary (`rdictMemSize`). -/
def MainCfg.dictMemSize (mCfg : MainCfg) (m : ℕ) : ℕ :=
  703 * mCfg.dictCap m + 716

/-- Total non-private address space used by `vizingMainProg` on an `n`-vertex, `m`-edge graph:
`2*m + 2` (input) `+ m` (`sub`) `+ m` (`col`) `+ (n + 1)` (`head`) `+ n` (`deg`)
`+ vertArrays * n` (`vScr`) `+ poolCap m` (`pool`) `= O(n + m)`.
The single shared dictionary starts at `dictH = algSpace n m`. -/
def MainCfg.algSpace (mCfg : MainCfg) (n m : ℕ) : ℕ :=
  4 * m + 2 * n + 3 + mCfg.vertArrays * n + mCfg.poolCap m

/-- Total address space (algorithm workspace + dictionary private region) on an `(n, m)` graph. -/
def MainCfg.totalSpace (mCfg : MainCfg) (n m : ℕ) : ℕ :=
  mCfg.algSpace n m + mCfg.dictMemSize m

/-- Private memory indicator for the single shared dictionary of `vizingMainProg`:
empty (`fun _ => false`) when `m = 0` (no dictionary opened), and the interval
`[algSpace n m, algSpace n m + dictMemSize m)` when `m ≥ 1`. -/
def MainCfg.mainIsPriv (mCfg : MainCfg) (n m : ℕ) : ℕ → Bool :=
  if m = 0 then fun _ => false
  else fun a => decide (mCfg.algSpace n m ≤ a ∧ a < mCfg.algSpace n m + mCfg.dictMemSize m)

/-- Effective dictionary capacity (`0` when `m = 0`, `dictCap m` when `m ≥ 1`). -/
def MainCfg.effDictCap (mCfg : MainCfg) (m : ℕ) : ℕ :=
  if m = 0 then 0 else mCfg.dictCap m

theorem MainCfg.mainIsPriv_alg (mCfg : MainCfg) (n m : ℕ) :
    ∀ a < mCfg.algSpace n m, mCfg.mainIsPriv n m a = false := by
  intro a ha
  unfold MainCfg.mainIsPriv
  split_ifs
  · rfl
  · simp; omega

theorem MainCfg.mainIsPriv_dict (mCfg : MainCfg) {n m : ℕ} (hm : 1 ≤ m) :
    ∀ a, mCfg.algSpace n m ≤ a → a < mCfg.algSpace n m + mCfg.dictMemSize m →
      mCfg.mainIsPriv n m a = true := by
  intro a h1 h2
  unfold MainCfg.mainIsPriv
  have hm0 : m ≠ 0 := by omega
  simp [hm0, h1, h2]

/-- Combined word-size lower bound covering `vizingMainProg`, `rdictInit`, `eulerColorProg`,
and `wrapUpProg`. -/
def MainCfg.wordBound (mCfg : MainCfg) (n m : ℕ) : ℕ :=
  max (max (mCfg.totalSpace n m + 2) 4096)
    (max (eulerWordBound mCfg.extCfg.toExtendToCfg n m) (mCfg.wrapCfg.wordBound n m))

/-- Fixed linear-word-size constant `c` (depending only on `mCfg`) ensuring
`mCfg.wordBound n es.length < 2 ^ linearWordSize c (encodeGraph n es)` for every graph `(n, es)`. -/
def MainCfg.mainLinearWordC (mCfg : MainCfg) : ℕ :=
  let eCfg := mCfg.extCfg.toExtendToCfg
  let vCfg := mCfg.vCfg
  let K_n := mCfg.vertArrays + 2 + eCfg.wordN + vCfg.wordN + 70
  let K_m := 4 + mCfg.poolSlope + 703 * 16 + eCfg.wordM + vCfg.wordM + 10
  let K_c := mCfg.poolConst + 703 * (mCfg.dictCapConst + mCfg.dpKMin) + 716 +
    eCfg.wordConst + vCfg.wordConst + 4200
  let K := max K_n (max K_m K_c)
  Nat.log 2 (K + 1) + 1

/-- Every word size `linearWordSize c (encodeGraph n es)` with `mCfg.mainLinearWordC ≤ c`
strictly dominates `mCfg.wordBound n es.length` (hence `totalSpace`, `4096`, `eulerWordBound`,
and `wrapCfg.wordBound`). -/
theorem MainCfg.mainLinearWordC_bounds (mCfg : MainCfg) {c : ℕ}
    (hc : mCfg.mainLinearWordC ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    mCfg.wordBound n es.length < 2 ^ linearWordSize c (encodeGraph n es) := by
  set m := es.length
  set K_n := mCfg.vertArrays + 2 + mCfg.extCfg.toExtendToCfg.wordN + mCfg.vCfg.wordN + 70
  set K_m := 4 + mCfg.poolSlope + 703 * 16 + mCfg.extCfg.toExtendToCfg.wordM + mCfg.vCfg.wordM + 10
  set K_c := mCfg.poolConst + 703 * (mCfg.dictCapConst + mCfg.dpKMin) + 716 +
    mCfg.extCfg.toExtendToCfg.wordConst + mCfg.vCfg.wordConst + 4200
  set K := max K_n (max K_m K_c)
  have h2c : K + 1 ≤ 2 ^ c := by
    have hlt : K + 1 < 2 ^ mCfg.mainLinearWordC := Nat.lt_pow_succ_log_self (by norm_num) (K + 1)
    have hpow : 2 ^ mCfg.mainLinearWordC ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hprod : (K + 1) * (n + 2 * m + 5) ≤ 2 ^ linearWordSize c (encodeGraph n es) :=
    le_trans (Nat.mul_le_mul_right _ h2c) (two_pow_linearWordSize_encodeGraph c n es)
  have hKn : K_n ≤ K := le_max_left _ _
  have hKm : K_m ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKc : K_c ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have htot_le : mCfg.totalSpace n m + 2 ≤ K * n + K * m + K := by
    unfold MainCfg.totalSpace MainCfg.algSpace MainCfg.poolCap MainCfg.dictMemSize MainCfg.dictCap
    have hcap_le : max (16 * m + mCfg.dictCapConst) mCfg.dpKMin ≤
        16 * m + mCfg.dictCapConst + mCfg.dpKMin := by omega
    have h703 := Nat.mul_le_mul_left 703 hcap_le
    have h703_exp : 703 * (16 * m + mCfg.dictCapConst + mCfg.dpKMin) =
        703 * (16 * m) + 703 * (mCfg.dictCapConst + mCfg.dpKMin) := by ring
    have h1 : (mCfg.vertArrays + 2) * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (4 + mCfg.poolSlope + 703 * 16) * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have h1' : (mCfg.vertArrays + 2) * n = 2 * n + mCfg.vertArrays * n := by ring
    have h2' : (4 + mCfg.poolSlope + 703 * 16) * m =
        4 * m + mCfg.poolSlope * m + 703 * (16 * m) := by ring
    have hKc_le : mCfg.poolConst + 703 * (mCfg.dictCapConst + mCfg.dpKMin) + 716 + 5 ≤ K := by
      have : K_c ≤ K := hKc
      dsimp only [K_c] at this
      omega
    linarith
  have heul_le : eulerWordBound mCfg.extCfg.toExtendToCfg n m ≤ K * n + K * m + K := by
    unfold eulerWordBound ExtendToCfg.wordBound
    have h1 : mCfg.extCfg.toExtendToCfg.wordN * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h2 : mCfg.extCfg.toExtendToCfg.wordM * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have h3 : 6 * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    omega
  have hwrap_le : mCfg.wrapCfg.wordBound n m ≤ K * n + K * m + K := by
    unfold MainCfg.wrapCfg WrapUpCfg.wordBound ExtendToCfg.wordBound VizingColorRemainingCfg.wordBound
    dsimp only
    have h1 : mCfg.extCfg.toExtendToCfg.wordN * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h2 : mCfg.extCfg.toExtendToCfg.wordM * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have h3 : mCfg.vCfg.wordN * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h4 : mCfg.vCfg.wordM * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have hthr : wrapUpProgThreshold n ≤ 70 * n + 210 := by
      unfold wrapUpProgThreshold
      have hlog : Nat.log 2 (max n 2) ≤ max n 2 := Nat.log_le_self 2 (max n 2)
      omega
    have h5 : 70 * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h6 : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have h4096_le : 4096 ≤ K := by
    have h1 : 4096 ≤ K_c := by dsimp only [K_c]; omega
    exact le_trans h1 hKc
  have hwb_le : mCfg.wordBound n m ≤ K * n + K * m + K := by
    unfold MainCfg.wordBound
    exact max_le (max_le htot_le (le_trans h4096_le (Nat.le_add_left _ _)))
      (max_le heul_le hwrap_le)
  have hexp : (K + 1) * (n + 2 * m + 5) = K * n + 2 * (K * m) + 5 * K + n + 2 * m + 5 := by ring
  have hlt_exp : K * n + K * m + K < (K + 1) * (n + 2 * m + 5) := by rw [hexp]; omega
  exact lt_of_le_of_lt hwb_le (lt_of_lt_of_le hlt_exp hprod)

/-! ### Structured simple-graph input and heap/coloring helpers -/

/-- Structured input bundle for Theorem 1.1 (`EdgeColoringStatement`). -/
structure SimpleGraphInput where
  n : ℕ
  G : SimpleGraph (Fin n)
  hdec : DecidableRel G.Adj
  es : List (Fin n × Fin n)
  hes : IsEdgeList G es

attribute [instance] SimpleGraphInput.hdec

/-- Graph encoding of a `SimpleGraphInput`. -/
def SimpleGraphInput.enc (x : SimpleGraphInput) : List ℕ :=
  encodeGraph x.n x.es

/-- Target output property for Theorem 1.1: `out` lists the colors of `x.es` under a valid
`(x.G.maxDegree + 1)`-edge coloring of `x.G`. -/
def SimpleGraphInput.IsValidColoring (x : SimpleGraphInput) (out : List ℕ) : Prop :=
  ∃ χ : Sym2 (Fin x.n) → ℕ,
    IsEdgeColoring x.G (x.G.maxDegree + 1) χ ∧ out = x.es.map fun e => χ s(e.1, e.2)

theorem isValidColoring_nil {x : SimpleGraphInput} (hm : x.es.length = 0) :
    x.IsValidColoring [] := by
  have hes_nil : x.es = [] := List.eq_nil_of_length_eq_zero hm
  refine ⟨fun _ => 0, ⟨fun e he => ?_, fun e he => ?_⟩, by simp [hes_nil]⟩
  · have := (x.hes.2 e).mp he; simp [hes_nil] at this
  · have := (x.hes.2 e).mp he; simp [hes_nil] at this

theorem isValidColoring_of_fullColoring {x : SimpleGraphInput} {col' : List ℕ}
    (hlen : col'.length = x.es.length)
    (hfull : (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).IsFullColoring
      ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg + 1)
      (colOfList x.es.length col')) :
    x.IsValidColoring col' := by
  have hΔ : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).maxDeg = x.G.maxDegree :=
    EdgeGraph.maxDeg_ofSimpleGraph x.hes
  have hfull' : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).IsFullColoring
      (x.G.maxDegree + 1) (colOfList x.es.length col') := by
    rw [← hΔ]; exact hfull
  obtain ⟨χ, hcol, hagree⟩ := EdgeGraph.exists_isEdgeColoring_of_isFullColoring hfull'
  refine ⟨χ, hcol, ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi_es : i < x.es.length := by omega
  have hsome := hagree ⟨i, hi_es⟩
  have hval := (colOfList_eq_some_iff.mp hsome).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.get_eq_getElem] at hval
  simpa using hval

theorem two_le_n_of_edges_pos (x : SimpleGraphInput) (hm : 1 ≤ x.es.length) :
    2 ≤ x.n := by
  have hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
  have he : x.es[0] ∈ x.es := List.getElem_mem (by omega)
  have hne : x.es[0].1 ≠ x.es[0].2 := hloop _ he
  have h1 : x.es[0].1.val < x.n := x.es[0].1.isLt
  have h2 : x.es[0].2.val < x.n := x.es[0].2.isLt
  have hval_ne : x.es[0].1.val ≠ x.es[0].2.val := fun h => hne (Fin.ext h)
  omega

/-- Every simple graph on `n` vertices has at most `n * n` edges. -/
theorem edges_length_le_n_sq (x : SimpleGraphInput) : x.es.length ≤ x.n * x.n := by
  have hnodup : x.es.Nodup := List.Nodup.of_map (fun e => s(e.1, e.2)) x.hes.1
  have hcard : x.es.length = x.es.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  rw [hcard]
  calc x.es.toFinset.card
      ≤ (Finset.univ : Finset (Fin x.n × Fin x.n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = x.n * x.n := by simp [Fintype.card_prod, Fintype.card_fin]

/-- Logarithmic bound for `log2WordCost` on `N = 2 * m + max n m + 4` when `m ≥ 1`. -/
theorem log2_encN_le_of_simple (x : SimpleGraphInput) (hm : 1 ≤ x.es.length) :
    Nat.log 2 (2 * x.es.length + max x.n x.es.length + 4) ≤ 2 * Nat.log 2 x.n + 5 := by
  have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm
  have hmsq : x.es.length ≤ x.n * x.n := edges_length_le_n_sq x
  have h1 : x.n ≤ x.n * x.n := Nat.le_mul_self x.n
  have hN : 2 * x.es.length + max x.n x.es.length + 4 ≤ 8 * (x.n * x.n) := by
    have h4 : 4 ≤ x.n * x.n := Nat.mul_le_mul hn2 hn2
    omega
  have hlt_n : x.n < 2 ^ (Nat.log 2 x.n + 1) := Nat.lt_pow_succ_log_self (by norm_num) x.n
  have hlt_sq : x.n * x.n < 2 ^ (2 * Nat.log 2 x.n + 2) := by
    have hmul : x.n * x.n < 2 ^ (Nat.log 2 x.n + 1) * 2 ^ (Nat.log 2 x.n + 1) :=
      Nat.mul_lt_mul'' hlt_n hlt_n
    rw [← pow_add] at hmul
    simpa only [show Nat.log 2 x.n + 1 + (Nat.log 2 x.n + 1) = 2 * Nat.log 2 x.n + 2 by omega] using hmul
  have hlt_8 : 8 * (x.n * x.n) < 2 ^ (2 * Nat.log 2 x.n + 5) := by
    have hpow : 2 ^ (2 * Nat.log 2 x.n + 5) = 8 * 2 ^ (2 * Nat.log 2 x.n + 2) := by
      rw [show 2 * Nat.log 2 x.n + 5 = 3 + (2 * Nat.log 2 x.n + 2) by omega, pow_add]; norm_num
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hlt_sq (by norm_num)
  have hlog_lt : Nat.log 2 (2 * x.es.length + max x.n x.es.length + 4) < 2 * Nat.log 2 x.n + 5 :=
    Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hN hlt_8)
  omega

theorem eulerExactDepth_le_self_main (Δ : ℕ) : eulerExactDepth Δ ≤ Δ := by
  by_cases h : Δ ≤ 2
  · have : eulerExactDepth Δ = 0 := by unfold eulerExactDepth; simp [h]
    omega
  · have h2 : 2 ^ eulerExactDepth Δ ≤ 2 * (Δ - 2) := two_pow_eulerExactDepth_le (by omega)
    have hlin : ∀ k, k ≤ 2 ^ k / 2 + 1 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    have := hlin (eulerExactDepth Δ)
    omega

theorem noDebt_mul_main {P Q : Assn} (hP : P.NoDebt) (hQ : Q.NoDebt) : (P * Q).NoDebt := by
  show P * Q ≤ Assn.gc
  rw [← Assn.gc_mul_gc]
  exact Assn.mul_le_mul_of_le hP hQ

/-- Split `Assn.free (2 * m + 2) (algSpace - (2 * m + 2))` into the six contiguous zeroed
workspace arrays of `vizingMainProg`. -/
theorem main_workspace_split (mCfg : MainCfg) (n m : ℕ) :
    Assn.free (2 * m + 2) (mCfg.algSpace n m - (2 * m + 2)) =
      Assn.list (2 * m + 2) (List.replicate m 0) *
      Assn.list (3 * m + 2) (List.replicate m 0) *
      Assn.list (4 * m + 2) (List.replicate (n + 1) 0) *
      Assn.list (4 * m + n + 3) (List.replicate n 0) *
      Assn.list (4 * m + 2 * n + 3) (List.replicate (mCfg.vertArrays * n) 0) *
      Assn.list (4 * m + 2 * n + 3 + mCfg.vertArrays * n) (List.replicate (mCfg.poolCap m) 0) := by
  have hsum : mCfg.algSpace n m - (2 * m + 2) =
      m + (m + ((n + 1) + (n + (mCfg.vertArrays * n + mCfg.poolCap m)))) := by
    unfold MainCfg.algSpace; omega
  rw [Assn.free, hsum]
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate]
  have ha1 : 2 * m + 2 + m = 3 * m + 2 := by omega
  have ha2 : 3 * m + 2 + m = 4 * m + 2 := by omega
  have ha3 : 4 * m + 2 + (n + 1) = 4 * m + n + 3 := by omega
  have ha4 : 4 * m + n + 3 + n = 4 * m + 2 * n + 3 := by omega
  rw [ha1, ha2, ha3, ha4]
  ac_rfl

end Vizing
