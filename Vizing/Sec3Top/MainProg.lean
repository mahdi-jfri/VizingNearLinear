module

public import Vizing.Sec3Top.BipColorRecProg
public import Vizing.Sec10Prog.MainSetup
public import Vizing.Sec10Prog.Module
public import Vizing.Graph.Module
public import Vizing.Pipeline.Entry
public import Vizing.Statement.Main
import Mathlib.Tactic.Ring

/-!
# Top-level Theorem 3.1 program, module, and `BipartiteEdgeColoringStatement` (`MainProg`)

Completes the Theorem 3.1 (`bipartite.tex`) formalization modulo the verified Lemma 3.2 callee
(`Lemma32MeetsP`):

* `bipMainProg`: entry procedure (`idx "bipMain" = 0`) that reads `(n, m)` from `encodeGraph n es`,
  returns `0` immediately when `m = 0`, and otherwise carves `(sub, col, head, deg, pool, work)`
  from the free memory above `2 * m + 2`, initializes `sub[0..m-1] := 0..m-1` via `initRangeProg`,
  runs `bipColorRecProg` with degree bound `B = n`, and copies the resulting `Δ`-edge coloring to
  addresses `0..m-1` via `writeOutput`.
* `bipTopMod (l32Name : String)`: WordRAM module bundling all 19 procedures of `Vizing/Sec3Top/`.
* `Theorem31Callees`: structure bundling a linked program `P` placing `bipTopMod l32Name` and its
  deterministic dependencies together with `Lemma32MeetsP` for `idx l32Name`.
* `bipMainProg_meetsP_entry`: entry `MeetsP` judgment (`entrySpecFor`) at `wordSize (bipWordSizeC l32Cfg)`
  with step budget `bipMainConst l32Cfg d * (m * (Nat.log 2 n) ^ 4 + 1) - 2` and failure bound
  `((max n 2) ^ d)⁻¹`.
* `theorem_3_1_of_lemma32 : Theorem31Callees → BipartiteEdgeColoringStatement`: directly proves
  **Theorem 3.1** (`Vizing/Statement/Main.lean`) with exponent `k = 4` via
  `one_sub_le_coins_of_meetsP_entryFor`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3

/-! ### 1. Top-level entry procedure `bipMainProg` and module `bipTopMod` -/

/-- Entry procedure for Theorem 3.1: reads `(n, m)` from `mem[0..1]`, returns `0` if `m = 0`, and
otherwise runs `initRange`, `bipColorRec`, and `writeOutput`. -/
wram_def bipMainProg (fInitRange fRec fWriteOut : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  if m == 0 {
    return 0
  } else {
    sub := 2 * m + 2
    col := sub + m
    head := col + m
    deg := head + n + 1
    pool := deg + n
    work := pool + 50 * m + 25 * n + 45
    r := fInitRange(sub, m)
    r := fRec(2, n, m, sub, m, col, head, deg, pool, work)
    res := fWriteOut(col, m)
    return res
  }
}

/-- WordRAM module bundling all top-level Theorem 3.1 procedures, with `"bipMain"` first (index `0`
when placed at the head of a `link` list) and calling `l32Name` for Lemma 3.2. -/
def bipTopMod (l32Name : String) : Module String := ⟨[
  ("bipMain", fun idx =>
    bipMainProg (idx "initRange") (idx "bipColorRec") (idx "writeOutput")),
  ("bipColorRec", fun idx =>
    bipColorRecProg (idx "subMaxDeg") (idx "bipBaseCase") (idx "eulerPrepPart")
      (idx "bipCombine") (idx "bipColorRec")),
  ("bipCombine", fun idx =>
    bipCombineProg (idx "bipPrepBase") (idx "bipExtendBoth") (idx "bipTeardown") (idx "fill")),
  ("bipExtendBoth", fun idx =>
    bipExtendBothProg (idx "bipExtendBothCore")),
  ("bipExtendBothCore", fun idx =>
    bipExtendBothCoreProg (idx "bipExtendMatching") (idx "bipCompactU")),
  ("bipExtendMatching", fun idx =>
    bipExtendMatchingProg (idx l32Name) (idx "bipCompactU")),
  ("bipPrepBase", fun idx =>
    bipPrepBaseProg (idx "bipPrepTwoLeast") (idx "bipExtractEnds")
      (idx "bipInitBaseStruct") (idx "bipPopulateBase")),
  ("bipTeardown", fun idx =>
    bipTeardownProg (idx "bipWriteBack") (idx "bipBaseClear") (idx "fill")),
  ("bipPrepTwoLeast", fun idx =>
    bipPrepTwoLeastProg (idx "bipShiftSub2") (idx "bipCountColors") (idx "bipFindTwoLeast")),
  ("bipInitBaseStruct", fun idx =>
    bipInitBaseStructProg (idx "bipBaseInitHeader") (idx "bipBaseInit")),
  ("bipPopulateBase", fun idx =>
    bipPopulateBaseProg (idx "bipBaseColor")),
  ("bipBaseCase", fun _ => bipBaseCaseProg),
  ("bipShiftSub2", fun _ => bipShiftSub2Prog),
  ("bipCountColors", fun _ => bipCountColorsProg),
  ("bipFindTwoLeast", fun idx =>
    bipFindTwoLeastProg (idx "bipFindTwoLeastScan")),
  ("bipFindTwoLeastScan", fun _ => bipFindTwoLeastScan),
  ("bipExtractEnds", fun _ => bipExtractEndsProg),
  ("bipCompactU", fun idx =>
    bipCompactUProg (idx "bipBaseGetColor")),
  ("bipWriteBack", fun idx =>
    bipWriteBackProg (idx "bipBaseGetColor"))
]⟩

/-- The procedure names of `bipTopMod` are distinct. -/
theorem bipTopMod_names_nodup (l32Name : String) : (bipTopMod l32Name).names.Nodup := by
  have h : (bipTopMod l32Name).names = (bipTopMod "").names := rfl
  rw [h]
  exact nodup_of_check (by decide)

/-- The combined procedure names of `bipTopMod` and all its deterministic dependency modules are
distinct (independent of `l32Name`). -/
theorem bipTop_deps_nodup (l32Name : String) :
    (linkNames [bipTopMod l32Name, initRangeMod, writeOutputMod, sec10BaseMod, graphMod,
      bipColorMod, vsetsMod, idxSetMod, colorCountMod, arrayMod]).Nodup := by
  have h : linkNames [bipTopMod l32Name, initRangeMod, writeOutputMod, sec10BaseMod, graphMod,
        bipColorMod, vsetsMod, idxSetMod, colorCountMod, arrayMod] =
      linkNames [bipTopMod "", initRangeMod, writeOutputMod, sec10BaseMod, graphMod] ++
      linkNames [bipColorMod, vsetsMod, idxSetMod, colorCountMod, arrayMod] := rfl
  rw [h, List.nodup_append]
  refine ⟨nodup_of_check (by decide), nodup_of_check (by decide), ?_⟩
  have hdisj : (linkNames [bipTopMod "", initRangeMod, writeOutputMod, sec10BaseMod, graphMod]).all
      (fun s => !decide (s ∈ linkNames [bipColorMod, vsetsMod, idxSetMod, colorCountMod, arrayMod])) =
      true := by decide
  intro a ha b hb hab
  subst hab
  have := List.all_eq_true.mp hdisj a ha
  simp [hb] at this

/-- Complete linked program providing `bipTopMod`, its deterministic dependencies, and a verified
Lemma 3.2 callee (`Lemma32MeetsP`). -/
structure Theorem31Callees where
  l32Cfg : Lemma32Cfg
  l32Name : String
  P : Program
  idx : String → ℕ
  hmain0 : idx "bipMain" = 0
  htop : (bipTopMod l32Name).Placed P idx
  hinit : initRangeMod.Placed P idx
  hwrite : writeOutputMod.Placed P idx
  hsec10 : sec10BaseMod.Placed P idx
  hgraph : graphMod.Placed P idx
  hbip : bipColorMod.Placed P idx
  hvsets : vsetsMod.Placed P idx
  hidx : idxSetMod.Placed P idx
  hcc : colorCountMod.Placed P idx
  harr : arrayMod.Placed P idx
  hL32 : ∀ w, Lemma32MeetsP l32Cfg w P (idx l32Name)

/-! ### 2. Pure graph, encoding, space, and cost/error bridge lemmas -/

/-- Target output property for Theorem 3.1: `out` lists the colors of `x.es` under a valid
`x.G.maxDegree`-edge coloring of `x.G`. -/
def BipValidColoring (x : SimpleGraphInput) (out : List ℕ) : Prop :=
  ∃ χ : Sym2 (Fin x.n) → ℕ,
    IsEdgeColoring x.G x.G.maxDegree χ ∧ out = x.es.map fun e => χ s(e.1, e.2)

theorem bipValidColoring_nil {x : SimpleGraphInput} (hm : x.es.length = 0) :
    BipValidColoring x [] := by
  have hes_nil : x.es = [] := List.eq_nil_of_length_eq_zero hm
  refine ⟨fun _ => 0, ⟨fun e he => ?_, fun e he => ?_⟩, by simp [hes_nil]⟩
  · have := (x.hes.2 e).mp he; simp [hes_nil] at this
  · have := (x.hes.2 e).mp he; simp [hes_nil] at this

theorem bipValidColoring_of_fullColoring {x : SimpleGraphInput} {col' : List ℕ}
    (hlen : col'.length = x.es.length)
    (hfull : (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).IsFullColoring
      (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg
      (colOfList x.es.length col')) :
    BipValidColoring x col' := by
  have hΔ : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).maxDeg = x.G.maxDegree :=
    EdgeGraph.maxDeg_ofSimpleGraph x.hes
  have hfull' : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).IsFullColoring
      x.G.maxDegree (colOfList x.es.length col') := by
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

theorem isBipartiteEdges_of_isBipartite {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hbip : G.IsBipartite) (hes : IsEdgeList G es) :
    IsBipartiteEdges es := by
  obtain ⟨c⟩ := hbip
  refine ⟨fun v => decide ((c v).val = 0), fun e he => ?_⟩
  have hadj : G.Adj e.1 e.2 := (hes.2 s(e.1, e.2)).mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hne : c e.1 ≠ c e.2 := c.valid hadj
  have h1 : (c e.1).val < 2 := (c e.1).isLt
  have h2 : (c e.2).val < 2 := (c e.2).isLt
  have hval_ne : (c e.1).val ≠ (c e.2).val := fun h => hne (Fin.ext h)
  intro heq
  have hiff : ((c e.1).val = 0) ↔ ((c e.2).val = 0) := by
    simpa [decide_eq_decide] using heq
  omega

theorem es_length_eq_card {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es) :
    es.length = G.edgeFinset.card := by
  have hset : (es.map fun e => s(e.1, e.2)).toFinset = G.edgeFinset := by
    ext e
    simp only [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
    exact (hes.2 e).symm
  rw [← hset, List.toFinset_card_of_nodup hes.1, List.length_map]

theorem es_length_le_sq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es) :
    es.length ≤ n * n := by
  have hnd : es.Nodup := List.Nodup.of_map _ hes.1
  calc es.length = es.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n * n := by simp

theorem ofEdgeList_maxDeg_le_n {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es) :
    (EdgeGraph.ofEdgeList es (EdgeGraph.isLoopless_of_isEdgeList hes)).maxDeg ≤ n := by
  have hΔ : (EdgeGraph.ofSimpleGraph G es hes).maxDeg = G.maxDegree :=
    EdgeGraph.maxDeg_ofSimpleGraph hes
  change (EdgeGraph.ofSimpleGraph G es hes).maxDeg ≤ n
  rw [hΔ]
  by_cases hn : n = 0
  · subst hn; simp [SimpleGraph.maxDegree]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans (Finset.card_le_univ _) (by simp)

theorem subEdgeGraph_range_eq {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    subEdgeGraph es hloop (List.range es.length) = EdgeGraph.ofEdgeList es hloop := by
  unfold subEdgeGraph EdgeGraph.restrict EdgeGraph.ofEdgeList
  congr 1
  ext e
  simp only [mem_subFinset_iff, List.mem_range, e.isLt, Finset.mem_univ]

theorem encodeGraph_eq_cons_edgeCells {n : ℕ} (es : List (Fin n × Fin n)) :
    encodeGraph n es = n :: es.length :: edgeCells (toNatEdges es) := by
  unfold encodeGraph edgeCells toNatEdges
  rw [List.flatMap_map]

/-- Total memory addresses used by `bipMainProg` (using `50 * m + 25 * n + 45` for `pool`). -/
def bipMainTotalSpace (l32Cfg : Lemma32Cfg) (n m : ℕ) : ℕ :=
  (2 * m + 2) + m + m + (n + 1) + n + (50 * m + 25 * n + 45) + bipWorkSize l32Cfg n m

theorem bipMainTotalSpace_lt_two_pow_wordSize (l32Cfg : Lemma32Cfg) {c : ℕ}
    (hc : bipWordSizeC l32Cfg ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    bipMainTotalSpace l32Cfg n es.length + 100 < 2 ^ wordSize c (encodeGraph n es) ∧
    (∀ m' Δ', m' ≤ es.length → Δ' ≤ n →
      l32Cfg.wordBound n m' Δ' < 2 ^ wordSize c (encodeGraph n es)) :=
  bipTotalSpace_lt_two_pow_wordSize l32Cfg hc n es

theorem encodeGraph_words_lt_two_pow_wordSize (l32Cfg : Lemma32Cfg) {c : ℕ}
    (hc : bipWordSizeC l32Cfg ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es).length < 2 ^ wordSize c (encodeGraph n es) ∧
    ∀ v ∈ encodeGraph n es, v < 2 ^ wordSize c (encodeGraph n es) := by
  have hc_pos : 1 ≤ c := le_trans (by omega) (le_trans (bipWordSizeC_ge_four l32Cfg) hc)
  have hpow : ((encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 2) ^ c <
      2 ^ wordSize c (encodeGraph n es) := pow_lt_two_pow_wordSize hc_pos (encodeGraph n es)
  have hN_le : (encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 2 ≤
      ((encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 2) ^ c :=
    Nat.le_self_pow (by omega) _
  refine ⟨by omega, fun v hv => ?_⟩
  have hvm : v ≤ (encodeGraph n es).foldr max 0 := le_foldr_max_of_mem hv
  omega

/-- Top-level constant `K(d)` for Theorem 3.1 with exponent `k = 4`. -/
def bipMainConst (l32Cfg : Lemma32Cfg) (d : ℕ) : ℕ :=
  24 * (80 * l32Cfg.C32 + 30000) * (d + 10) + 500

theorem bipMain_cost_le {l32Cfg : Lemma32Cfg} {d n m : ℕ} (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) :
    initRangeCost m + bipRecCost l32Cfg (d + 10) n m n + (17 * m + 12) + 200 ≤
      bipMainConst l32Cfg d * (m * Nat.log 2 n ^ 4 + 1) - 2 := by
  have hlog1 : 1 ≤ Nat.log 2 n := by
    have h1 : 1 = Nat.log 2 2 := by decide
    have h2 : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn2
    omega
  have hmax_eq : max n 2 = n := Nat.max_eq_left hn2
  have hlog_add : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
  have hlog3 : (Nat.log 2 n + 1) ^ 3 ≤ 8 * Nat.log 2 n ^ 3 := by
    calc (Nat.log 2 n + 1) ^ 3 ≤ (2 * Nat.log 2 n) ^ 3 := Nat.pow_le_pow_left hlog_add 3
      _ = 8 * Nat.log 2 n ^ 3 := by ring
  have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
  have hclog1 : Nat.clog 2 n + 1 ≤ 3 * Nat.log 2 n := by omega
  have hprod : (Nat.log 2 n + 1) ^ 3 * (Nat.clog 2 n + 1) ≤ 24 * Nat.log 2 n ^ 4 := by
    calc (Nat.log 2 n + 1) ^ 3 * (Nat.clog 2 n + 1)
        ≤ (8 * Nat.log 2 n ^ 3) * (3 * Nat.log 2 n) := Nat.mul_le_mul hlog3 hclog1
      _ = 24 * Nat.log 2 n ^ 4 := by ring
  set A := (80 * l32Cfg.C32 + 30000) * (d + 10)
  set P := m * Nat.log 2 n ^ 4
  have hrec : bipRecCost l32Cfg (d + 10) n m n ≤ 24 * A * P := by
    unfold bipRecCost
    rw [hmax_eq, Nat.mul_assoc ((80 * l32Cfg.C32 + 30000) * (d + 10) * m)]
    have hmul : A * m * ((Nat.log 2 n + 1) ^ 3 * (Nat.clog 2 n + 1)) ≤
        A * m * (24 * Nat.log 2 n ^ 4) := Nat.mul_le_mul_left (A * m) hprod
    have h1 : A * m * (24 * Nat.log 2 n ^ 4) = 24 * A * P := by
      dsimp only [P]; ring
    exact le_trans hmul (le_of_eq h1)
  have hm_le : m ≤ P := by
    have : 1 ≤ Nat.log 2 n ^ 4 := Nat.one_le_pow 4 _ hlog1
    dsimp only [P]; nlinarith
  unfold initRangeCost bipMainConst
  have hA : 24 * (80 * l32Cfg.C32 + 30000) * (d + 10) = 24 * A := by
    dsimp only [A]; rw [Nat.mul_assoc]
  have h1 : (24 * A + 500) * (P + 1) = 24 * A * P + 24 * A + 500 * P + 500 := by ring
  rw [hA, h1]
  omega

theorem bipMain_workspace_split (l32Cfg : Lemma32Cfg) (n m w : ℕ)
    (hfit : bipMainTotalSpace l32Cfg n m < 2 ^ w) :
    let sub := 2 * m + 2
    let col := sub + m
    let head := col + m
    let deg := head + n + 1
    let pool := deg + n
    let work := pool + 50 * m + 25 * n + 45
    let poolUsed := eulerPoolSize 25 20 m (Nat.clog 2 n + 1)
    Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2)) =
      Assn.free sub m * Assn.free col m * Assn.free head (n + 1) * Assn.free deg n *
      Assn.free pool poolUsed * Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
      Assn.free work (bipWorkSize l32Cfg n m) *
      Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m) := by
  intro sub col head deg pool work poolUsed
  have hclog_le : Nat.clog 2 n ≤ n := by
    by_cases h1 : n ≤ 1
    · interval_cases n <;> simp
    · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpool_le : poolUsed ≤ 50 * m + 25 * n + 45 := by
    dsimp only [poolUsed]; unfold eulerPoolSize; omega
  have htot : 2 ^ w - (2 * m + 2) =
      m + (m + ((n + 1) + (n + (poolUsed + ((50 * m + 25 * n + 45 - poolUsed) +
        (bipWorkSize l32Cfg n m + (2 ^ w - bipMainTotalSpace l32Cfg n m))))))) := by
    unfold bipMainTotalSpace at hfit ⊢; omega
  have hsp : ∀ p a b, Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := fun p a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have ha1 : sub + m = col := rfl
  have ha2 : col + m = head := rfl
  have ha3 : head + (n + 1) = deg := by dsimp only [deg]; omega
  have ha4 : deg + n = pool := rfl
  have ha5 : pool + poolUsed + (50 * m + 25 * n + 45 - poolUsed) = work := by
    dsimp only [work]; omega
  have ha6 : work + bipWorkSize l32Cfg n m = bipMainTotalSpace l32Cfg n m := by
    dsimp only [work, pool, deg, head, col, sub]; unfold bipMainTotalSpace; omega
  rw [show (2 * m + 2 : ℕ) = sub from rfl, htot]
  rw [hsp sub m, ha1]
  rw [hsp col m, ha2]
  rw [hsp head (n + 1), ha3]
  rw [hsp deg n, ha4]
  rw [hsp pool poolUsed]
  rw [hsp (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed), ha5]
  rw [hsp work (bipWorkSize l32Cfg n m), ha6]
  ac_rfl

/-! ### 3. Entry `MeetsP` theorem for `bipMainProg` -/

private theorem bipMain_after_rec_triP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {fWriteOut d : ℕ}
    (hWrite : Meets w p fWriteOut ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (x : SimpleGraphInput) (hm1 : 1 ≤ x.es.length) (hn2 : 2 ≤ x.n) (hw2 : 2 < 2 ^ w)
    (v_rec : ℕ) (c₁₀ : ℤ)
    (hc₁₀ : c₁₀ = ((bipMainConst l32Cfg d * (x.es.length * Nat.log 2 x.n ^ 4 + 1) - 2 : ℕ) : ℤ) -
      (initRangeCost x.es.length : ℤ) - (bipRecCost l32Cfg (d + 10) x.n x.es.length x.n : ℤ) - 70) :
    let n := x.n
    let es := x.es
    let m := es.length
    let hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
    let sub := 2 * m + 2
    let col := sub + m
    let head := col + m
    let deg := head + n + 1
    let pool := deg + n
    let work := pool + 50 * m + 25 * n + 45
    let poolUsed := eulerPoolSize 25 20 m (Nat.clog 2 n + 1)
    let recIn : BipRecInput := ⟨n, es, hloop, List.range m, List.replicate m 0, n⟩
    let ρ₁₀ := argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_rec]
    let FRec : Assn := (0 ↦ n) * (1 ↦ m) *
      Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
      Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)
    TriP w p
      (fun ρ => ⌜ρ = ρ₁₀⌝ * $ c₁₀ *
        (((bipColorRecSpec l32Cfg w).withCost fun y _ =>
            bipRecCost l32Cfg (d + 10) y.n y.sub.length y.B).post
            recIn [2, n, m, sub, m, col, head, deg, pool, work] v_rec * FRec))
      (Stmt.seq (Stmt.call 10 fWriteOut [.reg 4, .reg 2]) (Stmt.ret (.reg 10)))
      (fun o _ => ⨆ out : List ℕ, ⌜o.value = out.length ∧ BipValidColoring x out⌝ *
        Assn.list 0 out)
      0 := by
  intro n es m hloop sub col head deg pool work poolUsed recIn ρ₁₀ FRec
  set buf0 : List ℕ := (encodeGraph n es).take m
  have hbuf0_len : buf0.length = m := by
    simp only [buf0, List.length_take, length_encodeGraph]; omega
  have henc_split : (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) =
      Assn.list 0 buf0 * Assn.list m ((encodeGraph n es).drop m) := by
    have h1 : (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) =
        Assn.list 0 (encodeGraph n es) := by
      dsimp only [m]; rw [encodeGraph_eq_cons_edgeCells]; simp [Assn.list, mul_assoc]
    calc (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es))
        = Assn.list 0 (encodeGraph n es) := h1
      _ = Assn.list 0 (buf0 ++ (encodeGraph n es).drop m) := by
            dsimp only [buf0]; rw [List.take_append_drop]
      _ = Assn.list 0 buf0 * Assn.list m ((encodeGraph n es).drop m) := by
            rw [Assn.list_append, zero_add, hbuf0_len]
  set FW : Assn := Assn.list m ((encodeGraph n es).drop m) * Assn.list sub (List.range m) *
    Assn.free head (n + 1) * Assn.free deg n * Assn.free pool poolUsed *
    Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
    Assn.free work (bipWorkSize l32Cfg n m) *
    Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (col' : List ℕ),
      ⌜col'.length = m ∧ BipValidColoring x col'⌝ *
      (⌜ρ = ρ₁₀⌝ * $ (c₁₀ - ((17 * m + 12 : ℕ) : ℤ)) *
        (((writeOutputSpec w).withCost fun y _ => 17 * y.1.length + 12).pre
            (col', buf0) [col, m] * FW)))
    ?_ fun ρ => ?_
  swap
  · simp only [FRec, FW, Spec.withCost, bipColorRecSpec, writeOutputSpec, recIn,
      List.length_range, BipRecInput.poolLen]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (eP_1 : ℕ) (subP_1 : ℕ) (colP_1 : ℕ) (headP_1 : ℕ) (degP_1 : ℕ)
        (poolP_1 : ℕ) (work_1 : ℕ) (col' : List ℕ),
        ⌜[2, n, m, sub, m, col, head, deg, pool, work] =
              [eP_1, n, m, subP_1, m, colP_1, headP_1, degP_1, poolP_1, work_1] ∧
            v_rec = 0 ∧ AgreeOutsideSub (List.range m) (List.replicate m 0) col' ∧
            (subEdgeGraph es hloop (List.range m)).IsFullColoring
              (subEdgeGraph es hloop (List.range m)).maxDeg (colOfList m col')⌝ *
        Assn.list eP_1 (edgeCells (toNatEdges es)) * Assn.list subP_1 (List.range m) *
        Assn.list colP_1 col' * Assn.free headP_1 (n + 1) * Assn.free degP_1 n *
        Assn.free poolP_1 poolUsed * Assn.free work_1 (bipWorkSize l32Cfg n m) *
        ((0 ↦ n) * (1 ↦ m) *
          Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
          Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)))
        h0 (c0 - c₁₀) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨eP_1, subP_1, colP_1, headP_1, degP_1, poolP_1, work_1, col', hx''⟩ := by
      simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, _, hagree, hfull⟩, hmem⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, _, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := heqs
    have hcol'L : col'.length = m := by simpa using hagree.1.symm
    rw [subEdgeGraph_range_eq] at hfull
    have hvalid : BipValidColoring x col' := bipValidColoring_of_fullColoring hcol'L hfull
    refine (Assn.iSup_apply _ _ _).mpr ⟨col', Assn.pure_mul_apply.mpr ⟨⟨hcol'L, hvalid⟩, ?_⟩⟩
    have hle :
        Assn.list 2 (edgeCells (toNatEdges es)) * Assn.list sub (List.range m) *
          Assn.list col col' * Assn.free head (n + 1) * Assn.free deg n *
          Assn.free pool poolUsed * Assn.free work (bipWorkSize l32Cfg n m) *
          ((0 ↦ n) * (1 ↦ m) *
            Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
            Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)) ≤
        $ (-c₁₀) * (⌜ρ₁₀ = ρ₁₀⌝ * $ (c₁₀ - ((17 * m + 12 : ℕ) : ℤ)) *
          ((⨆ (colArr : ℕ),
              ⌜[col, m] = [colArr, col'.length] ∧ buf0.length = col'.length ∧ 1 < 2 ^ w⌝ *
              Assn.list colArr col' * Assn.list 0 buf0) *
            $ ((17 * col'.length + 12 : ℕ) : ℤ) *
            (Assn.list m ((encodeGraph n es).drop m) * Assn.list sub (List.range m) *
              Assn.free head (n + 1) * Assn.free deg n * Assn.free pool poolUsed *
              Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
              Assn.free work (bipWorkSize l32Cfg n m) *
              Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)))) := by
      have hrearr :
          Assn.list 2 (edgeCells (toNatEdges es)) * Assn.list sub (List.range m) *
            Assn.list col col' * Assn.free head (n + 1) * Assn.free deg n *
            Assn.free pool poolUsed * Assn.free work (bipWorkSize l32Cfg n m) *
            ((0 ↦ n) * (1 ↦ m) *
              Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
              Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)) =
          ((0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es))) *
            Assn.list col col' * Assn.list sub (List.range m) *
            Assn.free head (n + 1) * Assn.free deg n * Assn.free pool poolUsed *
            Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
            Assn.free work (bipWorkSize l32Cfg n m) *
            Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m) := by
        ac_rfl
      rw [hrearr, henc_split]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of col ?_
      rw [hcol'L]
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply, show c0 - c₁₀ - -c₁₀ = c0 by ring] at hres
    exact hres
  refine TriP.exists_pre fun col' => TriP.pure_pre fun ⟨hcol'L, hvalid⟩ => ?_
  refine triP_seq_det_call hWrite (r := 10) (args := [.reg 4, .reg 2])
    (x := (col', buf0)) (vs := [col, m])
    (ρ := ρ₁₀) (c := c₁₀ - ((17 * m + 12 : ℕ) : ℤ)) (F := FW)
    (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl) EvalsArgs.nil))
    fun res => ?_
  have hρ₁₁_eq : Function.update ρ₁₀ 10 res =
      argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_rec, res] :=
    update_argRegs_snoc [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_rec] rfl res
  simp only [hρ₁₁_eq]
  have hcost_ok := bipMain_cost_le (l32Cfg := l32Cfg) (d := d) (n := n) (m := m) hn2 hm1
  refine TriP.of_tri ((Tri.ret (ρ := argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_rec, res])
    (c := c₁₀ - ((17 * m + 12 : ℕ) : ℤ) - ((argsSize [.reg 4, .reg 2] : ℤ) + 2))
    (EvalsTo.reg 10)).conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => ?_)
  intro h0 c0 hx
  obtain ⟨⟨rfl, rfl⟩, hx1⟩ := Assn.pure_credits_apply.mp hx
  simp only [Spec.withCost, writeOutputSpec, Outcome.value, Assn.iSup_mul] at hx1 ⊢
  obtain ⟨colArr, hx2⟩ := (Assn.iSup_apply _ _ _).mp hx1
  obtain ⟨⟨_, hres_eq⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx2)
  have hres_val : argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_rec, res] 10 =
      col'.length := hres_eq
  set T : ℕ := bipMainConst l32Cfg d * (m * Nat.log 2 n ^ 4 + 1) - 2
  set c_rem : ℤ := (T : ℤ) - (initRangeCost m : ℤ) - (bipRecCost l32Cfg (d + 10) n m n : ℤ) -
      ((17 * m + 12 : ℕ) : ℤ) - 76
  have hc_rem : c₁₀ - ((17 * m + 12 : ℕ) : ℤ) -
      ((argsSize [.reg 4, .reg 2] : ℤ) + 2) - (((Expr.reg 10).size : ℤ) + 1) = c_rem := by
    rw [hc₁₀]; simp only [c_rem, T, n, m, es, argsSize, Expr.size]; ring
  have hFW_nd : FW.NoDebt := by
    show FW ≤ Assn.gc
    exact noDebt_mul_main (noDebt_mul_main (noDebt_mul_main (noDebt_mul_main
      (noDebt_mul_main (noDebt_mul_main (noDebt_mul_main (Assn.noDebt_list _ _)
        (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _))
      (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _))
      (Assn.noDebt_list _ _)
  have hcr : 0 ≤ c_rem := by
    dsimp only [c_rem, T]
    omega
  have hfin :
      $ (c₁₀ - ((17 * m + 12 : ℕ) : ℤ) -
          ((argsSize [.reg 4, .reg 2] : ℤ) + 2) - (((Expr.reg 10).size : ℤ) + 1)) *
        (Assn.list colArr col' * (Assn.list 0 col' * FW)) ≤
      (⨆ out : List ℕ, ⌜col'.length = out.length ∧ BipValidColoring x out⌝ * Assn.list 0 out *
        Assn.gc) := by
    rw [hc_rem]
    refine Assn.le_iSup_of col' ?_
    have hrearr :
        $ c_rem * (Assn.list colArr col' * (Assn.list 0 col' * FW)) =
        Assn.list 0 col' * ($ c_rem * (Assn.list colArr col' * FW)) := by
      rw [← mul_assoc (Assn.list colArr col'), mul_comm (Assn.list colArr col') (Assn.list 0 col'),
        mul_assoc (Assn.list 0 col'), ← mul_assoc ($ c_rem), mul_comm ($ c_rem) (Assn.list 0 col'),
        mul_assoc (Assn.list 0 col')]
    rw [hrearr]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_pure_mul ⟨rfl, hvalid⟩ le_rfl) le_rfl)
    refine Assn.mul_le_mul_of_le le_rfl ?_
    exact noDebt_mul_main (Assn.credits_le_gc hcr) (noDebt_mul_main (Assn.noDebt_list _ _) hFW_nd)
  simpa only [hres_val] using hfin h0 c0 (Assn.credits_mul_apply.mpr hmem)

private theorem bipMain_calls_triP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {fInitRange fRec fWriteOut d : ℕ}
    (hInit : Meets w p fInitRange ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hRec : MeetsP w p fRec
      ((bipColorRecSpec l32Cfg w).withCost fun x _ => bipRecCost l32Cfg (d + 10) x.n x.sub.length x.B)
      (fun x _ => bipRecErr (d + 10) x.n x.sub.length x.B))
    (hWrite : Meets w p fWriteOut ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (x : SimpleGraphInput) (hbip : x.G.IsBipartite)
    (hspace : bipMainTotalSpace l32Cfg x.n x.es.length + 100 < 2 ^ w)
    (hwb : ∀ m' Δ', m' ≤ x.es.length → Δ' ≤ x.n → l32Cfg.wordBound x.n m' Δ' < 2 ^ w)
    (hm1 : 1 ≤ x.es.length) (c₈ : ℤ)
    (hc₈ : c₈ = ((bipMainConst l32Cfg d * (x.es.length * Nat.log 2 x.n ^ 4 + 1) - 2 : ℕ) : ℤ) - 54) :
    let n := x.n
    let es := x.es
    let m := es.length
    let sub := 2 * m + 2
    let col := sub + m
    let head := col + m
    let deg := head + n + 1
    let pool := deg + n
    let work := pool + 50 * m + 25 * n + 45
    let H0 : Assn := (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
      Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2))
    TriP w p
      (fun ρ => ⌜ρ = argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work]⌝ * $ c₈ * H0)
      (Stmt.seq (Stmt.call 9 fInitRange [.reg 3, .reg 2])
        (Stmt.seq (Stmt.call 9 fRec
            [.const 2, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8])
          (Stmt.seq (Stmt.call 10 fWriteOut [.reg 4, .reg 2])
            (Stmt.ret (.reg 10)))))
      (fun o _ => ⨆ out : List ℕ, ⌜o.value = out.length ∧ BipValidColoring x out⌝ *
        Assn.list 0 out)
      ((((max x.n 2 : ℕ) : ENNReal) ^ d)⁻¹) := by
  intro n es m sub col head deg pool work H0
  have hw2 : 2 < 2 ^ w := by unfold bipMainTotalSpace at hspace; omega
  have hsp_lt : bipMainTotalSpace l32Cfg n m < 2 ^ w := by dsimp only [n, m, es]; omega
  have hn2 : 2 ≤ n := two_le_n_of_edges_pos x hm1
  have hloop : IsLoopless es := EdgeGraph.isLoopless_of_isEdgeList x.hes
  have hbipE : IsBipartiteEdges es := isBipartiteEdges_of_isBipartite hbip x.hes
  have hm_sq : m ≤ n * n := es_length_le_sq x.hes
  have hmax_n : (EdgeGraph.ofEdgeList es hloop).maxDeg ≤ n := ofEdgeList_maxDeg_le_n x.hes
  set poolUsed := eulerPoolSize 25 20 m (Nat.clog 2 n + 1)
  have hwork_lt : work + bipWorkSize l32Cfg n m < 2 ^ w := by
    have : work + bipWorkSize l32Cfg n m = bipMainTotalSpace l32Cfg n m := by
      dsimp only [work, pool, deg, head, col, sub]; unfold bipMainTotalSpace; omega
    omega
  have hclog_le : Nat.clog 2 n ≤ n := by
    by_cases h1 : n ≤ 1
    · omega
    · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpool_le : poolUsed ≤ 50 * m + 25 * n + 45 := by
    dsimp only [poolUsed]; unfold eulerPoolSize; omega
  set ρ₈ := argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work]
  set FRest : Assn := (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
    Assn.free col m * Assn.free head (n + 1) * Assn.free deg n *
    Assn.free pool poolUsed * Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
    Assn.free work (bipWorkSize l32Cfg n m) *
    Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)
  -- `r := fInitRange(sub, m)`
  refine TriP.mono_pre
    (P := fun ρ => ⌜ρ = ρ₈⌝ * $ (c₈ - (initRangeCost m : ℤ)) *
      (((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length).pre
          (List.replicate m 0) [sub, m] * FRest))
    ?_ fun ρ => by
      simp only [H0, FRest, Spec.withCost, initRangeSpec, List.length_replicate,
        Assn.mul_iSup, Assn.iSup_mul]
      rw [bipMain_workspace_split l32Cfg n m w hsp_lt]
      refine Assn.le_iSup_of sub ?_
      have hsub_free : Assn.free sub m = Assn.list sub (List.replicate m 0) := rfl
      rw [hsub_free]
      sep_entail
  refine triP_seq_det_call hInit (r := 9) (args := [.reg 3, .reg 2])
    (x := List.replicate m 0) (vs := [sub, m])
    (ρ := ρ₈) (c := c₈ - (initRangeCost m : ℤ)) (F := FRest)
    (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl) EvalsArgs.nil))
    fun v_init => ?_
  have hρ₉_eq : Function.update ρ₈ 9 v_init =
      argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_init] :=
    update_argRegs_snoc [2 * m + 2, n, m, sub, col, head, deg, pool, work] rfl v_init
  simp only [hρ₉_eq]
  set ρ₉ := argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_init]
  set c₉ : ℤ := c₈ - (initRangeCost m : ℤ) - ((argsSize [.reg 3, .reg 2] : ℤ) + 2)
  set recIn : BipRecInput := ⟨n, es, hloop, List.range m, List.replicate m 0, n⟩
  set FRec : Assn := (0 ↦ n) * (1 ↦ m) *
    Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
    Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)
  -- `r := fRec(2, n, m, sub, m, col, head, deg, pool, work)`
  refine TriP.mono_pre
    (P := fun ρ => ⌜ρ = ρ₉⌝ * $ (c₉ - (bipRecCost l32Cfg (d + 10) n m n : ℤ)) *
      (((bipColorRecSpec l32Cfg w).withCost fun y _ =>
          bipRecCost l32Cfg (d + 10) y.n y.sub.length y.B).pre
          recIn [2, n, m, sub, m, col, head, deg, pool, work] * FRec))
    ?_ fun ρ => ?_
  swap
  · simp only [FRest, FRec, Spec.withCost, initRangeSpec, bipColorRecSpec, recIn,
      List.length_replicate, List.length_range, BipRecInput.poolLen]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (dst : ℕ), ⌜[sub, m] = [dst, m] ∧ v_init = 0⌝ *
        Assn.list dst (List.range m) *
        ((0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
          Assn.free col m * Assn.free head (n + 1) * Assn.free deg n *
          Assn.free pool poolUsed * Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
          Assn.free work (bipWorkSize l32Cfg n m) *
          Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)))
        h0 (c0 - c₉) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨dst, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, _⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, _⟩ := heqs
    have hmax_rng : (subEdgeGraph es hloop (List.range m)).maxDeg ≤ n := by
      rw [subEdgeGraph_range_eq]; exact hmax_n
    have hle :
        Assn.list sub (List.range m) *
          ((0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
            Assn.free col m * Assn.free head (n + 1) * Assn.free deg n *
            Assn.free pool poolUsed * Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
            Assn.free work (bipWorkSize l32Cfg n m) *
            Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)) ≤
        $ (-c₉) * (⌜ρ₉ = ρ₉⌝ * $ (c₉ - (bipRecCost l32Cfg (d + 10) n m n : ℤ)) *
          ((⨆ (eP : ℕ) (subP : ℕ) (colP : ℕ) (headP : ℕ) (degP : ℕ) (poolP : ℕ) (work_1 : ℕ),
              ⌜[2, n, m, sub, m, col, head, deg, pool, work] =
                    [eP, n, m, subP, m, colP, headP, degP, poolP, work_1] ∧
                  IsBipartiteEdges es ∧ 1 ≤ m ∧ (List.range m).Nodup ∧
                  (∀ e ∈ List.range m, e < m) ∧ m = m ∧
                  (subEdgeGraph es hloop (List.range m)).maxDeg ≤ n ∧ n ≤ n ∧
                  poolP + poolUsed < 2 ^ w ∧ work_1 + bipWorkSize l32Cfg n m < 2 ^ w ∧
                  (∀ m' Δ', m' ≤ m → Δ' ≤ n → l32Cfg.wordBound n m' Δ' < 2 ^ w) ∧
                  2 < 2 ^ w⌝ *
              Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP (List.range m) *
              Assn.list colP (List.replicate m 0) * Assn.free headP (n + 1) * Assn.free degP n *
              Assn.free poolP poolUsed * Assn.free work_1 (bipWorkSize l32Cfg n m)) *
            $ (bipRecCost l32Cfg (d + 10) n m n) *
            ((0 ↦ n) * (1 ↦ m) *
              Assn.free (pool + poolUsed) (50 * m + 25 * n + 45 - poolUsed) *
              Assn.free (bipMainTotalSpace l32Cfg n m) (2 ^ w - bipMainTotalSpace l32Cfg n m)))) := by
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of 2 (Assn.le_iSup_of sub (Assn.le_iSup_of col (Assn.le_iSup_of head
        (Assn.le_iSup_of deg (Assn.le_iSup_of pool (Assn.le_iSup_of work ?_))))))
      have hcol_free : Assn.free col m = Assn.list col (List.replicate m 0) := rfl
      rw [hcol_free]
      sep_entail
      · exact List.nodup_range
      · intro e he; exact List.mem_range.mp he
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply, show c0 - c₉ - -c₉ = c0 by ring] at hres
    exact hres
  refine (triP_seq_call hRec (r := 9)
    (args := [.const 2, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8])
    (x := recIn) (vs := [2, n, m, sub, m, col, head, deg, pool, work])
    (ρ := ρ₉) (c := c₉ - (bipRecCost l32Cfg (d + 10) n m n : ℤ)) (F := FRec) (δ₂ := 0)
    (EvalsArgs.cons (EvalsTo.const hw2)
      (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
                (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
                    (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
                      (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl) EvalsArgs.nil))))))))))
    fun v_rec => ?_).mono_bound (by
      rw [add_zero]
      unfold bipRecErr
      simp only [recIn, List.length_range]
      exact sec3_union_bound_le_inv_pow (d := d) (sec3_total_calls_le_pow hm_sq le_rfl))
  have hρ₁₀_eq : Function.update ρ₉ 9 v_rec =
      argRegs [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_rec] :=
    update_argRegs_set [2 * m + 2, n, m, sub, col, head, deg, pool, work, v_init] (k := 9) (by simp) v_rec
  simp only [hρ₁₀_eq]
  have hc₁₀_eq : c₉ - (bipRecCost l32Cfg (d + 10) n m n : ℤ) -
      ((argsSize [.const 2, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8] : ℤ) + 2) =
      ((bipMainConst l32Cfg d * (x.es.length * Nat.log 2 x.n ^ 4 + 1) - 2 : ℕ) : ℤ) -
        (initRangeCost x.es.length : ℤ) - (bipRecCost l32Cfg (d + 10) x.n x.es.length x.n : ℤ) - 70 := by
    simp only [c₉, hc₈, argsSize, Expr.size, n, m, es]; ring
  exact bipMain_after_rec_triP hWrite x hm1 hn2 hw2 v_rec _ hc₁₀_eq

private theorem bipMain_pos_triP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {fInitRange fRec fWriteOut d : ℕ}
    (hInit : Meets w p fInitRange ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hRec : MeetsP w p fRec
      ((bipColorRecSpec l32Cfg w).withCost fun x _ => bipRecCost l32Cfg (d + 10) x.n x.sub.length x.B)
      (fun x _ => bipRecErr (d + 10) x.n x.sub.length x.B))
    (hWrite : Meets w p fWriteOut ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (x : SimpleGraphInput) (hbip : x.G.IsBipartite)
    (hspace : bipMainTotalSpace l32Cfg x.n x.es.length + 100 < 2 ^ w)
    (hwb : ∀ m' Δ', m' ≤ x.es.length → Δ' ≤ x.n → l32Cfg.wordBound x.n m' Δ' < 2 ^ w)
    (hm1 : 1 ≤ x.es.length) :
    let n := x.n
    let es := x.es
    let m := es.length
    let T : ℕ := bipMainConst l32Cfg d * (m * Nat.log 2 n ^ 4 + 1) - 2
    let H0 : Assn := (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
      Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2))
    TriP w p
      (fun ρ => ⌜ρ = argRegs [2 * m + 2, n, m]⌝ *
        $ ((T : ℤ) - 8 - (((Expr.bin .eq (.reg 2) (.const 0)).size : ℤ) + 1)) * H0)
      (Stmt.seq (Stmt.assign 3 (.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2)))
        (Stmt.seq (Stmt.assign 4 (.bin .add (.reg 3) (.reg 2)))
          (Stmt.seq (Stmt.assign 5 (.bin .add (.reg 4) (.reg 2)))
            (Stmt.seq (Stmt.assign 6 (.bin .add (.bin .add (.reg 5) (.reg 1)) (.const 1)))
              (Stmt.seq (Stmt.assign 7 (.bin .add (.reg 6) (.reg 1)))
                (Stmt.seq (Stmt.assign 8
                    (.bin .add (.bin .add (.bin .add (.reg 7) (.bin .mul (.const 50) (.reg 2)))
                      (.bin .mul (.const 25) (.reg 1))) (.const 45)))
                  (Stmt.seq (Stmt.call 9 fInitRange [.reg 3, .reg 2])
                    (Stmt.seq (Stmt.call 9 fRec
                        [.const 2, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8])
                      (Stmt.seq (Stmt.call 10 fWriteOut [.reg 4, .reg 2])
                        (Stmt.ret (.reg 10)))))))))))
      (fun o _ => ⨆ out : List ℕ, ⌜o.value = out.length ∧ BipValidColoring x out⌝ *
        Assn.list 0 out)
      ((((max x.n 2 : ℕ) : ENNReal) ^ d)⁻¹) := by
  intro n es m T H0
  have hw2 : 2 < 2 ^ w := by unfold bipMainTotalSpace at hspace; omega
  have hsp_lt : bipMainTotalSpace l32Cfg n m < 2 ^ w := by dsimp only [n, m, es]; omega
  set sub := 2 * m + 2
  set col := sub + m
  set head := col + m
  set deg := head + n + 1
  set pool := deg + n
  set work := pool + 50 * m + 25 * n + 45
  have hwork_lt : work + bipWorkSize l32Cfg n m < 2 ^ w := by
    have : work + bipWorkSize l32Cfg n m = bipMainTotalSpace l32Cfg n m := by
      dsimp only [work, pool, deg, head, col, sub]; unfold bipMainTotalSpace; omega
    omega
  set ρ₂ := argRegs [2 * m + 2, n, m]
  set c₂ : ℤ := (T : ℤ) - 8
  -- 6 pointer assignments
  refine triP_seq_assign_eq (r := 3) (v := sub)
    (EvalsTo.add (EvalsTo.mul (EvalsTo.const hw2)
        ((EvalsTo.reg 2).congr_val (show ρ₂ 2 = m from rfl)) (by omega))
      (EvalsTo.const hw2) (by omega))
    (update_argRegs_snoc [2 * m + 2, n, m] rfl sub) ?_
  refine triP_seq_assign_eq (r := 4) (v := col)
    (EvalsTo.add ((EvalsTo.reg 3).congr_val (show argRegs _ 3 = sub from rfl))
      ((EvalsTo.reg 2).congr_val (show argRegs _ 2 = m from rfl)) (by omega))
    (update_argRegs_snoc [2 * m + 2, n, m, sub] rfl col) ?_
  refine triP_seq_assign_eq (r := 5) (v := head)
    (EvalsTo.add ((EvalsTo.reg 4).congr_val (show argRegs _ 4 = col from rfl))
      ((EvalsTo.reg 2).congr_val (show argRegs _ 2 = m from rfl)) (by omega))
    (update_argRegs_snoc [2 * m + 2, n, m, sub, col] rfl head) ?_
  refine triP_seq_assign_eq (r := 6) (v := deg)
    (EvalsTo.add (EvalsTo.add ((EvalsTo.reg 5).congr_val (show argRegs _ 5 = head from rfl))
        ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = n from rfl)) (by omega))
      (EvalsTo.const (show 1 < 2 ^ w by omega)) (by omega))
    (update_argRegs_snoc [2 * m + 2, n, m, sub, col, head] rfl deg) ?_
  refine triP_seq_assign_eq (r := 7) (v := pool)
    (EvalsTo.add ((EvalsTo.reg 6).congr_val (show argRegs _ 6 = deg from rfl))
      ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = n from rfl)) (by omega))
    (update_argRegs_snoc [2 * m + 2, n, m, sub, col, head, deg] rfl pool) ?_
  refine triP_seq_assign_eq (r := 8) (v := work)
    (EvalsTo.add
      (EvalsTo.add
        (EvalsTo.add ((EvalsTo.reg 7).congr_val (show argRegs _ 7 = pool from rfl))
          (EvalsTo.mul (EvalsTo.const (show 50 < 2 ^ w by unfold bipMainTotalSpace at hspace; omega))
            ((EvalsTo.reg 2).congr_val (show argRegs _ 2 = m from rfl)) (by omega)) (by omega))
        (EvalsTo.mul (EvalsTo.const (show 25 < 2 ^ w by unfold bipMainTotalSpace at hspace; omega))
          ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = n from rfl)) (by omega)) (by omega))
      (EvalsTo.const (show 45 < 2 ^ w by unfold bipMainTotalSpace at hspace; omega)) (by omega))
    (update_argRegs_snoc [2 * m + 2, n, m, sub, col, head, deg, pool] rfl work) ?_
  have hc8 : c₂ - (((Expr.bin .eq (.reg 2) (.const 0)).size : ℤ) + 1) -
      (((Expr.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2)).size : ℤ) + 2) -
      (((Expr.bin .add (.reg 3) (.reg 2)).size : ℤ) + 2) -
      (((Expr.bin .add (.reg 4) (.reg 2)).size : ℤ) + 2) -
      (((Expr.bin .add (.bin .add (.reg 5) (.reg 1)) (.const 1)).size : ℤ) + 2) -
      (((Expr.bin .add (.reg 6) (.reg 1)).size : ℤ) + 2) -
      (((Expr.bin .add (.bin .add (.bin .add (.reg 7) (.bin .mul (.const 50) (.reg 2)))
          (.bin .mul (.const 25) (.reg 1))) (.const 45)).size : ℤ) + 2) =
      ((bipMainConst l32Cfg d * (x.es.length * Nat.log 2 x.n ^ 4 + 1) - 2 : ℕ) : ℤ) - 54 := by
    simp only [c₂, T, n, m, es, Expr.size]; ring
  exact bipMain_calls_triP hInit hRec hWrite x hbip hspace hwb hm1 _ hc8

theorem bipMainProg_meetsP_entry {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {f fInitRange fRec fWriteOut : ℕ}
    (hp : p.procs[f]? = some (bipMainProg fInitRange fRec fWriteOut))
    {d : ℕ}
    (hInit : Meets w p fInitRange ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hRec : MeetsP w p fRec
      ((bipColorRecSpec l32Cfg w).withCost fun x _ => bipRecCost l32Cfg (d + 10) x.n x.sub.length x.B)
      (fun x _ => bipRecErr (d + 10) x.n x.sub.length x.B))
    (hWrite : Meets w p fWriteOut ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12)) :
    MeetsP w p f
      (entrySpecFor w SimpleGraphInput.enc
        (fun x => x.G.IsBipartite ∧
          bipMainTotalSpace l32Cfg x.n x.es.length + 100 < 2 ^ w ∧
          ∀ m' Δ', m' ≤ x.es.length → Δ' ≤ x.n → l32Cfg.wordBound x.n m' Δ' < 2 ^ w)
        (fun x => bipMainConst l32Cfg d * (x.es.length * Nat.log 2 x.n ^ 4 + 1) - 2)
        BipValidColoring)
      (fun x _ => (((max x.n 2 : ℕ) : ENNReal) ^ d)⁻¹) := by
  refine ⟨bipMainProg fInitRange fRec fWriteOut, hp, fun x args => ?_⟩
  set n := x.n
  set es := x.es
  set m := es.length
  set T := bipMainConst l32Cfg d * (m * Nat.log 2 n ^ 4 + 1) - 2
  have hT_ge : 400 ≤ T := by
    have hK : 500 ≤ bipMainConst l32Cfg d := by unfold bipMainConst; omega
    have h1 : 1 ≤ m * Nat.log 2 n ^ 4 + 1 := by omega
    have hmul : 500 ≤ bipMainConst l32Cfg d * (m * Nat.log 2 n ^ 4 + 1) :=
      le_trans (by omega) (Nat.mul_le_mul hK h1)
    omega
  refine TriP.mono_pre
    (P := fun ρ =>
      ⌜args = [2 * m + 2] ∧ x.G.IsBipartite ∧
        bipMainTotalSpace l32Cfg n m + 100 < 2 ^ w ∧
        ∀ m' Δ', m' ≤ m → Δ' ≤ n → l32Cfg.wordBound n m' Δ' < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ (T : ℤ) *
        ((0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
          Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2)))))
    ?_ fun ρ => by
      simp only [entrySpecFor, SimpleGraphInput.enc, length_encodeGraph]
      have henc : Assn.list 0 (encodeGraph n es) =
          (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) := by
        dsimp only [m]; rw [encodeGraph_eq_cons_edgeCells]; simp [Assn.list, mul_assoc]
      rw [henc]
      dsimp only [n, es, m, T]
      sep_entail
  refine TriP.pure_pre fun ⟨hargs, hbip, hspace, hwb⟩ => ?_
  subst hargs
  have hw2 : 2 < 2 ^ w := by unfold bipMainTotalSpace at hspace; omega
  set H0 : Assn := (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
    Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2))
  -- 1. `n := mem[0]; m := mem[1]`
  refine triP_seq_assign_eq (r := 1) (v := n)
    (EvalsTo.load (EvalsTo.const (show 0 < 2 ^ w by omega))
      (le_pt_top (B := (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) *
        Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2))) (by simp only [H0]; sep_entail)))
    (update_argRegs_snoc [2 * m + 2] rfl n) ?_
  refine triP_seq_assign_eq (r := 2) (v := m)
    (EvalsTo.load (EvalsTo.const (show 1 < 2 ^ w by omega))
      (le_pt_top (B := (0 ↦ n) * Assn.list 2 (edgeCells (toNatEdges es)) *
        Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2))) (by simp only [H0]; sep_entail)))
    (update_argRegs_snoc [2 * m + 2, n] rfl m) ?_
  set ρ₂ := argRegs [2 * m + 2, n, m]
  set c₂ : ℤ := (T : ℤ) - 8
  -- 2. `if m == 0 { return 0 } else { ... }`
  refine TriP.mono_pre (P := fun ρ => ⌜ρ = ρ₂⌝ * $ c₂ * H0) ?_ fun ρ => by
    have hc2 : (T : ℤ) - (((Expr.const 0).load.size : ℤ) + 2) -
        (((Expr.const 1).load.size : ℤ) + 2) = c₂ := by simp only [Expr.size, c₂]; push_cast; ring
    rw [hc2]; exact le_rfl
  refine TriP.cond (v := if m = 0 then 1 else 0)
    (EvalsTo.eq ((EvalsTo.reg 2).congr_val (show ρ₂ 2 = m from rfl))
      (EvalsTo.const (show 0 < 2 ^ w by omega)) (by omega))
    (fun hm0 => ?_) (fun hmnz => ?_)
  · -- `m = 0`: return `0`
    have hm_eq0 : m = 0 := by split_ifs at hm0 with h; exact h; omega
    refine (triP_ret_const (v := 0) (by omega) ?_).mono_bound (by simp)
    simp only [entrySpecFor, Outcome.value, Assn.iSup_mul]
    refine Assn.le_iSup_of ([] : List ℕ) ?_
    have hvalid0 : BipValidColoring x [] := bipValidColoring_nil hm_eq0
    have hH0_nd : H0.NoDebt := by
      show H0 ≤ Assn.gc
      have h1 : (0 ↦ n).NoDebt := Assn.noDebt_pointsTo _ _
      have h2 : (1 ↦ m).NoDebt := Assn.noDebt_pointsTo _ _
      have h3 : (Assn.list 2 (edgeCells (toNatEdges es))).NoDebt := Assn.noDebt_list _ _
      have h4 : (Assn.free (2 * m + 2) (2 ^ w - (2 * m + 2))).NoDebt := Assn.noDebt_list _ _
      exact noDebt_mul_main (noDebt_mul_main (noDebt_mul_main h1 h2) h3) h4
    have hcr : 0 ≤ c₂ - (((Expr.bin .eq (.reg 2) (.const 0)).size : ℤ) + 1) - 2 := by
      simp only [c₂, Expr.size]; omega
    intro h0 c0 hx
    have h1 : ($ (c₂ - (((Expr.bin .eq (.reg 2) (.const 0)).size : ℤ) + 1) - 2) * H0) ≤
        Assn.gc := by
      rw [← Assn.gc_mul_gc]
      exact Assn.mul_le_mul_of_le (Assn.credits_le_gc hcr) hH0_nd
    have hgc := h1 h0 c0 hx
    have hemp : (⌜0 = ([] : List ℕ).length ∧ BipValidColoring x []⌝ * Assn.list 0 []) = 1 := by
      simp [Assn.list, hvalid0]
    rw [hemp, one_mul]
    exact hgc
  · -- `1 ≤ m`: delegate to `bipMain_pos_triP`
    have hm1 : 1 ≤ m := by split_ifs at hmnz with h; omega
    exact bipMain_pos_triP hInit hRec hWrite x hbip hspace hwb hm1

/-! ### 4. Wiring `Theorem31Callees` and proving Theorem 3.1 -/

private theorem bipTop_det_meets (cal : Theorem31Callees) (w : ℕ) (hw1 : 1 < 2 ^ w) :
    Meets w cal.P (cal.idx "fill") ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10) ∧
    Meets w cal.P (cal.idx "initRange") ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length) ∧
    Meets w cal.P (cal.idx "writeOutput") ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12) ∧
    Meets w cal.P (cal.idx "subMaxDeg") ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length) ∧
    Meets w cal.P (cal.idx "eulerPrepPart") ((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length) ∧
    Meets w cal.P (cal.idx "bipBaseCase") ((bipBaseCaseSpec w).withCost fun x _ => bipBaseCaseCost x.1.length) ∧
    Meets w cal.P (cal.idx "bipCompactU") ((bipCompactUSpec w).withCost fun x _ => bipCompactUCost x.2.2.2.length) ∧
    Meets w cal.P (cal.idx "bipPrepBase") ((bipPrepBaseSpec w).withCost fun x _ => bipPrepBaseCost x.2.2.1.length x.2.2.2.2.2.1) ∧
    Meets w cal.P (cal.idx "bipTeardown") ((bipTeardownSpec w).withCost fun x _ => bipTeardownCost x.2.1.length x.2.2.2.1) := by
  have hfill : Meets w cal.P (cal.idx "fill")
      ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10) :=
    (fill_meetsPriv (w := w) (cal.harr.get (show ("fill", fun _ => fill) ∈ arrayMod.procs by
      unfold arrayMod; simp))).meets
  have hinit : Meets w cal.P (cal.idx "initRange")
      ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length) :=
    (initRangeProg_meetsPriv (w := w) (cal.hinit.get (List.mem_cons_self ..))).meets
  have hwrite : Meets w cal.P (cal.idx "writeOutput")
      ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12) :=
    writeOutput_meets (w := w) (cal.hwrite.get (List.mem_cons_self ..))
  have hdeg : Meets w cal.P (cal.idx "subMaxDeg")
      ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length) :=
    (subMaxDegProg_meetsPriv (w := w) (cal.hsec10.get
      (show ("subMaxDeg", fun _ => subMaxDegProg) ∈ sec10BaseMod.procs by
        unfold sec10BaseMod; simp))).meets
  have heulPart := (graphMod_meetsPriv (w := w) cal.hgraph cal.harr).2.2.2.2.2
  have hprepPart : Meets w cal.P (cal.idx "eulerPrepPart")
      ((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length) :=
    (eulerPrepPartProg_meetsPriv (w := w)
      (cal.hsec10.get (show ("eulerPrepPart", fun idx => eulerPrepPartProg (idx "eulerPartition")) ∈
        sec10BaseMod.procs by unfold sec10BaseMod; simp)) heulPart).meets
  obtain ⟨hInitHdr, hGetCol, hColor, _, hBaseInit, hBaseClr⟩ :=
    bipBaseOps_placed_meets (w := w) hw1 cal.hbip cal.hvsets cal.hidx cal.hcc
  have hbaseCase := bipBaseCaseProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 11) rfl))
  have hshift := bipShiftSub2Prog_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 12) rfl))
  have hcount := bipCountColorsProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 13) rfl))
  have hscan := bipFindTwoLeastScan_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 15) rfl))
  have hfind2 := bipFindTwoLeastProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 14) rfl)) hscan
  have hextract := bipExtractEndsProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 16) rfl))
  have hcompU := bipCompactUProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 17) rfl)) hGetCol
  have hwb := bipWriteBackProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 18) rfl)) hGetCol
  have hinitStruct := bipInitBaseStructProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 9) rfl)) hInitHdr hBaseInit
  have hpop := bipPopulateBaseProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 10) rfl)) hColor
  have htwoLeast := bipPrepTwoLeastProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 8) rfl)) hshift hcount hfind2
  have hprepBase := bipPrepBaseProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 6) rfl)) htwoLeast hextract hinitStruct hpop
  have htd := bipTeardownProg_meets (w := w)
    (cal.htop.get (List.mem_of_getElem? (i := 7) rfl)) hwb hBaseClr hfill
  exact ⟨hfill, hinit, hwrite, hdeg, hprepPart, hbaseCase, hcompU, hprepBase, htd⟩

private theorem bipTop_main_meetsP (cal : Theorem31Callees) (w d : ℕ) (hw1 : 1 < 2 ^ w) :
    MeetsP w cal.P 0
      (entrySpecFor w SimpleGraphInput.enc
        (fun x => x.G.IsBipartite ∧
          bipMainTotalSpace cal.l32Cfg x.n x.es.length + 100 < 2 ^ w ∧
          ∀ m' Δ', m' ≤ x.es.length → Δ' ≤ x.n → cal.l32Cfg.wordBound x.n m' Δ' < 2 ^ w)
        (fun x => bipMainConst cal.l32Cfg d * (x.es.length * Nat.log 2 x.n ^ 4 + 1) - 2)
        BipValidColoring)
      (fun x _ => (((max x.n 2 : ℕ) : ENNReal) ^ d)⁻¹) := by
  obtain ⟨hfill, hinit, hwrite, hdeg, hprepPart, hbaseCase, hcompU, hprepBase, htd⟩ :=
    bipTop_det_meets cal w hw1
  have hextMatch := bipExtendMatchingProg_meetsP (w := w) (d' := d + 10)
    (cal.htop.get (List.mem_of_getElem? (i := 5) rfl)) (cal.hL32 w) hcompU (by omega)
  have hextCore := bipExtendBothCoreProg_meetsP (w := w) (d' := d + 10)
    (cal.htop.get (List.mem_of_getElem? (i := 4) rfl)) (by omega) hextMatch hcompU
  have hextBoth := bipExtendBothProg_meetsP (w := w) (d' := d + 10)
    (cal.htop.get (List.mem_of_getElem? (i := 3) rfl)) (by omega) hextCore
  have hcomb := bipCombineProg_meetsP (w := w) (d' := d + 10)
    (cal.htop.get (List.mem_of_getElem? (i := 2) rfl)) (by omega) hprepBase hextBoth htd hfill
  have hrec := bipColorRecProg_meetsP (w := w) (d' := d + 10)
    (cal.htop.get (List.mem_of_getElem? (i := 1) rfl)) (by omega) hdeg hbaseCase hprepPart hcomb
  have hmain_p : cal.P.procs[0]? = some (bipMainProg (cal.idx "initRange")
      (cal.idx "bipColorRec") (cal.idx "writeOutput")) := by
    rw [← cal.hmain0]
    exact cal.htop.get (List.mem_of_getElem? (i := 0) rfl)
  exact bipMainProg_meetsP_entry (w := w) (d := d) hmain_p hinit hrec hwrite

/-- **Theorem 3.1** (`BipartiteEdgeColoringStatement` in `Vizing/Statement/Main.lean`),
conditional on a verified Lemma 3.2 callee (`Theorem31Callees`), at word size
`wordSize (bipWordSizeC cal.l32Cfg)` with exponent `k = 4`. -/
theorem theorem_3_1_of_lemma32 (cal : Theorem31Callees) : BipartiteEdgeColoringStatement := by
  refine ⟨bipWordSizeC cal.l32Cfg, cal.P, 4, fun d => ⟨bipMainConst cal.l32Cfg d, ?_⟩⟩
  intro n G _ es hbip hes
  obtain ⟨hspace, hwb_all⟩ := bipMainTotalSpace_lt_two_pow_wordSize cal.l32Cfg le_rfl n es
  have hw1 : 1 < 2 ^ wordSize (bipWordSizeC cal.l32Cfg) (encodeGraph n es) :=
    lt_of_le_of_lt (by unfold bipMainTotalSpace; omega) hspace
  have hmain := bipTop_main_meetsP cal (wordSize (bipWordSizeC cal.l32Cfg) (encodeGraph n es)) d hw1
  let x : SimpleGraphInput := ⟨n, G, inferInstance, es, hes⟩
  obtain ⟨hlen_w, hwords_w⟩ := encodeGraph_words_lt_two_pow_wordSize cal.l32Cfg le_rfl n es
  have hcoins := one_sub_le_coins_of_meetsP_entryFor hmain (x := x) ⟨hbip, hspace, hwb_all⟩ hlen_w hwords_w
  refine le_trans hcoins (measure_mono ?_)
  rintro ω ⟨out, cost, hrun, hgood, hcost⟩
  have hcard : G.edgeFinset.card = es.length := (es_length_eq_card hes).symm
  refine ⟨out, cost, hrun, hgood, ?_⟩
  have hT_ge2 : 2 ≤ bipMainConst cal.l32Cfg d * (es.length * Nat.log 2 n ^ 4 + 1) := by
    have hK : 2 ≤ bipMainConst cal.l32Cfg d :=
      le_trans (by decide) (Nat.le_add_left 500 _)
    have h1 : 1 ≤ es.length * Nat.log 2 n ^ 4 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact le_trans (by decide) (Nat.mul_le_mul hK h1)
  rw [hcard]
  exact le_trans hcost (le_of_eq (Nat.sub_add_cancel hT_ge2))

end Sec3Top

end Vizing
