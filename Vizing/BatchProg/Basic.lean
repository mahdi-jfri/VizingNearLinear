module

public import Vizing.DS9.ColoringInit
public import Vizing.Sec10Prog.SubgraphColor
public import WordRAM.Std.Adjacency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared mathematical bridge and linear-space layout for batch Vizing extension

Connects flat edge-list / color-list inputs `(n, es, col)` (`Vizing/Sec10Prog/SubgraphColor.lean`)
to `Vizing/DS9/`'s `EdgeGraph ℕ ℕ` and `ColoringDS` representation for both simple graphs
(`κ = Δ + 1`, Lemma 4.2) and loopless multigraphs (`κ = Δ + μ`, Lemma A.3 and Vizing chains in
multigraphs, `vizing-for-multi.tex:41-50`):

* `BatchDictCleanInv`: static shared-dictionary invariant (open at handle `dictH` with
  capacity `K` and no live caller keys of tags `0`, `1`, `2`), plus its preservation lemma
  `BatchDictCleanInv.of_preservesNonPhi_and_clear`.
* `batchGraph`, `batchCol`, `batchUList`, `batchVList`, `writeBackList`: exact bijection between
  `EdgeGraph.ofEdgeList es hloop` (`EdgeGraph (Fin n) (Fin m)`) and `batchGraph es hloop`
  (`EdgeGraph ℕ ℕ` on `Finset.range m`), preserving simplicity, degrees, edge multiplicities,
  partial colorings, uncolored edge counts, and full colorings.
* Contiguous linear-space scratch splits (`batchSetupScratchWords`, `simpleBatchEdgeScratch`,
  `multiBatchEdgeScratch`, `free_split_batchSetup`, `free_split_simpleBatch`,
  `free_split_multiBatch`, `free_split_vScr2`, `free_split_vScr3`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Finset

namespace Vizing.BatchProg

/-! ### Static shared-dictionary invariant -/

/-- Static shared-dictionary invariant:
the single dictionary for the run is open with handle `dictH` (`ds (3, 0) = some dictH`) and
capacity `K` (`ds (3, 1) = some K`), and holds no live caller keys (`k1 % 4 < 3`). -/
def BatchDictCleanInv (dictH K : ℕ) (ds : DictState) : Prop :=
  ds (3, 0) = some dictH ∧
  ds (3, 1) = some K ∧
  (∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none) ∧
  ds keyDictColors = none ∧
  ds keyDictKeys = none

theorem BatchDictCleanInv.open_eq {dictH K : ℕ} {ds : DictState} (h : BatchDictCleanInv dictH K ds) :
    ds (3, 0) = some dictH := h.1

theorem BatchDictCleanInv.cap_eq {dictH K : ℕ} {ds : DictState} (h : BatchDictCleanInv dictH K ds) :
    ds (3, 1) = some K := h.2.1

theorem BatchDictCleanInv.caller_empty {dictH K : ℕ} {ds : DictState}
    (h : BatchDictCleanInv dictH K ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none := h.2.2.1

theorem BatchDictCleanInv.colors_none {dictH K : ℕ} {ds : DictState}
    (h : BatchDictCleanInv dictH K ds) :
    ds keyDictColors = none := h.2.2.2.1

theorem BatchDictCleanInv.keys_none {dictH K : ℕ} {ds : DictState}
    (h : BatchDictCleanInv dictH K ds) :
    ds keyDictKeys = none := h.2.2.2.2

theorem BatchDictCleanInv.of_preservesNonPhi_and_clear {dictH K : ℕ} {ds₀ ds₁ : DictState}
    (hclean : BatchDictCleanInv dictH K ds₀)
    (hpres : DictPreservesNonPhi ds₀ ds₁)
    (hclr : ∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds₁ k = none) :
    BatchDictCleanInv dictH K ds₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpres (3, 0) (by decide)]; exact hclean.open_eq
  · rw [hpres (3, 1) (by decide)]; exact hclean.cap_eq
  · intro k hk
    by_cases h0 : k.1 % 4 = 0
    · exact hclr k h0
    · rw [hpres k h0]; exact hclean.caller_empty k hk
  · exact hpres.eq_dictColors.trans hclean.colors_none
  · exact hpres.eq_dictKeys.trans hclean.keys_none

/-! ### Full-graph input bundle and `EdgeGraph ℕ ℕ` bridge -/

/-- Logical input bundle for a batch Vizing extension call on a loopless graph `(n, es)` with
partial edge-color list `col` (`0` = uncolored, `1..κ` = colored). -/
structure BatchInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  col : List ℕ

/-- `EdgeGraph ℕ ℕ` representation of the edge list `es` with edge IDs `0 .. es.length - 1`. -/
def batchGraph {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) : EdgeGraph ℕ ℕ where
  edges := Finset.range es.length
  ends i :=
    if h : i < es.length then
      s((es[i]'h).1.val, (es[i]'h).2.val)
    else s(0, 1)
  loopless i hi := by
    have hlt : i < es.length := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, Sym2.mk_isDiag_iff]
    have hne := hloop _ (List.getElem_mem hlt)
    intro heq
    exact hne (Fin.ext heq)

/-- Partial coloring `ℕ → Option ℕ` on `0 .. m - 1` extracted from `col : List ℕ`. -/
def batchCol (m : ℕ) (col : List ℕ) (i : ℕ) : Option ℕ :=
  if h : i < m then colOfList m col ⟨i, h⟩ else none

/-- First-endpoint list of length `es.length` matching `edgeCells (toNatEdges es)`. -/
def batchUList {n : ℕ} (es : List (Fin n × Fin n)) : List ℕ :=
  es.map fun p => p.1.val

/-- Second-endpoint list of length `es.length` matching `edgeCells (toNatEdges es)`. -/
def batchVList {n : ℕ} (es : List (Fin n × Fin n)) : List ℕ :=
  es.map fun p => p.2.val

/-- Flat color list of length `m` written back from `χ : ℕ → Option ℕ`. -/
def writeBackList (m : ℕ) (χ : ℕ → Option ℕ) : List ℕ :=
  List.ofFn fun i : Fin m => (χ i.val).getD 0

@[simp, sep_len] theorem batchUList_length {n : ℕ} (es : List (Fin n × Fin n)) :
    (batchUList es).length = es.length := List.length_map _

@[simp, sep_len] theorem batchVList_length {n : ℕ} (es : List (Fin n × Fin n)) :
    (batchVList es).length = es.length := List.length_map _

@[simp, sep_len] theorem writeBackList_length (m : ℕ) (χ : ℕ → Option ℕ) :
    (writeBackList m χ).length = m := List.length_ofFn

@[simp] theorem writeBackList_getElem {m : ℕ} {χ : ℕ → Option ℕ} {i : ℕ} (hi : i < m) :
    (writeBackList m χ)[i]'(by simp [hi]) = (χ i).getD 0 := by
  simp [writeBackList]

theorem batchGraph_edges {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    (batchGraph es hloop).edges = Finset.range es.length := rfl

theorem batchGraph_ends {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {i : ℕ} (hi : i < es.length) :
    (batchGraph es hloop).ends i = s((es[i]'hi).1.val, (es[i]'hi).2.val) := by
  simp [batchGraph, hi]

theorem edgeCells_toNatEdges_getD {n : ℕ} (es : List (Fin n × Fin n)) :
    ∀ {i : ℕ} (hi : i < es.length),
      (edgeCells (toNatEdges es)).getD (2 * i) 0 = (es[i]'hi).1.val ∧
      (edgeCells (toNatEdges es)).getD (2 * i + 1) 0 = (es[i]'hi).2.val := by
  induction es with
  | nil => intro i hi; simp at hi
  | cons hd tl ih =>
    intro i hi
    cases i with
    | zero => simp [toNatEdges, edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      have hrew : edgeCells (toNatEdges (hd :: tl)) =
          hd.1.val :: hd.2.val :: edgeCells (toNatEdges tl) := rfl
      rw [hrew]
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      have h21 : 2 * k + 2 + 1 = (2 * k + 1) + 2 := by omega
      rw [h2, h21]
      simpa [List.getD_cons_succ] using ih hk

theorem edgeCells_toNatEdges_length {n : ℕ} (es : List (Fin n × Fin n)) :
    (edgeCells (toNatEdges es)).length = 2 * es.length := by
  rw [length_edgeCells]; simp [toNatEdges]; omega

theorem batchUList_getElem {n : ℕ} (es : List (Fin n × Fin n)) {i : ℕ} (hi : i < es.length) :
    (batchUList es)[i]'(by simp [hi]) = (es[i]'hi).1.val := by
  simp [batchUList]

theorem batchVList_getElem {n : ℕ} (es : List (Fin n × Fin n)) {i : ℕ} (hi : i < es.length) :
    (batchVList es)[i]'(by simp [hi]) = (es[i]'hi).2.val := by
  simp [batchVList]

theorem batchUList_getD {n : ℕ} (es : List (Fin n × Fin n)) {i : ℕ} (hi : i < es.length) :
    (batchUList es).getD i 0 = (es[i]'hi).1.val := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), batchUList_getElem]

theorem batchVList_getD {n : ℕ} (es : List (Fin n × Fin n)) {i : ℕ} (hi : i < es.length) :
    (batchVList es).getD i 0 = (es[i]'hi).2.val := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), batchVList_getElem]

theorem batchCol_getD {m : ℕ} {col : List ℕ} {i : ℕ} (hi : i < m) :
    (batchCol m col i).getD 0 = col.getD i 0 := by
  simp only [batchCol, hi, ↓reduceDIte, colOfList]
  split_ifs with h0
  · exact h0.symm
  · rfl

/-! ### Graph property transfers between `EdgeGraph.ofEdgeList` and `batchGraph` -/

theorem batchGraph_isSimple {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (hsimp : (EdgeGraph.ofEdgeList es hloop).IsSimple) :
    (batchGraph es hloop).IsSimple := by
  intro i₁ hi₁ i₂ hi₂ hends
  have h1 : i₁ < es.length := Finset.mem_range.mp hi₁
  have h2 : i₂ < es.length := Finset.mem_range.mp hi₂
  rw [batchGraph_ends es hloop h1, batchGraph_ends es hloop h2] at hends
  have heq : (EdgeGraph.ofEdgeList es hloop).ends ⟨i₁, h1⟩ =
      (EdgeGraph.ofEdgeList es hloop).ends ⟨i₂, h2⟩ := by
    simp only [EdgeGraph.ofEdgeList, List.get_eq_getElem]
    rw [Sym2.eq_iff] at hends ⊢
    rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
  have hfin := hsimp ⟨i₁, h1⟩ (Finset.mem_univ _) ⟨i₂, h2⟩ (Finset.mem_univ _) heq
  exact congrArg Fin.val hfin

theorem batchGraph_deg_eq {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {u : ℕ} (hu : u < n) :
    (batchGraph es hloop).deg u = (EdgeGraph.ofEdgeList es hloop).deg ⟨u, hu⟩ := by
  unfold EdgeGraph.deg EdgeGraph.incident
  refine Finset.card_bij (fun e he => (⟨e, Finset.mem_range.mp (Finset.mem_filter.mp he).1⟩ : Fin es.length))
    ?_ ?_ ?_
  · intro e he
    obtain ⟨heE, hu_mem⟩ := Finset.mem_filter.mp he
    have hlt : e < es.length := Finset.mem_range.mp heE
    rw [batchGraph_ends es hloop hlt, Sym2.mem_iff] at hu_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, EdgeGraph.ofEdgeList,
      List.get_eq_getElem, Sym2.mem_iff]
    rcases hu_mem with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · intro e₁ _ e₂ _ h
    exact congrArg Fin.val h
  · intro e he
    obtain ⟨_, hu_mem⟩ := Finset.mem_filter.mp he
    simp only [EdgeGraph.ofEdgeList, List.get_eq_getElem, Sym2.mem_iff] at hu_mem
    refine ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, ?_⟩, rfl⟩
    rw [batchGraph_ends es hloop e.isLt, Sym2.mem_iff]
    rcases hu_mem with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)

theorem batchGraph_deg_eq_zero_of_ge {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {u : ℕ} (hu : n ≤ u) :
    (batchGraph es hloop).deg u = 0 := by
  unfold EdgeGraph.deg EdgeGraph.incident
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmem
  have hlt : e < es.length := Finset.mem_range.mp he
  rw [batchGraph_ends es hloop hlt, Sym2.mem_iff] at hmem
  rcases hmem with h | h
  · have := (es[e]'hlt).1.isLt; omega
  · have := (es[e]'hlt).2.isLt; omega

theorem batchGraph_deg_le_maxDeg {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (u : ℕ) :
    (batchGraph es hloop).deg u ≤ (EdgeGraph.ofEdgeList es hloop).maxDeg := by
  by_cases hu : u < n
  · rw [batchGraph_deg_eq hu]
    exact (EdgeGraph.ofEdgeList es hloop).deg_le_maxDeg ⟨u, hu⟩
  · rw [batchGraph_deg_eq_zero_of_ge (by omega)]
    exact Nat.zero_le _

theorem batchGraph_mult_eq {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {u v : ℕ} (hu : u < n) (hv : v < n) :
    (batchGraph es hloop).mult u v = (EdgeGraph.ofEdgeList es hloop).mult ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold EdgeGraph.mult
  refine Finset.card_bij (fun e he => (⟨e, Finset.mem_range.mp (Finset.mem_filter.mp he).1⟩ : Fin es.length))
    ?_ ?_ ?_
  · intro e he
    obtain ⟨heE, hend⟩ := Finset.mem_filter.mp he
    have hlt : e < es.length := Finset.mem_range.mp heE
    rw [batchGraph_ends es hloop hlt, Sym2.eq_iff] at hend
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, EdgeGraph.ofEdgeList,
      List.get_eq_getElem, Sym2.eq_iff]
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  · intro e₁ _ e₂ _ h
    exact congrArg Fin.val h
  · intro e he
    obtain ⟨_, hend⟩ := Finset.mem_filter.mp he
    simp only [EdgeGraph.ofEdgeList, List.get_eq_getElem, Sym2.eq_iff] at hend
    refine ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, ?_⟩, rfl⟩
    rw [batchGraph_ends es hloop e.isLt, Sym2.eq_iff]
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

theorem batchGraph_mult_le_maxMult {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (u v : ℕ) :
    (batchGraph es hloop).mult u v ≤ (EdgeGraph.ofEdgeList es hloop).maxMult := by
  by_cases huv : u < n ∧ v < n
  · rw [batchGraph_mult_eq huv.1 huv.2]
    exact (EdgeGraph.ofEdgeList es hloop).mult_le_maxMult ⟨u, huv.1⟩ ⟨v, huv.2⟩
  · have h0 : (batchGraph es hloop).mult u v = 0 := by
      unfold EdgeGraph.mult
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hend
      have hlt : e < es.length := Finset.mem_range.mp he
      rw [batchGraph_ends es hloop hlt, Sym2.eq_iff] at hend
      have h1 := (es[e]'hlt).1.isLt
      have h2 := (es[e]'hlt).2.isLt
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [h0]; exact Nat.zero_le _

theorem maxDeg_ofEdgeList_le_length {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    (EdgeGraph.ofEdgeList es hloop).maxDeg ≤ es.length := by
  rw [EdgeGraph.maxDeg, Finset.sup_le_iff]
  intro v _
  calc (EdgeGraph.ofEdgeList es hloop).deg v
      = ((EdgeGraph.ofEdgeList es hloop).incident v).card := rfl
    _ ≤ (Finset.univ : Finset (Fin es.length)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = es.length := by simp

theorem maxMult_ofEdgeList_le_maxDeg {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    (EdgeGraph.ofEdgeList es hloop).maxMult ≤ (EdgeGraph.ofEdgeList es hloop).maxDeg := by
  rw [EdgeGraph.maxMult, Finset.sup_le_iff]
  intro e _
  set G := EdgeGraph.ofEdgeList es hloop
  have hsub : G.edges.filter (fun e' => G.ends e' = s((es.get e).1, (es.get e).2)) ⊆
      G.incident (es.get e).1 := by
    intro e' he'
    obtain ⟨he'E, hend⟩ := Finset.mem_filter.mp he'
    exact EdgeGraph.mem_incident.mpr ⟨he'E, hend ▸ Sym2.mem_mk_left _ _⟩
  exact le_trans (Finset.card_le_card hsub) (G.deg_le_maxDeg (es.get e).1)

theorem one_le_maxDeg_of_pos {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (hm : 0 < es.length) :
    1 ≤ (EdgeGraph.ofEdgeList es hloop).maxDeg := by
  let e0 : Fin es.length := ⟨0, hm⟩
  let u0 : Fin n := (es.get e0).1
  have hinc : e0 ∈ (EdgeGraph.ofEdgeList es hloop).incident u0 :=
    EdgeGraph.mem_incident.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
  exact le_trans (Finset.card_pos.mpr ⟨e0, hinc⟩) ((EdgeGraph.ofEdgeList es hloop).deg_le_maxDeg u0)

theorem one_le_maxMult_of_pos {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (hm : 0 < es.length) :
    1 ≤ (EdgeGraph.ofEdgeList es hloop).maxMult := by
  let e0 : Fin es.length := ⟨0, hm⟩
  let u0 : Fin n := (es.get e0).1
  let v0 : Fin n := (es.get e0).2
  have hmem : e0 ∈ (EdgeGraph.ofEdgeList es hloop).edges.filter
      (fun e' => (EdgeGraph.ofEdgeList es hloop).ends e' = s(u0, v0)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact le_trans (Finset.card_pos.mpr ⟨e0, hmem⟩) ((EdgeGraph.ofEdgeList es hloop).mult_le_maxMult u0 v0)

theorem two_le_n_of_pos {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (hm : 0 < es.length) : 2 ≤ n := by
  have hne := hloop (es[0]'hm) (List.getElem_mem hm)
  have h1 := (es[0]'hm).1.isLt
  have h2 := (es[0]'hm).2.isLt
  have hval : (es[0]'hm).1.val ≠ (es[0]'hm).2.val := fun h => hne (Fin.ext h)
  omega

/-! ### Coloring transfers between `EdgeGraph.ofEdgeList` and `batchGraph` -/

theorem batchGraph_isPartialColoring_of_fin {n κ : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {col : List ℕ}
    (hpart : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ (colOfList es.length col)) :
    (batchGraph es hloop).IsPartialColoring κ (batchCol es.length col) := by
  constructor
  · intro e he c hc
    have hlt : e < es.length := Finset.mem_range.mp he
    simp only [batchCol, hlt, ↓reduceDIte] at hc
    exact hpart.color_bounds (Finset.mem_univ ⟨e, hlt⟩) hc
  · intro e₁ he₁ e₂ he₂ hne hshare c hc₁ hc₂
    have h1 : e₁ < es.length := Finset.mem_range.mp he₁
    have h2 : e₂ < es.length := Finset.mem_range.mp he₂
    simp only [batchCol, h1, h2, ↓reduceDIte] at hc₁ hc₂
    obtain ⟨x, hx₁, hx₂⟩ := hshare
    rw [batchGraph_ends es hloop h1, Sym2.mem_iff] at hx₁
    rw [batchGraph_ends es hloop h2, Sym2.mem_iff] at hx₂
    have hxn : x < n := by
      rcases hx₁ with rfl | rfl
      · exact (es[e₁]'h1).1.isLt
      · exact (es[e₁]'h1).2.isLt
    have hshareF : ∃ v : Fin n,
        v ∈ (EdgeGraph.ofEdgeList es hloop).ends ⟨e₁, h1⟩ ∧
        v ∈ (EdgeGraph.ofEdgeList es hloop).ends ⟨e₂, h2⟩ := by
      refine ⟨⟨x, hxn⟩, ?_, ?_⟩
      · simp only [EdgeGraph.ofEdgeList, List.get_eq_getElem, Sym2.mem_iff]
        rcases hx₁ with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · simp only [EdgeGraph.ofEdgeList, List.get_eq_getElem, Sym2.mem_iff]
        rcases hx₂ with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
    exact hpart.2 ⟨e₁, h1⟩ (Finset.mem_univ _) ⟨e₂, h2⟩ (Finset.mem_univ _)
      (fun h => hne (congrArg Fin.val h)) hshareF c hc₁ hc₂

theorem batchGraph_uncolored_card {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {col : List ℕ} :
    ((batchGraph es hloop).uncolored (batchCol es.length col)).card =
      ((EdgeGraph.ofEdgeList es hloop).uncolored (colOfList es.length col)).card := by
  unfold EdgeGraph.uncolored
  refine Finset.card_bij (fun e he => (⟨e, Finset.mem_range.mp (Finset.mem_filter.mp he).1⟩ : Fin es.length))
    ?_ ?_ ?_
  · intro e he
    obtain ⟨heE, hnone⟩ := Finset.mem_filter.mp he
    have hlt : e < es.length := Finset.mem_range.mp heE
    simp only [batchCol, hlt, ↓reduceDIte] at hnone
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
  · intro e₁ _ e₂ _ h
    exact congrArg Fin.val h
  · intro e he
    obtain ⟨_, hnone⟩ := Finset.mem_filter.mp he
    refine ⟨e.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.isLt, ?_⟩, rfl⟩
    simp only [batchCol, e.isLt, ↓reduceDIte]
    exact hnone

theorem colOfList_writeBackList {n κ : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {χ : ℕ → Option ℕ} (hpart : (batchGraph es hloop).IsPartialColoring κ χ) (e : Fin es.length) :
    colOfList es.length (writeBackList es.length χ) e = χ e.val := by
  have hget : (writeBackList es.length χ).getD e.val 0 = (χ e.val).getD 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), writeBackList_getElem e.isLt]
  unfold colOfList
  rw [hget]
  cases hc : χ e.val with
  | none => simp
  | some c =>
    have hcpos : 1 ≤ c := (hpart.color_bounds (Finset.mem_range.mpr e.isLt) hc).1
    simp [show c ≠ 0 by omega]

theorem isFullColoring_of_batchGraph {n κ : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {χ : ℕ → Option ℕ} (hfull : (batchGraph es hloop).IsFullColoring κ χ) :
    (EdgeGraph.ofEdgeList es hloop).IsFullColoring κ
      (colOfList es.length (writeBackList es.length χ)) := by
  have hpart := hfull.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e _ c hc
    rw [colOfList_writeBackList hpart e] at hc
    exact hpart.color_bounds (Finset.mem_range.mpr e.isLt) hc
  · intro e₁ _ e₂ _ hne hshare c hc₁ hc₂
    rw [colOfList_writeBackList hpart e₁] at hc₁
    rw [colOfList_writeBackList hpart e₂] at hc₂
    obtain ⟨v, hv₁, hv₂⟩ := hshare
    simp only [EdgeGraph.ofEdgeList, List.get_eq_getElem, Sym2.mem_iff] at hv₁ hv₂
    have hshareN : ∃ x : ℕ,
        x ∈ (batchGraph es hloop).ends e₁.val ∧ x ∈ (batchGraph es hloop).ends e₂.val := by
      refine ⟨v.val, ?_, ?_⟩
      · rw [batchGraph_ends es hloop e₁.isLt, Sym2.mem_iff]
        rcases hv₁ with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
      · rw [batchGraph_ends es hloop e₂.isLt, Sym2.mem_iff]
        rcases hv₂ with h | h
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (congrArg Fin.val h)
    exact hpart.2 e₁.val (Finset.mem_range.mpr e₁.isLt) e₂.val (Finset.mem_range.mpr e₂.isLt)
      (fun h => hne (Fin.ext h)) hshareN c hc₁ hc₂
  · intro e _
    rw [colOfList_writeBackList hpart e]
    exact hfull.2 e.val (Finset.mem_range.mpr e.isLt)

theorem isFullColoring_of_empty {n κ : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {col : List ℕ} (hm0 : es.length = 0) :
    (EdgeGraph.ofEdgeList es hloop).IsFullColoring κ (colOfList es.length col) := by
  refine ⟨⟨fun e => absurd e.isLt (by omega), fun e₁ => absurd e₁.isLt (by omega)⟩,
    fun e => absurd e.isLt (by omega)⟩

/-! ### Contiguous linear-space scratch layouts -/

/-- Shared edge-indexed scratch words for `batchSetup` (`locU`, `locV`, `locSub`, `cntBuf`,
and `ColoringDS`): `25 * m + 5 * κ + 26`. -/
def batchSetupScratchWords (m κ : ℕ) : ℕ := 25 * m + 5 * κ + 26

/-- Total edge-indexed zeroed scratch for `vizingBatchProg` (simple graphs): `34 * m + 35`. -/
def simpleBatchEdgeScratch (m : ℕ) : ℕ := 34 * m + 35

/-- Total edge-indexed zeroed scratch for `multiVizingBatchProg` (multigraphs): `44 * m + 29`. -/
def multiBatchEdgeScratch (m : ℕ) : ℕ := 44 * m + 29

/-- Split `Assn.free vScr (2 * n)` into `degArr` (`vScr`) and `addrMiss` (`vScr + n`). -/
theorem free_split_vScr2 (vScr n : ℕ) :
    Assn.free vScr (2 * n) = Assn.free vScr n * Assn.free (vScr + n) n := by
  have h : 2 * n = n + n := by omega
  rw [h, Assn.free_add']

/-- Split `Assn.free vScr (3 * n)` into `degArr`, `addrMiss`, and `seenVertex`. -/
theorem free_split_vScr3 (vScr n : ℕ) :
    Assn.free vScr (3 * n) =
      Assn.free vScr n * Assn.free (vScr + n) n * Assn.free (vScr + 2 * n) n := by
  have h1 : 3 * n = 2 * n + n := by omega
  rw [h1, Assn.free_add', free_split_vScr2]

/-- Split `Assn.free eScr (batchSetupScratchWords m κ)` into `locU`, `locV`, `locSub`, `cntBuf`,
and the contiguous `ColoringDS` block at `eScr + 3 * m + κ`. -/
theorem free_split_batchSetup (eScr m κ : ℕ) :
    Assn.free eScr (batchSetupScratchWords m κ) =
      Assn.free eScr m *
      Assn.free (eScr + m) m *
      Assn.free (eScr + 2 * m) m *
      Assn.free (eScr + 3 * m) κ *
      Assn.free (eScr + 3 * m + κ) (coloringScratchWords m κ) := by
  dsimp only [batchSetupScratchWords, coloringScratchWords]
  have h : 25 * m + 5 * κ + 26 = ((((m + m) + m) + κ) + (22 * m + 4 * κ + 26)) := by omega
  rw [h]
  repeat rw [Assn.free_add']
  have ha1 : eScr + (m + m) = eScr + 2 * m := by omega
  have ha2 : eScr + (m + m + m) = eScr + 3 * m := by omega
  have ha3 : eScr + (m + m + m + κ) = eScr + 3 * m + κ := by omega
  rw [ha1, ha2, ha3]

/-- Split `Assn.free eScr (simpleBatchEdgeScratch m)` (for `Δ ≤ m`) into `batchSetupScratchWords`
(with `κ = Δ + 1`), the five `vizingExtendEdgeProg` buffers (`vBuf`, `eBuf`, `cBuf`, `seenColor`,
`outBuf`), and the unused tail block. -/
theorem free_split_simpleBatch (eScr m Δ : ℕ) (hΔ : Δ ≤ m) :
    let κ := Δ + 1
    let bufBase := eScr + batchSetupScratchWords m κ
    Assn.free eScr (simpleBatchEdgeScratch m) =
      Assn.free eScr (batchSetupScratchWords m κ) *
      Assn.free bufBase Δ *
      Assn.free (bufBase + Δ) Δ *
      Assn.free (bufBase + 2 * Δ) Δ *
      Assn.free (bufBase + 3 * Δ) (κ + 1) *
      Assn.free (bufBase + 3 * Δ + (κ + 1)) 2 *
      Assn.free (bufBase + 3 * Δ + (κ + 1) + 2) (simpleBatchEdgeScratch m - (25 * m + 9 * Δ + 35)) := by
  intro κ bufBase
  dsimp only [bufBase, κ, simpleBatchEdgeScratch, batchSetupScratchWords]
  have hsum : 34 * m + 35 =
      ((((((25 * m + 5 * (Δ + 1) + 26) + Δ) + Δ) + Δ) + (Δ + 1 + 1)) + 2) +
        (34 * m + 35 - (25 * m + 9 * Δ + 35)) := by omega
  conv_lhs => rw [hsum]
  repeat rw [Assn.free_add']
  have ha1 : eScr + (25 * m + 5 * (Δ + 1) + 26 + Δ) = eScr + (25 * m + 5 * (Δ + 1) + 26) + Δ := by omega
  have ha2 : eScr + (25 * m + 5 * (Δ + 1) + 26 + Δ + Δ) = eScr + (25 * m + 5 * (Δ + 1) + 26) + 2 * Δ := by omega
  have ha3 : eScr + (25 * m + 5 * (Δ + 1) + 26 + Δ + Δ + Δ) = eScr + (25 * m + 5 * (Δ + 1) + 26) + 3 * Δ := by omega
  have ha4 : eScr + (25 * m + 5 * (Δ + 1) + 26 + Δ + Δ + Δ + (Δ + 1 + 1)) =
      eScr + (25 * m + 5 * (Δ + 1) + 26) + 3 * Δ + (Δ + 1 + 1) := by omega
  have ha5 : eScr + (25 * m + 5 * (Δ + 1) + 26 + Δ + Δ + Δ + (Δ + 1 + 1) + 2) =
      eScr + (25 * m + 5 * (Δ + 1) + 26) + 3 * Δ + (Δ + 1 + 1) + 2 := by omega
  rw [ha1, ha2, ha3, ha4, ha5]

/-- Split `Assn.free eScr (multiBatchEdgeScratch m)` (for `μ ≤ Δ ≤ m`) into `batchSetupScratchWords`
(with `κ = Δ + μ`), the eight edge-indexed `multiVizingExtendEdgeProg` buffers (`vBuf`, `eBuf`,
`pBuf`, `cBuf`, `seenColor`, `qCol`, `qPar`, `outBuf`), and the unused tail block. -/
theorem free_split_multiBatch (eScr m Δ μ : ℕ) (hμ : μ ≤ Δ) (hΔ : Δ ≤ m) :
    let κ := Δ + μ
    let bufBase := eScr + batchSetupScratchWords m κ
    Assn.free eScr (multiBatchEdgeScratch m) =
      Assn.free eScr (batchSetupScratchWords m κ) *
      Assn.free bufBase Δ *
      Assn.free (bufBase + Δ) Δ *
      Assn.free (bufBase + 2 * Δ) Δ *
      Assn.free (bufBase + 3 * Δ) κ *
      Assn.free (bufBase + 3 * Δ + κ) (κ + 1) *
      Assn.free (bufBase + 3 * Δ + 2 * κ + 1) Δ *
      Assn.free (bufBase + 4 * Δ + 2 * κ + 1) Δ *
      Assn.free (bufBase + 5 * Δ + 2 * κ + 1) 2 *
      Assn.free (bufBase + 5 * Δ + 2 * κ + 3)
        (multiBatchEdgeScratch m - (25 * m + 5 * Δ + 7 * κ + 29)) := by
  intro κ bufBase
  dsimp only [bufBase, κ, multiBatchEdgeScratch, batchSetupScratchWords]
  have hsum : 44 * m + 29 =
      (((((((((25 * m + 5 * (Δ + μ) + 26) + Δ) + Δ) + Δ) + (Δ + μ)) + (Δ + μ + 1)) + Δ) + Δ) + 2) +
        (44 * m + 29 - (25 * m + 5 * Δ + 7 * (Δ + μ) + 29)) := by omega
  conv_lhs => rw [hsum]
  repeat rw [Assn.free_add']
  have ha1 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ) = eScr + (25 * m + 5 * (Δ + μ) + 26) + Δ := by omega
  have ha2 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ) = eScr + (25 * m + 5 * (Δ + μ) + 26) + 2 * Δ := by omega
  have ha3 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ + Δ) = eScr + (25 * m + 5 * (Δ + μ) + 26) + 3 * Δ := by omega
  have ha4 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ + Δ + (Δ + μ)) =
      eScr + (25 * m + 5 * (Δ + μ) + 26) + 3 * Δ + (Δ + μ) := by omega
  have ha5 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ + Δ + (Δ + μ) + (Δ + μ + 1)) =
      eScr + (25 * m + 5 * (Δ + μ) + 26) + 3 * Δ + 2 * (Δ + μ) + 1 := by omega
  have ha6 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ + Δ + (Δ + μ) + (Δ + μ + 1) + Δ) =
      eScr + (25 * m + 5 * (Δ + μ) + 26) + 4 * Δ + 2 * (Δ + μ) + 1 := by omega
  have ha7 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ + Δ + (Δ + μ) + (Δ + μ + 1) + Δ + Δ) =
      eScr + (25 * m + 5 * (Δ + μ) + 26) + 5 * Δ + 2 * (Δ + μ) + 1 := by omega
  have ha8 : eScr + (25 * m + 5 * (Δ + μ) + 26 + Δ + Δ + Δ + (Δ + μ) + (Δ + μ + 1) + Δ + Δ + 2) =
      eScr + (25 * m + 5 * (Δ + μ) + 26) + 5 * Δ + 2 * (Δ + μ) + 3 := by omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]

end Vizing.BatchProg
