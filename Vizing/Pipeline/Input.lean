module

public import Vizing.Statement.Graph
public import WordRAM.Space
public import WordRAM.Derec.WordSize
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
public import Vizing.Prob.OracleGlue

/-!
# Input procedure and linear word-size bounds for encoded graphs

This file provides:

* Arithmetic and memory-size lemmas for `encodeGraph n es` at `linearWordSize c`:
  its length `2 * es.length + 2`, element access, and linear space lower bounds on
  `2 ^ linearWordSize c (encodeGraph n es)`.
* The edge-endpoint lists `edgeU es` and `edgeV es`, together with length and indexing lemmas.
* The WordRAM procedure `readEdges (src, uDst, vDst)`, which reads `encodeGraph n es` from
  memory at `src` and builds the two endpoint arrays `edgeU es` at `uDst` and `edgeV es` at
  `vDst` in `O(m)` time, returning `n`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Encoding lemmas and linear word-size bounds -/

/-- The interleaved endpoint list of `es`: `u₀, v₀, u₁, v₁, …`. -/
def edgePairs {n : ℕ} (es : List (Fin n × Fin n)) : List ℕ :=
  es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]

/-- The list of first endpoints of the edges in `es`. -/
def edgeU {n : ℕ} (es : List (Fin n × Fin n)) : List ℕ :=
  es.map fun e => (e.1 : ℕ)

/-- The list of second endpoints of the edges in `es`. -/
def edgeV {n : ℕ} (es : List (Fin n × Fin n)) : List ℕ :=
  es.map fun e => (e.2 : ℕ)

@[simp, sep_len] theorem length_edgePairs {n : ℕ} (es : List (Fin n × Fin n)) :
    (edgePairs es).length = 2 * es.length := by
  induction es with
  | nil => simp [edgePairs]
  | cons e es ih =>
    simp only [edgePairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

@[simp, sep_len] theorem length_edgeU {n : ℕ} (es : List (Fin n × Fin n)) :
    (edgeU es).length = es.length := by
  simp [edgeU]

@[simp, sep_len] theorem length_edgeV {n : ℕ} (es : List (Fin n × Fin n)) :
    (edgeV es).length = es.length := by
  simp [edgeV]

@[simp, sep_len] theorem length_encodeGraph (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es).length = 2 * es.length + 2 := by
  change (n :: es.length :: edgePairs es).length = 2 * es.length + 2
  simp only [List.length_cons, length_edgePairs]

theorem getElem_edgePairs_even {n : ℕ} (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) (h : 2 * i < (edgePairs es).length) :
    (edgePairs es)[2 * i] = (es[i].1 : ℕ) := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [edgePairs, List.flatMap_cons, List.cons_append, List.nil_append]
      have h' : 2 * i < (edgePairs es).length := by simp; simp at hi; omega
      have hidx : 2 * (i + 1) = 2 * i + 2 := by omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih (by simp at hi; omega) h'

theorem getElem_edgePairs_odd {n : ℕ} (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) (h : 2 * i + 1 < (edgePairs es).length) :
    (edgePairs es)[2 * i + 1] = (es[i].2 : ℕ) := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [edgePairs, List.flatMap_cons, List.cons_append, List.nil_append]
      have h' : 2 * i + 1 < (edgePairs es).length := by simp; simp at hi; omega
      have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih (by simp at hi; omega) h'

theorem getElem_encodeGraph_zero (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es)[0]'(by simp) = n := rfl

theorem getElem_encodeGraph_one (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es)[1]'(by simp) = es.length := rfl

theorem getElem_encodeGraph_u (n : ℕ) (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) (h : 2 * i + 2 < (encodeGraph n es).length) :
    (encodeGraph n es)[2 * i + 2] = (edgeU es)[i]'(by simp [hi]) := by
  simp only [encodeGraph, List.getElem_cons_succ, edgeU, List.getElem_map]
  exact getElem_edgePairs_even es hi (by simp; omega)

theorem getElem_encodeGraph_v (n : ℕ) (es : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < es.length) (h : 2 * i + 3 < (encodeGraph n es).length) :
    (encodeGraph n es)[2 * i + 3] = (edgeV es)[i]'(by simp [hi]) := by
  have h1 : 2 * i + 3 = (2 * i + 1) + 2 := by omega
  simp only [h1, encodeGraph, List.getElem_cons_succ, edgeV, List.getElem_map]
  exact getElem_edgePairs_odd es hi (by simp; omega)

/-- Any element of `l` is at most `l.foldr max 0`. -/
theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

theorem le_foldr_max_encodeGraph_n (n : ℕ) (es : List (Fin n × Fin n)) :
    n ≤ (encodeGraph n es).foldr max 0 :=
  le_foldr_max_of_mem (by simp [encodeGraph])

theorem le_foldr_max_encodeGraph_m (n : ℕ) (es : List (Fin n × Fin n)) :
    es.length ≤ (encodeGraph n es).foldr max 0 :=
  le_foldr_max_of_mem (by simp [encodeGraph])

/-- The linear word size provides at least `2 ^ c * (len + max + 2)` strict headroom. -/
theorem mul_lt_two_pow_linearWordSize (c : ℕ) (input : List ℕ) :
    2 ^ c * (input.length + input.foldr max 0 + 2) < 2 ^ linearWordSize c input := by
  unfold linearWordSize
  rw [pow_add, mul_comm (2 ^ c)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self one_lt_two _) (Nat.two_pow_pos c)

/-- Lower bound on `2 ^ linearWordSize c (encodeGraph n es)` in terms of `n` and `m = es.length`. -/
theorem encodeGraph_two_pow_linearWordSize_gt (c n : ℕ) (es : List (Fin n × Fin n)) :
    2 ^ c * (max n es.length + 2 * es.length + 4) <
      2 ^ linearWordSize c (encodeGraph n es) := by
  have h1 := mul_lt_two_pow_linearWordSize c (encodeGraph n es)
  have hlen := length_encodeGraph n es
  have hn := le_foldr_max_encodeGraph_n n es
  have hm := le_foldr_max_encodeGraph_m n es
  have hmax : max n es.length ≤ (encodeGraph n es).foldr max 0 := max_le hn hm
  have hle : max n es.length + 2 * es.length + 4 ≤
      (encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 2 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) h1

/-- Any linear space budget `A * n + B * m + C` fits below `2 ^ linearWordSize c (encodeGraph n es)`
once `A ≤ 2 ^ c`, `B ≤ 2 * 2 ^ c`, and `C ≤ 4 * 2 ^ c`. -/
theorem linear_budget_lt_two_pow_linearWordSize {c A B C : ℕ}
    (hA : A ≤ 2 ^ c) (hB : B ≤ 2 * 2 ^ c) (hC : C ≤ 4 * 2 ^ c)
    (n : ℕ) (es : List (Fin n × Fin n)) :
    A * n + B * es.length + C < 2 ^ linearWordSize c (encodeGraph n es) := by
  have hgt := encodeGraph_two_pow_linearWordSize_gt c n es
  have h1 : A * n ≤ 2 ^ c * max n es.length :=
    Nat.mul_le_mul hA (le_max_left n es.length)
  have h2 : B * es.length ≤ 2 ^ c * (2 * es.length) := by
    calc B * es.length ≤ (2 * 2 ^ c) * es.length := Nat.mul_le_mul_right _ hB
      _ = 2 ^ c * (2 * es.length) := by ring
  have h3 : C ≤ 2 ^ c * 4 := by omega
  have hsum : A * n + B * es.length + C ≤ 2 ^ c * (max n es.length + 2 * es.length + 4) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  exact lt_of_le_of_lt hsum hgt

/-- At any linear word size `linearWordSize c (encodeGraph n es)`, `4 < 2 ^ w`. -/
theorem four_lt_two_pow_linearWordSize_encodeGraph (c n : ℕ) (es : List (Fin n × Fin n)) :
    4 < 2 ^ linearWordSize c (encodeGraph n es) := by
  have hgt := encodeGraph_two_pow_linearWordSize_gt c n es
  have h4 : 4 ≤ 2 ^ c * (max n es.length + 2 * es.length + 4) := by
    calc 4 = 1 * 4 := by omega
      _ ≤ 2 ^ c * (max n es.length + 2 * es.length + 4) :=
          Nat.mul_le_mul Nat.one_le_two_pow (by omega)
  omega

/-- Split `Assn.list 0 (encodeGraph n es)` so that the first `es.length` cells can serve as the
output buffer at address `0`. -/
theorem list_encodeGraph_split_output (n : ℕ) (es : List (Fin n × Fin n)) :
    Assn.list 0 (encodeGraph n es) =
      Assn.list 0 ((encodeGraph n es).take es.length) *
        Assn.list es.length ((encodeGraph n es).drop es.length) := by
  conv_lhs => rw [← List.take_append_drop es.length (encodeGraph n es)]
  rw [Assn.list_append, List.length_take, length_encodeGraph,
    Nat.min_eq_left (by omega), zero_add]

/-! ### The input procedure `readEdges` -/

/-- Read `encodeGraph n es` at `src`, write the first endpoint of edge `i` to `uDst + i` and
the second endpoint to `vDst + i` for `0 ≤ i < m`, and return `n`. -/
wram_def readEdges (src, uDst, vDst) {
  n := mem[src]
  m := mem[src + 1]
  for i in 0 .. m {
    mem[uDst + i] := mem[src + 2 + 2 * i]
    mem[vDst + i] := mem[src + 2 + 2 * i + 1]
  }
  return n
}

/-- The named data of `readEdgesSpec`: the vertex count `n`, the edge list `es`, and the initial
contents of the two destination arrays of length `es.length`. -/
structure ReadEdgesData where
  n : ℕ
  es : List (Fin n × Fin n)
  uInit : List ℕ
  vInit : List ℕ

/-- Specification of `readEdges`: owns `encodeGraph d.n d.es` at `src` and two arrays of length
`d.es.length` at `uDst` and `vDst`; populates them with `edgeU d.es` and `edgeV d.es`, keeps the
encoded input intact, and returns `d.n`. -/
def readEdgesSpec (w : ℕ) : Spec ReadEdgesData where
  pre d args := ⨆ (src : ℕ) (uDst : ℕ) (vDst : ℕ),
    ⌜args = [src, uDst, vDst] ∧ d.uInit.length = d.es.length ∧
      d.vInit.length = d.es.length ∧ 2 < 2 ^ w⌝ *
    Assn.list src (encodeGraph d.n d.es) *
    Assn.list uDst d.uInit * Assn.list vDst d.vInit
  post d args v := ⨆ (src : ℕ) (uDst : ℕ) (vDst : ℕ),
    ⌜args = [src, uDst, vDst] ∧ v = d.n⌝ *
    Assn.list src (encodeGraph d.n d.es) *
    Assn.list uDst (edgeU d.es) * Assn.list vDst (edgeV d.es)

/-- `readEdges` runs in at most `50 * m + 30` steps, respecting every private memory region. -/
theorem readEdges_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readEdges) :
    MeetsPriv w p f ((readEdgesSpec w).withCost fun d _ => 50 * d.es.length + 30) := by
  intro isPriv
  sep_enter ⟨nv, es, uInit, vInit⟩ with hu hv hw2
  sep_words
  have hsrc : src + (2 * es.length + 2) ≤ 2 ^ w := by
    have := hwords (by simp [encodeGraph])
    simp only [length_encodeGraph] at this
    exact this
  sep_step
  sep_step
  have hn0 : (encodeGraph nv es)[0]'(by simp) = nv := rfl
  have hm1 : (encodeGraph nv es)[1]'(by simp) = es.length := rfl
  rw [hn0] at hn
  rw [hm1] at hm
  rcases hn.symm with rfl
  rcases hm.symm with rfl
  sep_for fun i =>
    ⟨[src, uDst, vDst, nv, es.length, i], (), i ≤ es.length, 40 * (es.length - i) + 4,
      [Assn.list src (encodeGraph nv es),
       Assn.list uDst ((edgeU es).take i ++ uInit.drop i),
       Assn.list vDst ((edgeV es).take i ++ vInit.drop i)]⟩
  · have hgu : (encodeGraph nv es)[2 * i + 2]'(by simp; omega) = (edgeU es)[i]'(by simp [hhi]) :=
      getElem_encodeGraph_u nv es hhi _
    have hgv : (encodeGraph nv es)[2 * i + 3]'(by simp; omega) = (edgeV es)[i]'(by simp [hhi]) :=
      getElem_encodeGraph_v nv es hhi _
    sep_run
    · rw [hgu]
      exact set_take_append_drop (by simp [hhi]) (by simp; omega) rfl
    · rw [hgv]
      exact set_take_append_drop (by simp [hhi]) (by simp; omega) rfl
  · sep_run
    · exact take_append_drop_eq (by rw [length_edgeU]) (by omega)
    · exact take_append_drop_eq (by rw [length_edgeV]) (by omega)

/-- `readEdges` runs in at most `50 * m + 30` steps. -/
theorem readEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readEdges) :
    Meets w p f ((readEdgesSpec w).withCost fun d _ => 50 * d.es.length + 30) :=
  (readEdges_meetsPriv hp).meets

/-- `readEdges` runs in `O(m)` time, respecting every private memory region. -/
theorem readEdges_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readEdges) :
    MeetsPrivO w p f (readEdgesSpec w) fun d _ => d.es.length + 1 :=
  MeetsPrivO.of_meetsPriv (readEdges_meetsPriv hp) (by wram_dominated)

/-- `readEdges` runs in `O(m)` time. -/
theorem readEdges_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some readEdges) :
    MeetsO w p f (readEdgesSpec w) fun d _ => d.es.length + 1 :=
  (readEdges_meetsPrivO hp).meetsO

/-- The module providing `readEdges`. -/
def readEdgesMod : Module String := ⟨[("readEdges", fun _ => readEdges)]⟩

theorem readEdgesMod_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : readEdgesMod.Placed p idx) :
    MeetsPrivO w p (idx "readEdges") (readEdgesSpec w) fun d _ => d.es.length + 1 :=
  readEdges_meetsPrivO (hm.get (List.mem_cons_self ..))

theorem readEdgesMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : readEdgesMod.Placed p idx) :
    MeetsO w p (idx "readEdges") (readEdgesSpec w) fun d _ => d.es.length + 1 :=
  (readEdgesMod_meetsPrivO hm).meetsO

end Vizing
