module

public import Vizing.Graph.ParallelPairProg
public import Vizing.Graph.EulerWalkProg

/-!
# Top-level Euler partition WordRAM program (`eulerPartition`)

Combines Stage A (`parallelPair`, `Vizing.Graph.ParallelPairProg`) and Stage B
(`simpleEulerPartition`, `Vizing.Graph.EulerWalkProg`) into a single verified WordRAM procedure
`eulerPartition` that computes `eulerPartitionModel es sub` in `O(sub.length + 1)` time with
no `n` term, restoring the vertex-indexed arrays (`head`, `deg`) and the contiguous scratch
buffer (`20 * sub.length + 7` cells) back to all zeros.

Main exports:
- `eulerScratchSize`: contiguous scratch buffer size (`20 * m' + 7`).
- `eulerPartition`: top-level WordRAM procedure.
- `eulerPartitionSpec`: separation-logic specification returning `(eulerPartitionModel es sub).1`
  and `(eulerPartitionModel es sub).2` in `out1` (length `(m' + 1) / 2`) and `out2` (length `m' / 2`).
- `eulerPartitionCost`, `eulerPartition_meets`, `eulerPartition_meetsO` (`O(m' + 1)`).
- `eulerPartition_output_spec`: combines `eulerPartitionSpec` with `eulerPartitionModel_spec` so
  callers immediately obtain all edge-count, multiplicity, general-graph degree, and bipartite
  degree bounds.

Departure from the paper: On general (non-bipartite) graphs, `eulerPartition` achieves
`Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` rather than the paper's impossible `⌈Δ/2⌉`. See `corrections/paper.md`,
"The Euler partition, the degree bound". For multigraphs, a plain Euler tour does not halve
multiplicity to `⌈μ/2⌉`, so `eulerPartition` runs Stage A (`parallelPair`) to split parallel edges
evenly before Stage B (`simpleEulerPartition`) partitions the remaining simple graph. See
`corrections/paper.md`, "The Euler partition of a multigraph".
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Scratch buffer layout helpers -/

/-- Number of zeroed scratch words required by `eulerPartition` on a subgraph of `m'` edges. -/
def eulerScratchSize (m' : ℕ) : ℕ := 20 * m' + 7

private theorem eulerPartitionModel_fst {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) :
    (eulerPartitionModel es sub).1 =
      (parallelPairModel es sub).p1 ++ (simpleEulerModel es (parallelPairModel es sub).rem).1 := rfl

private theorem eulerPartitionModel_snd {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) :
    (eulerPartitionModel es sub).2 =
      (parallelPairModel es sub).p2 ++ (simpleEulerModel es (parallelPairModel es sub).rem).2 := rfl

attribute [local irreducible] parallelPairModel simpleEulerModel eulerPartitionModel

private theorem list_replicate_split (p a b : ℕ) :
    Assn.list p (List.replicate (a + b) 0) =
      Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate b 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private theorem list_replicate_split_le {a b : ℕ} (p : ℕ) (h : a ≤ b) :
    Assn.list p (List.replicate b 0) =
      Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate (b - a) 0) := by
  have heq : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [heq]
  exact list_replicate_split p a (b - a)

private theorem list_replicate_two (p : ℕ) :
    Assn.list p (List.replicate 2 0) = (p ↦ 0) * ((p + 1) ↦ 0) := by
  simp [List.replicate, Assn.list, mul_one]

private theorem list_replicate_three (p : ℕ) :
    Assn.list p (List.replicate 3 0) = (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) := by
  simp [List.replicate, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private theorem padZeros_eq_self {xs : List ℕ} {cap : ℕ} (h : xs.length = cap) :
    padZeros xs cap = xs := by
  simp [padZeros, h]

private theorem eulerScratch_eq (p m' : ℕ) :
    let m2 := m' + m'
    let m3 := m' + m2
    let m6 := m3 + m3
    let nextP := p + m'
    let actP := nextP + m6
    let dummyP := actP + m2
    let usedP := dummyP + m2
    let vStkP := usedP + m3
    let eStkP := vStkP + m3 + 1
    let infoP := eStkP + m3 + 1
    let stP := infoP + 2
    Assn.list p (List.replicate (eulerScratchSize m') 0) =
      Assn.list p (List.replicate m' 0) *
      Assn.list nextP (List.replicate (6 * m') 0) *
      Assn.list actP (List.replicate (2 * m') 0) *
      Assn.list dummyP (List.replicate (2 * m') 0) *
      Assn.list usedP (List.replicate (3 * m') 0) *
      Assn.list vStkP (List.replicate (3 * m' + 1) 0) *
      Assn.list eStkP (List.replicate (3 * m' + 1) 0) *
      ((infoP ↦ 0) * ((infoP + 1) ↦ 0)) *
      ((stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0)) := by
  dsimp only
  have hlen : eulerScratchSize m' =
      m' + (6 * m' + (2 * m' + (2 * m' + (3 * m' + ((3 * m' + 1) + ((3 * m' + 1) + (2 + 3))))))) := by
    unfold eulerScratchSize; omega
  rw [hlen,
    list_replicate_split p m',
    list_replicate_split (p + m') (6 * m'),
    list_replicate_split _ (2 * m'),
    list_replicate_split _ (2 * m'),
    list_replicate_split _ (3 * m'),
    list_replicate_split _ (3 * m' + 1),
    list_replicate_split _ (3 * m' + 1),
    list_replicate_split _ 2,
    list_replicate_two, list_replicate_three]
  simp only [mul_assoc]
  repeat (first | rfl | (refine congrArg₂ (· * ·) ?_ ?_) | (congr 1; omega))

private theorem euler_pre_pair_le (headP scrP n m' : ℕ) :
    let m2 := m' + m'
    let m3 := m' + m2
    let m6 := m3 + m3
    let nextP := scrP + m'
    let actP := nextP + m6
    let dummyP := actP + m2
    let usedP := dummyP + m2
    let vStkP := usedP + m3
    let eStkP := vStkP + m3 + 1
    let infoP := eStkP + m3 + 1
    let stP := infoP + 2
    Assn.list headP (List.replicate (n + 1) 0) *
    Assn.list scrP (List.replicate (eulerScratchSize m') 0) ≤
      Assn.list headP (List.replicate n 0) *
      Assn.list (headP + n) [0] *
      Assn.list scrP (List.replicate m' 0) *
      Assn.list nextP (List.replicate m' 0) *
      Assn.list (nextP + m') (List.replicate (6 * m' - m') 0) *
      Assn.list actP (List.replicate m' 0) *
      Assn.list (actP + m') (List.replicate (2 * m' - m') 0) *
      Assn.list dummyP (List.replicate (2 * m') 0) *
      Assn.list usedP (List.replicate (3 * m') 0) *
      Assn.list vStkP (List.replicate (3 * m' + 1) 0) *
      Assn.list eStkP (List.replicate (3 * m' + 1) 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0) *
      (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0) := by
  dsimp only
  have hhead : Assn.list headP (List.replicate (n + 1) 0) =
      Assn.list headP (List.replicate n 0) * Assn.list (headP + n) [0] := by
    rw [List.replicate_succ', Assn.list_append, List.length_replicate]
  rw [hhead, eulerScratch_eq scrP m',
    list_replicate_split_le (scrP + m') (a := m') (b := 6 * m') (by omega),
    list_replicate_split_le (scrP + m' + (m' + (m' + m') + (m' + (m' + m'))))
      (a := m') (b := 2 * m') (by omega)]
  simp only [mul_assoc]
  exact le_rfl

private theorem euler_between_scratch_le
    (headP nextP actP dummyP usedP vStkP eStkP n m' r : ℕ) (hr : r ≤ m') :
    Assn.list headP (List.replicate n 0) *
    Assn.list (headP + n) [0] *
    Assn.list nextP (List.replicate m' 0) *
    Assn.list (nextP + m') (List.replicate (6 * m' - m') 0) *
    Assn.list actP (List.replicate m' 0) *
    Assn.list (actP + m') (List.replicate (2 * m' - m') 0) *
    Assn.list dummyP (List.replicate (2 * m') 0) *
    Assn.list usedP (List.replicate (3 * m') 0) *
    Assn.list vStkP (List.replicate (3 * m' + 1) 0) *
    Assn.list eStkP (List.replicate (3 * m' + 1) 0) ≤
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list nextP (List.replicate (6 * r) 0) *
      Assn.list (nextP + 6 * r) (List.replicate (6 * m' - 6 * r) 0) *
      Assn.list actP (List.replicate (2 * r) 0) *
      Assn.list (actP + 2 * r) (List.replicate (2 * m' - 2 * r) 0) *
      Assn.list dummyP (List.replicate (2 * r) 0) *
      Assn.list (dummyP + 2 * r) (List.replicate (2 * m' - 2 * r) 0) *
      Assn.list usedP (List.replicate (3 * r) 0) *
      Assn.list (usedP + 3 * r) (List.replicate (3 * m' - 3 * r) 0) *
      Assn.list vStkP (List.replicate (3 * r + 1) 0) *
      Assn.list (vStkP + (3 * r + 1)) (List.replicate (3 * m' + 1 - (3 * r + 1)) 0) *
      Assn.list eStkP (List.replicate (3 * r + 1) 0) *
      Assn.list (eStkP + (3 * r + 1)) (List.replicate (3 * m' + 1 - (3 * r + 1)) 0) := by
  have hhead : Assn.list headP (List.replicate n 0) * Assn.list (headP + n) [0] =
      Assn.list headP (List.replicate (n + 1) 0) := by
    rw [List.replicate_succ', Assn.list_append, List.length_replicate]
  have hnext : Assn.list nextP (List.replicate m' 0) *
      Assn.list (nextP + m') (List.replicate (6 * m' - m') 0) =
      Assn.list nextP (List.replicate (6 * m') 0) :=
    (list_replicate_split_le nextP (a := m') (b := 6 * m') (by omega)).symm
  have hact : Assn.list actP (List.replicate m' 0) *
      Assn.list (actP + m') (List.replicate (2 * m' - m') 0) =
      Assn.list actP (List.replicate (2 * m') 0) :=
    (list_replicate_split_le actP (a := m') (b := 2 * m') (by omega)).symm
  simp only [mul_assoc] at hhead hnext hact ⊢
  rw [← mul_assoc (Assn.list headP (List.replicate n 0)), hhead]
  rw [← mul_assoc (Assn.list nextP (List.replicate m' 0)), hnext]
  rw [← mul_assoc (Assn.list actP (List.replicate m' 0)), hact]
  rw [list_replicate_split_le nextP (a := 6 * r) (b := 6 * m') (by omega),
    list_replicate_split_le actP (a := 2 * r) (b := 2 * m') (by omega),
    list_replicate_split_le dummyP (a := 2 * r) (b := 2 * m') (by omega),
    list_replicate_split_le usedP (a := 3 * r) (b := 3 * m') (by omega),
    list_replicate_split_le vStkP (a := 3 * r + 1) (b := 3 * m' + 1) (by omega),
    list_replicate_split_le eStkP (a := 3 * r + 1) (b := 3 * m' + 1) (by omega)]
  simp only [mul_assoc]
  exact le_rfl

private theorem euler_between_io_le
    (scrP o1P o2P m' k : ℕ) (rem p1 p2 : List ℕ)
    (hk1 : p1.length = k) (hk2 : p2.length = k)
    (htot : p1.length + p2.length + rem.length = m') :
    Assn.list scrP (padZeros rem m') *
    Assn.list o1P (padZeros p1 ((m' + 1) / 2)) *
    Assn.list o2P (padZeros p2 (m' / 2)) ≤
      Assn.list scrP rem *
      Assn.list (scrP + rem.length) (List.replicate (m' - rem.length) 0) *
      Assn.list o1P p1 *
      Assn.list (o1P + k) (List.replicate ((rem.length + 1) / 2) 0) *
      Assn.list o2P p2 *
      Assn.list (o2P + k) (List.replicate (rem.length / 2) 0) := by
  have h1 : (m' + 1) / 2 - p1.length = (rem.length + 1) / 2 := by omega
  have h2 : m' / 2 - p2.length = rem.length / 2 := by omega
  unfold padZeros
  rw [h1, h2, Assn.list_append, Assn.list_append, Assn.list_append, hk1, hk2]
  simp only [mul_assoc]
  exact le_rfl

private theorem euler_post_scratch_le (scrP m' r : ℕ) (hr : r ≤ m') :
    let m2 := m' + m'
    let m3 := m' + m2
    let m6 := m3 + m3
    let nextP := scrP + m'
    let actP := nextP + m6
    let dummyP := actP + m2
    let usedP := dummyP + m2
    let vStkP := usedP + m3
    let eStkP := vStkP + m3 + 1
    let infoP := eStkP + m3 + 1
    let stP := infoP + 2
    Assn.list scrP (List.replicate r 0) *
    Assn.list (scrP + r) (List.replicate (m' - r) 0) *
    Assn.list nextP (List.replicate (6 * r) 0) *
    Assn.list (nextP + 6 * r) (List.replicate (6 * m' - 6 * r) 0) *
    Assn.list actP (List.replicate (2 * r) 0) *
    Assn.list (actP + 2 * r) (List.replicate (2 * m' - 2 * r) 0) *
    Assn.list dummyP (List.replicate (2 * r) 0) *
    Assn.list (dummyP + 2 * r) (List.replicate (2 * m' - 2 * r) 0) *
    Assn.list usedP (List.replicate (3 * r) 0) *
    Assn.list (usedP + 3 * r) (List.replicate (3 * m' - 3 * r) 0) *
    Assn.list vStkP (List.replicate (3 * r + 1) 0) *
    Assn.list (vStkP + (3 * r + 1)) (List.replicate (3 * m' + 1 - (3 * r + 1)) 0) *
    Assn.list eStkP (List.replicate (3 * r + 1) 0) *
    Assn.list (eStkP + (3 * r + 1)) (List.replicate (3 * m' + 1 - (3 * r + 1)) 0) *
    (infoP ↦ 0) * ((infoP + 1) ↦ 0) *
    (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0) ≤
      Assn.list scrP (List.replicate (eulerScratchSize m') 0) := by
  dsimp only
  rw [eulerScratch_eq scrP m',
    list_replicate_split_le scrP hr,
    list_replicate_split_le (scrP + m') (a := 6 * r) (b := 6 * m') (by omega),
    list_replicate_split_le _ (a := 2 * r) (b := 2 * m') (by omega),
    list_replicate_split_le _ (a := 2 * r) (b := 2 * m') (by omega),
    list_replicate_split_le _ (a := 3 * r) (b := 3 * m') (by omega),
    list_replicate_split_le _ (a := 3 * r + 1) (b := 3 * m' + 1) (by omega),
    list_replicate_split_le _ (a := 3 * r + 1) (b := 3 * m' + 1) (by omega)]
  simp only [mul_assoc]
  exact le_rfl

private theorem euler_post_out_le
    (o1P o2P k r : ℕ) (p1 p2 se1 se2 out1 out2 : List ℕ)
    (hk1 : p1.length = k) (hk2 : p2.length = k)
    (hse1 : se1.length = (r + 1) / 2) (hse2 : se2.length = r / 2)
    (ho1 : p1 ++ se1 = out1) (ho2 : p2 ++ se2 = out2) :
    Assn.list o1P p1 *
    Assn.list (o1P + k) (padZeros se1 ((r + 1) / 2)) *
    Assn.list o2P p2 *
    Assn.list (o2P + k) (padZeros se2 (r / 2)) ≤
      Assn.list o1P out1 * Assn.list o2P out2 := by
  rw [padZeros_eq_self hse1, padZeros_eq_self hse2, ← ho1, ← ho2,
    Assn.list_append, Assn.list_append, hk1, hk2]
  simp only [mul_assoc]
  exact le_rfl

/-! ### Top-level WordRAM procedure: `eulerPartition` -/

/-- Complete two-stage Euler partition WordRAM procedure.
Runs Stage A (`parallelPair`) on `(edges, sub)` of length `m'`, obtaining `k` matched parallel
pairs in `out1[0..k-1]` and `out2[0..k-1]` and `r = m' - 2k` remaining simple edges in
`rem[0..r-1]`. Then runs Stage B (`simpleEulerPartition`) on `rem[0..r-1]`, writing its two halves
directly into `out1 + k` and `out2 + k`, and zeroes `rem[0..r-1]` via `fill`.
All scratch memory (`head`, `deg`, and the contiguous `20 * m' + 7`-word `scratch` buffer) is
restored to all zeros, and the total running time is `O(m' + 1)` with no `n` term.

Departure from the paper: On general (non-bipartite) graphs, this procedure achieves
`Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` rather than the paper's unachievable `⌈Δ/2⌉`. See `corrections/paper.md`,
"The Euler partition, the degree bound". For multigraphs, a plain Euler tour does not guarantee
`μ(Gᵢ) ≤ ⌈μ/2⌉`, so Stage A (`parallelPair`) pairs parallel edges evenly before Stage B runs the
Euler partition on the remaining simple graph. See `corrections/paper.md`,
"The Euler partition of a multigraph". -/
wram_def eulerPartition (pairP simpleP fillP : ℕ)
    (edges, sub, m', n, head, deg, scratch, out1, out2) {
  m2 := m' + m'
  m3 := m' + m2
  m6 := m3 + m3
  rem := scratch
  next := rem + m'
  active := next + m6
  dummyEnd := active + m2
  used := dummyEnd + m2
  vStack := used + m3
  eStack := vStack + m3 + 1
  info := eStack + m3 + 1
  state := info + 2
  k := pairP(edges, sub, m', head, deg, next, active, out1, out2, rem, info)
  r := m' - k - k
  r1 := simpleP(edges, rem, r, n, head, deg, next, active, dummyEnd, used, vStack, eStack,
                out1 + k, out2 + k, info, state)
  r2 := fillP(rem, r, 0)
  return 0
}

/-- Specification of `eulerPartition`: computes `eulerPartitionModel es sub` on any loopless
subgraph `(es, sub)` of `m' = sub.length` edges in `O(m' + 1)` time with no `n` term,
using reusable zeroed vertex-indexed arrays `head` (length `n + 1`), `deg` (length `n`),
and a zeroed contiguous scratch buffer of `eulerScratchSize m' = 20 * m' + 7` cells, all
restored to zero on exit. -/
def eulerPartitionSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ) where
  pre := fun ⟨n, es, sub⟩ args =>
    let m' := sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (scrP : ℕ) (o1P : ℕ) (o2P : ℕ),
      ⌜args = [eP, sP, m', n, headP, degP, scrP, o1P, o2P] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        o1P + (m' + 1) / 2 < 2 ^ w ∧
        o2P + m' / 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list scrP (List.replicate (eulerScratchSize m') 0) *
      Assn.list o1P (List.replicate ((m' + 1) / 2) 0) *
      Assn.list o2P (List.replicate (m' / 2) 0)
  post := fun ⟨n, es, sub⟩ args res =>
    let m' := sub.length
    let (sub₁, sub₂) := eulerPartitionModel es sub
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (scrP : ℕ) (o1P : ℕ) (o2P : ℕ),
      ⌜args = [eP, sP, m', n, headP, degP, scrP, o1P, o2P] ∧ res = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list scrP (List.replicate (eulerScratchSize m') 0) *
      Assn.list o1P sub₁ *
      Assn.list o2P sub₂

/-- Explicit linear cost bound for `eulerPartition` (`O(m' + 1)` with no `n` term). -/
def eulerPartitionCost (m' : ℕ) : ℕ := 5200 * m' + 1200

private theorem euler_handoff_pre_le
    (eP sP headP degP scrP nextP actP dummyP usedP vStkP eStkP o1P o2P infoP stP n m' k : ℕ)
    (es : List (Fin n × Fin n)) (sub rem p1 p2 : List ℕ)
    (hr : rem.length ≤ m') (hk1 : p1.length = k) (hk2 : p2.length = k)
    (htot : p1.length + p2.length + rem.length = m') :
    [Assn.list (headP + n) [0],
     Assn.list (nextP + m') (List.replicate (6 * m' - m') 0),
     Assn.list (actP + m') (List.replicate (2 * m' - m') 0),
     Assn.list dummyP (List.replicate (2 * m') 0),
     Assn.list usedP (List.replicate (3 * m') 0),
     Assn.list vStkP (List.replicate (3 * m' + 1) 0),
     Assn.list eStkP (List.replicate (3 * m' + 1) 0),
     stP ↦ 0, (stP + 1) ↦ 0, (stP + 2) ↦ 0,
     Assn.list eP (edgeCells (toNatEdges es)),
     Assn.list sP sub,
     Assn.list headP (List.replicate n 0),
     Assn.list degP (List.replicate n 0),
     Assn.list nextP (List.replicate m' 0),
     Assn.list actP (List.replicate m' 0),
     Assn.list o1P (padZeros p1 ((m' + 1) / 2)),
     Assn.list o2P (padZeros p2 (m' / 2)),
     Assn.list scrP (padZeros rem m'),
     infoP ↦ 0, (infoP + 1) ↦ 0].prod ≤
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list headP (List.replicate (n + 1) 0),
       Assn.list degP (List.replicate n 0),
       Assn.list scrP rem,
       Assn.list nextP (List.replicate (6 * rem.length) 0),
       Assn.list actP (List.replicate (2 * rem.length) 0),
       Assn.list dummyP (List.replicate (2 * rem.length) 0),
       Assn.list usedP (List.replicate (3 * rem.length) 0),
       Assn.list vStkP (List.replicate (3 * rem.length + 1) 0),
       Assn.list eStkP (List.replicate (3 * rem.length + 1) 0),
       Assn.list (o1P + k) (List.replicate ((rem.length + 1) / 2) 0),
       Assn.list (o2P + k) (List.replicate (rem.length / 2) 0),
       infoP ↦ 0, (infoP + 1) ↦ 0,
       stP ↦ 0, (stP + 1) ↦ 0, (stP + 2) ↦ 0].prod *
      (Assn.list sP sub *
       Assn.list (scrP + rem.length) (List.replicate (m' - rem.length) 0) *
       Assn.list (nextP + 6 * rem.length) (List.replicate (6 * m' - 6 * rem.length) 0) *
       Assn.list (actP + 2 * rem.length) (List.replicate (2 * m' - 2 * rem.length) 0) *
       Assn.list (dummyP + 2 * rem.length) (List.replicate (2 * m' - 2 * rem.length) 0) *
       Assn.list (usedP + 3 * rem.length) (List.replicate (3 * m' - 3 * rem.length) 0) *
       Assn.list (vStkP + (3 * rem.length + 1)) (List.replicate (3 * m' + 1 - (3 * rem.length + 1)) 0) *
       Assn.list (eStkP + (3 * rem.length + 1)) (List.replicate (3 * m' + 1 - (3 * rem.length + 1)) 0) *
       Assn.list o1P p1 *
       Assn.list o2P p2) := by
  have h1 := euler_between_scratch_le headP nextP actP dummyP usedP vStkP eStkP n m' rem.length hr
  have h2 := euler_between_io_le scrP o1P o2P m' k rem p1 p2 hk1 hk2 htot
  have h12 := Assn.mul_le_mul_of_le h1 h2
  have hrest := Assn.mul_le_mul_of_le
    (le_rfl (a := Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sP sub *
      Assn.list degP (List.replicate n 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0) * (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0))) h12
  refine le_trans (le_of_eq ?_) (le_trans hrest (le_of_eq ?_))
  · simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  · simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl

private theorem euler_handoff_post_le
    (eP sP headP degP scrP o1P o2P n m' k r : ℕ)
    (es : List (Fin n × Fin n)) (sub p1 p2 se1 se2 out1 out2 : List ℕ)
    (hr : r ≤ m') (hk1 : p1.length = k) (hk2 : p2.length = k)
    (hse1 : se1.length = (r + 1) / 2) (hse2 : se2.length = r / 2)
    (ho1 : p1 ++ se1 = out1) (ho2 : p2 ++ se2 = out2) :
    let m2 := m' + m'
    let m3 := m' + m2
    let m6 := m3 + m3
    let nextP := scrP + m'
    let actP := nextP + m6
    let dummyP := actP + m2
    let usedP := dummyP + m2
    let vStkP := usedP + m3
    let eStkP := vStkP + m3 + 1
    let infoP := eStkP + m3 + 1
    let stP := infoP + 2
    Assn.list eP (edgeCells (toNatEdges es)) *
    (Assn.list headP (List.replicate (n + 1) 0) *
    (Assn.list degP (List.replicate n 0) *
    (Assn.list scrP (List.replicate r 0) *
    (Assn.list nextP (List.replicate (6 * r) 0) *
    (Assn.list actP (List.replicate (2 * r) 0) *
    (Assn.list dummyP (List.replicate (2 * r) 0) *
    (Assn.list usedP (List.replicate (3 * r) 0) *
    (Assn.list vStkP (List.replicate (3 * r + 1) 0) *
    (Assn.list eStkP (List.replicate (3 * r + 1) 0) *
    (Assn.list (o1P + k) (padZeros se1 ((r + 1) / 2)) *
    (Assn.list (o2P + k) (padZeros se2 (r / 2)) *
    ((infoP ↦ 0) * (((infoP + 1) ↦ 0) *
    ((stP ↦ 0) * (((stP + 1) ↦ 0) * (((stP + 2) ↦ 0) *
    (Assn.list sP sub *
    (Assn.list (scrP + r) (List.replicate (m' - r) 0) *
    (Assn.list (nextP + 6 * r) (List.replicate (6 * m' - 6 * r) 0) *
    (Assn.list (actP + 2 * r) (List.replicate (2 * m' - 2 * r) 0) *
    (Assn.list (dummyP + 2 * r) (List.replicate (2 * m' - 2 * r) 0) *
    (Assn.list (usedP + 3 * r) (List.replicate (3 * m' - 3 * r) 0) *
    (Assn.list (vStkP + (3 * r + 1)) (List.replicate (3 * m' + 1 - (3 * r + 1)) 0) *
    (Assn.list (eStkP + (3 * r + 1)) (List.replicate (3 * m' + 1 - (3 * r + 1)) 0) *
    (Assn.list o1P p1 *
    Assn.list o2P p2))))))))))))))))))))))))) ≤
      Assn.list eP (edgeCells (toNatEdges es)) *
      (Assn.list sP sub *
      (Assn.list headP (List.replicate (n + 1) 0) *
      (Assn.list degP (List.replicate n 0) *
      (Assn.list scrP (List.replicate (eulerScratchSize m') 0) *
      (Assn.list o1P out1 *
      Assn.list o2P out2))))) := by
  dsimp only
  have h1 := euler_post_scratch_le scrP m' r hr
  have h2 := euler_post_out_le o1P o2P k r p1 p2 se1 se2 out1 out2 hk1 hk2 hse1 hse2 ho1 ho2
  have h12 := Assn.mul_le_mul_of_le h1 h2
  have hrest := Assn.mul_le_mul_of_le
    (le_rfl (a := Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) * Assn.list degP (List.replicate n 0))) h12
  refine le_trans (le_of_eq ?_) (le_trans hrest (le_of_eq ?_))
  · ac_rfl
  · ac_rfl

private def eulerPart2Stmt (pairP simpleP fillP : ℕ) : Stmt :=
  match eulerPartition pairP simpleP fillP with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ rest)))))))))))) => rest
  | _ => .nop

private theorem euler_part2_se {w : ℕ} {p : Program} {pairP simpleP fillP : ℕ} (isPriv : ℕ → Bool)
    (hsimple : OMeets (Oracle.priv isPriv) w p simpleP
      (((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit))
    {n m' k : ℕ} {es : List (Fin n × Fin n)} {rem : List ℕ}
    {eP sP headP degP scrP o1P o2P m2 m3 m6 nextP actP dummyP usedP vStkP eStkP infoP stP : ℕ}
    {c : ℤ}
    (hl : IsLoopless es) (hrem_sub : ∀ x ∈ rem, x < es.length)
    (hr_eq : m' - k - k = rem.length)
    (h6r : 6 * rem.length + 2 < 2 ^ w)
    (ho1k : o1P + k < 2 ^ w) (ho2k : o2P + k < 2 ^ w)
    (hc1W : (rem.length + 1) / 2 < 2 ^ w) (hc2W : rem.length / 2 < 2 ^ w)
    (hw2 : 2 < 2 ^ w)
    (hc : (simpleEulerCost rem.length + 14 * rem.length + 60 : ℤ) ≤ c) :
    OSE (Oracle.priv isPriv) w p []
      [eP, sP, m', n, headP, degP, scrP, o1P, o2P,
       m2, m3, m6, scrP, nextP, actP, dummyP, usedP, vStkP, eStkP, infoP, stP, k, 0, 0, 0]
      () c
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list headP (List.replicate (n + 1) 0),
       Assn.list degP (List.replicate n 0),
       Assn.list scrP rem,
       Assn.list nextP (List.replicate (6 * rem.length) 0),
       Assn.list actP (List.replicate (2 * rem.length) 0),
       Assn.list dummyP (List.replicate (2 * rem.length) 0),
       Assn.list usedP (List.replicate (3 * rem.length) 0),
       Assn.list vStkP (List.replicate (3 * rem.length + 1) 0),
       Assn.list eStkP (List.replicate (3 * rem.length + 1) 0),
       Assn.list (o1P + k) (List.replicate ((rem.length + 1) / 2) 0),
       Assn.list (o2P + k) (List.replicate (rem.length / 2) 0),
       infoP ↦ 0, (infoP + 1) ↦ 0,
       stP ↦ 0, (stP + 1) ↦ 0, (stP + 2) ↦ 0]
      (eulerPart2Stmt pairP simpleP fillP)
      (fun o _ _ =>
        ⌜o = .returned 0⌝ *
        Assn.list eP (edgeCells (toNatEdges es)) *
        Assn.list headP (List.replicate (n + 1) 0) *
        Assn.list degP (List.replicate n 0) *
        Assn.list scrP (List.replicate rem.length 0) *
        Assn.list nextP (List.replicate (6 * rem.length) 0) *
        Assn.list actP (List.replicate (2 * rem.length) 0) *
        Assn.list dummyP (List.replicate (2 * rem.length) 0) *
        Assn.list usedP (List.replicate (3 * rem.length) 0) *
        Assn.list vStkP (List.replicate (3 * rem.length + 1) 0) *
        Assn.list eStkP (List.replicate (3 * rem.length + 1) 0) *
        Assn.list (o1P + k) (padZeros (simpleEulerModel es rem).1 ((rem.length + 1) / 2)) *
        Assn.list (o2P + k) (padZeros (simpleEulerModel es rem).2 (rem.length / 2)) *
        (infoP ↦ 0) * ((infoP + 1) ↦ 0) *
        (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0)) := by
  dsimp only [eulerPart2Stmt, eulerPartition]
  -- `r := m' - k - k`
  sep_step
  -- Call 2: `simpleEulerPartition`
  sep_step from (⟨n, es, rem, (rem.length + 1) / 2, rem.length / 2⟩ :
    Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ)
  -- Call 3: `fill` to zero `rem[0..r-1]`
  sep_step from (rem, 0)
  -- `return 0`
  sep_run

private theorem eulerPartition_omeets {w : ℕ} {p : Program} {f pairP simpleP fillP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (eulerPartition pairP simpleP fillP))
    (hpair : OMeets (Oracle.priv isPriv) w p pairP
      (((parallelPairSpec w).withCost fun x _ => parallelPairCost x.2.2.1.length).toOSpec Unit))
    (hsimple : OMeets (Oracle.priv isPriv) w p simpleP
      (((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub⟩ with hl hsub ho1W ho2W
  set m' := sub.length
  set pp := parallelPairModel es sub
  obtain ⟨hpp_perm, hpp_match, _⟩ := parallelPairModel_spec hsub
  have hpp_eq : pp.p1.length = pp.p2.length := hpp_match.1
  have hpp_tot : pp.p1.length + pp.p2.length + pp.rem.length = m' := by
    have := hpp_perm.length_eq
    simp only [List.length_append] at this
    exact this
  have hrem_sub : ∀ x ∈ pp.rem, x < es.length := fun x hx =>
    hsub x (hpp_perm.mem_iff.1 (by simp only [List.mem_append]; exact Or.inr hx))
  have hr_eq : m' - pp.p1.length - pp.p1.length = pp.rem.length := by omega
  have hr_le : pp.rem.length ≤ m' := by omega
  have hse_spec := simpleEulerModel_spec hl hrem_sub
  set se := simpleEulerModel es pp.rem
  have hse1_len : se.1.length = (pp.rem.length + 1) / 2 := hse_spec.2.1
  have hse2_len : se.2.length = pp.rem.length / 2 := hse_spec.2.2.1
  have hcost_eq : eulerPartitionCost m' = 5200 * m' + 1200 := rfl
  -- Prepare `head` and `scratch` for Stage A (`parallelPair`) first so `(stP + 2) ↦ 0` gives
  -- an immediate `< 2 ^ w` bound for all pointer-arithmetic steps
  sep_apply (euler_pre_pair_le headP scrP n m')
  -- Step through pointer arithmetic (`m2, m3, m6, rem, next, active, dummyEnd, used, vStack, eStack, info, state`)
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Call 1: `parallelPair`
  sep_step from (⟨n, es, sub, (m' + 1) / 2, m' / 2, m'⟩ :
    Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ)
  -- Hand off Stage B (`r := m' - k - k; simpleP(...); fillP(...); return 0`) to `euler_part2_se`
  set nextP := scrP + m'
  set actP := nextP + (m' + (m' + m') + (m' + (m' + m')))
  set dummyP := actP + (m' + m')
  set usedP := dummyP + (m' + m')
  set vStkP := usedP + (m' + (m' + m'))
  set eStkP := vStkP + (m' + (m' + m')) + 1
  set infoP := eStkP + (m' + (m' + m')) + 1
  set stP := infoP + 2
  have hm3_eq : m3 = m' + (m' + m') := by wr_omega
  have hact_eq : active = actP := by wr_omega
  have hdum_eq : dummyEnd = dummyP := by wr_omega
  have huse_eq : used = usedP := by wr_omega
  have hest_eq : eStack = eStkP := by wr_omega
  have hinf_eq : info = infoP := by wr_omega
  have hk1 : pp.p1.length = k := by dsimp only [pp] at *; wr_omega
  have hk2 : pp.p2.length = k := by dsimp only [pp] at *; wr_omega
  have hrem_eq_k : m' - k - k = pp.rem.length := by omega
  set frame : Assn :=
    Assn.list sP sub *
    Assn.list (scrP + pp.rem.length) (List.replicate (m' - pp.rem.length) 0) *
    Assn.list (nextP + 6 * pp.rem.length) (List.replicate (6 * m' - 6 * pp.rem.length) 0) *
    Assn.list (actP + 2 * pp.rem.length) (List.replicate (2 * m' - 2 * pp.rem.length) 0) *
    Assn.list (dummyP + 2 * pp.rem.length) (List.replicate (2 * m' - 2 * pp.rem.length) 0) *
    Assn.list (usedP + 3 * pp.rem.length) (List.replicate (3 * m' - 3 * pp.rem.length) 0) *
    Assn.list (vStkP + (3 * pp.rem.length + 1)) (List.replicate (3 * m' + 1 - (3 * pp.rem.length + 1)) 0) *
    Assn.list (eStkP + (3 * pp.rem.length + 1)) (List.replicate (3 * m' + 1 - (3 * pp.rem.length + 1)) 0) *
    Assn.list o1P pp.p1 *
    Assn.list o2P pp.p2
  sep_words
  have hstW : scrP + (20 * m' + 4) < 2 ^ w := by
    have : info + 2 = scrP + (20 * m' + 4) := by wr_omega
    wr_omega
  rw [hm3_eq, hact_eq, hdum_eq, huse_eq, hest_eq, hinf_eq]
  refine OTri.conseq (OTri.frame (euler_part2_se (pairP := pairP) isPriv
    (eP := eP) (sP := sP) (headP := headP) (degP := degP) (scrP := scrP) (o1P := o1P) (o2P := o2P)
    (m2 := m' + m') (m3 := m' + (m' + m')) (m6 := m' + (m' + m') + (m' + (m' + m')))
    (nextP := nextP) (actP := actP) (dummyP := dummyP) (usedP := usedP)
    (vStkP := vStkP) (eStkP := eStkP) (infoP := infoP) (stP := stP)
    (c := (eulerPartitionCost m' : ℤ) - 62 - (parallelPairCost sub.length : ℤ) - 13)
    hsimple hfill hl hrem_sub hrem_eq_k
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (by simp only [hcost_eq, parallelPairCost, simpleEulerCost]; dsimp only [m'] at *; wr_omega))
    frame) ?_ ?_
  · -- Precondition handoff
    intro ρ ds'
    refine le_trans ?_ (Assn.le_mul_gc _)
    conv_rhs => rw [mul_assoc]
    dsimp only [List.cons_append, List.nil_append]
    exact Assn.mul_le_mul_of_le le_rfl
      (euler_handoff_pre_le eP sP headP degP scrP nextP actP dummyP usedP vStkP eStkP o1P o2P
        infoP stP n m' k es sub pp.rem pp.p1 pp.p2 hr_le hk1 hk2 hpp_tot)
  · -- Postcondition handoff
    intro o ρ ds'
    cases o with
    | normal =>
      simp only [mul_assoc]
      exact Assn.pure_mul_le.2 fun h => absurd h (by simp)
    | returned v =>
      dsimp only [Spec.toOSpec, Spec.withCost, eulerPartitionSpec, Outcome.value, frame]
      have hepm : eulerPartitionModel es sub =
          ((eulerPartitionModel es sub).1, (eulerPartitionModel es sub).2) := rfl
      rw [hepm]
      dsimp only
      simp only [mul_assoc]
      rw [Assn.pure_mul_le]
      intro hv
      have hv0 : v = 0 := Outcome.returned.inj hv
      subst hv0
      refine Assn.le_pure_mul trivial ?_
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of headP (Assn.le_iSup_of degP
        (Assn.le_iSup_of scrP (Assn.le_iSup_of o1P (Assn.le_iSup_of o2P ?_))))))
      refine Assn.le_pure_mul ⟨rfl, rfl⟩ ?_
      exact euler_handoff_post_le eP sP headP degP scrP o1P o2P n m' k pp.rem.length
        es sub pp.p1 pp.p2 se.1 se.2
        (eulerPartitionModel es sub).1 (eulerPartitionModel es sub).2
        hr_le hk1 hk2 hse1_len hse2_len
        (eulerPartitionModel_fst es sub).symm (eulerPartitionModel_snd es sub).symm

/-- Private-region specification proof for `eulerPartition`: computes `eulerPartitionModel es sub`
in `eulerPartitionCost m'` steps while preserving any private oracle region and returning all
scratch memory zeroed.

Departure from the paper: The computed partition satisfies `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` on general graphs
instead of the paper's impossible `⌈Δ/2⌉`. See `corrections/paper.md`, "The Euler partition, the
degree bound". It also pairs parallel edges evenly in Stage A before Stage B to ensure
`μ(Gᵢ) ≤ ⌈μ/2⌉` on multigraphs. See `corrections/paper.md`, "The Euler partition of a multigraph". -/
theorem eulerPartition_meetsPriv {w : ℕ} {p : Program} {f pairP simpleP fillP : ℕ}
    (hp : p.procs[f]? = some (eulerPartition pairP simpleP fillP))
    (hpair : MeetsPriv w p pairP ((parallelPairSpec w).withCost fun x _ =>
      parallelPairCost x.2.2.1.length))
    (hsimple : MeetsPriv w p simpleP ((simpleEulerSpec w).withCost fun x _ =>
      simpleEulerCost x.2.2.1.length))
    (hfill : MeetsPriv w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length) :=
  fun isPriv => eulerPartition_omeets isPriv hp (hpair isPriv) (hsimple isPriv) (hfill isPriv)

theorem eulerPartition_meets {w : ℕ} {p : Program} {f pairP simpleP fillP : ℕ}
    (hp : p.procs[f]? = some (eulerPartition pairP simpleP fillP))
    (hpair : Meets w p pairP ((parallelPairSpec w).withCost fun x _ =>
      parallelPairCost x.2.2.1.length))
    (hsimple : Meets w p simpleP ((simpleEulerSpec w).withCost fun x _ =>
      simpleEulerCost x.2.2.1.length))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length) :=
  meets_iff_omeets_none.mpr
    (eulerPartition_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hpair) (meets_iff_omeets_none.mp hsimple)
      (meets_iff_omeets_none.mp hfill))

theorem eulerPartition_meetsPrivO {w : ℕ} {p : Program} {f pairP simpleP fillP : ℕ}
    (hp : p.procs[f]? = some (eulerPartition pairP simpleP fillP))
    (hpair : MeetsPriv w p pairP ((parallelPairSpec w).withCost fun x _ =>
      parallelPairCost x.2.2.1.length))
    (hsimple : MeetsPriv w p simpleP ((simpleEulerSpec w).withCost fun x _ =>
      simpleEulerCost x.2.2.1.length))
    (hfill : p.procs[fillP]? = some fill) :
    MeetsPrivO w p f (eulerPartitionSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv
    (eulerPartition_meetsPriv hp hpair hsimple (fill_meetsPriv hfill))
    ⟨5200, fun x => by simp only [eulerPartitionCost]; wr_omega⟩

theorem eulerPartition_meetsO {w : ℕ} {p : Program} {f pairP simpleP fillP : ℕ}
    (hp : p.procs[f]? = some (eulerPartition pairP simpleP fillP))
    (hpair : Meets w p pairP ((parallelPairSpec w).withCost fun x _ =>
      parallelPairCost x.2.2.1.length))
    (hsimple : Meets w p simpleP ((simpleEulerSpec w).withCost fun x _ =>
      simpleEulerCost x.2.2.1.length))
    (hfill : p.procs[fillP]? = some fill) :
    MeetsO w p f (eulerPartitionSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsO.of_meets
    (eulerPartition_meets hp hpair hsimple (fill_meets hfill))
    ⟨5200, fun x => by simp only [eulerPartitionCost]; wr_omega⟩

/-- Convenience bridge: the pair `(sub₁, sub₂) = eulerPartitionModel es sub` written to
`out1` and `out2` by `eulerPartition` satisfies all mathematical guarantees of
`eulerPartitionModel_spec` (permutation, sizes `⌈m'/2⌉` and `⌊m'/2⌋`, multiplicity halving
`μ(Gᵢ) ≤ ⌈μ/2⌉`, general-graph degree bound `⌊Δ/2⌋ + 1`, and bipartite degree halving
`⌈Δ/2⌉`).

Departure from the paper: On general (non-bipartite) graphs, this gives `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` rather
than the paper's impossible `⌈Δ/2⌉`. See `corrections/paper.md`, "The Euler partition, the degree
bound". On multigraphs, achieving `μ(Gᵢ) ≤ ⌈μ/2⌉` requires pairing parallel edges evenly in Stage A
before running the Euler tour partition on the remaining simple graph. See `corrections/paper.md`,
"The Euler partition of a multigraph". -/
theorem eulerPartition_output_spec {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    let (sub₁, sub₂) := eulerPartitionModel es sub
    let es' := subgraphEdges es sub
    let es₁ := subgraphEdges es sub₁
    let es₂ := subgraphEdges es sub₂
    (sub₁ ++ sub₂).Perm sub ∧
    sub₁.length = (sub.length + 1) / 2 ∧
    sub₂.length = sub.length / 2 ∧
    (∀ u v : Fin n,
      edgeMultiplicity es₁ u v ≤ (edgeMultiplicity es' u v + 1) / 2 ∧
      edgeMultiplicity es₂ u v ≤ (edgeMultiplicity es' u v + 1) / 2) ∧
    maxEdgeMultiplicity es₁ ≤ (maxEdgeMultiplicity es' + 1) / 2 ∧
    maxEdgeMultiplicity es₂ ≤ (maxEdgeMultiplicity es' + 1) / 2 ∧
    (∀ v : Fin n,
      (multiDegree es' v = 0 → multiDegree es₁ v = 0 ∧ multiDegree es₂ v = 0) ∧
      (Odd (multiDegree es' v) →
        multiDegree es₁ v ≤ (multiDegree es' v + 1) / 2 ∧
        multiDegree es₂ v ≤ (multiDegree es' v + 1) / 2) ∧
      (0 < multiDegree es' v →
        multiDegree es₁ v ≤ multiDegree es' v / 2 + 1 ∧
        multiDegree es₂ v ≤ multiDegree es' v / 2 + 1)) ∧
    multiMaxDegree es₁ ≤ (if multiMaxDegree es' = 0 then 0 else multiMaxDegree es' / 2 + 1) ∧
    multiMaxDegree es₂ ≤ (if multiMaxDegree es' = 0 then 0 else multiMaxDegree es' / 2 + 1) ∧
    (IsBipartiteEdges es' →
      (∀ v : Fin n,
        multiDegree es₁ v ≤ (multiDegree es' v + 1) / 2 ∧
        multiDegree es₂ v ≤ (multiDegree es' v + 1) / 2) ∧
      multiMaxDegree es₁ ≤ (multiMaxDegree es' + 1) / 2 ∧
      multiMaxDegree es₂ ≤ (multiMaxDegree es' + 1) / 2) :=
  eulerPartitionModel_spec hl hsub

end Vizing
