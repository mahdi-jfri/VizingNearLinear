module

public import Vizing.Statement.Main
public import Vizing.Pipeline.Input
public import Vizing.Pipeline.Output
public import Vizing.Pipeline.Entry
public import WordRAM.Derec.Guard
public import WordRAM.Derec.Main
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated

/-!
# End-to-end pipeline example: trivial edge coloring via guarded recursion

This file builds a complete WordRAM program `trivialProg` that reads `encodeGraph n es` with
`readEdges`, fills edge colors `1, …, m` using a guarded recursive procedure `fillColors` that
halves the edge range, and writes the output to memory address `0` with `writeOutput`.

It proves:

* `fillColors_meets`, `fillColors_meetsO`: the guarded recursive procedure fills the range
  `[lo, hi)` with `lo + 1, …, hi` in `O(hi - lo)` time;
* `trivialProg_isGuarded`: the linked program satisfies `Program.IsGuarded`;
* `trivialMain_meets` and `trivialProg_coins_linear`: at `linearWordSize c (encodeGraph n es)`
  for any `c ≥ 2`, `trivialProg` outputs `List.range' 1 es.length` in `O(m)` time with
  probability `1`;
* `exists_trivialEdgeColoring`: `List.range' 1 es.length` is a valid `m`-edge coloring of `G`
  when `IsEdgeList G es`;
* `trivialEdgeColoringStatement`: applies `WordRAM.derec_linear trivialProg
  trivialProg_isGuarded` to obtain a non-recursive program satisfying
  `TrivialEdgeColoringStatement`, which has the exact shape of `EdgeColoringStatement` with
  `m` colors and `K * (m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

namespace Vizing

/-! ### Arithmetic and list helpers -/

/-- `2 ^ ⌈log₂ m⌉ ≤ 2 * m + 1` for every `m`, so `2 * m + 2` (the length of `encodeGraph`)
always suffices as the initial guard counter. -/
theorem pow_clog_two_le_two_mul_add_one (m : ℕ) : 2 ^ Nat.clog 2 m ≤ 2 * m + 1 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · have hpos : 1 ≤ Nat.clog 2 m := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
      rw [h0, pow_zero] at hle
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self one_lt_two (by omega)
    have heq : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega

/-- Halving `ctr` preserves `2 ^ ⌈log₂ k⌉ ≤ ctr` for both halves of `k ≥ 2`. -/
theorem pow_clog_two_div_two {k ctr : ℕ} (hk : 2 ≤ k) (hctr : 2 ^ Nat.clog 2 k ≤ ctr) :
    2 ^ Nat.clog 2 (k / 2) ≤ ctr / 2 ∧ 2 ^ Nat.clog 2 (k - k / 2) ≤ ctr / 2 := by
  have hclog : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 := by
    have h := Nat.clog_of_two_le one_lt_two hk
    simpa [show k + 2 - 1 = k + 1 by omega] using h
  have hhalf : k - k / 2 = (k + 1) / 2 := by omega
  have hle_left : k / 2 ≤ (k + 1) / 2 := by omega
  have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ Nat.clog 2 ((k + 1) / 2) := by
    rw [hclog, pow_succ, mul_comm]
  have hright : 2 ^ Nat.clog 2 (k - k / 2) ≤ ctr / 2 := by
    rw [hhalf]
    omega
  have hleft : 2 ^ Nat.clog 2 (k / 2) ≤ ctr / 2 := by
    have hmono : Nat.clog 2 (k / 2) ≤ Nat.clog 2 (k - k / 2) := by
      rw [hhalf]
      exact Nat.clog_mono_right 2 hle_left
    exact le_trans (Nat.pow_le_pow_right (by omega) hmono) hright
  exact ⟨hleft, hright⟩

/-- Split a list assertion over `[colArr + lo, colArr + hi)` at `mid`. -/
theorem list_split_mid {colArr lo mid hi : ℕ} {xs : List ℕ}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) (hlen : xs.length = hi - lo) :
    Assn.list (colArr + lo) xs =
      Assn.list (colArr + lo) (xs.take (mid - lo)) *
        Assn.list (colArr + mid) (xs.drop (mid - lo)) := by
  conv_lhs => rw [← List.take_append_drop (mid - lo) xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left (by omega),
    show colArr + lo + (mid - lo) = colArr + mid by omega]

/-- Rejoin two adjacent `List.range'` assertions into one. -/
theorem list_join_range' {colArr lo mid hi : ℕ} (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    Assn.list (colArr + lo) (List.range' (lo + 1) (mid - lo)) *
        Assn.list (colArr + mid) (List.range' (mid + 1) (hi - mid)) =
      Assn.list (colArr + lo) (List.range' (lo + 1) (hi - lo)) := by
  have hcat : List.range' (lo + 1) (mid - lo) ++ List.range' (mid + 1) (hi - mid) =
      List.range' (lo + 1) (hi - lo) := by
    rw [show mid + 1 = (lo + 1) + 1 * (mid - lo) by omega, List.range'_append,
      show mid - lo + (hi - mid) = hi - lo by omega]
  rw [← hcat, Assn.list_append, List.length_range',
    show colArr + lo + (mid - lo) = colArr + mid by omega]

/-- Allocate three contiguous scratch arrays of length `m` from free memory starting at `h`. -/
theorem free_split_three {h m r : ℕ} (hr : 3 * m ≤ r) :
    Assn.free h r =
      Assn.list h (List.replicate m 0) *
      Assn.list (h + m) (List.replicate m 0) *
      Assn.list (h + m + m) (List.replicate m 0) *
      Assn.free (h + m + m + m) (r - 3 * m) := by
  have hr1 : r = m + (m + (m + (r - 3 * m))) := by omega
  conv_lhs => rw [hr1]
  rw [Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [mul_assoc]

/-! ### Trivial edge coloring validity -/

/-- If `es` is an edge list of `G`, then `G.edgeFinset.card = es.length`. -/
theorem card_edgeFinset_of_isEdgeList {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hG : IsEdgeList G es) :
    G.edgeFinset.card = es.length := by
  let L : List (Sym2 (Fin n)) := es.map fun e => s(e.1, e.2)
  have hfin : G.edgeFinset = L.toFinset := by
    ext x
    simp only [SimpleGraph.mem_edgeFinset, List.mem_toFinset]
    exact hG.2 x
  rw [hfin, List.toFinset_card_of_nodup hG.1, List.length_map]

/-- Giving edge `i` of `es` color `i + 1` yields a valid `m`-edge coloring of `G`. -/
theorem exists_trivialEdgeColoring {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hG : IsEdgeList G es) :
    ∃ χ : Sym2 (Fin n) → ℕ,
      IsEdgeColoring G G.edgeFinset.card χ ∧
      List.range' 1 es.length = es.map fun e => χ s(e.1, e.2) := by
  let L : List (Sym2 (Fin n)) := es.map fun e => s(e.1, e.2)
  let χ : Sym2 (Fin n) → ℕ := fun e => L.idxOf e + 1
  have hcard : G.edgeFinset.card = es.length := card_edgeFinset_of_isEdgeList hG
  refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    have hmem : e ∈ L := (hG.2 e).mp he
    have hlt : L.idxOf e < L.length := List.idxOf_lt_length_iff.mpr hmem
    have hlen : L.length = es.length := List.length_map ..
    simp only [χ]
    omega
  · intro e he f hf hne _ hcol
    have heL : e ∈ L := (hG.2 e).mp he
    have hfL : f ∈ L := (hG.2 f).mp hf
    have hidx : L.idxOf e = L.idxOf f := by simp only [χ] at hcol; omega
    have heq : e = f := by
      have h1 : L[L.idxOf e]'(List.idxOf_lt_length_iff.mpr heL) = e := List.getElem_idxOf _
      have h2 : L[L.idxOf f]'(List.idxOf_lt_length_iff.mpr hfL) = f := List.getElem_idxOf _
      rw [← h1, ← h2]
      simp [hidx]
    exact hne heq
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < es.length := by simpa using hi
    have hidx : L.idxOf s(es[i].1, es[i].2) = i := by
      have hiL : i < L.length := by simp [L, hi']
      have hget : L[i]'hiL = s(es[i].1, es[i].2) := by simp [L]
      rw [← hget]
      exact hG.1.idxOf_getElem i hiL
    rw [List.getElem_range', List.getElem_map]
    dsimp only [χ]
    rw [hidx]
    omega

/-! ### Guarded recursive procedure `fillColors` -/

/-- Fill `colArr[lo .. hi - 1]` with `lo + 1, …, hi` by halving the range, using guarded
recursion on counter register `0` (`ctr`). -/
wram_def fillColors (self : ℕ) (ctr, colArr, lo, hi) {
  if ctr {
    len := hi - lo
    if len < 1 {
      return 0
    }
    if len < 2 {
      mem[colArr + lo] := lo + 1
      return 0
    }
    mid := lo + len / 2
    r := self(ctr >>> 1, colArr, lo, mid)
    r := self(ctr >>> 1, colArr, mid, hi)
    return 0
  } else {
    while 1 {
      skip
    }
  }
}

/-- Exact linear cost bound of `fillColors` on a range of length `k`: `50` when `k = 0` and
`120 * k - 60` when `k ≥ 1` (at most `120 * k + 50` everywhere). -/
def fillColorsCost (k : ℕ) : ℕ :=
  if k = 0 then 50 else 120 * k - 60

theorem fillColorsCost_le (k : ℕ) : fillColorsCost k ≤ 120 * k + 50 := by
  unfold fillColorsCost
  split_ifs <;> omega

/-- Specification of `fillColors`: owns the slice `colArr + lo .. colArr + hi - 1` of length
`hi - lo` and requires the guard counter `ctr` to satisfy `2 ^ ⌈log₂ (hi - lo)⌉ ≤ ctr`; writes
`lo + 1, …, hi` into that slice and returns `0`. -/
def fillColorsSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, lo, hi) args => ⨆ (ctr : ℕ) (colArr : ℕ),
    ⌜args = [ctr, colArr, lo, hi] ∧ lo ≤ hi ∧ xs.length = hi - lo ∧
      2 ^ Nat.clog 2 (hi - lo) ≤ ctr ∧ 2 < 2 ^ w⌝ *
    Assn.list (colArr + lo) xs
  post := fun (_, lo, hi) args v => ⨆ (ctr : ℕ) (colArr : ℕ),
    ⌜args = [ctr, colArr, lo, hi] ∧ v = 0⌝ *
    Assn.list (colArr + lo) (List.range' (lo + 1) (hi - lo))

/-- `fillColors` meets `fillColorsSpec` within `fillColorsCost (hi - lo)` steps, respecting every
private memory region. -/
theorem fillColors_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (fillColors f)) :
    MeetsPriv w p f ((fillColorsSpec w).withCost fun x _ => fillColorsCost (x.2.2 - x.2.1)) := by
  refine meetsPriv_of_below (fun x _ => x.2.2 - x.2.1) hp fun isPriv N hN => ?_
  sep_enter ⟨xs, lo, hi⟩ with hlt hle hlen hctr hw2
  sep_words
  have hctr_pos : 0 < ctr := lt_of_lt_of_le (Nat.two_pow_pos _) hctr
  have hhi_lt : hi < 2 ^ w := by assumption
  -- `if ctr` automatically closes the `ctr = 0` branch since `0 < ctr`.
  sep_step
  sep_step
  sep_step
  · -- `len = 0` (`hi = lo`)
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    have h0 : hi - lo = 0 := by omega
    simp only [h0, fillColorsCost, ↓reduceIte, List.range'_zero]
    sep_run
  · -- `len ≠ 0`: step past `nop` (else branch of `if len < 1`), then split on `if len < 2`
    sep_step
    sep_step
    · -- `len = 1` (`hi = lo + 1`)
      have h1 : hi - lo = 1 := by omega
      have hcost1 : fillColorsCost (hi - lo) = 60 := by
        simp [fillColorsCost, h1]
      have hxs_len : xs.length = 1 := by omega
      have hlo1 : lo + 1 < 2 ^ w := by omega
      rw [hcost1]
      sep_run
      have hset : xs.set 0 (lo + 1) = [lo + 1] := by
        rcases xs with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at hxs_len
        · rfl
        · simp at hxs_len
      simp [h1, hset]
    · -- `len ≥ 2`: step past `nop` (else branch of `if len < 2`), then split at `mid`
      sep_step
      have hk2 : 2 ≤ hi - lo := by omega
      have hdiv := pow_clog_two_div_two hk2 hctr
      have hshr : ctr >>> 1 = ctr / 2 := Nat.shiftRight_eq_div_pow ctr 1
      set mid := lo + (hi - lo) / 2 with hmid_def
      have hlo_mid : lo ≤ mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      have hlen1 : mid - lo = (hi - lo) / 2 := by omega
      have hlen2 : hi - mid = (hi - lo) - (hi - lo) / 2 := by omega
      have hlt1 : mid - lo < N := by omega
      have hlt2 : hi - mid < N := by omega
      have hcost_eq : fillColorsCost (hi - lo) =
          fillColorsCost (mid - lo) + fillColorsCost (hi - mid) + 60 := by
        simp only [fillColorsCost]
        have h0 : hi - lo ≠ 0 := by omega
        have h1 : mid - lo ≠ 0 := by omega
        have h2 : hi - mid ≠ 0 := by omega
        simp only [h0, h1, h2, ↓reduceIte]
        omega
      sep_step
      sep_apply list_split_mid hlo_mid hmid_hi hlen
      have htake_len : (xs.take (mid - lo)).length = mid - lo := by simp; omega
      have hdrop_len : (xs.drop (mid - lo)).length = hi - mid := by simp; omega
      have hctr1 : 2 ^ Nat.clog 2 (mid - lo) ≤ ctr >>> 1 := by
        rw [hshr, hlen1]; exact hdiv.1
      have hctr2 : 2 ^ Nat.clog 2 (hi - mid) ≤ ctr >>> 1 := by
        rw [hshr, hlen2]; exact hdiv.2
      sep_step from (xs.take (mid - lo), lo, mid)
      sep_step from (xs.drop (mid - lo), mid, hi)
      sep_apply list_join_range' hlo_mid hmid_hi
      sep_run

/-- `fillColors` meets `fillColorsSpec` within `fillColorsCost (hi - lo)` steps. -/
theorem fillColors_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (fillColors f)) :
    Meets w p f ((fillColorsSpec w).withCost fun x _ => fillColorsCost (x.2.2 - x.2.1)) :=
  (fillColors_meetsPriv hp).meets

/-- `fillColors` runs in `O(hi - lo)` time, respecting every private memory region. -/
theorem fillColors_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (fillColors f)) :
    MeetsPrivO w p f (fillColorsSpec w) fun x _ => (x.2.2 - x.2.1) + 1 :=
  MeetsPrivO.of_meetsPriv (fillColors_meetsPriv hp) (by
    refine ⟨120, fun xa => ?_⟩
    dsimp only
    have := fillColorsCost_le (xa.1.2.2 - xa.1.2.1)
    omega)

/-- `fillColors` runs in `O(hi - lo)` time. -/
theorem fillColors_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (fillColors f)) :
    MeetsO w p f (fillColorsSpec w) fun x _ => (x.2.2 - x.2.1) + 1 :=
  (fillColors_meetsPrivO hp).meetsO

/-- The module providing `fillColors`. -/
def fillColorsMod : Module String :=
  ⟨[("fillColors", fun idx => fillColors (idx "fillColors"))]⟩

/-! ### The complete example program `trivialProg` -/

/-- Entry procedure of the example program: reads `encodeGraph n es` into edge arrays at
`len` and `len + m`, fills colors `1, …, m` into `len + 2 * m` via the guarded recursive
procedure `fillIdx`, writes the colors to memory starting at `0`, and returns `m`. -/
wram_def trivialMain (readIdx fillIdx outIdx : ℕ) (len) {
  m := mem[1]
  uArr := len
  vArr := len + m
  colArr := vArr + m
  nv := readIdx(0, uArr, vArr)
  r := fillIdx(len, colArr, 0, m)
  outLen := outIdx(colArr, m)
  return outLen
}

/-- The module providing `trivialMain`. -/
def trivialMainMod : Module String :=
  ⟨[("main", fun idx =>
      trivialMain (idx "readEdges") (idx "fillColors") (idx "writeOutput"))]⟩

/-- All modules of the example program, with `"main"` first (procedure `0`). -/
def trivialMods : List (Module String) :=
  [trivialMainMod, readEdgesMod, fillColorsMod, writeOutputMod]

/-- The linked example program (with guarded recursion in `fillColors`). -/
def trivialProg : Program := link trivialMods

theorem trivialProg_main :
    trivialProg.procs[0]? = some (trivialMain
      (linkIndex trivialMods "readEdges")
      (linkIndex trivialMods "fillColors")
      (linkIndex trivialMods "writeOutput")) :=
  (link_hasAt [] [readEdgesMod, fillColorsMod, writeOutputMod] trivialMainMod).head

theorem trivialProg_readEdges :
    trivialProg.procs[linkIndex trivialMods "readEdges"]? = some readEdges :=
  (link_placed (nodup_of_check (by decide)) (by unfold trivialMods; wram_module_mem) :
    readEdgesMod.Placed trivialProg (linkIndex trivialMods)).get (List.mem_cons_self ..)

theorem trivialProg_fillColors :
    trivialProg.procs[linkIndex trivialMods "fillColors"]? =
      some (fillColors (linkIndex trivialMods "fillColors")) :=
  (link_placed (nodup_of_check (by decide)) (by unfold trivialMods; wram_module_mem) :
    fillColorsMod.Placed trivialProg (linkIndex trivialMods)).get (List.mem_cons_self ..)

theorem trivialProg_writeOutput :
    trivialProg.procs[linkIndex trivialMods "writeOutput"]? = some writeOutput :=
  (link_placed (nodup_of_check (by decide)) (by unfold trivialMods; wram_module_mem) :
    writeOutputMod.Placed trivialProg (linkIndex trivialMods)).get (List.mem_cons_self ..)

/-- `trivialProg` has guarded recursion: `main` (rank `1`) calls `readEdges`, `fillColors`,
and `writeOutput` (all rank `0`), and `fillColors` is guarded on register `0` (`ctr`). -/
theorem trivialProg_isGuarded : trivialProg.IsGuarded := by
  refine ⟨fun f => if f = 0 then 1 else 0, fun f => if f = 2 then some 0 else none, ?_⟩
  intro f s hs
  have hprocs : trivialProg.procs =
      [trivialMain 1 2 3, readEdges, fillColors 2, writeOutput] := rfl
  rw [hprocs] at hs
  match f with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    refine ⟨fun g hg => Or.inl ?_, fun i hi => by simp at hi⟩
    simp only [trivialMain, Stmt.Calls, false_or, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    refine ⟨fun g hg => ?_, fun i hi => by simp at hi⟩
    simp only [readEdges, forRange, forUp, Stmt.Calls, or_false] at hg
  | 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    refine ⟨fun g hg => Or.inr ?_, fun i hi => ?_⟩
    · simp only [fillColors, Stmt.Calls, false_or, or_false] at hg
      rcases hg with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte, Option.some.injEq] at hi
      subst hi
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [Stmt.Writes]
      · simp [Stmt.HalvesAt]
  | 3 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    refine ⟨fun g hg => ?_, fun i hi => by simp at hi⟩
    simp only [writeOutput, forRange, forUp, Stmt.Calls, or_false] at hg
  | f + 4 =>
    simp at hs

/-! ### Correctness of `trivialProg` at `linearWordSize` -/

/-- Structured graph input `(n, es)` for `entrySpecFor`. -/
abbrev GraphInput := Σ n : ℕ, List (Fin n × Fin n)

/-- Procedure `0` of `trivialProg` meets `entrySpecFor` whenever the scratch space `5 * m + 2`
fits below `2 ^ w`, running in at most `190 * m + 140` steps and respecting every private memory
region. -/
theorem trivialMain_meetsPriv {w : ℕ} :
    MeetsPriv w trivialProg 0
      (entrySpecFor w (fun x : GraphInput => encodeGraph x.1 x.2)
        (fun x => 5 * x.2.length + 2 < 2 ^ w ∧ 4 < 2 ^ w)
        (fun x => 190 * x.2.length + 140)
        (fun x out => out = List.range' 1 x.2.length)) := by
  intro isPriv
  have hread := readEdges_meetsPriv (w := w) trivialProg_readEdges isPriv
  have hfill := fillColors_meetsPriv (w := w) trivialProg_fillColors isPriv
  have hout := writeOutput_meetsPriv (w := w) trivialProg_writeOutput isPriv
  have hp := trivialProg_main
  sep_enter ⟨nv, es⟩ with hspace hw4
  let m₀ := es.length
  have hlen_enc : (encodeGraph nv es).length = 2 * m₀ + 2 := length_encodeGraph nv es
  have hrem : 3 * m₀ ≤ 2 ^ w - (encodeGraph nv es).length := by omega
  have h2lt : 2 < 2 ^ w := by omega
  have h1lt : 1 < 2 ^ w := by omega
  -- Carve the three scratch arrays (`uArr`, `vArr`, `colArr`) out of free memory.
  sep_apply free_split_three (h := (encodeGraph nv es).length) (m := m₀) hrem
  -- Step through `m := mem[1]`, `uArr := len`, `vArr := len + m`, `colArr := vArr + m`.
  sep_step
  have hm1 : (encodeGraph nv es)[1]'(by simp) = m₀ := rfl
  rw [hm1] at hm
  rcases hm.symm with rfl
  sep_step
  sep_step
  sep_step
  -- Call `readEdges(0, uArr, vArr)`.
  sep_step from ⟨nv, es, List.replicate m₀ 0, List.replicate m₀ 0⟩
  -- Call `fillColors(len, colArr, 0, m)`.
  have hctr : 2 ^ Nat.clog 2 (m₀ - 0) ≤ (encodeGraph nv es).length := by
    simp only [Nat.sub_zero]
    have h1 := pow_clog_two_le_two_mul_add_one m₀
    omega
  have hfill_cost : fillColorsCost (m₀ - 0) ≤ 120 * m₀ + 50 := by
    simpa using fillColorsCost_le m₀
  sep_step from (List.replicate m₀ 0, 0, m₀)
  -- Split `Assn.list 0 (encodeGraph nv es)` so the first `m` cells form the output buffer.
  sep_apply list_encodeGraph_split_output nv es
  have htake_len : ((encodeGraph nv es).take m₀).length = m₀ := by
    simp [hlen_enc]; omega
  -- Call `writeOutput(colArr, m)` and return `outLen`.
  sep_step from (List.range' (0 + 1) (m₀ - 0), (encodeGraph nv es).take m₀)
  sep_run

/-- Procedure `0` of `trivialProg` meets `entrySpecFor` whenever the scratch space `5 * m + 2`
fits below `2 ^ w`, running in at most `190 * m + 140` steps. -/
theorem trivialMain_meets {w : ℕ} :
    Meets w trivialProg 0
      (entrySpecFor w (fun x : GraphInput => encodeGraph x.1 x.2)
        (fun x => 5 * x.2.length + 2 < 2 ^ w ∧ 4 < 2 ^ w)
        (fun x => 190 * x.2.length + 140)
        (fun x out => out = List.range' 1 x.2.length)) :=
  trivialMain_meetsPriv.meets

/-- At `linearWordSize c (encodeGraph n es)` for any `c ≥ 2`, `trivialProg` halts with
`List.range' 1 es.length` in at most `190 * es.length + 142` steps with probability `1`. -/
theorem trivialProg_coins_linear {c : ℕ} (hc : 2 ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    coins {ω | ∃ out cost,
      RunsTo (linearWordSize c (encodeGraph n es)) trivialProg (encodeGraph n es) ω out cost ∧
      out = List.range' 1 es.length ∧ cost ≤ 190 * es.length + 142} = 1 := by
  have h2c : 4 ≤ 2 ^ c := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hc)
  have hspace : 5 * es.length + 2 < 2 ^ linearWordSize c (encodeGraph n es) := by
    simpa using linear_budget_lt_two_pow_linearWordSize (c := c) (A := 0) (B := 5) (C := 2)
      (by omega) (by omega) (by omega) n es
  have hw4 : 4 < 2 ^ linearWordSize c (encodeGraph n es) :=
    four_lt_two_pow_linearWordSize_encodeGraph c n es
  exact coins_eq_one_of_meets_entryFor
    (w := linearWordSize c (encodeGraph n es)) (x := (⟨n, es⟩ : GraphInput))
    trivialMain_meets ⟨hspace, hw4⟩
    (length_lt_two_pow_linearWordSize c (encodeGraph n es))
    (fun _ hv => lt_two_pow_linearWordSize_of_mem c hv)

/-! ### Statement of the shape of `EdgeColoringStatement` -/

/-- Statement of the shape of `EdgeColoringStatement` for the trivial `m`-edge coloring in
`O(m)` time and linear space. -/
def TrivialEdgeColoringStatement : Prop :=
  ∃ c : ℕ, ∃ P : Program, P.IsNonRecursive ∧ ∀ d : ℕ, ∃ K : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
      IsEdgeList G es →
        1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
          coins (ColorsWithin (linearWordSize c (encodeGraph n es)) P G es G.edgeFinset.card
            (K * (G.edgeFinset.card + 1)))

/-- **End-to-end pipeline theorem**: compiles `trivialProg` via `WordRAM.derec_linear` into a
non-recursive program meeting `TrivialEdgeColoringStatement` at `linearWordSize`. -/
theorem trivialEdgeColoringStatement : TrivialEdgeColoringStatement := by
  obtain ⟨H, hH, A, B, C, W, hlin⟩ := WordRAM.derec_linear trivialProg trivialProg_isGuarded
  let c0 := max 2 W
  refine ⟨c0 + 1, H, hH, fun _ => ⟨190 * A + 3 * B + C + 142 * A + 2 * B, ?_⟩⟩
  intro n G _ es hG
  have hcard : G.edgeFinset.card = es.length := card_edgeFinset_of_isEdgeList hG
  have hcol := exists_trivialEdgeColoring hG
  let x := encodeGraph n es
  let E : List ℕ → ℕ → Prop := fun y k => y = List.range' 1 es.length ∧ k ≤ 190 * es.length + 142
  have h1 : coins {ω | ∃ y k, RunsTo (linearWordSize c0 x) trivialProg x ω y k ∧ E y k} = 1 :=
    trivialProg_coins_linear (le_max_left 2 W) n es
  have h2 := hlin c0 (le_max_right 2 W) x E
  have hmono :
      {ω | ∃ y k cost, RunsTo (linearWordSize (c0 + 1) x) H x ω y cost ∧ E y k ∧
        cost ≤ A * k + B * (x.length + y.length) + C} ⊆
      ColorsWithin (linearWordSize (c0 + 1) x) H G es G.edgeFinset.card
        ((190 * A + 3 * B + C + 142 * A + 2 * B) * (G.edgeFinset.card + 1)) := by
    rintro ω ⟨y, k, cost, hrun, ⟨rfl, hk⟩, hcost⟩
    refine ⟨List.range' 1 es.length, cost, hrun, hcol, ?_⟩
    have hxlen : x.length = 2 * es.length + 2 := length_encodeGraph n es
    have hylen : (List.range' 1 es.length).length = es.length := List.length_range'
    rw [hxlen, hylen] at hcost
    rw [hcard]
    have hmul : A * k ≤ A * (190 * es.length + 142) := Nat.mul_le_mul_left A hk
    have hB : B * (2 * es.length + 2 + es.length) = B * (3 * es.length + 2) := by ring
    calc cost ≤ A * k + B * (2 * es.length + 2 + es.length) + C := hcost
      _ ≤ A * (190 * es.length + 142) + B * (3 * es.length + 2) + C := by omega
      _ ≤ (190 * A + 3 * B + C + 142 * A + 2 * B) * (es.length + 1) := by nlinarith
  calc 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ _)⁻¹
      ≤ 1 := tsub_le_self
    _ = coins {ω | ∃ y k, RunsTo (linearWordSize c0 x) trivialProg x ω y k ∧ E y k} := h1.symm
    _ ≤ coins {ω | ∃ y k cost, RunsTo (linearWordSize (c0 + 1) x) H x ω y cost ∧ E y k ∧
          cost ≤ A * k + B * (x.length + y.length) + C} := h2
    _ ≤ coins (ColorsWithin (linearWordSize (c0 + 1) x) H G es G.edgeFinset.card
          ((190 * A + 3 * B + C + 142 * A + 2 * B) * (G.edgeFinset.card + 1))) :=
        measure_mono hmono

end Vizing
