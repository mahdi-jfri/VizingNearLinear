module

public import Vizing.MSVAProg.Primitives

/-!
# Color-Scanning WordRAM Procedures (`setUsedInc`, `nextMissingColor`, `findCommonMissing`)

This file implements and verifies the `O(deg + κ)` missing-color procedures used by
`FirstVizingFan`, `NextVizingFan`, `FirstChain`, `NextChain`, and MSVA augmentation, using a
single reusable zeroed scratch array `used[0 .. κ]`:

* `setUsedInc (head, next, col, used, u, val)`: sets `used[c] := val` for every color `c` present
  on an edge incident to `u`, in `O(deg(u) + 1)` time.
* `nextMissingColor (setUsedP) (head, next, col, used, u, κ, afterC, skipC)`: returns the least
  color in `((G.miss κ φ u).erase skipC).filter (afterC < ·)` (or `0` if empty), restoring `used`
  to all zeros in `O(deg(u) + κ + 1)` time.
* `findCommonMissing (setUsedP) (head, next, col, used, u, v, κ)`: returns the least color in
  `G.miss κ φ u ∩ G.miss κ φ v` (or `0` if empty), matching `happyColor` and restoring `used` to
  all zeros in `O(deg(u) + deg(v) + κ + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### Pure `used`-array specification helpers -/

/-- The `used` array after setting `used[c] := val` for every color `c ∈ 1..κ` present on an
edge incident to `u` under `φ`. -/
def setUsedResult {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (u : Fin n) (used : List ℕ) (val : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (κ + 1) =>
    if i.val ∈ Finset.Icc 1 κ ∧ i.val ∉ (EdgeGraph.ofEdgeList es hloop).miss κ φ u then val
    else used.getD i.val 0

@[simp, sep_len] theorem length_setUsedResult {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : IsLoopless es) (κ : ℕ) (φ : Fin es.length → Option ℕ) (u : Fin n)
    (used : List ℕ) (val : ℕ) :
    (setUsedResult hloop κ φ u used val).length = κ + 1 := by
  simp [setUsedResult]

theorem setUsedResult_getElem {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (u : Fin n) (used : List ℕ) (val : ℕ)
    {c : ℕ} (_hc : c < κ + 1) {h : c < (setUsedResult hloop κ φ u used val).length} :
    (setUsedResult hloop κ φ u used val)[c]'h =
      if c ∈ Finset.Icc 1 κ ∧ c ∉ (EdgeGraph.ofEdgeList es hloop).miss κ φ u then val
      else used.getD c 0 := by
  simp only [setUsedResult, List.getElem_ofFn]

theorem setUsedResult_zero_after_one {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (u : Fin n) :
    setUsedResult hloop κ φ u (setUsedResult hloop κ φ u (List.replicate (κ + 1) 0) 1) 0 =
      List.replicate (κ + 1) 0 := by
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  have hc : c < κ + 1 := by simpa using hc₂
  rw [setUsedResult_getElem hloop κ φ u _ 0 hc, List.getElem_replicate]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp [hc]), setUsedResult_getElem hloop κ φ u _ 1 hc]
    simp only [h, ↓reduceIte, getD_replicate_zero]

theorem setUsedResult_two_zero_after_one {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : IsLoopless es) (κ : ℕ) (φ : Fin es.length → Option ℕ) (u v : Fin n) :
    setUsedResult hloop κ φ v
      (setUsedResult hloop κ φ u
        (setUsedResult hloop κ φ v
          (setUsedResult hloop κ φ u (List.replicate (κ + 1) 0) 1) 1) 0) 0 =
      List.replicate (κ + 1) 0 := by
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  have hc : c < κ + 1 := by simpa using hc₂
  rw [setUsedResult_getElem hloop κ φ v _ 0 hc, List.getElem_replicate]
  split_ifs with hv
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp [hc]), setUsedResult_getElem hloop κ φ u _ 0 hc]
    split_ifs with hu
    · rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hc]), setUsedResult_getElem hloop κ φ v _ 1 hc]
      simp only [hv, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp [hc]), setUsedResult_getElem hloop κ φ u _ 1 hc]
      simp only [hu, ↓reduceIte, getD_replicate_zero]

/-- Helper: `c ∉ G.miss κ φ u` for `c ∈ 1..κ` iff some half-edge in `u`'s chain has color `c`. -/
theorem not_mem_miss_iff_exists_half {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    {head next : List ℕ} (hG : GraphInc es head next)
    {κ : ℕ} {φ : Fin es.length → Option ℕ} {u : Fin n} {c : ℕ} (hc : c ∈ Finset.Icc 1 κ) :
    c ∉ (EdgeGraph.ofEdgeList es hloop).miss κ φ u ↔
      ∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
        ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c := by
  set G := EdgeGraph.ofEdgeList es hloop
  constructor
  · intro hnot
    obtain ⟨e, he_mem, hu_ends, he_col⟩ := EdgeGraph.exists_edge_of_not_mem_miss hc hnot
    have he_inc : e ∈ G.incident u := EdgeGraph.mem_incident.mpr ⟨he_mem, hu_ends⟩
    obtain ⟨x, hx_hb, hx_div⟩ := exists_mem_halfBucket_of_mem_incident hloop he_inc
    have hx_ch : x ∈ ppChain next (2 * es.length) (head.getD u.val 0) := by
      rwa [hG.chain_eq u.val u.isLt]
    refine ⟨x, hx_ch, by omega, ?_⟩
    have : (⟨x / 2, by omega⟩ : Fin es.length) = e := Fin.ext hx_div
    rwa [this]
  · rintro ⟨x, hx_ch, hx_lt, hcol⟩ hmiss
    have hx_hb : x ∈ halfBucket es (List.range es.length) (2 * es.length) u.val := by
      rwa [hG.chain_eq u.val u.isLt] at hx_ch
    obtain ⟨_, he_inc⟩ := mem_halfBucket_div2_mem_incident hloop hx_hb
    exact (EdgeGraph.mem_miss.mp hmiss).2 _ (EdgeGraph.mem_incident.mp he_inc).1
      (EdgeGraph.mem_incident.mp he_inc).2 hcol

/-- Value returned by `nextMissingColor`: minimum of `((G.miss κ φ u).erase skipC).filter (afterC < ·)`,
or `0` if empty. -/
def nextMissVal {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (u : Fin n) (afterC skipC : ℕ) : ℕ :=
  let S := (((EdgeGraph.ofEdgeList es hloop).miss κ φ u).erase skipC).filter (afterC < ·)
  if h : S.Nonempty then S.min' h else 0

/-- Value returned by `findCommonMissing`: minimum of `G.miss κ φ u ∩ G.miss κ φ v`, or `0` if empty. -/
def commonMissVal {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (u v : Fin n) : ℕ :=
  let S := (EdgeGraph.ofEdgeList es hloop).miss κ φ u ∩ (EdgeGraph.ofEdgeList es hloop).miss κ φ v
  if h : S.Nonempty then S.min' h else 0

theorem nextMissVal_skip_zero {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (u : Fin n) (afterC : ℕ) :
    nextMissVal hloop κ φ u afterC 0 =
      let S := ((EdgeGraph.ofEdgeList es hloop).miss κ φ u).filter (afterC < ·)
      if h : S.Nonempty then S.min' h else 0 := by
  unfold nextMissVal
  have h0 : 0 ∉ (EdgeGraph.ofEdgeList es hloop).miss κ φ u := fun hm => by
    have := (EdgeGraph.mem_miss.mp hm).1.1; omega
  rw [Finset.erase_eq_of_notMem h0]

/-! ### 1. `setUsedInc` -/

/-- Set `used[col[e]] := val` for every colored edge `e` incident to `u`. -/
wram_def setUsedInc (head, next, col, used, u, val) {
  h := mem[head + u]
  while h {
    h0 := h - 1
    e := h0 >>> 1
    ce := mem[col + e]
    if ce {
      mem[used + ce] := val
    } else {
      skip
    }
    h := mem[next + h0]
  }
  return 0
}

/-- Specification parameter for `setUsedInc`. -/
structure SetUsedArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  used : List ℕ
  u : Fin n
  val : ℕ

/-- Specification of `setUsedInc`. -/
def setUsedIncSpec (w : ℕ) : Spec SetUsedArg where
  pre := fun a args =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ),
      ⌜args = [headP, nextP, colP, usedP, a.u.val, a.val] ∧
        GraphInc a.es a.head a.next ∧
        (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ a.φ ∧
        a.used.length = a.κ + 1 ∧ 1 < 2 ^ w⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP a.used
  post := fun a args r =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ),
      ⌜args = [headP, nextP, colP, usedP, a.u.val, a.val] ∧ r = 0⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (setUsedResult a.hloop a.κ a.φ a.u a.used a.val)

/-- Explicit cost of `setUsedInc`: linear in `G.deg u`. -/
def setUsedIncCost (a : SetUsedArg) : ℕ :=
  45 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25

theorem setUsedInc_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some setUsedInc) :
    MeetsPriv w p f ((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a) := by
  intro isPriv
  classical
  sep_enter ⟨n, es, hloop, head, next, κ, φ, used, u, val⟩ with hG hφ hulen hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hhead_len : head.length = n := hG.head_len
  have hnext_len : next.length = 2 * es.length := hG.next_len
  have hu_lt : u.val < head.length := by wr_omega
  have hhd_le : head[u.val]'hu_lt ≤ 2 * es.length := by
    rw [← List.getD_eq_getElem _ _ hu_lt]; exact hG.head_le u.val u.isLt
  have hchain_len : (ppChain next (2 * es.length) (head[u.val]'hu_lt)).length = G.deg u := by
    rw [← List.getD_eq_getElem _ _ hu_lt]; exact hG.chain_length_eq_deg hloop u
  have hcost_eq : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, used, u, val⟩ = 45 * G.deg u + 25 := rfl
  sep_run
  -- Loop state: `(h, h0, e, ce, curUsed)`.
  sep_while
    (fun s : ℕ × ℕ × ℕ × ℕ × List ℕ =>
      let h := s.1
      let cur := s.2.2.2.2
      let rem := ppChain next (2 * es.length) h
      ⟨[headP, nextP, colP, usedP, u.val, val, h, s.2.1, s.2.2.1, s.2.2.2.1], (),
        h ≤ 2 * es.length ∧ cur.length = κ + 1 ∧
        (∀ x ∈ rem, x ∈ ppChain next (2 * es.length) (head.getD u.val 0)) ∧
        (∀ c, (hc : c < κ + 1) →
          cur.getD c 0 =
            if c ∈ Finset.Icc 1 κ ∧
                ∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
                  x ∉ rem ∧ ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c
            then val else used.getD c 0),
        45 * rem.length + 10,
        [Assn.list headP head, Assn.list nextP next, Assn.list colP (colList φ),
         Assn.list usedP cur]⟩)
    (fun s => s.1)
    from (head[u.val]'hu_lt, 0, 0, 0, used) with ⟨h, h0, e, ce, cur⟩
  · have hh1 : 1 ≤ h := by wr_omega
    have hrem_unfold : ppChain next (2 * es.length) h =
        (h - 1) :: ppChain next (2 * es.length) (next.getD (h - 1) 0) :=
      ppChain_unfold hG.next_dec hh1 hinv
    have hrem_len : (ppChain next (2 * es.length) h).length =
        (ppChain next (2 * es.length) (next.getD (h - 1) 0)).length + 1 := by
      rw [hrem_unfold, List.length_cons]
    have hh0_mem : h - 1 ∈ ppChain next (2 * es.length) (head.getD u.val 0) :=
      hinv_2 (h - 1) (by rw [hrem_unfold]; exact List.mem_cons_self)
    have hh0_hb : h - 1 ∈ halfBucket es (List.range es.length) (2 * es.length) u.val := by
      rwa [hG.chain_eq u.val u.isLt] at hh0_mem
    obtain ⟨he_lt, _⟩ := mem_halfBucket_div2_mem_incident hloop hh0_hb
    have hshift_eq : (h - 1) >>> 1 = (h - 1) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hce_le : (colList φ)[(h - 1) >>> 1]'(by rw [length_colList, hshift_eq]; exact he_lt) ≤ κ := by
      simp only [hshift_eq]; exact colList_le_kappa hφ he_lt
    have hnext_dec : next.getD (h - 1) 0 ≤ h - 1 := hG.next_dec (h - 1) (by wr_omega)
    have hnext_eq : next[h - 1]'(by wr_omega) = next.getD (h - 1) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hnd_rem : h - 1 ∉ ppChain next (2 * es.length) (next.getD (h - 1) 0) := fun hmem => by
      have hlt := ppChain_mem_lt hG.next_dec (by wr_omega) hmem
      omega
    sep_run
    -- Branch 1 (`ce_1 ≠ 0`): `cur` updated at `ce_1` to `val`, `h := next[h - 1]`.
    · rw [hnext_eq, hrem_len]; sep_omega
    · intro x hx
      rw [hnext_eq] at hx
      exact hinv_2 x (by rw [hrem_unfold]; exact List.mem_cons_of_mem _ hx)
    · intro c hc
      rw [hnext_eq]
      have hce_val : φ ⟨(h - 1) / 2, he_lt⟩ = some ce_1 := by
        rw [← colList_getElem_eq_pos_iff (by omega : 1 ≤ ce_1)]
        simpa [he_1, hshift_eq] using hce_1.symm
      by_cases hceq : c = ce_1
      · subst hceq
        rw [getD_set_self' (by wr_omega)]
        have hcIcc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr ⟨by omega, by rw [hce_1]; simpa [he_1] using hce_le⟩
        have hex : ∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
            x ∉ ppChain next (2 * es.length) (next.getD (h - 1) 0) ∧
              ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c :=
          ⟨h - 1, hh0_mem, hnd_rem, he_lt, hce_val⟩
        simp only [hcIcc, hex, and_self, ↓reduceIte]
      · rw [getD_set_ne' (Ne.symm hceq)]
        rw [hinv_3 c hc]
        have hiff : (∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
              x ∉ ppChain next (2 * es.length) h ∧ ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c) ↔
            (∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
              x ∉ ppChain next (2 * es.length) (next.getD (h - 1) 0) ∧
                ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c) := by
          constructor
          · rintro ⟨x, hx1, hxnot, hxlt, hxc⟩
            refine ⟨x, hx1, fun hm => hxnot (by rw [hrem_unfold]; exact List.mem_cons_of_mem _ hm),
              hxlt, hxc⟩
          · rintro ⟨x, hx1, hxnot, hxlt, hxc⟩
            refine ⟨x, hx1, fun hm => ?_, hxlt, hxc⟩
            rw [hrem_unfold, List.mem_cons] at hm
            rcases hm with rfl | htail
            · rw [hce_val] at hxc; exact hceq (Option.some.inj hxc).symm
            · exact hxnot htail
        simp only [hiff]; split_ifs <;> rfl
    -- Branch 2 (`ce_1 = 0`): `cur` unchanged, `h := next[h - 1]`.
    · rw [hnext_eq, hrem_len]; sep_omega
    · intro x hx
      rw [hnext_eq] at hx
      exact hinv_2 x (by rw [hrem_unfold]; exact List.mem_cons_of_mem _ hx)
    · intro c hc
      rw [hnext_eq, hinv_3 c hc]
      have hnone : φ ⟨(h - 1) / 2, he_lt⟩ = none := by
        rw [← colList_getElem_eq_zero_iff hφ]
        simpa [he_1, hshift_eq, hce_1] using hcond_1
      have hiff : (∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
            x ∉ ppChain next (2 * es.length) h ∧ ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c) ↔
          (∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
            x ∉ ppChain next (2 * es.length) (next.getD (h - 1) 0) ∧
              ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c) := by
        constructor
        · rintro ⟨x, hx1, hxnot, hxlt, hxc⟩
          refine ⟨x, hx1, fun hm => hxnot (by rw [hrem_unfold]; exact List.mem_cons_of_mem _ hm),
            hxlt, hxc⟩
        · rintro ⟨x, hx1, hxnot, hxlt, hxc⟩
          refine ⟨x, hx1, fun hm => ?_, hxlt, hxc⟩
          rw [hrem_unfold, List.mem_cons] at hm
          rcases hm with rfl | htail
          · rw [hnone] at hxc; cases hxc
          · exact hxnot htail
      simp only [hiff]; split_ifs <;> rfl
  · -- Exit: `h = 0`, prove `cur = setUsedResult hloop κ φ u used val`.
    sep_run
    refine List.ext_getElem (by simp [hinv_1]) fun c hc₁ hc₂ => ?_
    have hc : c < κ + 1 := by simpa using hc₂
    rw [← List.getD_eq_getElem _ _ hc₁, hinv_3 c hc, setUsedResult_getElem hloop κ φ u used val hc]
    by_cases hcIcc : c ∈ Finset.Icc 1 κ
    · simp only [hcIcc, true_and, ppChain_zero, List.not_mem_nil, not_false_eq_true,
        not_mem_miss_iff_exists_half hloop hG hcIcc]
    · simp only [hcIcc, false_and, ↓reduceIte]
  · -- Entry:
    have hhd_getD : head[u.val]'hu_lt = head.getD u.val 0 := (List.getD_eq_getElem _ _ hu_lt).symm
    intro c hc
    have hnot : ¬ (c ∈ Finset.Icc 1 κ ∧
        ∃ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
          x ∉ ppChain next (2 * es.length) (head[u.val]'hu_lt) ∧
            ∃ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ = some c) := by
      rintro ⟨_, x, hx, hxnot, _⟩
      exact hxnot (by rw [hhd_getD]; exact hx)
    simp only [hnot, ↓reduceIte]

theorem setUsedInc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some setUsedInc) :
    Meets w p f ((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a) :=
  (setUsedInc_meetsPriv hp).meets

/-! ### 2. `nextMissingColor` -/

/-- Return the smallest color `c ∈ (afterC, κ]` missing at `u` and different from `skipC`
(or `0` if none exists), using and restoring the zeroed scratch array `used[0 .. κ]`. -/
wram_def nextMissingColor (setUsedP : ℕ) (head, next, col, used, u, κ, afterC, skipC) {
  r := setUsedP(head, next, col, used, u, 1)
  c := afterC + 1
  lim := κ + 1
  ans := 0
  while c < lim {
    if c == skipC {
      c := c + 1
    } else {
      uval := mem[used + c]
      if uval == 0 {
        ans := c
        c := lim
      } else {
        c := c + 1
      }
    }
  }
  r := setUsedP(head, next, col, used, u, 0)
  return ans
}

/-- Specification parameter for `nextMissingColor`. -/
structure NextMissArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  u : Fin n
  afterC : ℕ
  skipC : ℕ

/-- Specification of `nextMissingColor`. -/
def nextMissingColorSpec (w : ℕ) : Spec NextMissArg where
  pre := fun a args =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ),
      ⌜args = [headP, nextP, colP, usedP, a.u.val, a.κ, a.afterC, a.skipC] ∧
        GraphInc a.es a.head a.next ∧
        (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ a.φ ∧
        a.afterC ≤ a.κ ∧ a.κ + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0)
  post := fun a args r =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ),
      ⌜args = [headP, nextP, colP, usedP, a.u.val, a.κ, a.afterC, a.skipC] ∧
        r = nextMissVal a.hloop a.κ a.φ a.u a.afterC a.skipC⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0)

/-- Explicit cost of `nextMissingColor`: `O(deg(u) + κ + 1)`. -/
def nextMissingColorCost (a : NextMissArg) : ℕ :=
  90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120

private theorem nextMissingColor_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f setUsedP : ℕ}
    (hp : p.procs[f]? = some (nextMissingColor setUsedP))
    (hset : OMeets (Oracle.priv isPriv) w p setUsedP
      (((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((nextMissingColorSpec w).withCost fun a _ => nextMissingColorCost a).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, κ, φ, u, afterC, skipC⟩ with hG hφ hafter hκw hw
  set G := EdgeGraph.ofEdgeList es hloop
  set S := ((G.miss κ φ u).erase skipC).filter (afterC < ·)
  set used1 := setUsedResult hloop κ φ u (List.replicate (κ + 1) 0) 1
  have hcost_eq : nextMissingColorCost ⟨n, es, hloop, head, next, κ, φ, u, afterC, skipC⟩ =
      90 * G.deg u + 35 * κ + 120 := rfl
  have hset1_cost : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, List.replicate (κ + 1) 0, u, 1⟩ =
      45 * G.deg u + 25 := rfl
  have hset0_cost : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, used1, u, 0⟩ =
      45 * G.deg u + 25 := rfl
  have hused1_len : used1.length = κ + 1 := length_setUsedResult hloop κ φ u _ 1
  have hused1_zero : ∀ c, (hc1 : 1 ≤ c) → (hcκ : c ≤ κ) →
      (used1[c]'(by rw [hused1_len]; omega) = 0 ↔ c ∈ G.miss κ φ u) := by
    intro c hc1 hcκ
    rw [setUsedResult_getElem hloop κ φ u _ 1 (by omega)]
    have hcIcc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr ⟨hc1, hcκ⟩
    by_cases hm : c ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ u
    · simp only [hcIcc, hm, not_true_eq_false, and_false, ↓reduceIte, getD_replicate_zero]
      exact ⟨fun _ => hm, fun _ => trivial⟩
    · simp only [hcIcc, hm, not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hm⟩
  sep_step from ⟨n, es, hloop, head, next, κ, φ, List.replicate (κ + 1) 0, u, 1⟩
  sep_run
  sep_while
    (fun s : ℕ × ℕ × ℕ =>
      let c := s.1
      let ans := s.2.1
      ⟨[headP, nextP, colP, usedP, u.val, κ, afterC, skipC, 0, c, κ + 1, ans, s.2.2], (),
        afterC + 1 ≤ c ∧ c ≤ κ + 1 ∧
        (ans = 0 → ∀ x ∈ S, c ≤ x) ∧
        (ans ≠ 0 → c = κ + 1 ∧ ∃ hne : S.Nonempty, ans = S.min' hne),
        35 * (κ + 1 - c) + 45 * G.deg u + 50,
        [Assn.list headP head, Assn.list nextP next, Assn.list colP (colList φ),
         Assn.list usedP used1]⟩)
    (fun s => κ + 1 - s.1)
    from (afterC + 1, 0, 0) with ⟨c, ans, uval⟩
  · have hc_le : c ≤ κ := by wr_omega
    have hc1 : 1 ≤ c := by wr_omega
    have hans0 : ans = 0 := by
      by_contra hne
      have := (hinv_3 hne).1
      wr_omega
    sep_run
    -- Branch 1 (`c == skipC`): `c := c + 1`.
    · intro ha0 x hx
      have hge := hinv_2 ha0 x hx
      have hne : x ≠ c := by
        have hx' := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
        wr_omega
      wr_omega
    -- Branch 2 (`c ≠ skipC ∧ used1[c] == 0`): found `ans := c`, `c := κ + 1`.
    · intro _
      have hc_miss : c ∈ G.miss κ φ u := (hused1_zero c hc1 hc_le).mp (by simpa using hcond_2)
      have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hcond_1, hc_miss⟩, by wr_omega⟩
      have hne : S.Nonempty := ⟨c, hc_mem⟩
      refine ⟨rfl, hne, le_antisymm ?_ (Finset.min'_le S c hc_mem)⟩
      exact Finset.le_min' S hne c fun x hx => hinv_2 hans0 x hx
    -- Branch 3 (`c ≠ skipC ∧ used1[c] ≠ 0`): `c := c + 1`.
    · intro ha0 x hx
      have hge := hinv_2 ha0 x hx
      have hc_not : c ∉ G.miss κ φ u := fun hm =>
        hcond_2 (by simpa using (hused1_zero c hc1 hc_le).mpr hm)
      have hne : x ≠ c := fun hxc => hc_not (hxc ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2)
      wr_omega
  · have hc_eq : c = κ + 1 := by wr_omega
    subst hc_eq
    sep_step from ⟨n, es, hloop, head, next, κ, φ, used1, u, 0⟩
    sep_run
    · exact setUsedResult_zero_after_one hloop κ φ u
    · by_cases hans0 : ans = 0
      · subst hans0
        have hempty : ¬ S.Nonempty := fun ⟨x, hx⟩ => by
          have h1 := hinv_2 rfl x hx
          have h2 := (EdgeGraph.mem_miss.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2).1.2
          wr_omega
        unfold nextMissVal; dsimp only
        split_ifs with hne
        · exact absurd hne hempty
        · rfl
      · obtain ⟨_, hne, rfl⟩ := hinv_3 hans0
        unfold nextMissVal; dsimp only
        split_ifs with hne'
        · rfl
        · exact absurd hne hne'
  · intro _ x hx
    have hgt := (Finset.mem_filter.mp hx).2
    wr_omega

theorem nextMissingColor_meetsPriv {w : ℕ} {p : Program} {f setUsedP : ℕ}
    (hp : p.procs[f]? = some (nextMissingColor setUsedP))
    (hset : MeetsPriv w p setUsedP ((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a)) :
    MeetsPriv w p f ((nextMissingColorSpec w).withCost fun a _ => nextMissingColorCost a) :=
  fun isPriv => nextMissingColor_omeets isPriv hp (hset isPriv)

theorem nextMissingColor_meets {w : ℕ} {p : Program} {f setUsedP : ℕ}
    (hp : p.procs[f]? = some (nextMissingColor setUsedP))
    (hset : Meets w p setUsedP ((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a)) :
    Meets w p f ((nextMissingColorSpec w).withCost fun a _ => nextMissingColorCost a) :=
  meets_iff_omeets_none.mpr <|
    nextMissingColor_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hset)

/-! ### 3. `findCommonMissing` -/

/-- Return the smallest color `c ∈ 1..κ` missing at both `u` and `v` (or `0` if none exists),
matching `happyColor` and restoring the zeroed scratch array `used[0 .. κ]`. -/
wram_def findCommonMissing (setUsedP : ℕ) (head, next, col, used, u, v, κ) {
  r := setUsedP(head, next, col, used, u, 1)
  r := setUsedP(head, next, col, used, v, 1)
  c := 1
  lim := κ + 1
  ans := 0
  while c < lim {
    uval := mem[used + c]
    if uval == 0 {
      ans := c
      c := lim
    } else {
      c := c + 1
    }
  }
  r := setUsedP(head, next, col, used, u, 0)
  r := setUsedP(head, next, col, used, v, 0)
  return ans
}

/-- Specification parameter for `findCommonMissing`. -/
structure CommonMissArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  u : Fin n
  v : Fin n

/-- Specification of `findCommonMissing`. -/
def findCommonMissingSpec (w : ℕ) : Spec CommonMissArg where
  pre := fun a args =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ),
      ⌜args = [headP, nextP, colP, usedP, a.u.val, a.v.val, a.κ] ∧
        GraphInc a.es a.head a.next ∧
        (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ a.φ ∧
        a.κ + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0)
  post := fun a args r =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ),
      ⌜args = [headP, nextP, colP, usedP, a.u.val, a.v.val, a.κ] ∧
        r = commonMissVal a.hloop a.κ a.φ a.u a.v⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0)

/-- Explicit cost of `findCommonMissing`: `O(deg(u) + deg(v) + κ + 1)`. -/
def findCommonMissingCost (a : CommonMissArg) : ℕ :=
  90 * ((EdgeGraph.ofEdgeList a.es a.hloop).deg a.u +
    (EdgeGraph.ofEdgeList a.es a.hloop).deg a.v) + 30 * a.κ + 170

private theorem findCommonMissing_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f setUsedP : ℕ}
    (hp : p.procs[f]? = some (findCommonMissing setUsedP))
    (hset : OMeets (Oracle.priv isPriv) w p setUsedP
      (((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((findCommonMissingSpec w).withCost fun a _ => findCommonMissingCost a).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, κ, φ, u, v⟩ with hG hφ hκw hw
  set G := EdgeGraph.ofEdgeList es hloop
  set S := G.miss κ φ u ∩ G.miss κ φ v
  set used1 := setUsedResult hloop κ φ u (List.replicate (κ + 1) 0) 1
  set used2 := setUsedResult hloop κ φ v used1 1
  set used3 := setUsedResult hloop κ φ u used2 0
  have hcost_eq : findCommonMissingCost ⟨n, es, hloop, head, next, κ, φ, u, v⟩ =
      90 * (G.deg u + G.deg v) + 30 * κ + 170 := rfl
  have hc1 : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, List.replicate (κ + 1) 0, u, 1⟩ =
      45 * G.deg u + 25 := rfl
  have hc2 : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, used1, v, 1⟩ =
      45 * G.deg v + 25 := rfl
  have hc3 : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, used2, u, 0⟩ =
      45 * G.deg u + 25 := rfl
  have hc4 : setUsedIncCost ⟨n, es, hloop, head, next, κ, φ, used3, v, 0⟩ =
      45 * G.deg v + 25 := rfl
  have hused1_len : used1.length = κ + 1 := length_setUsedResult hloop κ φ u _ 1
  have hused2_len : used2.length = κ + 1 := length_setUsedResult hloop κ φ v used1 1
  have hused3_len : used3.length = κ + 1 := length_setUsedResult hloop κ φ u used2 0
  have hused2_zero : ∀ c, (hc1' : 1 ≤ c) → (hcκ : c ≤ κ) →
      (used2[c]'(by rw [hused2_len]; omega) = 0 ↔ c ∈ S) := by
    intro c hc1' hcκ
    have hc_lt : c < κ + 1 := by omega
    rw [setUsedResult_getElem hloop κ φ v used1 1 hc_lt]
    have hcIcc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr ⟨hc1', hcκ⟩
    by_cases hmv : c ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ v
    · simp only [hcIcc, hmv, not_true_eq_false, and_false, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [hused1_len]; exact hc_lt),
        setUsedResult_getElem hloop κ φ u _ 1 hc_lt]
      by_cases hmu : c ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ u
      · simp only [hcIcc, hmu, not_true_eq_false, and_false, ↓reduceIte, getD_replicate_zero]
        exact ⟨fun _ => Finset.mem_inter.mpr ⟨hmu, hmv⟩, fun _ => trivial⟩
      · simp only [hcIcc, hmu, not_false_eq_true, and_self, ↓reduceIte]
        exact ⟨fun h => absurd h (by decide), fun hm => absurd (Finset.mem_inter.mp hm).1 hmu⟩
    · simp only [hcIcc, hmv, not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun hm => absurd (Finset.mem_inter.mp hm).2 hmv⟩
  sep_step from ⟨n, es, hloop, head, next, κ, φ, List.replicate (κ + 1) 0, u, 1⟩
  sep_step from ⟨n, es, hloop, head, next, κ, φ, used1, v, 1⟩
  sep_run
  sep_while
    (fun s : ℕ × ℕ × ℕ =>
      let c := s.1
      let ans := s.2.1
      ⟨[headP, nextP, colP, usedP, u.val, v.val, κ, 0, c, κ + 1, ans, s.2.2], (),
        1 ≤ c ∧ c ≤ κ + 1 ∧
        (ans = 0 → ∀ x ∈ S, c ≤ x) ∧
        (ans ≠ 0 → c = κ + 1 ∧ ∃ hne : S.Nonempty, ans = S.min' hne),
        30 * (κ + 1 - c) + 45 * (G.deg u + G.deg v) + 80,
        [Assn.list headP head, Assn.list nextP next, Assn.list colP (colList φ),
         Assn.list usedP used2]⟩)
    (fun s => κ + 1 - s.1)
    from (1, 0, 0) with ⟨c, ans, uval⟩
  · have hc_le : c ≤ κ := by wr_omega
    have hans0 : ans = 0 := by
      by_contra hne
      have := (hinv_3 hne).1
      wr_omega
    sep_run
    -- Found: `used2[c] == 0`.
    · intro _
      have hc_mem : c ∈ S := (hused2_zero c hinv hc_le).mp (by simpa using hcond_1)
      have hne : S.Nonempty := ⟨c, hc_mem⟩
      refine ⟨rfl, hne, le_antisymm ?_ (Finset.min'_le S c hc_mem)⟩
      exact Finset.le_min' S hne c fun x hx => hinv_2 hans0 x hx
    -- Not found: `used2[c] ≠ 0`.
    · intro ha0 x hx
      have hge := hinv_2 ha0 x hx
      have hc_not : c ∉ S := fun hm =>
        hcond_1 (by simpa using (hused2_zero c hinv hc_le).mpr hm)
      have hne : x ≠ c := fun hxc => hc_not (hxc ▸ hx)
      wr_omega
  · have hc_eq : c = κ + 1 := by wr_omega
    subst hc_eq
    sep_step from ⟨n, es, hloop, head, next, κ, φ, used2, u, 0⟩
    sep_step from ⟨n, es, hloop, head, next, κ, φ, used3, v, 0⟩
    sep_run
    · exact setUsedResult_two_zero_after_one hloop κ φ u v
    · by_cases hans0 : ans = 0
      · subst hans0
        have hempty : ¬ S.Nonempty := fun ⟨x, hx⟩ => by
          have h1 := hinv_2 rfl x hx
          have h2 := (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp hx).1).1.2
          wr_omega
        unfold commonMissVal; dsimp only
        split_ifs with hne
        · exact absurd hne hempty
        · rfl
      · obtain ⟨_, hne, rfl⟩ := hinv_3 hans0
        unfold commonMissVal; dsimp only
        split_ifs with hne'
        · rfl
        · exact absurd hne hne'
  · intro _ x hx
    exact (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp hx).1).1.1

theorem findCommonMissing_meetsPriv {w : ℕ} {p : Program} {f setUsedP : ℕ}
    (hp : p.procs[f]? = some (findCommonMissing setUsedP))
    (hset : MeetsPriv w p setUsedP ((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a)) :
    MeetsPriv w p f ((findCommonMissingSpec w).withCost fun a _ => findCommonMissingCost a) :=
  fun isPriv => findCommonMissing_omeets isPriv hp (hset isPriv)

theorem findCommonMissing_meets {w : ℕ} {p : Program} {f setUsedP : ℕ}
    (hp : p.procs[f]? = some (findCommonMissing setUsedP))
    (hset : Meets w p setUsedP ((setUsedIncSpec w).withCost fun a _ => setUsedIncCost a)) :
    Meets w p f ((findCommonMissingSpec w).withCost fun a _ => findCommonMissingCost a) :=
  meets_iff_omeets_none.mpr <|
    findCommonMissing_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hset)

end Vizing.MSVAProg
