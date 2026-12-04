module

public import Vizing.MSVAProg.GraphRep
public import Vizing.Prob.OracleGlue
public import WordRAM.Syntax
public import WordRAM.Sep.CostSpec

/-!
# Core WordRAM Primitives for MSVA (`otherEnd`, `findColorEdge`, `shift`, `unshift`)

This file implements and verifies four small deterministic WordRAM procedures used by the fan,
chain, and MSVA programs:

* `otherEndProg (edges, e, u)`: returns `(G.otherEnd hu).val` in `O(1)` time.
* `findColorEdge (head, next, col, u, c)`: scans `u`'s forward-star incidence list in
  `O(deg(u) + 1)` time and returns `e + 1` if `nbrEdge G φ u c = some e`, or `0` if `none`.
* `shiftChainProg (col, buf, len)`: updates `col` in place from `colList φ` to `colList (shift φ C)`
  in `O(|C| + 1)` time.
* `unshiftChainProg (col, buf, len)`: updates `col` in place from `colList φ` to
  `colList (shift φ C.reverse)` in `O(|C| + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### Helper lemmas for `nbrEdge` and `shiftPrefix` -/

/-- For a proper partial coloring `φ`, `nbrEdge G φ u c` equals `some e` iff `e ∈ G.incident u`
and `φ e = some c`. -/
theorem nbrEdge_eq_some_iff {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ : ℕ} {φ : Fin es.length → Option ℕ}
    (hφ : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    {u : Fin n} {c : ℕ} {e : Fin es.length} :
    nbrEdge (EdgeGraph.ofEdgeList es hloop) φ u c = some e ↔
      e ∈ (EdgeGraph.ofEdgeList es hloop).incident u ∧ φ e = some c := by
  set G := EdgeGraph.ofEdgeList es hloop
  constructor
  · intro h
    unfold nbrEdge at h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h
    rw [← h]
    exact hex.choose_spec
  · rintro ⟨he_inc, he_col⟩
    have hex : ∃ e' ∈ G.incident u, φ e' = some c := ⟨e, he_inc, he_col⟩
    unfold nbrEdge
    rw [dite_eq_left_of_eq_true (eq_true hex), Option.some.injEq]
    have hsp := hex.choose_spec
    exact hφ.eq_of_mem_ends_color (EdgeGraph.mem_incident.mp hsp.1).1
      (EdgeGraph.mem_incident.mp he_inc).1 (EdgeGraph.mem_incident.mp hsp.1).2
      (EdgeGraph.mem_incident.mp he_inc).2 hsp.2 he_col

theorem nbrEdge_eq_none_iff {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {φ : Fin es.length → Option ℕ} {u : Fin n} {c : ℕ} :
    nbrEdge (EdgeGraph.ofEdgeList es hloop) φ u c = none ↔
      ∀ e ∈ (EdgeGraph.ofEdgeList es hloop).incident u, φ e ≠ some c := by
  set G := EdgeGraph.ofEdgeList es hloop
  unfold nbrEdge
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨e, he, hc⟩ := hex
    exact ⟨e, he, hc⟩
  · simp only [true_iff]
    intro e he hcol
    exact hex ⟨e, he, hcol⟩

/-- If `o ≠ some 0`, then decoding `o.getD 0` recovers `o`. -/
theorem option_decode_getD {o : Option ℕ} (h : o ≠ some 0) :
    (if o.getD 0 = 0 then none else some (o.getD 0)) = o := by
  cases o with
  | none => rfl
  | some c =>
    have hc : c ≠ 0 := fun h0 => h (by subst h0; rfl)
    simp [hc]

theorem shiftPrefix_ne_some_zero {m : ℕ} {φ : Fin m → Option ℕ}
    (hφ0 : ∀ e, φ e ≠ some 0) (C : List (Fin m)) (k : ℕ) :
    ∀ e, shiftPrefix φ C k e ≠ some 0 := by
  induction k with
  | zero => exact hφ0
  | succ k ih =>
    intro e
    unfold shiftPrefix
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (match C[k]?, C[k + 1]? with
      | some e₁, some e₂ => Function.update (shiftPrefix φ C k) e₁ (shiftPrefix φ C k e₂)
      | _, _ => shiftPrefix φ C k) e ≠ some 0
    cases h1 : C[k]? with
    | none => exact ih e
    | some e₁ =>
      cases h2 : C[k + 1]? with
      | none => exact ih e
      | some e₂ =>
        dsimp only
        by_cases he : e = e₁
        · subst he; rw [Function.update_self]; exact ih e₂
        · rw [Function.update_of_ne he]; exact ih e

/-! ### 1. `otherEndProg` -/

/-- Return the endpoint of edge `e` opposite to `u`. -/
wram_def otherEndProg (edges, e, u) {
  a := mem[edges + e + e]
  b := mem[edges + e + e + 1]
  if a == u {
    return b
  } else {
    return a
  }
}

/-- Specification parameter for `otherEndProg`. -/
structure OtherEndArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  e : Fin es.length
  u : Fin n
  hu : u ∈ (EdgeGraph.ofEdgeList es hloop).ends e

/-- Specification of `otherEndProg`: given `e : Fin es.length` and `u ∈ G.ends e`, returns
`(G.otherEnd hu).val`. -/
def otherEndSpec (w : ℕ) : Spec OtherEndArg where
  pre := fun a args =>
    ⨆ (eP : ℕ),
      ⌜args = [eP, a.e.val, a.u.val] ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es))
  post := fun a args r =>
    ⨆ (eP : ℕ),
      ⌜args = [eP, a.e.val, a.u.val] ∧
        r = ((EdgeGraph.ofEdgeList a.es a.hloop).otherEnd a.hu).val⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es))

theorem otherEndProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some otherEndProg) :
    MeetsPriv w p f ((otherEndSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  sep_enter ⟨n, es, hloop, e, u, hu⟩ with hw
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  have ha_eq : (edgeCells (toNatEdges es))[e.val + e.val]'(by wr_omega) = (es[e.val]).1.val := by
    rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact e.isLt),
      (toNatEdges_getD e.isLt).1]
  have hb_eq : (edgeCells (toNatEdges es))[e.val + e.val + 1]'(by wr_omega) = (es[e.val]).2.val := by
    rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact e.isLt),
      (toNatEdges_getD e.isLt).2]
  have hoth := otherEnd_ofEdgeList hloop hu
  sep_run
  · rw [hoth, ← ha_eq, ← hb_eq]
    rw [ite_eq_left_iff.mpr fun hne => absurd (ha.symm.trans hcond) hne, ← hb]
  · rw [hoth, ← ha_eq, ← hb_eq]
    rw [ite_eq_right_iff.mpr fun heq => absurd (ha.trans heq) hcond, ← ha]

theorem otherEndProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some otherEndProg) :
    Meets w p f ((otherEndSpec w).withCost fun _ _ => 30) :=
  (otherEndProg_meetsPriv hp).meets

/-! ### 2. `findColorEdge` -/

/-- Scan `u`'s incidence list for an edge of color `c` (`1 ≤ c ≤ κ`), returning `e + 1` if found
and `0` otherwise. -/
wram_def findColorEdge (head, next, col, u, c) {
  h := mem[head + u]
  ans := 0
  while h {
    h0 := h - 1
    e := h0 >>> 1
    ce := mem[col + e]
    if ce == c {
      ans := e + 1
      h := 0
    } else {
      h := mem[next + h0]
    }
  }
  return ans
}

/-- Specification parameter for `findColorEdge`. -/
structure FindColorArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  u : Fin n
  c : ℕ

/-- Specification of `findColorEdge`: returns `e.val + 1` if `nbrEdge G φ u c = some e`, else `0`,
in `O(deg(u) + 1)` steps. -/
def findColorEdgeSpec (w : ℕ) : Spec FindColorArg where
  pre := fun a args =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ),
      ⌜args = [headP, nextP, colP, a.u.val, a.c] ∧
        GraphInc a.es a.head a.next ∧
        (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ a.φ ∧
        1 ≤ a.c ∧ a.es.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ)
  post := fun a args r =>
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ),
      ⌜args = [headP, nextP, colP, a.u.val, a.c] ∧
        r = match nbrEdge (EdgeGraph.ofEdgeList a.es a.hloop) a.φ a.u a.c with
            | none => 0
            | some e => e.val + 1⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ)

/-- Explicit cost of `findColorEdge`: linear in `G.deg u`. -/
def findColorEdgeCost (a : FindColorArg) : ℕ :=
  40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25

theorem findColorEdge_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some findColorEdge) :
    MeetsPriv w p f ((findColorEdgeSpec w).withCost fun a _ => findColorEdgeCost a) := by
  intro isPriv
  sep_enter ⟨n, es, hloop, head, next, κ, φ, u, c⟩ with hG hφ hc1 hmw hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hhead_len : head.length = n := hG.head_len
  have hnext_len : next.length = 2 * es.length := hG.next_len
  have hu_lt : u.val < head.length := by wr_omega
  have hhd_le : head[u.val]'hu_lt ≤ 2 * es.length := by
    rw [← List.getD_eq_getElem _ _ hu_lt]; exact hG.head_le u.val u.isLt
  have hchain_len : (ppChain next (2 * es.length) (head[u.val]'hu_lt)).length = G.deg u := by
    rw [← List.getD_eq_getElem _ _ hu_lt]; exact hG.chain_length_eq_deg hloop u
  have hcost_eq : findColorEdgeCost ⟨n, es, hloop, head, next, κ, φ, u, c⟩ = 40 * G.deg u + 25 := rfl
  sep_run
  sep_while
    (fun s : ℕ × ℕ × ℕ × ℕ × ℕ =>
      let h := s.1
      let ans := s.2.1
      let rem := ppChain next (2 * es.length) h
      ⟨[headP, nextP, colP, u.val, c, h, ans, s.2.2.1, s.2.2.2.1, s.2.2.2.2], (),
        h ≤ 2 * es.length ∧
        (∀ x ∈ rem, x ∈ ppChain next (2 * es.length) (head.getD u.val 0)) ∧
        (ans = 0 → ∀ x ∈ ppChain next (2 * es.length) (head.getD u.val 0),
          x ∉ rem → ∀ hx : x / 2 < es.length, φ ⟨x / 2, hx⟩ ≠ some c) ∧
        (ans ≠ 0 → h = 0 ∧ ∃ e : Fin es.length, ans = e.val + 1 ∧ nbrEdge G φ u c = some e),
        40 * rem.length + 10,
        [Assn.list headP head, Assn.list nextP next, Assn.list colP (colList φ)]⟩)
    (fun s => s.1)
    from (head[u.val]'hu_lt, 0, 0, 0, 0) with ⟨h, ans, h0, e, ce⟩
  · have hh1 : 1 ≤ h := by wr_omega
    have hrem_unfold : ppChain next (2 * es.length) h =
        (h - 1) :: ppChain next (2 * es.length) (next.getD (h - 1) 0) :=
      ppChain_unfold hG.next_dec hh1 hinv
    have hrem_len : (ppChain next (2 * es.length) h).length =
        (ppChain next (2 * es.length) (next.getD (h - 1) 0)).length + 1 := by
      rw [hrem_unfold, List.length_cons]
    have hh0_mem : h - 1 ∈ ppChain next (2 * es.length) (head.getD u.val 0) :=
      hinv_1 (h - 1) (by rw [hrem_unfold]; exact List.mem_cons_self)
    have hh0_hb : h - 1 ∈ halfBucket es (List.range es.length) (2 * es.length) u.val := by
      rwa [hG.chain_eq u.val u.isLt] at hh0_mem
    obtain ⟨he_lt, he_inc⟩ := mem_halfBucket_div2_mem_incident hloop hh0_hb
    have hshift_eq : (h - 1) >>> 1 = (h - 1) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hans0 : ans = 0 := by
      by_contra hne
      have := (hinv_3 hne).1
      wr_omega
    have hnext_dec : next.getD (h - 1) 0 ≤ h - 1 := hG.next_dec (h - 1) (by wr_omega)
    have hnext_eq : next[h - 1]'(by wr_omega) = next.getD (h - 1) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_run
    -- Branch 1 (`ce == c`):
    · rw [ppChain_zero, List.length_nil, hrem_len]; sep_omega
    · rw [ppChain_zero]; intro x hx; simp at hx
    · intro _
      have hcol_eq : φ ⟨(h - 1) / 2, he_lt⟩ = some c := by
        rw [← colList_getElem_eq_pos_iff hc1]
        simpa [he_1, hshift_eq, hce_1] using hcond_1
      exact ⟨rfl, ⟨(h - 1) / 2, he_lt⟩, by rw [he_1, hshift_eq],
        (nbrEdge_eq_some_iff hφ).mpr ⟨he_inc, hcol_eq⟩⟩
    -- Branch 2 (`ce ≠ c`):
    · rw [hnext_eq, hrem_len]; sep_omega
    · intro x hx
      rw [hnext_eq] at hx
      exact hinv_1 x (by rw [hrem_unfold]; exact List.mem_cons_of_mem _ hx)
    · intro ha0 x hx hxnot hxdiv
      rw [hnext_eq] at hxnot
      by_cases hxrem : x ∈ ppChain next (2 * es.length) h
      · rw [hrem_unfold, List.mem_cons] at hxrem
        rcases hxrem with rfl | htail
        · intro hcol_eq
          have hce_eq : ce_1 = c := by
            rw [hce_1]; simpa [he_1, hshift_eq] using (colList_getElem_eq_pos_iff hc1).mpr hcol_eq
          exact hcond_1 hce_eq
        · exact absurd htail hxnot
      · exact hinv_2 ha0 x hx hxrem hxdiv
  · sep_run
    by_cases hans0 : ans = 0
    · subst hans0
      have hnone : nbrEdge G φ u c = none := by
        rw [nbrEdge_eq_none_iff]
        intro e' he'
        obtain ⟨x, hx_hb, hx_div⟩ := exists_mem_halfBucket_of_mem_incident hloop he'
        have hx_ch : x ∈ ppChain next (2 * es.length) (head.getD u.val 0) := by
          rwa [hG.chain_eq u.val u.isLt]
        have hx_not : x ∉ ppChain next (2 * es.length) 0 := by rw [ppChain_zero]; simp
        have hne := hinv_2 rfl x hx_ch hx_not (by omega)
        have heq : (⟨x / 2, by omega⟩ : Fin es.length) = e' := Fin.ext hx_div
        rwa [← heq]
      rw [hnone]
    · obtain ⟨_, e', rfl, hnbr⟩ := hinv_3 hans0
      rw [hnbr]
  · intro _ x hx hxnot
    have hhd_getD : head[u.val]'hu_lt = head.getD u.val 0 := (List.getD_eq_getElem _ _ hu_lt).symm
    exact absurd (by rw [hhd_getD]; exact hx) hxnot

theorem findColorEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some findColorEdge) :
    Meets w p f ((findColorEdgeSpec w).withCost fun a _ => findColorEdgeCost a) :=
  (findColorEdge_meetsPriv hp).meets

/-! ### 3. `shiftChainProg` -/

/-- Shift `col` in place along the chain `C = buf[0 .. len - 1]` (`len ≥ 1`, distinct edges),
setting `col[C[i]] := col[C[i + 1]]` for `0 ≤ i < len - 1` and `col[C[len - 1]] := 0`. -/
wram_def shiftChainProg (col, buf, len) {
  i := 0
  lim := len - 1
  while i < lim {
    e1 := mem[buf + i]
    e2 := mem[buf + i + 1]
    c := mem[col + e2]
    mem[col + e1] := c
    i := i + 1
  }
  elast := mem[buf + lim]
  mem[col + elast] := 0
  return 0
}

/-- Specification parameter for `shiftChainProg` and `unshiftChainProg`. -/
structure ShiftChainArg where
  m : ℕ
  φ : Fin m → Option ℕ
  C : List (Fin m)
  cap : ℕ

/-- Specification of `shiftChainProg`: transforms `colList φ` into `colList (shift φ C)`. -/
def shiftChainSpec (w : ℕ) : Spec ShiftChainArg where
  pre := fun a args =>
    ⨆ (colP : ℕ) (bufP : ℕ),
      ⌜args = [colP, bufP, a.C.length] ∧
        a.C ≠ [] ∧ a.C.Nodup ∧ a.C.length ≤ a.cap ∧
        (∀ e, a.φ e ≠ some 0) ∧ 1 < 2 ^ w⌝ *
      Assn.list colP (colList a.φ) * Assn.list bufP (finPad a.cap a.C)
  post := fun a args r =>
    ⨆ (colP : ℕ) (bufP : ℕ),
      ⌜args = [colP, bufP, a.C.length] ∧ r = 0⌝ *
      Assn.list colP (colList (shift a.φ a.C)) * Assn.list bufP (finPad a.cap a.C)

theorem shiftChainProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some shiftChainProg) :
    MeetsPriv w p f ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30) := by
  intro isPriv
  sep_enter ⟨m, φ, C, cap⟩ with hCne hCnd hCcap hφ0 hw
  have hClen_pos : 0 < C.length := List.length_pos_iff.mpr hCne
  have hpad_len : (finPad cap C).length = cap := length_finPad hCcap
  sep_run
  sep_while
    (fun s : ℕ × ℕ × ℕ × ℕ =>
      let i := s.1
      ⟨[colP, bufP, C.length, i, C.length - 1, s.2.1, s.2.2.1, s.2.2.2, 0], (),
        i ≤ C.length - 1,
        35 * (C.length - 1 - i) + 20,
        [Assn.list colP (colList (shiftPrefix φ C i)), Assn.list bufP (finPad cap C)]⟩)
    (fun s => C.length - 1 - s.1)
    from (0, 0, 0, 0) with ⟨i, e1, e2, c⟩
  · have hi1 : i + 1 < C.length := by wr_omega
    have he1 : (finPad cap C)[i]'(by wr_omega) = (C[i]'(by wr_omega)).val :=
      finPad_getElem (by wr_omega) (by wr_omega)
    have he2 : (finPad cap C)[i + 1]'(by wr_omega) = (C[i + 1]'hi1).val :=
      finPad_getElem hi1 (by wr_omega)
    have hψ0 := shiftPrefix_ne_some_zero hφ0 C i (C[i + 1]'hi1)
    have he1_lt : (finPad cap C)[i]'(by wr_omega) < m := by
      rw [he1]; exact (C[i]'(by wr_omega)).isLt
    have he2_lt : (finPad cap C)[i + 1]'(by wr_omega) < m := by
      rw [he2]; exact (C[i + 1]'hi1).isLt
    sep_run
    subst he1_1 he2_1 hc_1
    simp only [he1, he2]
    rw [colList_getElem _ (C[i + 1]'hi1).isLt, colList_set_eq_update,
      option_decode_getD hψ0, shiftPrefix_succ φ C hi1]
  · have hi_eq : i = C.length - 1 := by wr_omega
    subst hi_eq
    have hlast : (finPad cap C)[C.length - 1]'(by wr_omega) =
        (C[C.length - 1]'(by wr_omega)).val :=
      finPad_getElem (by wr_omega) (by wr_omega)
    have hlast_lt : (finPad cap C)[C.length - 1]'(by wr_omega) < m := by
      rw [hlast]; exact (C[C.length - 1]'(by wr_omega)).isLt
    sep_run
    subst helast
    rw [hlast, colList_set_eq_update]
    simp only [↓reduceIte]
    rw [shiftPrefix_finish φ hCne hCnd]

theorem shiftChainProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some shiftChainProg) :
    Meets w p f ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30) :=
  (shiftChainProg_meetsPriv hp).meets

/-! ### 4. `unshiftChainProg` -/

/-- Unshift `col` in place along `C = buf[0 .. len - 1]` (i.e. shift along `C.reverse`),
setting `col[C[len - 1 - t]] := col[C[len - 2 - t]]` for `0 ≤ t < len - 1` and `col[C[0]] := 0`. -/
wram_def unshiftChainProg (col, buf, len) {
  t := 0
  lim := len - 1
  while t < lim {
    idx := lim - t
    e1 := mem[buf + idx]
    e2 := mem[buf + idx - 1]
    c := mem[col + e2]
    mem[col + e1] := c
    t := t + 1
  }
  efirst := mem[buf]
  mem[col + efirst] := 0
  return 0
}

/-- Specification of `unshiftChainProg`: transforms `colList φ` into `colList (shift φ C.reverse)`. -/
def unshiftChainSpec (w : ℕ) : Spec ShiftChainArg where
  pre := fun a args =>
    ⨆ (colP : ℕ) (bufP : ℕ),
      ⌜args = [colP, bufP, a.C.length] ∧
        a.C ≠ [] ∧ a.C.Nodup ∧ a.C.length ≤ a.cap ∧
        (∀ e, a.φ e ≠ some 0) ∧ 1 < 2 ^ w⌝ *
      Assn.list colP (colList a.φ) * Assn.list bufP (finPad a.cap a.C)
  post := fun a args r =>
    ⨆ (colP : ℕ) (bufP : ℕ),
      ⌜args = [colP, bufP, a.C.length] ∧ r = 0⌝ *
      Assn.list colP (colList (shift a.φ a.C.reverse)) * Assn.list bufP (finPad a.cap a.C)

theorem unshiftChainProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some unshiftChainProg) :
    MeetsPriv w p f ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30) := by
  intro isPriv
  sep_enter ⟨m, φ, C, cap⟩ with hCne hCnd hCcap hφ0 hw
  have hClen_pos : 0 < C.length := List.length_pos_iff.mpr hCne
  have hpad_len : (finPad cap C).length = cap := length_finPad hCcap
  sep_run
  sep_while
    (fun s : ℕ × ℕ × ℕ × ℕ × ℕ =>
      let t := s.1
      ⟨[colP, bufP, C.length, t, C.length - 1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, 0], (),
        t ≤ C.length - 1,
        45 * (C.length - 1 - t) + 20,
        [Assn.list colP (colList (shiftPrefix φ C.reverse t)), Assn.list bufP (finPad cap C)]⟩)
    (fun s => C.length - 1 - s.1)
    from (0, 0, 0, 0, 0) with ⟨t, idx, e1, e2, c⟩
  · have ht1 : t + 1 < C.length := by wr_omega
    have hidx1 : C.length - 1 - t < C.length := by wr_omega
    have hidx2 : C.length - 1 - t - 1 = C.length - 2 - t := by wr_omega
    have he1 : (finPad cap C)[C.length - 1 - t]'(by wr_omega) = (C[C.length - 1 - t]'hidx1).val :=
      finPad_getElem hidx1 (by wr_omega)
    have he2 : (finPad cap C)[C.length - 1 - t - 1]'(by wr_omega) =
        (C[C.length - 2 - t]'(by wr_omega)).val := by
      simp only [hidx2]; exact finPad_getElem (by wr_omega) (by wr_omega)
    have hψ0 := shiftPrefix_ne_some_zero hφ0 C.reverse t (C[C.length - 2 - t]'(by wr_omega))
    have he1_lt : (finPad cap C)[C.length - 1 - t]'(by wr_omega) < m := by
      rw [he1]; exact (C[C.length - 1 - t]'hidx1).isLt
    have he2_lt : (finPad cap C)[C.length - 1 - t - 1]'(by wr_omega) < m := by
      rw [he2]; exact (C[C.length - 2 - t]'(by wr_omega)).isLt
    sep_step
    subst hidx_1
    sep_step
    sep_step
    have he2_1_lt : e2_1 < m := by rw [he2_1]; exact he2_lt
    have he1_1_lt : e1_1 < m := by rw [he1_1]; exact he1_lt
    sep_run
    subst he1_1 he2_1 hc_1
    simp only [he1, he2]
    rw [colList_getElem _ (C[C.length - 2 - t]'(by wr_omega)).isLt,
      colList_set_eq_update, option_decode_getD hψ0, shiftPrefix_reverse_succ φ ht1]
  · have ht_eq : t = C.length - 1 := by wr_omega
    subst ht_eq
    have hfirst : (finPad cap C)[0]'(by wr_omega) = (C[0]'hClen_pos).val :=
      finPad_getElem hClen_pos (by wr_omega)
    have hfirst_lt : (finPad cap C)[0]'(by wr_omega) < m := by
      rw [hfirst]; exact (C[0]'hClen_pos).isLt
    sep_run
    subst hefirst
    rw [hfirst, colList_set_eq_update]
    simp only [↓reduceIte]
    rw [shiftPrefix_reverse_finish φ hCne hCnd]

theorem unshiftChainProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some unshiftChainProg) :
    Meets w p f ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30) :=
  (unshiftChainProg_meetsPriv hp).meets

end Vizing.MSVAProg
