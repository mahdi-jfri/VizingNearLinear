module

public import Vizing.MSVA.ChainAlg
public import Vizing.MSVAProg.Primitives

/-!
# Alternating Path Tracing and Slice-Zeroing Programs

This file implements and verifies the WordRAM helper programs used by `FirstChain` and `NextChain`
(`ChainProg.lean`) and the MSVA loop (`MSVAProg.lean`):

* `zeroSliceProg`: zeroes `buf[lo .. hi - 1]` in `O(hi - lo + 1)` time.
* `probeHasMoreProg`: checks whether `pLen = maxLen` and `nbrEdge G ψ curV curCol ≠ none` in
  `O(Δ + 1)` time.
* `traceFanMaxPathProg`: shifts `col` along `F` (`shiftChainProg`), traces up to `maxLen` edges
  of `maxPathChain G κ (shift φ F) α β (chainEnd F) hxLast` into `pathBuf`, determines `curV` and
  `hasMore` (`1` iff the full path has length `> maxLen`), and unshifts `col` back to `φ`
  (`unshiftChainProg`), in `O(|F| + maxLen * Δ + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### 1. `zeroSliceProg` -/

/-- Zero `buf[lo .. hi - 1]`. -/
wram_def zeroSliceProg (buf, lo, hi) {
  for i in lo .. hi {
    mem[buf + i] := 0
  }
  return 0
}

/-- Result of zeroing indices `j` with `lo ≤ j < hi` in `xs`. -/
def zeroSliceList (xs : List ℕ) (lo hi : ℕ) : List ℕ :=
  List.ofFn fun i : Fin xs.length => if lo ≤ i.val ∧ i.val < hi then 0 else xs[i.val]

@[simp, sep_len] theorem length_zeroSliceList (xs : List ℕ) (lo hi : ℕ) :
    (zeroSliceList xs lo hi).length = xs.length := by
  simp [zeroSliceList]

theorem zeroSliceList_self (xs : List ℕ) (lo : ℕ) :
    zeroSliceList xs lo lo = xs := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [zeroSliceList, List.getElem_ofFn]
  split_ifs with h
  · omega
  · rfl

theorem zeroSliceList_set_succ (xs : List ℕ) {lo i : ℕ} (hlo : lo ≤ i) (_hi : i < xs.length) :
    (zeroSliceList xs lo i).set i 0 = zeroSliceList xs lo (i + 1) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hjx : j < xs.length := by simpa using hj₂
  rw [List.getElem_set]
  simp only [zeroSliceList, List.getElem_ofFn]
  by_cases hji : i = j
  · subst hji; simp [hlo]
  · simp only [hji, ↓reduceIte]
    by_cases h1 : lo ≤ j ∧ j < i
    · have h2 : lo ≤ j ∧ j < i + 1 := ⟨h1.1, by omega⟩
      simp only [h1, h2, and_self, ↓reduceIte]
    · have h2 : ¬ (lo ≤ j ∧ j < i + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

private theorem finPad_getElem_ge {m : ℕ} {cap : ℕ} {xs : List (Fin m)} {i : ℕ}
    (hge : xs.length ≤ i) (hi : i < (finPad cap xs).length) :
    (finPad cap xs)[i]'hi = 0 := by
  unfold finPad padZeros at hi ⊢
  rw [List.getElem_append_right (by simp; omega)]
  simp

theorem zeroSliceList_finPad_take {m : ℕ} {cap : ℕ} {xs : List (Fin m)} {j : ℕ}
    (hcap : xs.length ≤ cap) (hj : j ≤ xs.length) :
    zeroSliceList (finPad cap xs) j xs.length = finPad cap (xs.take j) := by
  have h1 : (finPad cap xs).length = cap := length_finPad hcap
  have h2 : (finPad cap (xs.take j)).length = cap := length_finPad (by simp; omega)
  refine List.ext_getElem (by rw [length_zeroSliceList, h1, h2]) fun i hi₁ hi₂ => ?_
  have hic : i < cap := by simpa [h1] using hi₁
  simp only [zeroSliceList, List.getElem_ofFn]
  split_ifs with h
  · exact (finPad_getElem_ge (by simp; omega) (by rw [h2]; exact hic)).symm
  · by_cases hij : i < j
    · rw [finPad_getElem (by omega) (by rw [h1]; exact hic),
          finPad_getElem (by simp; omega) (by rw [h2]; exact hic)]
      simp [List.getElem_take]
    · rw [finPad_getElem_ge (by omega) (by rw [h1]; exact hic),
          finPad_getElem_ge (by simp; omega) (by rw [h2]; exact hic)]

theorem zeroSliceList_finPad_all {m : ℕ} {cap : ℕ} {xs : List (Fin m)}
    (hcap : xs.length ≤ cap) :
    zeroSliceList (finPad cap xs) 0 xs.length = List.replicate cap 0 := by
  rw [zeroSliceList_finPad_take hcap (Nat.zero_le _), List.take_zero, finPad_nil]

/-- Specification of `zeroSliceProg`. -/
def zeroSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, lo, hi) args =>
    ⨆ bufP : ℕ,
      ⌜args = [bufP, lo, hi] ∧ lo ≤ hi ∧ hi ≤ xs.length ∧ 1 < 2 ^ w⌝ *
      Assn.list bufP xs
  post := fun (xs, lo, hi) args r =>
    ⨆ bufP : ℕ,
      ⌜args = [bufP, lo, hi] ∧ r = 0⌝ *
      Assn.list bufP (zeroSliceList xs lo hi)

theorem zeroSliceProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some zeroSliceProg) :
    MeetsPriv w p f ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40) := by
  intro isPriv
  sep_enter ⟨xs, lo, hi⟩ with hle hhi hw
  sep_for (fun i =>
    ⟨[bufP, lo, hi, i], (),
      lo ≤ i ∧ i ≤ hi,
      20 * (hi - i) + 10,
      [Assn.list bufP (zeroSliceList xs lo i)]⟩)
  · sep_run
    exact zeroSliceList_set_succ xs hlo (by wr_omega)
  · sep_run
  · exact (zeroSliceList_self xs lo).symm

theorem zeroSliceProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some zeroSliceProg) :
    Meets w p f ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40) :=
  (zeroSliceProg_meetsPriv hp).meets

/-! ### 2. `probeHasMoreProg` -/

/-- Returns `1` if `pLen == maxLen` and `findEdgeP(head, next, col, curV, curCol) ≠ 0`, else `0`. -/
wram_def probeHasMoreProg (findEdgeP : ℕ) (head, next, col, curV, curCol, pLen, maxLen) {
  if pLen == maxLen {
    e1 := findEdgeP(head, next, col, curV, curCol)
    if e1 {
      return 1
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- Specification parameter for `probeHasMoreProg`. -/
structure ProbeHasMoreArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  ψ : Fin es.length → Option ℕ
  curV : Fin n
  curCol : ℕ
  pLen : ℕ
  maxLen : ℕ

/-- Specification of `probeHasMoreProg`. -/
def probeHasMoreSpec (w : ℕ) : Spec ProbeHasMoreArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ),
      ⌜args = [headP, nextP, colP, a.curV.val, a.curCol, a.pLen, a.maxLen] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.ψ ∧
        G.deg a.curV ≤ a.Δ ∧
        1 ≤ a.curCol ∧
        a.es.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.ψ)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (headP : ℕ) (nextP : ℕ) (colP : ℕ),
      ⌜args = [headP, nextP, colP, a.curV.val, a.curCol, a.pLen, a.maxLen] ∧
        r = if a.pLen = a.maxLen ∧ (nbrEdge G a.ψ a.curV a.curCol).isSome then 1 else 0⌝ *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.ψ)

private theorem probeHasMoreProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f findEdgeP : ℕ}
    (hp : p.procs[f]? = some (probeHasMoreProg findEdgeP))
    (hfind : OMeets (Oracle.priv isPriv) w p findEdgeP
      (((findColorEdgeSpec w).withCost fun a _ =>
        40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((probeHasMoreSpec w).withCost fun a _ => 40 * a.Δ + 60).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, ψ, curV, curCol, pLen, maxLen⟩
    with hinc hcol hdeg hc1 hm_lt hw
  sep_step
  · sep_step from ⟨n, es, hloop, head, next, κ, ψ, curV, curCol⟩
    cases hnbr : nbrEdge (EdgeGraph.ofEdgeList es hloop) ψ curV curCol with
    | none =>
      have he1_0 : e1 = 0 := by rw [he1, hnbr]
      sep_run
    | some e =>
      have he1_pos : e1 = e.val + 1 := by rw [he1, hnbr]
      sep_run
  · sep_run

theorem probeHasMoreProg_meetsPriv {w : ℕ} {p : Program} {f findEdgeP : ℕ}
    (hp : p.procs[f]? = some (probeHasMoreProg findEdgeP))
    (hfind : MeetsPriv w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25)) :
    MeetsPriv w p f ((probeHasMoreSpec w).withCost fun a _ => 40 * a.Δ + 60) :=
  fun isPriv => probeHasMoreProg_omeets isPriv hp (hfind isPriv)

theorem probeHasMoreProg_meets {w : ℕ} {p : Program} {f findEdgeP : ℕ}
    (hp : p.procs[f]? = some (probeHasMoreProg findEdgeP))
    (hfind : Meets w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25)) :
    Meets w p f ((probeHasMoreSpec w).withCost fun a _ => 40 * a.Δ + 60) :=
  meets_iff_omeets_none.mpr <|
    probeHasMoreProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfind)

/-! ### 3. Pure alternating-path step lemmas -/

/-- Alternating color at step `i` starting with `α`, then `β`, ... -/
def altStepColor (α β i : ℕ) : ℕ :=
  if i % 2 = 0 then α else β

theorem altStepColor_succ (α β i : ℕ) :
    altStepColor α β (i + 1) = altStepColor β α i := by
  unfold altStepColor; split_ifs <;> omega

/-- Step lemma for tracing `Q = G.maxAltPath κ ψ α β y`: along the walk vertices `vs` of `Q`,
at step `i < Q.length`, `nbrEdge G ψ vs[i] (altStepColor α β i) = some Q[i]`, and the other
endpoint of `Q[i]` from `vs[i]` is `vs[i + 1]`. -/
theorem maxAltPath_step_nbrEdge {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {ψ : E → Option ℕ} (hψ : G.IsPartialColoring κ ψ)
    {α β : ℕ} {y z : V} {Q : List E} {vs : List V}
    (hmax : G.IsMaxAltPathFrom κ ψ α β y z Q)
    (hβy : β ∈ G.miss κ ψ y)
    (hw : G.WalkVertices Q vs) (_hh : vs.head? = some y)
    {i : ℕ} (hi : i < Q.length) :
    let vi := vs[i]'(by rw [hw.1]; omega)
    let vi1 := vs[i + 1]'(by rw [hw.1]; omega)
    nbrEdge G ψ vi (altStepColor α β i) = some Q[i] ∧
    ∃ hvi : vi ∈ G.ends Q[i], G.otherEnd hvi = vi1 := by
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have halt : EdgeGraph.AltColors ψ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hwi := hw.2 i hi
  have hvi : vs[i]'(by rw [hw.1]; omega) ∈ G.ends Q[i] := by
    rw [hwi.2]; exact Sym2.mem_mk_left _ _
  have hcol : ψ Q[i] = some (altStepColor α β i) := halt i hi
  have hinc : Q[i] ∈ G.incident (vs[i]'(by rw [hw.1]; omega)) :=
    EdgeGraph.mem_incident.mpr ⟨hwi.1, hvi⟩
  have hoth : G.otherEnd hvi = vs[i + 1]'(by rw [hw.1]; omega) :=
    EdgeGraph.otherEnd_eq_of_ends_eq hvi hwi.2
  refine ⟨?_, hvi, hoth⟩
  classical
  unfold nbrEdge
  have hex : ∃ e ∈ G.incident (vs[i]'(by rw [hw.1]; omega)), ψ e = some (altStepColor α β i) :=
    ⟨Q[i], hinc, hcol⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  by_contra hne
  exact hψ.2 _ (EdgeGraph.mem_incident.mp hex.choose_spec.1).1 _ hwi.1 hne
    ⟨_, (EdgeGraph.mem_incident.mp hex.choose_spec.1).2, hvi⟩ _ hex.choose_spec.2 hcol

/-- Endpoint lemma for tracing `Q = G.maxAltPath κ ψ α β y`: at `z = vs[Q.length]`,
`nbrEdge G ψ z (altStepColor α β Q.length) = none`. -/
theorem maxAltPath_end_nbrEdge_none {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {ψ : E → Option ℕ}
    {α β : ℕ} {y z : V} {Q : List E}
    (hmax : G.IsMaxAltPathFrom κ ψ α β y z Q)
    (hβy : β ∈ G.miss κ ψ y) :
    nbrEdge G ψ z (altStepColor α β Q.length) = none := by
  classical
  unfold nbrEdge
  split_ifs with hex
  · exfalso
    obtain ⟨e', he', hc'⟩ := hex
    rcases EdgeGraph.mem_incident.mp he' with ⟨he'E, hz'⟩
    by_cases hQnil : Q = []
    · subst hQnil
      obtain ⟨vs, hw, hh, hl, _⟩ := hmax.1.1
      have hlen : vs.length = 1 := by simpa using hw.1
      have hyz : y = z := by
        cases vs with
        | nil => simp at hlen
        | cons v t =>
          cases t with
          | nil =>
            have h1 : v = y := by simpa using hh
            have h2 : v = z := by simpa using hl
            rw [← h1, h2]
          | cons _ _ => simp at hlen
      subst hyz
      have hαy : α ∈ G.miss κ ψ y := (hmax.2.1 rfl).1
      exact (EdgeGraph.mem_miss.mp hαy).2 e' he'E hz' (by simpa [altStepColor] using hc')
    · have hpos : 0 < Q.length := List.length_pos_iff.mpr hQnil
      have halt : EdgeGraph.AltColors ψ α β Q := (hmax.symm.first_altColors_of_miss hβy hQnil).1
      have hne_col : α ≠ β := hmax.ne_colors_of_ne_nil hQnil
      obtain ⟨vs, hw, _, hl, _⟩ := hmax.1.1
      have hlast_idx : Q.length - 1 < Q.length := by omega
      have hwl := hw.2 (Q.length - 1) hlast_idx
      have hz_eq : vs[Q.length]'(by rw [hw.1]; omega) = z := walkVertices_last hw hl
      have hz_last : z ∈ G.ends Q[Q.length - 1] := by
        rw [hwl.2]
        have : vs[Q.length - 1 + 1]'(by rw [hw.1]; omega) = z := by
          convert hz_eq using 2; omega
        rw [this]
        exact Sym2.mem_mk_right _ _
      have hcol_last : ψ Q[Q.length - 1] = some (altStepColor α β (Q.length - 1)) :=
        halt (Q.length - 1) hlast_idx
      have hmiss_z : α ∈ G.miss κ ψ z ∨ β ∈ G.miss κ ψ z := (hmax.2.2 hQnil).2
      have hnot_last : altStepColor α β (Q.length - 1) ∉ G.miss κ ψ z := fun hm =>
        (EdgeGraph.mem_miss.mp hm).2 _ hwl.1 hz_last hcol_last
      have hmiss_cur : altStepColor α β Q.length ∈ G.miss κ ψ z := by
        unfold altStepColor at hnot_last ⊢
        by_cases hpar : Q.length % 2 = 0
        · have hpar' : (Q.length - 1) % 2 ≠ 0 := by omega
          simp only [hpar, ↓reduceIte]
          simp only [hpar', ↓reduceIte] at hnot_last
          rcases hmiss_z with hα | hβ
          · exact hα
          · exact absurd hβ hnot_last
        · have hpar' : (Q.length - 1) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte]
          simp only [hpar', ↓reduceIte] at hnot_last
          rcases hmiss_z with hα | hβ
          · exact absurd hα hnot_last
          · exact hβ
      exact (EdgeGraph.mem_miss.mp hmiss_cur).2 e' he'E hz' hc'
  · rfl

/-! ### 4. `traceFanMaxPathProg` -/

/-- Traces up to `maxLen` edges of `maxPathChain G κ (shift φ F) α β (chainEnd F) hxLast`,
writing the truncated path into `pathBuf[0 .. pLen - 1]`, writing `[pLen, curV, hasMore]` into
`out3[0..2]`, and restoring `col` back to `colList φ` via `unshiftP`. -/
wram_def traceFanMaxPathProg (otherEndP findEdgeP shiftP unshiftP probeP : ℕ)
    (edges, head, next, col, fanBuf, fLen, pathBuf, out3, x, alpha, beta, maxLen) {
  r := shiftP(col, fanBuf, fLen)
  lastIdx := fLen - 1
  eLast := mem[fanBuf + lastIdx]
  mem[pathBuf] := eLast
  curV := otherEndP(edges, eLast, x)
  pLen := 1
  curCol := alpha
  otherCol := beta
  cont := 1
  while cont {
    if pLen < maxLen {
      e1 := findEdgeP(head, next, col, curV, curCol)
      if e1 == 0 {
        cont := 0
      } else {
        eNext := e1 - 1
        mem[pathBuf + pLen] := eNext
        pLen := pLen + 1
        curV := otherEndP(edges, eNext, curV)
        tmp := curCol
        curCol := otherCol
        otherCol := tmp
      }
    } else {
      cont := 0
    }
  }
  hasMore := probeP(head, next, col, curV, curCol, pLen, maxLen)
  r := unshiftP(col, fanBuf, fLen)
  mem[out3] := pLen
  mem[out3 + 1] := curV
  mem[out3 + 2] := hasMore
  return pLen
}

/-- Specification parameter for `traceFanMaxPathProg`. -/
structure TraceFanPathArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  F : List (Fin es.length)
  x : Fin n
  α : ℕ
  β : ℕ
  maxLen : ℕ
  fanCap : ℕ
  pathCap : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ

/-- Per-step cost inside `traceFanMaxPathProg`. -/
def tracePathStepCost (Δ : ℕ) : ℕ :=
  40 * Δ + 120

/-- Total cost of `traceFanMaxPathProg`: `O(fLen + maxLen * Δ + 1)`. -/
def traceFanPathCost (fLen maxLen Δ : ℕ) : ℕ :=
  80 * fLen + (maxLen + 1) * tracePathStepCost Δ + 260

/-- Specification of `traceFanMaxPathProg`. -/
def traceFanMaxPathSpec (w : ℕ) : Spec TraceFanPathArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (fanP : ℕ) (pathP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, fanP, a.F.length, pathP, outP,
          a.x.val, a.α, a.β, a.maxLen] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        IsFan G a.x a.F ∧
        IsShiftable G a.κ a.φ a.F ∧
        a.α ∈ Finset.Icc 1 a.κ ∧ a.β ∈ Finset.Icc 1 a.κ ∧
        (∀ hF : IsFan G a.x a.F, a.β ∈ G.miss a.κ (shift a.φ a.F) (fanVEnd G a.x a.F hF)) ∧
        1 ≤ a.maxLen ∧ a.F.length ≤ a.fanCap ∧ a.maxLen ≤ a.pathCap ∧
        a.es.length < 2 ^ w ∧ a.fanCap < 2 ^ w ∧ a.pathCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (List.replicate a.pathCap 0) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let res := fanMaxPath G a.κ a.φ a.α a.β a.x a.F
    let P := res.1.take a.maxLen
    let hm : ℕ := if a.maxLen < res.1.length then 1 else 0
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (fanP : ℕ) (pathP : ℕ) (outP : ℕ) (endV : ℕ),
      ⌜args = [eP, headP, nextP, colP, fanP, a.F.length, pathP, outP,
          a.x.val, a.α, a.β, a.maxLen] ∧
        r = P.length ∧ P.length ≤ a.maxLen ∧
        (hm = 0 → endV = res.2.val) ∧
        (hm = 1 ∨ endV ≠ a.x.val ↔ res.1.length > a.maxLen ∨ res.2 ≠ a.x)⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (finPad a.pathCap P) *
      (outP ↦ P.length) * ((outP + 1) ↦ endV) * ((outP + 2) ↦ hm)

private theorem traceLoopInv_post {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ α β : ℕ} {φ : Fin es.length → Option ℕ} {F : List (Fin es.length)} {x : Fin n}
    (hF : IsFan (EdgeGraph.ofEdgeList es hloop) x F)
    (hsh : IsShiftable (EdgeGraph.ofEdgeList es hloop) κ φ F)
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    (hβy : β ∈ (EdgeGraph.ofEdgeList es hloop).miss κ (shift φ F) (fanVEnd (EdgeGraph.ofEdgeList es hloop) x F hF)) :
    let G := EdgeGraph.ofEdgeList es hloop
    let res := fanMaxPath G κ φ α β x F
    let eLast := chainEnd F hF.1.nonempty
    let hxLast := hF.2 eLast (chainEnd_mem hF.1.nonempty)
    let y := G.otherEnd hxLast
    let Q := G.maxAltPath κ (shift φ F) α β y
    res.1 = eLast :: Q ∧ res.2 = G.maxAltPathEnd κ (shift φ F) α β y ∧
    G.IsMaxAltPathFrom κ (shift φ F) α β y res.2 Q := by
  set G := EdgeGraph.ofEdgeList es hloop
  have hres := fanMaxPath_of_isFan (G := G) (κ := κ) (φ := φ) (α := α) (β := β) hF
  refine ⟨by rw [hres]; rfl, by rw [hres]; rfl, ?_⟩
  rw [hres]
  exact G.maxAltPath_spec hsh.shift_proper hα hβ (Or.inr hβy)

private theorem traceFanMaxPathProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP findEdgeP shiftP unshiftP probeP : ℕ}
    (hp : p.procs[f]? = some (traceFanMaxPathProg otherEndP findEdgeP shiftP unshiftP probeP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit))
    (hfind : OMeets (Oracle.priv isPriv) w p findEdgeP
      (((findColorEdgeSpec w).withCost fun a _ =>
        40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25).toOSpec Unit))
    (hshift : OMeets (Oracle.priv isPriv) w p shiftP
      (((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30).toOSpec Unit))
    (hunshift : OMeets (Oracle.priv isPriv) w p unshiftP
      (((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30).toOSpec Unit))
    (hprobe : OMeets (Oracle.priv isPriv) w p probeP
      (((probeHasMoreSpec w).withCost fun a _ => 40 * a.Δ + 60).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((traceFanMaxPathSpec w).withCost fun a _ => traceFanPathCost a.F.length a.maxLen a.Δ).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, φ, F, x, α, β, maxLen, fanCap, pathCap, o0, o1, o2⟩
    with hinc hcol hdeg hF hsh hα hβ hβy_all hml hFcap hPcap hm_lt hfc_lt hpc_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
  set ψ := shift φ F
  have hβy : β ∈ G.miss κ ψ (fanVEnd G x F hF) := hβy_all hF
  have hFne : F ≠ [] := hF.1.nonempty
  have hFpos : 1 ≤ F.length := List.length_pos_iff.mpr hFne
  have hFnd : F.Nodup := hF.1.nodup
  set eLast := chainEnd F hFne
  have hxLast : x ∈ G.ends eLast := hF.2 eLast (chainEnd_mem hFne)
  set y := G.otherEnd hxLast
  set Q := G.maxAltPath κ ψ α β y
  set z := G.maxAltPathEnd κ ψ α β y
  have hres_all := traceLoopInv_post hF hsh hα hβ hβy
  have hres1 : (fanMaxPath G κ φ α β x F).1 = eLast :: Q := hres_all.1
  have hres2 : (fanMaxPath G κ φ α β x F).2 = z := hres_all.2.1
  have hmax : G.IsMaxAltPathFrom κ ψ α β y z Q := by
    simpa only [G, ψ, y, Q, hres2] using hres_all.2.2
  obtain ⟨vs, hw_vs, hh_vs, hl_vs, _⟩ := hmax.1.1
  have hvs_len : vs.length = Q.length + 1 := hw_vs.1
  have hvs0 : vs[0]'(by omega) = y := walkVertices_head hw_vs hh_vs
  have hvs_last : vs[Q.length]'(by omega) = z := walkVertices_last hw_vs hl_vs
  have hα_pos : 1 ≤ α := (Finset.mem_Icc.mp hα).1
  have hβ_pos : 1 ≤ β := (Finset.mem_Icc.mp hβ).1
  obtain ⟨_, hstart_none, hψ_proper⟩ := hsh
  have hφ_ne0 : ∀ e : Fin es.length, φ e ≠ some 0 := fun e he => by
    have := (hcol.1 e (by simp [G, EdgeGraph.ofEdgeList]) 0 he).1; omega
  have hψ_ne0 : ∀ e : Fin es.length, ψ e ≠ some 0 := fun e he => by
    have := (hψ_proper.1 e (by simp [G, EdgeGraph.ofEdgeList]) 0 he).1; omega
  have hrev_eq : shift ψ F.reverse = φ := shift_reverse_shift hFnd hFne hstart_none
  have hfan_len : (finPad fanCap F).length = fanCap := length_finPad hFcap
  have heLast_get : (finPad fanCap F)[F.length - 1]'(by omega) = eLast.val := by
    rw [finPad_getElem (by omega) (by omega)]
    congr 1
    exact (List.getLast_eq_getElem hFne).symm
  sep_step from ⟨es.length, φ, F, fanCap⟩
  sep_step
  subst hlastIdx
  sep_step
  have heLast_eq : eLast_1 = eLast.val := by rw [heLast_1, heLast_get]
  sep_step
  have hpath_init : (List.replicate pathCap 0).set 0 eLast_1 = finPad pathCap [eLast] := by
    rw [heLast_eq, ← finPad_nil pathCap]
    simpa using finPad_set_append (cap := pathCap) (xs := ([] : List (Fin es.length))) (e := eLast)
      (by simp; omega)
  sep_step from ⟨n, es, hloop, eLast, x, hxLast⟩
  sep_run
  -- Loop invariant indexed by `(k, cont, e1V, eNextV, tmpV)` where `pLen = k + 1`,
  -- `pathBuf` holds `eLast :: Q.take k`, `curV = vs[k]`, `curCol = altStepColor α β k`.
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let k := s.1; let cont := s.2.1
    ⟨[eP, headP, nextP, colP, fanP, F.length, pathP, outP, x.val, α, β, maxLen,
      0, F.length - 1, eLast.val, (vs.getD k y).val, k + 1, altStepColor α β k, altStepColor β α k, cont,
      s.2.2.1, s.2.2.2.1, s.2.2.2.2, 0], (),
      k ≤ Q.length ∧ k + 1 ≤ maxLen ∧ cont ≤ 1 ∧
      (cont = 0 → k = Q.length ∨ k + 1 = maxLen),
      ((maxLen - (k + 1)) + cont) * tracePathStepCost Δ + 45 * F.length + 40 * Δ + 140,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list headP head, Assn.list nextP next, Assn.list colP (colList ψ),
       Assn.list fanP (finPad fanCap F),
       Assn.list pathP (finPad pathCap (eLast :: Q.take k)),
       outP ↦ o0, (outP + 1) ↦ o1, (outP + 2) ↦ o2]⟩)
    (fun s => (maxLen - (s.1 + 1)) + s.2.1)
    from (0, 1, 0, 0, 0) with ⟨k, cont, e1V, eNextV, tmpV⟩
  · -- Loop body: `cont ≠ 0`, so `cont = 1`
    have hcont1 : cont = 1 := by omega
    have hkQ : k ≤ Q.length := hinv
    have hkml : k + 1 ≤ maxLen := hinv_1
    have hvsk_eq : vs.getD k y = vs[k]'(by omega) := List.getD_eq_getElem vs y (by omega)
    have hcurCol_pos : 1 ≤ altStepColor α β k := by
      unfold altStepColor; split_ifs <;> omega
    have hdeg_vk : (EdgeGraph.ofEdgeList es hloop).deg (vs[k]'(by omega)) ≤ Δ := hdeg _
    sep_step
    · -- `k + 1 < maxLen`
      have hk_lt_ml : k + 1 < maxLen := hcond_1
      sep_step from ⟨n, es, hloop, head, next, κ, ψ, vs[k]'(by omega), altStepColor α β k⟩
      by_cases hk_end : k < Q.length
      · -- `k < Q.length`: `nbrEdge = some Q[k]`
        obtain ⟨hnbr, hvk_mem, hoth_eq⟩ :=
          maxAltPath_step_nbrEdge hψ_proper hmax hβy hw_vs hh_vs hk_end
        have he1_eq : e1 = (Q[k]'hk_end).val + 1 := by rw [he1, hnbr]
        have hpad_len : (finPad pathCap (eLast :: Q.take k)).length = pathCap :=
          length_finPad (by simp [List.length_take]; omega)
        have htake_len : (eLast :: Q.take k).length = k + 1 := by simp [List.length_take]; omega
        have htake_succ : eLast :: Q.take (k + 1) = (eLast :: Q.take k) ++ [Q[k]'hk_end] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_end, Option.toList_some]; rfl
        have hpath_set : (finPad pathCap (eLast :: Q.take k)).set (k + 1) (e1 - 1) =
            finPad pathCap (eLast :: Q.take (k + 1)) := by
          have he1_sub : e1 - 1 = (Q[k]'hk_end).val := by omega
          rw [he1_sub, htake_succ, ← htake_len]
          exact finPad_set_append (by rw [htake_len]; omega)
        have hvsk1_eq : vs.getD (k + 1) y = vs[k + 1]'(by omega) :=
          List.getD_eq_getElem vs y (by omega)
        sep_step
        · sep_step
          sep_step
          sep_step
          sep_step from ⟨n, es, hloop, Q[k]'hk_end, vs[k]'(by omega), hvk_mem⟩
          sep_run
          sep_exists (k + 1, 1, e1, e1 - 1, altStepColor α β k)
          · have hring :
                ((maxLen : ℤ) - ((k : ℤ) + 1) + 1) * (tracePathStepCost Δ : ℤ) -
                ((maxLen : ℤ) - (((k : ℤ) + 1) + 1) + 1) * (tracePathStepCost Δ : ℤ) =
                (tracePathStepCost Δ : ℤ) := by ring
            rw [hcont1]; push_cast; unfold tracePathStepCost at hring ⊢; push_cast at hring ⊢; omega
          · rw [hcurV_1, hoth_eq, hvsk1_eq]
          · exact (altStepColor_succ α β k).symm
          · exact (altStepColor_succ β α k).symm
      · -- `k = Q.length`: `nbrEdge = none`, stop with `cont = 0`
        have hk_eq : k = Q.length := by omega
        have hvk_z : vs[k]'(by omega) = z := by subst hk_eq; exact hvs_last
        have hnbr : nbrEdge G ψ (vs[k]'(by omega)) (altStepColor α β k) = none := by
          rw [hvk_z, hk_eq]; exact maxAltPath_end_nbrEdge_none hmax hβy
        have he1_0 : e1 = 0 := by rw [he1, hnbr]
        sep_step
        · sep_run
          rw [hcont1]; push_cast
          have hring :
              ((maxLen : ℤ) - ((k : ℤ) + 1) + 1) * (tracePathStepCost Δ : ℤ) -
              ((maxLen : ℤ) - ((k : ℤ) + 1) + 0) * (tracePathStepCost Δ : ℤ) =
              (tracePathStepCost Δ : ℤ) := by ring
          unfold tracePathStepCost at hring ⊢; push_cast at hring ⊢; omega
    · -- `¬ (k + 1 < maxLen)`: `k + 1 = maxLen`, stop with `cont = 0`
      sep_run
      rw [hcont1]; push_cast
      have hring :
          ((maxLen : ℤ) - ((k : ℤ) + 1) + 1) * (tracePathStepCost Δ : ℤ) -
          ((maxLen : ℤ) - ((k : ℤ) + 1) + 0) * (tracePathStepCost Δ : ℤ) =
          (tracePathStepCost Δ : ℤ) := by ring
      unfold tracePathStepCost at hring ⊢; push_cast at hring ⊢; omega
  · -- Loop exit: `cont = 0`
    have hkQ : k ≤ Q.length := hinv
    have hkml : k + 1 ≤ maxLen := hinv_1
    have hstop : k = Q.length ∨ k + 1 = maxLen := hinv_3 rfl
    have hvsk_eq : vs.getD k y = vs[k]'(by omega) := List.getD_eq_getElem vs y (by omega)
    have hcurCol_pos : 1 ≤ altStepColor α β k := by
      unfold altStepColor; split_ifs <;> omega
    have hdeg_vk : (EdgeGraph.ofEdgeList es hloop).deg (vs[k]'(by omega)) ≤ Δ := hdeg _
    have hP_eq : (fanMaxPath G κ φ α β x F).1.take maxLen = eLast :: Q.take k := by
      rw [hres1]
      cases maxLen with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons]
        congr 1
        rcases hstop with rfl | hkm
        · rw [List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)]
        · have : k = m := by omega
          rw [this]
    have hPlen_eq : (eLast :: Q.take k).length = k + 1 := by simp [List.length_take]; omega
    have hprobe_eq : (if k + 1 = maxLen ∧
        (nbrEdge G ψ (vs[k]'(by omega)) (altStepColor α β k)).isSome then 1 else 0) =
        if maxLen < (fanMaxPath G κ φ α β x F).1.length then 1 else 0 := by
      rw [hres1, List.length_cons]
      by_cases hgt : maxLen < Q.length + 1
      · have hkm : k + 1 = maxLen := by
          rcases hstop with hk_eq | hkm
          · omega
          · exact hkm
        have hk_lt : k < Q.length := by omega
        have hnbr := (maxAltPath_step_nbrEdge hψ_proper hmax hβy hw_vs hh_vs hk_lt).1
        rw [hnbr]
        simp [hgt, hkm]
      · have hk_eq : k = Q.length := by
          rcases hstop with hk_eq | hkm
          · exact hk_eq
          · omega
        have hvk_z : vs[k]'(by omega) = z := by subst hk_eq; exact hvs_last
        have hnbr : nbrEdge G ψ (vs[k]'(by omega)) (altStepColor α β k) = none := by
          rw [hvk_z, hk_eq]; exact maxAltPath_end_nbrEdge_none hmax hβy
        rw [hnbr]
        simp [hgt]
    have hhm_end : (if maxLen < (fanMaxPath G κ φ α β x F).1.length then 1 else 0) = 0 →
        (vs[k]'(by omega)).val = (fanMaxPath G κ φ α β x F).2.val := by
      intro h0
      rw [hres1, List.length_cons] at h0
      have hle : Q.length + 1 ≤ maxLen := by
        by_contra hlt; push Not at hlt; simp [hlt] at h0
      have hk_eq : k = Q.length := by
        rcases hstop with hk_eq | hkm <;> omega
      rw [hres2, ← hvs_last]; congr 2
    sep_step from ⟨n, es, hloop, head, next, Δ, κ, ψ, vs[k]'(by omega), altStepColor α β k, k + 1, maxLen⟩
    have hhasMore_eq : hasMore = if maxLen < (fanMaxPath G κ φ α β x F).1.length then 1 else 0 := by
      rw [hhasMore]; exact hprobe_eq
    have hPlen_final : ((fanMaxPath G κ φ α β x F).1.take maxLen).length = k + 1 := by
      rw [hP_eq, hPlen_eq]
    sep_step from ⟨es.length, ψ, F, fanCap⟩
    sep_run
    · rw [hP_eq]
    · rw [← hPlen_final]
      have hrem_nonneg : (0 : ℤ) ≤ ((maxLen : ℤ) - ((k : ℤ) + 1) + 0) * (tracePathStepCost Δ : ℤ) := by
        have : (0 : ℤ) ≤ (maxLen : ℤ) - ((k : ℤ) + 1) + 0 := by omega
        positivity
      calc
        $ (((maxLen : ℤ) - (↑k + 1) + 0) * ↑(tracePathStepCost Δ) + 45 * ↑F.length + 40 * ↑Δ + 140 -
              2 - ↑(40 * Δ + 60) - 9 - ↑(45 * F.length + 30) - 23) *
            (outP ↦ ((fanMaxPath G κ φ α β x F).1.take maxLen).length)
          ≤ Assn.gc * (outP ↦ ((fanMaxPath G κ φ α β x F).1.take maxLen).length) :=
            Assn.mul_le_mul_of_le (Assn.credits_le_gc (by omega)) le_rfl
        _ = (outP ↦ ((fanMaxPath G κ φ α β x F).1.take maxLen).length) * Assn.gc := mul_comm _ _
    · exact hPlen_final.symm
    · rw [hvsk_eq]
      dsimp only [G] at hhm_end ⊢
      constructor
      · intro h
        rcases h with h1 | hne
        · left
          by_contra hle; push Not at hle
          have hnot : ¬ maxLen < (fanMaxPath (EdgeGraph.ofEdgeList es hloop) κ φ α β x F).1.length := by omega
          simp [hnot] at h1
        · by_cases hgt : maxLen < (fanMaxPath (EdgeGraph.ofEdgeList es hloop) κ φ α β x F).1.length
          · exact Or.inl hgt
          · right
            have h0 : (if maxLen < (fanMaxPath (EdgeGraph.ofEdgeList es hloop) κ φ α β x F).1.length then 1 else 0) = 0 := by
              simp [hgt]
            have hv := hhm_end h0
            intro heq; exact hne (by rw [hv, heq])
      · intro h
        rcases h with hgt | hne
        · left; simp [hgt]
        · by_cases hgt : maxLen < (fanMaxPath (EdgeGraph.ofEdgeList es hloop) κ φ α β x F).1.length
          · left; simp [hgt]
          · right
            have h0 : (if maxLen < (fanMaxPath (EdgeGraph.ofEdgeList es hloop) κ φ α β x F).1.length then 1 else 0) = 0 := by
              simp [hgt]
            have hv := hhm_end h0
            intro heq; exact hne (Fin.ext (by rw [← hv]; exact heq))
  · -- Loop entry remaining goals
    unfold traceFanPathCost tracePathStepCost
    push_cast
    ring_nf
    omega
  · rw [hcurV]; exact congrArg Fin.val (List.getD_eq_getElem vs y (by omega : 0 < vs.length) ▸ hvs0).symm

/-- Proof that `traceFanMaxPathProg` meets `traceFanMaxPathSpec` under every private region. -/
theorem traceFanMaxPathProg_meetsPriv {w : ℕ} {p : Program}
    {f otherEndP findEdgeP shiftP unshiftP probeP : ℕ}
    (hp : p.procs[f]? = some (traceFanMaxPathProg otherEndP findEdgeP shiftP unshiftP probeP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30))
    (hfind : MeetsPriv w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hshift : MeetsPriv w p shiftP ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30))
    (hunshift : MeetsPriv w p unshiftP ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30))
    (hprobe : MeetsPriv w p probeP ((probeHasMoreSpec w).withCost fun a _ => 40 * a.Δ + 60)) :
    MeetsPriv w p f ((traceFanMaxPathSpec w).withCost fun a _ => traceFanPathCost a.F.length a.maxLen a.Δ) :=
  fun isPriv => traceFanMaxPathProg_omeets isPriv hp (hoth isPriv) (hfind isPriv) (hshift isPriv)
    (hunshift isPriv) (hprobe isPriv)

/-- Proof that `traceFanMaxPathProg` meets `traceFanMaxPathSpec`. -/
theorem traceFanMaxPathProg_meets {w : ℕ} {p : Program}
    {f otherEndP findEdgeP shiftP unshiftP probeP : ℕ}
    (hp : p.procs[f]? = some (traceFanMaxPathProg otherEndP findEdgeP shiftP unshiftP probeP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30))
    (hfind : Meets w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hshift : Meets w p shiftP ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30))
    (hunshift : Meets w p unshiftP ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30))
    (hprobe : Meets w p probeP ((probeHasMoreSpec w).withCost fun a _ => 40 * a.Δ + 60)) :
    Meets w p f ((traceFanMaxPathSpec w).withCost fun a _ => traceFanPathCost a.F.length a.maxLen a.Δ) :=
  meets_iff_omeets_none.mpr <|
    traceFanMaxPathProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)
      (meets_iff_omeets_none.mp hfind) (meets_iff_omeets_none.mp hshift)
      (meets_iff_omeets_none.mp hunshift) (meets_iff_omeets_none.mp hprobe)

end Vizing.MSVAProg
