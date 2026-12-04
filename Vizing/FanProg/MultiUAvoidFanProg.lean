module

public import Vizing.FanProg.MultiFanProg
public import Vizing.DS9.UCompMulti
public import Vizing.Multi.MultiUAvoid
public import WordRAM.Syntax

/-!
# `U`-avoiding multigraph Vizing fan construction (`uAvoidingMultiVizingFanProg`, Lemma A.5)

Implements and verifies Lemma A.5 (`vizing-for-multi.tex`, lines 60–65; `EdgeGraph.uAvoidingMultiVizingFan`
in `Vizing/Multi/MultiUAvoid.lean`) on `(ColoringDS, UCompDS)`:

* `uMultiFanAddLeafProg`: appends leaf `(vNext, eNext, pCur)` to `(vBuf, eBuf, pBuf)`, marks
  `seenVertex[vNext] := 1`, fetches `mu` distinct `U`-avoiding missing colors at `vNext` via
  `uMultiMissingColors` into `cBuf[off .. off + mu - 1]`, checks the stopping condition via
  `multiCheckLeafColorsProg`, and either returns `0` (stop) or enqueues all `mu` colors via
  `multiEnqueueColorsProg` (`OMeets`, `420 * mu + 310` steps).
* `uMultiFanStepProg`: pops one queue entry `(cCur, pCur)`, looks up the `cCur`-colored edge
  `eNext` incident to `u` and its other endpoint `vNext`, and if `vNext` is unseen calls
  `uMultiFanAddLeafProg`, refunding `420 * mu + 345` credits on skip (`O(1)` amortized skip).
* `uAvoidingMultiVizingFanLoopProg`: runs the queue-driven expansion loop from an initialized first
  leaf via `uMultiFanStepProg` until stopping (`done = 1`) and returns `k`
  (`OMeets`, `1000 * G.deg u + 500` steps).
* `uAvoidingMultiVizingFanProg`: combines initial leaf creation (`fUAddLeaf`),
  `uAvoidingMultiVizingFanLoopProg`, and `multiFanCleanupProg` to build a `U`-avoiding multigraph
  Vizing fan `F` of `uEdge ∈ U` in `1090 * G.deg uEdge.center + 420 * mu + 960` oracle steps.
* `lemma_A_5_prog`: Lemma A.5 packaged at `O(Δ)` oracle time (`1090 * vCap + 420 * mu + 960` steps
  for any capacity `vCap ≥ G.deg uEdge.center`).

Note on color-enqueue order: the proof of Lemma A.3/A.5 (`vizing-for-multi.tex`, line 44) picks
"some edge" at each step, and while the pure model fixes one choice by sorting `C'`,
`uAvoidingMultiVizingFanProg` enqueues each leaf's colors in the order returned by
`uMultiMissingColors` (avoiding a sort that would break `O(Δ)`) and proves the properties callers
use (`IsMultiUAvoiding`, `IsMultiVizingFanOfUEdge`, and the size bound
`(k - 1) * mu ≤ G.deg uEdge.center - 1`); this is a choice the paper leaves open, not a departure.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `UMultiFanLoopInv`: `MultiFanLoopInv` plus the `U`-avoiding color-set invariant -/

/-- Loop invariant for `uAvoidingMultiVizingFanLoopProg`: `MultiFanLoopInv` together with
`l.colors ⊆ miss_χ(l.vertex) \ C_U(l.vertex)` for every leaf `l` in `st.acc`. -/
structure UMultiFanLoopInv (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (μ : ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ)) (u v e vCap cCap : ℕ)
    (st : MultiFanLoopSt) : Prop where
  base : MultiFanLoopInv cCfg G μ χ u v e vCap cCap st
  avoid : ∀ l ∈ st.acc, l.colors ⊆ G.miss cCfg.κ χ l.vertex \ assignedColors U l.vertex

theorem UMultiFanLoopInv.step_skip {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {U : Finset (UComponent ℕ ℕ)} {u v e vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : UMultiFanLoopInv cCfg G μ χ U u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (hqHead_lt : st.qHead < st.qTail)
    {eNext vNext : ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (st.qColUsed.getD st.qHead 0))
    (hvN_mem : vNext ∈ st.acc.map (·.vertex)) :
    UMultiFanLoopInv cCfg G μ χ U u v e vCap cCap
      ⟨st.acc, st.qHead + 1, st.qTail, 0, st.vL, st.eL, st.pL, st.csUsed, st.cRem,
        st.seenVL, st.seenCL, st.qColUsed, st.qParUsed⟩ :=
  ⟨hL.base.step_skip hχ hdone0 hqHead_lt heN_mem heN_ends hceN hvN_mem, hL.avoid⟩

theorem UMultiFanLoopInv.step_stop {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {U : Finset (UComponent ℕ ℕ)} {u v e vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : UMultiFanLoopInv cCfg G μ χ U u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (hqHead_lt : st.qHead < st.qTail)
    (hk_lt : st.acc.length < vCap)
    (hmu_rem : μ ≤ st.cRem.length)
    {eNext vNext : ℕ} {outL seenCL' : List ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (st.qColUsed.getD st.qHead 0))
    (hvN_lt : vNext < cCfg.n)
    (hvN_not_mem : vNext ∉ st.acc.map (·.vertex))
    (hout_len : outL.length = μ) (hout_nd : outL.Nodup)
    (hout_avoid : outL.toFinset ⊆ G.miss cCfg.κ χ vNext \ assignedColors U vNext)
    (hseen_eq : seenCL' = st.seenCL)
    (hex_hit : ∃ c ∈ outL, 0 < st.seenCL.getD c 0 ∨ c ∈ G.miss cCfg.κ χ u) :
    let leaf' : MultiFanLeaf ℕ ℕ := ⟨vNext, eNext, outL.toFinset, st.qParUsed.getD st.qHead 0⟩
    UMultiFanLoopInv cCfg G μ χ U u v e vCap cCap
      ⟨st.acc ++ [leaf'], st.qHead + 1, st.qTail, 1,
        st.vL.set st.acc.length vNext, st.eL.set st.acc.length eNext,
        st.pL.set st.acc.length (st.qParUsed.getD st.qHead 0),
        st.csUsed ++ outL, st.cRem.drop μ, st.seenVL.set vNext 1, seenCL',
        st.qColUsed, st.qParUsed⟩ := by
  have hout_miss : outL.toFinset ⊆ G.miss cCfg.κ χ vNext :=
    Finset.Subset.trans hout_avoid Finset.sdiff_subset
  refine ⟨hL.base.step_stop hχ hdone0 hqHead_lt hk_lt hmu_rem heN_mem heN_ends hceN hvN_lt
    hvN_not_mem hout_len hout_nd hout_miss hseen_eq hex_hit, ?_⟩
  intro l hl
  rw [List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact hL.avoid l hl
  · exact hout_avoid

theorem UMultiFanLoopInv.step_continue {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {U : Finset (UComponent ℕ ℕ)} {u v e vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : UMultiFanLoopInv cCfg G μ χ U u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (hqHead_lt : st.qHead < st.qTail)
    (hk_lt : st.acc.length < vCap)
    (hmu_rem : μ ≤ st.cRem.length)
    {eNext vNext : ℕ} {outL seenCL' : List ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (st.qColUsed.getD st.qHead 0))
    (hvN_lt : vNext < cCfg.n)
    (hvN_not_mem : vNext ∉ st.acc.map (·.vertex))
    (hout_len : outL.length = μ) (hout_nd : outL.Nodup)
    (hout_avoid : outL.toFinset ⊆ G.miss cCfg.κ χ vNext \ assignedColors U vNext)
    (hall_ok : ∀ c ∈ outL, st.seenCL.getD c 0 = 0 ∧ c ∉ G.miss cCfg.κ χ u)
    (hseen'_len : seenCL'.length = st.seenCL.length)
    (hseen'_iff : ∀ col < st.seenCL.length,
      0 < seenCL'.getD col 0 ↔ (0 < st.seenCL.getD col 0 ∨ col ∈ outL)) :
    let leaf' : MultiFanLeaf ℕ ℕ := ⟨vNext, eNext, outL.toFinset, st.qParUsed.getD st.qHead 0⟩
    UMultiFanLoopInv cCfg G μ χ U u v e vCap cCap
      ⟨st.acc ++ [leaf'], st.qHead + 1, st.qTail + μ, 0,
        st.vL.set st.acc.length vNext, st.eL.set st.acc.length eNext,
        st.pL.set st.acc.length (st.qParUsed.getD st.qHead 0),
        st.csUsed ++ outL, st.cRem.drop μ, st.seenVL.set vNext 1, seenCL',
        st.qColUsed ++ outL, st.qParUsed ++ List.replicate μ st.acc.length⟩ := by
  have hout_miss : outL.toFinset ⊆ G.miss cCfg.κ χ vNext :=
    Finset.Subset.trans hout_avoid Finset.sdiff_subset
  refine ⟨hL.base.step_continue hχ hdone0 hqHead_lt hk_lt hmu_rem heN_mem heN_ends hceN hvN_lt
    hvN_not_mem hout_len hout_nd hout_miss hall_ok hseen'_len hseen'_iff, ?_⟩
  intro l hl
  rw [List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact hL.avoid l hl
  · exact hout_avoid

/-! ### `uMultiFanAddLeafProg`: add one leaf with `uMultiMissingColors` -/

/-- Context bundled for `uMultiFanAddLeafSpec`. -/
structure UMultiAddLeafCtx where
  base : MultiAddLeafCtx
  uCfg : UCompCfg
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)

/-- Write `(vNext, eNext, pCur)` at index `k`, mark `seenVertex[vNext] := 1`, fetch `mu` distinct
`U`-avoiding missing colors at `vNext` via `uMultiMissingColors` into `cBuf[off .. off + mu - 1]`,
check the stopping condition, and either return `0` (stop) or enqueue all `mu` colors and return
`qTail + mu`. -/
wram_def uMultiFanAddLeafProg (fUMultiMiss fCheckLeaf fEnqueue : ℕ)
    (cH, uH, u, vNext, eNext, pCur, k, off, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail) {
  mem[vBuf + k] := vNext
  mem[eBuf + k] := eNext
  mem[pBuf + k] := pCur
  mem[seenVertex + vNext] := 1
  cDst := cBuf + off
  rMiss := fUMultiMiss(cH, uH, vNext, mu, cDst)
  hit := fCheckLeaf(cH, u, cBuf, off, mu, seenColor)
  if hit == 1 {
    return 0
  } else {
    qNew := fEnqueue(cBuf, off, mu, k, seenColor, qCol, qPar, qTail)
    return qNew
  }
}

/-- Specification of `uMultiFanAddLeafProg`. -/
def uMultiFanAddLeafSpec (w : ℕ) : OSpec DictState UMultiAddLeafCtx where
  pre := fun ctx args ds =>
    let b := ctx.base
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, uH, b.u, b.vNext, b.eNext, b.pCur, b.k, b.off, b.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, b.qTail] ∧
        b.cCfg.mode = .multi ∧
        b.G.IsSeparable b.cCfg.κ b.χ ctx.U ∧
        b.u < b.cCfg.n ∧ b.vNext < b.cCfg.n ∧
        0 < b.mu ∧ b.G.deg b.vNext + b.mu ≤ b.cCfg.κ ∧
        b.k < b.vCap ∧ b.vL.length = b.vCap ∧ b.eL.length = b.vCap ∧ b.pL.length = b.vCap ∧
        b.csUsed.length = b.off ∧ b.off + b.mu ≤ b.cCap ∧
        b.csUsed.length + b.cRem.length = b.cCap ∧
        b.seenVL.length = b.cCfg.n ∧ b.seenCL.length = b.cCfg.κ + 1 ∧
        b.qColUsed.length = b.qTail ∧ b.qParUsed.length = b.qTail ∧
        b.qTail ≤ b.qCap ∧
        (∀ outL : List ℕ, outL.length = b.mu → outL.Nodup →
          outL.toFinset ⊆ b.G.miss b.cCfg.κ b.χ b.vNext →
          (∀ c ∈ outL, b.seenCL.getD c 0 = 0 ∧ c ∉ b.G.miss b.cCfg.κ b.χ b.u) →
          b.qTail + b.mu ≤ b.qCap ∧ b.qTail + b.mu < 2 ^ w)⌝ *
      coloringDS w cH b.cCfg b.G b.χ ds *
      uCompDS w uH b.cCfg ctx.uCfg b.G b.χ ctx.U ctx.idMap ds *
      Assn.list vBuf b.vL * Assn.list eBuf b.eL * Assn.list pBuf b.pL *
      Assn.list cBuf (b.csUsed ++ b.cRem) *
      Assn.list seenVertex b.seenVL * Assn.list seenColor b.seenCL *
      Assn.list qCol (b.qColUsed ++ List.replicate (b.qCap - b.qTail) 0) *
      Assn.list qPar (b.qParUsed ++ List.replicate (b.qCap - b.qTail) 0)
  post := fun ctx args ds qNew ds' =>
    let b := ctx.base
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (outL : List ℕ) (seenCL' : List ℕ),
      let qTail' := if qNew = 0 then b.qTail else b.qTail + b.mu
      let qCol' := if qNew = 0 then b.qColUsed else b.qColUsed ++ outL
      let qPar' := if qNew = 0 then b.qParUsed else b.qParUsed ++ List.replicate b.mu b.k
      ⌜args = [cH, uH, b.u, b.vNext, b.eNext, b.pCur, b.k, b.off, b.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, b.qTail] ∧
        ds' = ds ∧
        outL.length = b.mu ∧ outL.Nodup ∧
        outL.toFinset ⊆ b.G.miss b.cCfg.κ b.χ b.vNext \ assignedColors ctx.U b.vNext ∧
        outL.toFinset.card = b.mu ∧
        (qNew = 0 ∨ qNew = b.qTail + b.mu) ∧
        (qNew = 0 →
          (∃ c ∈ outL, 0 < b.seenCL.getD c 0 ∨ c ∈ b.G.miss b.cCfg.κ b.χ b.u) ∧
          seenCL' = b.seenCL) ∧
        (qNew ≠ 0 →
          qNew = b.qTail + b.mu ∧
          b.qTail + b.mu ≤ b.qCap ∧
          (∀ c ∈ outL, b.seenCL.getD c 0 = 0 ∧ c ∉ b.G.miss b.cCfg.κ b.χ b.u) ∧
          seenCL'.length = b.seenCL.length ∧
          (∀ col < b.seenCL.length, 0 < seenCL'.getD col 0 ↔
            (0 < b.seenCL.getD col 0 ∨ col ∈ outL)))⌝ *
      coloringDS w cH b.cCfg b.G b.χ ds *
      uCompDS w uH b.cCfg ctx.uCfg b.G b.χ ctx.U ctx.idMap ds *
      Assn.list vBuf (b.vL.set b.k b.vNext) *
      Assn.list eBuf (b.eL.set b.k b.eNext) *
      Assn.list pBuf (b.pL.set b.k b.pCur) *
      Assn.list cBuf ((b.csUsed ++ outL) ++ b.cRem.drop b.mu) *
      Assn.list seenVertex (b.seenVL.set b.vNext 1) *
      Assn.list seenColor seenCL' *
      Assn.list qCol (qCol' ++ List.replicate (b.qCap - qTail') 0) *
      Assn.list qPar (qPar' ++ List.replicate (b.qCap - qTail') 0)

theorem uMultiFanAddLeafProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUMultiMiss fCheckLeaf fEnqueue : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uMultiFanAddLeafProg fUMultiMiss fCheckLeaf fEnqueue))
    (isPriv : ℕ → Bool)
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMultiMiss
      ((uMultiMissingColorsSpec w).withCost fun x _ => 210 * x.2.2.2.2.2.2.2.1 + 180))
    (hCheck : OMeets (rdictOracle w dp isPriv) w p fCheckLeaf
      ((multiCheckLeafColorsSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35))
    (hEnq : OMeets (rdictOracle w dp isPriv) w p fEnqueue
      (((multiEnqueueColorsSpec w).withCost fun x _ => 65 * x.2.1 + 35).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uMultiFanAddLeafSpec w).withCost fun ctx _ => 420 * ctx.base.mu + 310) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ctx with hmode hsep hu hv hmu_pos hdeg hk_lt hvL heL hpL hcs_len hoff_cap hcs_rem
    hseenVL hseenCL hqCol_len hqPar_len hqTail_le hCap_cont
  sep_words
  have hW : ColoringWordOk w ctx.base.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hmu_rem : ctx.base.mu ≤ ctx.base.cRem.length := by omega
  have hcs_ne : (ctx.base.csUsed ++ ctx.base.cRem) ≠ [] := by
    intro h
    have h0 : (ctx.base.csUsed ++ ctx.base.cRem).length = 0 := congrArg List.length h
    rw [List.length_append] at h0; omega
  have hcBuf_bound : cBuf + (ctx.base.csUsed ++ ctx.base.cRem).length ≤ 2 ^ w := by
    have h : (ctx.base.csUsed ++ ctx.base.cRem) ≠ [] →
        cBuf + (ctx.base.csUsed ++ ctx.base.cRem).length ≤ 2 ^ w := by assumption
    exact h hcs_ne
  have hcDst_lt : cBuf + ctx.base.off < 2 ^ w := by
    simp only [List.length_append] at hcBuf_bound; omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step; subst hcDst
  have hsplit : Assn.list cBuf (ctx.base.csUsed ++ ctx.base.cRem) =
      Assn.list cBuf ctx.base.csUsed * Assn.list (cBuf + ctx.base.off) (ctx.base.cRem.take ctx.base.mu) *
        Assn.list (cBuf + ctx.base.off + ctx.base.mu) (ctx.base.cRem.drop ctx.base.mu) := by
    have hr : ctx.base.cRem = ctx.base.cRem.take ctx.base.mu ++ ctx.base.cRem.drop ctx.base.mu :=
      (List.take_append_drop ctx.base.mu ctx.base.cRem).symm
    conv_lhs => rw [hr]
    rw [Assn.list_append, Assn.list_append, hcs_len, List.length_take, Nat.min_eq_left hmu_rem,
      mul_assoc]
  sep_apply hsplit.le
  sep_step from (ctx.base.cCfg, ctx.uCfg, ctx.base.G, ctx.base.χ, ctx.U, ctx.idMap,
      ctx.base.vNext, ctx.base.mu, ctx.base.cRem.take ctx.base.mu) with
    hout_len hout_nd hout_res
  have hout_avoid : outL.toFinset ⊆
      ctx.base.G.miss ctx.base.cCfg.κ ctx.base.χ ctx.base.vNext \ assignedColors ctx.U ctx.base.vNext :=
    hout_res.1
  have hout_card : outL.toFinset.card = ctx.base.mu := hout_res.2
  have hout_sub : outL.toFinset ⊆ ctx.base.G.miss ctx.base.cCfg.κ ctx.base.χ ctx.base.vNext :=
    Finset.Subset.trans hout_avoid Finset.sdiff_subset
  have hjoin : Assn.list cBuf ctx.base.csUsed * Assn.list (cBuf + ctx.base.off) outL *
        Assn.list (cBuf + ctx.base.off + ctx.base.mu) (ctx.base.cRem.drop ctx.base.mu) =
      Assn.list cBuf ((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu) := by
    rw [Assn.list_append, Assn.list_append, List.length_append, hcs_len, hout_len, Nat.add_assoc]
  sep_apply hjoin.le
  have hcs_get : ∀ (t : ℕ) (ht : t < ctx.base.mu),
      ((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).getD (ctx.base.off + t) 0 =
        outL[t]'(by omega) := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by simp [hcs_len, hout_len]; omega),
      List.getElem_append_left (by simp [hcs_len, hout_len]; omega),
      List.getElem_append_right (by rw [hcs_len]; omega)]
    simp [hcs_len]
  have hcs_bounds : ∀ t < ctx.base.mu,
      1 ≤ ((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).getD (ctx.base.off + t) 0 ∧
      ((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).getD (ctx.base.off + t) 0 ≤
        ctx.base.cCfg.κ := by
    intro t ht
    rw [hcs_get t ht]
    have hmem : outL[t]'(by omega) ∈ ctx.base.G.miss ctx.base.cCfg.κ ctx.base.χ ctx.base.vNext :=
      hout_sub (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
    exact (EdgeGraph.mem_miss.mp hmem).1
  sep_step from (ctx.base.cCfg, ctx.base.G, ctx.base.χ, ctx.base.u, ctx.base.off, ctx.base.mu,
      (ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu, ctx.base.seenCL) with
    hhit_le hhit_iff
  sep_step
  · have hex_hit : ∃ c ∈ outL,
        0 < ctx.base.seenCL.getD c 0 ∨ c ∈ ctx.base.G.miss ctx.base.cCfg.κ ctx.base.χ ctx.base.u := by
      obtain ⟨t, ht, htor⟩ := hhit_iff.mp hcond
      rw [hcs_get t ht] at htor
      exact ⟨outL[t]'(by omega), List.getElem_mem (by omega), htor⟩
    sep_step
    exact fun _ => ⟨hex_hit, rfl⟩
  · have hhit0 : hit ≠ 1 := hcond
    have hall_ok : ∀ c ∈ outL,
        ctx.base.seenCL.getD c 0 = 0 ∧ c ∉ ctx.base.G.miss ctx.base.cCfg.κ ctx.base.χ ctx.base.u := by
      intro c hc
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
      have hnot : ¬ (0 < ctx.base.seenCL.getD (((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).getD (ctx.base.off + t) 0) 0 ∨
          ((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).getD (ctx.base.off + t) 0 ∈
            ctx.base.G.miss ctx.base.cCfg.κ ctx.base.χ ctx.base.u) :=
        fun h => hhit0 (hhit_iff.mpr ⟨t, by omega, h⟩)
      rw [hcs_get t (by omega)] at hnot
      push Not at hnot
      exact ⟨by omega, hnot.2⟩
    obtain ⟨hqCap_ok, hqW_ok⟩ := hCap_cont outL hout_len hout_nd hout_sub hall_ok
    have hcs_lt_seen : ∀ t < ctx.base.mu,
        ((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).getD (ctx.base.off + t) 0 <
          ctx.base.seenCL.length := by
      intro t ht; have := (hcs_bounds t ht).2; omega
    have hdrop_take : (((ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu).drop ctx.base.off).take ctx.base.mu = outL := by
      rw [List.drop_append_of_le_length (by simp [hcs_len, hout_len]),
        List.drop_append_of_le_length (by omega), ← hcs_len, List.drop_length, List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    sep_step from (ctx.base.off, ctx.base.mu, ctx.base.k, ctx.base.qTail, ctx.base.qCap,
        (ctx.base.csUsed ++ outL) ++ ctx.base.cRem.drop ctx.base.mu,
        ctx.base.seenCL, ctx.base.qColUsed, ctx.base.qParUsed) with
      hseen'_len hseen'_iff
    rw [hdrop_take] at hseen'_iff ⊢
    have hne0 : qNew ≠ 0 := by omega
    sep_step
    · simp [hne0]
    · simp [hne0]
    · intro _; exact ⟨by omega, hqCap_ok, hall_ok, hseen'_len, hseen'_iff⟩

/-! ### `uAvoidingMultiVizingFanLoopProg`: `U`-avoiding expansion loop + cleanup -/

/-- Context bundled for `uAvoidingMultiVizingFanLoopSpec`. -/
structure UMultiFanLoopCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  uEdge : UEdge ℕ ℕ
  mu : ℕ
  vCap : ℕ
  cCap : ℕ
  qCap : ℕ
  st0 : MultiFanLoopSt

/-! ### `uMultiFanStepProg`: one queue-driven expansion step of Lemma A.5 -/

/-- One queue step of Lemma A.5: pops `(qCol[qHead], qPar[qHead])`, finds the edge `eNext` of
that color incident to `u` and its other endpoint `vNext`, and if `seenVertex[vNext] == 0` calls
`fUAddLeaf`. Returns `0` on skip, `1` on stop, or `qNew + 1` on continue. -/
wram_def uMultiFanStepProg (fEdgeOfColor fOtherEnd fUAddLeaf : ℕ)
    (cH, uH, u, k, off, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qHead, qTail) {
  cCur := mem[qCol + qHead]
  pCur := mem[qPar + qHead]
  rEdge := fEdgeOfColor(cH, u, cCur)
  eNext := rEdge - 1
  vNext := fOtherEnd(cH, eNext, u)
  sv := mem[seenVertex + vNext]
  if sv == 0 {
    qNew := fUAddLeaf(cH, uH, u, vNext, eNext, pCur, k, off, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail)
    if qNew == 0 {
      return 1
    } else {
      return qNew + 1
    }
  } else {
    return 0
  }
}

/-- Postcondition body of `uMultiFanStepSpec` for a specific output state `st'`. -/
def uMultiFanStepPostBody (w : ℕ) (ctx : UMultiFanLoopCtx) (args : List ℕ) (ds : DictState)
    (res : ℕ) (ds' : DictState) (cH uH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar : ℕ)
    (st' : MultiFanLoopSt) : Assn :=
  ⌜args = [cH, uH, ctx.uEdge.center, ctx.st0.acc.length, ctx.st0.acc.length * ctx.mu, ctx.mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
      ctx.st0.qHead, ctx.st0.qTail] ∧
    ds' = ds ∧
    st'.qHead = ctx.st0.qHead + 1 ∧
    UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
      ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap st' ∧
    (res = 0 → st'.acc.length = ctx.st0.acc.length ∧ st'.qTail = ctx.st0.qTail ∧ st'.done = 0) ∧
    (res = 1 → st'.acc.length = ctx.st0.acc.length + 1 ∧ st'.qTail = ctx.st0.qTail ∧ st'.done = 1) ∧
    (1 < res → st'.acc.length = ctx.st0.acc.length + 1 ∧
      st'.qTail = ctx.st0.qTail + ctx.mu ∧ res = st'.qTail + 1 ∧ st'.done = 0)⌝ *
  coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
  uCompDS w uH ctx.cCfg ctx.uCfg ctx.G ctx.χ ctx.U ctx.idMap ds *
  Assn.list vBuf st'.vL * Assn.list eBuf st'.eL * Assn.list pBuf st'.pL *
  Assn.list cBuf (st'.csUsed ++ st'.cRem) *
  Assn.list seenVertex st'.seenVL * Assn.list seenColor st'.seenCL *
  Assn.list qCol (st'.qColUsed ++ List.replicate (ctx.qCap - st'.qTail) 0) *
  Assn.list qPar (st'.qParUsed ++ List.replicate (ctx.qCap - st'.qTail) 0) *
  $ (if res = 0 then 420 * ctx.mu + 345 else 0 : ℕ)

/-- Specification of `uMultiFanStepProg` with exact skip-branch credit refund
`$ (if res = 0 then 420 * mu + 345 else 0)`. -/
def uMultiFanStepSpec (w : ℕ) : OSpec DictState UMultiFanLoopCtx where
  pre := fun ctx args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, uH, ctx.uEdge.center, ctx.st0.acc.length, ctx.st0.acc.length * ctx.mu, ctx.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
          ctx.st0.qHead, ctx.st0.qTail] ∧
        ctx.cCfg.mode = .multi ∧
        (∀ x y : ℕ, ctx.G.mult x y ≤ ctx.mu) ∧
        ctx.G.IsSeparable ctx.cCfg.κ ctx.χ ctx.U ∧
        UComponent.edge ctx.uEdge ∈ ctx.U ∧
        (∀ x < ctx.cCfg.n, ctx.G.deg x + ctx.mu ≤ ctx.cCfg.κ) ∧
        ctx.G.deg ctx.uEdge.center ≤ ctx.vCap ∧ ctx.G.deg ctx.uEdge.center + ctx.mu ≤ ctx.cCap ∧
        ctx.G.deg ctx.uEdge.center ≤ ctx.qCap ∧
        ctx.st0.done = 0 ∧
        UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
          ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap ctx.st0⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      uCompDS w uH ctx.cCfg ctx.uCfg ctx.G ctx.χ ctx.U ctx.idMap ds *
      Assn.list vBuf ctx.st0.vL * Assn.list eBuf ctx.st0.eL * Assn.list pBuf ctx.st0.pL *
      Assn.list cBuf (ctx.st0.csUsed ++ ctx.st0.cRem) *
      Assn.list seenVertex ctx.st0.seenVL * Assn.list seenColor ctx.st0.seenCL *
      Assn.list qCol (ctx.st0.qColUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0) *
      Assn.list qPar (ctx.st0.qParUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0) *
      $ (420 * ctx.mu + 490 : ℕ)
  post := fun ctx args ds res ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (st' : MultiFanLoopSt),
      uMultiFanStepPostBody w ctx args ds res ds'
        cH uH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar st'

theorem uMultiFanStepProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd fUAddLeaf : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uMultiFanStepProg fEdgeOfColor fOtherEnd fUAddLeaf))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hUAdd : OMeets (rdictOracle w dp isPriv) w p fUAddLeaf
      ((uMultiFanAddLeafSpec w).withCost fun ctx _ => 420 * ctx.base.mu + 310)) :
    OMeets (rdictOracle w dp isPriv) w p f (uMultiFanStepSpec w) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ctx with hmode hμ hU heU hdeg hvCap hcCap hqCap hdone0 hUL
  sep_words
  have hL := hUL.base
  have hχ : ctx.G.IsPartialColoring ctx.cCfg.κ ctx.χ := by assumption
  have hW : ColoringWordOk w ctx.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hG_edges : ctx.G.edges = Finset.range ctx.cCfg.m := by assumption
  have he_valid : ctx.G.IsUEdge ctx.cCfg.κ ctx.χ ctx.uEdge := hU.1 (.edge ctx.uEdge) heU
  obtain ⟨he, hends, hnone, _⟩ := he_valid
  sep_apply coloringDS_le_ends w cH ctx.cCfg ctx.G ctx.χ ds
  have hends_lt : ∀ e' ∈ ctx.G.edges, ∀ x ∈ ctx.G.ends e', x < ctx.cCfg.n := by assumption
  have hu : ctx.uEdge.center < ctx.cCfg.n := hends_lt ctx.uEdge.edge he _ (hends ▸ Sym2.mem_mk_left _ _)
  have hmu_pos : 1 ≤ ctx.mu :=
    le_trans (Finset.card_pos.mpr ⟨ctx.uEdge.edge, Finset.mem_filter.mpr ⟨he, hends⟩⟩)
      (hμ ctx.uEdge.center ctx.uEdge.leaf)
  have hdeg_u_lt_w : ctx.G.deg ctx.uEdge.center + ctx.mu < 2 ^ w := by
    have := hdeg ctx.uEdge.center hu; have := hW.κ_lt; omega
  have hinv0 := hdone0 ▸ hL.build
  have hqTail_deg : ctx.st0.qTail ≤ ctx.G.deg ctx.uEdge.center - 1 :=
    hinv0.mul_le_deg_sub_one hχ he hends hnone
  have hqHead_lt : ctx.st0.qHead < ctx.st0.qTail := hinv0.qHead_lt_qTail hμ he hends hnone
  have hqTail_mul : ctx.st0.qTail = ctx.st0.acc.length * ctx.mu := by simpa using hinv0.qTail_eq
  have hk_lt_deg : ctx.st0.acc.length < ctx.G.deg ctx.uEdge.center := by
    have : ctx.st0.acc.length ≤ ctx.st0.acc.length * ctx.mu := Nat.le_mul_of_pos_right _ hmu_pos
    omega
  have hqCol_len : ctx.st0.qColUsed.length = ctx.st0.qTail := hinv0.qCol_len
  have hqPar_len : ctx.st0.qParUsed.length = ctx.st0.qTail := hinv0.qPar_len
  have hqC_get : (ctx.st0.qColUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0)[ctx.st0.qHead]'(by
      simp [hqCol_len]; omega) = ctx.st0.qColUsed.getD ctx.st0.qHead 0 := by
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem ctx.st0.qColUsed 0 (by omega)]
  have hqP_get : (ctx.st0.qParUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0)[ctx.st0.qHead]'(by
      simp [hqPar_len]; omega) = ctx.st0.qParUsed.getD ctx.st0.qHead 0 := by
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem ctx.st0.qParUsed 0 (by omega)]
  obtain ⟨hp_lt, hc_in_p⟩ := hinv0.q_valid ctx.st0.qHead hqHead_lt
  simp only [↓reduceIte] at hp_lt
  have hc_bounds : 1 ≤ ctx.st0.qColUsed.getD ctx.st0.qHead 0 ∧
      ctx.st0.qColUsed.getD ctx.st0.qHead 0 ≤ ctx.cCfg.κ :=
    (EdgeGraph.mem_miss.mp (hinv0.colors_miss _ (List.getElem_mem hp_lt) hc_in_p)).1
  have hc_not_miss_u : ctx.st0.qColUsed.getD ctx.st0.qHead 0 ∉
      ctx.G.miss ctx.cCfg.κ ctx.χ ctx.uEdge.center :=
    Finset.disjoint_left.mp (hinv0.init_disjoint_miss _ (by simpa using hp_lt)) hc_in_p
  sep_step; rw [hqC_get] at hcCur; subst hcCur
  sep_step; rw [hqP_get] at hpCur; subst hpCur
  sep_step from (ctx.cCfg, ctx.G, ctx.χ) with hr0 hrsome
  have hr_ne0 : rEdge ≠ 0 := fun h0 => hc_not_miss_u (hr0.mp h0)
  obtain ⟨heN_mem, hu_eN, hceN⟩ := (hrsome (rEdge - 1)).mp (by omega)
  have heN_lt_m : rEdge - 1 < ctx.cCfg.m := Finset.mem_range.mp (hG_edges ▸ heN_mem)
  sep_step
  sep_step from (ctx.cCfg, ctx.G, ctx.χ, ds) with heN_ends hvN_lt hvN_ne
  have hseenVL_len : ctx.st0.seenVL.length = ctx.cCfg.n := hinv0.seenVL_len
  have hsv_get : ctx.st0.seenVL[vNext]'(by omega) = ctx.st0.seenVL.getD vNext 0 :=
    (List.getD_eq_getElem ctx.st0.seenVL 0 (by omega)).symm
  sep_step
  sep_step
  · have hvN_not_mem : vNext ∉ ctx.st0.acc.map (·.vertex) := fun hm => by
      have hpos := (hinv0.seenVL_pos_iff vNext hvN_lt).mpr hm
      rw [← hsv_get] at hpos; omega
    have hCap_step := hL.cap_step hχ hdone0 he hends hnone hqCap hdeg_u_lt_w (vNext := vNext)
    have hdeg_vN : ctx.G.deg vNext + ctx.mu ≤ ctx.cCfg.κ := hdeg vNext hvN_lt
    have hvL_len : ctx.st0.vL.length = ctx.vCap := hL.vL_len
    have heL_len : ctx.st0.eL.length = ctx.vCap := hL.eL_len
    have hpL_len : ctx.st0.pL.length = ctx.vCap := hL.pL_len
    have hcs_len : ctx.st0.csUsed.length = ctx.st0.acc.length * ctx.mu := hL.cs_len
    have hcs_rem : ctx.st0.csUsed.length + ctx.st0.cRem.length = ctx.cCap := hL.cs_rem
    have hseenCL_len : ctx.st0.seenCL.length = ctx.cCfg.κ + 1 := hinv0.seenCL_len
    sep_step from (⟨⟨ctx.cCfg, ctx.G, ctx.χ, ctx.uEdge.center, vNext, rEdge - 1,
        ctx.st0.qParUsed.getD ctx.st0.qHead 0,
        ctx.st0.acc.length, ctx.st0.acc.length * ctx.mu, ctx.mu, ctx.st0.qTail,
        ctx.vCap, ctx.cCap, ctx.qCap,
        ctx.st0.vL, ctx.st0.eL, ctx.st0.pL, ctx.st0.csUsed, ctx.st0.cRem,
        ctx.st0.seenVL, ctx.st0.seenCL, ctx.st0.qColUsed, ctx.st0.qParUsed⟩,
        ctx.uCfg, ctx.U, ctx.idMap⟩ : UMultiAddLeafCtx) with
      hout_len hout_nd hout_avoid hout_card hqN_cases hqN_stop hqN_cont
    have hmu_rem : ctx.mu ≤ ctx.st0.cRem.length := by
      have h1 : ctx.st0.qTail + ctx.mu ≤ ctx.cCap :=
        le_trans (Nat.add_le_add_right (le_trans hqTail_deg (Nat.sub_le _ _)) ctx.mu) hcCap
      have h2 : ctx.st0.qTail + ctx.st0.cRem.length = ctx.cCap := by
        rw [hqTail_mul, ← hcs_len]; exact hcs_rem
      exact Nat.le_of_add_le_add_left (h2.symm ▸ h1)
    have hk_lt_vCap : ctx.st0.acc.length < ctx.vCap := lt_of_lt_of_le hk_lt_deg hvCap
    let leaf' : MultiFanLeaf ℕ ℕ :=
      ⟨vNext, rEdge - 1, outL.toFinset, ctx.st0.qParUsed.getD ctx.st0.qHead 0⟩
    sep_step
    · obtain ⟨hex_hit, hseen_eq⟩ := hqN_stop hcond_1
      have hUL_stop := hUL.step_stop hχ hdone0 hqHead_lt hk_lt_vCap hmu_rem
        heN_mem heN_ends hceN hvN_lt hvN_not_mem hout_len hout_nd hout_avoid hseen_eq hex_hit
      simp only [hcond_1, ↓reduceIte]
      sep_step
      unfold uMultiFanStepPostBody
      sep_exists cH, uH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
        (⟨ctx.st0.acc ++ [leaf'], ctx.st0.qHead + 1, ctx.st0.qTail, 1,
          ctx.st0.vL.set ctx.st0.acc.length vNext, ctx.st0.eL.set ctx.st0.acc.length (rEdge - 1),
          ctx.st0.pL.set ctx.st0.acc.length (ctx.st0.qParUsed.getD ctx.st0.qHead 0),
          ctx.st0.csUsed ++ outL, ctx.st0.cRem.drop ctx.mu, ctx.st0.seenVL.set vNext 1, seenCL',
          ctx.st0.qColUsed, ctx.st0.qParUsed⟩ : MultiFanLoopSt)
      · intro _; simp
    · obtain ⟨hqN_eq, _, hall_ok, hseen'_len, hseen'_iff⟩ := hqN_cont hcond_1
      subst hqN_eq
      have hUL_cont := hUL.step_continue hχ hdone0 hqHead_lt hk_lt_vCap hmu_rem
        heN_mem heN_ends hceN hvN_lt hvN_not_mem hout_len hout_nd hout_avoid hall_ok hseen'_len hseen'_iff
      have hqTail'_deg : ctx.st0.qTail + ctx.mu ≤ ctx.G.deg ctx.uEdge.center - 1 :=
        hUL_cont.base.build.mul_le_deg_sub_one hχ he hends hnone
      have hqN1_lt_w : ctx.st0.qTail + ctx.mu + 1 < 2 ^ w := by omega
      simp only [hcond_1, ↓reduceIte]
      sep_step
      unfold uMultiFanStepPostBody
      sep_exists cH, uH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
        (⟨ctx.st0.acc ++ [leaf'], ctx.st0.qHead + 1, ctx.st0.qTail + ctx.mu, 0,
          ctx.st0.vL.set ctx.st0.acc.length vNext, ctx.st0.eL.set ctx.st0.acc.length (rEdge - 1),
          ctx.st0.pL.set ctx.st0.acc.length (ctx.st0.qParUsed.getD ctx.st0.qHead 0),
          ctx.st0.csUsed ++ outL, ctx.st0.cRem.drop ctx.mu, ctx.st0.seenVL.set vNext 1, seenCL',
          ctx.st0.qColUsed ++ outL,
          ctx.st0.qParUsed ++ List.replicate ctx.mu ctx.st0.acc.length⟩ : MultiFanLoopSt)
      · intro _; simp
  · have hvN_mem : vNext ∈ ctx.st0.acc.map (·.vertex) :=
      (hinv0.seenVL_pos_iff vNext hvN_lt).mp (by rw [← hsv_get]; omega)
    have hUL_skip := hUL.step_skip hχ hdone0 hqHead_lt heN_mem heN_ends hceN hvN_mem
    sep_step
    unfold uMultiFanStepPostBody
    sep_exists cH, uH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
      (⟨ctx.st0.acc, ctx.st0.qHead + 1, ctx.st0.qTail, 0,
        ctx.st0.vL, ctx.st0.eL, ctx.st0.pL, ctx.st0.csUsed, ctx.st0.cRem,
        ctx.st0.seenVL, ctx.st0.seenCL, ctx.st0.qColUsed, ctx.st0.qParUsed⟩ : MultiFanLoopSt)

/-! ### `uAvoidingMultiVizingFanLoopProg`: queue-driven expansion loop of Lemma A.5 -/

/-- Queue-driven expansion loop of Lemma A.5 starting from leaf 0 (`k = 1`, `off = mu`, `qHead = 0`,
`done = (qTail == 0)`), iterating `fUStep` until `done = 1` and returning the leaf count `k`. -/
wram_def uAvoidingMultiVizingFanLoopProg (fUStep : ℕ)
    (cH, uH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail) {
  k := 1
  off := mu
  qHead := 0
  done := qTail == 0
  while done == 0 {
    res := fUStep(cH, uH, u, k, off, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qHead, qTail)
    qHead := qHead + 1
    if res == 1 {
      k := k + 1
      off := off + mu
      done := 1
    } else {
      if 1 < res {
        k := k + 1
        off := off + mu
        qTail := res - 1
      }
    }
  }
  return k
}

/-- Specification of `uAvoidingMultiVizingFanLoopProg`: terminates with `UMultiFanLoopInv` and
`stFin.done = 1` and returns `k = stFin.acc.length`. -/
def uAvoidingMultiVizingFanLoopSpec (w : ℕ) : OSpec DictState UMultiFanLoopCtx where
  pre := fun ctx args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, uH, ctx.uEdge.center, ctx.uEdge.leaf, ctx.uEdge.edge, ctx.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, ctx.st0.qTail] ∧
        ctx.cCfg.mode = .multi ∧
        (∀ x y : ℕ, ctx.G.mult x y ≤ ctx.mu) ∧
        ctx.G.IsSeparable ctx.cCfg.κ ctx.χ ctx.U ∧
        UComponent.edge ctx.uEdge ∈ ctx.U ∧
        (∀ x < ctx.cCfg.n, ctx.G.deg x + ctx.mu ≤ ctx.cCfg.κ) ∧
        ctx.G.deg ctx.uEdge.center ≤ ctx.vCap ∧ ctx.G.deg ctx.uEdge.center + ctx.mu ≤ ctx.cCap ∧
        ctx.G.deg ctx.uEdge.center ≤ ctx.qCap ∧
        ctx.st0.acc.length = 1 ∧ ctx.st0.qHead = 0 ∧
        ctx.st0.done = (if ctx.st0.qTail = 0 then 1 else 0) ∧
        UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
          ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap ctx.st0⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      uCompDS w uH ctx.cCfg ctx.uCfg ctx.G ctx.χ ctx.U ctx.idMap ds *
      Assn.list vBuf ctx.st0.vL * Assn.list eBuf ctx.st0.eL * Assn.list pBuf ctx.st0.pL *
      Assn.list cBuf (ctx.st0.csUsed ++ ctx.st0.cRem) *
      Assn.list seenVertex ctx.st0.seenVL * Assn.list seenColor ctx.st0.seenCL *
      Assn.list qCol (ctx.st0.qColUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0) *
      Assn.list qPar (ctx.st0.qParUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0)
  post := fun ctx args ds k ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (stFin : MultiFanLoopSt),
      ⌜args = [cH, uH, ctx.uEdge.center, ctx.uEdge.leaf, ctx.uEdge.edge, ctx.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, ctx.st0.qTail] ∧
        ds' = ds ∧
        k = stFin.acc.length ∧ stFin.done = 1 ∧
        UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
          ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap stFin⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      uCompDS w uH ctx.cCfg ctx.uCfg ctx.G ctx.χ ctx.U ctx.idMap ds *
      Assn.list vBuf stFin.vL * Assn.list eBuf stFin.eL * Assn.list pBuf stFin.pL *
      Assn.list cBuf (stFin.csUsed ++ stFin.cRem) *
      Assn.list seenVertex stFin.seenVL * Assn.list seenColor stFin.seenCL *
      Assn.list qCol (stFin.qColUsed ++ List.replicate (ctx.qCap - stFin.qTail) 0) *
      Assn.list qPar (stFin.qParUsed ++ List.replicate (ctx.qCap - stFin.qTail) 0)

theorem uAvoidingMultiVizingFanLoopProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUStep : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uAvoidingMultiVizingFanLoopProg fUStep))
    (isPriv : ℕ → Bool)
    (hUStep : OMeets (rdictOracle w dp isPriv) w p fUStep (uMultiFanStepSpec w)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uAvoidingMultiVizingFanLoopSpec w).withCost fun ctx _ =>
        1000 * ctx.G.deg ctx.uEdge.center + 500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ctx with hmode hμ hU heU hdeg hvCap hcCap hqCap
    hst0_k hst0_qH hst0_done hst0_inv
  sep_words
  have hχ : ctx.G.IsPartialColoring ctx.cCfg.κ ctx.χ := by assumption
  have hW : ColoringWordOk w ctx.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have he_valid : ctx.G.IsUEdge ctx.cCfg.κ ctx.χ ctx.uEdge := hU.1 (.edge ctx.uEdge) heU
  obtain ⟨he, hends, hnone, _⟩ := he_valid
  sep_apply coloringDS_le_ends w cH ctx.cCfg ctx.G ctx.χ ds
  have hends_lt : ∀ e' ∈ ctx.G.edges, ∀ x ∈ ctx.G.ends e', x < ctx.cCfg.n := by assumption
  have hu : ctx.uEdge.center < ctx.cCfg.n := hends_lt ctx.uEdge.edge he _ (hends ▸ Sym2.mem_mk_left _ _)
  have hmu_pos : 1 ≤ ctx.mu :=
    le_trans (Finset.card_pos.mpr ⟨ctx.uEdge.edge, Finset.mem_filter.mpr ⟨he, hends⟩⟩)
      (hμ ctx.uEdge.center ctx.uEdge.leaf)
  have hdeg_u_lt_w : ctx.G.deg ctx.uEdge.center + ctx.mu < 2 ^ w := by
    have := hdeg ctx.uEdge.center hu; have := hW.κ_lt; omega
  have hst0_qTail_deg : ctx.st0.qTail ≤ ctx.G.deg ctx.uEdge.center - 1 :=
    hst0_inv.base.build.mul_le_deg_sub_one hχ he hends hnone
  have hst0_qTail_eq : ctx.st0.qTail = if ctx.st0.done = 0 then ctx.mu else 0 := by
    have h := hst0_inv.base.build.qTail_eq; rw [hst0_k] at h; simpa using h
  sep_step; sep_step; sep_step; sep_step
  have hst0_mul : ctx.mu = ctx.st0.acc.length * ctx.mu := by rw [hst0_k, Nat.one_mul]
  have hUStep' : OMeets (rdictOracle w dp isPriv) w p fUStep (uMultiFanStepSpec w) := hUStep
  unfold uMultiFanStepSpec uMultiFanStepPostBody at hUStep'
  sep_while (fun (t : MultiFanLoopSt × ℕ) =>
    let st := t.1; let resV := t.2
    ⟨[cH, uH, ctx.uEdge.center, ctx.uEdge.leaf, ctx.uEdge.edge, ctx.mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
      st.qTail, st.acc.length, st.acc.length * ctx.mu, st.qHead, st.done, resV],
      ds,
      UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
        ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap st,
      1000 * (ctx.G.deg ctx.uEdge.center - st.qTail) + 190 * (st.qTail - st.qHead) +
        (1 - st.done) * (430 * ctx.mu + 470) + 15,
      [coloringDS w cH ctx.cCfg ctx.G ctx.χ ds,
        uCompDS w uH ctx.cCfg ctx.uCfg ctx.G ctx.χ ctx.U ctx.idMap ds,
        Assn.list vBuf st.vL, Assn.list eBuf st.eL, Assn.list pBuf st.pL,
        Assn.list cBuf (st.csUsed ++ st.cRem),
        Assn.list seenVertex st.seenVL, Assn.list seenColor st.seenCL,
        Assn.list qCol (st.qColUsed ++ List.replicate (ctx.qCap - st.qTail) 0),
        Assn.list qPar (st.qParUsed ++ List.replicate (ctx.qCap - st.qTail) 0)]⟩)
    (fun t => (ctx.G.deg ctx.uEdge.center - t.1.qHead) + (1 - t.1.done))
    from (ctx.st0, 0)
    with ⟨st, resV⟩
  · have hUL : UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
        ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap st := by assumption
    have hL := hUL.base
    have hdone0 : st.done = 0 := hcond
    have hinv0 := hdone0 ▸ hL.build
    have hqTail_deg : st.qTail ≤ ctx.G.deg ctx.uEdge.center - 1 :=
      hinv0.mul_le_deg_sub_one hχ he hends hnone
    have hqHead_lt : st.qHead < st.qTail := hinv0.qHead_lt_qTail hμ he hends hnone
    have hqTail_mul : st.qTail = st.acc.length * ctx.mu := by simpa using hinv0.qTail_eq
    have hk_lt_deg : st.acc.length < ctx.G.deg ctx.uEdge.center := by
      have : st.acc.length ≤ st.acc.length * ctx.mu := Nat.le_mul_of_pos_right _ hmu_pos
      omega
    sep_step from (⟨ctx.cCfg, ctx.uCfg, ctx.G, ctx.χ, ctx.U, ctx.idMap, ctx.uEdge, ctx.mu,
        ctx.vCap, ctx.cCap, ctx.qCap, st⟩ : UMultiFanLoopCtx) with
      hqH' hUL' hres0 hres1 hresGt
    sep_step
    sep_step
    · obtain ⟨hk', hqT', hdn'⟩ := hres1 hcond_1
      have hmul_succ : st.acc.length * ctx.mu + ctx.mu = st'.acc.length * ctx.mu := by
        rw [hk', Nat.add_mul, Nat.one_mul]
      have hmul_w : st'.acc.length * ctx.mu < 2 ^ w := by
        rw [← hmul_succ, ← hqTail_mul]; omega
      sep_step; sep_step; sep_step
      have hres_ne0 : res ≠ 0 := by omega
      simp only [hres_ne0, ↓reduceIte]
      rw [hdone0, hqH', hqT', hdn']
      clear * - hqHead_lt hqTail_deg; push_cast; omega
    · sep_step
      · obtain ⟨hk', hqT', hres_eq, hdn'⟩ := hresGt hcond_2
        have hmul_succ : st.acc.length * ctx.mu + ctx.mu = st'.acc.length * ctx.mu := by
          rw [hk', Nat.add_mul, Nat.one_mul]
        have hmul_w : st'.acc.length * ctx.mu < 2 ^ w := by
          rw [← hmul_succ, ← hqTail_mul]; omega
        have hqT'_deg : st.qTail + ctx.mu ≤ ctx.G.deg ctx.uEdge.center - 1 :=
          hqT' ▸ (hdn' ▸ hUL'.base.build).mul_le_deg_sub_one hχ he hends hnone
        have hres_ne0 : res ≠ 0 := by omega
        sep_step; sep_step; sep_step
        simp only [hres_ne0, ↓reduceIte]
        rw [hdone0, hqH', hqT', hdn']
        clear * - hmu_pos hqHead_lt hqTail_deg hqT'_deg; push_cast; omega
      · have hres_zero : res = 0 := by omega
        obtain ⟨hk', hqT', hdn'⟩ := hres0 hres_zero
        simp only [hres_zero, ↓reduceIte]
        sep_step
        · rw [hdone0, hqH', hqT', hdn']
          clear * - hqHead_lt hqTail_deg; push_cast; omega
        · rw [hk']
  · have hUL : UMultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.U
        ctx.uEdge.center ctx.uEdge.leaf ctx.uEdge.edge ctx.vCap ctx.cCap st := by assumption
    have hdone1 : st.done = 1 := by have hd_le : st.done ≤ 1 := hUL.base.build.done_le; omega
    have hinv1 := hdone1 ▸ hUL.base.build
    have hqT_deg : st.qTail ≤ ctx.G.deg ctx.uEdge.center - 1 :=
      hinv1.mul_le_deg_sub_one hχ he hends hnone
    have hqH_le : st.qHead ≤ st.qTail := hinv1.qHead_le
    sep_step
    rw [hdone1]
    clear * - hqT_deg hqH_le; push_cast; omega
  · have hdone_le := hst0_inv.base.build.done_le
    by_cases hd : ctx.st0.done = 0
    · have hqt : ctx.st0.qTail = ctx.mu := by simpa [hd] using hst0_qTail_eq
      rw [hd, hqt, hst0_qH]
      clear * - hst0_qTail_deg hqt hmu_pos; push_cast; omega
    · have hd1 : ctx.st0.done = 1 := by omega
      have hqt : ctx.st0.qTail = 0 := by simpa [hd1] using hst0_qTail_eq
      rw [hd1, hqt, hst0_qH]
      clear * -; push_cast; omega

/-! ### `uAvoidingMultiVizingFanProg`: Lemma A.5 on `(ColoringDS, UCompDS)` -/

/-- **Lemma A.5 (`uAvoidingMultiVizingFan`, Appendix A.1)** on `(ColoringDS, UCompDS)`: builds a
`U`-avoiding multigraph Vizing fan `F` of u-edge `uEdge = (u, v, e)` with `mu` missing colors per
leaf into `(vBuf, eBuf, pBuf, cBuf)`, restores `(seenVertex, seenColor, qCol, qPar)` to
`Assn.free`, and returns the leaf count `k`. -/
wram_def uAvoidingMultiVizingFanProg (fUAddLeaf fULoop fCleanup : ℕ)
    (cH, uH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar) {
  qTail := fUAddLeaf(cH, uH, u, v, e, 0, 0, 0, mu,
    vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, 0)
  k := fULoop(cH, uH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail)
  km1 := k - 1
  qFin := km1 * mu
  dummy := fCleanup(vBuf, k, seenVertex, qCol, qPar, qFin, seenColor)
  return k
}

/-- Specification of `uAvoidingMultiVizingFanProg` (Lemma A.5). -/
def uAvoidingMultiVizingFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      UEdge ℕ ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, mu, vCap, cCap, qCap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
        cCfg.mode = .multi ∧
        (∀ x y : ℕ, G.mult x y ≤ mu) ∧
        G.IsSeparable cCfg.κ χ U ∧
        UComponent.edge uEdge ∈ U ∧
        (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
        G.deg uEdge.center ≤ vCap ∧ G.deg uEdge.center + mu ≤ cCap ∧ G.deg uEdge.center ≤ qCap⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
      Assn.free cBuf cCap *
      Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
      Assn.free qCol qCap * Assn.free qPar qCap
  post := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, mu, vCap, cCap, qCap) args ds k ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (vL : List ℕ) (eL : List ℕ) (pL : List ℕ) (cL : List ℕ)
      (F : MultiVizingFan ℕ ℕ),
      ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
        ds' = ds ∧
        G.IsMultiUAvoiding cCfg.κ mu χ U F ∧
        EdgeGraph.IsMultiVizingFanOfUEdge F uEdge ∧
        k = F.leaves.length ∧
        (k - 1) * mu ≤ G.deg uEdge.center - 1 ∧
        vL.length = vCap ∧ eL.length = vCap ∧ pL.length = vCap ∧ cL.length = cCap ∧
        MultiFanBufs F mu vL eL pL cL⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list vBuf vL * Assn.list eBuf eL * Assn.list pBuf pL * Assn.list cBuf cL *
      Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
      Assn.free qCol qCap * Assn.free qPar qCap

/-- Correctness and `O(deg(u) + mu)` oracle-time bound for `uAvoidingMultiVizingFanProg` (Lemma A.5). -/
theorem uAvoidingMultiVizingFanProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUAddLeaf fULoop fCleanup : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uAvoidingMultiVizingFanProg fUAddLeaf fULoop fCleanup))
    (isPriv : ℕ → Bool)
    (hUAdd : OMeets (rdictOracle w dp isPriv) w p fUAddLeaf
      ((uMultiFanAddLeafSpec w).withCost fun ctx _ => 420 * ctx.base.mu + 310))
    (hULoop : OMeets (rdictOracle w dp isPriv) w p fULoop
      ((uAvoidingMultiVizingFanLoopSpec w).withCost fun ctx _ =>
        1000 * ctx.G.deg ctx.uEdge.center + 500))
    (hClean : OMeets (rdictOracle w dp isPriv) w p fCleanup
      ((multiFanCleanupSpec.withCost fun x _ =>
        35 * x.2.1 + 55 * x.2.2.2.2.2.1 + 50).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uAvoidingMultiVizingFanSpec w).withCost fun (_, _, G, _, _, _, uEdge, mu, _, _, _) _ =>
        1090 * G.deg uEdge.center + 420 * mu + 960) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, mu, vCap, cCap, qCap⟩ with
    hmode hμ hU heU hdeg hvCap hcCap hqCap
  sep_words
  have hχ : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have he_valid : G.IsUEdge cCfg.κ χ uEdge := hU.1 (.edge uEdge) heU
  obtain ⟨he, hends, hnone, hα⟩ := he_valid
  sep_apply coloringDS_le_ends w cH cCfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cCfg.n := by assumption
  have hu : uEdge.center < cCfg.n := hends_lt uEdge.edge he _ (hends ▸ Sym2.mem_mk_left _ _)
  have hv : uEdge.leaf < cCfg.n := hends_lt uEdge.edge he _ (hends ▸ Sym2.mem_mk_right _ _)
  have hmu_pos : 1 ≤ mu :=
    le_trans (Finset.card_pos.mpr ⟨uEdge.edge, Finset.mem_filter.mpr ⟨he, hends⟩⟩)
      (hμ uEdge.center uEdge.leaf)
  have hdeg_u_pos : 1 ≤ G.deg uEdge.center :=
    Finset.card_pos.mpr ⟨uEdge.edge, EdgeGraph.mem_incident.mpr
      ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩⟩
  have hdeg_u_lt_w : G.deg uEdge.center + mu < 2 ^ w := by
    have := hdeg uEdge.center hu; have := hW.κ_lt; omega
  have hdeg_v : G.deg uEdge.leaf + mu ≤ cCfg.κ := hdeg uEdge.leaf hv
  unfold Assn.free
  have hc0 : List.replicate cCap 0 = [] ++ List.replicate cCap 0 := rfl
  have hq0 : List.replicate qCap 0 = [] ++ List.replicate (qCap - 0) 0 := by simp
  rw [hc0, hq0]
  have hCap0 : ∀ outL : List ℕ, outL.length = mu → outL.Nodup →
      outL.toFinset ⊆ G.miss cCfg.κ χ uEdge.leaf →
      (∀ c ∈ outL, (List.replicate (cCfg.κ + 1) 0).getD c 0 = 0 ∧ c ∉ G.miss cCfg.κ χ uEdge.center) →
      0 + mu ≤ qCap ∧ 0 + mu < 2 ^ w := by
    intro outL hlen hnd hsub hall
    have hle := qTail_add_mu_le_deg_sub_one hχ he hends hnone List.nodup_nil
      (fun _ h => by cases h) hnd (fun _ _ h => by cases h)
      (fun c hc => Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hsub (List.mem_toFinset.mpr hc))).1)
      (fun c hc => (hall c hc).2)
    simp only [List.length_nil, hlen] at hle; omega
  sep_step from (⟨⟨cCfg, G, χ, uEdge.center, uEdge.leaf, uEdge.edge, 0, 0, 0, mu, 0, vCap, cCap, qCap,
      List.replicate vCap 0, List.replicate vCap 0, List.replicate vCap 0,
      [], List.replicate cCap 0, List.replicate cCfg.n 0, List.replicate (cCfg.κ + 1) 0,
      [], []⟩, uCfg, U, idMap⟩ : UMultiAddLeafCtx) with
    hout0_len hout0_nd hout0_avoid hout0_card hq0_cases hq0_stop hq0_cont
  have hout0_sub : outL.toFinset ⊆ G.miss cCfg.κ χ uEdge.leaf :=
    Finset.Subset.trans hout0_avoid Finset.sdiff_subset
  let leaf0 : MultiFanLeaf ℕ ℕ := ⟨uEdge.leaf, uEdge.edge, outL.toFinset, 0⟩
  have hinv_init :
      MultiFanBuildInv cCfg G mu χ uEdge.center uEdge.leaf uEdge.edge [leaf0] 0
        (if qTail = 0 then 0 else 0 + mu)
        (if qTail = 0 then [] else [] ++ outL)
        (if qTail = 0 then [] else [] ++ List.replicate mu 0)
        ((List.replicate cCfg.n 0).set uEdge.leaf 1) seenCL' (if qTail = 0 then 1 else 0) := by
    by_cases hq0 : qTail = 0
    · simp only [hq0, ↓reduceIte]
      obtain ⟨⟨c0, hc0_mem, hc0_or⟩, hseen0⟩ := hq0_stop hq0
      have hc0_miss : c0 ∈ G.miss cCfg.κ χ uEdge.center := by
        rcases hc0_or with hpos | hm
        · have hc0_le : c0 ≤ cCfg.κ :=
            (EdgeGraph.mem_miss.mp (hout0_sub (List.mem_toFinset.mpr hc0_mem))).1.2
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hpos; omega
        · exact hm
      rw [hseen0]
      exact MultiFanBuildInv.init_stop he hends hv hout0_len hout0_nd hout0_sub
        ⟨c0, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hc0_mem, hc0_miss⟩⟩
    · simp only [hq0, ↓reduceIte, Nat.zero_add, List.nil_append]
      obtain ⟨_, _, hall_ok, hseen_len, hseen_iff⟩ := hq0_cont hq0
      have hdisj0 : Disjoint outL.toFinset (G.miss cCfg.κ χ uEdge.center) :=
        Finset.disjoint_left.mpr fun c hc => (hall_ok c (List.mem_toFinset.mp hc)).2
      refine MultiFanBuildInv.init_continue he hends hv hout0_len hout0_nd hout0_sub hdisj0
        (by simpa using hseen_len) (fun c hc => ?_)
      have h1 := hseen_iff c (by simp; omega)
      have h0 : ¬ 0 < (List.replicate (cCfg.κ + 1) 0).getD c 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]; omega
      simpa [h0] using h1
  let st0 : MultiFanLoopSt :=
    { acc := [leaf0], qHead := 0,
      qTail := if qTail = 0 then 0 else 0 + mu,
      done := if qTail = 0 then 1 else 0,
      vL := (List.replicate vCap 0).set 0 uEdge.leaf,
      eL := (List.replicate vCap 0).set 0 uEdge.edge,
      pL := (List.replicate vCap 0).set 0 0,
      csUsed := [] ++ outL, cRem := (List.replicate cCap 0).drop mu,
      seenVL := (List.replicate cCfg.n 0).set uEdge.leaf 1, seenCL := seenCL',
      qColUsed := if qTail = 0 then [] else [] ++ outL,
      qParUsed := if qTail = 0 then [] else [] ++ List.replicate mu 0 }
  have hst0_inv : UMultiFanLoopInv cCfg G mu χ U uEdge.center uEdge.leaf uEdge.edge vCap cCap st0 := by
    refine ⟨⟨hinv_init, ?_, by simp [st0], by simp [st0], by simp [st0],
      by simp [st0, hout0_len], by simp [st0, hout0_len]; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro l hl; simp [st0, leaf0] at hl; subst hl; exact hv
    · intro i hi; simp [st0] at hi; subst hi
      simp only [st0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [leaf0]
    · intro i hi; simp [st0] at hi; subst hi
      simp only [st0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [leaf0]
    · intro i hi; simp [st0] at hi; subst hi
      simp only [st0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [leaf0]
    · intro i hi; simp [st0] at hi; subst hi
      simp [st0, leaf0, List.take_of_length_le (by omega : outL.length ≤ mu)]
    · intro l hl; simp [st0, leaf0] at hl; subst hl; exact hout0_avoid
  have hqTail_eq : qTail = st0.qTail := by
    rcases hq0_cases with h | h <;> simp [st0, h]
  have hst0_done : st0.done = if st0.qTail = 0 then 1 else 0 := by
    rcases hq0_cases with h | h <;> simp [st0, h]
  sep_step from (⟨cCfg, uCfg, G, χ, U, idMap, uEdge, mu, vCap, cCap, qCap, st0⟩ : UMultiFanLoopCtx) with
    hk_eq hdone1 hULfin
  obtain ⟨hqTail_mul, _, hqTail_deg, hF, hF_first, hcL_len, hBufs,
    hsVL_len, hsCL_len, hqCU_len, hqPU_len,
    hv_lt_clean, hseenV_nz, hqCol_lt, hseenC_nz⟩ :=
    hULfin.base.to_post hχ hdone1 hmu_pos he hends hnone hα hvCap
  have hvL_fin : stFin.vL.length = vCap := hULfin.base.vL_len
  have heL_fin : stFin.eL.length = vCap := hULfin.base.eL_len
  have hpL_fin : stFin.pL.length = vCap := hULfin.base.pL_len
  have hk_le_deg : stFin.acc.length ≤ G.deg uEdge.center := hF.length_le_deg
  have hkm1_mul_w : (stFin.acc.length - 1) * mu < 2 ^ w := by omega
  have hF_uavoid : G.IsMultiUAvoiding cCfg.κ mu χ U ⟨uEdge.center, uEdge.color, stFin.acc⟩ :=
    ⟨hF, hULfin.avoid⟩
  have hF_of : EdgeGraph.IsMultiVizingFanOfUEdge ⟨uEdge.center, uEdge.color, stFin.acc⟩ uEdge :=
    ⟨rfl, rfl, hF.nonempty, (hF_first hF.nonempty).1, (hF_first hF.nonempty).2⟩
  rw [hqTail_mul]
  sep_step
  sep_step
  rw [hk_eq]
  sep_step from (stFin.vL, stFin.acc.length, stFin.seenVL, stFin.qColUsed, stFin.qParUsed,
    (stFin.acc.length - 1) * mu, qCap, stFin.seenCL)
  rw [hsVL_len, hsCL_len]
  unfold Assn.free
  sep_step
  sep_exists cH, uH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
    stFin.vL, stFin.eL, stFin.pL, (stFin.csUsed ++ stFin.cRem),
    (⟨uEdge.center, uEdge.color, stFin.acc⟩ : MultiVizingFan ℕ ℕ)

/-- **Lemma A.5** (`uAvoidingMultiVizingFanProg`) at `O(Δ)` oracle time
(`1090 * vCap + 420 * mu + 960` steps for any capacity `vCap ≥ G.deg uEdge.center`). -/
theorem lemma_A_5_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUAddLeaf fULoop fCleanup : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uAvoidingMultiVizingFanProg fUAddLeaf fULoop fCleanup))
    (isPriv : ℕ → Bool)
    (hUAdd : OMeets (rdictOracle w dp isPriv) w p fUAddLeaf
      ((uMultiFanAddLeafSpec w).withCost fun ctx _ => 420 * ctx.base.mu + 310))
    (hULoop : OMeets (rdictOracle w dp isPriv) w p fULoop
      ((uAvoidingMultiVizingFanLoopSpec w).withCost fun ctx _ =>
        1000 * ctx.G.deg ctx.uEdge.center + 500))
    (hClean : OMeets (rdictOracle w dp isPriv) w p fCleanup
      ((multiFanCleanupSpec.withCost fun x _ =>
        35 * x.2.1 + 55 * x.2.2.2.2.2.1 + 50).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uAvoidingMultiVizingFanSpec w).withCost fun (_, _, _, _, _, _, _, mu, vCap, _, _) _ =>
        1090 * vCap + 420 * mu + 960) := by
  refine (uAvoidingMultiVizingFanProg_omeets hf hp isPriv hUAdd hULoop hClean).conseq ?_
    (fun _ _ _ _ _ => Assn.le_mul_gc _)
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, mu, vCap, cCap, qCap⟩ args ds
  simp only [OSpec.withCost, uAvoidingMultiVizingFanSpec]
  rw [Assn.iSup_mul]; refine iSup_le fun cH => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun uH => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun vBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun eBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun pBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun cBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun seenVertex => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun seenColor => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun qCol => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun qPar => ?_
  intro h c hpre
  have hcap : G.deg uEdge.center ≤ vCap := by
    rcases hpre with ⟨_, _, _, _, _, _, _, hL1, _⟩
    rcases hL1 with ⟨_, _, _, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨_, _, _, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨_, _, _, _, _, _, _, hL4, _⟩
    rcases hL4 with ⟨_, _, _, _, _, _, _, hL5, _⟩
    rcases hL5 with ⟨_, _, _, _, _, _, _, hL6, _⟩
    rcases hL6 with ⟨_, _, _, _, _, _, _, hL7, _⟩
    rcases hL7 with ⟨_, _, _, _, _, _, _, hL8, _⟩
    rcases hL8 with ⟨_, _, _, _, _, _, _, hL9, _⟩
    rcases hL9 with ⟨_, _, _, _, _, _, _, hL10, _⟩
    rcases hL10 with ⟨_, _, _, _, _, _, _, hφ, _⟩
    exact hφ.1.2.2.2.2.2.2.1
  have hle_cr : ($ (1090 * vCap + 420 * mu + 960 : ℤ)) ≤
      ($ (1090 * G.deg uEdge.center + 420 * mu + 960 : ℤ)) * Assn.gc := by
    have hdiff : (0 : ℤ) ≤
        (1090 * vCap + 420 * mu + 960) - (1090 * G.deg uEdge.center + 420 * mu + 960) := by omega
    rw [show (1090 * vCap + 420 * mu + 960 : ℤ) = (1090 * G.deg uEdge.center + 420 * mu + 960) +
        ((1090 * vCap + 420 * mu + 960) - (1090 * G.deg uEdge.center + 420 * mu + 960)) by omega,
      Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits hdiff)
  let base :=
    ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, mu,
        vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
      cCfg.mode = .multi ∧ (∀ x y : ℕ, G.mult x y ≤ mu) ∧
      G.IsSeparable cCfg.κ χ U ∧ UComponent.edge uEdge ∈ U ∧
      (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
      G.deg uEdge.center ≤ vCap ∧ G.deg uEdge.center + mu ≤ cCap ∧ G.deg uEdge.center ≤ qCap⌝ *
    coloringDS w cH cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ U idMap ds *
    Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
    Assn.free cBuf cCap *
    Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
    Assn.free qCol qCap * Assn.free qPar qCap
  have hle_base : base ≤
      ⨆ cH, ⨆ uH, ⨆ vBuf, ⨆ eBuf, ⨆ pBuf, ⨆ cBuf, ⨆ seenVertex, ⨆ seenColor, ⨆ qCol, ⨆ qPar,
        ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, mu,
            vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
          cCfg.mode = .multi ∧ (∀ x y : ℕ, G.mult x y ≤ mu) ∧
          G.IsSeparable cCfg.κ χ U ∧ UComponent.edge uEdge ∈ U ∧
          (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
          G.deg uEdge.center ≤ vCap ∧ G.deg uEdge.center + mu ≤ cCap ∧ G.deg uEdge.center ≤ qCap⌝ *
        coloringDS w cH cCfg G χ ds *
        uCompDS w uH cCfg uCfg G χ U idMap ds *
        Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
        Assn.free cBuf cCap *
        Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
        Assn.free qCol qCap * Assn.free qPar qCap :=
    Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf
      (Assn.le_iSup_of pBuf (Assn.le_iSup_of cBuf (Assn.le_iSup_of seenVertex
        (Assn.le_iSup_of seenColor (Assn.le_iSup_of qCol (Assn.le_iSup_of qPar le_rfl)))))))))
  have hstep_le : base * ($ (1090 * vCap + 420 * mu + 960 : ℤ)) ≤
      (⨆ cH, ⨆ uH, ⨆ vBuf, ⨆ eBuf, ⨆ pBuf, ⨆ cBuf, ⨆ seenVertex, ⨆ seenColor, ⨆ qCol, ⨆ qPar,
        ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, mu,
            vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
          cCfg.mode = .multi ∧ (∀ x y : ℕ, G.mult x y ≤ mu) ∧
          G.IsSeparable cCfg.κ χ U ∧ UComponent.edge uEdge ∈ U ∧
          (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
          G.deg uEdge.center ≤ vCap ∧ G.deg uEdge.center + mu ≤ cCap ∧ G.deg uEdge.center ≤ qCap⌝ *
        coloringDS w cH cCfg G χ ds *
        uCompDS w uH cCfg uCfg G χ U idMap ds *
        Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
        Assn.free cBuf cCap *
        Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
        Assn.free qCol qCap * Assn.free qPar qCap) *
        ($ (1090 * G.deg uEdge.center + 420 * mu + 960 : ℤ)) * Assn.gc := by
    calc base * ($ (1090 * vCap + 420 * mu + 960 : ℤ))
        ≤ base * (($ (1090 * G.deg uEdge.center + 420 * mu + 960 : ℤ)) * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hle_cr
      _ = base * ($ (1090 * G.deg uEdge.center + 420 * mu + 960 : ℤ)) * Assn.gc := by ac_rfl
      _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hle_base le_rfl) le_rfl
  exact hstep_le h c hpre

end Vizing.FanProg
