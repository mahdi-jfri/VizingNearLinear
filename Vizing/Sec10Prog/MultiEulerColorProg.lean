module

public import Vizing.Sec10Prog.EulerColorProg
public import Vizing.Sec10Prog.SubgraphMultProg

/-!
# Guarded Recursive Multigraph `Euler-Color` Program (Appendix A, Lemma A.10)

This file implements the multigraph analogue of `Euler-Color` (Appendix A, Lemma A.10,
`vizing-for-multi.tex`) as a guarded recursive WordRAM procedure `multiEulerColorProg` under an
oracle `O : Oracle DS9.DictState` preserving the shared-dictionary invariant `dictCleanInv dictH K`,
taking the multigraph `Extend-To` procedure `multiExtP` as a callee parameter satisfying
`MultiExtendToMeetsTail` (`Vizing/Sec10Prog/ExtendToSpec.lean`).

## Main definitions and theorems

* `multiEulerColorProg degP multP baseP prepP postP multiExtP self`: guarded recursive WordRAM
  procedure (`WordRAM.guarded 0 rest`) computing `Δ_H` via `degP` (`subMaxDegProg`), `μ_H` via
  `multP` (`subMaxMultProg`), handling the base case `Δ_H ≤ 2` via `baseP` (`baseCaseColorProg`),
  and in the recursive case (`3 ≤ Δ_H`) splitting via `prepP` (`eulerPrepPartProg`), recursing
  with `ctr >>> 1` on `sub₁` and `sub₂`, combining/uncoloring/relabeling down to `Δ_H + μ_H`
  colors via `postP` (`eulerPostCombProg`), and invoking `multiExtP` when `lam0 < uncol`.
* `multiEulerColorProg_isGuarded`: syntactic `Stmt.IsGuarded self 0`.
* `multiEulerColorOSpec`: specification (`OSpec DS9.DictState EulerColorInput`, under
  `dictCleanInv dictH K`, without simplicity) outputting a `(Δ_H + μ_H)`-edge coloring leaving at
  most `⌈m' / Δ_H⌉` uncolored edges (and `0` uncolored edges when `Δ_H ≤ 2`).
* `multiEulerColorProg_omeetsStages`: recursive `OMeetsStages` theorem via `omeetsStages_of_rec`
  with deterministic stage count `(eulerTreeNodes es hloop sub).length`, parameters
  `(eulerTreeAlpha, eulerTreeBeta)`, and deterministic overhead `eulerDetBound eulerDetCnode m' B`.
* `multiEulerColorProg_lemma_A_10`: top-level **Lemma A.10** theorem proving:
  - for `Δ ≤ 2`: deterministic `O(m + 1)` bound on every coin sequence `ω` (`0` uncolored edges),
  - for `3 ≤ Δ`: `T₀ ≤ eulerProgCeul cfg · m · (log₂ Δ + 1)`, the exponential tail bound via
    `OStageWitness.lemma_10_4_tail_ennreal` (`lemma_A_10_tail_ennreal`), AND the high-probability
    bound `1 - (max n 2)^{-(d + 2)}` for `n ≤ 2 * m` via `OStageWitness.lemma_A_10_whp_ennreal`
    (`Vizing.lemma_A_10_whp_ennreal_cost`).

Departure from the paper: Because an Euler partition on general multigraphs yields
`Δ(G_i) ≤ ⌊Δ/2⌋ + 1` (and `μ(G_i) ≤ ⌈μ/2⌉` by first pairing parallel edges) rather than `⌈Δ/2⌉`,
`multiEulerColorProg` stops at the base case `Δ(H) ≤ 2` and uncolors the `s ≤ 3` smallest color
classes rather than two when combining subproblem colorings. See `corrections/paper.md`, "The Euler
partition, the degree bound" and "The Euler partition of a multigraph". As in `EulerColorProg.lean`,
`multiEulerColorProg_lemma_A_10` states the general case with its exponential tail bound (giving
the `1 - (max n 2)^{-(d + 2)}` high-probability bound under `n ≤ 2 * m`) and proves it via
conditional-tail stochastic domination and Proposition 10.3 rather than assuming independent
subproblems. See `corrections/paper.md`, "Lemma 10.4, small `m`" and "Lemma 10.4, independence".
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Guarded recursive WordRAM program `multiEulerColorProg` -/

/-- Guarded recursive WordRAM procedure for multigraph `Euler-Color` (Appendix A, Lemma A.10).
Register layout:
- `0..11` (args): `ctr, edges, n, m, sub, m', col, head, deg, vScr, pool, dictH`
- `12`: `dH` (`Δ_H`)
- `13`: `muH` (`μ_H`)
- `14`: `r` (discarded return value of `baseP`)
- `15`: `m1`
- `16`: `m2 := m' - m1`
- `17`: `sub2 := pool + m1`
- `18`: `pool2 := pool + m'`
- `19`: `k1` (`Δ₁ + μ₁`)
- `20`: `k2` (`Δ₂ + μ₂`)
- `21`: `uncol`
- `22`: `lam0 := (m' + dH - 1) / dH`
- `23`: `r2` (discarded return value of `multiExtP`). -/
wram_def multiEulerColorProg (degP multP baseP prepP postP multiExtP self : ℕ)
    (ctr, edges, n, m, sub, m', col, head, deg, vScr, pool, dictH) {
  if ctr {
    dH := degP(edges, sub, m', deg)
    muH := multP(edges, sub, m', head, deg, pool)
    if dH < 3 {
      r := baseP(edges, sub, m', col, deg)
      return dH + muH
    } else {
      m1 := prepP(edges, sub, m', n, head, deg, pool)
      m2 := m' - m1
      sub2 := pool + m1
      pool2 := pool + m'
      k1 := self(ctr >>> 1, edges, n, m, pool, m1, col, head, deg, vScr, pool2, dictH)
      k2 := self(ctr >>> 1, edges, n, m, sub2, m2, col, head, deg, vScr, pool2, dictH)
      uncol := postP(sub, m', sub2, m2, k1, k2, dH + muH, col, pool)
      lam0 := (m' + dH - 1) / dH
      if lam0 < uncol {
        r2 := multiExtP(edges, n, m, sub, m', dH, muH, lam0, col, vScr, pool, dictH)
      } else {
        skip
      }
      return dH + muH
    }
  } else {
    while 1 {
      skip
    }
  }
}

/-- `multiEulerColorProg` is syntactically guarded on counter register `0` (`ctr`) whenever `self`
is distinct from all non-recursive callee indices. -/
theorem multiEulerColorProg_isGuarded {degP multP baseP prepP postP multiExtP self : ℕ}
    (hdeg : degP ≠ self) (hmult : multP ≠ self) (hbase : baseP ≠ self)
    (hprep : prepP ≠ self) (hpost : postP ≠ self) (hext : multiExtP ≠ self) :
    ∃ rest, multiEulerColorProg degP multP baseP prepP postP multiExtP self =
        WordRAM.guarded 0 rest ∧ ¬ rest.Writes 0 ∧ rest.HalvesAt self 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [Stmt.Writes]
  · simp [Stmt.HalvesAt, hdeg, hmult, hbase, hprep, hpost, hext]

/-! ### Oracle-parametric specification `multiEulerColorOSpec` -/

/-- Oracle-parametric specification of `multiEulerColorProg` (Appendix A, Lemma A.10).
Takes any loopless multigraph subgraph `H = x.graph` (no `IsSimple` hypothesis!) with
`H.maxDeg ≤ x.B` and outputs a `(H.maxDeg + H.maxMult)`-edge coloring leaving at most
`⌈m' / H.maxDeg⌉` uncolored edges (and `0` when `H.maxDeg ≤ 2`), returning `H.maxDeg + H.maxMult`. -/
def multiEulerColorOSpec (cfg : ExtendToCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState EulerColorInput where
  pre := fun x args ds =>
    let H := x.graph
    let L := x.poolLen cfg
    ⨆ (ctr : ℕ) (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ),
      ⌜args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP, vScrP, poolP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        H.maxDeg ≤ x.B ∧
        2 ^ eulerExactDepth x.B ≤ ctr ∧
        eulerWordBound cfg x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)
  post := fun x args _ v ds' =>
    let H := x.graph
    let L := x.poolLen cfg
    ⨆ (ctr : ℕ) (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ) (col' : List ℕ),
      ⌜args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP, vScrP, poolP, dictH] ∧
        v = H.maxDeg + H.maxMult ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring (H.maxDeg + H.maxMult) (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ ceilDiv x.sub.length H.maxDeg ∧
        (H.maxDeg ≤ 2 → (H.uncolored (colOfList x.es.length col')).card = 0)⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)

/-! ### Helper lemmas for multigraph multiplicity, `ZeroCredit`, and list reindexing -/

private theorem evalsToO_pure_mul' {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {φ : Prop} {H : Assn}
    {e : Expr} {v : ℕ} (h : φ → EvalsToO isPriv w ρ ⊤ e v) :
    EvalsToO isPriv w ρ (⌜φ⌝ * H) e v :=
  (EvalsToO.pure_credits (z := 0) h).of_le <| by
    calc ⌜φ⌝ * H ≤ ⌜φ⌝ * ⊤ := Assn.mul_le_mul_of_le le_rfl le_top
      _ = ⌜φ⌝ * $ 0 * ⊤ := by rw [Assn.credits_zero, mul_one]
      _ ≤ ⌜φ⌝ * $ 0 * ⊤ * ⊤ := Assn.le_mul_top _

private theorem fin_append_list_reindex' {α : Type*} {l l₁ l₂ : List α} {a : α}
    (hl : l = l₁ ++ l₂ ++ [a]) (f : α → ℝ)
    (hlen : l₁.length + (l₂.length + 1) = l.length) (i : Fin l.length) :
    Fin.append (fun j : Fin l₁.length => f (l₁[j.val]'j.isLt))
      (Fin.append (fun j : Fin l₂.length => f (l₂[j.val]'j.isLt)) (fun _ : Fin 1 => f a))
      (i.cast hlen.symm) = f (l[i.val]'i.isLt) := by
  subst hl
  by_cases hi1 : i.val < l₁.length
  · have hca : i.cast hlen.symm = Fin.castAdd (l₂.length + 1) ⟨i.val, hi1⟩ := by ext; rfl
    rw [hca, Fin.append_left]
    congr 1
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left hi1]
  · by_cases hi2 : i.val < l₁.length + l₂.length
    · have hna : i.cast hlen.symm = Fin.natAdd l₁.length (Fin.castAdd 1 ⟨i.val - l₁.length, by omega⟩) := by
        ext; dsimp; omega
      rw [hna, Fin.append_right, Fin.append_left]
      congr 1
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
    · have hna : i.cast hlen.symm = Fin.natAdd l₁.length (Fin.natAdd l₂.length ⟨0, by omega⟩) := by
        ext; dsimp; omega
      rw [hna, Fin.append_right, Fin.append_right]
      congr 1
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      simp

private theorem sub_length_le_es_length' {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hloop : IsLoopless es) (hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < es.length) :
    sub.length ≤ es.length := by
  have hcard : (subFinset es sub).card ≤ (Finset.univ : Finset (Fin es.length)).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hEq : (subFinset es sub).card = sub.length :=
    subEdgeGraph_edges_card (hloop := hloop) hnd hsub
  omega

private theorem maxDeg_le_sub_length' {x : EulerColorInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) :
    x.graph.maxDeg ≤ x.sub.length := by
  rw [← subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub]
  unfold EdgeGraph.maxDeg
  exact Finset.sup_le fun v _ => Finset.card_le_card (Finset.filter_subset _ _)

private theorem maxMult_le_maxDeg' {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub : List ℕ} :
    (subEdgeGraph es hloop sub).maxMult ≤ (subEdgeGraph es hloop sub).maxDeg := by
  unfold EdgeGraph.maxMult
  refine Finset.sup_le fun e he => ?_
  let v : Fin n := (es[e.val]'e.isLt).1
  have hv : v ∈ (subEdgeGraph es hloop sub).ends e := by
    change v ∈ s((es[e.val]'e.isLt).1, (es[e.val]'e.isLt).2)
    exact Sym2.mem_mk_left _ _
  have hsub_f : ((subEdgeGraph es hloop sub).edges.filter fun e' =>
      (subEdgeGraph es hloop sub).ends e' = (subEdgeGraph es hloop sub).ends e) ⊆
      ((subEdgeGraph es hloop sub).edges.filter fun e' =>
        v ∈ (subEdgeGraph es hloop sub).ends e') := by
    intro e' he'
    simp only [Finset.mem_filter] at he' ⊢
    exact ⟨he'.1, he'.2 ▸ hv⟩
  exact le_trans (Finset.card_le_card hsub_f) ((subEdgeGraph es hloop sub).deg_le_maxDeg v)

private theorem one_le_maxMult_of_ne_nil {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub : List ℕ} (hsub : ∀ e ∈ sub, e < es.length) (hne : sub ≠ []) :
    1 ≤ (subEdgeGraph es hloop sub).maxMult := by
  rcases List.exists_mem_of_ne_nil sub hne with ⟨a, ha⟩
  let fe : Fin es.length := ⟨a, hsub a ha⟩
  have hfe : fe ∈ (subEdgeGraph es hloop sub).edges := (mem_subFinset_iff es sub fe).2 ha
  have hmem : fe ∈ (subEdgeGraph es hloop sub).edges.filter fun e' =>
      (subEdgeGraph es hloop sub).ends e' = (subEdgeGraph es hloop sub).ends fe :=
    Finset.mem_filter.2 ⟨hfe, rfl⟩
  have hpos : 1 ≤ ((subEdgeGraph es hloop sub).edges.filter fun e' =>
      (subEdgeGraph es hloop sub).ends e' = (subEdgeGraph es hloop sub).ends fe).card :=
    Finset.one_le_card.2 ⟨fe, hmem⟩
  exact le_trans hpos (Finset.le_sup
    (f := fun e => ((subEdgeGraph es hloop sub).edges.filter fun e' =>
      (subEdgeGraph es hloop sub).ends e' = (subEdgeGraph es hloop sub).ends e).card) hfe)

private theorem pow_eulerExactDepth_le' {Δ : ℕ} :
    2 ^ eulerExactDepth Δ ≤ 2 * Δ + 1 := by
  by_cases hΔ2 : Δ ≤ 2
  · have h0 : eulerExactDepth Δ = 0 := by unfold eulerExactDepth; simp [hΔ2]
    rw [h0]; simp
  · have h := two_pow_eulerExactDepth_le (by omega : 3 ≤ Δ)
    omega

private theorem zeroCredit_subMaxDegPost' (w : ℕ) (x : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
    (args : List ℕ) (r : ℕ) : Assn.ZeroCredit ((subMaxDegSpec w).post x args r) :=
  zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_mul
      (zeroCredit_mul
        (zeroCredit_mul (zeroCredit_pure _) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)

private theorem zeroCredit_subMaxMultPost (w : ℕ) (x : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
    (args : List ℕ) (r : ℕ) : Assn.ZeroCredit ((subMaxMultSpec w).post x args r) :=
  zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
      zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
        (zeroCredit_pure _) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)

private theorem zeroCredit_baseCasePost' (w : ℕ) (x : Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ)
    (args : List ℕ) (r : ℕ) : Assn.ZeroCredit ((baseCaseColorSpec w).post x args r) :=
  zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_mul
      (zeroCredit_mul
        (zeroCredit_mul
          (zeroCredit_mul (zeroCredit_pure _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)

private theorem zeroCredit_prepPartPost' (w : ℕ) (x : Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ)
    (args : List ℕ) (r : ℕ) : Assn.ZeroCredit ((eulerPrepPartSpec w).post x args r) :=
  zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
      zeroCredit_mul
        (zeroCredit_mul
          (zeroCredit_mul
            (zeroCredit_mul
              (zeroCredit_mul
                (zeroCredit_mul
                  (zeroCredit_mul (zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                  (Assn.zeroCredit_list _ _))
                (Assn.zeroCredit_list _ _))
              (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

private theorem zeroCredit_postCombPost' (w : ℕ)
    (x : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ)
    (args : List ℕ) (r : ℕ) : Assn.ZeroCredit ((eulerPostCombSpec w).post x args r) :=
  zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_mul
      (zeroCredit_mul
        (zeroCredit_mul (zeroCredit_pure _) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)

private theorem zeroCredit_multiEulerColorPost (cfg : ExtendToCfg) (K : ℕ)
    (w : ℕ) (x : EulerColorInput) (args : List ℕ) (ds₀ : DS9.DictState) (v : ℕ) (ds' : DS9.DictState) :
    Assn.ZeroCredit ((multiEulerColorOSpec cfg K w).post x args ds₀ v ds') :=
  zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
      zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
        zeroCredit_iSup fun _ =>
          zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
            (zeroCredit_mul (zeroCredit_mul (zeroCredit_pure _) (Assn.zeroCredit_list _ _))
              (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)

/-! ### Factored modular helpers for the recursive tail of `multiEulerColorProg` -/

/-- Steps 2g-2h of `multiEulerColorProg`:
`if lam0 < uncol { r2 := multiExtP(...) } else { skip }; return dH + muH`. -/
private theorem multiEulerColorProg_ext_ret {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {multiExtP : ℕ}
    (hextS : OMeetsStages O w p multiExtP (multiExtendToOSpec cfg K w)
      (fun _ _ _ => 1) (fun x _ _ _ => eulerAlpha cfg.C4 x.sub.length)
      (fun x _ _ _ => eulerBeta x.sub.length x.graph.maxDeg) (fun _ _ _ => 0))
    {x : EulerColorInput} {args : List ℕ} {ds₀ ds₂ : DS9.DictState}
    {ctr eP sP cP headP degP_ptr vScrP poolP dictH uncol : ℕ}
    {colDrop : List ℕ} {ρ₁₀ : Regs}
    (hargs : args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hDs₂ : dictCleanInv dictH K ds₂) (hKcap : 16 * x.sub.length + cfg.dictCapConst ≤ K)
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hΔ3 : 3 ≤ x.graph.maxDeg) (hΔ_le_m' : x.graph.maxDeg ≤ x.sub.length)
    (hμ_le_Δ : x.graph.maxMult ≤ x.graph.maxDeg)
    (hwb_cfg : cfg.wordBound x.n x.es.length < 2 ^ w)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w)
    (hm'_le_m : x.sub.length ≤ x.es.length)
    (hcolDrop_len : colDrop.length = x.es.length)
    (hcolDrop_part : x.graph.IsPartialColoring (x.graph.maxDeg + x.graph.maxMult)
      (colOfList x.es.length colDrop))
    (huncol_eq : uncol = (x.graph.uncolored (colOfList x.es.length colDrop)).card)
    (hag_drop : AgreeOutsideSub x.sub x.col colDrop)
    (huncol_le_7 : uncol ≤ 7 * ceilDiv x.sub.length x.graph.maxDeg)
    (hL_ext : cfg.edgeScratchSize x.sub.length ≤ x.poolLen cfg)
    (hρ_1 : ρ₁₀ 1 = eP) (hρ_2 : ρ₁₀ 2 = x.n) (hρ_3 : ρ₁₀ 3 = x.es.length)
    (hρ_4 : ρ₁₀ 4 = sP) (hρ_5 : ρ₁₀ 5 = x.sub.length) (hρ_6 : ρ₁₀ 6 = cP)
    (hρ_9 : ρ₁₀ 9 = vScrP) (hρ_10 : ρ₁₀ 10 = poolP) (hρ_11 : ρ₁₀ 11 = dictH)
    (hρ_12 : ρ₁₀ 12 = x.graph.maxDeg)
    (hρ_13 : ρ₁₀ 13 = x.graph.maxMult) (hρ_21 : ρ₁₀ 21 = uncol)
    (hρ_22 : ρ₁₀ 22 = ceilDiv x.sub.length x.graph.maxDeg) :
    let H_pool : List ℕ → Assn := fun curCol =>
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP curCol *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (x.poolLen cfg) 0)
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₁₀ ∧ ds = ds₂⌝ * H_pool colDrop)
      (.seq (.cond (.bin .lt (.reg 22) (.reg 21))
          (.call 23 multiExtP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
            .reg 22, .reg 6, .reg 9, .reg 10, .reg 11])
          .nop)
        (.ret (.bin .add (.reg 12) (.reg 13))))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      1 (fun _ => eulerAlpha cfg.C4 x.sub.length)
      (fun _ => eulerBeta x.sub.length x.graph.maxDeg) 23 := by
  intro H_pool
  set m' := x.sub.length
  set ΔH := x.graph.maxDeg
  set μH := x.graph.maxMult
  set lam0 := ceilDiv m' ΔH
  set L := x.poolLen cfg
  set α_cur : Fin 1 → ℝ := fun _ => eulerAlpha cfg.C4 m'
  set β_cur : Fin 1 → ℝ := fun _ => eulerBeta m' ΔH
  have hH_pool_zc : ∀ curCol, Assn.ZeroCredit (H_pool curCol) := fun _ =>
    zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
      (zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  have hα_cur_pos : 0 < eulerAlpha cfg.C4 m' := by
    unfold eulerAlpha
    exact mul_pos (Nat.cast_pos.mpr (by have := cfg.hC4; omega)) (Nat.cast_pos.mpr (by omega))
  have hev_ext_cond : ∀ ρ ds, EvalsToO O.isPriv w ρ (⌜ρ = ρ₁₀ ∧ ds = ds₂⌝ * H_pool colDrop)
      (.bin .lt (.reg 22) (.reg 21)) (if lam0 < uncol then 1 else 0) := by
    intro ρ ds
    refine evalsToO_pure_mul' fun h => ?_
    exact EvalsToO.lt (EvalsToO.reg_eq (by rw [h.1, hρ_22]))
      (EvalsToO.reg_eq (by rw [h.1, hρ_21])) (by omega)
  let PostExtProp : List ℕ → DS9.DictState → Prop := fun col' ds' =>
    dictCleanInv dictH K ds' ∧
    AgreeOutsideSub x.sub x.col col' ∧
    x.graph.IsPartialColoring (ΔH + μH) (colOfList x.es.length col') ∧
    (x.graph.uncolored (colOfList x.es.length col')).card ≤ lam0
  have hcond_ext : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₁₀ ∧ ds = ds₂⌝ * H_pool colDrop)
      (.cond (.bin .lt (.reg 22) (.reg 21))
        (.call 23 multiExtP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
          .reg 22, .reg 6, .reg 9, .reg 10, .reg 11])
        .nop)
      (fun o ρ ds' => ⨆ col', ⨆ r2,
        ⌜o = .normal ∧ ρ = Function.update ρ₁₀ 23 r2 ∧ PostExtProp col' ds'⌝ * H_pool col')
      1 α_cur β_cur 17 := by
    refine (OTriStages.cond (D := 13) hev_ext_cond ?_ ?_).mono_bound (fun _ => le_rfl) (fun _ => le_rfl)
      (by simp only [Expr.size]; omega)
    · -- `lam0 < uncol`: call `multiExtP`
      intro hgt_nz
      have hgt : lam0 < uncol := by split_ifs at hgt_nz with h <;> omega
      let xE : ExtendToInput := ⟨x.n, x.es, x.hloop, x.sub, colDrop⟩
      let extArgs : List ℕ := [eP, x.n, x.es.length, sP, m', ΔH, μH, lam0, cP, vScrP, poolP, dictH]
      let F_ext : Assn :=
        Assn.list headP (List.replicate (x.n + 1) 0) *
        Assn.list degP_ptr (List.replicate x.n 0) *
        Assn.list (poolP + cfg.edgeScratchSize m') (List.replicate (L - cfg.edgeScratchSize m') 0)
      have hF_ext_zc : Assn.ZeroCredit F_ext :=
        zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _)
      have hpreE_le : H_pool colDrop ≤ (multiExtendToOSpec cfg K w).pre xE extArgs ds₂ * F_ext := by
        dsimp only [multiExtendToOSpec]
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
          (Assn.le_iSup_of cP (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP
            (Assn.le_iSup_of dictH le_rfl)))))) le_rfl)
        have hpureE : extArgs = [eP, xE.n, xE.es.length, sP, xE.sub.length, xE.graph.maxDeg,
            xE.graph.maxMult, ceilDiv xE.sub.length xE.graph.maxDeg, cP, vScrP, poolP, dictH] ∧
            dictCleanInv dictH K ds₂ ∧ 16 * xE.sub.length + cfg.dictCapConst ≤ K ∧
            xE.sub.Nodup ∧ (∀ e ∈ xE.sub, e < xE.es.length) ∧
            xE.col.length = xE.es.length ∧ 3 ≤ xE.graph.maxDeg ∧
            xE.graph.IsPartialColoring (xE.graph.maxDeg + xE.graph.maxMult)
              (colOfList xE.es.length xE.col) ∧
            ceilDiv xE.sub.length xE.graph.maxDeg <
              (xE.graph.uncolored (colOfList xE.es.length xE.col)).card ∧
            (xE.graph.uncolored (colOfList xE.es.length xE.col)).card ≤
              7 * ceilDiv xE.sub.length xE.graph.maxDeg ∧
            cfg.wordBound xE.n xE.es.length < 2 ^ w :=
          ⟨rfl, hDs₂, hKcap, hnd, hsub, hcolDrop_len, hΔ3, hcolDrop_part,
            by change lam0 < (x.graph.uncolored (colOfList x.es.length colDrop)).card; rwa [← huncol_eq],
            by change (x.graph.uncolored (colOfList x.es.length colDrop)).card ≤ 7 * lam0; rwa [← huncol_eq],
            hwb_cfg⟩
        have hsplitE : Assn.list poolP (List.replicate L 0) =
            Assn.list poolP (List.replicate (cfg.edgeScratchSize m') 0) *
            Assn.list (poolP + cfg.edgeScratchSize m') (List.replicate (L - cfg.edgeScratchSize m') 0) :=
          list_replicate_split_le_eq poolP hL_ext
        have heq : H_pool colDrop =
            (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
              Assn.list cP colDrop * Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
              Assn.list poolP (List.replicate (cfg.edgeScratchSize m') 0)) * F_ext := by
          dsimp only [H_pool, F_ext]; rw [hsplitE]; ac_rfl
        rw [heq]
        refine Assn.mul_le_mul_of_le ?_ le_rfl
        simp only [mul_assoc]
        exact Assn.le_pure_mul hpureE le_rfl
      have hev_ext : EvalsArgsO O.isPriv w ρ₁₀
          ((multiExtendToOSpec cfg K w).pre xE extArgs ds₂ * F_ext)
          [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
           .reg 22, .reg 6, .reg 9, .reg 10, .reg 11]
          extArgs :=
        EvalsArgsO.cons (EvalsToO.reg_eq hρ_1)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_2)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_3)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_4)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_5)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_12)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_13)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_22)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_6)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_9)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_10)
        (EvalsArgsO.cons (EvalsToO.reg_eq hρ_11) EvalsArgsO.nil)))))))))))
      have hcallE := (OTriStages.call (r := 23) (ds₀ := ds₂) hextS hF_ext_zc hev_ext).mono_pre
        (P' := fun ρ ds => ⌜ρ = ρ₁₀ ∧ ds = ds₂⌝ * H_pool colDrop) fun ρ ds =>
          Assn.mul_le_mul_of_le le_rfl hpreE_le
      refine (hcallE.mono_post fun o ρ ds' => iSup_le fun v => ?_).mono_bound
        (fun _ => le_rfl) (fun _ => le_rfl) (by simp only [argsSize, Expr.size]; omega)
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      dsimp only [multiExtendToOSpec]
      simp only [Assn.iSup_mul]
      refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun cP' =>
        iSup_le fun vScrP' => iSup_le fun poolP' => iSup_le fun dictH' => iSup_le fun col' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hDs', hag', hcol', hunc'⟩ => ?_
      simp only [extArgs, List.cons.injEq, and_true] at harg_eq
      rcases harg_eq with ⟨rfl, _, _, rfl, _, _, _, _, rfl, rfl, rfl, rfl⟩
      refine le_trans ?_ (Assn.le_iSup_of col' (Assn.le_iSup_of v le_rfl))
      have hrecombE : Assn.list poolP (List.replicate (cfg.edgeScratchSize m') 0) *
          Assn.list (poolP + cfg.edgeScratchSize m') (List.replicate (L - cfg.edgeScratchSize m') 0) =
          Assn.list poolP (List.replicate L 0) :=
        (list_replicate_split_le_eq poolP hL_ext).symm
      have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
          (Assn.list sP x.sub * (Assn.list cP col' *
            (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
              (Assn.list poolP (List.replicate (cfg.edgeScratchSize m') 0) * F_ext)))) =
          H_pool col' := by
        dsimp only [H_pool, F_ext]
        calc _ = Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
            Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
            Assn.list degP_ptr (List.replicate x.n 0) *
            Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
            (Assn.list poolP (List.replicate (cfg.edgeScratchSize m') 0) *
              Assn.list (poolP + cfg.edgeScratchSize m') (List.replicate (L - cfg.edgeScratchSize m') 0)) := by ac_rfl
          _ = _ := by rw [hrecombE]
      rw [heq]
      have hpE : PostExtProp col' ds' := ⟨hDs', AgreeOutsideSub.trans hag_drop hag', hcol', hunc'⟩
      exact Assn.le_pure_mul ⟨ho, hρ, hpE⟩ (Assn.le_mul_gc _)
    · -- `uncol ≤ lam0`: `skip` padded with 1 zero-cost stage `(α_cur, β_cur)`.
      intro hgt_z
      have hle : uncol ≤ lam0 := Nat.le_of_not_lt fun h => by simp [h] at hgt_z
      have hnop := OTriStages.nop_det (O := O) (w := w) (p := p) (ρ := ρ₁₀) (ds₀ := ds₂)
        (hH_pool_zc colDrop)
      have hpad := (hnop.pad_left (m := 1) (α' := α_cur) (β' := β_cur)
        (fun _ => hα_cur_pos)).cast (Nat.add_zero 1)
        (fun i => by
          have hi : i.cast (Nat.add_zero 1).symm = Fin.castAdd 0 i := by ext; simp
          rw [hi, Fin.append_left])
        (fun i => by
          have hi : i.cast (Nat.add_zero 1).symm = Fin.castAdd 0 i := by ext; simp
          rw [hi, Fin.append_left])
        rfl
      refine (hpad.mono_post fun o ρ ds' => Assn.pure_mul_le.mpr fun ⟨ho, hρ, hds'⟩ => ?_).mono_bound
        (fun _ => le_rfl) (fun _ => le_rfl) (by omega)
      rcases hds' with rfl
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.le_iSup_of colDrop (Assn.le_iSup_of (ρ₁₀ 23) le_rfl)) le_rfl)
      have hupd : Function.update ρ₁₀ 23 (ρ₁₀ 23) = ρ₁₀ := Function.update_eq_self 23 ρ₁₀
      have hpE : PostExtProp colDrop ds' := ⟨hDs₂, hag_drop, hcolDrop_part, by rwa [← huncol_eq]⟩
      calc H_pool colDrop ≤ ⌜o = .normal ∧ ρ = Function.update ρ₁₀ 23 (ρ₁₀ 23) ∧ PostExtProp colDrop ds'⌝ *
            H_pool colDrop := Assn.le_pure_mul ⟨ho, by rw [hupd]; exact hρ, hpE⟩ le_rfl
        _ ≤ _ * Assn.gc := Assn.le_mul_gc _
  -- Step 2h: `return dH + muH`.
  have hret_rec : OTriStages O w p
      (fun ρ ds' => ⨆ col', ⨆ r2,
        ⌜ρ = Function.update ρ₁₀ 23 r2 ∧ PostExtProp col' ds'⌝ * H_pool col')
      (.ret (.bin .add (.reg 12) (.reg 13)))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      0 Fin.elim0 Fin.elim0 4 := by
    refine OTriStages.exists_pre fun col' => OTriStages.exists_pre fun r2 =>
      OTriStages.of_oracle fun ds_f => ?_
    refine (OTriStages.pure_pre (φ := PostExtProp col' ds_f)
        (P := fun ρ ds => ⌜ρ = Function.update ρ₁₀ 23 r2 ∧ ds = ds_f⌝ * H_pool col')
        fun hpE => ?_).mono_pre fun ρ ds => by
      rw [← mul_assoc, ← Assn.pure_and]
      refine Assn.pure_mul_le.mpr fun ⟨h1, h2, h3⟩ => ?_
      rw [h1] at h3
      exact Assn.le_pure_mul h3 (Assn.le_pure_mul ⟨h2, h1⟩ le_rfl)
    have hev_r : EvalsToO O.isPriv w (Function.update ρ₁₀ 23 r2) (H_pool col')
        (.bin .add (.reg 12) (.reg 13)) (ΔH + μH) :=
      EvalsToO.add (EvalsToO.reg_eq (by rw [Function.update_of_ne (by decide), hρ_12]))
        (EvalsToO.reg_eq (by rw [Function.update_of_ne (by decide), hρ_13])) (by omega)
    have hr0 := OTriStages.ret_det (O := O) (w := w) (p := p) (ds₀ := ds_f)
      (hH_pool_zc col') hev_r
    refine hr0.mono_post fun o _ ds' => Assn.pure_mul_le.mpr fun ⟨ho, hds'⟩ => ?_
    subst ho; rcases hds' with rfl
    dsimp only [multiEulerColorOSpec]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of ctr (Assn.le_iSup_of eP
      (Assn.le_iSup_of sP (Assn.le_iSup_of cP (Assn.le_iSup_of headP
        (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP
          (Assn.le_iSup_of dictH (Assn.le_iSup_of col' le_rfl)))))))))) le_rfl)
    have hpost_pure : args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        (Outcome.returned (ΔH + μH)).value = x.graph.maxDeg + x.graph.maxMult ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        x.graph.IsPartialColoring (x.graph.maxDeg + x.graph.maxMult) (colOfList x.es.length col') ∧
        (x.graph.uncolored (colOfList x.es.length col')).card ≤ ceilDiv x.sub.length x.graph.maxDeg ∧
        (x.graph.maxDeg ≤ 2 → (x.graph.uncolored (colOfList x.es.length col')).card = 0) :=
      ⟨hargs, rfl, hpE.1, hpE.2.1, hpE.2.2.1, hpE.2.2.2, fun hle => by omega⟩
    calc H_pool col' ≤ ⌜_⌝ * H_pool col' := Assn.le_pure_mul hpost_pure le_rfl
      _ = ⌜_⌝ * Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
          Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list poolP (List.replicate L 0) := by dsimp only [H_pool]; ac_rfl
      _ ≤ _ * Assn.gc := Assn.le_mul_gc _
  have h2gh := OTriStages.seq_det0_right hcond_ext
    (hret_rec.mono_pre fun ρ ds => iSup_le fun col' => iSup_le fun r2 =>
      Assn.pure_mul_le.mpr fun ⟨_, hρ, hpE⟩ =>
        le_trans (Assn.le_pure_mul ⟨hρ, hpE⟩ le_rfl)
          (Assn.le_iSup_of col' (Assn.le_iSup_of r2 le_rfl)))
    (fun v ρ ds => iSup_le fun col' => iSup_le fun r2 =>
      Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
  exact h2gh.mono_bound (fun _ => le_rfl) (fun _ => le_rfl) (by omega)

/-- Steps 2e-2h of `multiEulerColorProg`: `postP`, `lam0`, `if lam0 < uncol { multiExtP } else { skip }`,
`return dH + muH`. Uses `Vizing.euler_uncolored_bound_of_palette` for the `Δ_H + μ_H` palette! -/
private theorem multiEulerColorProg_post_lam0_ext_ret {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {postP multiExtP : ℕ}
    (hpostO : OMeets O w p postP
      (((eulerPostCombSpec w).withCost fun x _ =>
        eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
          (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)).toOSpec DS9.DictState))
    (hextS : OMeetsStages O w p multiExtP (multiExtendToOSpec cfg K w)
      (fun _ _ _ => 1) (fun x _ _ _ => eulerAlpha cfg.C4 x.sub.length)
      (fun x _ _ _ => eulerBeta x.sub.length x.graph.maxDeg) (fun _ _ _ => 0))
    {x : EulerColorInput} {args : List ℕ} {ds₀ ds₂ : DS9.DictState}
    {ctr eP sP cP headP degP_ptr vScrP poolP dictH : ℕ}
    {sub₁ sub₂ col₁ col₂ : List ℕ} {ρ₈ : Regs}
    (hargs : args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hDs₂ : dictCleanInv dictH K ds₂) (hKcap : 16 * x.sub.length + cfg.dictCapConst ≤ K)
    (hnd : x.sub.Nodup) (hnd₂ : sub₂.Nodup)
    (hsub : ∀ e ∈ x.sub, e < x.es.length) (hsub₂ : ∀ e ∈ sub₂, e < x.es.length)
    (hperm : (sub₁ ++ sub₂).Perm x.sub)
    (hm₁_eq : sub₁.length = (x.sub.length + 1) / 2)
    (hm₂_eq : sub₂.length = x.sub.length / 2)
    (hΔ3 : 3 ≤ x.graph.maxDeg) (hΔ_le_m' : x.graph.maxDeg ≤ x.sub.length)
    (hμ_le_Δ : x.graph.maxMult ≤ x.graph.maxDeg)
    (hΔ₁_H : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ x.graph.maxDeg / 2 + 1)
    (hΔ₂_H : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ x.graph.maxDeg / 2 + 1)
    (hΔ_sum : x.graph.maxDeg ≤ (subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₂).maxDeg)
    (hμ₁_H : (subEdgeGraph x.es x.hloop sub₁).maxMult ≤ (x.graph.maxMult + 1) / 2)
    (hμ₂_H : (subEdgeGraph x.es x.hloop sub₂).maxMult ≤ (x.graph.maxMult + 1) / 2)
    (hμ_sum : x.graph.maxMult ≤ (subEdgeGraph x.es x.hloop sub₁).maxMult + (subEdgeGraph x.es x.hloop sub₂).maxMult)
    (hwb_cfg : cfg.wordBound x.n x.es.length < 2 ^ w)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w)
    (hm'_le_m : x.sub.length ≤ x.es.length)
    (hcol₁_len : col₁.length = x.es.length)
    (hag₁ : AgreeOutsideSub sub₁ x.col col₁)
    (hcol₁ : (subEdgeGraph x.es x.hloop sub₁).IsPartialColoring
      ((subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₁).maxMult)
      (colOfList x.es.length col₁))
    (hunc₁ : ((subEdgeGraph x.es x.hloop sub₁).uncolored (colOfList x.es.length col₁)).card ≤
      ceilDiv ((x.sub.length + 1) / 2) (subEdgeGraph x.es x.hloop sub₁).maxDeg)
    (hunc₁_base : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ 2 →
      ((subEdgeGraph x.es x.hloop sub₁).uncolored (colOfList x.es.length col₁)).card = 0)
    (hag₂ : AgreeOutsideSub sub₂ col₁ col₂)
    (hcol₂ : (subEdgeGraph x.es x.hloop sub₂).IsPartialColoring
      ((subEdgeGraph x.es x.hloop sub₂).maxDeg + (subEdgeGraph x.es x.hloop sub₂).maxMult)
      (colOfList x.es.length col₂))
    (hunc₂ : ((subEdgeGraph x.es x.hloop sub₂).uncolored (colOfList x.es.length col₂)).card ≤
      ceilDiv (x.sub.length / 2) (subEdgeGraph x.es x.hloop sub₂).maxDeg)
    (hunc₂_base : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ 2 →
      ((subEdgeGraph x.es x.hloop sub₂).uncolored (colOfList x.es.length col₂)).card = 0)
    (hL_ext : cfg.edgeScratchSize x.sub.length ≤ x.poolLen cfg)
    (hL_comb : ∀ K, K ≤ 2 * x.sub.length + 3 → x.sub.length + 2 * (K + 1) ≤ x.poolLen cfg)
    (hρ_1 : ρ₈ 1 = eP) (hρ_2 : ρ₈ 2 = x.n) (hρ_3 : ρ₈ 3 = x.es.length)
    (hρ_4 : ρ₈ 4 = sP) (hρ_5 : ρ₈ 5 = x.sub.length) (hρ_6 : ρ₈ 6 = cP)
    (hρ_9 : ρ₈ 9 = vScrP) (hρ_10 : ρ₈ 10 = poolP) (hρ_11 : ρ₈ 11 = dictH)
    (hρ_12 : ρ₈ 12 = x.graph.maxDeg)
    (hρ_13 : ρ₈ 13 = x.graph.maxMult)
    (hρ_16 : ρ₈ 16 = x.sub.length / 2)
    (hρ_17 : ρ₈ 17 = poolP + (x.sub.length + 1) / 2)
    (hρ_19 : ρ₈ 19 = (subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₁).maxMult)
    (hρ_20 : ρ₈ 20 = (subEdgeGraph x.es x.hloop sub₂).maxDeg + (subEdgeGraph x.es x.hloop sub₂).maxMult) :
    let m' := x.sub.length
    let m₁ := (m' + 1) / 2
    let m₂ := m' / 2
    let ΔH := x.graph.maxDeg
    let μH := x.graph.maxMult
    let κ₁ := (subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₁).maxMult
    let κ₂ := (subEdgeGraph x.es x.hloop sub₂).maxDeg + (subEdgeGraph x.es x.hloop sub₂).maxMult
    let L := x.poolLen cfg
    let H_mid : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col₂ *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP sub₁ *
      Assn.list (poolP + m₁) sub₂ *
      Assn.list (poolP + m') (List.replicate (L - m') 0)
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₈ ∧ ds = ds₂⌝ * H_mid)
      (.seq (.call 21 postP [.reg 4, .reg 5, .reg 17, .reg 16, .reg 19, .reg 20,
        .bin .add (.reg 12) (.reg 13), .reg 6, .reg 10])
      (.seq (.assign 22 (.bin .div (.bin .sub (.bin .add (.reg 5) (.reg 12)) (.const 1)) (.reg 12)))
      (.seq (.cond (.bin .lt (.reg 22) (.reg 21))
        (.call 23 multiExtP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
          .reg 22, .reg 6, .reg 9, .reg 10, .reg 11])
        .nop)
      (.ret (.bin .add (.reg 12) (.reg 13))))))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      1 (fun _ => eulerAlpha cfg.C4 m') (fun _ => eulerBeta m' ΔH)
      (eulerPostCombCost m' m₂ (κ₁ + κ₂) (κ₁ + κ₂ - (ΔH + μH)) + 85) := by
  intro m' m₁ m₂ ΔH μH κ₁ κ₂ L H_mid
  let H := x.graph
  let H₁ := subEdgeGraph x.es x.hloop sub₁
  let H₂ := subEdgeGraph x.es x.hloop sub₂
  have hm₁₂ : sub₁.length + sub₂.length = m' := by omega
  have hcol₂_len : col₂.length = x.es.length := hag₂.1.symm.trans hcol₁_len
  have hdisj_list : ∀ e ∈ sub₁, e ∉ sub₂ := by
    have hnd12 := (List.nodup_append.1 (hperm.nodup_iff.2 hnd)).2.2
    intro e he1 he2; exact hnd12 e he1 e he2 rfl
  have hcol₁_on_col₂ : H₁.IsPartialColoring κ₁ (colOfList x.es.length col₂) := by
    have heq := colOfList_eq_on_sub_of_agreeOutside (es := x.es) (sub₁ := sub₁) (sub₂ := sub₂)
      hcol₁_len hdisj_list hag₂
    exact (isPartialColoring_congr_on_edges (fun e he => heq e he)).1 hcol₁
  have hunc₁_on_col₂ : (H₁.uncolored (colOfList x.es.length col₂)).card =
      (H₁.uncolored (colOfList x.es.length col₁)).card := by
    have heq := colOfList_eq_on_sub_of_agreeOutside (es := x.es) (sub₁ := sub₁) (sub₂ := sub₂)
      hcol₁_len hdisj_list hag₂
    exact (congrArg Finset.card (uncolored_congr_on_edges (fun e he => heq e he))).symm
  set K := κ₁ + κ₂
  set target := ΔH + μH
  set s := K - target
  have htK : target ≤ K := by dsimp only [target, K, κ₁, κ₂, ΔH, μH]; omega
  have hs_le_3 : s ≤ 3 := by dsimp only [s, K, κ₁, κ₂, target, ΔH, μH]; omega
  have hK_le_2m3 : K ≤ 2 * m' + 3 := by dsimp only [K, κ₁, κ₂, m']; omega
  have hK_sub_s : K - s = target := by omega
  have hL_ge_comb : m' + 2 * (K + 1) ≤ L := hL_comb K hK_le_2m3
  have hsh_comb := shiftSub2Run_combine x.hloop hsub hnd hperm hcol₂_len hcol₁_on_col₂ hcol₂
  dsimp only at hsh_comb
  have hle2_col₂ : ∀ e ∈ sub₂, col₂.getD e 0 + κ₁ ≤ K := fun e he => by
    have he_lt : e < x.es.length := hsub₂ e he
    let fe : Fin x.es.length := ⟨e, he_lt⟩
    have hfe : fe ∈ H₂.edges := (mem_subFinset_iff x.es sub₂ fe).2 he
    cases hval : col₂.getD e 0 with
    | zero => dsimp only [K]; omega
    | succ c =>
        have hsome : colOfList x.es.length col₂ fe = some (c + 1) :=
          (colOfList_eq_some_iff).2 ⟨hval, by omega⟩
        have hlt := (hcol₂.1 fe hfe (c + 1) hsome).2
        dsimp only [K, κ₂] at *; omega
  -- Step 2e: `uncol := postP(...)`
  let F_post : Assn :=
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list headP (List.replicate (x.n + 1) 0) *
    Assn.list degP_ptr (List.replicate x.n 0) *
    Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0)
  have hF_post_zc : Assn.ZeroCredit F_post :=
    zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _)
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  let postArgs : List ℕ := [sP, m', poolP + m₁, m₂, κ₁, κ₂, target, cP, poolP]
  have hpost_le : H_mid ≤
      (eulerPostCombSpec w).pre (x.sub, sub₁, sub₂, κ₁, κ₂, target, col₂, L) postArgs * F_post := by
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of sP
      (Assn.le_iSup_of cP (Assn.le_iSup_of poolP le_rfl))) le_rfl)
    have hpure_post : postArgs = [sP, x.sub.length, poolP + sub₁.length, sub₂.length,
        κ₁, κ₂, target, cP, poolP] ∧
        sub₁.length + sub₂.length = x.sub.length ∧
        x.sub.Nodup ∧ sub₂.Nodup ∧
        (∀ e ∈ x.sub, e < col₂.length) ∧
        (∀ e ∈ sub₂, e < col₂.length) ∧
        (∀ e ∈ sub₂, col₂.getD e 0 + κ₁ ≤ κ₁ + κ₂) ∧
        (∀ e ∈ x.sub, (shiftSub2Run κ₁ col₂ sub₂).getD e 0 ≤ κ₁ + κ₂) ∧
        target ≤ κ₁ + κ₂ ∧
        x.sub.length + 2 * (κ₁ + κ₂ + 1) ≤ L ∧
        x.sub.length + 1 < 2 ^ w ∧
        2 * (κ₁ + κ₂ + 1) + 1 < 2 ^ w ∧ 1 < 2 ^ w :=
      ⟨by simp [postArgs, hm₁_eq, hm₂_eq, m₁, m₂, m'], hm₁₂, hnd, hnd₂,
        fun e he => hcol₂_len ▸ hsub e he, fun e he => hcol₂_len ▸ hsub₂ e he,
        hle2_col₂, hsh_comb.2.1, htK, hL_ge_comb, by omega, by omega, by omega⟩
    have heq : H_mid =
        (Assn.list sP x.sub * Assn.list cP col₂ * Assn.list poolP sub₁ *
          Assn.list (poolP + sub₁.length) sub₂ *
          Assn.list (poolP + m') (List.replicate (L - m') 0)) * F_post := by
      dsimp only [H_mid, F_post]; rw [hm₁_eq]; ac_rfl
    rw [heq]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    simp only [mul_assoc]
    exact Assn.le_pure_mul hpure_post le_rfl
  have hev_post : EvalsArgsO O.isPriv w ρ₈ H_mid
      [.reg 4, .reg 5, .reg 17, .reg 16, .reg 19, .reg 20,
       .bin .add (.reg 12) (.reg 13), .reg 6, .reg 10] postArgs :=
    EvalsArgsO.cons (EvalsToO.reg_eq hρ_4)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_5)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_17)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_16)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_19)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_20)
    (EvalsArgsO.cons (EvalsToO.add (EvalsToO.reg_eq hρ_12) (EvalsToO.reg_eq hρ_13) (by omega))
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_6)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_10) EvalsArgsO.nil))))))))
  have hcall_post := OTriStages.call_det (r := 21) (ds₀ := ds₂) hpostO
    (zeroCredit_postCombPost' w (x.sub, sub₁, sub₂, κ₁, κ₂, target, col₂, L) postArgs)
    hF_post_zc hev_post hpost_le
  set resComb := combineUncolorRelabelModel x.sub sub₂ κ₁ K s col₂
  set colDrop := resComb.1
  set uncol := resComb.2
  have hcomb_spec := combineUncolorRelabelModel_spec x.hloop hsub hnd hperm hcol₂_len
    (by omega : s ≤ κ₁ + κ₂) hcol₁_on_col₂ hcol₂
  dsimp only at hcomb_spec
  have hcolDrop_len : colDrop.length = x.es.length := hcomb_spec.1
  have hcolDrop_part : H.IsPartialColoring (ΔH + μH) (colOfList x.es.length colDrop) := by
    have h1 := hcomb_spec.2.2.1; rwa [hK_sub_s] at h1
  have huncol_eq : uncol = (H.uncolored (colOfList x.es.length colDrop)).card := hcomb_spec.2.2.2.1
  have hag_drop : AgreeOutsideSub x.sub x.col colDrop := by
    have hag1_sub : AgreeOutsideSub x.sub x.col col₁ :=
      AgreeOutsideSub.mono (fun e he => hperm.subset (List.mem_append_left _ he)) hag₁
    have hag2_sub : AgreeOutsideSub x.sub col₁ col₂ :=
      AgreeOutsideSub.mono (fun e he => hperm.subset (List.mem_append_right _ he)) hag₂
    exact AgreeOutsideSub.trans (AgreeOutsideSub.trans hag1_sub hag2_sub) hcomb_spec.2.1
  set lam0 := ceilDiv m' ΔH
  have huncol_le_7 : uncol ≤ 7 * lam0 := by
    set u₁ := (H₁.uncolored (colOfList x.es.length col₂)).card
    set u₂ := (H₂.uncolored (colOfList x.es.length col₂)).card
    set u_drop := uncol - (u₁ + u₂)
    have hdrop_ineq : K * u_drop ≤ (K - target) * m' := hcomb_spec.2.2.2.2.2
    have heb := euler_uncolored_bound_of_palette (m := m') (Δ := ΔH) (m₁ := m₁) (m₂ := m₂)
      (Δ₁ := H₁.maxDeg) (Δ₂ := H₂.maxDeg) (K := K) (target := target)
      (u₁ := u₁) (u₂ := u₂) (u_drop := u_drop)
      (by omega) hΔ3 (by omega) hΔ_sum hΔ₁_H hΔ₂_H
      (by dsimp only [K, κ₁, κ₂, ΔH]; omega) hs_le_3
      (fun h => by rw [hunc₁_on_col₂]; exact hunc₁_base h)
      (fun _ => by rw [hunc₁_on_col₂]; exact hunc₁)
      hunc₂_base (fun _ => hunc₂) hdrop_ineq
    have hge := hcomb_spec.2.2.2.2.1
    omega
  let H_pool : List ℕ → Assn := fun curCol =>
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list sP x.sub *
    Assn.list cP curCol *
    Assn.list headP (List.replicate (x.n + 1) 0) *
    Assn.list degP_ptr (List.replicate x.n 0) *
    Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
    Assn.list poolP (List.replicate L 0)
  have hH_pool_zc : ∀ curCol, Assn.ZeroCredit (H_pool curCol) := fun _ =>
    zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
      (zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  let ρ₉ := Function.update ρ₈ 21 uncol
  have hcall_post' : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₈ ∧ ds = ds₂⌝ * H_mid)
      (.call 21 postP [.reg 4, .reg 5, .reg 17, .reg 16, .reg 19, .reg 20,
        .bin .add (.reg 12) (.reg 13), .reg 6, .reg 10])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₉ ∧ ds = ds₂⌝ * H_pool colDrop)
      0 Fin.elim0 Fin.elim0 (eulerPostCombCost m' m₂ K s + 12) := by
    refine (hcall_post.mono_post fun o ρ ds => iSup_le fun v => ?_).mono_bound
      (fun _ => le_rfl) (fun _ => le_rfl) (by simp only [argsSize, Expr.size, hm₂_eq, m₂]; rfl)
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ, hds⟩ => ?_
    dsimp only [eulerPostCombSpec]
    simp only [Assn.iSup_mul]
    refine iSup_le fun sP' => iSup_le fun cP' => iSup_le fun poolP' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
    simp only [postArgs, List.cons.injEq, and_true] at harg_eq
    rcases harg_eq with ⟨rfl, _, _, _, _, _, _, rfl, rfl⟩
    have hv_eq' : v = uncol := hv_eq
    subst hv_eq'
    have heq : Assn.list sP x.sub * (Assn.list cP colDrop *
        (Assn.list poolP (List.replicate L 0) * F_post)) = H_pool colDrop := by
      dsimp only [H_pool, F_post, colDrop, resComb, K, s, target]; ac_rfl
    rw [heq]
    exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ (Assn.le_mul_gc _)
  -- Step 2f: `lam0 := (m' + dH - 1) / dH`.
  let ρ₁₀ := Function.update ρ₉ 22 lam0
  have hassign_lam0 : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₉ ∧ ds = ds₂⌝ * H_pool colDrop)
      (.assign 22 (.bin .div (.bin .sub (.bin .add (.reg 5) (.reg 12)) (.const 1)) (.reg 12)))
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁₀ ∧ ds = ds₂⌝ * H_pool colDrop)
      0 Fin.elim0 Fin.elim0 8 := by
    refine OTriStages.assign_det (hH_pool_zc colDrop) ?_
    have hρ₉_5 : ρ₉ 5 = m' := by
      change Function.update ρ₈ 21 uncol 5 = m'; rw [Function.update_of_ne (by decide), hρ_5]
    have hρ₉_11 : ρ₉ 12 = ΔH := by
      change Function.update ρ₈ 21 uncol 12 = ΔH; rw [Function.update_of_ne (by decide), hρ_12]
    have hadd := EvalsToO.add (isPriv := O.isPriv) (w := w) (ρ := ρ₉) (H := H_pool colDrop)
      (EvalsToO.reg_eq hρ₉_5) (EvalsToO.reg_eq hρ₉_11) (by omega)
    have hsub1 := EvalsToO.sub hadd (EvalsToO.const (k := 1) (by omega)) (by omega)
    have hdiv := EvalsToO.bin (op := .div) hsub1 (EvalsToO.reg_eq hρ₉_11)
      (by
        simp only [BinOp.eval]
        have : (m' + ΔH - 1) / ΔH ≤ m' + ΔH - 1 := Nat.div_le_self _ _
        omega)
    exact hdiv.congr_val (by simp only [BinOp.eval]; rfl)
  -- Steps 2g-2h via `multiEulerColorProg_ext_ret`.
  have hα_cur_pos : 0 < eulerAlpha cfg.C4 m' := by
    unfold eulerAlpha
    exact mul_pos (Nat.cast_pos.mpr (by have := cfg.hC4; omega)) (Nat.cast_pos.mpr (by omega))
  have h2gh := multiEulerColorProg_ext_ret (args := args) (ds₀ := ds₀) (ctr := ctr) (headP := headP)
    (degP_ptr := degP_ptr) hextS hargs hDs₂ hKcap hnd hsub hΔ3 hΔ_le_m' hμ_le_Δ hwb_cfg hwb_6m
    hm'_le_m hcolDrop_len hcolDrop_part huncol_eq hag_drop huncol_le_7 hL_ext
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 1 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_1])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 2 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_2])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 3 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_3])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 4 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_4])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 5 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_5])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 6 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_6])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 9 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_9])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 10 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_10])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 11 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_11])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 12 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_12])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 13 = _; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_13])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 21 = _; rw [Function.update_of_ne (by decide), Function.update_self])
    (by show Function.update (Function.update ρ₈ 21 uncol) 22 lam0 22 = _; rw [Function.update_self])
  have h2fgh := OTriStages.seq_det0_left (fun _ => hα_cur_pos) hassign_lam0
    (h2gh.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
      Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
    (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
  have h2efgh := OTriStages.seq_det0_left (fun _ => hα_cur_pos) hcall_post'
    (h2fgh.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
      Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
    (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
  exact h2efgh.mono_bound (fun _ => le_rfl) (fun _ => le_rfl) (by omega)

/-! ### Factored modular helpers for `multiEulerColorProg_omeetsStages` -/

/-- Steps 1a-1b of `multiEulerColorProg`: `dH := degP(...)` followed by `muH := multP(...)`. -/
private theorem multiEulerColorProg_deg_mult_step {cfg : ExtendToCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {degP multP : ℕ}
    (hdegO : OMeets O w p degP
      (((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length).toOSpec DS9.DictState))
    (hmultO : OMeets O w p multP
      (((subMaxMultSpec w).withCost fun x _ => subMaxMultCost x.2.2.length).toOSpec DS9.DictState))
    {x : EulerColorInput} {ds₀ : DS9.DictState}
    {eP sP cP headP degP_ptr vScrP poolP : ℕ} {ρ_init : Regs}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w) (hm'_le_m : x.sub.length ≤ x.es.length)
    (hL_ge_2m' : 2 * x.sub.length ≤ x.poolLen cfg)
    (hρ_1 : ρ_init 1 = eP) (hρ_4 : ρ_init 4 = sP) (hρ_5 : ρ_init 5 = x.sub.length)
    (hρ_7 : ρ_init 7 = headP) (hρ_8 : ρ_init 8 = degP_ptr) (hρ_10 : ρ_init 10 = poolP) :
    let H_base : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (x.poolLen cfg) 0)
    let ρ₁ := Function.update ρ_init 12 x.graph.maxDeg
    let ρ₂ := Function.update ρ₁ 13 x.graph.maxMult
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ_init ∧ ds = ds₀⌝ * H_base)
      (.call 12 degP [.reg 1, .reg 4, .reg 5, .reg 8])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁ ∧ ds = ds₀⌝ * H_base)
      0 Fin.elim0 Fin.elim0 (subMaxDegCost x.sub.length + 5) ∧
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H_base)
      (.call 13 multP [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₂ ∧ ds = ds₀⌝ * H_base)
      0 Fin.elim0 Fin.elim0 (subMaxMultCost x.sub.length + 7) := by
  intro H_base ρ₁ ρ₂
  set m' := x.sub.length
  set L := x.poolLen cfg
  constructor
  · let F_deg : Assn :=
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)
    have hF_deg_zc : Assn.ZeroCredit F_deg :=
      zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _)
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
    have hdeg_le : H_base ≤
        (subMaxDegSpec w).pre ⟨x.n, x.es, x.sub⟩ [eP, sP, m', degP_ptr] * F_deg := by
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP
        (Assn.le_iSup_of sP (Assn.le_iSup_of degP_ptr le_rfl))) le_rfl)
      have hpure : [eP, sP, m', degP_ptr] = [eP, sP, x.sub.length, degP_ptr] ∧
          IsLoopless x.es ∧ (∀ e ∈ x.sub, e < x.es.length) ∧ 1 < 2 ^ w :=
        ⟨rfl, x.hloop, hsub, by omega⟩
      have heq : H_base =
          (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
            Assn.list degP_ptr (List.replicate x.n 0)) * F_deg := by
        dsimp only [H_base, F_deg]; ac_rfl
      rw [heq]
      refine Assn.mul_le_mul_of_le ?_ le_rfl
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl
    have hev_deg : EvalsArgsO O.isPriv w ρ_init H_base [.reg 1, .reg 4, .reg 5, .reg 8]
        [eP, sP, m', degP_ptr] :=
      EvalsArgsO.cons (EvalsToO.reg_eq hρ_1)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_4)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_5)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_8) EvalsArgsO.nil)))
    have hcall_deg := OTriStages.call_det (r := 12) (ds₀ := ds₀) hdegO
      (zeroCredit_subMaxDegPost' w ⟨x.n, x.es, x.sub⟩ [eP, sP, m', degP_ptr]) hF_deg_zc hev_deg hdeg_le
    have hΔH_eq : multiMaxDegree (subgraphEdges x.es x.sub) = x.graph.maxDeg :=
      (subEdgeGraph_maxDeg (hloop := x.hloop) hnd hsub).symm
    refine hcall_deg.mono_post fun o ρ ds => iSup_le fun v => ?_
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ, hds⟩ => ?_
    dsimp only [subMaxDegSpec]
    simp only [Assn.iSup_mul]
    refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun degP' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
    simp only [List.cons.injEq, and_true] at harg_eq
    rcases harg_eq with ⟨rfl, rfl, _, rfl⟩
    rw [hΔH_eq] at hv_eq; subst hv_eq
    have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list sP x.sub * (Assn.list degP_ptr (List.replicate x.n 0) * F_deg)) = H_base := by
      dsimp only [H_base, F_deg]; ac_rfl
    rw [heq]
    exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ (Assn.le_mul_gc _)
  · let F_mult : Assn :=
      Assn.list cP x.col *
      Assn.list (headP + x.n) (List.replicate (x.n + 1 - x.n) 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list (poolP + 2 * m') (List.replicate (L - 2 * m') 0)
    have hF_mult_zc : Assn.ZeroCredit F_mult :=
      zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _)
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
    have hhead_split : Assn.list headP (List.replicate (x.n + 1) 0) =
        Assn.list headP (List.replicate x.n 0) *
        Assn.list (headP + x.n) (List.replicate (x.n + 1 - x.n) 0) :=
      list_replicate_split_le_eq headP (by omega)
    have hpool_split_2m : Assn.list poolP (List.replicate L 0) =
        Assn.list poolP (List.replicate (2 * m') 0) *
        Assn.list (poolP + 2 * m') (List.replicate (L - 2 * m') 0) :=
      list_replicate_split_le_eq poolP hL_ge_2m'
    have hmult_le : H_base ≤
        (subMaxMultSpec w).pre ⟨x.n, x.es, x.sub⟩ [eP, sP, m', headP, degP_ptr, poolP] * F_mult := by
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
        (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of poolP le_rfl))))) le_rfl)
      have hpure : [eP, sP, m', headP, degP_ptr, poolP] =
          [eP, sP, x.sub.length, headP, degP_ptr, poolP] ∧
          IsLoopless x.es ∧ (∀ e ∈ x.sub, e < x.es.length) ∧
          x.sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w :=
        ⟨rfl, x.hloop, hsub, by omega, by omega⟩
      have heq : H_base =
          (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
            Assn.list headP (List.replicate x.n 0) * Assn.list degP_ptr (List.replicate x.n 0) *
            Assn.list poolP (List.replicate (2 * m') 0)) * F_mult := by
        dsimp only [H_base, F_mult]; rw [hhead_split, hpool_split_2m]; ac_rfl
      rw [heq]
      refine Assn.mul_le_mul_of_le ?_ le_rfl
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl
    have hρ₁_reg : ∀ k, k ≠ 12 → ρ₁ k = ρ_init k := fun _ hk => Function.update_of_ne hk _ _
    have hev_mult : EvalsArgsO O.isPriv w ρ₁ H_base [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10]
        [eP, sP, m', headP, degP_ptr, poolP] :=
      EvalsArgsO.cons (EvalsToO.reg_eq (by rw [hρ₁_reg 1 (by decide), hρ_1]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by rw [hρ₁_reg 4 (by decide), hρ_4]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by rw [hρ₁_reg 5 (by decide), hρ_5]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by rw [hρ₁_reg 7 (by decide), hρ_7]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by rw [hρ₁_reg 8 (by decide), hρ_8]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by rw [hρ₁_reg 10 (by decide), hρ_10])) EvalsArgsO.nil)))))
    have hcall_mult := OTriStages.call_det (r := 13) (ds₀ := ds₀) hmultO
      (zeroCredit_subMaxMultPost w ⟨x.n, x.es, x.sub⟩ [eP, sP, m', headP, degP_ptr, poolP])
      hF_mult_zc hev_mult hmult_le
    have hμH_eq : maxEdgeMultiplicity (subgraphEdges x.es x.sub) = x.graph.maxMult :=
      (subEdgeGraph_maxMult (hloop := x.hloop) hnd hsub).symm
    refine hcall_mult.mono_post fun o ρ ds => iSup_le fun v => ?_
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ, hds⟩ => ?_
    dsimp only [subMaxMultSpec]
    simp only [Assn.iSup_mul]
    refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun headP' =>
      iSup_le fun degP' => iSup_le fun poolP' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
    simp only [List.cons.injEq, and_true] at harg_eq
    rcases harg_eq with ⟨rfl, rfl, _, rfl, rfl, rfl⟩
    rw [hμH_eq] at hv_eq; subst hv_eq
    have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list sP x.sub * (Assn.list headP (List.replicate x.n 0) *
          (Assn.list degP_ptr (List.replicate x.n 0) *
            (Assn.list poolP (List.replicate (2 * m') 0) * F_mult)))) = H_base := by
      dsimp only [H_base, F_mult]
      calc _ = Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub * Assn.list cP x.col *
          (Assn.list headP (List.replicate x.n 0) *
            Assn.list (headP + x.n) (List.replicate (x.n + 1 - x.n) 0)) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          (Assn.list poolP (List.replicate (2 * m') 0) *
            Assn.list (poolP + 2 * m') (List.replicate (L - 2 * m') 0)) := by ac_rfl
        _ = _ := by rw [← hhead_split, ← hpool_split_2m]
    rw [heq]
    exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ (Assn.le_mul_gc _)

/-- Base branch (`ΔH ≤ 2`) of `multiEulerColorProg`: `r := baseP(...); return dH + muH`. -/
private theorem multiEulerColorProg_base_branch {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {baseP : ℕ}
    (hbaseO : OMeets O w p baseP
      (((baseCaseColorSpec w).withCost fun x _ => baseCaseColorCost x.2.2.1.length).toOSpec DS9.DictState))
    {x : EulerColorInput} {args : List ℕ} {ds₀ : DS9.DictState}
    {ctr eP sP cP headP degP_ptr vScrP poolP dictH : ℕ} {ρ₂ : Regs}
    (hargs : args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hDs : dictCleanInv dictH K ds₀) (hnd : x.sub.Nodup)
    (hsub : ∀ e ∈ x.sub, e < x.es.length) (hcol : x.col.length = x.es.length)
    (hΔ2 : x.graph.maxDeg ≤ 2) (hμ_le_Δ : x.graph.maxMult ≤ x.graph.maxDeg)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w) (hm'_le_m : x.sub.length ≤ x.es.length)
    (hρ_1 : ρ₂ 1 = eP) (hρ_4 : ρ₂ 4 = sP) (hρ_5 : ρ₂ 5 = x.sub.length)
    (hρ_6 : ρ₂ 6 = cP) (hρ_8 : ρ₂ 8 = degP_ptr)
    (hρ_12 : ρ₂ 12 = x.graph.maxDeg) (hρ_13 : ρ₂ 13 = x.graph.maxMult) :
    let H_base : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (x.poolLen cfg) 0)
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H_base)
      (.seq (.call 14 baseP [.reg 1, .reg 4, .reg 5, .reg 6, .reg 8])
        (.ret (.bin .add (.reg 12) (.reg 13))))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      0 Fin.elim0 Fin.elim0 (baseCaseColorCost x.sub.length + 11) := by
  intro H_base
  set m' := x.sub.length
  set ΔH := x.graph.maxDeg
  set μH := x.graph.maxMult
  set L := x.poolLen cfg
  let F_base : Assn :=
    Assn.list headP (List.replicate (x.n + 1) 0) *
    Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
    Assn.list poolP (List.replicate L 0)
  have hF_base_zc : Assn.ZeroCredit F_base :=
    zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _)
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  have hbase_le : H_base ≤
      (baseCaseColorSpec w).pre ⟨x.n, x.es, x.sub, x.col⟩ [eP, sP, m', cP, degP_ptr] * F_base := by
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP
      (Assn.le_iSup_of sP (Assn.le_iSup_of cP (Assn.le_iSup_of degP_ptr le_rfl)))) le_rfl)
    have hpure : [eP, sP, m', cP, degP_ptr] = [eP, sP, x.sub.length, cP, degP_ptr] ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧ x.col.length = x.es.length ∧
        x.sub.length + 1 < 2 ^ w ∧ 4 < 2 ^ w :=
      ⟨rfl, hsub, hcol, by omega, by omega⟩
    have heq : H_base =
        (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
          Assn.list cP x.col * Assn.list degP_ptr (List.replicate x.n 0)) * F_base := by
      dsimp only [H_base, F_base]; ac_rfl
    rw [heq]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    simp only [mul_assoc]
    exact Assn.le_pure_mul hpure le_rfl
  have hev_base : EvalsArgsO O.isPriv w ρ₂ H_base [.reg 1, .reg 4, .reg 5, .reg 6, .reg 8]
      [eP, sP, m', cP, degP_ptr] :=
    EvalsArgsO.cons (EvalsToO.reg_eq hρ_1)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_4)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_5)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_6)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_8) EvalsArgsO.nil))))
  have hcall_base := OTriStages.call_det (r := 14) (ds₀ := ds₀) hbaseO
    (zeroCredit_baseCasePost' w ⟨x.n, x.es, x.sub, x.col⟩ [eP, sP, m', cP, degP_ptr])
    hF_base_zc hev_base hbase_le
  set col' := (baseCaseRun x.es x.col (List.replicate x.n 0) x.sub).1
  let H_after : Assn :=
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list sP x.sub *
    Assn.list cP col' *
    Assn.list headP (List.replicate (x.n + 1) 0) *
    Assn.list degP_ptr (List.replicate x.n 0) *
    Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
    Assn.list poolP (List.replicate L 0)
  have hH_after_zc : Assn.ZeroCredit H_after :=
    zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
      (zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  set ρ₃ := Function.update ρ₂ 14 0
  have hcall_base' : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H_base)
      (.call 14 baseP [.reg 1, .reg 4, .reg 5, .reg 6, .reg 8])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₃ ∧ ds = ds₀⌝ * H_after)
      0 Fin.elim0 Fin.elim0 (baseCaseColorCost m' + 6) := by
    refine hcall_base.mono_post fun o ρ ds => iSup_le fun v => ?_
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ, hds⟩ => ?_
    dsimp only [baseCaseColorSpec]
    simp only [Assn.iSup_mul]
    refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun cP' => iSup_le fun uP' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
    simp only [List.cons.injEq, and_true] at harg_eq
    rcases harg_eq with ⟨rfl, rfl, _, rfl, rfl⟩
    subst hv_eq
    have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list sP x.sub * (Assn.list cP col' *
          (Assn.list degP_ptr (List.replicate x.n 0) * F_base))) = H_after := by
      dsimp only [H_after, F_base, col']; ac_rfl
    rw [heq]
    exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ (Assn.le_mul_gc _)
  have hev_ret : EvalsToO O.isPriv w ρ₃ H_after (.bin .add (.reg 12) (.reg 13)) (ΔH + μH) :=
    EvalsToO.add (EvalsToO.reg_eq (by dsimp only [ρ₃]; rw [Function.update_of_ne (by decide), hρ_12]))
      (EvalsToO.reg_eq (by dsimp only [ρ₃]; rw [Function.update_of_ne (by decide), hρ_13])) (by omega)
  have hret0 := OTriStages.ret_det (O := O) (w := w) (p := p) (ds₀ := ds₀) hH_after_zc hev_ret
  have hbc := baseCaseRun_coloring_ge (κ := ΔH + μH) x.hloop hsub hnd hcol hΔ2
    (fun hne => by
      have h1 : 1 ≤ μH := one_le_maxMult_of_ne_nil hsub hne
      change ΔH + 1 ≤ ΔH + μH; omega)
  have hret' : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₃ ∧ ds = ds₀⌝ * H_after)
      (.ret (.bin .add (.reg 12) (.reg 13)))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      0 Fin.elim0 Fin.elim0 4 := by
    refine hret0.mono_post fun o _ ds' => Assn.pure_mul_le.mpr fun ⟨ho, hds'⟩ => ?_
    subst ho; rcases hds' with rfl
    dsimp only [multiEulerColorOSpec]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of ctr (Assn.le_iSup_of eP
      (Assn.le_iSup_of sP (Assn.le_iSup_of cP (Assn.le_iSup_of headP
        (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP
          (Assn.le_iSup_of dictH (Assn.le_iSup_of col' le_rfl)))))))))) le_rfl)
    have hpost_pure : args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        (Outcome.returned (ΔH + μH)).value = x.graph.maxDeg + x.graph.maxMult ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        x.graph.IsPartialColoring (x.graph.maxDeg + x.graph.maxMult) (colOfList x.es.length col') ∧
        (x.graph.uncolored (colOfList x.es.length col')).card ≤ ceilDiv x.sub.length x.graph.maxDeg ∧
        (x.graph.maxDeg ≤ 2 → (x.graph.uncolored (colOfList x.es.length col')).card = 0) :=
      ⟨hargs, rfl, hDs, baseCaseRun_agreeOutside x.es x.col (List.replicate x.n 0) x.sub,
        hbc.1.1,
        by change ((subEdgeGraph x.es x.hloop x.sub).uncolored _).card ≤ _; rw [hbc.2]; exact Nat.zero_le _,
        fun _ => hbc.2⟩
    calc H_after ≤ ⌜_⌝ * H_after := Assn.le_pure_mul hpost_pure le_rfl
      _ = ⌜_⌝ * Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
          Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list poolP (List.replicate L 0) := by dsimp only [H_after]; ac_rfl
      _ ≤ _ * Assn.gc := Assn.le_mul_gc _
  have hseq0 := OTriStages.seq_det0_left (fun j => Fin.elim0 j) hcall_base'
    (hret'.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
      Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
    (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
  exact hseq0.mono_bound (fun _ => le_rfl) (fun _ => le_rfl) (by omega)

/-- Steps 2a-2b of `multiEulerColorProg`: `m1 := prepP(...)` and the three index assignments
`m2 := m' - m1`, `sub2 := pool + m1`, `pool2 := pool + m'`. -/
private theorem multiEulerColorProg_prep_step {cfg : ExtendToCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {prepP : ℕ}
    (hprepO : OMeets O w p prepP
      (((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length).toOSpec DS9.DictState))
    {x : EulerColorInput} {ds₀ : DS9.DictState}
    {eP sP cP headP degP_ptr vScrP poolP : ℕ} {ρ₂ : Regs}
    (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w) (hm'_le_m : x.sub.length ≤ x.es.length)
    (hL_ge_part : x.sub.length + eulerScratchSize x.sub.length ≤ x.poolLen cfg)
    (hpool_bound : poolP + x.poolLen cfg ≤ 2 ^ w)
    (hρ_1 : ρ₂ 1 = eP) (hρ_2 : ρ₂ 2 = x.n) (hρ_4 : ρ₂ 4 = sP) (hρ_5 : ρ₂ 5 = x.sub.length)
    (hρ_7 : ρ₂ 7 = headP) (hρ_8 : ρ₂ 8 = degP_ptr) (hρ_10 : ρ₂ 10 = poolP) :
    let m' := x.sub.length
    let m₁ := (m' + 1) / 2
    let m₂ := m' / 2
    let sp := eulerPartitionModel x.es x.sub
    let H_base : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (x.poolLen cfg) 0)
    let H_mid : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP sp.1 *
      Assn.list (poolP + m₁) sp.2 *
      Assn.list (poolP + m') (List.replicate (x.poolLen cfg - m') 0)
    let ρ₃ := Function.update ρ₂ 15 m₁
    let ρ₄ := Function.update ρ₃ 16 m₂
    let ρ₅ := Function.update ρ₄ 17 (poolP + m₁)
    let ρ₆ := Function.update ρ₅ 18 (poolP + m')
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H_base)
      (.call 15 prepP [.reg 1, .reg 4, .reg 5, .reg 2, .reg 7, .reg 8, .reg 10])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₃ ∧ ds = ds₀⌝ * H_mid)
      0 Fin.elim0 Fin.elim0 (eulerPrepPartCost m' + 8) ∧
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₃ ∧ ds = ds₀⌝ * H_mid)
      (.assign 16 (.bin .sub (.reg 5) (.reg 15)))
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₄ ∧ ds = ds₀⌝ * H_mid)
      0 Fin.elim0 Fin.elim0 4 ∧
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₄ ∧ ds = ds₀⌝ * H_mid)
      (.assign 17 (.bin .add (.reg 10) (.reg 15)))
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₅ ∧ ds = ds₀⌝ * H_mid)
      0 Fin.elim0 Fin.elim0 4 ∧
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₅ ∧ ds = ds₀⌝ * H_mid)
      (.assign 18 (.bin .add (.reg 10) (.reg 5)))
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₆ ∧ ds = ds₀⌝ * H_mid)
      0 Fin.elim0 Fin.elim0 4 := by
  intro m' m₁ m₂ sp H_base H_mid ρ₃ ρ₄ ρ₅ ρ₆
  set L := x.poolLen cfg
  have hH_mid_zc : Assn.ZeroCredit H_mid :=
    zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
      (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _)
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
    (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let F_prep : Assn :=
      Assn.list cP x.col * Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0)
    have hF_prep_zc : Assn.ZeroCredit F_prep :=
      zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _)
    have hprep_le : H_base ≤
        (eulerPrepPartSpec w).pre ⟨x.n, x.es, x.sub, L⟩
          [eP, sP, m', x.n, headP, degP_ptr, poolP] * F_prep := by
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
        (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of poolP le_rfl))))) le_rfl)
      have hpure : [eP, sP, m', x.n, headP, degP_ptr, poolP] =
          [eP, sP, x.sub.length, x.n, headP, degP_ptr, poolP] ∧
          IsLoopless x.es ∧ (∀ e ∈ x.sub, e < x.es.length) ∧
          x.sub.length + eulerScratchSize x.sub.length ≤ L ∧
          x.sub.length + 1 < 2 ^ w ∧ 2 < 2 ^ w :=
        ⟨rfl, x.hloop, hsub, hL_ge_part, by omega, by omega⟩
      have heq : H_base =
          (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
            Assn.list headP (List.replicate (x.n + 1) 0) *
            Assn.list degP_ptr (List.replicate x.n 0) *
            Assn.list poolP (List.replicate L 0)) * F_prep := by
        dsimp only [H_base, F_prep]; ac_rfl
      rw [heq]
      refine Assn.mul_le_mul_of_le ?_ le_rfl
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl
    have hev_prep : EvalsArgsO O.isPriv w ρ₂ H_base
        [.reg 1, .reg 4, .reg 5, .reg 2, .reg 7, .reg 8, .reg 10]
        [eP, sP, m', x.n, headP, degP_ptr, poolP] :=
      EvalsArgsO.cons (EvalsToO.reg_eq hρ_1)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_4)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_5)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_2)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_7)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_8)
      (EvalsArgsO.cons (EvalsToO.reg_eq hρ_10) EvalsArgsO.nil))))))
    have hcall_prep := OTriStages.call_det (r := 15) (ds₀ := ds₀) hprepO
      (zeroCredit_prepPartPost' w ⟨x.n, x.es, x.sub, L⟩ [eP, sP, m', x.n, headP, degP_ptr, poolP])
      hF_prep_zc hev_prep hprep_le
    refine hcall_prep.mono_post fun o ρ ds => iSup_le fun v => ?_
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ, hds⟩ => ?_
    dsimp only [eulerPrepPartSpec]
    simp only [Assn.iSup_mul]
    refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun headP' =>
      iSup_le fun degP' => iSup_le fun poolP' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
    simp only [List.cons.injEq, and_true] at harg_eq
    rcases harg_eq with ⟨rfl, rfl, _, _, rfl, rfl, rfl⟩
    subst hv_eq
    have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list sP x.sub * (Assn.list headP (List.replicate (x.n + 1) 0) *
          (Assn.list degP_ptr (List.replicate x.n 0) * (Assn.list poolP sp.1 *
            (Assn.list (poolP + m₁) sp.2 *
              (Assn.list (poolP + m') (List.replicate (L - m') 0) * F_prep)))))) = H_mid := by
      dsimp only [H_mid, F_prep, sp, m₁, m']; ac_rfl
    rw [heq]
    exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ (Assn.le_mul_gc _)
  · refine OTriStages.assign_det hH_mid_zc ?_
    exact (EvalsToO.sub
      (EvalsToO.reg_eq (v := m') (by dsimp only [ρ₃]; rw [Function.update_of_ne (by decide), hρ_5]))
      (EvalsToO.reg_eq (v := m₁) (Function.update_self 15 m₁ ρ₂)) (by omega)).congr_val (by omega)
  · refine OTriStages.assign_det hH_mid_zc ?_
    exact EvalsToO.add
      (EvalsToO.reg_eq (by dsimp only [ρ₄, ρ₃]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hρ_10]))
      (EvalsToO.reg_eq (by dsimp only [ρ₄, ρ₃]; rw [Function.update_of_ne (by decide), Function.update_self]))
      (by unfold eulerScratchSize at hL_ge_part; omega)
  · refine OTriStages.assign_det hH_mid_zc ?_
    exact EvalsToO.add
      (EvalsToO.reg_eq (by
        dsimp only [ρ₅, ρ₄, ρ₃]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hρ_10]))
      (EvalsToO.reg_eq (by
        dsimp only [ρ₅, ρ₄, ρ₃]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hρ_5]))
      (by unfold eulerScratchSize at hL_ge_part; omega)

/-- Step 2c of `multiEulerColorProg`: first recursive call `k1 := self(...)` on `sub₁`. -/
private theorem multiEulerColorProg_rec1_step {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {self : ℕ}
    {x : EulerColorInput} {ds₀ : DS9.DictState}
    {ctr eP sP cP headP degP_ptr vScrP poolP dictH : ℕ}
    {sub₁ sub₂ : List ℕ} {ρ₆ : Regs}
    (hrec : OMeetsStages O w p self ((multiEulerColorOSpec cfg K w).below (fun y _ => y.B) x.B)
      (fun y _ _ => (eulerTreeNodes y.es y.hloop y.sub).length)
      (fun y _ _ => eulerTreeAlpha cfg.C4 (eulerTreeNodes y.es y.hloop y.sub))
      (fun y _ _ => eulerTreeBeta (eulerTreeNodes y.es y.hloop y.sub))
      (fun y _ _ => eulerDetBound eulerDetCnode y.sub.length y.B))
    (hDs : dictCleanInv dictH K ds₀) (hKcap : 16 * x.sub.length + cfg.dictCapConst ≤ K)
    (hnd₁ : sub₁.Nodup) (hsub₁ : ∀ e ∈ sub₁, e < x.es.length) (hcol : x.col.length = x.es.length)
    (hm₁_eq : sub₁.length = (x.sub.length + 1) / 2)
    (hB3 : 3 ≤ x.B) (hΔ₁_B' : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ x.B / 2 + 1)
    (hctr2_ge : 2 ^ eulerExactDepth (x.B / 2 + 1) ≤ ctr >>> 1)
    (hwb : eulerWordBound cfg x.n x.es.length < 2 ^ w)
    (hctr_lt : ctr < 2 ^ w) (hwb_6m : 6 * x.es.length + 20 < 2 ^ w)
    (hL₁_le : eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) ((x.sub.length + 1) / 2)
      (eulerExactDepth (x.B / 2 + 1)) ≤ x.poolLen cfg - x.sub.length)
    (hρ_0 : ρ₆ 0 = ctr) (hρ_1 : ρ₆ 1 = eP) (hρ_2 : ρ₆ 2 = x.n) (hρ_3 : ρ₆ 3 = x.es.length)
    (hρ_6 : ρ₆ 6 = cP) (hρ_7 : ρ₆ 7 = headP) (hρ_8 : ρ₆ 8 = degP_ptr) (hρ_9 : ρ₆ 9 = vScrP)
    (hρ_10 : ρ₆ 10 = poolP) (hρ_11 : ρ₆ 11 = dictH)
    (hρ_15 : ρ₆ 15 = (x.sub.length + 1) / 2) (hρ_18 : ρ₆ 18 = poolP + x.sub.length) :
    let m' := x.sub.length
    let m₁ := (m' + 1) / 2
    let H₁ := subEdgeGraph x.es x.hloop sub₁
    let κ₁ := H₁.maxDeg + H₁.maxMult
    let B' := x.B / 2 + 1
    let L := x.poolLen cfg
    let H_mid : List ℕ → Assn := fun curCol =>
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP curCol *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP sub₁ *
      Assn.list (poolP + m₁) sub₂ *
      Assn.list (poolP + m') (List.replicate (L - m') 0)
    let Post1Prop : List ℕ → DS9.DictState → Prop := fun col₁ ds₁ =>
      dictCleanInv dictH K ds₁ ∧
      AgreeOutsideSub sub₁ x.col col₁ ∧
      H₁.IsPartialColoring κ₁ (colOfList x.es.length col₁) ∧
      (H₁.uncolored (colOfList x.es.length col₁)).card ≤ ceilDiv m₁ H₁.maxDeg ∧
      (H₁.maxDeg ≤ 2 → (H₁.uncolored (colOfList x.es.length col₁)).card = 0)
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₆ ∧ ds = ds₀⌝ * H_mid x.col)
      (.call 19 self [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3,
        .reg 10, .reg 15, .reg 6, .reg 7, .reg 8, .reg 9, .reg 18, .reg 11])
      (fun o ρ ds₁ => ⨆ col₁, ⌜o = .normal ∧ ρ = Function.update ρ₆ 19 κ₁ ∧ Post1Prop col₁ ds₁⌝ * H_mid col₁)
      (eulerTreeNodes x.es x.hloop sub₁).length
      (eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop sub₁))
      (eulerTreeBeta (eulerTreeNodes x.es x.hloop sub₁))
      (eulerDetBound eulerDetCnode m₁ B' + 15) := by
  intro m' m₁ H₁ κ₁ B' L H_mid Post1Prop
  set L₁ := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m₁ (eulerExactDepth B')
  set x₁ : EulerColorInput := ⟨x.n, x.es, x.hloop, sub₁, x.col, B'⟩
  set args₁ : List ℕ :=
    [ctr >>> 1, eP, x.n, x.es.length, poolP, m₁, cP, headP, degP_ptr, vScrP, poolP + m', dictH]
  let F₁ : Assn :=
    Assn.list sP x.sub *
    Assn.list (poolP + m₁) sub₂ *
    Assn.list (poolP + m' + L₁) (List.replicate (L - m' - L₁) 0)
  have hF₁_zc : Assn.ZeroCredit F₁ :=
    zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  have hB'_lt : B' < x.B := by omega
  have hpre₁_le : H_mid x.col ≤ ((multiEulerColorOSpec cfg K w).below (fun y _ => y.B) x.B).pre x₁ args₁ ds₀ * F₁ := by
    simp only [OSpec.below, multiEulerColorOSpec]
    rw [mul_assoc]
    refine Assn.le_pure_mul hB'_lt ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of (ctr >>> 1)
      (Assn.le_iSup_of eP (Assn.le_iSup_of poolP (Assn.le_iSup_of cP (Assn.le_iSup_of headP
        (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP (Assn.le_iSup_of (poolP + m')
          (Assn.le_iSup_of dictH le_rfl))))))))) le_rfl)
    have hpure₁ : args₁ = [ctr >>> 1, eP, x₁.n, x₁.es.length, poolP, x₁.sub.length, cP,
        headP, degP_ptr, vScrP, poolP + m', dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * x₁.sub.length + cfg.dictCapConst ≤ K ∧
        x₁.sub.Nodup ∧ (∀ e ∈ x₁.sub, e < x₁.es.length) ∧
        x₁.col.length = x₁.es.length ∧ x₁.graph.maxDeg ≤ x₁.B ∧
        2 ^ eulerExactDepth x₁.B ≤ ctr >>> 1 ∧ eulerWordBound cfg x₁.n x₁.es.length < 2 ^ w :=
      ⟨by simp [args₁, x₁, hm₁_eq, m₁, m'], hDs, by dsimp [x₁]; omega, hnd₁, hsub₁, hcol, hΔ₁_B', hctr2_ge, hwb⟩
    have hsplit_p1 : Assn.list (poolP + m') (List.replicate (L - m') 0) =
        Assn.list (poolP + m') (List.replicate (x₁.poolLen cfg) 0) *
        Assn.list (poolP + m' + L₁) (List.replicate (L - m' - L₁) 0) := by
      have hlen_eq : x₁.poolLen cfg = L₁ := by simp [EulerColorInput.poolLen, x₁, L₁, hm₁_eq, m₁, m']
      rw [hlen_eq, list_replicate_split_le_eq (poolP + m') hL₁_le]
    have heq : H_mid x.col =
        (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list poolP sub₁ *
          Assn.list cP x.col * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list (poolP + m') (List.replicate (x₁.poolLen cfg) 0)) * F₁ := by
      dsimp only [H_mid, F₁]; rw [hsplit_p1]; ac_rfl
    rw [heq]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    simp only [mul_assoc]
    exact Assn.le_pure_mul hpure₁ le_rfl
  have hev_rec1 : EvalsArgsO O.isPriv w ρ₆
      (((multiEulerColorOSpec cfg K w).below (fun y _ => y.B) x.B).pre x₁ args₁ ds₀ * F₁)
      [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3,
       .reg 10, .reg 15, .reg 6, .reg 7, .reg 8, .reg 9, .reg 18, .reg 11]
      args₁ :=
    EvalsArgsO.cons
      (EvalsToO.bin (op := .shiftRight) (EvalsToO.reg_eq hρ_0) (EvalsToO.const (by omega))
        (by simp only [BinOp.eval]; rw [Nat.shiftRight_eq_div_pow]; omega))
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_1)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_2)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_3)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_10)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_15)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_6)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_7)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_8)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_9)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_18)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_11) EvalsArgsO.nil)))))))))))
  have hcall_rec1 := (OTriStages.call (r := 19) (ds₀ := ds₀) hrec hF₁_zc hev_rec1).mono_pre
    (P' := fun ρ ds => ⌜ρ = ρ₆ ∧ ds = ds₀⌝ * H_mid x.col) fun ρ ds =>
      Assn.mul_le_mul_of_le le_rfl hpre₁_le
  refine (hcall_rec1.mono_post fun o ρ ds₁ => iSup_le fun v => ?_).mono_bound
    (fun _ => le_rfl) (fun _ => le_rfl) (by simp only [argsSize, Expr.size, x₁, hm₁_eq, m₁, m']; omega)
  refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
  simp only [OSpec.below, multiEulerColorOSpec, Assn.iSup_mul]
  refine iSup_le fun _ => iSup_le fun eP' => iSup_le fun sP' => iSup_le fun cP' =>
    iSup_le fun headP' => iSup_le fun degP' => iSup_le fun vScrP' =>
    iSup_le fun poolP' => iSup_le fun dictH' => iSup_le fun col₁ => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq, hDs₁, hag₁, hcol₁, hunc₁, hunc₁_base⟩ => ?_
  simp only [args₁, List.cons.injEq, and_true] at harg_eq
  rcases harg_eq with ⟨_, rfl, _, _, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hv_eq' : v = κ₁ := hv_eq
  subst hv_eq'
  refine le_trans ?_ (Assn.le_iSup_of col₁ le_rfl)
  have hrecomb_p1 : Assn.list (poolP + m') (List.replicate (x₁.poolLen cfg) 0) *
      Assn.list (poolP + m' + L₁) (List.replicate (L - m' - L₁) 0) =
      Assn.list (poolP + m') (List.replicate (L - m') 0) := by
    have hlen_eq : x₁.poolLen cfg = L₁ := by simp [EulerColorInput.poolLen, x₁, L₁, hm₁_eq, m₁, m']
    rw [hlen_eq, ← list_replicate_split_le_eq (poolP + m') hL₁_le]
  have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
      (Assn.list poolP sub₁ * (Assn.list cP col₁ *
        (Assn.list headP (List.replicate (x.n + 1) 0) *
          (Assn.list degP_ptr (List.replicate x.n 0) *
            (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
              (Assn.list (poolP + m') (List.replicate (x₁.poolLen cfg) 0) * F₁)))))) =
      H_mid col₁ := by
    dsimp only [H_mid, F₁]
    calc _ = Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
        Assn.list cP col₁ * Assn.list headP (List.replicate (x.n + 1) 0) *
        Assn.list degP_ptr (List.replicate x.n 0) *
        Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
        Assn.list poolP sub₁ * Assn.list (poolP + m₁) sub₂ *
        (Assn.list (poolP + m') (List.replicate (x₁.poolLen cfg) 0) *
          Assn.list (poolP + m' + L₁) (List.replicate (L - m' - L₁) 0)) := by ac_rfl
      _ = _ := by rw [hrecomb_p1]
  rw [heq]
  have hp1 : Post1Prop col₁ ds₁ := ⟨hDs₁, hag₁, hcol₁, by rwa [hm₁_eq] at hunc₁, hunc₁_base⟩
  exact Assn.le_pure_mul ⟨ho, hρ, hp1⟩ (Assn.le_mul_gc _)

/-- Steps 2d-2h of `multiEulerColorProg`: second recursive call `k2 := self(...)` on `sub₂`
followed by `postP`, `lam0`, `multiExtP`, and `return dH + muH`. -/
private theorem multiEulerColorProg_rec2_tail {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {postP multiExtP self : ℕ}
    (hpostO : OMeets O w p postP
      (((eulerPostCombSpec w).withCost fun x _ =>
        eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
          (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)).toOSpec DS9.DictState))
    (hextS : OMeetsStages O w p multiExtP (multiExtendToOSpec cfg K w)
      (fun _ _ _ => 1) (fun x _ _ _ => eulerAlpha cfg.C4 x.sub.length)
      (fun x _ _ _ => eulerBeta x.sub.length x.graph.maxDeg) (fun _ _ _ => 0))
    {x : EulerColorInput} {args : List ℕ} {ds₀ ds₁ : DS9.DictState}
    {ctr eP sP cP headP degP_ptr vScrP poolP dictH : ℕ}
    {sub₁ sub₂ col₁ : List ℕ} {ρ₇ : Regs}
    (hrec : OMeetsStages O w p self ((multiEulerColorOSpec cfg K w).below (fun y _ => y.B) x.B)
      (fun y _ _ => (eulerTreeNodes y.es y.hloop y.sub).length)
      (fun y _ _ => eulerTreeAlpha cfg.C4 (eulerTreeNodes y.es y.hloop y.sub))
      (fun y _ _ => eulerTreeBeta (eulerTreeNodes y.es y.hloop y.sub))
      (fun y _ _ => eulerDetBound eulerDetCnode y.sub.length y.B))
    (hargs : args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hDs₁ : dictCleanInv dictH K ds₁) (hKcap : 16 * x.sub.length + cfg.dictCapConst ≤ K)
    (hnd : x.sub.Nodup) (hnd₂ : sub₂.Nodup)
    (hsub : ∀ e ∈ x.sub, e < x.es.length) (hsub₂ : ∀ e ∈ sub₂, e < x.es.length)
    (hperm : (sub₁ ++ sub₂).Perm x.sub)
    (hm₁_eq : sub₁.length = (x.sub.length + 1) / 2)
    (hm₂_eq : sub₂.length = x.sub.length / 2)
    (hΔ3 : 3 ≤ x.graph.maxDeg) (hB3 : 3 ≤ x.B)
    (hΔ_le_m' : x.graph.maxDeg ≤ x.sub.length) (hμ_le_Δ : x.graph.maxMult ≤ x.graph.maxDeg)
    (hΔ₁_H : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ x.graph.maxDeg / 2 + 1)
    (hΔ₂_H : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ x.graph.maxDeg / 2 + 1)
    (hΔ_sum : x.graph.maxDeg ≤ (subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₂).maxDeg)
    (hμ₁_H : (subEdgeGraph x.es x.hloop sub₁).maxMult ≤ (x.graph.maxMult + 1) / 2)
    (hμ₂_H : (subEdgeGraph x.es x.hloop sub₂).maxMult ≤ (x.graph.maxMult + 1) / 2)
    (hμ_sum : x.graph.maxMult ≤ (subEdgeGraph x.es x.hloop sub₁).maxMult + (subEdgeGraph x.es x.hloop sub₂).maxMult)
    (hΔ₂_B' : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ x.B / 2 + 1)
    (hctr2_ge : 2 ^ eulerExactDepth (x.B / 2 + 1) ≤ ctr >>> 1)
    (hwb : eulerWordBound cfg x.n x.es.length < 2 ^ w)
    (hwb_cfg : cfg.wordBound x.n x.es.length < 2 ^ w)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w) (hctr_lt : ctr < 2 ^ w)
    (hm'_le_m : x.sub.length ≤ x.es.length)
    (hcol₁_len : col₁.length = x.es.length)
    (hag₁ : AgreeOutsideSub sub₁ x.col col₁)
    (hcol₁ : (subEdgeGraph x.es x.hloop sub₁).IsPartialColoring
      ((subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₁).maxMult)
      (colOfList x.es.length col₁))
    (hunc₁ : ((subEdgeGraph x.es x.hloop sub₁).uncolored (colOfList x.es.length col₁)).card ≤
      ceilDiv ((x.sub.length + 1) / 2) (subEdgeGraph x.es x.hloop sub₁).maxDeg)
    (hunc₁_base : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ 2 →
      ((subEdgeGraph x.es x.hloop sub₁).uncolored (colOfList x.es.length col₁)).card = 0)
    (hL₂_le : eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) (x.sub.length / 2)
      (eulerExactDepth (x.B / 2 + 1)) ≤ x.poolLen cfg - x.sub.length)
    (hL_ext : cfg.edgeScratchSize x.sub.length ≤ x.poolLen cfg)
    (hL_comb : ∀ K, K ≤ 2 * x.sub.length + 3 → x.sub.length + 2 * (K + 1) ≤ x.poolLen cfg)
    (hρ_0 : ρ₇ 0 = ctr) (hρ_1 : ρ₇ 1 = eP) (hρ_2 : ρ₇ 2 = x.n) (hρ_3 : ρ₇ 3 = x.es.length)
    (hρ_4 : ρ₇ 4 = sP) (hρ_5 : ρ₇ 5 = x.sub.length) (hρ_6 : ρ₇ 6 = cP) (hρ_7 : ρ₇ 7 = headP)
    (hρ_8 : ρ₇ 8 = degP_ptr) (hρ_9 : ρ₇ 9 = vScrP) (hρ_10 : ρ₇ 10 = poolP) (hρ_11 : ρ₇ 11 = dictH)
    (hρ_12 : ρ₇ 12 = x.graph.maxDeg) (hρ_13 : ρ₇ 13 = x.graph.maxMult)
    (hρ_16 : ρ₇ 16 = x.sub.length / 2) (hρ_17 : ρ₇ 17 = poolP + (x.sub.length + 1) / 2)
    (hρ_18 : ρ₇ 18 = poolP + x.sub.length)
    (hρ_19 : ρ₇ 19 = (subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₁).maxMult) :
    let m' := x.sub.length
    let m₁ := (m' + 1) / 2
    let m₂ := m' / 2
    let ΔH := x.graph.maxDeg
    let μH := x.graph.maxMult
    let B' := x.B / 2 + 1
    let κ₁ := (subEdgeGraph x.es x.hloop sub₁).maxDeg + (subEdgeGraph x.es x.hloop sub₁).maxMult
    let κ₂ := (subEdgeGraph x.es x.hloop sub₂).maxDeg + (subEdgeGraph x.es x.hloop sub₂).maxMult
    let L := x.poolLen cfg
    let H_mid : List ℕ → Assn := fun curCol =>
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP curCol *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP sub₁ *
      Assn.list (poolP + m₁) sub₂ *
      Assn.list (poolP + m') (List.replicate (L - m') 0)
    OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₇ ∧ ds = ds₁⌝ * H_mid col₁)
      (.seq (.call 20 self [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3,
        .reg 17, .reg 16, .reg 6, .reg 7, .reg 8, .reg 9, .reg 18, .reg 11])
      (.seq (.call 21 postP [.reg 4, .reg 5, .reg 17, .reg 16, .reg 19, .reg 20,
        .bin .add (.reg 12) (.reg 13), .reg 6, .reg 10])
      (.seq (.assign 22 (.bin .div (.bin .sub (.bin .add (.reg 5) (.reg 12)) (.const 1)) (.reg 12)))
      (.seq (.cond (.bin .lt (.reg 22) (.reg 21))
        (.call 23 multiExtP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
          .reg 22, .reg 6, .reg 9, .reg 10, .reg 11])
        .nop)
      (.ret (.bin .add (.reg 12) (.reg 13)))))))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      ((eulerTreeNodes x.es x.hloop sub₂).length + 1)
      (Fin.append (eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop sub₂))
        (fun _ => eulerAlpha cfg.C4 m'))
      (Fin.append (eulerTreeBeta (eulerTreeNodes x.es x.hloop sub₂))
        (fun _ => eulerBeta m' ΔH))
      (eulerDetBound eulerDetCnode m₂ B' + 15 +
        (eulerPostCombCost m' m₂ (κ₁ + κ₂) (κ₁ + κ₂ - (ΔH + μH)) + 86)) := by
  intro m' m₁ m₂ ΔH μH B' κ₁ κ₂ L H_mid
  set H₂ := subEdgeGraph x.es x.hloop sub₂
  set L₂ := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m₂ (eulerExactDepth B')
  set x₂ : EulerColorInput := ⟨x.n, x.es, x.hloop, sub₂, col₁, B'⟩
  set args₂ : List ℕ :=
    [ctr >>> 1, eP, x.n, x.es.length, poolP + m₁, m₂, cP, headP, degP_ptr, vScrP, poolP + m', dictH]
  let F₂ : Assn :=
    Assn.list sP x.sub *
    Assn.list poolP sub₁ *
    Assn.list (poolP + m' + L₂) (List.replicate (L - m' - L₂) 0)
  have hF₂_zc : Assn.ZeroCredit F₂ :=
    zeroCredit_mul (zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  have hB'_lt : B' < x.B := by omega
  have hpre₂_le : H_mid col₁ ≤
      ((multiEulerColorOSpec cfg K w).below (fun y _ => y.B) x.B).pre x₂ args₂ ds₁ * F₂ := by
    simp only [OSpec.below, multiEulerColorOSpec]
    rw [mul_assoc]
    refine Assn.le_pure_mul hB'_lt ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of (ctr >>> 1)
      (Assn.le_iSup_of eP (Assn.le_iSup_of (poolP + m₁) (Assn.le_iSup_of cP
        (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP
          (Assn.le_iSup_of (poolP + m') (Assn.le_iSup_of dictH le_rfl))))))))) le_rfl)
    have hpure₂ : args₂ = [ctr >>> 1, eP, x₂.n, x₂.es.length, poolP + m₁, x₂.sub.length, cP,
        headP, degP_ptr, vScrP, poolP + m', dictH] ∧
        dictCleanInv dictH K ds₁ ∧ 16 * x₂.sub.length + cfg.dictCapConst ≤ K ∧
        x₂.sub.Nodup ∧ (∀ e ∈ x₂.sub, e < x₂.es.length) ∧
        x₂.col.length = x₂.es.length ∧ x₂.graph.maxDeg ≤ x₂.B ∧
        2 ^ eulerExactDepth x₂.B ≤ ctr >>> 1 ∧ eulerWordBound cfg x₂.n x₂.es.length < 2 ^ w :=
      ⟨by simp [args₂, x₂, hm₂_eq, m₂, m'], hDs₁, by dsimp [x₂]; omega, hnd₂, hsub₂, hcol₁_len, hΔ₂_B', hctr2_ge, hwb⟩
    have hsplit_p2 : Assn.list (poolP + m') (List.replicate (L - m') 0) =
        Assn.list (poolP + m') (List.replicate (x₂.poolLen cfg) 0) *
        Assn.list (poolP + m' + L₂) (List.replicate (L - m' - L₂) 0) := by
      have hlen_eq : x₂.poolLen cfg = L₂ := by simp [EulerColorInput.poolLen, x₂, L₂, hm₂_eq, m₂, m']
      rw [hlen_eq, list_replicate_split_le_eq (poolP + m') hL₂_le]
    have heq : H_mid col₁ =
        (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list (poolP + m₁) sub₂ *
          Assn.list cP col₁ * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list (poolP + m') (List.replicate (x₂.poolLen cfg) 0)) * F₂ := by
      dsimp only [H_mid, F₂]; rw [hsplit_p2]; ac_rfl
    rw [heq]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    simp only [mul_assoc]
    exact Assn.le_pure_mul hpure₂ le_rfl
  have hev_rec2 : EvalsArgsO O.isPriv w ρ₇
      (((multiEulerColorOSpec cfg K w).below (fun y _ => y.B) x.B).pre x₂ args₂ ds₁ * F₂)
      [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3,
       .reg 17, .reg 16, .reg 6, .reg 7, .reg 8, .reg 9, .reg 18, .reg 11]
      args₂ :=
    EvalsArgsO.cons
      (EvalsToO.bin (op := .shiftRight) (EvalsToO.reg_eq hρ_0) (EvalsToO.const (by omega))
        (by simp only [BinOp.eval]; rw [Nat.shiftRight_eq_div_pow]; omega))
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_1)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_2)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_3)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_17)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_16)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_6)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_7)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_8)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_9)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_18)
    (EvalsArgsO.cons (EvalsToO.reg_eq hρ_11) EvalsArgsO.nil)))))))))))
  have hcall_rec2 := (OTriStages.call (r := 20) (ds₀ := ds₁) hrec hF₂_zc hev_rec2).mono_pre
    (P' := fun ρ ds => ⌜ρ = ρ₇ ∧ ds = ds₁⌝ * H_mid col₁) fun ρ ds =>
      Assn.mul_le_mul_of_le le_rfl hpre₂_le
  set ρ₈ := Function.update ρ₇ 20 κ₂
  let Post2Prop : List ℕ → DS9.DictState → Prop := fun col₂ ds₂ =>
    dictCleanInv dictH K ds₂ ∧
    AgreeOutsideSub sub₂ col₁ col₂ ∧
    H₂.IsPartialColoring κ₂ (colOfList x.es.length col₂) ∧
    (H₂.uncolored (colOfList x.es.length col₂)).card ≤ ceilDiv m₂ H₂.maxDeg ∧
    (H₂.maxDeg ≤ 2 → (H₂.uncolored (colOfList x.es.length col₂)).card = 0)
  have hcall_rec2' : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₇ ∧ ds = ds₁⌝ * H_mid col₁)
      (.call 20 self [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3,
        .reg 17, .reg 16, .reg 6, .reg 7, .reg 8, .reg 9, .reg 18, .reg 11])
      (fun o ρ ds₂ => ⨆ col₂, ⌜o = .normal ∧ ρ = ρ₈ ∧ Post2Prop col₂ ds₂⌝ * H_mid col₂)
      (eulerTreeNodes x.es x.hloop sub₂).length
      (eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop sub₂))
      (eulerTreeBeta (eulerTreeNodes x.es x.hloop sub₂))
      (eulerDetBound eulerDetCnode m₂ B' + 15) := by
    refine (hcall_rec2.mono_post fun o ρ ds₂ => iSup_le fun v => ?_).mono_bound
      (fun _ => le_rfl) (fun _ => le_rfl) (by simp only [argsSize, Expr.size, x₂, hm₂_eq, m₂, m']; omega)
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
    simp only [OSpec.below, multiEulerColorOSpec, Assn.iSup_mul]
    refine iSup_le fun _ => iSup_le fun eP' => iSup_le fun sP' => iSup_le fun cP' =>
      iSup_le fun headP' => iSup_le fun degP' => iSup_le fun vScrP' =>
      iSup_le fun poolP' => iSup_le fun dictH' => iSup_le fun col₂ => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq, hDs₂, hag₂, hcol₂, hunc₂, hunc₂_base⟩ => ?_
    simp only [args₂, List.cons.injEq, and_true] at harg_eq
    rcases harg_eq with ⟨_, rfl, _, _, hsP'_eq, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hsP'_eq
    have hv_eq' : v = κ₂ := hv_eq
    subst hv_eq'
    refine le_trans ?_ (Assn.le_iSup_of col₂ le_rfl)
    have hrecomb_p2 : Assn.list (poolP + m') (List.replicate (x₂.poolLen cfg) 0) *
        Assn.list (poolP + m' + L₂) (List.replicate (L - m' - L₂) 0) =
        Assn.list (poolP + m') (List.replicate (L - m') 0) := by
      have hlen_eq : x₂.poolLen cfg = L₂ := by simp [EulerColorInput.poolLen, x₂, L₂, hm₂_eq, m₂, m']
      rw [hlen_eq, ← list_replicate_split_le_eq (poolP + m') hL₂_le]
    have heq : Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list (poolP + m₁) sub₂ * (Assn.list cP col₂ *
          (Assn.list headP (List.replicate (x.n + 1) 0) *
            (Assn.list degP_ptr (List.replicate x.n 0) *
              (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                (Assn.list (poolP + m') (List.replicate (x₂.poolLen cfg) 0) * F₂)))))) =
        H_mid col₂ := by
      dsimp only [H_mid, F₂]
      calc _ = Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
          Assn.list cP col₂ * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list poolP sub₁ * Assn.list (poolP + m₁) sub₂ *
          (Assn.list (poolP + m') (List.replicate (x₂.poolLen cfg) 0) *
            Assn.list (poolP + m' + L₂) (List.replicate (L - m' - L₂) 0)) := by ac_rfl
        _ = _ := by rw [hrecomb_p2]
    rw [heq]
    have hp2 : Post2Prop col₂ ds₂ := ⟨hDs₂, hag₂, hcol₂, by rwa [hm₂_eq] at hunc₂, hunc₂_base⟩
    exact Assn.le_pure_mul ⟨ho, hρ, hp2⟩ (Assn.le_mul_gc _)
  have hρ₈_reg : ∀ k, k ≠ 20 → ρ₈ k = ρ₇ k := fun _ hk => Function.update_of_ne hk _ _
  have hα_cur_pos : 0 < eulerAlpha cfg.C4 m' := by
    unfold eulerAlpha
    exact mul_pos (Nat.cast_pos.mpr (by have := cfg.hC4; omega)) (Nat.cast_pos.mpr (by omega))
  have h2d_tail : OTriStages O w p
      (fun ρ ds₂ => ⨆ col₂, ⌜ρ = ρ₈ ∧ Post2Prop col₂ ds₂⌝ * H_mid col₂)
      (.seq (.call 21 postP [.reg 4, .reg 5, .reg 17, .reg 16, .reg 19, .reg 20,
        .bin .add (.reg 12) (.reg 13), .reg 6, .reg 10])
      (.seq (.assign 22 (.bin .div (.bin .sub (.bin .add (.reg 5) (.reg 12)) (.const 1)) (.reg 12)))
      (.seq (.cond (.bin .lt (.reg 22) (.reg 21))
        (.call 23 multiExtP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
          .reg 22, .reg 6, .reg 9, .reg 10, .reg 11])
        .nop)
      (.ret (.bin .add (.reg 12) (.reg 13))))))
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      1 (fun _ => eulerAlpha cfg.C4 m') (fun _ => eulerBeta m' ΔH)
      (eulerPostCombCost m' m₂ (κ₁ + κ₂) (κ₁ + κ₂ - (ΔH + μH)) + 85) := by
    refine OTriStages.exists_pre fun col₂ => OTriStages.of_oracle fun ds₂ => ?_
    refine (OTriStages.pure_pre (φ := Post2Prop col₂ ds₂)
        (P := fun ρ ds => ⌜ρ = ρ₈ ∧ ds = ds₂⌝ * H_mid col₂)
        fun ⟨hDs₂, hag₂, hcol₂, hunc₂, hunc₂_base⟩ => ?_).mono_pre fun ρ ds => by
      rw [← mul_assoc, ← Assn.pure_and]
      refine Assn.pure_mul_le.mpr fun ⟨h1, h2, h3⟩ => ?_
      rw [h1] at h3
      exact Assn.le_pure_mul h3 (Assn.le_pure_mul ⟨h2, h1⟩ le_rfl)
    exact multiEulerColorProg_post_lam0_ext_ret hpostO hextS hargs hDs₂ hKcap hnd hnd₂ hsub hsub₂ hperm
      hm₁_eq hm₂_eq hΔ3 hΔ_le_m' hμ_le_Δ hΔ₁_H hΔ₂_H hΔ_sum hμ₁_H hμ₂_H hμ_sum
      hwb_cfg hwb_6m hm'_le_m hcol₁_len hag₁ hcol₁ hunc₁ hunc₁_base hag₂ hcol₂ hunc₂ hunc₂_base
      hL_ext hL_comb
      (by rw [hρ₈_reg 1 (by decide), hρ_1]) (by rw [hρ₈_reg 2 (by decide), hρ_2])
      (by rw [hρ₈_reg 3 (by decide), hρ_3]) (by rw [hρ₈_reg 4 (by decide), hρ_4])
      (by rw [hρ₈_reg 5 (by decide), hρ_5]) (by rw [hρ₈_reg 6 (by decide), hρ_6])
      (by rw [hρ₈_reg 9 (by decide), hρ_9]) (by rw [hρ₈_reg 10 (by decide), hρ_10])
      (by rw [hρ₈_reg 11 (by decide), hρ_11]) (by rw [hρ₈_reg 12 (by decide), hρ_12])
      (by rw [hρ₈_reg 13 (by decide), hρ_13]) (by rw [hρ₈_reg 16 (by decide), hρ_16])
      (by rw [hρ₈_reg 17 (by decide), hρ_17]) (by rw [hρ₈_reg 19 (by decide), hρ_19])
      (Function.update_self 20 κ₂ ρ₇)
  have hseq_rec2 := OTriStages.seq (fun _ => hα_cur_pos) hcall_rec2'
    (h2d_tail.mono_pre fun ρ ds => iSup_le fun col₂ =>
      Assn.pure_mul_le.mpr fun ⟨_, hρ, hp2⟩ =>
        le_trans (Assn.le_pure_mul ⟨hρ, hp2⟩ le_rfl) (Assn.le_iSup_of col₂ le_rfl))
    (fun v ρ ds => iSup_le fun col₂ => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
  exact hseq_rec2.mono_bound (fun _ => le_rfl) (fun _ => le_rfl) (by omega)

/-! ### Main `OMeetsStages` theorem for `multiEulerColorProg` via `omeetsStages_of_rec` -/

/-- **Recursive `OMeetsStages` correctness and Proposition-10.3 stage decomposition of
`multiEulerColorProg`** (Appendix A, Lemma A.10) under an arbitrary oracle `O : Oracle DS9.DictState`,
taking deterministic callees in `MeetsPriv` form (with `NoOracle`) and `multiExtP` satisfying
`MultiExtendToMeetsTail`. -/
theorem multiEulerColorProg_omeetsStages {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {degP multP baseP prepP postP multiExtP self : ℕ}
    (hOself : O.call self = none)
    (hproc : p.procs[self]? = some (multiEulerColorProg degP multP baseP prepP postP multiExtP self))
    (hdeg : MeetsPriv w p degP ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length))
    (hdeg_no : p.NoOracle O degP)
    (hmult : MeetsPriv w p multP ((subMaxMultSpec w).withCost fun x _ => subMaxMultCost x.2.2.length))
    (hmult_no : p.NoOracle O multP)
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
    (hext : MultiExtendToMeetsTail cfg K O w p multiExtP) :
    OMeetsStages O w p self (multiEulerColorOSpec cfg K w)
      (fun x _ _ => (eulerTreeNodes x.es x.hloop x.sub).length)
      (fun x _ _ => eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop x.sub))
      (fun x _ _ => eulerTreeBeta (eulerTreeNodes x.es x.hloop x.sub))
      (fun x _ _ => eulerDetBound eulerDetCnode x.sub.length x.B) := by
  have hdegO := hdeg.toOracle hdeg_no
  have hmultO := hmult.toOracle hmult_no
  have hbaseO := hbase.toOracle hbase_no
  have hprepO := hprep.toOracle hprep_no
  have hpostO := hpost.toOracle hpost_no
  have hextS := multiExtendToMeetsTail_to_stages hext
  refine omeetsStages_of_rec (fun x _ => x.B) hOself hproc fun Bval hrec x args ds₀ hBval => ?_
  subst hBval
  dsimp only [multiEulerColorOSpec]
  refine (OTriStages.exists_pre fun ctr => OTriStages.exists_pre fun eP =>
    OTriStages.exists_pre fun sP => OTriStages.exists_pre fun cP =>
    OTriStages.exists_pre fun headP => OTriStages.exists_pre fun degP_ptr =>
    OTriStages.exists_pre fun vScrP => OTriStages.exists_pre fun poolP =>
    OTriStages.exists_pre fun dictH => ?_).mono_pre fun ρ ds => by
      simp only [Assn.mul_iSup]; exact le_rfl
  refine (OTriStages.pure_pre
      (φ := args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧ (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧ x.graph.maxDeg ≤ x.B ∧
        2 ^ eulerExactDepth x.B ≤ ctr ∧ eulerWordBound cfg x.n x.es.length < 2 ^ w)
      (P := fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP x.sub *
         Assn.list cP x.col *
         Assn.list headP (List.replicate (x.n + 1) 0) *
         Assn.list degP_ptr (List.replicate x.n 0) *
         Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
         Assn.list poolP (List.replicate (x.poolLen cfg) 0)))
      fun ⟨hargs, hDs, hKcap, hnd, hsub, hcol, hΔB, hctr_ge, hwb⟩ => ?_).mono_pre
    fun ρ ds => by
      have heq : ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
          (⌜args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
              dictCleanInv dictH K ds₀ ∧ 16 * x.sub.length + cfg.dictCapConst ≤ K ∧
              x.sub.Nodup ∧ (∀ e ∈ x.sub, e < x.es.length) ∧
              x.col.length = x.es.length ∧ x.graph.maxDeg ≤ x.B ∧
              2 ^ eulerExactDepth x.B ≤ ctr ∧ eulerWordBound cfg x.n x.es.length < 2 ^ w⌝ *
            Assn.list eP (edgeCells (toNatEdges x.es)) *
            Assn.list sP x.sub *
            Assn.list cP x.col *
            Assn.list headP (List.replicate (x.n + 1) 0) *
            Assn.list degP_ptr (List.replicate x.n 0) *
            Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
            Assn.list poolP (List.replicate (x.poolLen cfg) 0)) =
          ⌜args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
              dictCleanInv dictH K ds₀ ∧ 16 * x.sub.length + cfg.dictCapConst ≤ K ∧
              x.sub.Nodup ∧ (∀ e ∈ x.sub, e < x.es.length) ∧
              x.col.length = x.es.length ∧ x.graph.maxDeg ≤ x.B ∧
              2 ^ eulerExactDepth x.B ≤ ctr ∧ eulerWordBound cfg x.n x.es.length < 2 ^ w⌝ *
          (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
            (Assn.list eP (edgeCells (toNatEdges x.es)) *
             Assn.list sP x.sub *
             Assn.list cP x.col *
             Assn.list headP (List.replicate (x.n + 1) 0) *
             Assn.list degP_ptr (List.replicate x.n 0) *
             Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
             Assn.list poolP (List.replicate (x.poolLen cfg) 0))) := by ac_rfl
      rw [heq]
  set H := x.graph
  set m' := x.sub.length
  set ΔH := H.maxDeg
  set μH := H.maxMult
  set depth := eulerExactDepth x.B
  set L := x.poolLen cfg
  have hm'_le_m : m' ≤ x.es.length := sub_length_le_es_length' x.hloop hnd hsub
  have hΔ_le_m' : ΔH ≤ m' := maxDeg_le_sub_length' hnd hsub
  have hμ_le_Δ : μH ≤ ΔH := maxMult_le_maxDeg'
  have hwb_cfg : cfg.wordBound x.n x.es.length < 2 ^ w :=
    lt_of_le_of_lt (le_max_left _ _) hwb
  have hwb_6m : 6 * x.es.length + 20 < 2 ^ w :=
    lt_of_le_of_lt (le_max_right _ _) hwb
  have hctr_pos : 1 ≤ ctr := le_trans (Nat.one_le_two_pow) hctr_ge
  have hctr_nz : ctr ≠ 0 := by omega
  set H_base : Assn :=
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list sP x.sub *
    Assn.list cP x.col *
    Assn.list headP (List.replicate (x.n + 1) 0) *
    Assn.list degP_ptr (List.replicate x.n 0) *
    Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
    Assn.list poolP (List.replicate L 0)
  have hL_pos : 0 < L := by
    change 0 < eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m' depth
    have := eulerPoolC0_ge_20 cfg; unfold eulerPoolSize; omega
  refine OTriStages.of_regs fun ρ₀ hρ₀_lt => ?_
  refine (OTriStages.pure_pre (φ := ρ₀ = argRegs args)
      (P := fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * H_base)
      fun hρ₀_eq => ?_).mono_pre fun ρ ds => by
    rw [← mul_assoc, ← Assn.pure_and]
    refine Assn.pure_mul_le.mpr fun ⟨h1, h2, h3⟩ => ?_
    exact Assn.le_pure_mul (h1.symm.trans h2) (Assn.le_pure_mul ⟨h2, h3⟩ le_rfl)
  have hctr_lt : ctr < 2 ^ w := by
    have := hρ₀_lt 0; rw [hρ₀_eq, hargs] at this; simpa [argRegs] using this
  have hpool_wf : ∀ ρ ds, WordFact w (⌜ρ = argRegs args ∧ ds = ds₀⌝ * H_base)
      (poolP + L ≤ 2 ^ w) := fun ρ ds => by
    have hwf : WordFact w (Assn.list poolP (List.replicate L 0)) (poolP + L ≤ 2 ^ w) := by
      have h1 := WordFact.list (w := w) poolP (List.replicate L 0)
      intro h c Hh hok mem hin hmem
      have := h1 h c Hh hok mem hin hmem
      have hne : List.replicate L 0 ≠ [] := by simp [Nat.ne_of_gt hL_pos]
      simpa using this.1 hne
    refine (hwf.mul_right ⊤).of_le ?_
    calc ⌜ρ = argRegs args ∧ ds = ds₀⌝ * H_base
        = Assn.list poolP (List.replicate L 0) *
            (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
              (Assn.list eP (edgeCells (toNatEdges x.es)) *
               Assn.list sP x.sub *
               Assn.list cP x.col *
               Assn.list headP (List.replicate (x.n + 1) 0) *
               Assn.list degP_ptr (List.replicate x.n 0) *
               Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0))) := by
            dsimp only [H_base]; ac_rfl
      _ ≤ Assn.list poolP (List.replicate L 0) * ⊤ := Assn.mul_le_mul_of_le le_rfl le_top
  refine OTriStages.of_wordFact hpool_wf fun hpool_bound => ?_
  dsimp only [multiEulerColorProg]
  set ρ_init := argRegs args
  have hρ_init_eq : ρ_init = argRegs [ctr, eP, x.n, x.es.length, sP, m', cP, headP, degP_ptr, vScrP, poolP, dictH] := by
    dsimp only [ρ_init]; rw [hargs]
  have hreg : ∀ i (hi : i < 12), ρ_init i =
      [ctr, eP, x.n, x.es.length, sP, m', cP, headP, degP_ptr, vScrP, poolP, dictH][i] := fun i hi => by
    rw [hρ_init_eq]; exact List.getD_eq_getElem _ _ hi
  have hev_ctr : ∀ ρ ds, EvalsToO O.isPriv w ρ (⌜ρ = ρ_init ∧ ds = ds₀⌝ * H_base) (.reg 0) ctr := by
    intro ρ ds
    refine evalsToO_pure_mul' fun h => ?_
    exact EvalsToO.reg_eq (by rw [h.1, hreg 0 (by omega)]; rfl)
  suffices hrest : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ_init ∧ ds = ds₀⌝ * H_base)
      _
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      (eulerTreeNodes x.es x.hloop x.sub).length
      (eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop x.sub))
      (eulerTreeBeta (eulerTreeNodes x.es x.hloop x.sub))
      (eulerDetBound eulerDetCnode m' x.B - 2) by
    refine (OTriStages.cond hev_ctr (fun _ => hrest) (fun hc0 => absurd hc0 hctr_nz)).mono_bound
      (fun _ => le_rfl) (fun _ => le_rfl) ?_
    have hD_ge : 2 ≤ eulerDetBound eulerDetCnode m' x.B := by
      have := eulerDetBound_base eulerDetCnode m' x.B
      unfold eulerDetCnode at this ⊢; omega
    simp only [Expr.size]; omega
  -- Steps 1a-1b via `multiEulerColorProg_deg_mult_step`.
  have hL_ge_2m' : 2 * m' ≤ L := by
    have := eulerPoolSize_ge_part cfg m' depth; unfold eulerScratchSize at this
    change 2 * m' ≤ eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m' depth; omega
  obtain ⟨hcall_deg', hcall_mult'⟩ := multiEulerColorProg_deg_mult_step (cfg := cfg) (ds₀ := ds₀)
    (cP := cP) (vScrP := vScrP) hdegO hmultO hnd hsub hwb_6m hm'_le_m hL_ge_2m'
    (hreg 1 (by omega)) (hreg 4 (by omega)) (hreg 5 (by omega))
    (hreg 7 (by omega)) (hreg 8 (by omega)) (hreg 10 (by omega))
  set ρ₁ := Function.update ρ_init 12 ΔH
  set ρ₂ := Function.update ρ₁ 13 μH
  have hρ₂_reg : ∀ k, k ≠ 12 → k ≠ 13 → ρ₂ k = ρ_init k := fun _ hk12 hk13 => by
    dsimp only [ρ₂, ρ₁]; rw [Function.update_of_ne hk13, Function.update_of_ne hk12]
  have hΔH_eq : multiMaxDegree (subgraphEdges x.es x.sub) = ΔH :=
    (subEdgeGraph_maxDeg (hloop := x.hloop) hnd hsub).symm
  have hα_pos : ∀ i : Fin (eulerTreeNodes x.es x.hloop x.sub).length,
      0 < eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop x.sub) i := fun i => by
    have hmem : (eulerTreeNodes x.es x.hloop x.sub)[i.val] ∈ eulerTreeNodes x.es x.hloop x.sub :=
      List.getElem_mem i.isLt
    have hsp := (eulerTreeNodes_spec x.es x.hloop cfg.hC4 x.B x.sub hsub
      (by rwa [hΔH_eq])).1 _ hmem
    unfold eulerTreeAlpha eulerAlpha
    exact mul_pos (Nat.cast_pos.mpr (by have := cfg.hC4; omega)) (Nat.cast_pos.mpr (by omega))
  suffices hstep2 : OTriStages O w p
      (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H_base)
      _
      (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
      (eulerTreeNodes x.es x.hloop x.sub).length
      (eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop x.sub))
      (eulerTreeBeta (eulerTreeNodes x.es x.hloop x.sub))
      (eulerDetBound eulerDetCnode m' x.B - (subMaxDegCost m' + subMaxMultCost m' + 18)) by
    refine (OTriStages.seq_det0_left hα_pos hcall_deg'
      ((OTriStages.seq_det0_left hα_pos hcall_mult'
        (hstep2.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
          Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
        (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)).mono_pre fun ρ ds =>
          Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ => Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
      (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)).mono_bound
      (fun _ => le_rfl) (fun _ => le_rfl) ?_
    have hD_ge := eulerDetBound_base eulerDetCnode m' x.B
    unfold eulerDetCnode at hD_ge ⊢
    unfold subMaxDegCost subMaxMultCost
    omega
  have hev_lt3 : ∀ ρ ds, EvalsToO O.isPriv w ρ (⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H_base)
      (.bin .lt (.reg 12) (.const 3)) (if ΔH < 3 then 1 else 0) := by
    intro ρ ds
    refine evalsToO_pure_mul' fun h => ?_
    exact EvalsToO.lt
      (EvalsToO.reg_eq (by rw [h.1]; dsimp only [ρ₂, ρ₁]; rw [Function.update_of_ne (by decide), Function.update_self]))
      (EvalsToO.const (by omega)) (by omega)
  refine (OTriStages.cond (D := eulerDetBound eulerDetCnode m' x.B -
      (subMaxDegCost m' + subMaxMultCost m' + 22)) hev_lt3 ?_ ?_).mono_bound
      (fun _ => le_rfl) (fun _ => le_rfl) ?_
  · -- BASE CASE: `ΔH ≤ 2`
    intro hlt3_nz
    have hΔ2 : ΔH ≤ 2 := by split_ifs at hlt3_nz with h <;> omega
    have hk0 : 0 = (eulerTreeNodes x.es x.hloop x.sub).length := by
      rw [eulerTreeNodes_base x.es x.hloop (by rwa [hΔH_eq])]; rfl
    have hseq0 := multiEulerColorProg_base_branch (cfg := cfg) (K := K) (args := args) (ds₀ := ds₀)
      (ctr := ctr) (headP := headP) (vScrP := vScrP) (poolP := poolP) (dictH := dictH)
      hbaseO hargs hDs hnd hsub hcol hΔ2 hμ_le_Δ hwb_6m hm'_le_m
      (by show ρ₂ 1 = _; rw [hρ₂_reg 1 (by decide) (by decide), hreg 1 (by omega)]; rfl)
      (by show ρ₂ 4 = _; rw [hρ₂_reg 4 (by decide) (by decide), hreg 4 (by omega)]; rfl)
      (by show ρ₂ 5 = _; rw [hρ₂_reg 5 (by decide) (by decide), hreg 5 (by omega)]; rfl)
      (by show ρ₂ 6 = _; rw [hρ₂_reg 6 (by decide) (by decide), hreg 6 (by omega)]; rfl)
      (by show ρ₂ 8 = _; rw [hρ₂_reg 8 (by decide) (by decide), hreg 8 (by omega)]; rfl)
      (by dsimp only [ρ₂, ρ₁]; rw [Function.update_of_ne (by decide), Function.update_self])
      (Function.update_self 13 μH ρ₁)
    refine (hseq0.cast hk0 (fun i => absurd i.isLt (by omega))
      (fun i => absurd i.isLt (by omega)) rfl).mono_bound (fun _ => le_rfl) (fun _ => le_rfl) ?_
    have hD_ge := eulerDetBound_base eulerDetCnode m' x.B
    unfold eulerDetCnode at hD_ge ⊢
    unfold subMaxDegCost subMaxMultCost baseCaseColorCost
    omega
  · -- RECURSIVE CASE: `3 ≤ ΔH`
    intro hlt3_z
    have hΔ3 : 3 ≤ ΔH := Nat.le_of_not_lt fun h => by simp [h] at hlt3_z
    have hB3 : 3 ≤ x.B := le_trans hΔ3 hΔB
    have hm'_ge3 : 3 ≤ m' := le_trans hΔ3 hΔ_le_m'
    set sp := eulerPartitionModel x.es x.sub
    set sub₁ := sp.1
    set sub₂ := sp.2
    have hsp := eulerPartitionModel_spec x.hloop hsub
    have hperm : (sub₁ ++ sub₂).Perm x.sub := hsp.1
    have hpart := subFinset_partition_of_perm (es := x.es) hnd hsub hperm
    have hnd₁ : sub₁.Nodup := hpart.1
    have hnd₂ : sub₂.Nodup := hpart.2.1
    have hsub₁ : ∀ e ∈ sub₁, e < x.es.length := hpart.2.2.1
    have hsub₂ : ∀ e ∈ sub₂, e < x.es.length := hpart.2.2.2.1
    have hdisj : Disjoint (subFinset x.es sub₁) (subFinset x.es sub₂) := hpart.2.2.2.2.1
    have hunion : subFinset x.es sub₁ ∪ subFinset x.es sub₂ = subFinset x.es x.sub := hpart.2.2.2.2.2
    have hm₁_eq : sub₁.length = (m' + 1) / 2 := hsp.2.1
    have hm₂_eq : sub₂.length = m' / 2 := hsp.2.2.1
    set m₁ := (m' + 1) / 2
    set m₂ := m' / 2
    set H₁ := subEdgeGraph x.es x.hloop sub₁
    set H₂ := subEdgeGraph x.es x.hloop sub₂
    have h₁_sub : subFinset x.es sub₁ ⊆ H.edges := by
      change _ ⊆ subFinset x.es x.sub; rw [← hunion]; exact Finset.subset_union_left
    have h₂_sub : subFinset x.es sub₂ ⊆ H.edges := by
      change _ ⊆ subFinset x.es x.sub; rw [← hunion]; exact Finset.subset_union_right
    have hΔ₁_H : H₁.maxDeg ≤ ΔH / 2 + 1 := by
      have h1 : multiMaxDegree (subgraphEdges x.es sub₁) ≤
          (if multiMaxDegree (subgraphEdges x.es x.sub) = 0 then 0
           else multiMaxDegree (subgraphEdges x.es x.sub) / 2 + 1) := hsp.2.2.2.2.2.2.2.1
      rw [← subEdgeGraph_maxDeg hnd₁ hsub₁, ← subEdgeGraph_maxDeg hnd hsub] at h1
      have hne : (subEdgeGraph x.es x.hloop x.sub).maxDeg ≠ 0 := by change ΔH ≠ 0; omega
      simp only [hne, ↓reduceIte] at h1; exact h1
    have hΔ₂_H : H₂.maxDeg ≤ ΔH / 2 + 1 := by
      have h2 : multiMaxDegree (subgraphEdges x.es sub₂) ≤
          (if multiMaxDegree (subgraphEdges x.es x.sub) = 0 then 0
           else multiMaxDegree (subgraphEdges x.es x.sub) / 2 + 1) := hsp.2.2.2.2.2.2.2.2.1
      rw [← subEdgeGraph_maxDeg hnd₂ hsub₂, ← subEdgeGraph_maxDeg hnd hsub] at h2
      have hne : (subEdgeGraph x.es x.hloop x.sub).maxDeg ≠ 0 := by change ΔH ≠ 0; omega
      simp only [hne, ↓reduceIte] at h2; exact h2
    have hΔ_sum : ΔH ≤ H₁.maxDeg + H₂.maxDeg := by
      have hpar := EdgeGraph.maxDeg_le_add_of_partition hdisj hunion h₁_sub h₂_sub
      change (subEdgeGraph x.es x.hloop x.sub).maxDeg ≤
        ((subEdgeGraph x.es x.hloop x.sub).restrict (subFinset x.es sub₁) h₁_sub).maxDeg +
        ((subEdgeGraph x.es x.hloop x.sub).restrict (subFinset x.es sub₂) h₂_sub).maxDeg at hpar
      rwa [subEdgeGraph_restrict_eq h₁_sub, subEdgeGraph_restrict_eq h₂_sub] at hpar
    have hμ₁_H : H₁.maxMult ≤ (μH + 1) / 2 := by
      have h1 : maxEdgeMultiplicity (subgraphEdges x.es sub₁) ≤
          (maxEdgeMultiplicity (subgraphEdges x.es x.sub) + 1) / 2 := hsp.2.2.2.2.1
      rwa [← subEdgeGraph_maxMult hnd₁ hsub₁, ← subEdgeGraph_maxMult hnd hsub] at h1
    have hμ₂_H : H₂.maxMult ≤ (μH + 1) / 2 := by
      have h2 : maxEdgeMultiplicity (subgraphEdges x.es sub₂) ≤
          (maxEdgeMultiplicity (subgraphEdges x.es x.sub) + 1) / 2 := hsp.2.2.2.2.2.1
      rwa [← subEdgeGraph_maxMult hnd₂ hsub₂, ← subEdgeGraph_maxMult hnd hsub] at h2
    have hμ_sum : μH ≤ H₁.maxMult + H₂.maxMult := by
      have hpar := EdgeGraph.maxMult_le_add_of_partition hdisj hunion h₁_sub h₂_sub
      change (subEdgeGraph x.es x.hloop x.sub).maxMult ≤
        ((subEdgeGraph x.es x.hloop x.sub).restrict (subFinset x.es sub₁) h₁_sub).maxMult +
        ((subEdgeGraph x.es x.hloop x.sub).restrict (subFinset x.es sub₂) h₂_sub).maxMult at hpar
      rwa [subEdgeGraph_restrict_eq h₁_sub, subEdgeGraph_restrict_eq h₂_sub] at hpar
    set B' := x.B / 2 + 1
    have hΔ₁_B' : H₁.maxDeg ≤ B' := le_trans hΔ₁_H (by omega)
    have hΔ₂_B' : H₂.maxDeg ≤ B' := le_trans hΔ₂_H (by omega)
    have hdepth_step : eulerExactDepth B' + 1 = depth := eulerExactDepth_step hB3
    have hctr2_ge : 2 ^ eulerExactDepth B' ≤ ctr >>> 1 := by
      have h1 : 2 ^ (eulerExactDepth B' + 1) ≤ ctr := by rwa [hdepth_step]
      rw [pow_succ'] at h1
      have hsr : ctr >>> 1 = ctr / 2 := Nat.shiftRight_eq_div_pow ctr 1
      omega
    have hL_ge_part : m' + eulerScratchSize m' ≤ L := eulerPoolSize_ge_part cfg m' depth
    set L₁ := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m₁ (eulerExactDepth B')
    set L₂ := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m₂ (eulerExactDepth B')
    have hL₁_le : L₁ ≤ L - m' := by
      have h1 := eulerPoolSize_rec_le (B := eulerPoolB cfg) (C0 := eulerPoolC0 cfg)
        (by have := eulerPoolB_ge_25 cfg; omega) (m₁ := m₁) (m' := m') (depth := eulerExactDepth B')
        (by omega)
      rw [hdepth_step] at h1
      change eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m₁ (eulerExactDepth B') ≤ L - m'
      have hLdef : L = eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m' depth := rfl
      omega
    have hL₂_le : L₂ ≤ L - m' :=
      le_trans (eulerPoolSize_mono_m (B := eulerPoolB cfg) (C0 := eulerPoolC0 cfg)
        (depth := eulerExactDepth B') (by omega : m₂ ≤ m₁)) hL₁_le
    -- Steps 2a-2b via `multiEulerColorProg_prep_step`.
    obtain ⟨hcall_prep', hassign_m2, hassign_sub2, hassign_pool2⟩ :=
      multiEulerColorProg_prep_step (cfg := cfg) (ds₀ := ds₀) (cP := cP) (vScrP := vScrP)
        hprepO hsub hwb_6m hm'_le_m hL_ge_part hpool_bound
        (by show ρ₂ 1 = _; rw [hρ₂_reg 1 (by decide) (by decide), hreg 1 (by omega)])
        (by show ρ₂ 2 = _; rw [hρ₂_reg 2 (by decide) (by decide), hreg 2 (by omega)]; rfl)
        (by show ρ₂ 4 = _; rw [hρ₂_reg 4 (by decide) (by decide), hreg 4 (by omega)])
        (by show ρ₂ 5 = _; rw [hρ₂_reg 5 (by decide) (by decide), hreg 5 (by omega)]; rfl)
        (by show ρ₂ 7 = _; rw [hρ₂_reg 7 (by decide) (by decide), hreg 7 (by omega)])
        (by show ρ₂ 8 = _; rw [hρ₂_reg 8 (by decide) (by decide), hreg 8 (by omega)])
        (by show ρ₂ 10 = _; rw [hρ₂_reg 10 (by decide) (by decide), hreg 10 (by omega)]; rfl)
    set ρ₃ := Function.update ρ₂ 15 m₁
    set ρ₄ := Function.update ρ₃ 16 m₂
    set ρ₅ := Function.update ρ₄ 17 (poolP + m₁)
    set ρ₆ := Function.update ρ₅ 18 (poolP + m')
    have hρ₆_reg : ∀ k, k < 12 → ρ₆ k = ρ_init k := fun k hk => by
      dsimp only [ρ₆, ρ₅, ρ₄, ρ₃]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hρ₂_reg k (by omega) (by omega)]
    -- Step 2c via `multiEulerColorProg_rec1_step`.
    set κ₁ := H₁.maxDeg + H₁.maxMult
    set ρ₇ := Function.update ρ₆ 19 κ₁
    have hρ₇_reg : ∀ k, k < 12 → ρ₇ k = ρ_init k := fun k hk => by
      dsimp only [ρ₇]; rw [Function.update_of_ne (by omega), hρ₆_reg k hk]
    have hcall_rec1' := multiEulerColorProg_rec1_step (cfg := cfg) (K := K) (ds₀ := ds₀)
      (sP := sP) (sub₂ := sub₂) hrec hDs hKcap hnd₁ hsub₁ hcol hm₁_eq hB3 hΔ₁_B' hctr2_ge
      hwb hctr_lt hwb_6m hL₁_le
      (by show ρ₆ 0 = _; rw [hρ₆_reg 0 (by omega), hreg 0 (by omega)]; rfl)
      (by show ρ₆ 1 = _; rw [hρ₆_reg 1 (by omega), hreg 1 (by omega)])
      (by show ρ₆ 2 = _; rw [hρ₆_reg 2 (by omega), hreg 2 (by omega)]; rfl)
      (by show ρ₆ 3 = _; rw [hρ₆_reg 3 (by omega), hreg 3 (by omega)]; rfl)
      (by show ρ₆ 6 = _; rw [hρ₆_reg 6 (by omega), hreg 6 (by omega)])
      (by show ρ₆ 7 = _; rw [hρ₆_reg 7 (by omega), hreg 7 (by omega)])
      (by show ρ₆ 8 = _; rw [hρ₆_reg 8 (by omega), hreg 8 (by omega)])
      (by show ρ₆ 9 = _; rw [hρ₆_reg 9 (by omega), hreg 9 (by omega)])
      (by show ρ₆ 10 = _; rw [hρ₆_reg 10 (by omega), hreg 10 (by omega)]; rfl)
      (by show ρ₆ 11 = _; rw [hρ₆_reg 11 (by omega), hreg 11 (by omega)]; rfl)
      (by dsimp only [ρ₆, ρ₅, ρ₄, ρ₃]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self])
      (Function.update_self 18 (poolP + m') ρ₅)
    set k₁ := (eulerTreeNodes x.es x.hloop sub₁).length
    set k₂ := (eulerTreeNodes x.es x.hloop sub₂).length
    set α₁ := eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop sub₁)
    set β₁ := eulerTreeBeta (eulerTreeNodes x.es x.hloop sub₁)
    set α₂ := eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop sub₂)
    set β₂ := eulerTreeBeta (eulerTreeNodes x.es x.hloop sub₂)
    set α_cur : Fin 1 → ℝ := fun _ => eulerAlpha cfg.C4 m'
    set β_cur : Fin 1 → ℝ := fun _ => eulerBeta m' ΔH
    have hα_cur_pos : 0 < eulerAlpha cfg.C4 m' := by
      unfold eulerAlpha
      exact mul_pos (Nat.cast_pos.mpr (by have := cfg.hC4; omega)) (Nat.cast_pos.mpr (by omega))
    have hα₂_pos : ∀ i : Fin k₂, 0 < α₂ i := fun i => by
      have hmem := List.getElem_mem i.isLt
      have hsp₂ := (eulerTreeNodes_spec x.es x.hloop cfg.hC4 B' sub₂ hsub₂
        (by rwa [← subEdgeGraph_maxDeg hnd₂ hsub₂])).1 _ hmem
      unfold α₂ eulerTreeAlpha eulerAlpha
      exact mul_pos (Nat.cast_pos.mpr (by have := cfg.hC4; omega)) (Nat.cast_pos.mpr (by omega))
    have hα₂_app_pos : ∀ i : Fin (k₂ + 1), 0 < Fin.append α₂ α_cur i := fun i => by
      by_cases hi : i.val < k₂
      · have heq : i = Fin.castAdd 1 ⟨i.val, hi⟩ := by ext; rfl
        rw [heq, Fin.append_left]; exact hα₂_pos ⟨i.val, hi⟩
      · have heq : i = Fin.natAdd k₂ ⟨0, by omega⟩ := by ext; dsimp; omega
        rw [heq, Fin.append_right]; exact hα_cur_pos
    let H_mid : List ℕ → Assn := fun curCol =>
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP curCol *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP sub₁ *
      Assn.list (poolP + m₁) sub₂ *
      Assn.list (poolP + m') (List.replicate (L - m') 0)
    let Post1Prop : List ℕ → DS9.DictState → Prop := fun col₁ ds₁ =>
      dictCleanInv dictH K ds₁ ∧
      AgreeOutsideSub sub₁ x.col col₁ ∧
      H₁.IsPartialColoring κ₁ (colOfList x.es.length col₁) ∧
      (H₁.uncolored (colOfList x.es.length col₁)).card ≤ ceilDiv m₁ H₁.maxDeg ∧
      (H₁.maxDeg ≤ 2 → (H₁.uncolored (colOfList x.es.length col₁)).card = 0)
    -- Steps 2d-2h via `multiEulerColorProg_rec2_tail`.
    have h2c_tail : OTriStages O w p
        (fun ρ ds₁ => ⨆ col₁, ⌜ρ = ρ₇ ∧ Post1Prop col₁ ds₁⌝ * H_mid col₁)
        (.seq (.call 20 self [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3,
          .reg 17, .reg 16, .reg 6, .reg 7, .reg 8, .reg 9, .reg 18, .reg 11])
        (.seq (.call 21 postP [.reg 4, .reg 5, .reg 17, .reg 16, .reg 19, .reg 20,
          .bin .add (.reg 12) (.reg 13), .reg 6, .reg 10])
        (.seq (.assign 22 (.bin .div (.bin .sub (.bin .add (.reg 5) (.reg 12)) (.const 1)) (.reg 12)))
        (.seq (.cond (.bin .lt (.reg 22) (.reg 21))
          (.call 23 multiExtP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 13,
            .reg 22, .reg 6, .reg 9, .reg 10, .reg 11])
          .nop)
        (.ret (.bin .add (.reg 12) (.reg 13)))))))
        (fun o _ ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds')
        (k₂ + 1) (Fin.append α₂ α_cur) (Fin.append β₂ β_cur)
        (eulerDetBound eulerDetCnode m₂ B' + 15 +
          (eulerPostCombCost m' m₂ (κ₁ + (H₂.maxDeg + H₂.maxMult))
            (κ₁ + (H₂.maxDeg + H₂.maxMult) - (ΔH + μH)) + 86)) := by
      refine OTriStages.exists_pre fun col₁ => OTriStages.of_oracle fun ds₁ => ?_
      refine (OTriStages.pure_pre (φ := Post1Prop col₁ ds₁)
          (P := fun ρ ds => ⌜ρ = ρ₇ ∧ ds = ds₁⌝ * H_mid col₁)
          fun ⟨hDs₁, hag₁, hcol₁, hunc₁, hunc₁_base⟩ => ?_).mono_pre fun ρ ds => by
        rw [← mul_assoc, ← Assn.pure_and]
        refine Assn.pure_mul_le.mpr fun ⟨h1, h2, h3⟩ => ?_
        rw [h1] at h3
        exact Assn.le_pure_mul h3 (Assn.le_pure_mul ⟨h2, h1⟩ le_rfl)
      exact multiEulerColorProg_rec2_tail hpostO hextS hrec hargs hDs₁ hKcap hnd hnd₂ hsub hsub₂
        hperm hm₁_eq hm₂_eq hΔ3 hB3 hΔ_le_m' hμ_le_Δ hΔ₁_H hΔ₂_H hΔ_sum hμ₁_H hμ₂_H hμ_sum
        hΔ₂_B' hctr2_ge hwb hwb_cfg hwb_6m hctr_lt hm'_le_m (hag₁.1.symm.trans hcol)
        hag₁ hcol₁ hunc₁ hunc₁_base hL₂_le
        (eulerPoolSize_ge_ext cfg m' depth) (fun K hK => eulerPoolSize_ge_comb cfg hK)
        (by rw [hρ₇_reg 0 (by omega), hreg 0 (by omega)]; rfl)
        (by rw [hρ₇_reg 1 (by omega), hreg 1 (by omega)]; rfl)
        (by rw [hρ₇_reg 2 (by omega), hreg 2 (by omega)]; rfl)
        (by rw [hρ₇_reg 3 (by omega), hreg 3 (by omega)]; rfl)
        (by rw [hρ₇_reg 4 (by omega), hreg 4 (by omega)]; rfl)
        (by rw [hρ₇_reg 5 (by omega), hreg 5 (by omega)]; rfl)
        (by rw [hρ₇_reg 6 (by omega), hreg 6 (by omega)]; rfl)
        (by rw [hρ₇_reg 7 (by omega), hreg 7 (by omega)]; rfl)
        (by rw [hρ₇_reg 8 (by omega), hreg 8 (by omega)]; rfl)
        (by rw [hρ₇_reg 9 (by omega), hreg 9 (by omega)]; rfl)
        (by rw [hρ₇_reg 10 (by omega), hreg 10 (by omega)]; rfl)
        (by rw [hρ₇_reg 11 (by omega), hreg 11 (by omega)]; rfl)
        (by dsimp only [ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self])
        (by dsimp only [ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, ρ₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self])
        (by dsimp only [ρ₇, ρ₆, ρ₅, ρ₄]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self])
        (by dsimp only [ρ₇, ρ₆, ρ₅]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self])
        (by dsimp only [ρ₇, ρ₆]; rw [Function.update_of_ne (by decide), Function.update_self])
        (Function.update_self 19 κ₁ ρ₆)
    have hseq_rec1 := OTriStages.seq hα₂_app_pos hcall_rec1'
      (h2c_tail.mono_pre fun ρ ds => iSup_le fun col₁ =>
        Assn.pure_mul_le.mpr fun ⟨_, hρ, hp1⟩ =>
          le_trans (Assn.le_pure_mul ⟨hρ, hp1⟩ le_rfl) (Assn.le_iSup_of col₁ le_rfl))
      (fun v ρ ds => iSup_le fun col₁ => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
    -- Reindex `(k₁ + (k₂ + 1))` to `(eulerTreeNodes x.es x.hloop x.sub).length`.
    have hnodes_step : eulerTreeNodes x.es x.hloop x.sub =
        eulerTreeNodes x.es x.hloop sub₁ ++ eulerTreeNodes x.es x.hloop sub₂ ++ [(m', ΔH)] := by
      have h1 := eulerTreeNodes_step x.es x.hloop hsub (by rwa [hΔH_eq])
      simpa only [hΔH_eq, sub₁, sub₂, sp, m'] using h1
    have hk_eq : k₁ + (k₂ + 1) = (eulerTreeNodes x.es x.hloop x.sub).length := by
      rw [hnodes_step]
      simp only [List.length_append, List.length_singleton, k₁, k₂]
      omega
    have hα_reindex : ∀ i : Fin (eulerTreeNodes x.es x.hloop x.sub).length,
        Fin.append α₁ (Fin.append α₂ α_cur) (i.cast hk_eq.symm) =
          eulerTreeAlpha cfg.C4 (eulerTreeNodes x.es x.hloop x.sub) i :=
      fin_append_list_reindex' hnodes_step (fun p => eulerAlpha cfg.C4 p.1) hk_eq
    have hβ_reindex : ∀ i : Fin (eulerTreeNodes x.es x.hloop x.sub).length,
        Fin.append β₁ (Fin.append β₂ β_cur) (i.cast hk_eq.symm) =
          eulerTreeBeta (eulerTreeNodes x.es x.hloop x.sub) i :=
      fin_append_list_reindex' hnodes_step (fun p => eulerBeta p.1 p.2) hk_eq
    have hseq_reidx := hseq_rec1.cast hk_eq hα_reindex hβ_reindex rfl
    -- Stitch Steps 2a → 2b (3 assigns) → `hseq_reidx`.
    have h_p2 := OTriStages.seq_det0_left hα_pos hassign_pool2
      (hseq_reidx.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
        Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
      (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
    have h_s2 := OTriStages.seq_det0_left hα_pos hassign_sub2
      (h_p2.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
        Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
      (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
    have h_m2 := OTriStages.seq_det0_left hα_pos hassign_m2
      (h_s2.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
        Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
      (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
    have h_all := OTriStages.seq_det0_left hα_pos hcall_prep'
      (h_m2.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ =>
        Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
      (fun v ρ ds => Assn.pure_mul_le.mpr fun ⟨h, _⟩ => by cases h)
    refine h_all.mono_bound (fun _ => le_rfl) (fun _ => le_rfl) ?_
    have hD_step := eulerDetBound_step (Cnode := eulerDetCnode) (m' := m') (m₁ := m₁) (m₂ := m₂)
      hB3 (by omega : m₁ + m₂ = m')
    have hs_le3' : κ₁ + (H₂.maxDeg + H₂.maxMult) - (ΔH + μH) ≤ 3 := by dsimp only [κ₁]; omega
    have hK_le' : κ₁ + (H₂.maxDeg + H₂.maxMult) ≤ 2 * m' + 3 := by dsimp only [κ₁]; omega
    have hpost_cost_le : eulerPostCombCost m' m₂ (κ₁ + (H₂.maxDeg + H₂.maxMult))
        (κ₁ + (H₂.maxDeg + H₂.maxMult) - (ΔH + μH)) ≤ 900 * m' + 1600 := by
      unfold eulerPostCombCost combineUncolorRelabelCost
      have hmul : (70 * (κ₁ + (H₂.maxDeg + H₂.maxMult)) + 75) *
          (κ₁ + (H₂.maxDeg + H₂.maxMult) - (ΔH + μH)) ≤
          (70 * (2 * m' + 3) + 75) * 3 :=
        Nat.mul_le_mul (by omega) hs_le3'
      omega
    unfold eulerDetCnode at hD_step ⊢
    unfold subMaxDegCost subMaxMultCost eulerPrepPartCost
    simp only [B', m₁, m₂, m'] at hD_step hpost_cost_le ⊢
    omega
  · have hD_ge := eulerDetBound_base eulerDetCnode m' x.B
    unfold eulerDetCnode at hD_ge ⊢
    unfold subMaxDegCost subMaxMultCost
    simp only [Expr.size]
    omega

/-! ### Top-level **Lemma A.10** theorem for `multiEulerColorProg` -/

/-- **Lemma A.10 (Appendix A, `vizing-for-multi.tex`) for the guarded recursive WordRAM program
`multiEulerColorProg`** on any loopless multigraph `G = EdgeGraph.ofEdgeList es hloop`
(`sub = List.range m`, `col = List.replicate m 0`, `ctr = 2 * m + 1`):
* **Base case (`Δ ≤ 2`):** deterministic `O(m + 1)` runtime (`≤ eulerDetCnode * (m + 1)` on every
  coin sequence `ω`), outputting a full `(Δ + μ)`-edge coloring (`0` uncolored edges).
* **Recursive case (`3 ≤ Δ`):** with `T₀ = eulerT0 cfg.C4 m Δ (D : ℝ) S_α S_ratio`:
  - `T₀ ≤ eulerProgCeul cfg · m · (log₂ Δ + 1)`,
  - for every `δ > 0`,
    `Pr[costOfO ≥ (1 + δ) · 2 T₀] ≤ exp(-δ m log₂ Δ / (200 Δ))`
    (via `OStageWitness.lemma_10_4_tail_ennreal` = `lemma_A_10_tail_ennreal`), AND
  - whenever `n ≤ 2 * m` (no isolated vertices, matching Corollary C.1), for every `d : ℕ`,
    `1 - (max n 2)^{-(d + 2)} ≤ Pr[costOfO ≤ 3204 · eulerProgCeul cfg · (d + 2) · (m · (⌊log₂ Δ⌋ + 1) + 1)]`
    (via `OStageWitness.lemma_A_10_whp_ennreal` → `Vizing.lemma_A_10_whp_ennreal_cost`).

Departure from the paper: `multiEulerColorProg` stops at the base case `Δ(H) ≤ 2` and uncolors the
`s ≤ 3` smallest classes rather than two, states the general case with its exponential tail rather
than `1/poly(n)`, and uses conditional-tail domination and Proposition 10.3 rather than assuming
independent subproblems. See `corrections/paper.md`, "The Euler partition, the degree bound",
"The Euler partition of a multigraph", "Lemma 10.4, small `m`", and "Lemma 10.4, independence". -/
theorem multiEulerColorProg_lemma_A_10 {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {degP multP baseP prepP postP multiExtP self : ℕ}
    (hOself : O.call self = none)
    (hproc : p.procs[self]? = some (multiEulerColorProg degP multP baseP prepP postP multiExtP self))
    (hdeg : MeetsPriv w p degP ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length))
    (hdeg_no : p.NoOracle O degP)
    (hmult : MeetsPriv w p multP ((subMaxMultSpec w).withCost fun x _ => subMaxMultCost x.2.2.length))
    (hmult_no : p.NoOracle O multP)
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
    (hext : MultiExtendToMeetsTail cfg K O w p multiExtP)
    {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {eP sP cP headP degP_ptr vScrP poolP dictH : ℕ} {ds₀ : DS9.DictState}
    (hDs : dictCleanInv dictH K ds₀)
    (hKcap : 16 * es.length + cfg.dictCapConst ≤ K)
    (hwb : eulerWordBound cfg n es.length < 2 ^ w)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hregs : st.regs = argRegs [2 * es.length + 1, eP, n, es.length, sP, es.length,
      cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hheap : (Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP (List.range es.length) *
      Assn.list cP (List.replicate es.length 0) *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP_ptr (List.replicate n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg)
        es.length (eulerExactDepth (EdgeGraph.ofEdgeList es hloop).maxDeg)) 0)) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem)
    (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st) :
    let m := es.length
    let G := EdgeGraph.ofEdgeList es hloop
    let Δ := G.maxDeg
    let sub := List.range m
    let x : EulerColorInput := ⟨n, es, hloop, sub, List.replicate m 0, Δ⟩
    let args := [2 * m + 1, eP, n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH]
    let Q := fun o (_ : Regs) ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds'
    let D := eulerDetBound eulerDetCnode m Δ
    let Sα := ∑ i : Fin (eulerTreeNodes es hloop sub).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes es hloop sub) i
    let Sratio := 2 * ∑ i : Fin (eulerTreeNodes es hloop sub).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes es hloop sub) i /
        eulerTreeBeta (eulerTreeNodes es hloop sub) i
    let T₀ := eulerT0 cfg.C4 m Δ (D : ℝ) Sα Sratio
    (Δ ≤ 2 → ∀ ω, costOfO O w p
        (multiEulerColorProg degP multP baseP prepP postP multiExtP self) Q st ds₀ hf ω ≤
      (eulerDetCnode * (m + 1) : ℕ)) ∧
    (3 ≤ Δ →
      T₀ ≤ (eulerProgCeul cfg : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ∧
      (∀ δ : ℝ, 0 < δ →
        coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
          costOfO O w p (multiEulerColorProg degP multP baseP prepP postP multiExtP self) Q st ds₀ hf ω} ≤
        Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ))))) ∧
      (n ≤ 2 * m → ∀ d : ℕ,
        1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
          coins {ω | costOfO O w p
              (multiEulerColorProg degP multP baseP prepP postP multiExtP self) Q st ds₀ hf ω ≤
            ENNReal.ofReal (((3204 * eulerProgCeul cfg * (d + 2) : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))})) := by
  intro m G Δ sub x args Q D Sα Sratio T₀
  have hnd : sub.Nodup := List.nodup_range
  have hsub : ∀ e ∈ sub, e < m := fun e he => List.mem_range.1 he
  have hG_eq : x.graph = G := by
    have hfin : subFinset es sub = Finset.univ := by
      ext e
      simp only [mem_subFinset_iff, Finset.mem_univ, iff_true, sub, List.mem_range, m]
      exact e.isLt
    dsimp only [EulerColorInput.graph, x, subEdgeGraph, G, EdgeGraph.restrict, EdgeGraph.ofEdgeList]
    congr 1
  have hΔ_le_m : Δ ≤ m := by
    have := maxDeg_le_sub_length' (x := x) hnd hsub
    simpa [hG_eq, x, sub] using this
  have hμ_le_Δ : G.maxMult ≤ Δ := by
    have := maxMult_le_maxDeg' (es := es) (hloop := hloop) (sub := sub)
    rwa [show subEdgeGraph es hloop sub = G from hG_eq] at this
  have hctr_ge : 2 ^ eulerExactDepth Δ ≤ 2 * m + 1 :=
    le_trans pow_eulerExactDepth_le' (by omega)
  have hms := multiEulerColorProg_omeetsStages (cfg := cfg) (K := K)
    hOself hproc hdeg hdeg_no hmult hmult_no hbase hbase_no hprep hprep_no hpost hpost_no hext
  unfold OMeetsStages at hms
  rw [hOself] at hms
  obtain ⟨body, hproc', htri⟩ := hms
  rw [hproc] at hproc'; cases hproc'
  have hpre : (⌜st.regs = argRegs args ∧ ds₀ = ds₀⌝ * (multiEulerColorOSpec cfg K w).pre x args ds₀) h c := by
    refine Assn.pure_mul_apply.mpr ⟨⟨hregs, rfl⟩, ?_⟩
    dsimp only [multiEulerColorOSpec]
    refine (Assn.le_iSup_of (2 * m + 1) (Assn.le_iSup_of eP (Assn.le_iSup_of sP
      (Assn.le_iSup_of cP (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr
        (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP (Assn.le_iSup_of dictH le_rfl))))))))) h c ?_
    have hpure : args = [2 * m + 1, eP, x.n, x.es.length, sP, x.sub.length, cP, headP,
        degP_ptr, vScrP, poolP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧ (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧ x.graph.maxDeg ≤ x.B ∧
        2 ^ eulerExactDepth x.B ≤ 2 * m + 1 ∧ eulerWordBound cfg x.n x.es.length < 2 ^ w :=
      ⟨by simp [args, x, sub, m], hDs, by simpa [x, sub, m] using hKcap, hnd, hsub, List.length_replicate,
        hG_eq ▸ le_rfl, hctr_ge, hwb⟩
    have hpool_eq : x.poolLen cfg = eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ) := by
      simp [EulerColorInput.poolLen, x, sub]
    rw [hpool_eq]
    simp only [mul_assoc]
    exact Assn.le_pure_mul hpure (by simp only [mul_assoc]; exact le_rfl) h c hheap
  obtain ⟨W⟩ := htri x args ds₀ st ds₀ h hf c hc hpre hd hin hok hw
  constructor
  · -- Base case `Δ ≤ 2`: deterministic `OTri` bound on every coin sequence `ω`.
    intro hΔ2 ω
    set L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    let H_base : Assn :=
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP_ptr (List.replicate n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate L 0)
    have hdegO := hdeg.toOracle hdeg_no
    have hmultO := hmult.toOracle hmult_no
    have hbaseO := hbase.toOracle hbase_no
    have hwb_lt : 2 * m + 1 < 2 ^ w ∧ 4 < 2 ^ w := by
      have h6 : 6 * m + 20 < 2 ^ w := lt_of_le_of_lt (le_max_right _ _) hwb
      omega
    have hL_ge_2m : 2 * m ≤ L := by
      have := eulerPoolSize_ge_part cfg m (eulerExactDepth Δ)
      unfold eulerScratchSize at this; omega
    set ρ₀ := argRegs args
    have hreg : ∀ i (hi : i < args.length), ρ₀ i = args[i] := fun i hi => by
      dsimp only [ρ₀, argRegs]; exact List.getD_eq_getElem _ _ hi
    have hev_ctr : EvalsToO O.isPriv w ρ₀ H_base (.reg 0) (2 * m + 1) :=
      EvalsToO.reg_eq (by simpa [args] using hreg 0 (by simp [args]))
    -- Step 1a: `dH := degP(edges, sub, m', deg)`.
    let F_deg : Assn :=
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate L 0)
    have hdeg_le : $ (subMaxDegCost m : ℤ) * H_base ≤
        (((subMaxDegSpec w).withCost fun z _ => subMaxDegCost z.2.2.length).toOSpec DS9.DictState).pre
          ⟨n, es, sub⟩ [eP, sP, m, degP_ptr] ds₀ * F_deg * Assn.gc := by
      simp only [Spec.toOSpec, Spec.withCost, subMaxDegSpec]
      have hsub_len : sub.length = m := List.length_range
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
          (Assn.le_iSup_of degP_ptr le_rfl))) le_rfl) le_rfl)
      have hpure : [eP, sP, m, degP_ptr] = [eP, sP, sub.length, degP_ptr] ∧
          IsLoopless es ∧ (∀ e ∈ sub, e < es.length) ∧ 1 < 2 ^ w :=
        ⟨by simp [hsub_len], hloop, hsub, by omega⟩
      have heq : $ (subMaxDegCost m : ℤ) * H_base =
          ((Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sP sub *
            Assn.list degP_ptr (List.replicate n 0)) * $ (subMaxDegCost sub.length : ℤ)) * F_deg := by
        rw [hsub_len]; dsimp only [H_base, F_deg]; ac_rfl
      rw [heq]
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl
    have hev_deg : EvalsArgsO O.isPriv w ρ₀ ($ (subMaxDegCost m : ℤ) * H_base)
        [.reg 1, .reg 4, .reg 5, .reg 8] [eP, sP, m, degP_ptr] :=
      EvalsArgsO.cons (EvalsToO.reg_eq (by simpa [args] using hreg 1 (by simp [args])))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simpa [args] using hreg 4 (by simp [args])))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simpa [args] using hreg 5 (by simp [args])))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simpa [args] using hreg 8 (by simp [args])))
        EvalsArgsO.nil)))
    set B₀ : ℤ := ((eulerDetCnode * (m + 1) : ℕ) : ℤ)
    set B₁ : ℤ := B₀ - 2 - 1 - (subMaxDegCost m + 5)
    have hΔ_eq_multi : multiMaxDegree (subgraphEdges es sub) = Δ := by
      have := subEdgeGraph_maxDeg (hloop := hloop) hnd hsub
      rw [← this]; exact congrArg EdgeGraph.maxDeg hG_eq
    set ρ₁ := Function.update ρ₀ 12 Δ
    have htri_deg : OTri O w p
        (fun ρ ds => ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (B₀ - 2 - 1) * H_base)
        (.call 12 degP [.reg 1, .reg 4, .reg 5, .reg 8])
        (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁ ∧ ds = ds₀⌝ * $ B₁ * H_base) := by
      have hc1 := (OTri.call_of_le (r := 12) hdegO (c := B₀ - 2 - 1 - (subMaxDegCost m : ℤ))
        (ds := ds₀) (H := $ (subMaxDegCost m : ℤ) * H_base) (F := F_deg) hev_deg hdeg_le).mono_pre
        (P' := fun ρ ds => ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (B₀ - 2 - 1) * H_base) fun ρ ds => by
          have hsub_cr : B₀ - 2 - 1 =
              (B₀ - 2 - 1 - (subMaxDegCost m : ℤ)) + (subMaxDegCost m : ℤ) := by omega
          conv_lhs => rw [mul_assoc (⌜ρ = ρ₀ ∧ ds = ds₀⌝), hsub_cr, ← Assn.credits_mul_credits,
            mul_assoc ($ (B₀ - 2 - 1 - (subMaxDegCost m : ℤ))), ← mul_assoc (⌜ρ = ρ₀ ∧ ds = ds₀⌝)]
      refine hc1.mono_post fun o ρ ds => iSup_le fun v => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      dsimp only [Spec.toOSpec, Spec.withCost, subMaxDegSpec]
      rw [mul_left_comm ($ _)]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun degP' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => ?_
      refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
      simp only [List.cons.injEq, and_true] at harg_eq
      rcases harg_eq with ⟨rfl, rfl, _, rfl⟩
      rw [hΔ_eq_multi] at hv_eq; subst hv_eq
      have hcr : B₀ - 2 - 1 - (subMaxDegCost m : ℤ) - (argsSize [.reg 1, .reg 4, .reg 5, .reg 8] + 1) = B₁ := by
        simp [B₁, argsSize, Expr.size]; omega
      rw [hcr]
      have hH_split : Assn.list eP (edgeCells (toNatEdges es)) *
          (Assn.list sP sub * (Assn.list degP_ptr (List.replicate n 0) * F_deg)) = H_base := by
        dsimp only [H_base, F_deg]; ac_rfl
      have heq : Assn.list eP (edgeCells (toNatEdges es)) *
          (Assn.list sP sub * (Assn.list degP_ptr (List.replicate n 0) * ($ B₁ * F_deg))) =
          $ B₁ * H_base := by
        rw [← hH_split, mul_left_comm (Assn.list degP_ptr (List.replicate n 0)) ($ B₁),
          mul_left_comm (Assn.list sP sub) ($ B₁),
          mul_left_comm (Assn.list eP (edgeCells (toNatEdges es))) ($ B₁)]
      rw [heq]
      exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ le_rfl
    -- Step 1b: `muH := multP(edges, sub, m', head, deg, pool)`.
    have hhead_split : Assn.list headP (List.replicate (n + 1) 0) =
        Assn.list headP (List.replicate n 0) *
        Assn.list (headP + n) (List.replicate (n + 1 - n) 0) :=
      list_replicate_split_le_eq headP (by omega)
    have hpool_split_2m : Assn.list poolP (List.replicate L 0) =
        Assn.list poolP (List.replicate (2 * m) 0) *
        Assn.list (poolP + 2 * m) (List.replicate (L - 2 * m) 0) :=
      list_replicate_split_le_eq poolP hL_ge_2m
    let F_mult : Assn :=
      Assn.list cP (List.replicate m 0) *
      Assn.list (headP + n) (List.replicate (n + 1 - n) 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list (poolP + 2 * m) (List.replicate (L - 2 * m) 0)
    have hmult_le : $ (subMaxMultCost m : ℤ) * H_base ≤
        (((subMaxMultSpec w).withCost fun z _ => subMaxMultCost z.2.2.length).toOSpec DS9.DictState).pre
          ⟨n, es, sub⟩ [eP, sP, m, headP, degP_ptr, poolP] ds₀ * F_mult * Assn.gc := by
      simp only [Spec.toOSpec, Spec.withCost, subMaxMultSpec]
      have hsub_len : sub.length = m := List.length_range
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
          (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of poolP le_rfl))))) le_rfl) le_rfl)
      have hpure : [eP, sP, m, headP, degP_ptr, poolP] =
          [eP, sP, sub.length, headP, degP_ptr, poolP] ∧
          IsLoopless es ∧ (∀ e ∈ sub, e < es.length) ∧ sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w :=
        ⟨by simp [hsub_len], hloop, hsub, by omega, by omega⟩
      have heq : $ (subMaxMultCost m : ℤ) * H_base =
          ((Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sP sub *
            Assn.list headP (List.replicate n 0) * Assn.list degP_ptr (List.replicate n 0) *
            Assn.list poolP (List.replicate (2 * sub.length) 0)) *
            $ (subMaxMultCost sub.length : ℤ)) * F_mult := by
        rw [hsub_len]; dsimp only [H_base, F_mult]; rw [hhead_split, hpool_split_2m]; ac_rfl
      rw [heq]
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl
    have hev_mult : EvalsArgsO O.isPriv w ρ₁ ($ (subMaxMultCost m : ℤ) * H_base)
        [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10] [eP, sP, m, headP, degP_ptr, poolP] :=
      EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, hreg 1 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, hreg 4 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, hreg 5 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, hreg 7 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, hreg 8 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, hreg 10 (by simp [args]), args]))
        EvalsArgsO.nil)))))
    set μ := G.maxMult
    have hμ_eq_multi : maxEdgeMultiplicity (subgraphEdges es sub) = μ := by
      have := subEdgeGraph_maxMult (hloop := hloop) hnd hsub
      rw [← this]; exact congrArg EdgeGraph.maxMult hG_eq
    set ρ₂ := Function.update ρ₁ 13 μ
    set B₂ : ℤ := B₁ - 1 - (subMaxMultCost m + 7)
    have htri_mult : OTri O w p
        (fun ρ ds => ⌜ρ = ρ₁ ∧ ds = ds₀⌝ * $ (B₁ - 1) * H_base)
        (.call 13 multP [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10])
        (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₂ ∧ ds = ds₀⌝ * $ B₂ * H_base) := by
      have hc2 := (OTri.call_of_le (r := 13) hmultO (c := B₁ - 1 - (subMaxMultCost m : ℤ))
        (ds := ds₀) (H := $ (subMaxMultCost m : ℤ) * H_base) (F := F_mult) hev_mult hmult_le).mono_pre
        (P' := fun ρ ds => ⌜ρ = ρ₁ ∧ ds = ds₀⌝ * $ (B₁ - 1) * H_base) fun ρ ds => by
          have hsub_cr : B₁ - 1 =
              (B₁ - 1 - (subMaxMultCost m : ℤ)) + (subMaxMultCost m : ℤ) := by omega
          conv_lhs => rw [mul_assoc (⌜ρ = ρ₁ ∧ ds = ds₀⌝), hsub_cr, ← Assn.credits_mul_credits,
            mul_assoc ($ (B₁ - 1 - (subMaxMultCost m : ℤ))), ← mul_assoc (⌜ρ = ρ₁ ∧ ds = ds₀⌝)]
      refine hc2.mono_post fun o ρ ds => iSup_le fun v => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      dsimp only [Spec.toOSpec, Spec.withCost, subMaxMultSpec]
      rw [mul_left_comm ($ _)]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun headP' =>
        iSup_le fun degP' => iSup_le fun poolP' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => ?_
      refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
      simp only [List.cons.injEq, and_true] at harg_eq
      rcases harg_eq with ⟨rfl, rfl, _, rfl, rfl, rfl⟩
      rw [hμ_eq_multi] at hv_eq; subst hv_eq
      have hcr : B₁ - 1 - (subMaxMultCost m : ℤ) -
          (argsSize [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10] + 1) = B₂ := by
        simp [B₂, argsSize, Expr.size]; omega
      rw [hcr]
      have hsub_len : sub.length = m := List.length_range
      rw [hsub_len]
      have hH_split : Assn.list eP (edgeCells (toNatEdges es)) *
          (Assn.list sP sub * (Assn.list headP (List.replicate n 0) *
            (Assn.list degP_ptr (List.replicate n 0) *
              (Assn.list poolP (List.replicate (2 * m) 0) * F_mult)))) = H_base := by
        dsimp only [H_base, F_mult]
        calc _ = Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sP sub *
            Assn.list cP (List.replicate m 0) *
            (Assn.list headP (List.replicate n 0) *
              Assn.list (headP + n) (List.replicate (n + 1 - n) 0)) *
            Assn.list degP_ptr (List.replicate n 0) *
            Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
            (Assn.list poolP (List.replicate (2 * m) 0) *
              Assn.list (poolP + 2 * m) (List.replicate (L - 2 * m) 0)) := by ac_rfl
          _ = _ := by rw [← hhead_split, ← hpool_split_2m]
      have heq : Assn.list eP (edgeCells (toNatEdges es)) *
          (Assn.list sP sub * (Assn.list headP (List.replicate n 0) *
            (Assn.list degP_ptr (List.replicate n 0) *
              (Assn.list poolP (List.replicate (2 * m) 0) * ($ B₂ * F_mult))))) =
          $ B₂ * H_base := by
        rw [← hH_split,
          mul_left_comm (Assn.list poolP (List.replicate (2 * m) 0)) ($ B₂),
          mul_left_comm (Assn.list degP_ptr (List.replicate n 0)) ($ B₂),
          mul_left_comm (Assn.list headP (List.replicate n 0)) ($ B₂),
          mul_left_comm (Assn.list sP sub) ($ B₂),
          mul_left_comm (Assn.list eP (edgeCells (toNatEdges es))) ($ B₂)]
      rw [heq]
      exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ le_rfl
    -- Step 2: `if dH < 3` (takes true branch since `Δ ≤ 2`).
    have hev_lt3 : EvalsToO O.isPriv w ρ₂ H_base (.bin .lt (.reg 12) (.const 3)) 1 := by
      have h : EvalsToO O.isPriv w ρ₂ H_base (.bin .lt (.reg 12) (.const 3)) (if Δ < 3 then 1 else 0) :=
        EvalsToO.lt
          (EvalsToO.reg_eq (v := Δ) (by simp [ρ₂, ρ₁]))
          (EvalsToO.const (by omega)) (by omega)
      have hite : (if Δ < 3 then 1 else 0) = 1 := by simp [show Δ < 3 by omega]
      rwa [hite] at h
    -- Step 2a: `r := baseP(edges, sub, m', col, deg)`.
    let F_base : Assn :=
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate L 0)
    have hbase_le : $ (baseCaseColorCost m : ℤ) * H_base ≤
        (((baseCaseColorSpec w).withCost fun z _ => baseCaseColorCost z.2.2.1.length).toOSpec DS9.DictState).pre
          ⟨n, es, sub, List.replicate m 0⟩ [eP, sP, m, cP, degP_ptr] ds₀ * F_base * Assn.gc := by
      simp only [Spec.toOSpec, Spec.withCost, baseCaseColorSpec]
      have hsub_len : sub.length = m := List.length_range
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
          (Assn.le_iSup_of cP (Assn.le_iSup_of degP_ptr le_rfl)))) le_rfl) le_rfl)
      have hpure : [eP, sP, m, cP, degP_ptr] = [eP, sP, sub.length, cP, degP_ptr] ∧
          (∀ e ∈ sub, e < es.length) ∧ (List.replicate m 0).length = es.length ∧
          sub.length + 1 < 2 ^ w ∧ 4 < 2 ^ w :=
        ⟨by simp [hsub_len], hsub, List.length_replicate, by omega, by omega⟩
      have heq : $ (baseCaseColorCost m : ℤ) * H_base =
          ((Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sP sub *
            Assn.list cP (List.replicate m 0) * Assn.list degP_ptr (List.replicate n 0)) *
            $ (baseCaseColorCost sub.length : ℤ)) * F_base := by
        rw [hsub_len]; dsimp only [H_base, F_base]; ac_rfl
      rw [heq]
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl
    have hev_base : EvalsArgsO O.isPriv w ρ₂ ($ (baseCaseColorCost m : ℤ) * H_base)
        [.reg 1, .reg 4, .reg 5, .reg 6, .reg 8] [eP, sP, m, cP, degP_ptr] :=
      EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₁, hreg 1 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₁, hreg 4 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₁, hreg 5 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₁, hreg 6 (by simp [args]), args]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₁, hreg 8 (by simp [args]), args]))
        EvalsArgsO.nil))))
    set col' := (baseCaseRun es (List.replicate m 0) (List.replicate n 0) sub).1
    let H_after : Assn :=
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list cP col' *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP_ptr (List.replicate n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate L 0)
    set ρ₃ := Function.update ρ₂ 14 0
    set B₃ : ℤ := B₂ - 4 - 1 - (baseCaseColorCost m + 6)
    have htri_base : OTri O w p
        (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * $ (B₂ - 4 - 1) * H_base)
        (.call 14 baseP [.reg 1, .reg 4, .reg 5, .reg 6, .reg 8])
        (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₃ ∧ ds = ds₀⌝ * $ B₃ * H_after) := by
      have hc3 := (OTri.call_of_le (r := 14) hbaseO (c := B₂ - 4 - 1 - (baseCaseColorCost m : ℤ))
        (ds := ds₀) (H := $ (baseCaseColorCost m : ℤ) * H_base) (F := F_base) hev_base hbase_le).mono_pre
        (P' := fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * $ (B₂ - 4 - 1) * H_base) fun ρ ds => by
          have hsub_cr : B₂ - 4 - 1 =
              (B₂ - 4 - 1 - (baseCaseColorCost m : ℤ)) + (baseCaseColorCost m : ℤ) := by omega
          conv_lhs => rw [mul_assoc (⌜ρ = ρ₂ ∧ ds = ds₀⌝), hsub_cr, ← Assn.credits_mul_credits,
            mul_assoc ($ (B₂ - 4 - 1 - (baseCaseColorCost m : ℤ))), ← mul_assoc (⌜ρ = ρ₂ ∧ ds = ds₀⌝)]
      refine hc3.mono_post fun o ρ ds => iSup_le fun v => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      dsimp only [Spec.toOSpec, Spec.withCost, baseCaseColorSpec]
      rw [mul_left_comm ($ _)]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun eP' => iSup_le fun sP' => iSup_le fun cP' => iSup_le fun uP' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => ?_
      refine Assn.pure_mul_le.mpr fun ⟨harg_eq, hv_eq⟩ => ?_
      simp only [List.cons.injEq, and_true] at harg_eq
      rcases harg_eq with ⟨rfl, rfl, _, rfl, rfl⟩
      subst hv_eq
      have hcr : B₂ - 4 - 1 - (baseCaseColorCost m : ℤ) -
          (argsSize [.reg 1, .reg 4, .reg 5, .reg 6, .reg 8] + 1) = B₃ := by
        simp [B₃, argsSize, Expr.size]; omega
      rw [hcr]
      have hH_split : Assn.list eP (edgeCells (toNatEdges es)) *
          (Assn.list sP sub * (Assn.list cP col' *
            (Assn.list degP_ptr (List.replicate n 0) * F_base))) = H_after := by
        dsimp only [H_after, F_base, col']; ac_rfl
      have heq : Assn.list eP (edgeCells (toNatEdges es)) *
          (Assn.list sP sub * (Assn.list cP col' *
            (Assn.list degP_ptr (List.replicate n 0) * ($ B₃ * F_base)))) =
          $ B₃ * H_after := by
        rw [← hH_split, mul_left_comm (Assn.list degP_ptr (List.replicate n 0)) ($ B₃),
          mul_left_comm (Assn.list cP col') ($ B₃),
          mul_left_comm (Assn.list sP sub) ($ B₃),
          mul_left_comm (Assn.list eP (edgeCells (toNatEdges es))) ($ B₃)]
      rw [heq]
      exact Assn.le_pure_mul ⟨ho, hρ, hds⟩ le_rfl
    -- Step 2b: `return dH + muH`.
    have hev_ret : EvalsToO O.isPriv w ρ₃ H_after (.bin .add (.reg 12) (.reg 13)) (Δ + μ) :=
      EvalsToO.add (EvalsToO.reg_eq (by simp [ρ₃, ρ₂, ρ₁]))
        (EvalsToO.reg_eq (by simp [ρ₃, ρ₂])) (by omega)
    have hbc := baseCaseRun_coloring_ge (col := List.replicate m 0) (κ := Δ + μ) hloop hsub hnd
      List.length_replicate
      (by rwa [show (subEdgeGraph es hloop sub).maxDeg = Δ from congrArg EdgeGraph.maxDeg hG_eq])
      (fun hne => by
        have h1 : 1 ≤ μ := by
          have := one_le_maxMult_of_ne_nil (es := es) (hloop := hloop) hsub hne
          rwa [show (subEdgeGraph es hloop sub).maxMult = μ from congrArg EdgeGraph.maxMult hG_eq] at this
        rw [show (subEdgeGraph es hloop sub).maxDeg = Δ from congrArg EdgeGraph.maxDeg hG_eq]
        omega)
    have hB3_ge : 4 ≤ B₃ := by
      dsimp only [B₃, B₂, B₁, B₀, eulerDetCnode, subMaxDegCost, subMaxMultCost, baseCaseColorCost]
      omega
    have htri_ret : OTri O w p
        (fun ρ ds => ⌜ρ = ρ₃ ∧ ds = ds₀⌝ * $ B₃ * H_after)
        (.ret (.bin .add (.reg 12) (.reg 13)))
        Q := by
      refine OTri.post_gc ((OTri.ret hev_ret).mono_post fun o ρ ds' => ?_)
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, _, hds'⟩ => ?_
      subst ho; rcases hds' with rfl
      have hcr_gc : $ (B₃ - ((Expr.bin .add (.reg 12) (.reg 13)).size + 1)) ≤ Assn.gc := by
        simp only [Expr.size]
        exact Assn.credits_le_gc (by omega)
      dsimp only [Q, multiEulerColorOSpec]
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of (2 * m + 1)
        (Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP (Assn.le_iSup_of headP
          (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP
            (Assn.le_iSup_of dictH (Assn.le_iSup_of col' le_rfl)))))))))) le_rfl)
      have hpost_pure : args = [2 * m + 1, eP, x.n, x.es.length, sP, x.sub.length, cP, headP,
          degP_ptr, vScrP, poolP, dictH] ∧
          (Outcome.returned (Δ + μ)).value = x.graph.maxDeg + x.graph.maxMult ∧
          dictCleanInv dictH K ds' ∧
          AgreeOutsideSub x.sub x.col col' ∧
          x.graph.IsPartialColoring (x.graph.maxDeg + x.graph.maxMult) (colOfList x.es.length col') ∧
          (x.graph.uncolored (colOfList x.es.length col')).card ≤ ceilDiv x.sub.length x.graph.maxDeg ∧
          (x.graph.maxDeg ≤ 2 → (x.graph.uncolored (colOfList x.es.length col')).card = 0) :=
        ⟨by simp [args, x, sub, m],
          by change Δ + μ = x.graph.maxDeg + x.graph.maxMult; rw [hG_eq],
          hDs,
          baseCaseRun_agreeOutside es (List.replicate m 0) (List.replicate n 0) sub,
          by change (subEdgeGraph es hloop sub).IsPartialColoring (x.graph.maxDeg + x.graph.maxMult) _; rw [hG_eq]; exact hbc.1.1,
          by change ((subEdgeGraph es hloop sub).uncolored (colOfList m col')).card ≤ _; rw [hbc.2]; exact Nat.zero_le _,
          fun _ => by change ((subEdgeGraph es hloop sub).uncolored (colOfList m col')).card = 0; exact hbc.2⟩
      have hpool_eq : x.poolLen cfg = L := by simp [EulerColorInput.poolLen, x, sub, L]
      rw [hpool_eq]
      calc $ (B₃ - ((Expr.bin .add (.reg 12) (.reg 13)).size + 1)) * H_after
          = H_after * $ (B₃ - ((Expr.bin .add (.reg 12) (.reg 13)).size + 1)) := mul_comm _ _
        _ ≤ (⌜_⌝ * H_after) * Assn.gc :=
            Assn.mul_le_mul_of_le (Assn.le_pure_mul hpost_pure le_rfl) hcr_gc
        _ = (⌜_⌝ * Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub *
            Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
            Assn.list degP_ptr (List.replicate x.n 0) *
            Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
            Assn.list poolP (List.replicate L 0)) * Assn.gc := by
              congr 1; dsimp only [H_after, x]; ac_rfl
    -- Combine into full `OTri` for `multiEulerColorProg`.
    have htri_full : OTri O w p
        (fun ρ ds => ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ B₀ * H_base)
        (multiEulerColorProg degP multP baseP prepP postP multiExtP self)
        Q := by
      unfold multiEulerColorProg
      refine OTri.cond hev_ctr (fun _ => ?_) (fun h => by omega)
      simp only [Expr.size]
      refine (OTri.seq htri_deg ?_ (fun v ρ ds => by
        rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => by cases h.1)).mono_pre fun ρ ds => ?_
      · refine (OTri.seq htri_mult ?_ (fun v ρ ds => by
          rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => by cases h.1)).mono_pre fun ρ ds => ?_
        · refine (OTri.cond hev_lt3 (fun _ => ?_) (fun h => by omega)).mono_pre fun ρ ds => by
            rw [mul_assoc]
            refine Assn.pure_mul_le.mpr fun h => ?_
            rw [mul_assoc]
            exact Assn.le_pure_mul ⟨h.2.1, h.2.2⟩ le_rfl
          simp only [Expr.size]
          refine (OTri.seq htri_base
            (htri_ret.mono_pre fun ρ ds => by
              rw [mul_assoc]
              refine Assn.pure_mul_le.mpr fun h => ?_
              rw [mul_assoc]
              exact Assn.le_pure_mul ⟨h.2.1, h.2.2⟩ le_rfl)
            (fun v ρ ds => by
              rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => by cases h.1)).mono_pre fun ρ ds => ?_
          have h1 : B₂ - (((1 + 1 + 1 : ℕ) : ℤ) + 1) = (1 : ℤ) + (B₂ - 4 - 1) := by push_cast; omega
          rw [mul_assoc (⌜ρ = ρ₂ ∧ ds = ds₀⌝), h1, ← Assn.credits_mul_credits,
            mul_assoc ($ (1 : ℤ)), mul_left_comm (⌜ρ = ρ₂ ∧ ds = ds₀⌝) ($ (1 : ℤ)),
            ← mul_assoc (⌜ρ = ρ₂ ∧ ds = ds₀⌝)]
        · rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun h => ?_
          have h1 : B₁ = (1 : ℤ) + (B₁ - 1) := by omega
          conv_lhs => rw [h1, ← Assn.credits_mul_credits, mul_assoc ($ (1 : ℤ))]
          rw [mul_assoc (⌜ρ = ρ₁ ∧ ds = ds₀⌝)]
          exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul ⟨h.2.1, h.2.2⟩ le_rfl)
      · have h1 : B₀ - (((1 : ℕ) : ℤ) + 1) = (1 : ℤ) + (B₀ - 2 - 1) := by push_cast; omega
        rw [mul_assoc (⌜ρ = ρ₀ ∧ ds = ds₀⌝), h1, ← Assn.credits_mul_credits,
          mul_assoc ($ (1 : ℤ)), mul_left_comm (⌜ρ = ρ₀ ∧ ds = ds₀⌝) ($ (1 : ℤ)),
          ← mul_assoc (⌜ρ = ρ₀ ∧ ds = ds₀⌝)]
    have hpre_base : (⌜st.regs = ρ₀ ∧ ds₀ = ds₀⌝ * $ B₀ * H_base) h (c + B₀) := by
      refine Assn.pure_credits_apply.mpr ⟨⟨hregs, rfl⟩, ?_⟩
      simpa only [add_sub_cancel_right] using hheap
    obtain ⟨o, st', ds', cost, h', c', hrun, hq, hd', hin', hok', hcost⟩ :=
      htri_full st ds₀ ω h hf (c + B₀) hpre_base hd hin hok hw
    have hQ_zc : Assn.ZeroCredit (Q o st'.regs ds') :=
      zeroCredit_multiEulerColorPost cfg K w x args ds₀ o.value ds'
    have hq0 : (Q o st'.regs ds' * Assn.gc) h' 0 := by
      obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hQ1, _⟩ := hq
      have hc1 : c₁ = 0 := hQ_zc h₁ c₁ hQ1
      exact ⟨h₁, h₂, 0, 0, hd₁₂, rfl, by omega, hc1 ▸ hQ1, by simp [Assn.gc]⟩
    have hc'_nn : 0 ≤ c' := by
      obtain ⟨h₁, h₂, c₁, c₂, _, _, rfl, hQ1, hgc2⟩ := hq
      have hc1 : c₁ = 0 := hQ_zc h₁ c₁ hQ1
      have hc2 : 0 ≤ c₂ := Assn.noDebt_gc h₂ c₂ hgc2
      omega
    have hend : OEndsAt O w p ω
        (multiEulerColorProg degP multP baseP prepP postP multiExtP self) Q st ds₀ hf cost :=
      ⟨o, st', ds', h', hrun, hq0, hd', hin', hok'⟩
    rw [costOfO_eq_nat_iff.mpr hend, Nat.cast_le]
    dsimp only [B₀] at hcost
    omega
  · -- Recursive case `3 ≤ Δ`
    intro hΔ3
    have hΔ_multi : multiMaxDegree (subgraphEdges es sub) = Δ := by
      have := subEdgeGraph_maxDeg (hloop := hloop) hnd hsub
      rw [← this]; exact congrArg EdgeGraph.maxDeg hG_eq
    have hΔ3' : 3 ≤ multiMaxDegree (subgraphEdges es sub) := by rwa [hΔ_multi]
    have htop := eulerTreeNodes_top_bounds hloop hsub cfg.hC4 hΔ3'
    have hD_top := eulerDetBound_top (Cnode := eulerDetCnode) hΔ3 hΔ_le_m
    have hne : NeZero (eulerTreeNodes es hloop sub).length := ⟨by omega⟩
    have hm_eq : sub.length = m := List.length_range
    dsimp only at htop
    rw [hΔ_multi, hm_eq] at htop
    have hT0_le : T₀ ≤ (eulerProgCeul cfg : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) := by
      have hD_R : (D : ℝ) ≤ ((6 * eulerDetCnode : ℕ) : ℝ) * (eulerExactDepth Δ : ℝ) * (m : ℝ) := by
        have hcast : ((6 * eulerDetCnode * eulerExactDepth Δ * m : ℕ) : ℝ) =
            ((6 * eulerDetCnode : ℕ) : ℝ) * (eulerExactDepth Δ : ℝ) * (m : ℝ) := by push_cast; ring
        rw [← hcast]
        exact_mod_cast hD_top
      exact eulerT0_le hΔ3 hD_R htop.2.2.2.2.1 htop.2.2.2.2.2
    refine ⟨hT0_le, fun δ hδ => ?_, fun hnm d => ?_⟩
    · have htail := W.lemma_10_4_tail_ennreal (m := m) cfg.hC4 hΔ3 htop.2.1 htop.2.2.1 htop.2.2.2.1 hδ
      simpa only [hm_eq, D, Sα, Sratio, T₀, x] using htail
    · have hwhp := W.lemma_A_10_whp_ennreal (C_eul := eulerProgCeul cfg) (C4 := cfg.C4)
        (n := n) (m := m) (Δ := Δ) (d := d) cfg.hC4 hΔ3 hΔ_le_m hnm
        htop.2.1 htop.2.2.1 htop.2.2.2.1
        (by simpa only [hm_eq, D, Sα, Sratio, T₀, x] using hT0_le)
      exact hwhp

end Vizing
