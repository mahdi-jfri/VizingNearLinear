module

public import Vizing.Sec3Top.ExtendBothProg
import Mathlib.Tactic.Ring

/-!
# Full combine step for Theorem 3.1 (`BipCombineProg`)

Combines the four phases of Theorem 3.1's combine step after the two recursive calls complete:
1. `bipPrepBaseProg` (shifts `sub₂`, finds the two least common colors, initializes and populates
   `bipBase` with `dropTwoColoring` and extracts matchings `U₁, U₂`),
2. `bipExtendBothProg` (probabilistically extends `bipBase` to `U₁` and `U₂'` via Lemma 3.2),
3. `bipTeardownProg` (writes back the full `dH`-coloring to `col`, clears `bipBase` and `locU/locV`,
   and restores the prefix of `work` to zeros),
4. `fill` (zeroes `pool[0 .. m' - 1]`).

Returns `work[0 .. bipWorkSize l32Cfg n m - 1]`, `deg[0 .. n - 1]`, and `pool[0 .. m' - 1]`
completely zeroed (`Assn.free`), with step cost
`bipCombineCost l32Cfg d' n m' = (80 * l32Cfg.C32 + 20000) * d' * m' * (Nat.log 2 (max n 2) + 1) ^ 3`
and failure probability `bipExtendBothErr d' n dH`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped ENNReal

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3

/-! ### 1. Pure helpers for workspace slicing and cost arithmetic -/

/-- Any subgraph of a bipartite edge list is bipartite. -/
theorem isBipartiteEdges_subgraph {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hbip : IsBipartiteEdges es) (hsub : ∀ e ∈ sub, e < es.length) :
    IsBipartiteEdges (subgraphEdges es sub) := by
  obtain ⟨f, hf⟩ := hbip
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < sub.length := by rw [subgraphEdges_length hsub] at hi; exact hi
  rw [subgraphEdges_getElem hsub hi']
  exact hf _ (List.getElem_mem (hsub _ (List.getElem_mem hi')))

/-- `work` buffer size used at a subproblem `(n, m', dH)` fits inside `bipWorkSize l32Cfg n m`. -/
theorem bipWork_slice_le (l32Cfg : Lemma32Cfg) {n m m' dH : ℕ}
    (hm' : m' ≤ m) (hdH2 : 2 ≤ dH) (hdHm : dH ≤ m') (hdH : dH ≤ n) :
    ((n + 7) + 4 * m' + bipBaseSpace n m' dH) + l32Cfg.scratchSize n m' dH ≤
      bipWorkSize l32Cfg n m := by
  have hbase : bipBaseSpace n m' dH ≤ bipBaseSpace n m n := by
    unfold bipBaseSpace
    have hnd : n * dH ≤ n * n := Nat.mul_le_mul_left n hdH
    omega
  have hscr : l32Cfg.scratchSize n m' dH ≤ l32Cfg.scratchBound n m :=
    l32Cfg.hscratch_le n m m' dH hm' hdH2 hdHm hdH
  unfold bipWorkSize
  omega

/-- Split `Assn.free work (bipWorkSize l32Cfg n m)` into the three slices used by `fPrepBase`,
`fExtBoth`'s `l32Scr`, and the untouched tail. -/
theorem free_split_bipWork (l32Cfg : Lemma32Cfg) {work n m m' dH : ℕ}
    (hm' : m' ≤ m) (hdH2 : 2 ≤ dH) (hdHm : dH ≤ m') (hdH : dH ≤ n) :
    let prepSz := (n + 7) + 4 * m' + bipBaseSpace n m' dH
    let scrSz := l32Cfg.scratchSize n m' dH
    Assn.free work (bipWorkSize l32Cfg n m) =
      Assn.free work prepSz *
      Assn.free (work + prepSz) scrSz *
      Assn.free (work + prepSz + scrSz) (bipWorkSize l32Cfg n m - prepSz - scrSz) := by
  intro prepSz scrSz
  have hle := bipWork_slice_le l32Cfg hm' hdH2 hdHm hdH
  have htot : bipWorkSize l32Cfg n m =
      prepSz + (scrSz + (bipWorkSize l32Cfg n m - prepSz - scrSz)) := by omega
  have h1 : Assn.free work (prepSz + (scrSz + (bipWorkSize l32Cfg n m - prepSz - scrSz))) =
      Assn.free work prepSz *
        Assn.free (work + prepSz) (scrSz + (bipWorkSize l32Cfg n m - prepSz - scrSz)) := by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have h2 : Assn.free (work + prepSz) (scrSz + (bipWorkSize l32Cfg n m - prepSz - scrSz)) =
      Assn.free (work + prepSz) scrSz *
        Assn.free (work + prepSz + scrSz) (bipWorkSize l32Cfg n m - prepSz - scrSz) := by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  conv_lhs => rw [htot]
  rw [h1, h2, ← mul_assoc]

/-- Cost budget of `bipCombineProg` at confidence `d' ≥ 1`. -/
def bipCombineCost (l32Cfg : Lemma32Cfg) (d' n m' : ℕ) : ℕ :=
  (80 * l32Cfg.C32 + 20000) * d' * m' * (Nat.log 2 (max n 2) + 1) ^ 3

theorem bipCombine_cost_le {l32Cfg : Lemma32Cfg} {d' n m' dH : ℕ}
    (hd' : 1 ≤ d') (hdH2 : 2 ≤ dH) (hdHm : dH ≤ m') :
    bipPrepBaseCost m' dH +
      bipExtendBothCost l32Cfg d' n m' +
      bipTeardownCost m' dH +
      (14 * m' + 10) + 100 ≤
    bipCombineCost l32Cfg d' n m' := by
  set L := Nat.log 2 (max n 2) + 1
  have hLdef : Nat.log 2 (max n 2) + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hm1 : 1 ≤ m' := by omega
  have h1_le_L3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
  have hm_le : m' ≤ d' * m' * L ^ 3 := by
    have h1 : m' * 1 ≤ m' * L ^ 3 := Nat.mul_le_mul_left m' h1_le_L3
    have h2 : 1 * (m' * L ^ 3) ≤ d' * (m' * L ^ 3) := Nat.mul_le_mul_right _ hd'
    nlinarith
  have hprep : bipPrepBaseCost m' dH ≤ 6300 * m' := by unfold bipPrepBaseCost; omega
  have htd : bipTeardownCost m' dH ≤ 4200 * m' := by unfold bipTeardownCost; omega
  have hextra : 6300 * m' + 4200 * m' + (14 * m' + 10) + 100 ≤ 11500 * (d' * m' * L ^ 3) := by
    nlinarith
  unfold bipExtendBothCost bipCombineCost
  rw [hLdef]
  have hrhs : (80 * l32Cfg.C32 + 20000) * d' * m' * L ^ 3 =
      (80 * l32Cfg.C32 + 8500) * d' * m' * L ^ 3 + 11500 * (d' * m' * L ^ 3) := by ring
  linarith

/-! ### 2. `bipCombineProg` and its probabilistic specification -/

/-- Full combine step of Theorem 3.1: prepares `bipBase` and `U₁, U₂`, extends to both matchings
via `fExtBoth`, writes back and tears down `bipBase`, and zeroes `pool[0 .. m' - 1]`. -/
wram_def bipCombineProg (fPrepBase fExtBoth fTeardown fFill : ℕ)
    (edges, n, pool, m1, m', d1, dH, col, deg, work) {
  r := fPrepBase(edges, n, pool, m1, m', d1, dH, col, deg, work)
  r := fExtBoth(n, m', dH, work)
  r := fTeardown(n, pool, m', dH, col, work)
  r := fFill(pool, m', 0)
  return 0
}

/-- Bundled input for `bipCombineSpec`. -/
structure BipCombineInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  sub : List ℕ
  m1 : ℕ
  d1 : ℕ
  dH : ℕ
  col : List ℕ

/-- Specification of `bipCombineProg`. -/
def bipCombineSpec (l32Cfg : Lemma32Cfg) (w : ℕ) : Spec BipCombineInput where
  pre x args :=
    ⨆ (eP : ℕ) (poolP : ℕ) (colP : ℕ) (degP : ℕ) (work : ℕ),
      ⌜args = [eP, x.n, poolP, x.m1, x.sub.length, x.d1, x.dH, colP, degP, work] ∧
        IsBipartiteEdges x.es ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.sub.Nodup ∧ x.m1 ≤ x.sub.length ∧ x.sub.length ≤ x.es.length ∧
        x.col.length = x.es.length ∧
        2 ≤ x.dH ∧ x.dH ≤ x.n ∧ x.dH ≤ x.sub.length ∧ 2 * x.d1 ≤ x.dH + 2 ∧
        (subEdgeGraph x.es x.hloop x.sub).maxDeg ≤ x.dH ∧
        (subEdgeGraph x.es x.hloop (x.sub.take x.m1)).IsFullColoring x.d1
          (colOfList x.es.length x.col) ∧
        (subEdgeGraph x.es x.hloop (x.sub.drop x.m1)).IsFullColoring x.d1
          (colOfList x.es.length x.col) ∧
        poolP + x.sub.length < 2 ^ w ∧
        work + bipWorkSize l32Cfg x.n x.es.length < 2 ^ w ∧
        l32Cfg.wordBound x.n x.sub.length x.dH < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list poolP x.sub *
      Assn.list colP x.col *
      Assn.free degP x.n *
      Assn.free work (bipWorkSize l32Cfg x.n x.es.length)
  post x args r :=
    ⨆ (eP : ℕ) (poolP : ℕ) (colP : ℕ) (degP : ℕ) (work : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, poolP, x.m1, x.sub.length, x.d1, x.dH, colP, degP, work] ∧ r = 0 ∧
        AgreeOutsideSub x.sub x.col col' ∧
        (subEdgeGraph x.es x.hloop x.sub).IsFullColoring x.dH
          (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.free poolP x.sub.length *
      Assn.list colP col' *
      Assn.free degP x.n *
      Assn.free work (bipWorkSize l32Cfg x.n x.es.length)

theorem bipCombineProg_meetsP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {f fPrepBase fExtBoth fTeardown fFill : ℕ}
    (hp : p.procs[f]? = some (bipCombineProg fPrepBase fExtBoth fTeardown fFill))
    {d' : ℕ} (hd' : 1 ≤ d')
    (hPrep : Meets w p fPrepBase ((bipPrepBaseSpec w).withCost fun x _ =>
      bipPrepBaseCost x.2.2.1.length x.2.2.2.2.2.1))
    (hExt : MeetsP w p fExtBoth
      ((bipExtendBothSpec l32Cfg w).withCost fun x _ =>
        bipExtendBothCost l32Cfg d' x.n x.m')
      (fun x _ => bipExtendBothErr d' x.n x.dH))
    (hTd : Meets w p fTeardown ((bipTeardownSpec w).withCost fun x _ =>
      bipTeardownCost x.2.1.length x.2.2.2.1))
    (hFill : Meets w p fFill ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsP w p f
      ((bipCombineSpec l32Cfg w).withCost fun x _ =>
        bipCombineCost l32Cfg d' x.n x.sub.length)
      (fun x _ => bipExtendBothErr d' x.n x.dH) := by
  refine ⟨bipCombineProg fPrepBase fExtBoth fTeardown fFill, hp, fun x args => ?_⟩
  rcases x with ⟨n, es, hloop, sub, m1, d1, dH, col⟩
  set m' := sub.length
  set C0 := bipCombineCost l32Cfg d' n m'
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (eP : ℕ) (poolP : ℕ) (colP : ℕ) (degP : ℕ) (work : ℕ),
      ⌜args = [eP, n, poolP, m1, m', d1, dH, colP, degP, work] ∧
        IsBipartiteEdges es ∧ (∀ e ∈ sub, e < es.length) ∧
        sub.Nodup ∧ m1 ≤ m' ∧ m' ≤ es.length ∧ col.length = es.length ∧
        2 ≤ dH ∧ dH ≤ n ∧ dH ≤ m' ∧ 2 * d1 ≤ dH + 2 ∧
        (subEdgeGraph es hloop sub).maxDeg ≤ dH ∧
        (subEdgeGraph es hloop (sub.take m1)).IsFullColoring d1 (colOfList es.length col) ∧
        (subEdgeGraph es hloop (sub.drop m1)).IsFullColoring d1 (colOfList es.length col) ∧
        poolP + m' < 2 ^ w ∧
        work + bipWorkSize l32Cfg n es.length < 2 ^ w ∧
        l32Cfg.wordBound n m' dH < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ C0 *
        (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
          Assn.list colP col * Assn.free degP n *
          Assn.free work (bipWorkSize l32Cfg n es.length))))
    ?_ fun ρ => by
      simp only [Spec.withCost, bipCombineSpec, Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun eP => iSup_le fun poolP => iSup_le fun colP => iSup_le fun degP =>
        iSup_le fun work => ?_
      refine Assn.le_iSup_of eP (Assn.le_iSup_of poolP (Assn.le_iSup_of colP
        (Assn.le_iSup_of degP (Assn.le_iSup_of work ?_))))
      dsimp only [C0, m']
      sep_entail
  refine TriP.exists_pre fun eP => TriP.exists_pre fun poolP => TriP.exists_pre fun colP =>
    TriP.exists_pre fun degP => TriP.exists_pre fun work => ?_
  refine TriP.pure_pre fun ⟨hargs, hbip, hsub, hnd, hm1, hm'_le, hcolL, hdH2, hdHn, hdHm, hd12,
      hmax_sub, hfull1, hfull2, hpoolw, hworkw, hwb⟩ => ?_
  subst hargs
  set prepSz := (n + 7) + 4 * m' + bipBaseSpace n m' dH
  set scrSz := l32Cfg.scratchSize n m' dH
  set tailSz := bipWorkSize l32Cfg n es.length - prepSz - scrSz
  have hslice_le := bipWork_slice_le l32Cfg hm'_le hdH2 hdHm hdHn
  have hprep_lt : work + prepSz < 2 ^ w := by omega
  have hmax_loc : (localEdgeGraph es hloop sub hsub).maxDeg ≤ dH := by
    rw [localEdgeGraph_maxDeg es hloop sub hsub, ← subEdgeGraph_maxDeg hnd hsub]
    exact hmax_sub
  have hbip_loc : (localEdgeGraph es hloop sub hsub).toSimpleGraph.IsBipartite :=
    localEdgeGraph_isBipartite (isBipartiteEdges_subgraph hbip hsub)
  set ρ₀ := argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work]
  set FTail : Assn := Assn.free (work + prepSz + scrSz) tailSz
  set FScr : Assn := Assn.free (work + prepSz) scrSz
  -- 1. `r := fPrepBase(edges, n, pool, m1, m', d1, dH, col, deg, work)`
  refine TriP.mono_pre
    (P := fun ρ => ⌜ρ = ρ₀⌝ * $ ((C0 : ℤ) - (bipPrepBaseCost m' dH : ℤ)) *
      (((bipPrepBaseSpec w).withCost fun x _ =>
          bipPrepBaseCost x.2.2.1.length x.2.2.2.2.2.1).pre
          ⟨n, es, sub, m1, d1, dH, col⟩ [eP, n, poolP, m1, m', d1, dH, colP, degP, work] *
        (FScr * FTail)))
    ?_ fun ρ => by
      rw [free_split_bipWork l32Cfg hm'_le hdH2 hdHm hdHn]
      simp only [Spec.withCost, bipPrepBaseSpec, FScr, FTail, Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of eP (Assn.le_iSup_of poolP (Assn.le_iSup_of colP
        (Assn.le_iSup_of degP (Assn.le_iSup_of work ?_))))
      sep_entail
      · dsimp only [m']; omega
      · exact ⟨hloop, hsub, hnd, hm1, hcolL, hdH2, hdHn, hd12, hmax_loc, hfull1, hfull2,
          hpoolw, hprep_lt⟩
  refine triP_seq_det_call hPrep (r := 10)
    (args := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8, .reg 9])
    (x := ⟨n, es, sub, m1, d1, dH, col⟩)
    (vs := [eP, n, poolP, m1, m', d1, dH, colP, degP, work])
    (ρ := ρ₀) (c := (C0 : ℤ) - (bipPrepBaseCost m' dH : ℤ))
    (F := FScr * FTail)
    (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
                (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
                    (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl)
                      (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl) EvalsArgs.nil))))))))))
    fun v1 => ?_
  have hρ₁_eq : Function.update ρ₀ 10 v1 =
      argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v1] :=
    update_argRegs_snoc [eP, n, poolP, m1, m', d1, dH, colP, degP, work] rfl v1
  simp only [hρ₁_eq]
  set ρ₁ := argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v1]
  set c₁ : ℤ := (C0 : ℤ) - (bipPrepBaseCost m' dH : ℤ) -
    ((argsSize [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8, .reg 9] : ℤ) + 2)
  -- Unpack `bipPrepBaseSpec.post` and call `fExtBoth(n, m', dH, work)`
  set locU := work + n + 7
  set locV := locU + m'
  set u1Buf := locU + 2 * m'
  set u2Buf := locU + 3 * m'
  set baseH := locU + 4 * m'
  set cfg := BipBaseCfg.sequential baseH n m' dH locU locV
  have hscr_addr : baseH + bipBaseSpace n m' dH = work + prepSz := by
    simp only [baseH, locU, prepSz]; omega
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (col1 : List ℕ) (χ₀ : Fin m' → Option ℕ) (u1L : List ℕ) (u2L : List ℕ),
      ⌜AgreeOutsideSub sub col col1⌝ *
      (⌜ρ = ρ₁⌝ * $ (c₁ - (bipExtendBothCost l32Cfg d' n m' : ℤ)) *
        (((bipExtendBothSpec l32Cfg w).withCost fun x _ =>
            bipExtendBothCost l32Cfg d' x.n x.m').pre
            ⟨n, m', dH, localEdgeGraph es hloop sub hsub, χ₀, u1L, u2L⟩ [n, m', dH, work] *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
            Assn.list colP col1 * Assn.free degP n *
            Assn.free (work + 2) (n + 5) * FTail))))
    ?_ fun ρ => ?_
  swap
  · simp only [Spec.withCost, bipPrepBaseSpec, bipExtendBothSpec]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (eP_1 : ℕ) (poolP_1 : ℕ) (colP_1 : ℕ) (degP_1 : ℕ) (work_1 : ℕ)
        (col1 : List ℕ) (χ₀ : Fin m' → Option ℕ) (u1L : List ℕ) (u2L : List ℕ)
        (hloop_1 : IsLoopless es) (hsub_1 : ∀ e ∈ sub, e < es.length),
        ⌜[eP, n, poolP, m1, m', d1, dH, colP, degP, work] =
              [eP_1, n, poolP_1, m1, m', d1, dH, colP_1, degP_1, work_1] ∧
            v1 = 0 ∧ AgreeOutsideSub sub col col1 ∧
            u1L.length ≤ m' / dH ∧ u2L.length ≤ m' / dH ∧
            u1L.length ≤ m' ∧ u2L.length ≤ m' ∧
            u1L.Nodup ∧ u2L.Nodup ∧
            (∀ x ∈ u1L, x < m') ∧ (∀ x ∈ u2L, x < m') ∧
            (localEdgeGraph es hloop_1 sub hsub_1).IsMatching (edgeFinsetOfList m' u1L) ∧
            (localEdgeGraph es hloop_1 sub hsub_1).IsMatching (edgeFinsetOfList m' u2L) ∧
            ∀ e : Fin m', χ₀ e = none ↔
              e ∈ edgeFinsetOfList m' u1L ∨ e ∈ edgeFinsetOfList m' u2L⌝ *
        Assn.list eP_1 (edgeCells (toNatEdges es)) *
        Assn.list poolP_1 sub * Assn.list colP_1 col1 *
        Assn.free degP_1 n *
        (work_1 ↦ u1L.length) * (work_1 + 1 ↦ u2L.length) *
        Assn.free (work_1 + 2) (n + 5) *
        Assn.list (work_1 + n + 7 + 2 * m') (u1L ++ List.replicate (m' - u1L.length) 0) *
        Assn.list (work_1 + n + 7 + 3 * m') (u2L ++ List.replicate (m' - u2L.length) 0) *
        bipBase (work_1 + n + 7 + 4 * m')
          (BipBaseCfg.sequential (work_1 + n + 7 + 4 * m') n m' dH (work_1 + n + 7)
            (work_1 + n + 7 + m')) (localEdgeGraph es hloop_1 sub hsub_1) χ₀ *
        (FScr * FTail)) h0 (c0 - c₁) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨eP_1, poolP_1, colP_1, degP_1, work_1, col1, χ₀, u1L, u2L, hloop_1, hsub_1, hx''⟩ := by
      simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, _, hagree1, hu1d, hu2d, hu1l, hu2l, hnd1, hnd2, hlt1, hlt2,
        hm1', hm2', huncol⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, _, rfl, _, _, _, _, rfl, rfl, rfl⟩ := heqs
    refine (Assn.iSup_apply _ _ _).mpr ⟨col1, (Assn.iSup_apply _ _ _).mpr ⟨χ₀,
      (Assn.iSup_apply _ _ _).mpr ⟨u1L, (Assn.iSup_apply _ _ _).mpr ⟨u2L,
        Assn.pure_mul_apply.mpr ⟨hagree1, ?_⟩⟩⟩⟩⟩
    have hle :
        Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
          Assn.list colP col1 * Assn.free degP n *
          (work ↦ u1L.length) * (work + 1 ↦ u2L.length) *
          Assn.free (work + 2) (n + 5) *
          Assn.list u1Buf (u1L ++ List.replicate (m' - u1L.length) 0) *
          Assn.list u2Buf (u2L ++ List.replicate (m' - u2L.length) 0) *
          bipBase baseH cfg (localEdgeGraph es hloop sub hsub) χ₀ *
          (FScr * FTail) ≤
        $ (-c₁) * (⌜ρ₁ = ρ₁⌝ * $ (c₁ - (bipExtendBothCost l32Cfg d' n m' : ℤ)) *
          ((⨆ (work_1 : ℕ),
              ⌜[n, m', dH, work] = [n, m', dH, work_1] ∧
                (localEdgeGraph es hloop sub hsub).toSimpleGraph.IsBipartite ∧
                2 ≤ dH ∧ dH ≤ m' ∧ u1L.length ≤ m' / dH ∧ u2L.length ≤ m' / dH ∧
                u1L.length ≤ m' ∧ u2L.length ≤ m' ∧ u1L.Nodup ∧ u2L.Nodup ∧
                (∀ e ∈ u1L, e < m') ∧ (∀ e ∈ u2L, e < m') ∧
                (localEdgeGraph es hloop sub hsub).IsMatching (edgeFinsetOfList m' u1L) ∧
                (localEdgeGraph es hloop sub hsub).IsMatching (edgeFinsetOfList m' u2L) ∧
                (∀ e : Fin m', χ₀ e = none ↔
                  e ∈ edgeFinsetOfList m' u1L ∨ e ∈ edgeFinsetOfList m' u2L) ∧
                work_1 + ((n + 7) + 4 * m' + bipBaseSpace n m' dH) < 2 ^ w ∧
                l32Cfg.wordBound n m' dH < 2 ^ w⌝ *
              (work_1 ↦ u1L.length) * (work_1 + 1 ↦ u2L.length) *
              Assn.list (work_1 + n + 7 + 2 * m') (u1L ++ List.replicate (m' - u1L.length) 0) *
              Assn.list (work_1 + n + 7 + 3 * m') (u2L ++ List.replicate (m' - u2L.length) 0) *
              bipBase (work_1 + n + 7 + 4 * m')
                (BipBaseCfg.sequential (work_1 + n + 7 + 4 * m') n m' dH
                  (work_1 + n + 7) (work_1 + n + 7 + m'))
                (localEdgeGraph es hloop sub hsub) χ₀ *
              Assn.free (work_1 + n + 7 + 4 * m' + bipBaseSpace n m' dH)
                (l32Cfg.scratchSize n m' dH)) *
            $ (bipExtendBothCost l32Cfg d' n m') *
            (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
              Assn.list colP col1 * Assn.free degP n *
              Assn.free (work + 2) (n + 5) * FTail))) := by
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of work ?_
      rw [show work + n + 7 + 4 * m' + bipBaseSpace n m' dH = work + prepSz by
            simp only [prepSz]; omega]
      simp only [FScr, u1Buf, u2Buf, baseH, cfg, locU, locV, scrSz]
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply, show c0 - c₁ - -c₁ = c0 by ring] at hres
    exact hres
  refine TriP.exists_pre fun col1 => TriP.exists_pre fun χ₀ =>
    TriP.exists_pre fun u1L => TriP.exists_pre fun u2L => TriP.pure_pre fun hagree1 => ?_
  -- 2. `r := fExtBoth(n, m', dH, work)`
  refine (triP_seq_call hExt (r := 10) (args := [.reg 1, .reg 4, .reg 6, .reg 9])
    (x := ⟨n, m', dH, localEdgeGraph es hloop sub hsub, χ₀, u1L, u2L⟩)
    (vs := [n, m', dH, work])
    (ρ := ρ₁) (c := c₁ - (bipExtendBothCost l32Cfg d' n m' : ℤ))
    (F := Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
      Assn.list colP col1 * Assn.free degP n * Assn.free (work + 2) (n + 5) * FTail)
    (δ₂ := 0)
    (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl) EvalsArgs.nil))))
    fun v2 => ?_).mono_bound (by rw [add_zero])
  have hρ₂_eq : Function.update ρ₁ 10 v2 =
      argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v2] :=
    update_argRegs_set [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v1] (k := 10) (by simp) v2
  simp only [hρ₂_eq]
  set ρ₂ := argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v2]
  set c₂ : ℤ := c₁ - (bipExtendBothCost l32Cfg d' n m' : ℤ) -
    ((argsSize [.reg 1, .reg 4, .reg 6, .reg 9] : ℤ) + 2)
  have hcol1L : col1.length = es.length := hagree1.1.symm.trans hcolL
  -- Unpack `χ₂` and call `fTeardown(n, pool, m', dH, col, work)`
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (χ₂ : Fin m' → Option ℕ),
      ⌜ρ = ρ₂⌝ * $ (c₂ - (bipTeardownCost m' dH : ℤ)) *
        (((bipTeardownSpec w).withCost fun x _ => bipTeardownCost x.2.1.length x.2.2.2.1).pre
            ⟨n, sub, es, dH, col1, χ₂, u1L.length, u2L.length⟩ [n, poolP, m', dH, colP, work] *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.free degP n * FScr * FTail)))
    ?_ fun ρ => ?_
  swap
  · simp only [Spec.withCost, bipExtendBothSpec, bipTeardownSpec]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (work_1 : ℕ) (χ₂ : Fin m' → Option ℕ),
        ⌜[n, m', dH, work] = [n, m', dH, work_1] ∧ v2 = 0 ∧
          (localEdgeGraph es hloop sub hsub).IsFullColoring dH χ₂⌝ *
        (work_1 ↦ u1L.length) * (work_1 + 1 ↦ u2L.length) *
        Assn.free (work_1 + n + 7 + 2 * m') m' * Assn.free (work_1 + n + 7 + 3 * m') m' *
        bipBase (work_1 + n + 7 + 4 * m')
          (BipBaseCfg.sequential (work_1 + n + 7 + 4 * m') n m' dH
            (work_1 + n + 7) (work_1 + n + 7 + m'))
          (localEdgeGraph es hloop sub hsub) χ₂ *
        Assn.free (work_1 + n + 7 + 4 * m' + bipBaseSpace n m' dH) scrSz *
        (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
          Assn.list colP col1 * Assn.free degP n * Assn.free (work + 2) (n + 5) * FTail))
        h0 (c0 - c₂) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨work_1, χ₂, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, _, hfull2'⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨_, _, _, rfl⟩ := heqs
    refine (Assn.iSup_apply _ _ _).mpr ⟨χ₂, ?_⟩
    have hle :
        (work ↦ u1L.length) * (work + 1 ↦ u2L.length) *
          Assn.free u1Buf m' * Assn.free u2Buf m' *
          bipBase baseH cfg (localEdgeGraph es hloop sub hsub) χ₂ *
          Assn.free (baseH + bipBaseSpace n m' dH) scrSz *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub *
            Assn.list colP col1 * Assn.free degP n * Assn.free (work + 2) (n + 5) * FTail) ≤
        $ (-c₂) * (⌜ρ₂ = ρ₂⌝ * $ (c₂ - (bipTeardownCost m' dH : ℤ)) *
          ((⨆ (subP_1 : ℕ) (colP_1 : ℕ) (work_1 : ℕ) (hloop_1 : IsLoopless es)
              (hsub_1 : ∀ e ∈ sub, e < es.length),
              ⌜[n, poolP, m', dH, colP, work] = [n, subP_1, m', dH, colP_1, work_1] ∧
                sub.Nodup ∧ col1.length = es.length ∧
                (localEdgeGraph es hloop_1 sub hsub_1).IsFullColoring dH χ₂ ∧
                work_1 + ((n + 7) + 4 * m' + bipBaseSpace n m' dH) < 2 ^ w⌝ *
              Assn.list subP_1 sub * Assn.list colP_1 col1 *
              (work_1 ↦ u1L.length) * (work_1 + 1 ↦ u2L.length) *
              Assn.free (work_1 + 2) (n + 5) *
              Assn.free (work_1 + n + 7 + 2 * m') m' * Assn.free (work_1 + n + 7 + 3 * m') m' *
              bipBase (work_1 + n + 7 + 4 * m')
                (BipBaseCfg.sequential (work_1 + n + 7 + 4 * m') n m' dH
                  (work_1 + n + 7) (work_1 + n + 7 + m'))
                (localEdgeGraph es hloop_1 sub hsub_1) χ₂) *
            $ (bipTeardownCost m' dH) *
            (Assn.list eP (edgeCells (toNatEdges es)) * Assn.free degP n * FScr * FTail))) := by
      rw [hscr_addr]
      simp only [FScr, Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of poolP (Assn.le_iSup_of colP (Assn.le_iSup_of work
        (Assn.le_iSup_of hloop (Assn.le_iSup_of hsub ?_))))
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply, show c0 - c₂ - -c₂ = c0 by ring] at hres
    exact hres
  refine TriP.exists_pre fun χ₂ => ?_
  -- 3. `r := fTeardown(n, pool, m', dH, col, work)`
  refine triP_seq_det_call hTd (r := 10) (args := [.reg 1, .reg 2, .reg 4, .reg 6, .reg 7, .reg 9])
    (x := ⟨n, sub, es, dH, col1, χ₂, u1L.length, u2L.length⟩)
    (vs := [n, poolP, m', dH, colP, work])
    (ρ := ρ₂) (c := c₂ - (bipTeardownCost m' dH : ℤ))
    (F := Assn.list eP (edgeCells (toNatEdges es)) * Assn.free degP n * FScr * FTail)
    (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl) EvalsArgs.nil))))))
    fun v3 => ?_
  have hρ₃_eq : Function.update ρ₂ 10 v3 =
      argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v3] :=
    update_argRegs_set [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v2] (k := 10) (by simp) v3
  simp only [hρ₃_eq]
  set ρ₃ := argRegs [eP, n, poolP, m1, m', d1, dH, colP, degP, work, v3]
  set c₃ : ℤ := c₂ - (bipTeardownCost m' dH : ℤ) -
    ((argsSize [.reg 1, .reg 2, .reg 4, .reg 6, .reg 7, .reg 9] : ℤ) + 2)
  -- Unpack `col2` and call `fFill(pool, m', 0)`
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (col2 : List ℕ),
      ⌜AgreeOutsideSub sub col1 col2 ∧
        (subEdgeGraph es hloop sub).IsFullColoring dH (colOfList es.length col2)⌝ *
      (⌜ρ = ρ₃⌝ * $ (c₃ - ((14 * m' + 10 : ℕ) : ℤ)) *
        (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).pre ⟨sub, 0⟩ [poolP, m', 0] *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list colP col2 *
            Assn.free degP n * Assn.free work (bipWorkSize l32Cfg n es.length)))))
    ?_ fun ρ => ?_
  swap
  · simp only [Spec.withCost, bipTeardownSpec, fillSpec]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (subP_1 : ℕ) (colP_1 : ℕ) (work_1 : ℕ) (col2 : List ℕ),
        ⌜[n, poolP, m', dH, colP, work] = [n, subP_1, m', dH, colP_1, work_1] ∧
          v3 = 0 ∧ AgreeOutsideSub sub col1 col2 ∧
          ∀ (hloop' : IsLoopless es),
            (subEdgeGraph es hloop' sub).IsFullColoring dH (colOfList es.length col2)⌝ *
        Assn.list subP_1 sub * Assn.list colP_1 col2 *
        Assn.free work_1 prepSz *
        (Assn.list eP (edgeCells (toNatEdges es)) * Assn.free degP n * FScr * FTail))
        h0 (c0 - c₃) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨subP_1, colP_1, work_1, col2, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, _, hagree2, hfull_all⟩, hmem⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨_, rfl, _, _, rfl, rfl⟩ := heqs
    refine (Assn.iSup_apply _ _ _).mpr ⟨col2,
      Assn.pure_mul_apply.mpr ⟨⟨hagree2, hfull_all hloop⟩, ?_⟩⟩
    have hreass := (free_split_bipWork l32Cfg (work := work) hm'_le hdH2 hdHm hdHn).symm
    have hle :
        Assn.list poolP sub * Assn.list colP col2 * Assn.free work prepSz *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.free degP n * FScr * FTail) ≤
        $ (-c₃) * (⌜ρ₃ = ρ₃⌝ * $ (c₃ - ((14 * m' + 10 : ℕ) : ℤ)) *
          ((⨆ (a : ℕ), ⌜[poolP, m', 0] = [a, sub.length, 0] ∧ 1 < 2 ^ w⌝ *
              Assn.list a sub) *
            $ ((14 * sub.length + 10 : ℕ) : ℤ) *
            (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list colP col2 *
              Assn.free degP n * Assn.free work (bipWorkSize l32Cfg n es.length)))) := by
      rw [← hreass]
      simp only [FScr, FTail, Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of poolP ?_
      dsimp only [m']
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply, show c0 - c₃ - -c₃ = c0 by ring] at hres
    exact hres
  refine TriP.exists_pre fun col2 => TriP.pure_pre fun ⟨hagree2, hfull_final⟩ => ?_
  -- 4. `r := fFill(pool, m', 0)`, then `return 0`
  refine triP_seq_det_call hFill (r := 10) (args := [.reg 2, .reg 4, .const 0])
    (x := ⟨sub, 0⟩) (vs := [poolP, m', 0])
    (ρ := ρ₃) (c := c₃ - ((14 * m' + 10 : ℕ) : ℤ))
    (F := Assn.list eP (edgeCells (toNatEdges es)) * Assn.list colP col2 *
      Assn.free degP n * Assn.free work (bipWorkSize l32Cfg n es.length))
    (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
        (EvalsArgs.cons (EvalsTo.const (show 0 < 2 ^ w by omega)) EvalsArgs.nil)))
    fun v4 => ?_
  have hcost_ok := bipCombine_cost_le (l32Cfg := l32Cfg) (n := n) hd' hdH2 hdHm
  refine triP_ret_const (v := 0) (by omega) ?_
  simp only [Spec.withCost, fillSpec, bipCombineSpec, Outcome.value, Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun a => ?_
  refine Assn.le_iSup_of eP (Assn.le_iSup_of poolP (Assn.le_iSup_of colP
    (Assn.le_iSup_of degP (Assn.le_iSup_of work (Assn.le_iSup_of col2 ?_)))))
  intro h0 c0 hx
  have hx1 := Assn.credits_mul_apply.mp hx
  obtain ⟨⟨heqs, _⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx1)
  simp only [List.cons.injEq, and_true] at heqs
  obtain ⟨rfl, _, _⟩ := heqs
  have hagree_tot : AgreeOutsideSub sub col col2 := AgreeOutsideSub.trans hagree1 hagree2
  have hc_rem : c₃ - ((14 * m' + 10 : ℕ) : ℤ) -
      ((argsSize [.reg 2, .reg 4, .const 0] : ℤ) + 2) - 2 =
      (C0 : ℤ) - (bipPrepBaseCost m' dH : ℤ) - (bipExtendBothCost l32Cfg d' n m' : ℤ) -
      (bipTeardownCost m' dH : ℤ) - ((14 * m' + 10 : ℕ) : ℤ) - 33 := by
    simp only [c₃, c₂, c₁, argsSize, Expr.size]; ring
  have hfin :
      $ (c₃ - ((14 * m' + 10 : ℕ) : ℤ) -
          ((argsSize [.reg 2, .reg 4, .const 0] : ℤ) + 2) - 2) *
        (Assn.list poolP (List.replicate m' 0) *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list colP col2 *
            Assn.free degP n * Assn.free work (bipWorkSize l32Cfg n es.length))) ≤
      (⌜[eP, n, poolP, m1, m', d1, dH, colP, degP, work] =
            [eP, n, poolP, m1, sub.length, d1, dH, colP, degP, work] ∧
          0 = 0 ∧ AgreeOutsideSub sub col col2 ∧
          (subEdgeGraph es hloop sub).IsFullColoring dH (colOfList es.length col2)⌝ *
        Assn.list eP (edgeCells (toNatEdges es)) *
        Assn.free poolP sub.length *
        Assn.list colP col2 *
        Assn.free degP n *
        Assn.free work (bipWorkSize l32Cfg n es.length)) * Assn.gc := by
    rw [hc_rem]
    change _ ≤ (_ * Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list poolP (List.replicate sub.length 0) * Assn.list colP col2 *
      Assn.free degP n * Assn.free work (bipWorkSize l32Cfg n es.length)) * Assn.gc
    dsimp only [m']
    sep_entail
    dsimp only [C0, m'] at hcost_ok ⊢; omega
  simpa only [eq_self_iff_true] using hfin h0 c0 (Assn.credits_mul_apply.mpr
    (by simpa only [mul_assoc] using hmem))

end Sec3Top

end Vizing
