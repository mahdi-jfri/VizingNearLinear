module

public import Vizing.AppCProg.ProbHelpers
public import Vizing.MSVAProg.Module
public import Vizing.Graph.IncidenceProg
public import Vizing.DS.IdxSetBasic
public import Vizing.SmallDelta.VizingPerEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MSVA Case 2 setup and wrapper procedures for Lemma C.4

Bridges the raw edge/color array representation (`edgeCells`, `col`) of Corollary C.1 to the
hashmap-free MSVA Case 2 program `msvaLemmaC4Case2` (`Vizing/MSVAProg/Module.lean`):

* `colList_colOfList` & `colOfList_colList_of_partial`: exact round-trip lemmas between `col : List ℕ`
  and `φ : Fin m → Option ℕ`.
* `buildUncolIdxSetProg` (`MeetsPriv`, `O(m + 1)`): initializes an `idxSet` at `uncolP` of universe
  `m` and inserts every uncolored edge index `i` with `col[i] = 0`.
* `msvaCase2SetupProg` (`MeetsPriv`, `O(m + 1)`): partitions `arenaP` into `(headP, nextP, degTmpP,
  actTmpP, infoTmpP, uncolP, msvaScrP)`, runs `incBuild` (`GraphInc es head next`), and runs
  `buildUncolIdxSetProg`.
* `msvaCase2CallProg` & `msvaCase2WrapProg`: computes `ell = msvaPow2Param Δ`, `maxCap = msvaIterCutoff m 1`,
  computes all 14 contiguous scratch pointers inside `msvaScrP`, and calls `msvaLemmaC4Case2`.
* `msvaCase2WrapProg_omeetsP`: proves `OMeetsP` under any oracle `O` (preserving `ds' = ds`) for
  every `d : ℕ` with budget `O_d(m + 1)` and failure probability `≤ ((max n 2) ^ (d + 3))⁻¹`
  directly from `msvaMod_lemmaC4Case2_tailOracle` with `C_lam = 3`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA Vizing.MSVAProg MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-! ### 1. Coloring array bridges (`colList` ↔ `colOfList`) -/

/-- For any list `col` of length `m`, `colList (colOfList m col) = col`. -/
theorem colList_colOfList {m : ℕ} {col : List ℕ} (hlen : col.length = m) :
    colList (colOfList m col) = col := by
  refine List.ext_getElem (by simp [colList, hlen]) fun i hi₁ hi₂ => ?_
  simp only [colList, List.getElem_ofFn, colOfList]
  have hget : col.getD i 0 = col[i]'hi₂ := List.getD_eq_getElem col 0 hi₂
  rw [hget]
  split_ifs with h0
  · exact h0.symm
  · rfl

/-- For any partial `κ`-coloring `φ` (so all assigned colors are `≥ 1`),
`colOfList m (colList φ) = φ`. -/
theorem colOfList_colList_of_partial {n κ : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {φ : Fin es.length → Option ℕ}
    (hpart : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ) :
    colOfList es.length (colList φ) = φ := by
  funext e
  simp only [colOfList]
  have hget : (colList φ).getD e.val 0 = (φ e).getD 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [colList, e.isLt])]
    simp [colList]
  rw [hget]
  cases hφe : φ e with
  | none => simp
  | some c =>
    have hc1 : 1 ≤ c := (hpart.1 e (Finset.mem_univ e) c hφe).1
    have hne : c ≠ 0 := by omega
    simp [hne]

/-- Prefix finset of uncolored edge indices `< k`. -/
def uncolIdxPrefix (col : List ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i => col.getD i 0 = 0

theorem uncolIdxPrefix_zero (col : List ℕ) : uncolIdxPrefix col 0 = ∅ := by
  simp [uncolIdxPrefix]

theorem uncolIdxPrefix_succ (col : List ℕ) (i : ℕ) :
    uncolIdxPrefix col (i + 1) =
      if col.getD i 0 = 0 then insert i (uncolIdxPrefix col i) else uncolIdxPrefix col i := by
  ext x
  split_ifs with h0
  · simp only [uncolIdxPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hx0⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact Or.inr ⟨hlt', hx0⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hlt', hx0⟩)
      · exact ⟨Nat.lt_succ_self _, h0⟩
      · exact ⟨Nat.lt_succ_of_lt hlt', hx0⟩
  · simp only [uncolIdxPrefix, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hx0⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact ⟨hlt', hx0⟩
      · exact absurd hx0 h0
    · rintro ⟨hlt', hx0⟩
      exact ⟨Nat.lt_succ_of_lt hlt', hx0⟩

theorem uncolIdxPrefix_eq_image {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {col : List ℕ} :
    uncolIdxPrefix col es.length =
      ((EdgeGraph.ofEdgeList es hloop).uncolored (colOfList es.length col)).image Fin.val := by
  ext x
  simp only [uncolIdxPrefix, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    EdgeGraph.mem_uncolored, EdgeGraph.ofEdgeList, Finset.mem_univ, true_and,
    colOfList_eq_none_iff]
  constructor
  · rintro ⟨hlt, hx0⟩
    exact ⟨⟨x, hlt⟩, hx0, rfl⟩
  · rintro ⟨e, he0, rfl⟩
    exact ⟨e.isLt, he0⟩

/-! ### 2. Building the uncolored-edge `idxSet` (`buildUncolIdxSetProg`) -/

/-- Initialize `idxSet` at `uncolP` of universe `m` and insert all indices `i < m` with
`mem[col + i] = 0`. -/
wram_def buildUncolIdxSetProg (idxSetInitP idxSetInsertP : ℕ) (col, m, uncolP) {
  z := idxSetInitP(uncolP, m)
  for i in 0 .. m {
    if mem[col + i] == 0 {
      z := idxSetInsertP(uncolP, i)
    }
  }
  return 0
}

def buildUncolIdxSetSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun col args =>
    ⨆ (cP : ℕ) (uncolP : ℕ),
      ⌜args = [cP, col.length, uncolP] ∧ col.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list cP col * Assn.free uncolP (2 * col.length + 2)
  post := fun col args r =>
    ⨆ (cP : ℕ) (uncolP : ℕ),
      ⌜args = [cP, col.length, uncolP] ∧ r = 0⌝ *
      Assn.list cP col * idxSet uncolP col.length (uncolIdxPrefix col col.length)

def buildUncolIdxSetCost (m : ℕ) : ℕ := 100 * m + 50

theorem buildUncolIdxSetProg_meetsPriv {w : ℕ} {p : Program} {f initP insP : ℕ}
    (hp : p.procs[f]? = some (buildUncolIdxSetProg initP insP))
    (hinit : MeetsPriv w p initP (idxSetInitSpec.withCost fun _ _ => 12))
    (hins : MeetsPriv w p insP (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f ((buildUncolIdxSetSpec w).withCost fun col _ => buildUncolIdxSetCost col.length) := by
  intro isPriv
  have hinit' := hinit isPriv
  have hins' := hins isPriv
  sep_enter col with hm1 hw1
  sep_step from col.length
  sep_for (fun i (z : ℕ) =>
    ⟨[cP, col.length, uncolP, z, i], (), i ≤ col.length,
      85 * (col.length - i) + 10,
      [Assn.list cP col, idxSet uncolP col.length (uncolIdxPrefix col i)]⟩) with z
  · have hstep := uncolIdxPrefix_succ col i
    have hget : col.getD i 0 = col[i]'hhi := List.getD_eq_getElem col 0 hhi
    sep_step
    · rw [hstep, hget, ite_eq_left hcond]
      sep_step from (col.length, uncolIdxPrefix col i)
    · rw [hstep, hget, ite_eq_right hcond]
      sep_run
  · sep_run
  · unfold buildUncolIdxSetCost; omega

/-! ### 3. Arena layout and deterministic setup (`msvaCase2SetupProg`) -/

/-- Fixed arena overhead before `msvaScrP` inside `arenaP`:
`head (n) + next (2m) + degTmp (n) + actTmp (2m) + infoTmp (2) + uncol (2m + 2) = 2n + 6m + 4`. -/
def msvaPrepArenaHeader (n m : ℕ) : ℕ :=
  2 * n + 6 * m + 4

/-- Total arena words needed for Case 2 MSVA (`2n + 6m + 4 + (4200000 n + 2 m) = 4200002 n + 8 m + 4`). -/
def msvaCase2ArenaSize (n m : ℕ) : ℕ :=
  4200002 * n + 8 * m + 4

/-- Deterministic setup for Case 2 MSVA: builds forward-star incidence lists `(head, next)` via
`incBuild` and the uncolored-edge `idxSet` via `buildUncolIdxSetProg` inside `arenaP`. -/
wram_def msvaCase2SetupProg (incBuildP buildUncolP : ℕ) (edges, n, m, sub, col, arenaP) {
  headP := arenaP
  nextP := headP + n
  degTmpP := nextP + 2 * m
  actTmpP := degTmpP + n
  infoTmpP := actTmpP + 2 * m
  uncolP := infoTmpP + 2
  z := incBuildP(edges, sub, m, headP, degTmpP, nextP, actTmpP, infoTmpP)
  z := buildUncolP(col, m, uncolP)
  return 0
}

/-- Logical input bundle for Case 2 MSVA (`msvaCase2SetupProg` and `msvaCase2WrapProg`),
covering both simple graphs (`μ = 1`) and multigraphs (`μ = G.maxMult`). -/
structure MSVACase2Input where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  col : List ℕ
  μ : ℕ

def msvaCase2SetupSpec (w : ℕ) : Spec MSVACase2Input where
  pre := fun x args =>
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ),
      ⌜args = [eP, x.n, m, sP, cP, arenaP] ∧
        x.col.length = m ∧
        arenaP + msvaPrepArenaHeader x.n m < 2 ^ w ∧
        2 * m + 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.free arenaP (msvaPrepArenaHeader x.n m)
  post := fun x args r =>
    let m := x.es.length
    let st := incBuildRun x.es (List.range m) (2 * m) m
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ),
      ⌜args = [eP, x.n, m, sP, cP, arenaP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.list arenaP st.head *
      Assn.list (arenaP + x.n) st.next *
      idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m)

def msvaCase2SetupCost (m : ℕ) : ℕ :=
  incBuildCost m + buildUncolIdxSetCost m + 120

private theorem free_split_msvaPrep (arenaP n m : ℕ) :
    Assn.free arenaP (msvaPrepArenaHeader n m) =
      Assn.list arenaP (List.replicate n 0) *
      Assn.list (arenaP + n) (List.replicate (2 * m) 0) *
      Assn.list (arenaP + n + 2 * m) (List.replicate n 0) *
      Assn.list (arenaP + n + 2 * m + n) (List.replicate (2 * m) 0) *
      ((arenaP + n + 2 * m + n + 2 * m) ↦ 0) *
      ((arenaP + n + 2 * m + n + 2 * m + 1) ↦ 0) *
      Assn.free (arenaP + n + 2 * m + n + 2 * m + 2) (2 * m + 2) := by
  unfold msvaPrepArenaHeader Assn.free
  have hlen : 2 * n + 6 * m + 4 = n + 2 * m + n + 2 * m + 2 + (2 * m + 2) := by omega
  rw [hlen]
  have h2 : ∀ a : ℕ, Assn.list a (List.replicate 2 0) = (a ↦ 0) * ((a + 1) ↦ 0) := fun a => by
    simp [List.replicate, Assn.list, mul_one]
  simp only [List.replicate_add, Assn.list_append, List.length_replicate, h2, mul_assoc, Nat.add_assoc]

theorem msvaCase2SetupProg_meetsPriv {w : ℕ} {p : Program} {f incBuildP buildUncolP : ℕ}
    (hp : p.procs[f]? = some (msvaCase2SetupProg incBuildP buildUncolP))
    (hinc : MeetsPriv w p incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length))
    (hbld : MeetsPriv w p buildUncolP ((buildUncolIdxSetSpec w).withCost fun col _ => buildUncolIdxSetCost col.length)) :
    MeetsPriv w p f ((msvaCase2SetupSpec w).withCost fun x _ => msvaCase2SetupCost x.es.length) := by
  intro isPriv
  have hinc' := hinc isPriv
  have hbld' := hbld isPriv
  sep_enter x with hcol_len harena h2m2
  have hhdr : msvaPrepArenaHeader x.n x.es.length = 2 * x.n + 6 * x.es.length + 4 := rfl
  sep_apply free_split_msvaPrep arenaP x.n x.es.length
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨x.n, x.es, List.range x.es.length, 2 * x.es.length, 2 * x.es.length⟩ :
    Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ)
  sep_step from x.col
  · sep_run
    simp only [List.length_range, hcol_len]
    unfold msvaCase2SetupCost; omega
  · simp

/-! ### 4. Pointer layout prefix and MSVA Case 2 call (`msvaCase2CallProg`) -/

/-- Straight-line register arithmetic computing the 14 contiguous MSVA scratch pointers and
`pathCap = 2 * ell` from `(edges, n, m, Delta, kappa, col, arenaP, ell, maxCap)`. -/
wram_def msvaCase2PtrPrefix (edges, n, m, Delta, kappa, col, arenaP, ell, maxCap) {
  headP := arenaP
  nextP := headP + n
  uncolP := nextP + 2 * m + n + 2 * m + 2
  usedP := uncolP + 2 * m + 2
  curP := usedP + (kappa + 1)
  inFanP := curP + n
  visVP := inFanP + m
  visEP := visVP + n
  stkMetaP := visEP + m
  pathCap := 2 * ell
  stkFanP := stkMetaP + 6 * maxCap
  stkPathP := stkFanP + Delta * maxCap
  candFP := stkPathP + pathCap * maxCap
  candPP := candFP + Delta
  state5P := candPP + pathCap
  tmp3P := state5P + 5
  out4P := tmp3P + 3
  randBufP := out4P + 4
}

/-- Calls `lemmaC4Case2P` after computing the 14 contiguous scratch pointers inside `arenaP`. -/
def msvaCase2CallProg (lemmaC4Case2P : ℕ) : Stmt :=
  .seq msvaCase2PtrPrefix
    (.seq
      (.call 27 lemmaC4Case2P
        [.reg 0, .reg 9, .reg 10, .reg 5, .reg 11,
         .reg 12, .reg 13, .reg 14, .reg 15, .reg 16,
         .reg 17, .reg 19, .reg 20, .reg 3, .reg 18,
         .reg 21, .reg 22, .reg 23, .reg 24, .reg 25,
         .reg 4, .reg 3, .reg 26, .reg 2])
      (.ret (.const 0)))

/-- Register values after `msvaCase2PtrPrefix`. -/
def msvaCase2PtrRegs (eP n m Δ κ cP arenaP ell maxCap : ℕ) : List ℕ :=
  let headP := arenaP
  let nextP := headP + n
  let uncolP := nextP + 2 * m + n + 2 * m + 2
  let usedP := uncolP + 2 * m + 2
  let curP := usedP + (κ + 1)
  let inFanP := curP + n
  let visVP := inFanP + m
  let visEP := visVP + n
  let stkMetaP := visEP + m
  let pathCap := 2 * ell
  let stkFanP := stkMetaP + 6 * maxCap
  let stkPathP := stkFanP + Δ * maxCap
  let candFP := stkPathP + pathCap * maxCap
  let candPP := candFP + Δ
  let state5P := candPP + pathCap
  let tmp3P := state5P + 5
  let out4P := tmp3P + 3
  let randBufP := out4P + 4
  [eP, n, m, Δ, κ, cP, arenaP, ell, maxCap,
   headP, nextP, uncolP, usedP, curP, inFanP, visVP, visEP,
   stkMetaP, pathCap, stkFanP, stkPathP, candFP, candPP,
   state5P, tmp3P, out4P, randBufP]

theorem msvaCase2PtrPrefix_otri {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {eP n m Δ κ cP arenaP ell maxCap : ℕ} {ds : σ} {H : Assn} {c : ℤ}
    (hbd : arenaP + msvaPrepArenaHeader n m + msvaScratchSize n m κ Δ (2 * ell) maxCap < 2 ^ w) :
    OTri O w p
      (fun ρ ds' => ⌜ρ = argRegs [eP, n, m, Δ, κ, cP, arenaP, ell, maxCap] ∧ ds' = ds⌝ * $ c * H)
      msvaCase2PtrPrefix
      (fun o ρ ds' => ⌜o = .normal ∧ ρ = argRegs (msvaCase2PtrRegs eP n m Δ κ cP arenaP ell maxCap) ∧
        ds' = ds⌝ * $ (c - 200) * H) := by
  have h1 : OSE O w p [] [eP, n, m, Δ, κ, cP, arenaP, ell, maxCap] ds 200 [] msvaCase2PtrPrefix
      (fun o ρ ds' => ⌜o = .normal ∧ ρ = argRegs (msvaCase2PtrRegs eP n m Δ κ cP arenaP ell maxCap) ∧
        ds' = ds⌝ * $ 0 * [].prod) := by
    unfold msvaPrepArenaHeader msvaScratchSize at hbd
    unfold msvaCase2PtrPrefix msvaCase2PtrRegs
    sep_run
  refine (OTri.frame (R := $ (c - 200) * H) h1).conseq (fun ρ ds' h c' hx => ?_)
    (fun o ρ ds' h c' hx => ?_)
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h c' ?_
    refine ⟨Heap.empty, h, 200, c' - 200, Heap.disjoint_empty_left h, (Heap.empty_union h).symm,
      by ring, ?_, Assn.credits_mul_apply.mpr (by simpa [sub_sub] using hH)⟩
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simp [Assn.one_apply]
  · obtain ⟨h1', h2', c1', c2', hd', rfl, rfl, hp1, hp2⟩ := hx
    obtain ⟨⟨ho, rfl, rfl⟩, h0⟩ := Assn.pure_credits_apply.mp hp1
    simp only [List.prod_nil, Assn.one_apply] at h0
    obtain ⟨rfl, hc1'⟩ := h0
    rw [Heap.empty_union]
    refine Assn.le_mul_gc _ h2' (c1' + c2') ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨ho, rfl, rfl⟩, ?_⟩
    have hH2 := Assn.credits_mul_apply.mp hp2
    have heq : c1' + c2' - (c - 200) = c2' - (c - 200) := by omega
    rwa [heq]

/-! ### 5. Unified Case 2 MSVA wrapper (`msvaCase2WrapProg`) -/

/-- **Unified Case 2 MSVA wrapper procedure**: runs `msvaCase2SetupProg`, computes `ell` and
`maxCap`, and runs `msvaCase2CallProg` (invoking `msvaLemmaC4Case2`). -/
wram_def msvaCase2WrapProg (setupP pow2ParamP iterCutoffP callP : ℕ)
    (edges, n, m, sub, Delta, kappa, col, arenaP) {
  z := setupP(edges, n, m, sub, col, arenaP)
  ell := pow2ParamP(Delta)
  maxCap := iterCutoffP(m, 1)
  z := callP(edges, n, m, Delta, kappa, col, arenaP, ell, maxCap)
  return 0
}

/-- Separation-logic `OSpec` for `msvaCase2WrapProg` under any oracle `O` (preserving `ds' = ds`). -/
def msvaCase2WrapOSpec {σ : Type} (w : ℕ) : OSpec σ MSVACase2Input where
  pre := fun x args _ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let κ := Δ + x.μ
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, κ, cP, arenaP] ∧
        2 ≤ x.n ∧
        x.n ≤ 2 * m ∧
        2 ≤ Δ ∧
        1 ≤ x.μ ∧
        x.μ ≤ Δ ∧
        (∀ u v : Fin x.n, G.mult u v ≤ x.μ) ∧
        x.col.length = m ∧
        G.IsPartialColoring κ (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
        smallDeltaProgIsCase2 x.n Δ = true ∧
        arenaP + msvaCase2ArenaSize x.n m < 2 ^ w ∧
        eP < 2 ^ w ∧ cP < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.free arenaP (msvaCase2ArenaSize x.n m)
  post := fun x args ds₀ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let κ := Δ + x.μ
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, κ, cP, args.getD 7 0] ∧
        r = 0 ∧
        ds' = ds₀ ∧
        col'.length = m ∧
        G.IsFullColoring κ (colOfList m col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col'

/-- Deterministic ceiling constant for `lemmaC4TimeConst (d + 3) 3`. -/
noncomputable def msvaCase2TimeConst (d : ℕ) : ℕ :=
  Nat.ceil (lemmaC4TimeConst (d + 3) 3)

/-- Time budget of `msvaCase2WrapProg` at failure parameter `d : ℕ` (`O_d(m + 1)`). -/
noncomputable def msvaCase2WrapBudget (d m : ℕ) : ℕ :=
  (msvaCase2TimeConst d + 700) * (m + 1) + 1500

/-- Helper: handshaking `2 * es.length ≤ n * G.maxDeg` for `EdgeGraph.ofEdgeList`. -/
theorem two_mul_length_le_n_mul_maxDeg {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    2 * es.length ≤ n * (EdgeGraph.ofEdgeList es hloop).maxDeg := by
  have h := two_mul_card_edges_le_card_mul_maxDeg (G := EdgeGraph.ofEdgeList es hloop)
  simpa [EdgeGraph.ofEdgeList, Fintype.card_fin] using h

end Vizing.AppCProg
