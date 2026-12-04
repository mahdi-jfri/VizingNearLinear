module

public import Vizing.AppCProg.MSVAPrepProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic verification of the Case 2 MSVA wrapper (`msvaCase2WrapProg`)

Lifts `msvaMod_lemmaC4Case2_tailOracle` (`Vizing/MSVAProg/Module.lean`) into `OMeetsP` specs
(`msvaCase2CallProg_omeetsP` and `msvaCase2WrapProg_omeetsP`) for every failure exponent `d : ℕ`
with failure probability at most `((max n 2) ^ (d + 3))⁻¹` and time budget
`msvaCase2WrapBudget d m = O_d(m + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA Vizing.MSVAProg MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-- `OMeetsP` specification of `msvaCase2CallProg`, lifted directly from
`msvaMod_lemmaC4Case2_tailOracle` with `C_lam = 3`. -/
def msvaCase2CallOSpec {σ : Type} (w : ℕ) : OSpec σ MSVACase2Input where
  pre := fun x args _ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let κ := Δ + x.μ
    let m := x.es.length
    let st := incBuildRun x.es (List.range m) (2 * m) m
    ⨆ (eP : ℕ) (cP : ℕ) (arenaP : ℕ),
      ⌜args = [eP, x.n, m, Δ, κ, cP, arenaP, msvaPow2Param Δ, msvaIterCutoff m 1] ∧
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
      Assn.list cP x.col *
      Assn.list arenaP st.head *
      Assn.list (arenaP + x.n) st.next *
      idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
      Assn.free (arenaP + msvaPrepArenaHeader x.n m)
        (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)
  post := fun x args ds₀ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let κ := Δ + x.μ
    let m := x.es.length
    ⨆ (eP : ℕ) (cP : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, m, Δ, κ, cP, args.getD 6 0, msvaPow2Param Δ, msvaIterCutoff m 1] ∧
        r = 0 ∧
        ds' = ds₀ ∧
        col'.length = m ∧
        G.IsFullColoring κ (colOfList m col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col'

private theorem zeroCredit_idxSet (p m : ℕ) (S : Finset ℕ) : Assn.ZeroCredit (idxSet p m S) := by
  unfold idxSet idxSetList
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
    (Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
            (Assn.zeroCredit_pointsTo _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))

private theorem free_split_sub (p a b : ℕ) (hle : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  unfold Assn.free
  conv_lhs =>
    rw [show b = a + (b - a) by omega, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem msvaParam_le_pow2 (Δ : ℕ) : msvaParam Δ ≤ msvaPow2Param Δ := by
  unfold msvaPow2Param msvaPow2Log
  exact Nat.le_pow_clog (by norm_num : 1 < 2) (msvaParam Δ)

/-- Factored heap rearrangement feeding `H_body` into `(lemmaC4Case2Spec w).pre * rem`. -/
private theorem msvaCase2_pre_split {w : ℕ} (x : MSVACase2Input) (eP cP arenaP : ℕ)
    (hn2 : 2 ≤ x.n)
    (hΔ2 : 2 ≤ (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hμΔ : x.μ ≤ (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hmult : ∀ u v : Fin x.n, (EdgeGraph.ofEdgeList x.es x.hloop).mult u v ≤ x.μ)
    (hcol_len : x.col.length = x.es.length)
    (hpart : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + x.μ) (colOfList x.es.length x.col))
    (hrem_ge : msvaScratchSize x.n x.es.length
        ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + x.μ)
        (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg
        (2 * msvaPow2Param (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
        (msvaIterCutoff x.es.length 1) ≤
      msvaCase2ArenaSize x.n x.es.length - msvaPrepArenaHeader x.n x.es.length)
    (hbd_ptr : arenaP + msvaPrepArenaHeader x.n x.es.length +
      msvaScratchSize x.n x.es.length
        ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + x.μ)
        (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg
        (2 * msvaPow2Param (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
        (msvaIterCutoff x.es.length 1) < 2 ^ w) :
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let κ := Δ + x.μ
    let m := x.es.length
    let stInc := incBuildRun x.es (List.range m) (2 * m) m
    let ell := msvaPow2Param Δ
    let maxCap := msvaIterCutoff m 1
    let headP := arenaP
    let nextP := headP + x.n
    let uncolP := nextP + 2 * m + x.n + 2 * m + 2
    let usedP := uncolP + 2 * m + 2
    let curP := usedP + (κ + 1)
    let inFanP := curP + x.n
    let visVP := inFanP + m
    let visEP := visVP + x.n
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
    let a_arg : MSVAAttemptArg :=
      ⟨x.n, x.es, x.hloop, stInc.head, stInc.next, Δ, x.μ, κ,
        colOfList m x.col, Δ, pathCap, maxCap⟩
    let callArgs : List ℕ :=
      [eP, headP, nextP, cP, uncolP, usedP, curP, inFanP, visVP, visEP,
       stkMetaP, stkFanP, stkPathP, Δ, pathCap,
       candFP, candPP, state5P, tmp3P, out4P, κ, Δ, randBufP, m]
    (Assn.list eP (edgeCells (toNatEdges x.es)) *
     Assn.list cP x.col *
     Assn.list arenaP stInc.head *
     Assn.list (arenaP + x.n) stInc.next *
     idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
     Assn.free (arenaP + msvaPrepArenaHeader x.n m)
       (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)) ≤
    (lemmaC4Case2Spec w).pre a_arg callArgs *
      Assn.free (usedP + msvaScratchSize x.n m κ Δ pathCap maxCap)
        ((msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m) -
          msvaScratchSize x.n m κ Δ pathCap maxCap) := by
  intro G Δ κ m stInc ell maxCap headP nextP uncolP usedP curP inFanP visVP visEP
    stkMetaP pathCap stkFanP stkPathP candFP candPP state5P tmp3P out4P randBufP a_arg callArgs
    h_u c_u hHu
  have husedP_eq : usedP = arenaP + msvaPrepArenaHeader x.n m := by
    dsimp only [usedP, uncolP, nextP, headP, msvaPrepArenaHeader]; omega
  have hscr_split : Assn.free usedP (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m) =
      msvaScratchAssn x.n m κ Δ pathCap maxCap usedP *
      Assn.free (usedP + msvaScratchSize x.n m κ Δ pathCap maxCap)
        ((msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m) -
          msvaScratchSize x.n m κ Δ pathCap maxCap) := by
    rw [free_split_sub usedP (msvaScratchSize x.n m κ Δ pathCap maxCap) _ hrem_ge]
    unfold Assn.free
    rw [msvaScratch_eq_list_zero]
  rw [← husedP_eq, hscr_split] at hHu
  have hrearr : Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list arenaP stInc.head *
      Assn.list (arenaP + x.n) stInc.next *
      idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
      (msvaScratchAssn x.n m κ Δ pathCap maxCap usedP *
        Assn.free (usedP + msvaScratchSize x.n m κ Δ pathCap maxCap)
          ((msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m) -
            msvaScratchSize x.n m κ Δ pathCap maxCap)) =
      ((msvaAttemptCore x.es stInc.head stInc.next κ Δ pathCap maxCap (colOfList m x.col)
          eP headP nextP cP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P *
        idxSet uncolP m ((G.uncolored (colOfList m x.col)).image Fin.val)) *
        Assn.list randBufP (List.replicate maxCap 0)) *
      Assn.free (usedP + msvaScratchSize x.n m κ Δ pathCap maxCap)
        ((msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m) -
          msvaScratchSize x.n m κ Δ pathCap maxCap) := by
    dsimp only [msvaAttemptCore, msvaScratchAssn, headP, nextP, uncolP, usedP, curP,
      inFanP, visVP, visEP, stkMetaP, pathCap, stkFanP, stkPathP, candFP, candPP,
      state5P, tmp3P, out4P, randBufP]
    rw [colList_colOfList hcol_len, ← uncolIdxPrefix_eq_image (hloop := x.hloop)]
    ac_rfl
  rw [hrearr] at hHu
  obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, hCore, hRem⟩ := hHu
  refine ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ?_, hRem⟩
  dsimp only [lemmaC4Case2Spec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨headP,
    (Assn.iSup_apply _ _ _).mpr ⟨nextP, (Assn.iSup_apply _ _ _).mpr ⟨cP,
    (Assn.iSup_apply _ _ _).mpr ⟨uncolP, (Assn.iSup_apply _ _ _).mpr ⟨usedP,
    (Assn.iSup_apply _ _ _).mpr ⟨curP, (Assn.iSup_apply _ _ _).mpr ⟨inFanP,
    (Assn.iSup_apply _ _ _).mpr ⟨visVP, (Assn.iSup_apply _ _ _).mpr ⟨visEP,
    (Assn.iSup_apply _ _ _).mpr ⟨stkMetaP, (Assn.iSup_apply _ _ _).mpr ⟨stkFanP,
    (Assn.iSup_apply _ _ _).mpr ⟨stkPathP, (Assn.iSup_apply _ _ _).mpr ⟨candFP,
    (Assn.iSup_apply _ _ _).mpr ⟨candPP, (Assn.iSup_apply _ _ _).mpr ⟨state5P,
    (Assn.iSup_apply _ _ _).mpr ⟨tmp3P, (Assn.iSup_apply _ _ _).mpr ⟨out4P,
    (Assn.iSup_apply _ _ _).mpr ⟨randBufP, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hinc_inv : GraphInc x.es stInc.head stInc.next := by
    have hhalf := incBuildRun_inv (es := x.es) (sub := List.range m)
      (nextLen := 2 * m) (by simp [m]) (by simp) m (by simp)
    exact GraphInc.of_incHalfInv (by simpa [stInc, m] using hhalf)
  have hΔ2' : 2 ≤ Δ := hΔ2
  have hbd_ptr' : arenaP + msvaPrepArenaHeader x.n m + msvaScratchSize x.n m κ Δ pathCap maxCap < 2 ^ w := hbd_ptr
  have hpar_le : msvaParam Δ ≤ ell := msvaParam_le_pow2 Δ
  have hpar_ge : 35840 ≤ msvaParam Δ := by
    unfold msvaParam
    have : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ (by omega)
    omega
  have hscr_exp : msvaScratchSize x.n m κ Δ pathCap maxCap =
      (κ + 1) + x.n + m + x.n + m + 6 * maxCap + Δ * maxCap + pathCap * maxCap +
      Δ + pathCap + 5 + 3 + 4 + maxCap := rfl
  have hrandEnd : randBufP + maxCap =
      arenaP + msvaPrepArenaHeader x.n m + msvaScratchSize x.n m κ Δ pathCap maxCap := by
    dsimp only [randBufP, out4P, tmp3P, state5P, candPP, candFP, stkPathP, stkFanP,
      stkMetaP, visEP, visVP, inFanP, curP, usedP, uncolP, nextP, headP,
      msvaPrepArenaHeader, msvaScratchSize]
    omega
  have hlog_le : msvaPow2Log Δ ≤ w := by
    have hpow : 2 ^ msvaPow2Log Δ < 2 ^ w := by
      change ell < 2 ^ w
      have : 2 * ell ≤ msvaScratchSize x.n m κ Δ pathCap maxCap := by
        dsimp only [pathCap] at hscr_exp; omega
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow |>.le
  have hpure_all : callArgs =
      [eP, headP, nextP, cP, uncolP, usedP, curP, inFanP, visVP, visEP,
       stkMetaP, stkFanP, stkPathP, a_arg.fanCap, a_arg.pathCap,
       candFP, candPP, state5P, tmp3P, out4P, a_arg.κ, a_arg.Δ, randBufP, a_arg.es.length] ∧
      GraphInc a_arg.es a_arg.head a_arg.next ∧
      G.IsPartialColoring a_arg.κ a_arg.φ ∧
      (∀ z : Fin a_arg.n, G.deg z ≤ a_arg.Δ) ∧
      (∀ z : Fin a_arg.n, G.deg z + a_arg.μ ≤ a_arg.κ) ∧
      (∀ u v : Fin a_arg.n, G.mult u v ≤ a_arg.μ) ∧
      a_arg.κ ≤ 2 * a_arg.Δ ∧
      1 ≤ a_arg.Δ ∧
      a_arg.fanCap = a_arg.Δ ∧ a_arg.pathCap = 2 * msvaPow2Param a_arg.Δ ∧
      msvaIterCutoff a_arg.es.length 1 ≤ a_arg.maxCap ∧
      2 * a_arg.es.length < 2 ^ w ∧
      a_arg.κ + 1 < 2 ^ w ∧ a_arg.fanCap + 1 < 2 ^ w ∧ a_arg.pathCap < 2 ^ w ∧
      a_arg.maxCap < 2 ^ w ∧ 2 * msvaParam a_arg.Δ < 2 ^ w ∧ 35840 < 2 ^ w ∧
      2 * msvaPow2Param a_arg.Δ ≤ 2 ^ w ∧ 6 < 2 ^ w ∧
      msvaPow2Log a_arg.Δ ≤ w ∧
      randBufP + a_arg.maxCap ≤ 2 ^ w := by
    refine ⟨rfl, hinc_inv, hpart, fun z => G.deg_le_maxDeg z,
      fun z => by have := G.deg_le_maxDeg z; dsimp only [a_arg, κ, Δ]; omega,
      hmult, by dsimp only [a_arg, κ, Δ, G] at hμΔ ⊢; omega, by dsimp only [a_arg, Δ, G] at hΔ2 ⊢; omega,
      rfl, rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog_le,
      by dsimp only [a_arg]; omega⟩ <;>
      (dsimp only [a_arg, pathCap] at hscr_exp hbd_ptr' ⊢; omega)
  obtain ⟨h_1, h_2, c_1, c_2, hd12, rfl, rfl, hm1, hm2⟩ := hCore
  exact ⟨h_1, h_2, c_1, c_2, hd12, rfl, rfl, Assn.pure_mul_apply.mpr ⟨hpure_all, hm1⟩, hm2⟩

/-- Factored postcondition projection discarding MSVA's zeroed scratch into `Assn.gc`. -/
private theorem msvaCase2_post_proj {n : ℕ} (es : List (Fin n × Fin n)) (head next : List ℕ)
    (κ Δ pathCap maxCap : ℕ) (φ' : Fin es.length → Option ℕ)
    (eP headP' nextP' cP uncolP' usedP' curP' inFanP' visVP' visEP' stkMetaP' stkFanP' stkPathP'
      candFP' candPP' state5P' tmp3P' out4P' : ℕ) :
    msvaAttemptCore es head next κ Δ pathCap maxCap φ'
      eP headP' nextP' cP usedP' curP' inFanP' visVP' visEP' stkMetaP' stkFanP' stkPathP'
      candFP' candPP' state5P' tmp3P' out4P' *
      idxSet uncolP' es.length ∅ ≤
    (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list cP (colList φ')) * Assn.gc := by
  dsimp only [msvaAttemptCore]
  have hrew : Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list headP' head * Assn.list nextP' next *
      Assn.list cP (colList φ') *
      Assn.list usedP' (List.replicate (κ + 1) 0) *
      Assn.list curP' (List.replicate n 0) *
      Assn.list inFanP' (List.replicate es.length 0) *
      Assn.list visVP' (List.replicate n 0) *
      Assn.list visEP' (List.replicate es.length 0) *
      msvaStackAssn (n := n) (m := es.length) stkMetaP' stkFanP' stkPathP' Δ pathCap maxCap [] *
      Assn.list candFP' (List.replicate Δ 0) *
      Assn.list candPP' (List.replicate pathCap 0) *
      (state5P' ↦ 0) * ((state5P' + 1) ↦ 0) * ((state5P' + 2) ↦ 0) *
      ((state5P' + 3) ↦ 0) * ((state5P' + 4) ↦ 0) *
      (tmp3P' ↦ 0) * ((tmp3P' + 1) ↦ 0) * ((tmp3P' + 2) ↦ 0) *
      (out4P' ↦ 0) * ((out4P' + 1) ↦ 0) * ((out4P' + 2) ↦ 0) * ((out4P' + 3) ↦ 0) *
      idxSet uncolP' es.length ∅ =
      (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list cP (colList φ')) *
      (Assn.list headP' head * Assn.list nextP' next *
       Assn.list usedP' (List.replicate (κ + 1) 0) *
       Assn.list curP' (List.replicate n 0) *
       Assn.list inFanP' (List.replicate es.length 0) *
       Assn.list visVP' (List.replicate n 0) *
       Assn.list visEP' (List.replicate es.length 0) *
       msvaStackAssn (n := n) (m := es.length) stkMetaP' stkFanP' stkPathP' Δ pathCap maxCap [] *
       Assn.list candFP' (List.replicate Δ 0) *
       Assn.list candPP' (List.replicate pathCap 0) *
       (state5P' ↦ 0) * ((state5P' + 1) ↦ 0) * ((state5P' + 2) ↦ 0) *
       ((state5P' + 3) ↦ 0) * ((state5P' + 4) ↦ 0) *
       (tmp3P' ↦ 0) * ((tmp3P' + 1) ↦ 0) * ((tmp3P' + 2) ↦ 0) *
       (out4P' ↦ 0) * ((out4P' + 1) ↦ 0) * ((out4P' + 2) ↦ 0) * ((out4P' + 3) ↦ 0) *
       idxSet uncolP' es.length ∅) := by ac_rfl
  rw [hrew]
  refine Assn.mul_le_mul_of_le le_rfl (fun h_x c_x hx => ?_)
  rw [Assn.gc_apply]
  have hnd : Assn.NoDebt (Assn.list headP' head * Assn.list nextP' next *
      Assn.list usedP' (List.replicate (κ + 1) 0) *
      Assn.list curP' (List.replicate n 0) *
      Assn.list inFanP' (List.replicate es.length 0) *
      Assn.list visVP' (List.replicate n 0) *
      Assn.list visEP' (List.replicate es.length 0) *
      msvaStackAssn (n := n) (m := es.length) stkMetaP' stkFanP' stkPathP' Δ pathCap maxCap [] *
      Assn.list candFP' (List.replicate Δ 0) *
      Assn.list candPP' (List.replicate pathCap 0) *
      (state5P' ↦ 0) * ((state5P' + 1) ↦ 0) * ((state5P' + 2) ↦ 0) *
      ((state5P' + 3) ↦ 0) * ((state5P' + 4) ↦ 0) *
      (tmp3P' ↦ 0) * ((tmp3P' + 1) ↦ 0) * ((tmp3P' + 2) ↦ 0) *
      (out4P' ↦ 0) * ((out4P' + 1) ↦ 0) * ((out4P' + 2) ↦ 0) * ((out4P' + 3) ↦ 0) *
      idxSet uncolP' es.length ∅) := by
    rw [msvaStackAssn_nil]
    repeat' apply Assn.NoDebt.mul
    all_goals first
      | exact Assn.noDebt_list _ _
      | exact Assn.noDebt_pointsTo _ _
      | exact (zeroCredit_idxSet _ _ _).noDebt
  exact hnd h_x c_x hx

theorem msvaCase2CallProg_omeetsP {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {idx : String → ℕ} {f : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (msvaCase2CallProg (idx "msvaLemmaC4Case2")))
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength)
    (hno : p.NoOracle O (idx "msvaLemmaC4Case2"))
    (d : ℕ) :
    OMeetsP O w p f
      ((msvaCase2CallOSpec w).withCost fun x _ => msvaCase2TimeConst d * x.es.length + 300)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  unfold OMeetsP; rw [hOf]
  refine ⟨msvaCase2CallProg (idx "msvaLemmaC4Case2"), hp, fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let κ := Δ + x.μ
  let m := x.es.length
  let stInc := incBuildRun x.es (List.range m) (2 * m) m
  let ell := msvaPow2Param Δ
  let maxCap := msvaIterCutoff m 1
  let B := msvaCase2TimeConst d * m + 300
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⨆ (eP : ℕ) (cP : ℕ) (arenaP : ℕ),
      ⌜args = [eP, x.n, m, Δ, κ, cP, arenaP, ell, maxCap] ∧
        2 ≤ x.n ∧ x.n ≤ 2 * m ∧ 2 ≤ Δ ∧ 1 ≤ x.μ ∧ x.μ ≤ Δ ∧
        (∀ u v : Fin x.n, G.mult u v ≤ x.μ) ∧
        x.col.length = m ∧
        G.IsPartialColoring κ (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
        smallDeltaProgIsCase2 x.n Δ = true ∧
        arenaP + msvaCase2ArenaSize x.n m < 2 ^ w ∧
        eP < 2 ^ w ∧ cP < 2 ^ w⌝ *
      (⌜ρ' = argRegs args ∧ ds' = ds₀⌝ * $ (B : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list cP x.col *
         Assn.list arenaP stInc.head *
         Assn.list (arenaP + x.n) stInc.next *
         idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
         Assn.free (arenaP + msvaPrepArenaHeader x.n m)
           (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)))) ?_ ?_
  · refine OTriP.exists_pre fun eP => OTriP.exists_pre fun cP => OTriP.exists_pre fun arenaP =>
      OTriP.pure_pre ?_
    rintro ⟨rfl, hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart, hlam_le, hc2, harena, heP, hcP⟩
    have hhand : 2 * m ≤ x.n * Δ := two_mul_length_le_n_mul_maxDeg x.es x.hloop
    obtain ⟨hcase2, hlam0_le, h2lam0, hLam_le_n⟩ :=
      case2_of_smallDeltaProgIsCase2_true hn2 hnm hhand hΔ2 hc2
    have hscr_le : msvaScratchSize x.n m κ Δ (2 * ell) maxCap ≤ 4200000 * x.n + 2 * m :=
      msvaScratchSize_linear_bound hn2 hnm hhand hΔ2 (by omega) hcase2
    have hrem_ge : msvaScratchSize x.n m κ Δ (2 * ell) maxCap ≤
        msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m := by
      unfold msvaCase2ArenaSize msvaPrepArenaHeader; omega
    have hbd_ptr : arenaP + msvaPrepArenaHeader x.n m + msvaScratchSize x.n m κ Δ (2 * ell) maxCap < 2 ^ w := by
      unfold msvaCase2ArenaSize at harena; unfold msvaPrepArenaHeader; omega
    set H_body : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list arenaP stInc.head *
      Assn.list (arenaP + x.n) stInc.next *
      idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
      Assn.free (arenaP + msvaPrepArenaHeader x.n m)
        (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)
    -- Step 1: pointer prefix `msvaCase2PtrPrefix`
    have hpref : OTriP O w p
        (fun ρ ds' => ⌜ρ = argRegs [eP, x.n, m, Δ, κ, cP, arenaP, ell, maxCap] ∧ ds' = ds₀⌝ *
          $ ((B : ℤ) - 1) * H_body)
        msvaCase2PtrPrefix
        (fun o ρ ds' => ⌜o = .normal⌝ *
          (⌜ρ = argRegs (msvaCase2PtrRegs eP x.n m Δ κ cP arenaP ell maxCap) ∧ ds' = ds₀⌝ *
            $ ((B : ℤ) - 1 - 200) * H_body)) 0 := by
      refine (OTriP.of_otri (msvaCase2PtrPrefix_otri (O := O) (w := w) (p := p)
        (ds := ds₀) (H := H_body) (c := (B : ℤ) - 1) hbd_ptr)).conseq
        (fun _ _ => Assn.le_mul_gc _) (fun o ρ ds' h' c' hx => ?_) le_rfl
      obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      exact Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩⟩
    unfold msvaCase2CallProg
    refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε) hpref ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
    · -- Step 2: `call msvaLemmaC4Case2 ;; ret 0`
      set ρ₁ := argRegs (msvaCase2PtrRegs eP x.n m Δ κ cP arenaP ell maxCap)
      let headP := arenaP
      let nextP := headP + x.n
      let uncolP := nextP + 2 * m + x.n + 2 * m + 2
      let usedP := uncolP + 2 * m + 2
      let curP := usedP + (κ + 1)
      let inFanP := curP + x.n
      let visVP := inFanP + m
      let visEP := visVP + x.n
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
      let callArgs : List ℕ :=
        [eP, headP, nextP, cP, uncolP, usedP, curP, inFanP, visVP, visEP,
         stkMetaP, stkFanP, stkPathP, Δ, pathCap,
         candFP, candPP, state5P, tmp3P, out4P, κ, Δ, randBufP, m]
      let callExprs : List Expr :=
        [.reg 0, .reg 9, .reg 10, .reg 5, .reg 11,
         .reg 12, .reg 13, .reg 14, .reg 15, .reg 16,
         .reg 17, .reg 19, .reg 20, .reg 3, .reg 18,
         .reg 21, .reg 22, .reg 23, .reg 24, .reg 25,
         .reg 4, .reg 3, .reg 26, .reg 2]
      have hzc_body : Assn.ZeroCredit H_body := by
        dsimp only [H_body]
        exact Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
            (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _)) (zeroCredit_idxSet _ _ _))
          (Assn.zeroCredit_list _ _)
      have hcall_tri : OTriP O w p
          (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ ((B : ℤ) - 1 - 200 - 1) * H_body)
          (.call 27 (idx "msvaLemmaC4Case2") callExprs)
          (fun o ρ' ds' =>
            ⌜o = .normal⌝ *
              (⨆ (col' : List ℕ),
                ⌜ds' = ds₀ ∧ col'.length = m ∧ G.IsFullColoring κ (colOfList m col')⌝ *
                (⌜ρ' = ρ' ∧ ds' = ds₀⌝ * $ 5 *
                  (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list cP col')))) ε := by
        intro st ds h_all hf c_all hpre hd_all hin_all hok_all hw_all
        obtain ⟨⟨hρ_st, rfl⟩, hBody_c⟩ := Assn.pure_credits_apply.mp hpre
        have hPre_split := msvaCase2_pre_split (w := w) x eP cP arenaP
          hn2 hΔ2 hμΔ hmult hcol_len hpart hrem_ge hbd_ptr
        obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, hc_cr, hPre_c, hRem_r⟩ :=
          hPre_split h_all (c_all - ((B : ℤ) - 1 - 200 - 1)) hBody_c
        have hzc_rem : c_r = 0 := Assn.zeroCredit_list _ _ h_r c_r hRem_r
        have hbody0 : c_all - ((B : ℤ) - 1 - 200 - 1) = 0 := hzc_body (h_c.union h_r) _ hBody_c
        have hzc_pre : c_c ≤ 0 := by omega
        have hc_all_eq : c_all = (B : ℤ) - 202 := by omega
        have hev_args : WordRAM.evalArgsOut w O.isPriv st callExprs = some callArgs := by
          have hevO : EvalsArgsO O.isPriv w ρ₁ H_body callExprs callArgs :=
            evalsArgsO_regs
              [0, 9, 10, 5, 11, 12, 13, 14, 15, 16, 17, 19, 20, 3, 18, 21, 22, 23, 24, 25, 4, 3, 26, 2]
              callArgs (by simp [ρ₁, msvaCase2PtrRegs, argRegs, callArgs, headP, nextP, uncolP,
                usedP, curP, inFanP, visVP, visEP, stkMetaP, pathCap, stkFanP, stkPathP, candFP,
                candPP, state5P, tmp3P, out4P, randBufP])
          exact hevO.eval hρ_st hBody_c hok_all hin_all.of_union_left
        have hargs_lt : ∀ v ∈ callArgs, v < 2 ^ w := evalArgsOut_lt hw_all.1 hw_all.2 hev_args
        have hd_cf : h_c.Disjoint (h_r.union hf) :=
          Heap.disjoint_union_right.mpr ⟨hd_cr, (Heap.disjoint_union_left.mp hd_all).1⟩
        have hin_cf : (h_c.union (h_r.union hf)).In st.mem := by
          rwa [← Heap.union_assoc]
        have hok_c : h_c.AddrOkO O.isPriv w := (Heap.addrOkO_union.mp hok_all).1
        have h2l : 2 * (G.uncolored (colOfList m x.col)).card ≤ x.n := by omega
        have hl_le : ((G.uncolored (colOfList m x.col)).card : ℝ) ≤
            3 * (m : ℝ) / (Δ : ℝ) ^ (2 * lemmaC4Exp) :=
          le_trans (by exact_mod_cast hlam_le) hlam0_le
        let a_arg : MSVAAttemptArg :=
          ⟨x.n, x.es, x.hloop, stInc.head, stInc.next, Δ, x.μ, κ,
            colOfList m x.col, Δ, pathCap, maxCap⟩
        obtain ⟨body, hproc_msva, htail_msva⟩ :=
          msvaMod_lemmaC4Case2_tailOracle (O := O) (a := a_arg)
            (st := startState callArgs st.mem st.pos) (ds := ds) (d := d + 3) (C_lam := 3)
            hm hget_p hdel_p hmask_p hbl_p hno
            hn2 hnm hhand hΔ2 (by norm_num) h2l hl_le hLam_le_n hcase2
            hzc_pre (Assn.pure_mul_apply.mpr ⟨rfl, hPre_c⟩)
            hd_cf hin_cf hok_c (wordsOk_startState hargs_lt hw_all.2)
        have hBT_msva : lemmaC4TimeConst (d + 3) 3 * (m : ℝ) ≤
            (msvaCase2TimeConst d * m + 1 : ℕ) := by
          have hceil : lemmaC4TimeConst (d + 3) 3 ≤ (msvaCase2TimeConst d : ℝ) := Nat.le_ceil _
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
          push_cast
          nlinarith
        have htail_ε : ENNReal.ofReal (((x.n : ℝ) ^ (d + 3))⁻¹) ≤ ε := by
          dsimp only [ε]
          rw [Nat.max_eq_left hn2]
          have hpos : (0 : ℝ) < (x.n : ℝ) ^ (d + 3) := pow_pos (Nat.cast_pos.mpr (by omega)) _
          rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        have hok_body := coins_not_oEndsOk_of_costOfO_le hBT_msva
          (by exact le_rfl : ((msvaCase2TimeConst d * m : ℕ) : ℤ) ≤ (msvaCase2TimeConst d * m : ℕ))
          (le_trans htail_msva htail_ε)
        have hOmsva : O.call (idx "msvaLemmaC4Case2") = none := hno _ .refl
        refine le_trans (measure_mono ?_) hok_body
        intro ω hnot hend_body
        apply hnot
        obtain ⟨o_b, st_b, ds_b, k_b, h_b, c_b, hrun_b, hq_b, hd_b, hin_b, hok_b, hk_b⟩ := hend_body
        have hcall_run := (runsO_call_proc_iff (r := 27) hOmsva).mpr
          ⟨callArgs, body, o_b, st_b, k_b, hev_args, hproc_msva, hrun_b, rfl, rfl, rfl⟩
        have hargSz_call : argsSize callExprs = 24 := by simp [callExprs, argsSize, Expr.size]
        obtain ⟨h_p, h_g, c_p, c_g, hd_pg, rfl, rfl, hpost_b, hgc_b⟩ := hq_b
        obtain ⟨hds_eq, hpost_b'⟩ := Assn.pure_mul_apply.mp hpost_b
        obtain ⟨eP', q1⟩ := (Assn.iSup_apply _ _ _).mp hpost_b'
        obtain ⟨headP', q2⟩ := (Assn.iSup_apply _ _ _).mp q1
        obtain ⟨nextP', q3⟩ := (Assn.iSup_apply _ _ _).mp q2
        obtain ⟨cP', q4⟩ := (Assn.iSup_apply _ _ _).mp q3
        obtain ⟨uncolP', q5⟩ := (Assn.iSup_apply _ _ _).mp q4
        obtain ⟨usedP', q6⟩ := (Assn.iSup_apply _ _ _).mp q5
        obtain ⟨curP', q7⟩ := (Assn.iSup_apply _ _ _).mp q6
        obtain ⟨inFanP', q8⟩ := (Assn.iSup_apply _ _ _).mp q7
        obtain ⟨visVP', q9⟩ := (Assn.iSup_apply _ _ _).mp q8
        obtain ⟨visEP', q10⟩ := (Assn.iSup_apply _ _ _).mp q9
        obtain ⟨stkMetaP', q11⟩ := (Assn.iSup_apply _ _ _).mp q10
        obtain ⟨stkFanP', q12⟩ := (Assn.iSup_apply _ _ _).mp q11
        obtain ⟨stkPathP', q13⟩ := (Assn.iSup_apply _ _ _).mp q12
        obtain ⟨candFP', q14⟩ := (Assn.iSup_apply _ _ _).mp q13
        obtain ⟨candPP', q15⟩ := (Assn.iSup_apply _ _ _).mp q14
        obtain ⟨state5P', q16⟩ := (Assn.iSup_apply _ _ _).mp q15
        obtain ⟨tmp3P', q17⟩ := (Assn.iSup_apply _ _ _).mp q16
        obtain ⟨out4P', q18⟩ := (Assn.iSup_apply _ _ _).mp q17
        obtain ⟨randBufP', q19⟩ := (Assn.iSup_apply _ _ _).mp q18
        obtain ⟨φ', q20⟩ := (Assn.iSup_apply _ _ _).mp q19
        obtain ⟨h_core_un, h_rb, c_cu, c_rb, hd_curb, rfl, rfl, hCoreUn, hRb⟩ := q20
        obtain ⟨⟨hargs_eq, -, hpart', hunc_empty⟩, hCoreUn_heap⟩ := Assn.pure_mul_apply.mp hCoreUn
        simp only [callArgs, List.cons.injEq] at hargs_eq
        rcases hargs_eq with ⟨rfl, -, -, rfl, -⟩
        obtain ⟨h_keep, h_disc, c_keep, c_disc, hd_kd, hcu_eq, ccu_eq, hKeep, hDisc⟩ :=
          msvaCase2_post_proj x.es stInc.head stInc.next κ Δ pathCap maxCap φ'
            eP headP' nextP' cP uncolP' usedP' curP' inFanP' visVP' visEP' stkMetaP' stkFanP'
            stkPathP' candFP' candPP' state5P' tmp3P' out4P' h_core_un c_cu hCoreUn_heap
        have hrb_0 : c_rb = 0 := Assn.zeroCredit_list _ _ h_rb c_rb hRb
        have hgc_ge : 0 ≤ c_g := Assn.gc_apply.mp hgc_b
        have hdisc_ge : 0 ≤ c_disc := Assn.gc_apply.mp hDisc
        have hkeep_0 : c_keep = 0 := (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
          (Assn.zeroCredit_list _ _)) h_keep c_keep hKeep
        have hfull : G.IsFullColoring κ (colOfList m (colList φ')) := by
          rw [colOfList_colList_of_partial hpart']
          exact G.isFullColoring_iff_uncolored_empty.mpr ⟨hpart', hunc_empty⟩
        refine ⟨.normal, { mem := st_b.mem, regs := Function.update st.regs 27 o_b.value, pos := st_b.pos }, ds_b,
          argsSize callExprs + k_b + 1, h_keep.union (h_disc.union (h_rb.union h_g)), 5,
          hcall_run, ?_, ?_, ?_, ?_, ?_⟩
        · rw [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨rfl, ?_⟩
          rw [Assn.iSup_mul, Assn.iSup_apply]
          refine ⟨colList φ', ?_⟩
          rw [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨hds_eq, by simp [colList, m, a_arg], hfull⟩, ?_⟩
          rw [mul_assoc, mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hds_eq⟩, ?_⟩
          rw [← mul_assoc]
          refine ⟨h_keep, h_disc.union (h_rb.union h_g), 5, 0, ?_, rfl, by ring,
            Assn.credits_mul_apply.mpr (by simpa [hkeep_0] using hKeep),
            by rw [Assn.gc_apply]⟩
          rw [hcu_eq] at hd_curb hd_pg
          have hd_k_rb := (Heap.disjoint_union_left.mp hd_curb).1
          have hd_k_g := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_pg).1).1
          exact Heap.disjoint_union_right.mpr ⟨hd_kd, Heap.disjoint_union_right.mpr ⟨hd_k_rb, hd_k_g⟩⟩
        · rw [← Heap.union_assoc, ← Heap.union_assoc, ← hcu_eq]
          exact (Heap.disjoint_union_right.mp hd_b).2
        · rw [← Heap.union_assoc, ← Heap.union_assoc, ← hcu_eq]
          have hin_b' : ((h_core_un.union h_rb).union h_g).In st_b.mem :=
            ((Heap.in_union hd_b).mp hin_b).1
          have hin_rf : (h_r.union hf).In st_b.mem :=
            ((Heap.in_union hd_b).mp hin_b).2
          have hd_rhf : h_r.Disjoint hf := (Heap.disjoint_union_left.mp hd_all).2
          have hin_f : hf.In st_b.mem := ((Heap.in_union hd_rhf).mp hin_rf).2
          have hd_f := (Heap.disjoint_union_right.mp hd_b).2
          exact (Heap.in_union hd_f).mpr ⟨hin_b', hin_f⟩
        · rw [← Heap.union_assoc, ← Heap.union_assoc, ← hcu_eq]
          exact hok_b
        · rw [hargSz_call, hc_all_eq]
          unfold B
          omega
      refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := 0) hcall_tri ?_).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by simp)
      · refine OTriP.exists_pre fun col' => OTriP.of_regs fun ρf _ => OTriP.of_oracle fun dsf => ?_
        refine OTriP.mono_pre (P := fun ρ' ds' =>
          ⌜dsf = ds₀ ∧ col'.length = m ∧ G.IsFullColoring κ (colOfList m col')⌝ *
          (⌜ρ' = ρf ∧ ds' = dsf⌝ * $ 5 *
            (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list cP col'))) ?_ ?_
        · refine OTriP.pure_pre fun ⟨hds, hcol', hfull'⟩ => ?_
          subst hds
          refine (otriP_ret_const_zero (O := O) (w := w) (p := p) (ρ₀ := ρf) (ds₀ := dsf)
            (c := 5) (H := Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list cP col')
            (by omega)).conseq (fun ρ' ds' => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
          obtain ⟨⟨rfl, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          dsimp only [msvaCase2CallOSpec, Outcome.value]
          refine Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of cP
            (Assn.le_iSup_of col' le_rfl))) le_rfl _ _ ?_
          simp only [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial, trivial, hcol', hfull'⟩, ?_⟩
          have hdrop := drop_credits_mul_gc (by omega) hH
          simpa only [mul_assoc] using hdrop
        · intro ρ' ds' h' c' hx
          obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
          obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
          obtain ⟨⟨hds, hcol', hfull'⟩, h3⟩ := Assn.pure_mul_apply.mp h2
          obtain ⟨⟨_, _⟩, h4⟩ := Assn.pure_credits_apply.mp h3
          exact Assn.pure_mul_apply.mpr ⟨⟨hds, hcol', hfull'⟩,
            Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, h4⟩⟩
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.credits_mul_apply.mpr ?_
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hc_eq : c' - 1 - ((B : ℤ) - 1 - 200 - 1) = c' - ((B : ℤ) - 1 - 200) := by ring
        exact (congrArg (H_body h') hc_eq).mpr hH
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hc_eq : c' - 1 - ((B : ℤ) - 1) = c' - (B : ℤ) := by ring
      exact (congrArg (H_body h') hc_eq).mpr hH
  · intro ρ' ds' h' c' hx
    obtain ⟨⟨rfl, rfl⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hx
    have hpre0 := Assn.mul_credits_apply.mp hpre_c
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
    obtain ⟨cP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨arenaP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    simp only [mul_assoc] at h3
    obtain ⟨⟨hargs', hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart, hlam_le, hc2, harena, heP, hcP⟩,
      hheap⟩ := Assn.pure_mul_apply.mp h3
    refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨cP,
      (Assn.iSup_apply _ _ _).mpr ⟨arenaP, ?_⟩⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs', hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart,
      hlam_le, hc2, harena, heP, hcP⟩, ?_⟩
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simpa only [mul_assoc] using hheap

/-- Re-associating `((a ;; b) ;; t)` to `(a ;; (b ;; t))` never increases step count. -/
private theorem runsO_seq_assoc_right {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {a b t : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {k : ℕ}
    (hr : RunsO O w p ω (.seq (.seq a b) t) st ds o st' ds' k) :
    ∃ k', k' ≤ k ∧ RunsO O w p ω (.seq a (.seq b t)) st ds o st' ds' k' := by
  rcases runsO_seq_iff.mp hr with ⟨v, c₁, hr₁, rfl, rfl⟩ | ⟨st₁, ds₁, c₁, c₂, hr₁, hr₂, rfl⟩
  · rcases runsO_seq_iff.mp hr₁ with ⟨v', c₃, hr₃, hret, rfl⟩ | ⟨st₂, ds₂, c₃, c₄, hr₃, hr₄, rfl⟩
    · injection hret with hv; subst hv
      exact ⟨c₃ + 1, by omega, runsO_seq_iff.mpr (Or.inl ⟨v, c₃, hr₃, rfl, rfl⟩)⟩
    · exact ⟨c₃ + (c₄ + 1) + 1, by omega,
        runsO_seq_iff.mpr (Or.inr ⟨st₂, ds₂, c₃, c₄ + 1, hr₃,
          runsO_seq_iff.mpr (Or.inl ⟨v, c₄, hr₄, rfl, rfl⟩), rfl⟩)⟩
  · rcases runsO_seq_iff.mp hr₁ with ⟨_, _, _, hret, _⟩ | ⟨st₂, ds₂, c₃, c₄, hr₃, hr₄, rfl⟩
    · cases hret
    · exact ⟨c₃ + (c₄ + c₂ + 1) + 1, by omega,
        runsO_seq_iff.mpr (Or.inr ⟨st₂, ds₂, c₃, c₄ + c₂ + 1, hr₃,
          runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, c₄, c₂, hr₄, hr₂, rfl⟩), rfl⟩)⟩

/-- Deterministic 3-call prefix of `msvaCase2WrapProg`: runs `setupP`, `pow2ParamP`, and
`iterCutoffP`. -/
private theorem msvaCase2Wrap_det_prefix {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {setupP pow2ParamP iterCutoffP : ℕ}
    (hsetup : MeetsPriv w p setupP ((msvaCase2SetupSpec w).withCost fun x _ => msvaCase2SetupCost x.es.length))
    (hno_setup : p.NoOracle O setupP)
    (hpow2 : MeetsPriv w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120))
    (hno_pow2 : p.NoOracle O pow2ParamP)
    (hcut : MeetsPriv w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ => 12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hno_cut : p.NoOracle O iterCutoffP)
    (x : MSVACase2Input) (eP sP cP arenaP : ℕ) (ds₀ : σ)
    (hn2 : 2 ≤ x.n) (hnm : x.n ≤ 2 * x.es.length)
    (hΔ2 : 2 ≤ (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hμΔ : x.μ ≤ (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hcol_len : x.col.length = x.es.length)
    (hc2 : smallDeltaProgIsCase2 x.n (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg = true)
    (harena : arenaP + msvaCase2ArenaSize x.n x.es.length < 2 ^ w) :
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let κ := Δ + x.μ
    let m := x.es.length
    let stInc := incBuildRun x.es (List.range m) (2 * m) m
    let C_det := msvaCase2SetupCost m + (13 * msvaPow2Log Δ + 120) +
      (12 * Nat.size ((2 * m) / 1) + 60) + 40
    OTri O w p
      (fun ρ' ds' => ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, κ, cP, arenaP] ∧ ds' = ds₀⌝ * $ (C_det : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.free arenaP (msvaCase2ArenaSize x.n m)))
      (.seq (.call 8 setupP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .reg 7])
        (.seq (.call 9 pow2ParamP [.reg 4])
          (.call 10 iterCutoffP [.reg 2, .const 1])))
      (fun o ρ' ds' =>
        ⌜o = .normal⌝ *
          (⌜ρ' = argRegs [eP, x.n, m, sP, Δ, κ, cP, arenaP, 0, msvaPow2Param Δ, msvaIterCutoff m 1] ∧
            ds' = ds₀⌝ * $ 0 *
          (Assn.list eP (edgeCells (toNatEdges x.es)) *
           Assn.list sP (List.range m) *
           Assn.list cP x.col *
           Assn.list arenaP stInc.head *
           Assn.list (arenaP + x.n) stInc.next *
           idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
           Assn.free (arenaP + msvaPrepArenaHeader x.n m)
             (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)))) := by
  intro G Δ κ m stInc C_det
  have hsetupO := hsetup.toOracle (O := O) hno_setup
  have hpow2O := hpow2.toOracle (O := O) hno_pow2
  have hcutO := hcut.toOracle (O := O) hno_cut
  have hhand : 2 * m ≤ x.n * Δ := two_mul_length_le_n_mul_maxDeg x.es x.hloop
  obtain ⟨hcase2, -, -, -⟩ := case2_of_smallDeltaProgIsCase2_true hn2 hnm hhand hΔ2 hc2
  have hκ_le : κ ≤ 2 * Δ := by dsimp only [κ, Δ, G] at hμΔ ⊢; omega
  have hscr_le : msvaScratchSize x.n m κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff m 1) ≤
      4200000 * x.n + 2 * m :=
    msvaScratchSize_linear_bound hn2 hnm hhand hΔ2 hκ_le hcase2
  have hscr_lt : msvaScratchSize x.n m κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff m 1) < 2 ^ w := by
    unfold msvaCase2ArenaSize at harena; omega
  have hpar_le : msvaParam Δ ≤ msvaPow2Param Δ := msvaParam_le_pow2 Δ
  have hΔ2' : 2 ≤ Δ := hΔ2
  have hpar_ge : 35840 ≤ msvaParam Δ := by
    unfold msvaParam; have : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ (by omega); omega
  have hscr_exp : msvaScratchSize x.n m κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff m 1) =
      (κ + 1) + x.n + m + x.n + m + 6 * msvaIterCutoff m 1 + Δ * msvaIterCutoff m 1 +
      2 * msvaPow2Param Δ * msvaIterCutoff m 1 + Δ + 2 * msvaPow2Param Δ + 5 + 3 + 4 +
      msvaIterCutoff m 1 := rfl
  have h2m_lt : 2 * m < 2 ^ w := by unfold msvaCase2ArenaSize at harena; omega
  have hhdr_lt : arenaP + msvaPrepArenaHeader x.n m < 2 ^ w := by
    unfold msvaCase2ArenaSize at harena; unfold msvaPrepArenaHeader; omega
  have h2m2_lt : 2 * m + 2 < 2 ^ w := by unfold msvaCase2ArenaSize at harena; omega
  have h2par_lt : 2 * msvaParam Δ < 2 ^ w := by omega
  have h35840_lt : 35840 < 2 ^ w := by omega
  have hcut_lt : msvaIterCutoff m 1 < 2 ^ w := by omega
  have hw2_lt : 2 < 2 ^ w := by omega
  have hhdr_le : msvaPrepArenaHeader x.n m ≤ msvaCase2ArenaSize x.n m := by
    unfold msvaPrepArenaHeader msvaCase2ArenaSize; omega
  have hse : OSE O w p [] [eP, x.n, m, sP, Δ, κ, cP, arenaP] ds₀ C_det
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP (List.range m),
       Assn.list cP x.col,
       Assn.free arenaP (msvaCase2ArenaSize x.n m)]
      (.seq (.call 8 setupP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .reg 7])
        (.seq (.call 9 pow2ParamP [.reg 4])
          (.call 10 iterCutoffP [.reg 2, .const 1])))
      (fun o ρ' ds' =>
        ⌜o = .normal ∧
          ρ' = argRegs [eP, x.n, m, sP, Δ, κ, cP, arenaP, 0, msvaPow2Param Δ, msvaIterCutoff m 1] ∧
          ds' = ds₀⌝ * $ 0 *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.list arenaP stInc.head *
         Assn.list (arenaP + x.n) stInc.next *
         idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
         Assn.free (arenaP + msvaPrepArenaHeader x.n m)
           (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m))) := by
    sep_apply free_split_sub arenaP (msvaPrepArenaHeader x.n m) (msvaCase2ArenaSize x.n m) hhdr_le
    sep_step from x
    sep_step from Δ
    sep_step from (m, 1)
    dsimp only [C_det, m]; omega
  refine hse.conseq (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_)
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hH
  · obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    exact Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩⟩

/-- **Unified Case 2 MSVA wrapper (`msvaCase2WrapProg`, `OMeetsP` for every `d : ℕ`)**:
runs `setupP`, `pow2ParamP`, `iterCutoffP`, and `callP`, coloring all remaining edges in
`O_d(m + 1)` oracle steps with failure probability at most `((max n 2) ^ (d + 3))⁻¹` and
preserving `ds' = ds`. -/
theorem msvaCase2WrapProg_omeetsP {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {f setupP pow2ParamP iterCutoffP callP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (msvaCase2WrapProg setupP pow2ParamP iterCutoffP callP))
    (hsetup : MeetsPriv w p setupP ((msvaCase2SetupSpec w).withCost fun x _ => msvaCase2SetupCost x.es.length))
    (hno_setup : p.NoOracle O setupP)
    (hpow2 : MeetsPriv w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120))
    (hno_pow2 : p.NoOracle O pow2ParamP)
    (hcut : MeetsPriv w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ => 12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hno_cut : p.NoOracle O iterCutoffP)
    (d : ℕ)
    (hcall : OMeetsP O w p callP
      ((msvaCase2CallOSpec w).withCost fun x _ => msvaCase2TimeConst d * x.es.length + 300)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹)) :
    OMeetsP O w p f
      ((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  unfold OMeetsP; rw [hOf]
  refine ⟨msvaCase2WrapProg setupP pow2ParamP iterCutoffP callP, hp, fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let κ := Δ + x.μ
  let m := x.es.length
  let stInc := incBuildRun x.es (List.range m) (2 * m) m
  let ell := msvaPow2Param Δ
  let maxCap := msvaIterCutoff m 1
  let B := msvaCase2WrapBudget d m
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  let C_det := msvaCase2SetupCost m + (13 * msvaPow2Log Δ + 120) +
    (12 * Nat.size ((2 * m) / 1) + 60) + 40
  let C_call := msvaCase2TimeConst d * m + 300
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, κ, cP, arenaP] ∧
        2 ≤ x.n ∧ x.n ≤ 2 * m ∧ 2 ≤ Δ ∧ 1 ≤ x.μ ∧ x.μ ≤ Δ ∧
        (∀ u v : Fin x.n, G.mult u v ≤ x.μ) ∧
        x.col.length = m ∧
        G.IsPartialColoring κ (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
        smallDeltaProgIsCase2 x.n Δ = true ∧
        arenaP + msvaCase2ArenaSize x.n m < 2 ^ w ∧
        eP < 2 ^ w ∧ cP < 2 ^ w⌝ *
      (⌜ρ' = argRegs args ∧ ds' = ds₀⌝ * $ (B : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.free arenaP (msvaCase2ArenaSize x.n m)))) ?_ ?_
  · refine OTriP.exists_pre fun eP => OTriP.exists_pre fun sP => OTriP.exists_pre fun cP =>
      OTriP.exists_pre fun arenaP => OTriP.pure_pre ?_
    rintro ⟨rfl, hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart, hlam_le, hc2, harena, heP, hcP⟩
    have hlog_le : msvaPow2Log Δ ≤ 17 + 15 * m := by
      have hΔm : Δ ≤ m := by
        have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
        simpa [hcard] using G.maxDeg_le_card_edges
      unfold msvaPow2Log msvaParam
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      have h1 : 35840 ≤ 2 ^ 17 := by decide
      have h2 : Δ ^ 15 ≤ (2 ^ m) ^ 15 :=
        Nat.pow_le_pow_left (le_trans hΔm Nat.lt_two_pow_self.le) 15
      rw [← pow_mul] at h2
      have hmul_eq : m * 15 = 15 * m := by ring
      rw [hmul_eq] at h2
      rw [pow_add]
      have h3 : 3 ≤ 2 ^ 17 * 2 ^ (15 * m) :=
        le_trans (by decide : 3 ≤ 2 ^ 17) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      exact max_le h3 (Nat.mul_le_mul h1 h2)
    have hsize_le : Nat.size ((2 * m) / 1) ≤ 2 * m := by
      rw [Nat.div_one]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hB_ge : C_det + C_call + 30 ≤ B := by
      have hmul : (msvaCase2TimeConst d + 700) * (m + 1) =
          msvaCase2TimeConst d * m + msvaCase2TimeConst d + 700 * m + 700 := by ring
      dsimp only [C_det, C_call, B, msvaCase2WrapBudget, msvaCase2SetupCost, incBuildCost,
        buildUncolIdxSetCost]
      omega
    set H_in : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.free arenaP (msvaCase2ArenaSize x.n m)
    set ρ₁ := argRegs [eP, x.n, m, sP, Δ, κ, cP, arenaP, 0, ell, maxCap]
    set H_mid : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.list arenaP stInc.head *
      Assn.list (arenaP + x.n) stInc.next *
      idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
      Assn.free (arenaP + msvaPrepArenaHeader x.n m)
        (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)
    have hdet : OTriP O w p
        (fun ρ' ds' => ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, κ, cP, arenaP] ∧ ds' = ds₀⌝ *
          $ (C_det : ℤ) * H_in * $ ((B : ℤ) - C_det - 1))
        (.seq (.call 8 setupP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .reg 7])
          (.seq (.call 9 pow2ParamP [.reg 4])
            (.call 10 iterCutoffP [.reg 2, .const 1])))
        (fun o ρ' ds' => ⌜o = .normal⌝ *
          (⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ 0 * H_mid * $ ((B : ℤ) - C_det - 1))) 0 := by
      refine (OTriP.of_otri (OTri.frame (R := $ ((B : ℤ) - C_det - 1))
        (msvaCase2Wrap_det_prefix hsetup hno_setup hpow2 hno_pow2 hcut hno_cut
          x eP sP cP arenaP ds₀ hn2 hnm hΔ2 hμΔ hcol_len hc2 harena))).conseq
        (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
      obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
      obtain ⟨ho, hp1'⟩ := Assn.pure_mul_apply.mp hp1
      refine Assn.le_mul_gc _ (h1.union h2) (c1 + c2) ?_
      exact Assn.pure_mul_apply.mpr ⟨ho, ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1', hp2⟩⟩
    -- Tail `callP ;; return 0`
    have htail : OTriP O w p
        (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ ((B : ℤ) - C_det - 1) * H_mid)
        (.seq (.call 8 callP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 9, .reg 10])
          (.ret (.const 0)))
        (fun o _ ds' => ((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length).post
          x [eP, x.n, m, sP, Δ, κ, cP, arenaP] ds₀ o.value ds') ε := by
      let es_call : List Expr :=
        [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 9, .reg 10]
      let vs_call : List ℕ := [eP, x.n, m, Δ, κ, cP, arenaP, ell, maxCap]
      have hev_call : EvalsArgsO O.isPriv w ρ₁
          (((msvaCase2CallOSpec w).withCost fun x _ => msvaCase2TimeConst d * x.es.length + 300).pre
            x vs_call ds₀ * Assn.list sP (List.range m))
          es_call vs_call :=
        evalsArgsO_regs [0, 1, 2, 4, 5, 6, 7, 9, 10] vs_call (by simp [ρ₁, argRegs, vs_call])
      have hargSz : argsSize es_call = 9 := by simp [es_call, argsSize, Expr.size]
      have hcall_step : OTriP O w p
          (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ ((B : ℤ) - C_det - 1 - 1 - C_call) *
            (((msvaCase2CallOSpec w).withCost fun x _ => msvaCase2TimeConst d * x.es.length + 300).pre
              x vs_call ds₀ * Assn.list sP (List.range m)))
          (.call 8 callP es_call)
          (fun o ρ' ds' => ⌜o = .normal⌝ *
            (⨆ v, ⌜ρ' = Function.update ρ₁ 8 v⌝ *
              $ ((B : ℤ) - C_det - 1 - 1 - C_call - (argsSize es_call + 1)) *
              (((msvaCase2CallOSpec w).withCost fun x _ => msvaCase2TimeConst d * x.es.length + 300).post
                x vs_call ds₀ v ds' * Assn.list sP (List.range m)))) ε := by
        refine (OTriP.call (O := O) (w := w) (p := p) (r := 8) (f := callP)
          (args := es_call) (x := x) (vs := vs_call) (ρ := ρ₁) (ds := ds₀)
          (c := (B : ℤ) - C_det - 1 - 1 - C_call)
          (F := Assn.list sP (List.range m))
          hcall hev_call).conseq (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
        obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
        obtain ⟨⟨ho, hρ⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
        exact Assn.pure_credits_apply.mpr ⟨hρ, hrest⟩
      refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := 0) hcall_step ?_).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by simp)
      · refine OTriP.exists_pre fun rv => OTriP.of_regs fun ρf _ => OTriP.of_oracle fun dsf => ?_
        refine OTriP.mono_pre (P := fun ρ' ds' =>
          ⨆ (eP' : ℕ) (cP' : ℕ) (col' : List ℕ),
            ⌜[eP, x.n, m, Δ, κ, cP, arenaP, ell, maxCap] =
              [eP', x.n, m, Δ, κ, cP', arenaP, ell, maxCap] ∧
              rv = 0 ∧ dsf = ds₀ ∧ col'.length = m ∧ G.IsFullColoring κ (colOfList m col')⌝ *
            (⌜ρ' = ρf ∧ ds' = dsf⌝ * $ ((B : ℤ) - C_det - 1 - 1 - C_call - 10) *
              (Assn.list eP' (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
               Assn.list cP' col'))) ?_ ?_
        · refine OTriP.exists_pre fun eP' => OTriP.exists_pre fun cP' =>
            OTriP.exists_pre fun col' => OTriP.pure_pre ?_
          rintro ⟨heq_a, rfl, hds, hcol', hfull'⟩
          subst hds
          simp only [List.cons.injEq] at heq_a
          rcases heq_a with ⟨rfl, -, -, -, -, rfl, -⟩
          refine (otriP_ret_const_zero (O := O) (w := w) (p := p) (ρ₀ := ρf) (ds₀ := dsf)
            (c := (B : ℤ) - C_det - 1 - 1 - C_call - 10)
            (H := Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
              Assn.list cP col') (by omega)).conseq
            (fun ρ' ds' => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
          obtain ⟨⟨rfl, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          dsimp only [msvaCase2WrapOSpec, Outcome.value]
          refine Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
            (Assn.le_iSup_of cP (Assn.le_iSup_of col' le_rfl)))) le_rfl _ _ ?_
          simp only [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial, trivial, hcol', hfull'⟩, ?_⟩
          have hdrop := drop_credits_mul_gc (by omega) hH
          simpa only [mul_assoc] using hdrop
        · intro ρ' ds' h' c' hx
          obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
          obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
          obtain ⟨hρ, h3⟩ := Assn.pure_credits_apply.mp h2
          rw [hargSz] at h3
          obtain ⟨h_p, h_s, c_p, c_s, hd, rfl, hc_eq, hP, hS⟩ := h3
          dsimp only [msvaCase2CallOSpec] at hP
          obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
          obtain ⟨cP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
          obtain ⟨col', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
          rw [mul_assoc] at p3
          obtain ⟨⟨heq_a, hrv, hdsf, hcol', hfull'⟩, hPC⟩ := Assn.pure_mul_apply.mp p3
          refine (Assn.iSup_apply _ _ _).mpr ⟨eP', (Assn.iSup_apply _ _ _).mpr ⟨cP',
            (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩⟩⟩
          refine Assn.pure_mul_apply.mpr ⟨⟨heq_a, hrv, hdsf, hcol', hfull'⟩, ?_⟩
          refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          have hrearr : (Assn.list eP' (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
              Assn.list cP' col') =
              (Assn.list eP' (edgeCells (toNatEdges x.es)) * Assn.list cP' col') *
              Assn.list sP (List.range m) := by ac_rfl
          rw [hrearr]
          exact ⟨h_p, h_s, c_p, c_s, hd, rfl, by omega, hPC, hS⟩
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.credits_mul_apply.mpr ?_
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hrearr : H_mid =
            (Assn.list eP (edgeCells (toNatEdges x.es)) *
             Assn.list cP x.col *
             Assn.list arenaP stInc.head *
             Assn.list (arenaP + x.n) stInc.next *
             idxSet (arenaP + x.n + 2 * m + x.n + 2 * m + 2) m (uncolIdxPrefix x.col m) *
             Assn.free (arenaP + msvaPrepArenaHeader x.n m)
               (msvaCase2ArenaSize x.n m - msvaPrepArenaHeader x.n m)) *
            Assn.list sP (List.range m) := by
          dsimp only [H_mid]; ac_rfl
        rw [hrearr] at hH
        obtain ⟨h_c, h_s, c_c, c_s, hd, rfl, hc_eq, hC, hS⟩ := hH
        refine ⟨h_c, h_s, c_c + (C_call : ℤ), c_s, hd, rfl, ?_, ?_, hS⟩
        · dsimp only [C_det, C_call] at hB_ge hc_eq ⊢; omega
        · dsimp only [OSpec.withCost, msvaCase2CallOSpec]
          refine Assn.mul_credits_apply.mpr ?_
          refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨cP,
            (Assn.iSup_apply _ _ _).mpr ⟨arenaP, ?_⟩⟩⟩
          simp only [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart,
            hlam_le, hc2, harena, heP, hcP⟩, ?_⟩
          have hc_id : c_c + (C_call : ℤ) - (msvaCase2TimeConst d * x.es.length + 300 : ℕ) = c_c := by
            dsimp only [C_call, m]; ring
          rw [hc_id]
          simpa only [mul_assoc] using hC
    -- Combine `hdet` and `htail`, then re-associate into `msvaCase2WrapProg`.
    have hcomb : OTriP O w p
        (fun ρ' ds' => ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, κ, cP, arenaP] ∧ ds' = ds₀⌝ * $ (B : ℤ) * H_in)
        (.seq
          (.seq (.call 8 setupP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 6, .reg 7])
            (.seq (.call 9 pow2ParamP [.reg 4])
              (.call 10 iterCutoffP [.reg 2, .const 1])))
          (.seq (.call 8 callP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 9, .reg 10])
            (.ret (.const 0))))
        (fun o _ ds' => ((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length).post
          x [eP, x.n, m, sP, Δ, κ, cP, arenaP] ds₀ o.value ds') ε := by
      refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε) hdet ?_).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
      · refine htail.mono_pre fun ρ' ds' h' c' hx => ?_
        obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
        obtain ⟨⟨rfl, rfl⟩, hM⟩ := Assn.pure_credits_apply.mp hp1
        obtain ⟨rfl, hc2⟩ := Assn.credits_apply.mp hp2
        rw [Heap.union_empty]
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hc_eq : c1 + c2 - ((B : ℤ) - ↑C_det - 1) = c1 - 0 := by omega
        exact (congrArg (H_mid h1) hc_eq).mpr hM
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.credits_mul_apply.mpr ?_
        refine ⟨h', Heap.empty, c' - 1 - ((B : ℤ) - ↑C_det - 1), (B : ℤ) - ↑C_det - 1,
          Heap.disjoint_empty_right h', (Heap.union_empty h').symm, by ring, ?_,
          Assn.credits_apply.mpr ⟨rfl, by ring⟩⟩
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hc_eq : c' - 1 - ((B : ℤ) - ↑C_det - 1) - (C_det : ℤ) = c' - (B : ℤ) := by ring
        exact (congrArg (H_in h') hc_eq).mpr hH
    intro st ds h_all hf c_all hpre hd_all hin_all hok_all hw_all
    have hcomb_run := hcomb st ds h_all hf c_all hpre hd_all hin_all hok_all hw_all
    refine le_trans (measure_mono ?_) hcomb_run
    intro ω hnot hend
    apply hnot
    obtain ⟨o_f, st_f, ds_f, k_f, h_f, c_f, hrun, hq, hd_f, hin_f, hok_f, hk_f⟩ := hend
    obtain ⟨k₁, hk₁, hrun₁⟩ := runsO_seq_assoc_right hrun
    rcases runsO_seq_iff.mp hrun₁ with ⟨v, c₁, hr₁, rfl, rfl⟩ | ⟨st₁, ds₁, c₁, c₂, hr₁, hr₂, rfl⟩
    · exact ⟨.returned v, st_f, ds_f, c₁ + 1, h_f, c_f,
        runsO_seq_iff.mpr (Or.inl ⟨v, c₁, hr₁, rfl, rfl⟩), hq, hd_f, hin_f, hok_f, by omega⟩
    · obtain ⟨k₂, hk₂, hr₂'⟩ := runsO_seq_assoc_right hr₂
      exact ⟨o_f, st_f, ds_f, c₁ + k₂ + 1, h_f, c_f,
        runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, c₁, k₂, hr₁, hr₂', rfl⟩), hq, hd_f, hin_f, hok_f, by omega⟩
  · intro ρ' ds' h' c' hx
    obtain ⟨⟨rfl, rfl⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hx
    have hpre0 := Assn.mul_credits_apply.mp hpre_c
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨arenaP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    simp only [mul_assoc] at h4
    obtain ⟨⟨hargs', hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart, hlam_le, hc2, harena, heP, hcP⟩,
      hheap⟩ := Assn.pure_mul_apply.mp h4
    refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
      (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP, ?_⟩⟩⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs', hn2, hnm, hΔ2, hμ1, hμΔ, hmult, hcol_len, hpart,
      hlam_le, hc2, harena, heP, hcP⟩, ?_⟩
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simpa only [mul_assoc] using hheap

end Vizing.AppCProg
