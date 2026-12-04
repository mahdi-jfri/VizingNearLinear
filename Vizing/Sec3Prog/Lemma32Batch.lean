module

public import Vizing.Sec3Prog.Lemma32Scheduler
public import Vizing.Sec3Top.Lemma32Spec

/-!
# Single parallel batch of Lemma 3.2 (`Lemma32Batch`)

Assembles and verifies a single parallel batch of Lemma 3.2 (`lemma32Batch` and its tail
`lemma32BatchTail`):
1. `winnerWitness_extendsTo`: converts a winning copy's `WinnerWitness` (`ForViewLiveInv`,
   `L.fSt.Φ' = ∅`, `WhileInv`, `¬ whileCond`) into a proper extension
   `G.ExtendsTo Δ χ_base L.fSt.χ C` with `C ⊆ U`, `U.card ≤ 20 * Δ * C.card`, and `1 ≤ C.card`,
   via `ForViewLiveInv.agree_with_model` and `Vizing.Bipartite.lemma_3_7`.
2. `lemma32BatchTail_meets` & `lemma32Batch_meets`: all-`ω` deterministic `Meets` proofs returning
   `1` (with `ExtendsTo`) or `0` (with `χ` unchanged) and zeroed scratch, used for the fallback
   branch of `TriP.loop_retry`.
3. `lemma32BatchTail_meetsP` & `lemma32Batch_meetsP`: high-probability `MeetsP` proofs returning
   `1` (with `ExtendsTo`) with failure probability at most `(3 / 4) ^ (parCopies n) ≤ (max n 2)⁻¹`,
   via `TriP.intro_withValsOk`, `triP_fillRandTape_seq_state_half`, `isoBadIdxSet_spec`,
   `CopyTracksIso.init`, `lemma32RunInterleaved_good_meets`, and
   `three_quarters_pow_three_log_succ_le_inv`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped ENNReal

namespace Vizing

open Bipartite EdgeGraph

namespace Sec3

/-! ### 1. Mathematical bridge: `WinnerWitness` → `ExtendsTo` and input list conversion -/

/-- Convert a `List ℕ` of edge indices `< m` into `List (Fin m)`. -/
def finListOfNatList (m : ℕ) (xs : List ℕ) (hlt : ∀ e ∈ xs, e < m) : List (Fin m) :=
  xs.pmap (fun i hi => (⟨i, hi⟩ : Fin m)) hlt

theorem finListOfNatList_length {m : ℕ} {xs : List ℕ} (hlt : ∀ e ∈ xs, e < m) :
    (finListOfNatList m xs hlt).length = xs.length := by
  simp [finListOfNatList]

theorem edgeNatList_finListOfNatList {m : ℕ} {xs : List ℕ} (hlt : ∀ e ∈ xs, e < m) :
    edgeNatList (finListOfNatList m xs hlt) = xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    have ha : a < m := hlt a (List.mem_cons_self ..)
    have ht : ∀ e ∈ t, e < m := fun e he => hlt e (List.mem_cons_of_mem _ he)
    simp only [finListOfNatList, List.pmap, edgeNatList, List.map_cons]
    exact congrArg (a :: ·) (ih ht)

theorem finListOfNatList_nodup {m : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ e ∈ xs, e < m) :
    (finListOfNatList m xs hlt).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  simp only [finListOfNatList, List.getElem_pmap, Fin.mk.injEq] at hab
  have ha : a.1 < xs.length := by simpa [finListOfNatList] using a.2
  have hb : b.1 < xs.length := by simpa [finListOfNatList] using b.2
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)

theorem finListOfNatList_toFinset {m : ℕ} {xs : List ℕ} (hlt : ∀ e ∈ xs, e < m) :
    (finListOfNatList m xs hlt).toFinset = Sec3Top.edgeFinsetOfList m xs := by
  ext e
  rw [List.mem_toFinset, Sec3Top.mem_edgeFinsetOfList_iff]
  simp only [finListOfNatList, List.mem_pmap]
  constructor
  · rintro ⟨a, ha, hfa⟩
    have : a = e.1 := congrArg Fin.val hfa
    exact this ▸ ha
  · intro he
    exact ⟨e.1, he, Fin.ext rfl⟩

theorem finListOfNatList_length_le {m : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ e ∈ xs, e < m) :
    xs.length ≤ m := by
  have h1 := Sec3Top.card_edgeFinsetOfList_of_nodup hnd hlt
  have h2 : (Sec3Top.edgeFinsetOfList m xs).card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **Correctness of a winning parallel copy**: from `WinnerWitness` (with `L.fSt.Φ' = ∅`,
`ForViewLiveInv`, `WhileInv`, and `¬ whileCond`), the committed coloring `L.fSt.χ` extends
`D.χ_base` to a subset `C ⊆ D.U` with `D.U.card ≤ 20 * Δ * C.card` and `1 ≤ C.card`. -/
theorem winnerWitness_extendsTo {w : ℕ} {D : Lemma32RunData} {hdr : ℕ}
    {slots : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β}
    {χs : ℕ → Fin D.cfg.m → Option ℕ} {numSets : ℕ → ℕ} {win : ℕ}
    (hRCtx : Lemma32RunCtxValid w D hdr)
    (hWin : WinnerWitness D slots χs numSets win) :
    ∃ L, (slots win).forLive = some L ∧
      ∃ C : Finset (Fin D.cfg.m),
        D.G.ExtendsTo D.cfg.Δ D.χ_base L.fSt.χ C ∧
        C ⊆ D.U ∧ D.U.card ≤ 20 * D.cfg.Δ * C.card ∧ 1 ≤ C.card := by
  obtain ⟨_, L, hfl, hPhi0, hFLI, hWInv, hnot, _⟩ := hWin
  refine ⟨L, hfl, ?_⟩
  let stMid : BipExtState (Fin D.cfg.m) :=
    ⟨χs win, (slots win).phiL.toFinset, (slots win).cL.toFinset, D.α, D.β⟩
  let ch₀ : BipExtChoices D.G D.cfg.Δ := Classical.choice (exists_bipExtChoices D.G D.cfg.Δ)
  let ch := withFirstActivePickPhi ch₀ L.M L.kAB L.kPhi hFLI.pufInv.sum_eq
  have hrun_eq : L.fSt = forLoopRun D.G D.cfg.Δ ch D.α D.β (initForLoopState stMid) := by
    have h1 := hFLI.agree_with_model ch₀
    dsimp only at h1
    rw [forLoopRun_empty D.G D.cfg.Δ ch D.α D.β hPhi0] at h1
    exact h1
  have h37 := lemma_3_7 (ch := ch) hRCtx.bip hRCtx.u_match hRCtx.α_in hRCtx.β_in hWInv
  rw [← hrun_eq] at h37
  have hdisj : Disjoint stMid.C L.fSt.colored :=
    Finset.disjoint_of_subset_right h37.2.2.1 hWInv.disjoint.symm
  have hcard_new : (stMid.C ∪ L.fSt.colored).card = stMid.C.card + L.fSt.colored.card :=
    Finset.card_union_of_disjoint hdisj
  have hC_sub_E : stMid.C ⊆ D.G.edges := hWInv.C_sub.trans hRCtx.u_match.1
  have hext : D.G.ExtendsTo D.cfg.Δ D.χ_base L.fSt.χ (stMid.C ∪ L.fSt.colored) :=
    hWInv.extends_init.trans hC_sub_E h37.2.1
  have hsub_U : stMid.C ∪ L.fSt.colored ⊆ D.U :=
    Finset.union_subset hWInv.C_sub (h37.2.2.1.trans hWInv.Phi_sub)
  have hge_U : D.U.card ≤ 10 * D.cfg.Δ * (stMid.Φ.card + stMid.C.card) := by
    change ¬ whileCond D.U D.cfg.Δ stMid at hnot
    unfold whileCond at hnot; omega
  have h20 : D.U.card ≤ 20 * D.cfg.Δ * (stMid.C ∪ L.fSt.colored).card := by
    have hhalf : stMid.Φ.card ≤ 2 * L.fSt.colored.card := h37.2.2.2.1
    have hsum_le : stMid.Φ.card + stMid.C.card ≤ 2 * (stMid.C ∪ L.fSt.colored).card := by omega
    calc D.U.card ≤ 10 * D.cfg.Δ * (stMid.Φ.card + stMid.C.card) := hge_U
      _ ≤ 10 * D.cfg.Δ * (2 * (stMid.C ∪ L.fSt.colored).card) := Nat.mul_le_mul_left _ hsum_le
      _ = 20 * D.cfg.Δ * (stMid.C ∪ L.fSt.colored).card := by ring
  have hpos_U : 0 < D.U.card := hRCtx.u_card_pos
  have hpos_new : 1 ≤ (stMid.C ∪ L.fSt.colored).card := by
    by_contra h0
    have hzero : (stMid.C ∪ L.fSt.colored).card = 0 := by omega
    rw [hzero, Nat.mul_zero] at h20
    omega
  exact ⟨stMid.C ∪ L.fSt.colored, hext, hsub_U, h20, hpos_new⟩

/-! ### 2. Batch procedures `lemma32BatchTail` and `lemma32Batch` -/

/-- Tail of a single parallel batch of Lemma 3.2: fills the pre-drawn random tape, runs the
interleaved virtual-clock scheduler across all `r` copies, commits/cleans up views and scratch,
and returns `1` iff a copy succeeded (`win < r`). -/
wram_def lemma32BatchTail (fFillTape fRun fCleanup : ℕ) (bh, uPtr, scrPtr) {
  r0 := fFillTape(mem[scrPtr + 13], mem[scrPtr + 8] * mem[scrPtr + 10], mem[scrPtr + 12])
  r := mem[scrPtr + 8]
  win := fRun(bh, scrPtr, uPtr)
  r0 := fCleanup(bh, scrPtr, win)
  if win < r {
    return 1
  } else {
    return 0
  }
}

/-- Complete single parallel batch of Lemma 3.2: prepares the batch layout (`fPrep`) and executes
`fTail` (`fillRandTape` → `lemma32RunInterleaved` → `lemma32ParCleanup`). -/
wram_def lemma32Batch (fPrep fTail : ℕ) (bh, uPtr, uLen, scrPtr) {
  r0 := fPrep(bh, uLen, scrPtr)
  ok := fTail(bh, uPtr, scrPtr)
  return ok
}

/-! ### 3. Specifications and cost formula for `lemma32BatchTail` and `lemma32Batch` -/

/-- Pre-tape batch state handed from `lemma32ParPrep` into `lemma32BatchTail`. -/
structure Lemma32BatchTailData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  uList : List (Fin cfg.m)
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  baseABL : List ℕ

/-- Post-prep static validity shared by `lemma32BatchTail_meets` and `lemma32BatchTail_meetsP`. -/
structure Lemma32BatchTailValid (w : ℕ) (T : Lemma32BatchTailData) (scrPtr : ℕ) : Prop where
  bip : T.G.toSimpleGraph.IsBipartite
  Δ_ge : 2 ≤ T.cfg.Δ
  Δ_le_m : T.cfg.Δ ≤ T.cfg.m
  u_match : T.G.IsMatching T.U
  u_nodup : T.uList.Nodup
  u_finset : T.uList.toFinset = T.U
  u_pos : 1 ≤ T.uList.length
  u_le_m : T.uList.length ≤ T.cfg.m
  χ_part : T.G.IsPartialColoring T.cfg.Δ T.χ_base
  u_uncol : ∀ e ∈ T.U, T.χ_base e = none
  twoLC : T.G.IsTwoLeastCommon T.cfg.Δ T.χ_base T.α T.β
  baseAB : BaseABSpec T.G T.χ_base T.α T.β T.kBaseA T.baseABL
  baseAB_le_div : T.baseABL.length ≤ 2 * T.cfg.m / T.cfg.Δ
  baseAB_le_m : T.baseABL.length ≤ T.cfg.m
  wb : lemma32ParWordBound T.cfg.n T.cfg.m T.cfg.Δ < 2 ^ w
  scr_end : scrPtr + lemma32ParScratchSize T.cfg.n T.cfg.m T.cfg.Δ ≤ 2 ^ w

theorem Lemma32BatchTailValid.baseAB_le_B {w : ℕ} {T : Lemma32BatchTailData} {scrPtr : ℕ}
    (h : Lemma32BatchTailValid w T scrPtr) :
    T.baseABL.length ≤ parBudget T.cfg.m T.cfg.Δ := by
  have h1 : 2 * T.cfg.m / T.cfg.Δ ≤ 68 * T.cfg.m / T.cfg.Δ :=
    Nat.div_le_div_right (by omega)
  unfold parBudget singleWhileBudget
  have := h.baseAB_le_div
  omega

theorem Lemma32BatchTailValid.toRunCtx {w : ℕ} {T : Lemma32BatchTailData} {scrPtr : ℕ}
    (h : Lemma32BatchTailValid w T scrPtr) {xs : List ℕ}
    (hxs : xs.length = parCopies T.cfg.n * parMaxDraws T.cfg.m T.cfg.Δ) :
    Lemma32RunCtxValid w
      ⟨T.cfg, T.G, T.χ_base, T.missL0, T.U, T.uList, 2 ^ ceilLog2 T.uList.length - 1,
       T.α, T.β, T.kBaseA, T.baseABL, xs⟩ scrPtr :=
  ⟨h.bip, h.Δ_ge, h.Δ_le_m, h.u_match, h.u_nodup, h.u_finset, h.u_pos, h.u_le_m,
   h.twoLC.1, h.twoLC.2.1, h.twoLC.2.2.1, h.χ_part, h.u_uncol,
   h.baseAB, h.baseAB_le_B, hxs, h.wb, h.scr_end⟩

/-- Specification of `lemma32BatchTail` parameterized by `AllowFail : Prop` (`True` for all-`ω`
`Meets`, `False` for high-probability `MeetsP`). -/
def lemma32BatchTailSpec (w : ℕ) (AllowFail : Prop) : Spec Lemma32BatchTailData where
  pre T args := ⨆ (bh : ℕ) (uPtr : ℕ) (scrPtr : ℕ),
    ⌜args = [bh, uPtr, scrPtr] ∧
      Lemma32BatchTailValid w T scrPtr⌝ *
    bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0 *
    Assn.list scrPtr (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ T.uList.length
      (2 ^ ceilLog2 T.uList.length - 1) T.α T.β T.kBaseA T.baseABL.length) *
    Assn.list (parBaseAB scrPtr) T.baseABL *
    Assn.free (parBaseAB scrPtr + T.baseABL.length) (T.cfg.m - T.baseABL.length) *
    Assn.free (parTapeBase scrPtr T.cfg.m) (parCopies T.cfg.n * parMaxDraws T.cfg.m T.cfg.Δ) *
    Assn.list uPtr (edgeNatList T.uList) *
    copySlots (parCtrlBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ)
      (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ
      (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) (parCopies T.cfg.n) *
    bipViews (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg (parViewCap T.cfg.m T.cfg.Δ)
      T.G T.χ_base T.missL0 (fun _ => T.χ_base) (fun _ => 0) (parCopies T.cfg.n)
  post T args ret := ⨆ (bh : ℕ) (uPtr : ℕ) (scrPtr : ℕ) (χ' : Fin T.cfg.m → Option ℕ),
    ⌜args = [bh, uPtr, scrPtr] ∧
      (ret = 0 ∨ ret = 1) ∧
      (ret = 0 → AllowFail ∧ χ' = T.χ_base) ∧
      (ret = 1 → ∃ C : Finset (Fin T.cfg.m),
        T.G.ExtendsTo T.cfg.Δ T.χ_base χ' C ∧ C ⊆ T.U ∧ T.U.card ≤ 20 * T.cfg.Δ * C.card ∧ 1 ≤ C.card)⌝ *
    bipBase bh T.cfg T.G χ' *
    Assn.list uPtr (edgeNatList T.uList) *
    Assn.free scrPtr (lemma32ParScratchSize T.cfg.n T.cfg.m T.cfg.Δ)

/-- Specification of `lemma32Batch` on `Sec3Top.Lemma32Input`, parameterized by `AllowFail : Prop`. -/
def lemma32BatchSpec (w : ℕ) (AllowFail : Prop) : Spec Sec3Top.Lemma32Input where
  pre x args :=
    let U := Sec3Top.edgeFinsetOfList x.cfg.m x.uList
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ),
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        x.G.toSimpleGraph.IsBipartite ∧
        2 ≤ x.cfg.Δ ∧
        x.cfg.Δ ≤ x.cfg.m ∧
        x.uList.Nodup ∧
        0 < x.uList.length ∧
        (∀ e ∈ x.uList, e < x.cfg.m) ∧
        x.G.IsMatching U ∧
        (∀ e ∈ U, x.χ e = none) ∧
        lemma32ParWordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ w⌝ *
      bipBase h x.cfg x.G x.χ *
      Assn.list uPtr x.uList *
      Assn.free scrPtr (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ)
  post x args ret :=
    let U := Sec3Top.edgeFinsetOfList x.cfg.m x.uList
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ) (χ' : Fin x.cfg.m → Option ℕ),
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        (ret = 0 ∨ ret = 1) ∧
        (ret = 0 → AllowFail ∧ χ' = x.χ) ∧
        (ret = 1 → ∃ C : Finset (Fin x.cfg.m),
          x.G.ExtendsTo x.cfg.Δ x.χ χ' C ∧ C ⊆ U ∧ U.card ≤ 20 * x.cfg.Δ * C.card ∧ 1 ≤ C.card)⌝ *
      bipBase h x.cfg x.G χ' *
      Assn.list uPtr x.uList *
      Assn.free scrPtr (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ)

/-- Step-cost bound for `lemma32BatchTail`. -/
def lemma32BatchTailCost (stepCred KSetup KStep KClean n m Δ : ℕ) : ℕ :=
  lemma32RunCost stepCred KSetup KStep n m Δ +
  (KClean + 360) * (parCopies n * (parBudget m Δ + 1)) + 300

/-- Step-cost bound for `lemma32Batch`. -/
def lemma32BatchCost (KPrep stepCred KSetup KStep KClean n m Δ : ℕ) : ℕ :=
  lemma32BatchTailCost stepCred KSetup KStep KClean n m Δ +
  KPrep * (parCopies n + m / Δ + Nat.log 2 (max n 2) + 3) + 800

/-! ### 4. All-`ω` deterministic proofs (`lemma32BatchTail_meets` and `lemma32Batch_meets`) -/

/-- Helper: pin any assertion `P` by introducing an existential over its concrete heap `h0`. -/
private theorem le_iSup_pinAssn (P : Assn) : P ≤ ⨆ h0 : Heap, pinAssn P h0 :=
  fun h c hP => by rw [Assn.iSup_apply]; exact ⟨h, rfl, hP⟩

/-- All-`ω` deterministic `Meets` for `lemma32BatchTail` (returns `0` or `1`). -/
theorem lemma32BatchTail_meets {w : ℕ} {p : Program}
    {f fFillTape fRun fCleanup fAdv stepCred KSetup KStep KClean : ℕ}
    (hp : p.procs[f]? = some (lemma32BatchTail fFillTape fRun fCleanup))
    (hpFill : p.procs[fFillTape]? = some fillRandTape)
    (hpRun : p.procs[fRun]? = some (lemma32RunInterleaved fAdv))
    (hAdv : ∀ h_base, Meets w p fAdv
      ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 140))
    (hClean : Meets w p fCleanup ((lemma32ParCleanupSpec w).withCost fun D _ =>
      KClean * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) + 80)) :
    Meets w p f ((lemma32BatchTailSpec w True).withCost fun T _ =>
      lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ) := by
  have hFill := fillRandTape_meets (w := w) hpFill
  sep_enter T with hTV
  sep_words
  set r := parCopies T.cfg.n
  set B := parBudget T.cfg.m T.cfg.Δ
  set maxDraws := parMaxDraws T.cfg.m T.cfg.Δ
  set b := ceilLog2 T.uList.length
  have hwb := hTV.wb; unfold lemma32ParWordBound at hwb
  have hscr := hTV.scr_end
  have h2u : 2 * T.uList.length ≤ 2 ^ w := by
    have : T.uList.length ≤ T.cfg.m := hTV.u_le_m
    have hsq : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) ^ 2 := by
      have : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) * (T.cfg.n + T.cfg.m + 2) := by nlinarith
      simpa only [sq] using this
    omega
  have hb_le : b ≤ w := ceilLog2_le_of_two_mul_lt hTV.u_pos h2u
  have hr_ge : 6 ≤ r := parCopies_ge_six T.cfg.n
  have htb_lt : parTapeBase scrPtr T.cfg.m + r * maxDraws < 2 ^ w := by
    unfold lemma32ParScratchSize at hscr; dsimp only at hscr
    unfold parTapeBase
    change scrPtr + (20 + T.cfg.m + r * maxDraws + 8 * r +
      r * copyBlockStride T.cfg.n T.cfg.m T.cfg.Δ +
      bipMultiViewSpace T.cfg.n T.cfg.m T.cfg.Δ (parViewCap T.cfg.m T.cfg.Δ) r) ≤ 2 ^ w at hscr
    omega
  have hw1 : 1 < 2 ^ w := by omega
  have hhdr_len : (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ T.uList.length
      (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length).length = 20 := rfl
  -- 1. Fill the random tape and load `r`
  have hmul_lt : (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ T.uList.length
      (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length)[8] *
      (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ T.uList.length
      (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length)[10] < 2 ^ w := by
    simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ]
    dsimp only [r, maxDraws] at htb_lt; omega
  sep_step from (parTapeBase scrPtr T.cfg.m, r * maxDraws, b)
  have hxs_len : xs.length = r * maxDraws := by assumption
  sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hr_1
  have hr_eq : r_1 = r := hr_1; clear hr_1; subst hr_eq
  -- 2. Pin `bipBaseFrozen` heap `h_base` and invoke `lemma32RunInterleaved_all_meets`
  sep_apply (le_iSup_pinAssn (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0))
  let D : Lemma32RunData :=
    ⟨T.cfg, T.G, T.χ_base, T.missL0, T.U, T.uList, 2 ^ b - 1, T.α, T.β, T.kBaseA, T.baseABL, xs⟩
  have hRunAll := lemma32RunInterleaved_all_meets (D := D) (h_base := h0) hpRun (hAdv h0)
  have hcsv_eq : copySlots (parCtrlBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ)
      (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ
      (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) r *
      bipViews (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg (parViewCap T.cfg.m T.cfg.Δ)
        T.G T.χ_base T.missL0 (fun _ => T.χ_base) (fun _ => 0) r =
      copySlotsViews scrPtr D (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j)
        (fun _ => T.χ_base) (fun _ => 0) := rfl
  sep_apply hcsv_eq.le
  have hRCtx : Lemma32RunCtxValid w D scrPtr := hTV.toRunCtx hxs_len
  sep_step from () with hwin_le _ hCleanAll hWinWit
  sep_apply (pinAssn_le (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0) h0)
  have hcsv_unfold : copySlotsViews scrPtr D slots χs numSets =
      copySlots (parCtrlBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ)
        (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ slots r *
      bipViews (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg (parViewCap T.cfg.m T.cfg.Δ)
        T.G T.χ_base T.missL0 χs numSets r := rfl
  sep_apply hcsv_unfold.le
  -- 3. Cleanup & commit winner (if `win < r`)
  let CD : Lemma32ParCleanupData :=
    ⟨T.cfg, T.G, T.χ_base, T.missL0, T.U, T.uList.length, 2 ^ b - 1, T.α, T.β, T.kBaseA,
     T.baseABL, xs, slots, χs, numSets, win, (slots win).forLive⟩
  have hwin_clean : win < r →
      ∃ L, CD.winLive = some L ∧ (slots win).phase = .forPhase ∧ (slots win).forLive = some L ∧
        numSets win + 4 * L.M.K ≤ parViewCap T.cfg.m T.cfg.Δ ∧
        ForViewLiveInv T.G T.cfg.Δ T.α T.β (slots win).phiL.toFinset (χs win) L := by
    intro hlt
    obtain ⟨hph, L, hfl, _, hFLI, _, _, hns⟩ := hWinWit hlt
    exact ⟨L, hfl, hph, hfl, hns, hFLI⟩
  have hCD_match : CD.G.IsMatching CD.U := hTV.u_match
  have hCD_len_m : CD.baseABL.length ≤ CD.cfg.m := hTV.baseAB_le_m
  have hCD_len_B : CD.baseABL.length ≤ parBudget CD.cfg.m CD.cfg.Δ := hTV.baseAB_le_B
  sep_step from CD
  -- 4. Branch `if win < r { return 1 } else { return 0 }`
  sep_step
  · -- `win < r`: return `1` with `ExtendsTo`!
    obtain ⟨L, hfl, C, hExt, hCU, h20, hC1⟩ := winnerWitness_extendsTo hRCtx (hWinWit hcond)
    have hchi_eq : cleanupOutChi CD = L.fSt.χ := by
      unfold cleanupOutChi CD; simp [hfl, hcond, r]
    rw [hchi_eq]
    have hmd : r * maxDraws = 8 * (r * (B + 1)) := by
      unfold maxDraws parMaxDraws parHorizon singleWhileHorizon B parBudget; ring
    have hcost : 45 * (r * maxDraws) + 25 + lemma32RunCost stepCred KSetup KStep T.cfg.n T.cfg.m T.cfg.Δ +
        KClean * (r * (B + 1)) + 80 + 120 ≤
        lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ := by
      unfold lemma32BatchTailCost
      dsimp only [r, B] at hmd ⊢
      rw [hmd]; ring_nf; omega
    sep_run
    · push_cast at hcost ⊢; linarith
    · exact fun _ => ⟨C, hExt, hCU, h20, hC1⟩
  · -- `win = r`: return `0` with `χ_base` unchanged!
    have hchi_eq : cleanupOutChi CD = T.χ_base := by
      unfold cleanupOutChi CD
      cases (slots win).forLive <;> simp [hcond, r]
    rw [hchi_eq]
    have hmd : r * maxDraws = 8 * (r * (B + 1)) := by
      unfold maxDraws parMaxDraws parHorizon singleWhileHorizon B parBudget; ring
    have hcost : 45 * (r * maxDraws) + 25 + lemma32RunCost stepCred KSetup KStep T.cfg.n T.cfg.m T.cfg.Δ +
        KClean * (r * (B + 1)) + 80 + 120 ≤
        lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ := by
      unfold lemma32BatchTailCost
      dsimp only [r, B] at hmd ⊢
      rw [hmd]; ring_nf; omega
    sep_run
    push_cast at hcost ⊢; linarith

/-- All-`ω` deterministic `Meets` for `lemma32Batch` (returns `0` or `1`). -/
theorem lemma32Batch_meets {w : ℕ} {p : Program}
    {f fPrep fTail KPrep stepCred KSetup KStep KClean : ℕ}
    (hp : p.procs[f]? = some (lemma32Batch fPrep fTail))
    (hPrep : Meets w p fPrep ((lemma32ParPrepSpec w).withCost fun D _ =>
      KPrep * (parCopies D.cfg.n + D.cfg.m / D.cfg.Δ + ceilLog2 D.lenU + 2) + 400))
    (hTail : Meets w p fTail ((lemma32BatchTailSpec w True).withCost fun T _ =>
      lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ)) :
    Meets w p f ((lemma32BatchSpec w True).withCost fun x _ =>
      lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ) := by
  sep_enter x with hbip hΔ2 hΔm hnd hu_pos hu_lt hmatch huncol hwb
  have hscr_list : Assn.free scrPtr (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ) =
      Assn.list scrPtr (List.replicate (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ) 0) := rfl
  sep_apply hscr_list.le
  sep_words
  have hscr_end : scrPtr + lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ ≤ 2 ^ w := by
    have hne : List.replicate (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ) 0 ≠ [] := by
      simp [lemma32ParScratchSize]
    simpa only [List.length_replicate] using
      ‹List.replicate (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ) 0 ≠ [] →
        scrPtr + (List.replicate (lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ) 0).length ≤ 2 ^ w› hne
  sep_apply hscr_list.symm.le
  have hχ_part : x.G.IsPartialColoring x.cfg.Δ x.χ := by assumption
  have hu_le_m : x.uList.length ≤ x.cfg.m := finListOfNatList_length_le hnd hu_lt
  let uFin : List (Fin x.cfg.m) := finListOfNatList x.cfg.m x.uList hu_lt
  have huFin_len : uFin.length = x.uList.length := finListOfNatList_length hu_lt
  have huFin_nat : edgeNatList uFin = x.uList := edgeNatList_finListOfNatList hu_lt
  have huFin_nd : uFin.Nodup := finListOfNatList_nodup hnd hu_lt
  have huFin_fs : uFin.toFinset = Sec3Top.edgeFinsetOfList x.cfg.m x.uList :=
    finListOfNatList_toFinset hu_lt
  -- 1. Prepare batch layout
  sep_step from (⟨x.cfg, x.G, x.χ, x.uList.length⟩ : Lemma32ParPrepData)
    with h2lc hBaseAB hlen_div hlen_m
  -- 2. Call `fTail`
  let T : Lemma32BatchTailData :=
    ⟨x.cfg, x.G, x.χ, missL0, Sec3Top.edgeFinsetOfList x.cfg.m x.uList, uFin, α, β, kBaseA, baseABL⟩
  have hTV : Lemma32BatchTailValid w T scrPtr :=
    ⟨hbip, hΔ2, hΔm, hmatch, huFin_nd, huFin_fs, by rw [huFin_len]; exact hu_pos,
     by rw [huFin_len]; exact hu_le_m, hχ_part, huncol,
     h2lc, hBaseAB, hlen_div, hlen_m, hwb, hscr_end⟩
  have hu_eq : Assn.list uPtr x.uList = Assn.list uPtr (edgeNatList T.uList) := by
    rw [show T.uList = uFin from rfl, huFin_nat]
  have hhdr_eq :
      parBatchHdr scrPtr x.cfg.n x.cfg.m x.cfg.Δ x.uList.length (2 ^ ceilLog2 x.uList.length - 1) α β kBaseA baseABL.length =
      parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ T.uList.length (2 ^ ceilLog2 T.uList.length - 1) T.α T.β T.kBaseA T.baseABL.length := by
    dsimp only [T]; rw [huFin_len]
  sep_apply hu_eq.le
  sep_apply (congrArg (Assn.list scrPtr) hhdr_eq).le
  sep_step from T with hret01 hret0 hret1
  sep_apply hu_eq.symm.le
  sep_run
  have hcl : ceilLog2 x.uList.length ≤ Nat.log 2 (max x.cfg.n 2) + 1 := by
    have hu_le_n : x.uList.length ≤ x.cfg.n := by
      have h2 := hmatch.two_mul_card_le
      rw [Sec3Top.card_edgeFinsetOfList_of_nodup hnd hu_lt, Fintype.card_fin] at h2
      omega
    unfold ceilLog2
    split_ifs with h1
    · omega
    · have hle : x.uList.length - 1 ≤ max x.cfg.n 2 := by omega
      have := Nat.log_mono_right (b := 2) hle
      omega
  have hcost : KPrep * (parCopies x.cfg.n + x.cfg.m / x.cfg.Δ + ceilLog2 x.uList.length + 2) + 400 +
      lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ + 200 ≤
      lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ := by
    unfold lemma32BatchCost
    have h1 : KPrep * (parCopies x.cfg.n + x.cfg.m / x.cfg.Δ + ceilLog2 x.uList.length + 2) ≤
        KPrep * (parCopies x.cfg.n + x.cfg.m / x.cfg.Δ + Nat.log 2 (max x.cfg.n 2) + 3) := by
      refine Nat.mul_le_mul_left KPrep ?_; omega
    omega
  push_cast at hcost ⊢; linarith

/-! ### 5. High-probability proofs (`lemma32BatchTail_meetsP` and `lemma32Batch_meetsP`) -/

/-- Pointwise uniqueness of disjoint heap decompositions with matching right-hand domain. -/
private theorem heap_eq_of_union_eq_of_dom_iff {h₁ h₂ h₁' h₂' : Heap}
    (hu : h₁.union h₂ = h₁'.union h₂')
    (hd : h₁.Disjoint h₂) (hd' : h₁'.Disjoint h₂')
    (hdom : ∀ a, h₂ a ≠ none ↔ h₂' a ≠ none) :
    h₁ = h₁' ∧ h₂ = h₂' := by
  have h1 : h₁ = h₁' := by
    funext a
    by_cases h : h₂ a = none
    · have h' : h₂' a = none := by by_contra hne; exact ((hdom a).mpr hne) h
      have ha := congrFun hu a
      simp only [Heap.union, h, h', Option.or] at ha
      cases h1a : h₁ a <;> cases h1'a : h₁' a <;> simp_all
    · have h' : h₂' a ≠ none := (hdom a).mp h
      have h1a : h₁ a = none := (hd a).resolve_right h
      have h1'a : h₁' a = none := (hd' a).resolve_right h'
      rw [h1a, h1'a]
  have h2 : h₂ = h₂' := by
    funext a
    by_cases h : h₂ a = none
    · have h' : h₂' a = none := by by_contra hne; exact ((hdom a).mpr hne) h
      rw [h, h']
    · have h' : h₂' a ≠ none := (hdom a).mp h
      have h1a : h₁ a = none := (hd a).resolve_right h
      have h1'a : h₁' a = none := (hd' a).resolve_right h'
      have ha := congrFun hu a
      simp only [Heap.union, h1a, h1'a, Option.or] at ha
      exact ha
  exact ⟨h1, h2⟩

private theorem list_dom_rev {a : ℕ} {L : List ℕ} {h : Heap} {c : ℤ}
    (hl : Assn.list a L h c) {x : ℕ} (hr : a ≤ x ∧ x < a + L.length) : h x ≠ none := by
  induction L generalizing a h c with
  | nil => simp at hr; omega
  | cons v t ih =>
    obtain ⟨h1, h2, _, _, _, rfl, _, ⟨rfl, _⟩, ht⟩ := hl
    rw [union_ne_none_iff]
    by_cases hx : x = a
    · subst hx; left; simp [Heap.single]
    · right; exact ih ht ⟨by omega, by simp at hr; omega⟩

private theorem mem_list_at {a : ℕ} {L : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hl : Assn.list a L h c) (hin : h.In mem) {i : ℕ} (hi : i < L.length) :
    mem (a + i) = L[i] := by
  have hpt := Assn.list_le_pointsTo hi h c hl
  obtain ⟨h1, _, _, _, hd, rfl, _, ⟨rfl, _⟩, _⟩ := hpt
  exact ((Heap.in_union hd).mp hin).1 (a + i) L[i] (by simp [Heap.single])

/-- Domain of `Assn.list a L` is exact: `h x ≠ none ↔ a ≤ x ∧ x < a + L.length`. -/
private theorem list_dom_iff {a : ℕ} {L : List ℕ} {h : Heap} {c : ℤ}
    (hl : Assn.list a L h c) (x : ℕ) :
    h x ≠ none ↔ a ≤ x ∧ x < a + L.length :=
  ⟨fun hne => Assn.list_dom hl hne, fun hr => list_dom_rev hl hr⟩

/-- Domain of `Assn.free a k` is exact: `h x ≠ none ↔ a ≤ x ∧ x < a + k`. -/
private theorem free_dom_iff {a k : ℕ} {h : Heap} {c : ℤ}
    (hf : Assn.free a k h c) (x : ℕ) :
    h x ≠ none ↔ a ≤ x ∧ x < a + k := by
  simpa only [List.length_replicate] using list_dom_iff hf x

/-- Domain of `copySlotsRange` for `CopySlotState.init` is independent of the heap values. -/
private theorem copySlotsRange_init_dom_iff {ctrlBase copyBase n m Δ α β kBaseA : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {U : Finset (Fin m)} {χ_base : Fin m → Option ℕ}
    {baseABL : List ℕ}
    (hχ : G.IsPartialColoring Δ χ_base) (hu : ∀ e ∈ U, χ_base e = none)
    (hup : 0 < U.card) (hab : BaseABSpec G χ_base α β kBaseA baseABL) (hαβ : α ≠ β)
    {lo len : ℕ} {h₁ h₂ : Heap} {c₁ c₂ : ℤ}
    (hr₁ : copySlotsRange ctrlBase copyBase n m Δ (fun j => CopySlotState.init G Δ α β j) lo len h₁ c₁)
    (hr₂ : copySlotsRange ctrlBase copyBase n m Δ (fun j => CopySlotState.init G Δ α β j) lo len h₂ c₂)
    (x : ℕ) :
    h₁ x ≠ none ↔ h₂ x ≠ none := by
  induction len generalizing lo h₁ h₂ c₁ c₂ with
  | zero =>
    obtain ⟨rfl, _⟩ := hr₁; obtain ⟨rfl, _⟩ := hr₂; rfl
  | succ len' ih =>
    obtain ⟨ha1, hb1, _, _, _, rfl, _, ha1', hb1'⟩ := hr₁
    obtain ⟨ha2, hb2, _, _, _, rfl, _, ha2', hb2'⟩ := hr₂
    rw [union_ne_none_iff, union_ne_none_iff]
    have hInv := CopySlotInv.init hχ hu hup hab hαβ lo
    rw [copySlotMem_dom hInv ha1', copySlotMem_dom hInv ha2', ih hb1' hb2']

/-- Domain of `bipViewsRange` is independent of the heap values. -/
private theorem bipViewsRange_dom_iff {baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs : ℕ → Fin cfg.m → Option ℕ} {ns : ℕ → ℕ}
    {lo len : ℕ} {h₁ h₂ : Heap} {c₁ c₂ : ℤ}
    (hr₁ : bipViewsRange baseV cfg cap G χ_base missL0 χs ns lo len h₁ c₁)
    (hr₂ : bipViewsRange baseV cfg cap G χ_base missL0 χs ns lo len h₂ c₂)
    (x : ℕ) :
    h₁ x ≠ none ↔ h₂ x ≠ none := by
  induction len generalizing lo h₁ h₂ c₁ c₂ with
  | zero =>
    obtain ⟨rfl, _⟩ := hr₁; obtain ⟨rfl, _⟩ := hr₂; rfl
  | succ len' ih =>
    obtain ⟨ha1, hb1, _, _, _, rfl, _, ha1', hb1'⟩ := hr₁
    obtain ⟨ha2, hb2, _, _, _, rfl, _, ha2', hb2'⟩ := hr₂
    rw [union_ne_none_iff, union_ne_none_iff]
    rw [bipView_dom ha1', bipView_dom ha2', ih hb1' hb2']

/-- Helper: extract value bound `< 2 ^ w` on a left/right sub-heap of a union. -/
private theorem valsOk_union_left {w : ℕ} {h₁ h₂ : Heap}
    (h : ∀ a v, (h₁.union h₂) a = some v → v < 2 ^ w) :
    ∀ a v, h₁ a = some v → v < 2 ^ w := fun a v ha =>
  h a v (by simp [Heap.union, ha])

private theorem valsOk_union_right {w : ℕ} {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂)
    (h : ∀ a v, (h₁.union h₂) a = some v → v < 2 ^ w) :
    ∀ a v, h₂ a = some v → v < 2 ^ w := fun a v ha =>
  h a v (by
    have h1 : h₁ a = none := (hd a).resolve_right (by simp [ha])
    simp [Heap.union, h1, ha])

/-- Extract graph facts (`G.edges = univ`, `G.maxDeg ≤ cfg.Δ`) from `bipBaseFrozen`. -/
private theorem bipBaseFrozen_graph_facts {bh : ℕ} {cfg : BipBaseCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ : Fin cfg.m → Option ℕ} {missL0 : ℕ → List ℕ}
    {h : Heap} {c : ℤ} (hb : bipBaseFrozen bh cfg G χ missL0 h c) :
    G.edges = Finset.univ ∧ G.maxDeg ≤ cfg.Δ := by
  unfold bipBaseFrozen at hb
  simp only [Assn.iSup_apply] at hb
  obtain ⟨_, _, _, _, _, _, _, _, hb'⟩ := hb
  obtain ⟨h9, _, _, _, _, _, _, h9', _⟩ := hb'
  obtain ⟨h8, _, _, _, _, _, _, h8', _⟩ := h9'
  obtain ⟨h7, _, _, _, _, _, _, h7', _⟩ := h8'
  obtain ⟨h6, _, _, _, _, _, _, h6', _⟩ := h7'
  obtain ⟨h5, _, _, _, _, _, _, h5', _⟩ := h6'
  obtain ⟨h4, _, _, _, _, _, _, h4', _⟩ := h5'
  obtain ⟨h3, _, _, _, _, _, _, h3', _⟩ := h4'
  obtain ⟨h2, _, _, _, _, _, _, h2', _⟩ := h3'
  obtain ⟨h1, _, _, _, _, _, _, h1', _⟩ := h2'
  obtain ⟨hinv, _⟩ := Assn.pure_mul_apply.mp h1'
  exact ⟨hinv.graphRep.edges_univ, hinv.maxDeg_le⟩

/-- Extract `G.IsPartialColoring cfg.Δ χ` from `bipBase`. -/
private theorem bipBase_isPartial {bh : ℕ} {cfg : BipBaseCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ : Fin cfg.m → Option ℕ}
    {h : Heap} {c : ℤ} (hb : bipBase bh cfg G χ h c) :
    G.IsPartialColoring cfg.Δ χ := by
  unfold bipBase at hb
  simp only [Assn.iSup_apply] at hb
  obtain ⟨_, _, _, _, _, _, _, _, hb'⟩ := hb
  obtain ⟨h9, _, _, _, _, _, _, h9', _⟩ := hb'
  obtain ⟨h8, _, _, _, _, _, _, h8', _⟩ := h9'
  obtain ⟨h7, _, _, _, _, _, _, h7', _⟩ := h8'
  obtain ⟨h6, _, _, _, _, _, _, h6', _⟩ := h7'
  obtain ⟨h5, _, _, _, _, _, _, h5', _⟩ := h6'
  obtain ⟨h4, _, _, _, _, _, _, h4', _⟩ := h5'
  obtain ⟨h3, _, _, _, _, _, _, h3', _⟩ := h4'
  obtain ⟨h2, _, _, _, _, _, _, h2', _⟩ := h3'
  obtain ⟨h1, _, _, _, _, _, _, h1', _⟩ := h2'
  obtain ⟨hinv, _⟩ := Assn.pure_mul_apply.mp h1'
  exact hinv.isPartial

private theorem copySlotsRange_dom_at' {ctrlBase copyBase n m Δ α β : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {U : Finset (Fin m)} {χ_base : Fin m → Option ℕ}
    {baseABL : List ℕ} {slots : ℕ → CopySlotState G Δ α β}
    {χs : ℕ → Fin m → Option ℕ} {numSets : ℕ → ℕ}
    {lo len : ℕ} {h : Heap} {c : ℤ}
    (hr : copySlotsRange ctrlBase copyBase n m Δ slots lo len h c)
    {k : ℕ} (hk1 : lo ≤ k) (hk2 : k < lo + len)
    {tick : ℕ} (hInv : CopySlotInv G U χ_base baseABL k tick (slots k) (χs k) (numSets k))
    {a : ℕ} (ha : copyBlockAddr copyBase n m Δ k ≤ a ∧
      a < copyBlockAddr copyBase n m Δ k + copyBlockStride n m Δ) :
    h a ≠ none := by
  induction len generalizing lo h c with
  | zero => omega
  | succ len' ih =>
    obtain ⟨h1, h2, _, _, _, rfl, _, h1', h2'⟩ := hr
    rw [union_ne_none_iff]
    by_cases hkeq : k = lo
    · subst hkeq
      exact Or.inl ((copySlotMem_dom hInv h1' a).mpr (Or.inr ha))
    · exact Or.inr (ih h2' (by omega) (by omega))

private theorem bipViewsRange_dom_at' {baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs : ℕ → Fin cfg.m → Option ℕ} {numSets : ℕ → ℕ}
    {lo len : ℕ} {h : Heap} {c : ℤ}
    (hr : bipViewsRange baseV cfg cap G χ_base missL0 χs numSets lo len h c)
    {k : ℕ} (hk1 : lo ≤ k) (hk2 : k < lo + len)
    {a : ℕ} (ha : viewRW (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap k) cfg.n cfg.m cfg.Δ cap a) :
    h a ≠ none := by
  induction len generalizing lo h c with
  | zero => omega
  | succ len' ih =>
    obtain ⟨h1, h2, _, _, _, rfl, _, h1', h2'⟩ := hr
    rw [union_ne_none_iff]
    by_cases hkeq : k = lo
    · subst hkeq
      exact Or.inl ((bipView_dom h1' a).mpr ha)
    · exact Or.inr (ih h2' (by omega) (by omega))

/-- Build `IsoCopyCtx` for copy `j` from the concrete pre-tape heaps `h_base`, `h_slots`, `h_views`. -/
private noncomputable def mkIsoCopyCtx {w : ℕ} {p : Program} {stepCred : ℕ}
    (P : Alg1StepProcs p)
    (hWS : Meets w p P.fWhileStep ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0))
    {T : Lemma32BatchTailData} {bh scrPtr : ℕ}
    (hTV : Lemma32BatchTailValid w T scrPtr)
    {h_base h_slots h_views : Heap} {c_base c_slots c_views : ℤ}
    (hb_ok : bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0 h_base c_base)
    (hsl_ok : copySlots (parCtrlBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ)
      (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ
      (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) (parCopies T.cfg.n) h_slots c_slots)
    (hvw_ok : bipViews (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg (parViewCap T.cfg.m T.cfg.Δ)
      T.G T.χ_base T.missL0 (fun _ => T.χ_base) (fun _ => 0) (parCopies T.cfg.n) h_views c_views)
    (hd_b_sv : h_base.Disjoint (h_slots.union h_views))
    (hd_sl_vw : h_slots.Disjoint h_views)
    (hok_b : h_base.AddrOk w)
    (j : Fin (parCopies T.cfg.n)) : IsoCopyCtx w p stepCred where
  P := P
  hWS := hWS
  cfg := T.cfg
  G := T.G
  χ_base := T.χ_base
  missL0 := T.missL0
  U := T.U
  α := T.α
  β := T.β
  bh := bh
  vh := bipViewAddr (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ
    (parViewCap T.cfg.m T.cfg.Δ) j.1
  cb := copyBlockAddr (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ j.1
  h_base := h_base
  h_base_ok := zeroCredit_bipBaseFrozen _ _ _ _ _ h_base c_base hb_ok ▸ hb_ok
  h_base_addr := hok_b
  h_edges := (bipBaseFrozen_graph_facts hb_ok).1
  hΔ_ge := by have := hTV.Δ_ge; omega
  hΔ_max := (bipBaseFrozen_graph_facts hb_ok).2
  hΔ_le_m := hTV.Δ_le_m
  hU_match := hTV.u_match
  hU_pos := by rw [← hTV.u_finset, List.toFinset_card_of_nodup hTV.u_nodup]; exact hTV.u_pos
  hχ_part := hTV.χ_part
  hU_uncol := hTV.u_uncol
  hlc := hTV.twoLC
  hα_in := hTV.twoLC.1
  hβ_in := hTV.twoLC.2.1
  hαβ := hTV.twoLC.2.2.1
  hbh_w := by
    have hbh1 := bipBaseFrozen_bh1_some hb_ok
    have := hok_b (bh + 1) _ hbh1
    omega
  hvh_w := by
    have hscr := hTV.scr_end
    unfold lemma32ParScratchSize bipMultiViewSpace at hscr
    unfold parBaseV parCopyBase parCtrlBase parTapeBase bipViewAddr
    dsimp only at hscr ⊢
    have hvsp_pos : 0 < bipViewSpace T.cfg.n T.cfg.m T.cfg.Δ (parViewCap T.cfg.m T.cfg.Δ) := by
      unfold bipViewSpace; omega
    have hmul : (j.1 + 1) * bipViewSpace T.cfg.n T.cfg.m T.cfg.Δ (parViewCap T.cfg.m T.cfg.Δ) ≤
        parCopies T.cfg.n * bipViewSpace T.cfg.n T.cfg.m T.cfg.Δ (parViewCap T.cfg.m T.cfg.Δ) :=
      Nat.mul_le_mul_right _ j.2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  hcb_w := by
    have hscr := hTV.scr_end
    unfold lemma32ParScratchSize at hscr
    unfold parCopyBase parCtrlBase parTapeBase copyBlockAddr
    dsimp only at hscr ⊢
    have hstr_pos : 0 < copyBlockStride T.cfg.n T.cfg.m T.cfg.Δ := by unfold copyBlockStride; dsimp only; omega
    have hmul : (j.1 + 1) * copyBlockStride T.cfg.n T.cfg.m T.cfg.Δ ≤
        parCopies T.cfg.n * copyBlockStride T.cfg.n T.cfg.m T.cfg.Δ :=
      Nat.mul_le_mul_right _ j.2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  hm_w := by
    have hwb := hTV.wb; unfold lemma32ParWordBound at hwb
    have : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) ^ 2 := by
      have : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) * (T.cfg.n + T.cfg.m + 2) := by nlinarith
      simpa only [sq] using this
    omega
  hΔ_w := by
    have hwb := hTV.wb; unfold lemma32ParWordBound at hwb
    have : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) ^ 2 := by
      have : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) * (T.cfg.n + T.cfg.m + 2) := by nlinarith
      simpa only [sq] using this
    have := hTV.Δ_le_m
    omega
  hdisj_base := by
    have hInv_j := CopySlotInv.init hTV.χ_part hTV.u_uncol
      (by rw [← hTV.u_finset, List.toFinset_card_of_nodup hTV.u_nodup]; exact hTV.u_pos)
      hTV.baseAB hTV.twoLC.2.2.1 j.1
    intro a ha
    have hsv_ne : (h_slots.union h_views) a ≠ none := by
      rw [union_ne_none_iff]
      rcases ha with hc | hv
      · left; exact copySlotsRange_dom_at' (χs := fun _ => T.χ_base) (numSets := fun _ => 0)
          hsl_ok (Nat.zero_le _) (by simp [j.2]) hInv_j hc
      · right; exact bipViewsRange_dom_at' hvw_ok (Nat.zero_le _) (by simp [j.2]) hv
    rcases hd_b_sv a with hb | hsv
    · exact hb
    · exact absurd hsv hsv_ne
  hdisj_vc := by
    have hInv_j := CopySlotInv.init hTV.χ_part hTV.u_uncol
      (by rw [← hTV.u_finset, List.toFinset_card_of_nodup hTV.u_nodup]; exact hTV.u_pos)
      hTV.baseAB hTV.twoLC.2.2.1 j.1
    intro a hv hc
    have h1 : h_slots a ≠ none :=
      copySlotsRange_dom_at' (χs := fun _ => T.χ_base) (numSets := fun _ => 0)
        hsl_ok (Nat.zero_le _) (by simp [j.2]) hInv_j hc
    have h2 : h_views a ≠ none := bipViewsRange_dom_at' hvw_ok (Nat.zero_le _) (by simp [j.2]) hv
    rcases hd_sl_vw a with h | h
    · exact h1 h
    · exact h2 h

/-- **High-probability `MeetsP` for `lemma32BatchTail`**: returns `1` (with `ExtendsTo`) with
failure probability at most `(3 / 4) ^ (parCopies n) ≤ (max n 2)⁻¹`! -/
theorem lemma32BatchTail_meetsP {w : ℕ} {p : Program}
    {f fFillTape fRun fCleanup stepCred KSetup KStep KClean : ℕ}
    (P : Alg1StepProcs p)
    (hWS : Meets w p P.fWhileStep ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0))
    (AP : ∀ h_base, AdvTrackProcs w p stepCred KSetup KStep h_base)
    (hp : p.procs[f]? = some (lemma32BatchTail fFillTape fRun fCleanup))
    (hpFill : p.procs[fFillTape]? = some fillRandTape)
    (hpRun : ∀ h_base, p.procs[fRun]? = some (lemma32RunInterleaved (AP h_base).fAdv))
    (hpSW : ∀ h_base, p.procs[(AP h_base).fStepWhile]? =
      some (lemma32StepWhile (AP h_base).fDrawEdge P.fWhileStep (AP h_base).fWhileFinish))
    (hClean : Meets w p fCleanup ((lemma32ParCleanupSpec w).withCost fun D _ =>
      KClean * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) + 80)) :
    MeetsP w p f
      ((lemma32BatchTailSpec w False).withCost fun T _ =>
        lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ)
      (fun T _ => ((max T.cfg.n 2 : ℕ) : ENNReal)⁻¹) := by
  refine ⟨lemma32BatchTail fFillTape fRun fCleanup, hp, fun T args => ?_⟩
  refine TriP.mono_bound ?_ (three_quarters_pow_three_log_succ_le_inv T.cfg.n)
  intro st h hf c₀ hpre hd hin hok hw
  -- Unpack `args`, `bh`, `uPtr`, `scrPtr`, and `withValsOk`!
  obtain ⟨hρ, hpre1⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h_main, h_c, c_main, c_c, hd_mc, rfl, rfl, hmain0, ⟨rfl, hcc⟩⟩ := hpre1
  rw [Heap.union_empty] at hd hin hok
  simp only [lemma32BatchTailSpec, Assn.iSup_apply] at hmain0
  obtain ⟨bh, uPtr, scrPtr, hmain'⟩ := hmain0
  -- Switch to `TriP` with concrete `bh, uPtr, scrPtr` and `withValsOk`
  set r := parCopies T.cfg.n
  set B := parBudget T.cfg.m T.cfg.Δ
  set t := B + 1
  set maxDraws := parMaxDraws T.cfg.m T.cfg.Δ
  set b := ceilLog2 T.uList.length
  set k := T.uList.length
  set tapeBase := parTapeBase scrPtr T.cfg.m
  -- Unpack `hmain'` to pull `Assn.free tapeBase (r * (8 * t))` to the front
  obtain ⟨h_m7, h_views, c_m7, c_views, hd_m7, rfl, rfl, hm7', hvw'⟩ := hmain'
  obtain ⟨h_m6, h_slots, c_m6, c_slots, hd_m6, rfl, rfl, hm6', hsl'⟩ := hm7'
  obtain ⟨h_m5, h_uArr, c_m5, c_uArr, hd_m5, rfl, rfl, hm5', huArr'⟩ := hm6'
  obtain ⟨h_m4, h_tape, c_m4, c_tape, hd_m4, rfl, rfl, hm4', htape'⟩ := hm5'
  obtain ⟨h_m3, h_abF, c_m3, c_abF, hd_m3, rfl, rfl, hm3', habF'⟩ := hm4'
  obtain ⟨h_m2, h_ab, c_m2, c_ab, hd_m2, rfl, rfl, hm2', hab'⟩ := hm3'
  obtain ⟨h_m1, h_hdr, c_m1, c_hdr, hd_m1, rfl, rfl, hm1', hhdr'⟩ := hm2'
  obtain ⟨⟨hargs, hTV⟩, hb'⟩ := Assn.pure_mul_apply.mp hm1'
  have hwb := hTV.wb; unfold lemma32ParWordBound at hwb
  have hscr := hTV.scr_end
  have hr_ge : 6 ≤ r := parCopies_ge_six T.cfg.n
  have h2u : 2 * k ≤ 2 ^ w := by
    have : k ≤ T.cfg.m := hTV.u_le_m
    have hsq : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) ^ 2 := by
      have : T.cfg.m ≤ (T.cfg.n + T.cfg.m + 2) * (T.cfg.n + T.cfg.m + 2) := by nlinarith
      simpa only [sq] using this
    omega
  have hb_le : b ≤ w := ceilLog2_le_of_two_mul_lt hTV.u_pos h2u
  have hkb : k ≤ 2 ^ b := le_two_pow_ceilLog2 hTV.u_pos
  have h2k : 2 ^ b < 2 * k := two_pow_ceilLog2_lt hTV.u_pos
  have hmd_eq : maxDraws = 8 * t := rfl
  have htb_lt : tapeBase + r * (8 * t) < 2 ^ w := by
    unfold lemma32ParScratchSize at hscr; dsimp only at hscr
    unfold tapeBase parTapeBase
    change scrPtr + (20 + T.cfg.m + r * (8 * t) + 8 * r +
      r * copyBlockStride T.cfg.n T.cfg.m T.cfg.Δ +
      bipMultiViewSpace T.cfg.n T.cfg.m T.cfg.Δ (parViewCap T.cfg.m T.cfg.Δ) r) ≤ 2 ^ w at hscr
    omega
  have hw1 : 1 < 2 ^ w := by omega
  -- Define the non-tape assertion `R`
  let R : Assn :=
    withValsOk w
      (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0 *
       Assn.list scrPtr (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ k (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length) *
       Assn.list (parBaseAB scrPtr) T.baseABL *
       Assn.free (parBaseAB scrPtr + T.baseABL.length) (T.cfg.m - T.baseABL.length) *
       Assn.list uPtr (edgeNatList T.uList) *
       copySlots (parCtrlBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ)
         (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ
         (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) r *
       bipViews (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg (parViewCap T.cfg.m T.cfg.Δ)
         T.G T.χ_base T.missL0 (fun _ => T.χ_base) (fun _ => 0) r)
  -- Apply `triP_fillRandTape_seq_state_half` directly!
  let ρ0 : Regs := argRegs args
  let fillArgs : List Expr :=
    [.load (.bin .add (.reg 2) (.const 13)),
     .bin .mul (.load (.bin .add (.reg 2) (.const 8))) (.load (.bin .add (.reg 2) (.const 10))),
     .load (.bin .add (.reg 2) (.const 12))]
  have hfillArgs : EvalsArgs w ρ0 (Assn.free tapeBase (r * (8 * t)) * R) fillArgs
      [tapeBase, r * (8 * t), 2 ^ b - 1] := by
    intro st_e h_e c_e hρ_e hPre_e hin_e
    obtain ⟨hH_e, _, _, _, hd_top, rfl, _, hH_e', _⟩ := hPre_e
    have hin_H : hH_e.In st_e.mem := ((Heap.in_union hd_top).mp hin_e).1
    obtain ⟨_, hR_e, _, _, hd_e, rfl, _, _, hR_e_ok⟩ := hH_e'
    obtain ⟨hR_e', _⟩ := hR_e_ok
    have hin_R : hR_e.In st_e.mem := ((Heap.in_union hd_e).mp hin_H).2
    obtain ⟨h6_e, _, _, _, hd6_e, rfl, _, h6_e', _⟩ := hR_e'
    obtain ⟨h5_e, _, _, _, hd5_e, rfl, _, h5_e', _⟩ := h6_e'
    obtain ⟨h4_e, _, _, _, hd4_e, rfl, _, h4_e', _⟩ := h5_e'
    obtain ⟨h3_e, _, _, _, hd3_e, rfl, _, h3_e', _⟩ := h4_e'
    obtain ⟨h2_e, _, _, _, hd2_e, rfl, _, h2_e', _⟩ := h3_e'
    obtain ⟨_, hhdr_e, _, _, hd1_e, rfl, _, _, hhdr_e'⟩ := h2_e'
    have hin_hdr : hhdr_e.In st_e.mem :=
      ((Heap.in_union hd1_e).mp ((Heap.in_union hd2_e).mp ((Heap.in_union hd3_e).mp
        ((Heap.in_union hd4_e).mp ((Heap.in_union hd5_e).mp ((Heap.in_union hd6_e).mp hin_R).1).1).1).1).1).2
    have hhdr_len : (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ k (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length).length = 20 := rfl
    have hm8 : st_e.mem (scrPtr + 8) = r := by
      simpa [parBatchHdr] using mem_list_at hhdr_e' hin_hdr (i := 8) (by rw [hhdr_len]; omega)
    have hm10 : st_e.mem (scrPtr + 10) = 8 * t := by
      simpa [parBatchHdr, parMaxDraws, parHorizon, singleWhileHorizon, parBudget, B, t] using
        mem_list_at hhdr_e' hin_hdr (i := 10) (by rw [hhdr_len]; omega)
    have hm12 : st_e.mem (scrPtr + 12) = 2 ^ b - 1 := by
      simpa [parBatchHdr] using mem_list_at hhdr_e' hin_hdr (i := 12) (by rw [hhdr_len]; omega)
    have hm13 : st_e.mem (scrPtr + 13) = tapeBase := by
      simpa [parBatchHdr, tapeBase] using mem_list_at hhdr_e' hin_hdr (i := 13) (by rw [hhdr_len]; omega)
    have hreg2 : st_e.regs 2 = scrPtr := by simp [hρ_e, ρ0, hargs, argRegs]
    have hscr20 : scrPtr + 20 ≤ 2 ^ w := by
      unfold lemma32ParScratchSize at hscr; dsimp only at hscr; omega
    have hrm_w : r * (8 * t) < 2 ^ w := by omega
    have h8w : 8 < 2 ^ w := by omega
    have h10w : 10 < 2 ^ w := by omega
    have h12w : 12 < 2 ^ w := by omega
    have h13w : 13 < 2 ^ w := by omega
    have hs8 : scrPtr + 8 < 2 ^ w := by omega
    have hs10 : scrPtr + 10 < 2 ^ w := by omega
    have hs12 : scrPtr + 12 < 2 ^ w := by omega
    have hs13 : scrPtr + 13 < 2 ^ w := by omega
    simp [fillArgs, evalArgs, Expr.eval, BinOp.eval, hreg2, hm8, hm10, hm12, hm13,
      h8w, h10w, h12w, h13w, hs8, hs10, hs12, hs13, hrm_w]
  let Q : Outcome → Regs → Assn :=
    fun o _ => ((lemma32BatchTailSpec w False).withCost fun T _ =>
      lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ).post T args o.value
  have hTriP_tail :
      TriP w p
        (fun ρ' => ⌜ρ' = ρ0⌝ * $ (lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ : ℤ) *
          (Assn.free tapeBase (r * (8 * t)) * R))
        (lemma32BatchTail fFillTape fRun fCleanup)
        Q
        (((3 : ENNReal) / 4) ^ r) := by
    unfold lemma32BatchTail
    refine triP_fillRandTape_seq_state_half (w := w) (p := p) (fFill := fFillTape) (rDst := 3)
      (args := fillArgs) (tapeBase := tapeBase) (r := r) (t := t) (b := b) (k := k)
      (c := (lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ : ℤ))
      (R := R) (ρ := ρ0)
      hpFill hfillArgs hTV.u_pos hkb h2k hb_le (by omega) htb_lt hw1 ?_
    intro h2 c2 hR2 hok2
    obtain ⟨hR2_body, hvals2⟩ := hR2
    -- Unpack `h2` into its concrete components
    obtain ⟨h2_6, h2_vw, c2_6, c2_vw, hd2_6, rfl, rfl, h2_6', h2_vw'⟩ := hR2_body
    obtain ⟨h2_5, h2_sl, c2_5, c2_sl, hd2_5, rfl, rfl, h2_5', h2_sl'⟩ := h2_6'
    obtain ⟨h2_4, h2_u, c2_4, c2_u, hd2_4, rfl, rfl, h2_4', h2_u'⟩ := h2_5'
    obtain ⟨h2_3, h2_abF, c2_3, c2_abF, hd2_3, rfl, rfl, h2_3', h2_abF'⟩ := h2_4'
    obtain ⟨h2_2, h2_ab, c2_2, c2_ab, hd2_2, rfl, rfl, h2_2', h2_ab'⟩ := h2_3'
    obtain ⟨h2_b, h2_hdr, c2_b, c2_hdr, hd2_1, rfl, rfl, h2_b', h2_hdr'⟩ := h2_2'
    -- Extract AddrOk and value bounds on `h2_b`, `h2_sl`, `h2_vw`
    have hok2_parts := Heap.addrOk_union.mp hok2
    have hok2_5 := Heap.addrOk_union.mp hok2_parts.1
    have hok2_4 := Heap.addrOk_union.mp hok2_5.1
    have hok2_3 := Heap.addrOk_union.mp hok2_4.1
    have hok2_2 := Heap.addrOk_union.mp hok2_3.1
    have hok2_1 := Heap.addrOk_union.mp hok2_2.1
    have hval2_vw : ∀ a v, h2_vw a = some v → v < 2 ^ w := valsOk_union_right hd2_6 hvals2
    have hval2_6 : ∀ a v, (((((h2_b.union h2_hdr).union h2_ab).union h2_abF).union h2_u).union h2_sl) a = some v → v < 2 ^ w :=
      valsOk_union_left hvals2
    have hval2_sl : ∀ a v, h2_sl a = some v → v < 2 ^ w := valsOk_union_right hd2_5 hval2_6
    have hval2_b : ∀ a v, h2_b a = some v → v < 2 ^ w :=
      valsOk_union_left (valsOk_union_left (valsOk_union_left (valsOk_union_left (valsOk_union_left hval2_6))))
    have hd_b_sl : h2_b.Disjoint h2_sl :=
      (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd2_5).1).1).1).1
    have hd_b_vw : h2_b.Disjoint h2_vw :=
      (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd2_6).1).1).1).1).1
    have hd_b_sv : h2_b.Disjoint (h2_sl.union h2_vw) := Heap.disjoint_union_right.mpr ⟨hd_b_sl, hd_b_vw⟩
    have hd_sl_vw : h2_sl.Disjoint h2_vw := (Heap.disjoint_union_left.mp hd2_6).2
    -- Build `IsoCopyCtx` for each copy `j : Fin r`, and extract its initial view/copy/for heaps!
    let C : Fin r → IsoCopyCtx w p stepCred := fun j =>
      mkIsoCopyCtx P hWS hTV h2_b' h2_sl' h2_vw' hd_b_sv hd_sl_vw hok2_1.1 j
    have h_copy_snap : ∀ j : Fin r,
        ∃ (h_view_0 h_copy_0 h_for_0 : Heap) (c_view_0 c_for_0 : ℤ),
          bipView (C j).vh
            (BipViewCfg.sequential (C j).vh T.cfg.n T.cfg.m T.cfg.Δ (parViewCap T.cfg.m T.cfg.Δ))
            T.G T.χ_base T.χ_base T.missL0 0 h_view_0 c_view_0 ∧
          alg1CopyMem (C j).cb (copyBlockCfg (C j).cb T.cfg.n T.cfg.m T.cfg.Δ)
            T.G [] [] B 0 h_copy_0 0 ∧
          copySlotForMem (G := T.G) (Δ := T.cfg.Δ) (α := T.α) (β := T.β)
            (copyBlockVNode (C j).cb T.cfg.n T.cfg.m T.cfg.Δ)
            (copyBlockForScr (C j).cb T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m none h_for_0 c_for_0 ∧
          h_view_0.AddrOk w ∧ h_copy_0.AddrOk w ∧
          (∀ a v, h_view_0 a = some v → v < 2 ^ w) ∧
          (∀ a v, h_copy_0 a = some v → v < 2 ^ w) ∧
          h_view_0.In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) ∧
          h_copy_0.In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) ∧
          h_for_0.In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) := by
      intro j
      have hsl_sp := h2_sl'
      rw [copySlots_split _ _ _ _ _ _ j.2] at hsl_sp
      obtain ⟨h_s0j, h_shi, _, _, hd_shi, heq_sl, _, hs0j', _⟩ := hsl_sp
      obtain ⟨h_slo, h_sj, _, _, hd_slo, heq_s0j, _, _, hsj'⟩ := hs0j'
      have hvw_sp := h2_vw'
      rw [bipViews_split _ _ _ _ _ _ _ _ j.2] at hvw_sp
      obtain ⟨h_v0j, h_vhi, _, _, hd_vhi, heq_vw, _, hv0j', _⟩ := hvw_sp
      obtain ⟨h_vlo, h_vj, _, c_vj, hd_vlo, heq_v0j, _, _, hvj'⟩ := hv0j'
      -- Unpack `copySlotMem` for `CopySlotState.init`
      unfold copySlotMem at hsj'
      obtain ⟨h_sj1, h_for0, _, c_for0, hd_for0, heq_sj, _, hsj1', hfor0'⟩ := hsj'
      obtain ⟨h_ctrl0, h_copy0, _, c_copy0, hd_copy0, heq_sj1, _, _, hcopy0'⟩ := hsj1'
      have hc_copy0 : c_copy0 = 0 :=
        zeroCredit_alg1CopyMem _ _ _ _ _ _ _ _ _ hcopy0'
      subst hc_copy0
      -- AddrOk and value bounds on `h_vj`, `h_copy0`
      have hok_v0j : h_v0j.AddrOk w := (Heap.addrOk_union.mp (heq_vw ▸ hok2_parts.2)).1
      have hok_vj : h_vj.AddrOk w := (Heap.addrOk_union.mp (heq_v0j ▸ hok_v0j)).2
      have hok_s0j : h_s0j.AddrOk w := (Heap.addrOk_union.mp (heq_sl ▸ hok2_5.2)).1
      have hok_sj : h_sj.AddrOk w := (Heap.addrOk_union.mp (heq_s0j ▸ hok_s0j)).2
      have hok_sj1 : h_sj1.AddrOk w := (Heap.addrOk_union.mp (heq_sj ▸ hok_sj)).1
      have hok_copy0 : h_copy0.AddrOk w := (Heap.addrOk_union.mp (heq_sj1 ▸ hok_sj1)).2
      have hval_vj : ∀ a v, h_vj a = some v → v < 2 ^ w :=
        valsOk_union_right hd_vlo (heq_v0j ▸ (valsOk_union_left (heq_vw ▸ hval2_vw)))
      have hval_sj : ∀ a v, h_sj a = some v → v < 2 ^ w :=
        valsOk_union_right hd_slo (heq_s0j ▸ (valsOk_union_left (heq_sl ▸ hval2_sl)))
      have hval_sj1 : ∀ a v, h_sj1 a = some v → v < 2 ^ w :=
        valsOk_union_left (heq_sj ▸ hval_sj)
      have hval_copy0 : ∀ a v, h_copy0 a = some v → v < 2 ^ w :=
        valsOk_union_right hd_copy0 (heq_sj1 ▸ hval_sj1)
      -- `In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0)`
      have hin_all : (h2_b.union (h2_sl.union h2_vw)).In
          (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) :=
        fun a v hav => by simp [hav]
      have hin_sv := ((Heap.in_union hd_b_sv).mp hin_all).2
      have hin_sl := ((Heap.in_union hd_sl_vw).mp hin_sv).1
      have hin_vw := ((Heap.in_union hd_sl_vw).mp hin_sv).2
      have hin_vj : h_vj.In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) :=
        ((Heap.in_union hd_vlo).mp (heq_v0j ▸ ((Heap.in_union hd_vhi).mp (heq_vw ▸ hin_vw)).1)).2
      have hin_sj : h_sj.In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) :=
        ((Heap.in_union hd_slo).mp (heq_s0j ▸ ((Heap.in_union hd_shi).mp (heq_sl ▸ hin_sl)).1)).2
      have hin_sj1 := (Heap.in_union hd_for0).mp (heq_sj ▸ hin_sj)
      have hin_copy0 := ((Heap.in_union hd_copy0).mp (heq_sj1 ▸ hin_sj1.1)).2
      exact ⟨h_vj, h_copy0, h_for0, c_vj, c_for0, hvj', hcopy0', hfor0',
        hok_vj, hok_copy0, hval_vj, hval_copy0, hin_vj, hin_copy0, hin_sj1.2⟩
    choose hv0 hc0 hf0 cv0 cf0 hv0_ok hc0_ok hf0_ok hv0_addr hc0_addr hv0_val hc0_val
      hv0_in hc0_in hf0_in using h_copy_snap
    -- Define initial isolated snapshot `s0 j` and `Bad j := isoBadIdxSet (C j) ... (s0 j)`!
    let s0 : (j : Fin r) → IsoCopySnap (C j) := fun j =>
      IsoCopySnap.init (C j) (hv0_ok j) (hc0_ok j) (hv0_addr j) (hc0_addr j)
        hval2_b (hv0_val j) (hc0_val j)
    let Bad : Fin r → Finset (Fin t → Fin k) := fun j =>
      isoBadIdxSet (C j) hTV.u_nodup hTV.u_finset (s0 j)
    refine ⟨Bad, fun j => (isoBadIdxSet_spec (C j) hTV.u_nodup hTV.u_finset (s₀ := s0 j) rfl).1, ?_⟩
    intro xs hxs_len hxs_lt ⟨jWin, seqIdx, hex, hnotBad⟩
    have hgood_run := (isoBadIdxSet_spec (C jWin) hTV.u_nodup hTV.u_finset (s₀ := s0 jWin) rfl).2 seqIdx hnotBad
    -- Initial `CopyTracksIso` on canonical memory `fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0`!
    have hin_b_canon : h2_b.In (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0) :=
      ((Heap.in_union hd_b_sv).mp (fun a v hav => by simp [hav])).1
    have htr_init : CopyTracksIso (C jWin) hxs_len hxs_lt jWin seqIdx (tapeExtractSeq_card_ge hex)
        (fun a => (h2_b.union (h2_sl.union h2_vw) a).getD 0)
        (CopySlotState.init T.G T.cfg.Δ T.α T.β jWin.1) :=
      CopyTracksIso.init (C jWin) hxs_len hxs_lt jWin seqIdx (tapeExtractSeq_card_ge hex)
        (hv0_ok jWin) (hc0_ok jWin) (hf0_ok jWin) (hv0_addr jWin) (hc0_addr jWin)
        hval2_b (hv0_val jWin) (hc0_val jWin) hgood_run.1 hgood_run.2
        hin_b_canon (hv0_in jWin) (hc0_in jWin) (hf0_in jWin)
    -- Show `pinHeap R h2` entails the tracked precondition with `pinAssn (bipBaseFrozen ...) h2_b`
    -- and `trackedSlotsViews (C jWin) ...`!
    let D : Lemma32RunData :=
      ⟨T.cfg, T.G, T.χ_base, T.missL0, T.U, T.uList, 2 ^ b - 1, T.α, T.β, T.kBaseA, T.baseABL, xs⟩
    let SlotInv := fun bh' hdr' slots' χs' numSets' =>
      ⌜bh' = (C jWin).bh ∧ hdr' = scrPtr⌝ *
      trackedSlotsViews (C jWin) (mask := 2 ^ b - 1) (kBaseA := T.kBaseA) (baseABL := T.baseABL)
        hxs_len hxs_lt jWin seqIdx (tapeExtractSeq_card_ge hex) hdr' slots' χs' numSets'
    have hpin_entail :
        pinHeap R ((((((h2_b.union h2_hdr).union h2_ab).union h2_abF).union h2_u).union h2_sl).union h2_vw) ≤
          pinAssn (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0) h2_b *
          Assn.list scrPtr (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ k (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length) *
          Assn.list (parBaseAB scrPtr) T.baseABL *
          Assn.free (parBaseAB scrPtr + T.baseABL.length) (T.cfg.m - T.baseABL.length) *
          Assn.list uPtr (edgeNatList T.uList) *
          SlotInv bh scrPtr (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) (fun _ => T.χ_base) (fun _ => 0) := by
      intro h_cur c_cur ⟨⟨hR_cur, _⟩, hh_eq⟩
      obtain ⟨hc_6, hc_vw, cc_6, cc_vw, hdc_6, rfl, rfl, hc_6', hc_vw'⟩ := hR_cur
      obtain ⟨hc_5, hc_sl, cc_5, cc_sl, hdc_5, rfl, rfl, hc_5', hc_sl'⟩ := hc_6'
      obtain ⟨hc_4, hc_u, cc_4, cc_u, hdc_4, rfl, rfl, hc_4', hc_u'⟩ := hc_5'
      obtain ⟨hc_3, hc_abF, cc_3, cc_abF, hdc_3, rfl, rfl, hc_3', hc_abF'⟩ := hc_4'
      obtain ⟨hc_2, hc_ab, cc_2, cc_ab, hdc_2, rfl, rfl, hc_2', hc_ab'⟩ := hc_3'
      obtain ⟨hc_b, hc_hdr, cc_b, cc_hdr, hdc_1, rfl, rfl, hc_b', hc_hdr'⟩ := hc_2'
      -- Prove `hc_b = h2_b`, `hc_sl = h2_sl`, `hc_vw = h2_vw` via `heap_eq_of_union_eq_of_dom_iff`!
      have hvw_eq : hc_vw = h2_vw ∧
          (((((hc_b.union hc_hdr).union hc_ab).union hc_abF).union hc_u).union hc_sl) =
          (((((h2_b.union h2_hdr).union h2_ab).union h2_abF).union h2_u).union h2_sl) := by
        have h := heap_eq_of_union_eq_of_dom_iff hh_eq hdc_6 hd2_6
          (fun a => bipViewsRange_dom_iff hc_vw' h2_vw' a)
        exact ⟨h.2, h.1⟩
      have hsl_eq : hc_sl = h2_sl ∧
          ((((hc_b.union hc_hdr).union hc_ab).union hc_abF).union hc_u) =
          ((((h2_b.union h2_hdr).union h2_ab).union h2_abF).union h2_u) := by
        have h := heap_eq_of_union_eq_of_dom_iff hvw_eq.2 hdc_5 hd2_5
          (fun a => copySlotsRange_init_dom_iff hTV.χ_part hTV.u_uncol
            (by rw [← hTV.u_finset, List.toFinset_card_of_nodup hTV.u_nodup]; exact hTV.u_pos)
            hTV.baseAB hTV.twoLC.2.2.1 hc_sl' h2_sl' a)
        exact ⟨h.2, h.1⟩
      have hu_eq : hc_u = h2_u ∧
          (((hc_b.union hc_hdr).union hc_ab).union hc_abF) =
          (((h2_b.union h2_hdr).union h2_ab).union h2_abF) := by
        have h := heap_eq_of_union_eq_of_dom_iff hsl_eq.2 hdc_4 hd2_4
          (fun a => by rw [list_dom_iff hc_u', list_dom_iff h2_u'])
        exact ⟨h.2, h.1⟩
      have habF_eq : hc_abF = h2_abF ∧
          ((hc_b.union hc_hdr).union hc_ab) = ((h2_b.union h2_hdr).union h2_ab) := by
        have h := heap_eq_of_union_eq_of_dom_iff hu_eq.2 hdc_3 hd2_3
          (fun a => by rw [free_dom_iff hc_abF', free_dom_iff h2_abF'])
        exact ⟨h.2, h.1⟩
      have hab_eq : hc_ab = h2_ab ∧ (hc_b.union hc_hdr) = (h2_b.union h2_hdr) := by
        have h := heap_eq_of_union_eq_of_dom_iff habF_eq.2 hdc_2 hd2_2
          (fun a => by rw [list_dom_iff hc_ab', list_dom_iff h2_ab'])
        exact ⟨h.2, h.1⟩
      have hb_eq : hc_b = h2_b ∧ hc_hdr = h2_hdr :=
        heap_eq_of_union_eq_of_dom_iff hab_eq.2 hdc_1 hd2_1
          (fun a => by rw [list_dom_iff hc_hdr', list_dom_iff h2_hdr'])
      have hsv_eq : hc_sl.union hc_vw = h2_sl.union h2_vw := by rw [hsl_eq.1, hvw_eq.1]
      have hd_l_sv : ((((hc_b.union hc_hdr).union hc_ab).union hc_abF).union hc_u).Disjoint (hc_sl.union hc_vw) :=
        Heap.disjoint_union_right.mpr ⟨hdc_5, (Heap.disjoint_union_left.mp hdc_6).1⟩
      have hd_c_sl_vw : hc_sl.Disjoint hc_vw := (Heap.disjoint_union_left.mp hdc_6).2
      refine ⟨((((hc_b.union hc_hdr).union hc_ab).union hc_abF).union hc_u), hc_sl.union hc_vw,
        cc_b + cc_hdr + cc_ab + cc_abF + cc_u, cc_sl + cc_vw, hd_l_sv, ?_, by ring, ?_, ?_⟩
      · rw [Heap.union_assoc]
      · refine ⟨(((hc_b.union hc_hdr).union hc_ab).union hc_abF), hc_u, _, cc_u, hdc_4, rfl, rfl, ?_, hc_u'⟩
        refine ⟨((hc_b.union hc_hdr).union hc_ab), hc_abF, _, cc_abF, hdc_3, rfl, rfl, ?_, hc_abF'⟩
        refine ⟨(hc_b.union hc_hdr), hc_ab, _, cc_ab, hdc_2, rfl, rfl, ?_, hc_ab'⟩
        refine ⟨hc_b, hc_hdr, cc_b, cc_hdr, hdc_1, rfl, rfl, ⟨hb_eq.1, hc_b'⟩, hc_hdr'⟩
      · dsimp only [SlotInv]
        rw [Assn.pure_mul_apply]
        refine ⟨⟨rfl, rfl⟩, ⟨hc_sl, hc_vw, cc_sl, cc_vw, hd_c_sl_vw, rfl, rfl, hc_sl', hc_vw'⟩, ?_⟩
        rw [hsv_eq]
        exact htr_init
    -- Now prove the deterministic `Tri` for `win := fRun(bh, scrPtr, uPtr) ;; fCleanup(...) ;; if win < r { return 1 } else { return 0 }`!
    have hRunGood : Meets w p fRun
        ((lemma32RunInterleavedSpec w D h2_b SlotInv False).withCost fun _ _ =>
          lemma32RunCost stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ) :=
      lemma32RunInterleaved_good_meets (C jWin) (AP h2_b) (hpRun h2_b) (hpSW h2_b)
        (mask := 2 ^ b - 1) (kBaseA := T.kBaseA) (baseABL := T.baseABL)
        rfl rfl hxs_len hxs_lt seqIdx hex
    have hRCtx : Lemma32RunCtxValid w D scrPtr := hTV.toRunCtx (by simpa [parMaxDraws, parHorizon, singleWhileHorizon, parBudget, B, t] using hxs_len)
    -- Step through the 3 statements using `sep_step`!
    refine Tri.mono_pre ?_ (fun ρ' => Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hpin_entail))
    -- Set up `sep_step` state
    have hgoal : Tri w p
        (fun ρ' =>
          ⌜ρ' = Function.update ρ0 3 0⌝ *
          $ ((lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ : ℤ) -
              (argsSize fillArgs + (12 + r * (8 * t) * 21) : ℕ)) *
          (Assn.list tapeBase xs *
           (pinAssn (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0) h2_b *
            Assn.list scrPtr (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ k (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length) *
            Assn.list (parBaseAB scrPtr) T.baseABL *
            Assn.free (parBaseAB scrPtr + T.baseABL.length) (T.cfg.m - T.baseABL.length) *
            Assn.list uPtr (edgeNatList T.uList) *
            SlotInv bh scrPtr (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) (fun _ => T.χ_base) (fun _ => 0))))
        (.seq (.assign 4 (.load (.bin .add (.reg 2) (.const 8))))
          (.seq (.call 5 fRun [.reg 0, .reg 2, .reg 1])
            (.seq (.call 3 fCleanup [.reg 0, .reg 2, .reg 5])
              (.cond (.bin .lt (.reg 5) (.reg 4)) (.ret (.const 1)) (.ret (.const 0))))))
        Q := by
      have hρ_list : Function.update ρ0 3 0 =
          argRegs [bh, uPtr, scrPtr, 0, 0, 0] := by
        funext i
        by_cases hi : i = 3
        · subst hi; simp [argRegs]
        · simp [Function.update_of_ne hi, ρ0, hargs, argRegs]
          rcases i with _ | _ | _ | _ | _ | _ | i' <;> simp_all
      -- Rewrite into `SE` form and step through `r := mem[scrPtr + 8]`, `fRun`, `fCleanup`, `if win < r`
      have _ : Affine (SlotInv bh scrPtr (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) (fun _ => T.χ_base) (fun _ => 0)) :=
        ⟨fun h c hP => (instAffineCopySlotsViews).noDebt h c (Assn.pure_mul_apply.mp hP).2.1⟩
      suffices hSE : SE w p ["bh", "uPtr", "scrPtr", "r0", "r", "win"]
          [bh, uPtr, scrPtr, 0, 0, 0]
          ((lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ : ℤ) -
            (argsSize fillArgs + (12 + r * (8 * t) * 21) : ℕ))
          [Assn.list tapeBase xs,
           pinAssn (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0) h2_b,
           Assn.list scrPtr (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ k (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length),
           Assn.list (parBaseAB scrPtr) T.baseABL,
           Assn.free (parBaseAB scrPtr + T.baseABL.length) (T.cfg.m - T.baseABL.length),
           Assn.list uPtr (edgeNatList T.uList),
           SlotInv bh scrPtr (fun j => CopySlotState.init T.G T.cfg.Δ T.α T.β j) (fun _ => T.χ_base) (fun _ => 0)]
          (.seq (.assign 4 (.load (.bin .add (.reg 2) (.const 8))))
            (.seq (.call 5 fRun [.reg 0, .reg 2, .reg 1])
              (.seq (.call 3 fCleanup [.reg 0, .reg 2, .reg 5])
                (.cond (.bin .lt (.reg 5) (.reg 4)) (.ret (.const 1)) (.ret (.const 0))))))
          Q by
        refine Tri.mono_pre hSE (fun ρ' => ?_)
        rw [hρ_list]
        simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        exact le_rfl
      sep_words
      have hhdr_len : (parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ k (2 ^ b - 1) T.α T.β T.kBaseA T.baseABL.length).length = 20 := rfl
      sep_step
      simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hr_1
      have hr_eq : r_1 = r := hr_1; clear hr_1; subst hr_eq
      sep_step from () with hwin_le hno_fail hCleanAll hWinWit
      have hwin_lt : win < r := by
        dsimp only [D, r] at hwin_le hno_fail ⊢
        by_contra hge
        have heq : win = parCopies T.cfg.n := by omega
        exact hno_fail heq
      sep_apply (pinAssn_le (bipBaseFrozen bh T.cfg T.G T.χ_base T.missL0) h2_b)
      have hcsv_unfold : copySlotsViews scrPtr D slots χs numSets =
          copySlots (parCtrlBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ)
            (parCopyBase scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg.n T.cfg.m T.cfg.Δ slots r *
          bipViews (parBaseV scrPtr T.cfg.n T.cfg.m T.cfg.Δ) T.cfg (parViewCap T.cfg.m T.cfg.Δ)
            T.G T.χ_base T.missL0 χs numSets r := rfl
      sep_apply hcsv_unfold.le
      let CD : Lemma32ParCleanupData :=
        ⟨T.cfg, T.G, T.χ_base, T.missL0, T.U, k, 2 ^ b - 1, T.α, T.β, T.kBaseA,
         T.baseABL, xs, slots, χs, numSets, win, (slots win).forLive⟩
      have hwin_clean : win < r →
          ∃ L, CD.winLive = some L ∧ (slots win).phase = .forPhase ∧ (slots win).forLive = some L ∧
            numSets win + 4 * L.M.K ≤ parViewCap T.cfg.m T.cfg.Δ ∧
            ForViewLiveInv T.G T.cfg.Δ T.α T.β (slots win).phiL.toFinset (χs win) L := by
        intro hlt
        obtain ⟨hph, L, hfl, _, hFLI, _, _, hns⟩ := hWinWit hlt
        exact ⟨L, hfl, hph, hfl, hns, hFLI⟩
      have hCD_match : CD.G.IsMatching CD.U := hTV.u_match
      have hCD_len_m : CD.baseABL.length ≤ CD.cfg.m := hTV.baseAB_le_m
      have hCD_len_B : CD.baseABL.length ≤ parBudget CD.cfg.m CD.cfg.Δ := hTV.baseAB_le_B
      sep_step from CD
      sep_step
      · obtain ⟨L, hfl, C_ext, hExt, hCU, h20, hC1⟩ := winnerWitness_extendsTo hRCtx (hWinWit hwin_lt)
        have hchi_eq : cleanupOutChi CD = L.fSt.χ := by
          unfold cleanupOutChi CD
          have hlt' : win < parCopies T.cfg.n := hwin_lt
          simp [hfl, hlt']
        rw [hchi_eq]
        dsimp only [Q, lemma32BatchTailSpec, Spec.withCost]
        sep_run
        · have hfa : argsSize fillArgs = 17 := rfl
          have hcost : 17 + (12 + r * (8 * t) * 21) +
              lemma32RunCost stepCred KSetup KStep T.cfg.n T.cfg.m T.cfg.Δ +
              KClean * (r * (B + 1)) + 80 + 120 ≤
              lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ := by
            unfold lemma32BatchTailCost
            have : r * (8 * t) * 21 = 168 * (r * (B + 1)) := by dsimp only [t]; ring
            rw [this]
            dsimp only [r, B]; ring_nf; omega
          rw [hfa]; push_cast at hcost ⊢; linarith
        · exact fun _ => ⟨C_ext, hExt, hCU, h20, hC1⟩
      · exact by assumption
    exact hgoal
  -- Apply `hTriP_tail` to our concrete pre-state `(st, h_main, hf, c₀)`!
  let h_R : Heap := (((((h_m1.union h_hdr).union h_ab).union h_abF).union h_uArr).union h_slots).union h_views
  have hd_tape_R : h_tape.Disjoint h_R := by
    simp only [h_R, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_m4 hd_m5 hd_m6 hd_m7 ⊢
    exact ⟨⟨⟨⟨⟨⟨hd_m4.1.1.1.symm, hd_m4.1.1.2.symm⟩, hd_m4.1.2.symm⟩, hd_m4.2.symm⟩, hd_m5.2⟩, hd_m6.1.2⟩, hd_m7.1.1.2⟩
  have hd_tR_hf : (h_tape.union h_R).Disjoint hf := by
    simp only [h_R, Heap.disjoint_union_left] at hd ⊢
    exact ⟨hd.1.1.1.2, ⟨⟨⟨⟨⟨⟨hd.1.1.1.1.1.1.1, hd.1.1.1.1.1.1.2⟩, hd.1.1.1.1.1.2⟩, hd.1.1.1.1.2⟩, hd.1.1.2⟩, hd.1.2⟩, hd.2⟩⟩
  have hin_main : (((((((h_m1.union h_hdr).union h_ab).union h_abF).union h_tape).union h_uArr).union h_slots).union h_views).In st.mem :=
    ((Heap.in_union hd).mp hin).1
  have hin_hf : hf.In st.mem := ((Heap.in_union hd).mp hin).2
  have hin_tR : ((h_tape.union h_R).union hf).In st.mem := by
    have h7 := (Heap.in_union hd_m7).mp hin_main
    have h6 := (Heap.in_union hd_m6).mp h7.1
    have h5 := (Heap.in_union hd_m5).mp h6.1
    have h4 := (Heap.in_union hd_m4).mp h5.1
    have h3 := (Heap.in_union hd_m3).mp h4.1
    have h2 := (Heap.in_union hd_m2).mp h3.1
    have h1 := (Heap.in_union hd_m1).mp h2.1
    have hd_R_u : (((h_m1.union h_hdr).union h_ab).union h_abF).Disjoint h_uArr :=
      (Heap.disjoint_union_left.mp hd_m5).1
    have hd_R_sl : ((((h_m1.union h_hdr).union h_ab).union h_abF).union h_uArr).Disjoint h_slots :=
      Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_m6).1).1, (Heap.disjoint_union_left.mp hd_m6).2⟩
    have hd_R_vw : (((((h_m1.union h_hdr).union h_ab).union h_abF).union h_uArr).union h_slots).Disjoint h_views :=
      Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_m7).1).1).1,
        (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_m7).1).2⟩, (Heap.disjoint_union_left.mp hd_m7).2⟩
    exact (Heap.in_union hd_tR_hf).mpr
      ⟨(Heap.in_union hd_tape_R).mpr
        ⟨h4.2, (Heap.in_union hd_R_vw).mpr
          ⟨(Heap.in_union hd_R_sl).mpr
            ⟨(Heap.in_union hd_R_u).mpr
              ⟨(Heap.in_union hd_m3).mpr ⟨(Heap.in_union hd_m2).mpr ⟨(Heap.in_union hd_m1).mpr ⟨h1.1, h1.2⟩, h2.2⟩, h3.2⟩, h5.2⟩, h6.2⟩, h7.2⟩⟩,
       hin_hf⟩
  have hok_tR : (h_tape.union h_R).AddrOk w := by
    simp only [h_R, Heap.addrOk_union] at hok ⊢
    exact ⟨hok.1.1.1.2, ⟨⟨⟨⟨⟨⟨hok.1.1.1.1.1.1.1, hok.1.1.1.1.1.1.2⟩, hok.1.1.1.1.1.2⟩, hok.1.1.1.1.2⟩, hok.1.1.2⟩, hok.1.2⟩, hok.2⟩⟩
  have hR_vals : ∀ a v, h_R a = some v → v < 2 ^ w := fun a v hav => by
    have hin_R : h_R.In st.mem := ((Heap.in_union hd_tape_R).mp ((Heap.in_union hd_tR_hf).mp hin_tR).1).2
    rw [← hin_R a v hav]
    exact hw.2 a
  have hR_ok : R h_R (c_m1 + c_hdr + c_ab + c_abF + c_uArr + c_slots + c_views) := by
    have hd_R_u : (((h_m1.union h_hdr).union h_ab).union h_abF).Disjoint h_uArr :=
      (Heap.disjoint_union_left.mp hd_m5).1
    have hd_R_sl : ((((h_m1.union h_hdr).union h_ab).union h_abF).union h_uArr).Disjoint h_slots :=
      Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_m6).1).1, (Heap.disjoint_union_left.mp hd_m6).2⟩
    have hd_R_vw : (((((h_m1.union h_hdr).union h_ab).union h_abF).union h_uArr).union h_slots).Disjoint h_views :=
      Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_m7).1).1).1,
        (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_m7).1).2⟩, (Heap.disjoint_union_left.mp hd_m7).2⟩
    refine ⟨?_, hR_vals⟩
    refine ⟨_, h_views, _, c_views, hd_R_vw, rfl, rfl, ?_, hvw'⟩
    refine ⟨_, h_slots, _, c_slots, hd_R_sl, rfl, rfl, ?_, hsl'⟩
    refine ⟨_, h_uArr, _, c_uArr, hd_R_u, rfl, rfl, ?_, huArr'⟩
    refine ⟨_, h_abF, _, c_abF, hd_m3, rfl, rfl, ?_, habF'⟩
    refine ⟨_, h_ab, _, c_ab, hd_m2, rfl, rfl, ?_, hab'⟩
    exact ⟨h_m1, h_hdr, c_m1, c_hdr, hd_m1, rfl, rfl, hb', hhdr'⟩
  have hpre_tail :
      (⌜st.regs = ρ0⌝ *
        $ (lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ : ℤ) *
        (Assn.free tapeBase (r * (8 * t)) * R))
      (h_tape.union h_R)
      (c_m1 + c_hdr + c_ab + c_abF + c_tape + c_uArr + c_slots + c_views + c_c) := by
    rw [Assn.pure_credits_apply]
    refine ⟨hρ, h_tape, h_R, c_tape, c_m1 + c_hdr + c_ab + c_abF + c_uArr + c_slots + c_views,
      hd_tape_R, rfl, by dsimp only at hcc; omega, htape', hR_ok⟩
  exact hTriP_tail st (h_tape.union h_R) hf _ hpre_tail hd_tR_hf hin_tR hok_tR hw

/-- **High-probability `MeetsP` for `lemma32Batch`**: returns `1` (with `ExtendsTo`) with failure
probability at most `(max n 2)⁻¹`! -/
theorem lemma32Batch_meetsP {w : ℕ} {p : Program}
    {f fPrep fTail KPrep stepCred KSetup KStep KClean : ℕ}
    (hp : p.procs[f]? = some (lemma32Batch fPrep fTail))
    (hPrep : Meets w p fPrep ((lemma32ParPrepSpec w).withCost fun D _ =>
      KPrep * (parCopies D.cfg.n + D.cfg.m / D.cfg.Δ + ceilLog2 D.lenU + 2) + 400))
    (hTail : MeetsP w p fTail
      ((lemma32BatchTailSpec w False).withCost fun T _ =>
        lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ)
      (fun T _ => ((max T.cfg.n 2 : ℕ) : ENNReal)⁻¹)) :
    MeetsP w p f
      ((lemma32BatchSpec w False).withCost fun x _ =>
        lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ)
      (fun x _ => ((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) := by
  refine ⟨lemma32Batch fPrep fTail, hp, fun x args => ?_⟩
  unfold lemma32Batch
  let Q : Outcome → Regs → Assn :=
    fun o _ => ((lemma32BatchSpec w False).withCost fun x _ =>
      lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ).post x args o.value
  let Mid : Regs → Assn := fun ρ =>
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ) (α : ℕ) (β : ℕ) (kBaseA : ℕ) (baseABL : List ℕ)
      (missL0 : ℕ → List ℕ) (uFin : List (Fin x.cfg.m)),
      let T : Lemma32BatchTailData :=
        ⟨x.cfg, x.G, x.χ, missL0, Sec3Top.edgeFinsetOfList x.cfg.m x.uList, uFin, α, β, kBaseA, baseABL⟩
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        ρ = argRegs [h, uPtr, x.uList.length, scrPtr, 0] ∧
        edgeNatList uFin = x.uList ∧
        Lemma32BatchTailValid w T scrPtr⌝ *
      $ (lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ + 80 : ℤ) *
      bipBaseFrozen h x.cfg x.G x.χ missL0 *
      Assn.list scrPtr (parBatchHdr scrPtr x.cfg.n x.cfg.m x.cfg.Δ x.uList.length
        (2 ^ ceilLog2 x.uList.length - 1) α β kBaseA baseABL.length) *
      Assn.list (parBaseAB scrPtr) baseABL *
      Assn.free (parBaseAB scrPtr + baseABL.length) (x.cfg.m - baseABL.length) *
      Assn.free (parTapeBase scrPtr x.cfg.m) (parCopies x.cfg.n * parMaxDraws x.cfg.m x.cfg.Δ) *
      Assn.list uPtr x.uList *
      copySlots (parCtrlBase scrPtr x.cfg.n x.cfg.m x.cfg.Δ)
        (parCopyBase scrPtr x.cfg.n x.cfg.m x.cfg.Δ) x.cfg.n x.cfg.m x.cfg.Δ
        (fun j => CopySlotState.init x.G x.cfg.Δ α β j) (parCopies x.cfg.n) *
      bipViews (parBaseV scrPtr x.cfg.n x.cfg.m x.cfg.Δ) x.cfg (parViewCap x.cfg.m x.cfg.Δ)
        x.G x.χ missL0 (fun _ => x.χ) (fun _ => 0) (parCopies x.cfg.n)
  -- Step 1: Deterministic `Tri` for `r0 := fPrep(bh, uLen, scrPtr)`
  have hStep1 : Tri w p
      (fun ρ => $ (-1 : ℤ) * (⌜ρ = argRegs args⌝ *
        ((lemma32BatchSpec w False).withCost fun x _ =>
          lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ).pre x args))
      (.call 4 fPrep [.reg 0, .reg 2, .reg 3])
      (fun o ρ => ⌜o = .normal⌝ * Mid ρ) := by
    refine Tri.mono_pre (P := fun ρ => ⌜ρ = argRegs args⌝ *
      (((lemma32BatchSpec w False).withCost fun x _ =>
        lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ).pre x args * $ (-1 : ℤ)))
      ?_ (fun ρ => by rw [mul_comm ($ (-1 : ℤ)), mul_assoc])
    intro st ω h_0 hf_0 c_0 hpre_0 hd_0 hin_0 hok_0 hw_0
    obtain ⟨hρ_0, hrest_0⟩ := Assn.pure_mul_apply.mp hpre_0
    obtain ⟨h_s, h_neg, c_s, c_neg, _, rfl, rfl, hs_0, ⟨rfl, hc_neg⟩⟩ := hrest_0
    rw [Heap.union_empty] at hd_0 hin_0 hok_0
    obtain ⟨h_m, h_c, c_m, c_c, _, rfl, rfl, hm_0, ⟨rfl, hc_c⟩⟩ := hs_0
    rw [Heap.union_empty] at hd_0 hin_0 hok_0
    simp only [lemma32BatchSpec, Assn.iSup_apply] at hm_0
    obtain ⟨h, uPtr, scrPtr, hpre_m⟩ := hm_0
    obtain ⟨h_bu, h_scr, c_bu, c_scr, hd_bus, rfl, rfl, hbu', hscr'⟩ := hpre_m
    obtain ⟨h_b, h_u, c_b, c_u, hd_bu, rfl, rfl, hb0', hu'⟩ := hbu'
    obtain ⟨⟨hargs, hbip, hΔ2, hΔm, hnd, hu_pos, hu_lt, hmatch, huncol, hwb⟩, hb'⟩ :=
      Assn.pure_mul_apply.mp hb0'
    have hχ_part : x.G.IsPartialColoring x.cfg.Δ x.χ := bipBase_isPartial hb'
    have hscr_end : scrPtr + lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ ≤ 2 ^ w := by
      have hne : 0 < lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ := by
        unfold lemma32ParScratchSize; dsimp only; omega
      have hscr_ne : h_scr (scrPtr + lemma32ParScratchSize x.cfg.n x.cfg.m x.cfg.Δ - 1) ≠ none :=
        (free_dom_iff hscr' _).mpr ⟨by omega, by omega⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hscr_ne
      have hdom := (Heap.addrOk_union.mp hok_0).2 _ v hv
      omega
    have hu_le_m : x.uList.length ≤ x.cfg.m := finListOfNatList_length_le hnd hu_lt
    let uFin : List (Fin x.cfg.m) := finListOfNatList x.cfg.m x.uList hu_lt
    have huFin_nat : edgeNatList uFin = x.uList := edgeNatList_finListOfNatList hu_lt
    have huFin_nd : uFin.Nodup := finListOfNatList_nodup hnd hu_lt
    have huFin_fs : uFin.toFinset = Sec3Top.edgeFinsetOfList x.cfg.m x.uList :=
      finListOfNatList_toFinset hu_lt
    -- Call `fPrep` directly on `(h_b.union h_scr)` framing `(h_u.union hf_0)`!
    obtain ⟨bodyP, hpP, htriP⟩ := hPrep
    have hreg_vals : st.regs 0 = h ∧ st.regs 2 = x.uList.length ∧ st.regs 3 = scrPtr := by
      simp [hρ_0, hargs, argRegs]
    have hevP : evalArgs w st [.reg 0, .reg 2, .reg 3] = some [h, x.uList.length, scrPtr] := by
      simp [evalArgs, Expr.eval, hreg_vals.1, hreg_vals.2.1, hreg_vals.2.2]
    have hd_b_scr : h_b.Disjoint h_scr := (Heap.disjoint_union_left.mp hd_bus).1
    have hd_u_scr : h_u.Disjoint h_scr := (Heap.disjoint_union_left.mp hd_bus).2
    have hd_bs_u : (h_b.union h_scr).Disjoint h_u :=
      Heap.disjoint_union_left.mpr ⟨hd_bu, hd_u_scr.symm⟩
    have hd_bs_hf : (h_b.union h_scr).Disjoint hf_0 :=
      Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_0).1).1,
        (Heap.disjoint_union_left.mp hd_0).2⟩
    have hd_u_hf : h_u.Disjoint hf_0 :=
      (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_0).1).2
    have hd_bs_uf : (h_b.union h_scr).Disjoint (h_u.union hf_0) :=
      Heap.disjoint_union_right.mpr ⟨hd_bs_u, hd_bs_hf⟩
    have hin_bs_uf : ((h_b.union h_scr).union (h_u.union hf_0)).In st.mem := by
      have h1 := (Heap.in_union hd_0).mp hin_0
      have h2 := (Heap.in_union hd_bus).mp h1.1
      have h3 := (Heap.in_union hd_bu).mp h2.1
      exact (Heap.in_union hd_bs_uf).mpr
        ⟨(Heap.in_union hd_b_scr).mpr ⟨h3.1, h2.2⟩, (Heap.in_union hd_u_hf).mpr ⟨h3.2, h1.2⟩⟩
    have hok_bs : (h_b.union h_scr).AddrOk w := by
      simp only [Heap.addrOk_union] at hok_0 ⊢
      exact ⟨hok_0.1.1, hok_0.2⟩
    have hok_u : h_u.AddrOk w := (Heap.addrOk_union.mp (Heap.addrOk_union.mp hok_0).1).2
    let PD : Lemma32ParPrepData := ⟨x.cfg, x.G, x.χ, x.uList.length⟩
    let cPrep : ℕ := KPrep * (parCopies x.cfg.n + x.cfg.m / x.cfg.Δ + ceilLog2 x.uList.length + 2) + 400
    have hpreP : ((lemma32ParPrepSpec w).withCost fun D _ =>
        KPrep * (parCopies D.cfg.n + D.cfg.m / D.cfg.Δ + ceilLog2 D.lenU + 2) + 400).pre
        PD [h, x.uList.length, scrPtr] (h_b.union h_scr) (c_b + c_scr + (cPrep : ℤ)) := by
      refine ⟨h_b.union h_scr, Heap.empty, c_b + c_scr, (cPrep : ℤ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, rfl, rfl⟩
      simp only [lemma32ParPrepSpec, Assn.iSup_apply]
      refine ⟨h, scrPtr, h_b, h_scr, c_b, c_scr, hd_b_scr, rfl, rfl, ?_, hscr'⟩
      rw [Assn.pure_mul_apply]
      exact ⟨⟨rfl, hΔ2, hΔm, hu_pos, hu_le_m, hwb⟩, hb'⟩
    obtain ⟨oP, stP, kP, hP', cP', hrunP, hqP, hdP', hinP', hokP', hcostP⟩ :=
      htriP PD [h, x.uList.length, scrPtr] (startState [h, x.uList.length, scrPtr] st.mem st.pos) ω
        (h_b.union h_scr) (h_u.union hf_0) (c_b + c_scr + (cPrep : ℤ))
        (Assn.pure_mul_apply.mpr ⟨rfl, hpreP⟩) hd_bs_uf hin_bs_uf hok_bs
        (wordsOk_startState (evalArgs_lt hw_0.1 hw_0.2 hevP) hw_0.2)
    obtain ⟨hPm, hPgc, cPm, cPgc, hdPgc, rfl, rfl, hPm', hPgc'⟩ := hqP
    simp only [lemma32ParPrepSpec, Spec.withCost, Assn.iSup_apply] at hPm'
    obtain ⟨h', scrPtr', α, β, kBaseA, baseABL, missL0, hP7⟩ := hPm'
    obtain ⟨hP6, hP_vw, cP6, cP_vw, hdP6, rfl, rfl, hP6', hP_vw'⟩ := hP7
    obtain ⟨hP5, hP_sl, cP5, cP_sl, hdP5, rfl, rfl, hP5', hP_sl'⟩ := hP6'
    obtain ⟨hP4, hP_tp, cP4, cP_tp, hdP4, rfl, rfl, hP4', hP_tp'⟩ := hP5'
    obtain ⟨hP3, hP_abF, cP3, cP_abF, hdP3, rfl, rfl, hP3', hP_abF'⟩ := hP4'
    obtain ⟨hP2, hP_ab, cP2, cP_ab, hdP2, rfl, rfl, hP2', hP_ab'⟩ := hP3'
    obtain ⟨hP1, hP_hdr, cP1, cP_hdr, hdP1, rfl, rfl, hP1', hP_hdr'⟩ := hP2'
    obtain ⟨⟨hargsP, hoP0, h2lc, hBaseAB, hlen_div, hlen_m⟩, hP_b'⟩ := Assn.pure_mul_apply.mp hP1'
    injection hargsP with hhP ha1; injection ha1 with _ ha2; injection ha2 with hscrP _
    subst hhP hscrP
    have hcl : ceilLog2 x.uList.length ≤ Nat.log 2 (max x.cfg.n 2) + 1 := by
      have hu_le_n : x.uList.length ≤ x.cfg.n := by
        have h2 := hmatch.two_mul_card_le
        rw [Sec3Top.card_edgeFinsetOfList_of_nodup hnd hu_lt, Fintype.card_fin] at h2
        omega
      unfold ceilLog2
      split_ifs with h1
      · omega
      · have hle : x.uList.length - 1 ≤ max x.cfg.n 2 := by omega
        have := Nat.log_mono_right (b := 2) hle; omega
    have hcost_rem : cPrep + lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ + 90 ≤
        lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ := by
      unfold lemma32BatchCost cPrep
      have h1 : KPrep * (parCopies x.cfg.n + x.cfg.m / x.cfg.Δ + ceilLog2 x.uList.length + 2) ≤
          KPrep * (parCopies x.cfg.n + x.cfg.m / x.cfg.Δ + Nat.log 2 (max x.cfg.n 2) + 3) :=
        Nat.mul_le_mul_left KPrep (by omega)
      omega
    have hst_call : Runs w p ω (.call 4 fPrep [.reg 0, .reg 2, .reg 3]) st .normal
        { mem := stP.mem, regs := Function.update st.regs 4 oP.value, pos := stP.pos }
        (argsSize [.reg 0, .reg 2, .reg 3] + kP + 1) :=
      runs_call_iff.mpr ⟨[h, x.uList.length, scrPtr], bodyP, oP, stP, kP, hevP, hpP, hrunP, rfl, rfl, rfl⟩
    have hρ_mid : Function.update st.regs 4 oP.value = argRegs [h, uPtr, x.uList.length, scrPtr, 0] := by
      funext i
      by_cases hi : i = 4
      · subst hi; simp [hoP0, argRegs]
      · simp [Function.update_of_ne hi, hρ_0, hargs, argRegs]
        rcases i with _ | _ | _ | _ | _ | i' <;> simp_all
    -- Rearrange `(hPm ∪ hPgc) ∪ h_u` cleanly
    have hdPm_u : ((((((hP1.union hP_hdr).union hP_ab).union hP_abF).union hP_tp).union hP_sl).union hP_vw).Disjoint h_u :=
      (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hdP').1).1
    have hdPm_hf : ((((((hP1.union hP_hdr).union hP_ab).union hP_abF).union hP_tp).union hP_sl).union hP_vw).Disjoint hf_0 :=
      (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hdP').1).2
    have hdPgc_u : hPgc.Disjoint h_u := (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hdP').2).1
    have hdPgc_hf : hPgc.Disjoint hf_0 := (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hdP').2).2
    let hM5 : Heap := ((((hP1.union hP_hdr).union hP_ab).union hP_abF).union hP_tp).union h_u
    let hM : Heap := (hM5.union hP_sl).union hP_vw
    have hdM : ((((hP1.union hP_hdr).union hP_ab).union hP_abF).union hP_tp).Disjoint h_u ∧
        hM5.Disjoint hP_sl ∧ (hM5.union hP_sl).Disjoint hP_vw ∧
        hM.Disjoint hPgc ∧ (hM.union hPgc).Disjoint hf_0 := by
      simp only [hM, hM5, Heap.disjoint_union_left]
        at hdP5 hdP6 hdPgc hdPm_u hdPm_hf hdPgc_u hdPgc_hf hd_u_hf ⊢
      exact ⟨hdPm_u.1.1,
        ⟨hdP5, hdPm_u.1.2.symm⟩,
        ⟨⟨hdP6.1, hdPm_u.2.symm⟩, hdP6.2⟩,
        ⟨⟨⟨hdPgc.1.1, hdPgc_u.symm⟩, hdPgc.1.2⟩, hdPgc.2⟩,
        ⟨⟨⟨⟨hdPm_hf.1.1, hd_u_hf⟩, hdPm_hf.1.2⟩, hdPm_hf.2⟩, hdPgc_hf⟩⟩
    have hinM : ((hM.union hPgc).union hf_0).In stP.mem := by
      have h1 := (Heap.in_union hdP').mp hinP'
      have h2 := (Heap.in_union hdPgc).mp h1.1
      have h3 := (Heap.in_union hdP6).mp h2.1
      have h4 := (Heap.in_union hdP5).mp h3.1
      have h5 := (Heap.in_union hd_u_hf).mp h1.2
      exact (Heap.in_union hdM.2.2.2.2).mpr
        ⟨(Heap.in_union hdM.2.2.2.1).mpr
          ⟨(Heap.in_union hdM.2.2.1).mpr
            ⟨(Heap.in_union hdM.2.1).mpr
              ⟨(Heap.in_union hdM.1).mpr ⟨h4.1, h5.1⟩, h4.2⟩, h3.2⟩, h2.2⟩, h5.2⟩
    have hokM : (hM.union hPgc).AddrOk w := by
      simp only [hM, hM5, Heap.addrOk_union] at hokP' hok_u ⊢
      exact ⟨⟨⟨⟨hokP'.1.1.1, hok_u⟩, hokP'.1.1.2⟩, hokP'.1.2⟩, hokP'.2⟩
    let tailCred : ℤ := (lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ + 80 : ℤ)
    let extraC : ℤ := (lemma32BatchCost KPrep stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ : ℤ) -
        1 - (cPrep : ℤ) - (argsSize [.reg 0, .reg 2, .reg 3] + 1 : ℕ) - tailCred
    have hfa3 : argsSize [.reg 0, .reg 2, .reg 3] = 3 := rfl
    have hextra_nn : 0 ≤ extraC := by dsimp only [extraC, tailCred]; rw [hfa3]; push_cast at hcost_rem ⊢; omega
    refine ⟨.normal, { mem := stP.mem, regs := Function.update st.regs 4 oP.value, pos := stP.pos },
      argsSize [.reg 0, .reg 2, .reg 3] + kP + 1, hM.union hPgc,
      (tailCred + (cP1 + cP_hdr + cP_ab + cP_abF + cP_tp + c_u + cP_sl + cP_vw)) + (cPgc + extraC),
      hst_call, ?_, hdM.2.2.2.2, hinM, hokM, ?_⟩
    · refine ⟨hM, hPgc, _, cPgc + extraC, hdM.2.2.2.1, rfl, rfl, ?_,
        by change 0 ≤ cPgc + extraC; have : 0 ≤ cPgc := hPgc'; omega⟩
      dsimp only
      rw [Assn.pure_mul_apply]
      refine ⟨rfl, ?_⟩
      simp only [Mid, Assn.iSup_apply]
      refine ⟨h, uPtr, scrPtr, α, β, kBaseA, baseABL, missL0, uFin, ?_⟩
      refine ⟨hM5.union hP_sl, hP_vw,
        tailCred + cP1 + cP_hdr + cP_ab + cP_abF + cP_tp + c_u + cP_sl, cP_vw,
        hdM.2.2.1, rfl, by ring, ?_, hP_vw'⟩
      refine ⟨hM5, hP_sl, tailCred + cP1 + cP_hdr + cP_ab + cP_abF + cP_tp + c_u, cP_sl, hdM.2.1, rfl, rfl, ?_, hP_sl'⟩
      refine ⟨_, h_u, tailCred + cP1 + cP_hdr + cP_ab + cP_abF + cP_tp, c_u, hdM.1, rfl, rfl, ?_, hu'⟩
      refine ⟨_, hP_tp, tailCred + cP1 + cP_hdr + cP_ab + cP_abF, cP_tp, hdP4, rfl, rfl, ?_, hP_tp'⟩
      refine ⟨_, hP_abF, tailCred + cP1 + cP_hdr + cP_ab, cP_abF, hdP3, rfl, rfl, ?_, hP_abF'⟩
      refine ⟨_, hP_ab, tailCred + cP1 + cP_hdr, cP_ab, hdP2, rfl, rfl, ?_, hP_ab'⟩
      refine ⟨hP1, hP_hdr, tailCred + cP1, cP_hdr, hdP1, rfl, rfl, ?_, hP_hdr'⟩
      refine ⟨Heap.empty, hP1, tailCred, cP1, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl, ?_, hP_b'⟩
      rw [Assn.pure_mul_apply]
      exact ⟨⟨hargs, hρ_mid, huFin_nat,
        ⟨hbip, hΔ2, hΔm, hmatch, huFin_nd, huFin_fs, by rw [finListOfNatList_length]; exact hu_pos,
         by rw [finListOfNatList_length]; exact hu_le_m, hχ_part, huncol,
         h2lc, hBaseAB, hlen_div, hlen_m, hwb, hscr_end⟩⟩, rfl, rfl⟩
    · dsimp only [extraC, tailCred] at *
      omega
  -- Step 2: Probabilistic `TriP` for `ok := fTail(bh, uPtr, scrPtr) ;; return ok`
  have hStep2 : TriP w p Mid
      (.seq (.call 5 fTail [.reg 0, .reg 1, .reg 3]) (.ret (.reg 5)))
      Q
      (((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) := by
    refine TriP.exists_pre fun h => TriP.exists_pre fun uPtr => TriP.exists_pre fun scrPtr =>
      TriP.exists_pre fun α => TriP.exists_pre fun β => TriP.exists_pre fun kBaseA =>
      TriP.exists_pre fun baseABL => TriP.exists_pre fun missL0 => TriP.exists_pre fun uFin => ?_
    let T : Lemma32BatchTailData :=
      ⟨x.cfg, x.G, x.χ, missL0, Sec3Top.edgeFinsetOfList x.cfg.m x.uList, uFin, α, β, kBaseA, baseABL⟩
    refine TriP.of_regs fun ρ hρw => ?_
    refine TriP.mono_pre (P := fun ρ' => ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        ρ = argRegs [h, uPtr, x.uList.length, scrPtr, 0] ∧
        edgeNatList uFin = x.uList ∧
        Lemma32BatchTailValid w T scrPtr⌝ *
      (⌜ρ' = ρ⌝ *
        $ (lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ + 80 : ℤ) *
        bipBaseFrozen h x.cfg x.G x.χ missL0 *
        Assn.list scrPtr (parBatchHdr scrPtr x.cfg.n x.cfg.m x.cfg.Δ x.uList.length
          (2 ^ ceilLog2 x.uList.length - 1) α β kBaseA baseABL.length) *
        Assn.list (parBaseAB scrPtr) baseABL *
        Assn.free (parBaseAB scrPtr + baseABL.length) (x.cfg.m - baseABL.length) *
        Assn.free (parTapeBase scrPtr x.cfg.m) (parCopies x.cfg.n * parMaxDraws x.cfg.m x.cfg.Δ) *
        Assn.list uPtr x.uList *
        copySlots (parCtrlBase scrPtr x.cfg.n x.cfg.m x.cfg.Δ)
          (parCopyBase scrPtr x.cfg.n x.cfg.m x.cfg.Δ) x.cfg.n x.cfg.m x.cfg.Δ
          (fun j => CopySlotState.init x.G x.cfg.Δ α β j) (parCopies x.cfg.n) *
        bipViews (parBaseV scrPtr x.cfg.n x.cfg.m x.cfg.Δ) x.cfg (parViewCap x.cfg.m x.cfg.Δ)
          x.G x.χ missL0 (fun _ => x.χ) (fun _ => 0) (parCopies x.cfg.n))) ?_
      (fun ρ' h_x c_x hx => by
        obtain ⟨rfl, hrest⟩ := Assn.pure_mul_apply.mp hx
        obtain ⟨h1, h2, c1, c2, hd1, rfl, rfl, h1', h2'⟩ := hrest
        obtain ⟨h1b, h2b, c1b, c2b, hd1b, rfl, rfl, h1b', h2b'⟩ := h1'
        obtain ⟨h1c, h2c, c1c, c2c, hd1c, rfl, rfl, h1c', h2c'⟩ := h1b'
        obtain ⟨h1d, h2d, c1d, c2d, hd1d, rfl, rfl, h1d', h2d'⟩ := h1c'
        obtain ⟨h1e, h2e, c1e, c2e, hd1e, rfl, rfl, h1e', h2e'⟩ := h1d'
        obtain ⟨h1f, h2f, c1f, c2f, hd1f, rfl, rfl, h1f', h2f'⟩ := h1e'
        obtain ⟨h1g, h2g, c1g, c2g, hd1g, rfl, rfl, h1g', h2g'⟩ := h1f'
        obtain ⟨h1h, h2h, c1h, c2h, hd1h, rfl, rfl, h1h', h2h'⟩ := h1g'
        obtain ⟨hpure, hcred⟩ := Assn.pure_mul_apply.mp h1h'
        rw [Assn.pure_mul_apply]; refine ⟨hpure, ?_⟩
        refine ⟨_, h2, _, c2, hd1, rfl, rfl, ?_, h2'⟩
        refine ⟨_, h2b, _, c2b, hd1b, rfl, rfl, ?_, h2b'⟩
        refine ⟨_, h2c, _, c2c, hd1c, rfl, rfl, ?_, h2c'⟩
        refine ⟨_, h2d, _, c2d, hd1d, rfl, rfl, ?_, h2d'⟩
        refine ⟨_, h2e, _, c2e, hd1e, rfl, rfl, ?_, h2e'⟩
        refine ⟨_, h2f, _, c2f, hd1f, rfl, rfl, ?_, h2f'⟩
        refine ⟨_, h2g, _, c2g, hd1g, rfl, rfl, ?_, h2g'⟩
        refine ⟨_, h2h, _, c2h, hd1h, rfl, rfl, ?_, h2h'⟩
        exact Assn.pure_mul_apply.mpr ⟨rfl, hcred⟩)
    refine TriP.pure_pre fun ⟨hargs, hρ, huFin_nat, hTV⟩ => ?_
    have hρ_eq : ρ = argRegs [h, uPtr, x.uList.length, scrPtr, 0] := hρ
    have hArgsTail : EvalsArgs w ρ
        (((lemma32BatchTailSpec w False).withCost fun T _ =>
          lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ).pre T [h, uPtr, scrPtr] * 1)
        [.reg 0, .reg 1, .reg 3] [h, uPtr, scrPtr] := by
      intro st_e _ _ hρ_e _ _
      have h0 : st_e.regs 0 = h := by simp [hρ_e, hρ_eq, argRegs]
      have h1 : st_e.regs 1 = uPtr := by simp [hρ_e, hρ_eq, argRegs]
      have h3 : st_e.regs 3 = scrPtr := by simp [hρ_e, hρ_eq, argRegs]
      have hw0 : h < 2 ^ w := by simpa [hρ_eq, argRegs] using hρw 0
      have hw1 : uPtr < 2 ^ w := by simpa [hρ_eq, argRegs] using hρw 1
      have hw3 : scrPtr < 2 ^ w := by simpa [hρ_eq, argRegs] using hρw 3
      simp [evalArgs, Expr.eval, h0, h1, h3]
    have hCall : TriP w p
        (fun ρ' => ⌜ρ' = ρ⌝ * $ (79 : ℤ) *
          (((lemma32BatchTailSpec w False).withCost fun T _ =>
            lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ).pre T [h, uPtr, scrPtr] * 1))
        (.call 5 fTail [.reg 0, .reg 1, .reg 3])
        (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ 5 v⌝ *
          $ (79 - (argsSize [.reg 0, .reg 1, .reg 3] + 1) : ℤ) *
          (((lemma32BatchTailSpec w False).withCost fun T _ =>
            lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ).post T [h, uPtr, scrPtr] v * 1))
        (((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) :=
      TriP.call hTail hArgsTail
    have hRet : TriP w p
        (fun ρ' => ⨆ v, ⌜ρ' = Function.update ρ 5 v⌝ *
          $ (79 - (argsSize [.reg 0, .reg 1, .reg 3] + 1) : ℤ) *
          (((lemma32BatchTailSpec w False).withCost fun T _ =>
            lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ).post T [h, uPtr, scrPtr] v * 1))
        (.ret (.reg 5))
        Q 0 := by
      refine TriP.of_tri ?_
      intro st ω h_r hf_r c_r hpre_r0 hd_r hin_r hok_r hw_r
      simp only [Assn.iSup_apply] at hpre_r0
      obtain ⟨v, hpre_r⟩ := hpre_r0
      obtain ⟨hρ_r, hrest_r⟩ := Assn.pure_credits_apply.mp hpre_r
      rw [mul_one] at hrest_r
      simp only [lemma32BatchTailSpec, Spec.withCost, Assn.iSup_apply] at hrest_r
      obtain ⟨h', uPtr', scrPtr', χ', hpost_r⟩ := hrest_r
      simp only [mul_assoc] at hpost_r
      obtain ⟨⟨hargs', hv01, hv0, hv1⟩, hbody_r⟩ := Assn.pure_mul_apply.mp hpost_r
      injection hargs' with hh_eq ha1
      injection ha1 with hu_eq ha2
      injection ha2 with hscr_eq _
      subst hh_eq hu_eq hscr_eq
      have hreg5 : st.regs 5 = v := by simp [hρ_r]
      have hv_lt : v < 2 ^ w := hreg5 ▸ hw_r.1 5
      have hsub : argsSize [.reg 0, .reg 1, .reg 3] = 3 := rfl
      refine ⟨.returned v, st, 2, h_r, c_r - 2,
        runs_ret_iff.mpr ⟨v, by simp [Expr.eval, hreg5], rfl, rfl, rfl⟩,
        ?_, hd_r, hin_r, hok_r, by omega⟩
      refine ⟨h_r, Heap.empty, c_r - (79 - (argsSize [.reg 0, .reg 1, .reg 3] + 1)),
        (79 - (argsSize [.reg 0, .reg 1, .reg 3] + 1)) - 2,
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_,
        by change 0 ≤ _; rw [hsub]; omega⟩
      simp only [Q, lemma32BatchSpec, Spec.withCost, Assn.iSup_apply, mul_assoc]
      refine ⟨h, uPtr, scrPtr, χ', Assn.pure_mul_apply.mpr ⟨⟨hargs, hv01, hv0, hv1⟩, ?_⟩⟩
      simpa only [show T.uList = uFin from rfl, huFin_nat] using hbody_r
    have hSeq := TriP.seq_normal (R := fun ρ' => ⨆ v, ⌜ρ' = Function.update ρ 5 v⌝ *
        $ (79 - (argsSize [.reg 0, .reg 1, .reg 3] + 1) : ℤ) *
        (((lemma32BatchTailSpec w False).withCost fun T _ =>
          lemma32BatchTailCost stepCred KSetup KStep KClean T.cfg.n T.cfg.m T.cfg.Δ).post T [h, uPtr, scrPtr] v * 1))
      (hCall.mono_post fun o ρ' => by
        cases o with
        | normal =>
          intro h_x c_x hx
          simp only [Assn.iSup_apply] at hx
          obtain ⟨v, hvx⟩ := hx
          obtain ⟨⟨_, hρv⟩, hrest⟩ := Assn.pure_credits_apply.mp hvx
          rw [Assn.pure_mul_apply]
          refine ⟨rfl, ?_⟩
          rw [Assn.iSup_apply]
          exact ⟨v, Assn.pure_credits_apply.mpr ⟨hρv, hrest⟩⟩
        | returned _ =>
          refine iSup_le fun v h_x c_x hx => ?_
          obtain ⟨⟨habs, _⟩, _⟩ := Assn.pure_credits_apply.mp hx
          cases habs)
      hRet
    rw [add_zero] at hSeq
    refine hSeq.mono_pre fun ρ' => ?_
    intro h_s c_s hs
    simp only [mul_assoc] at hs
    obtain ⟨rfl, hrest_s⟩ := Assn.pure_mul_apply.mp hs
    have hcred_s := Assn.credits_mul_apply.mp hrest_s
    refine Assn.credits_mul_apply.mpr ?_
    refine Assn.pure_credits_apply.mpr ⟨rfl, ?_⟩
    rw [mul_one]
    refine ⟨h_s, Heap.empty, c_s - (lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ + 80 : ℤ),
      (lemma32BatchTailCost stepCred KSetup KStep KClean x.cfg.n x.cfg.m x.cfg.Δ : ℤ),
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_, rfl, rfl⟩
    simp only [lemma32BatchTailSpec, Assn.iSup_apply]
    refine ⟨h, uPtr, scrPtr, ?_⟩
    have hu_eq : Assn.list uPtr x.uList = Assn.list uPtr (edgeNatList T.uList) := by
      rw [show T.uList = uFin from rfl, huFin_nat]
    have hlen_eq : T.uList.length = x.uList.length := by
      have := congrArg List.length huFin_nat
      simpa [edgeNatList] using this
    have hhdr_eq : parBatchHdr scrPtr T.cfg.n T.cfg.m T.cfg.Δ T.uList.length
        (2 ^ ceilLog2 T.uList.length - 1) T.α T.β T.kBaseA T.baseABL.length =
        parBatchHdr scrPtr x.cfg.n x.cfg.m x.cfg.Δ x.uList.length
        (2 ^ ceilLog2 x.uList.length - 1) α β kBaseA baseABL.length := by
      dsimp only [T]; rw [hlen_eq]
    rw [← hu_eq, hhdr_eq]
    simp only [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨trivial, hTV⟩, hcred_s⟩
  have hFull := TriP.seq_normal (TriP.of_tri hStep1) hStep2
  rw [zero_add] at hFull
  refine hFull.mono_pre fun ρ => ?_
  rw [← mul_assoc, Assn.credits_mul_credits]
  simp only [add_neg_cancel, Assn.credits_zero, one_mul]
  exact le_rfl

end Sec3

end Vizing
