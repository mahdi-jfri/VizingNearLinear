module

public import Vizing.Sec3Prog.Lemma32Coupling

/-!
# Interleaved virtual-clock scheduler for parallel Lemma 3.2 (`Lemma32Scheduler`)

Implements and verifies `lemma32RunInterleaved`, which runs `r = parCopies n` independent copies
of Algorithm 1 in parallel on a shared virtual model-step clock `tick = 1, 2, ..., parMaxTick - 1`,
stopping operationally at the first `(tick, j)` where `lemma32StepFor` finishes a copy's **for**
loop (`done == 1` in `.forPhase`, phase code `2`; ties broken to smallest copy index `j`),
mirroring `fastestSucceedingCopy` (`Vizing/Bipartite/Lemma32.lean`).

* `sumCopyPot`: sum of per-copy amortized potentials `copySlotPot` across all `r` copies, bounded
  initially by `O(r * (m / Δ + 1) * (log n + 1)) = O((m / Δ + 1) * (log n + 1)^2)`.
* `lemma32RunInterleaved_generic_meets`: single unified `Meets` proof parameterized by a slot/view
  tracking assertion `SlotInv` and an exit proposition `NoWinOk`:
  - `lemma32RunInterleaved_meets` (`NoWinOk := True`): all-tape deterministic `Meets` returning
    `win ≤ r` (used for the all-`ω` fallback branch of `TriP.loop_retry`).
  - `lemma32RunInterleaved_good_meets` (`NoWinOk := False`): good-tape `Meets` when copy `jWin`
    has `tapeExtractSeq ... = some seqIdx` with `seqIdx ∉ Bad jWin`, proving that some copy
    **`win < r`** succeeds with a `WinnerWitness` via `CopyTracksIso` and
    `lemma32AdvanceCopy_tracks_iso`. It does not prove `win = fastestSucceedingCopy`; both
    `Vizing.Sec3Top.Lemma32MeetsP` and the paper's argument (`bipartite.tex:227-228`) need only a
    successful copy.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

open Bipartite EdgeGraph

namespace Sec3

/-! ### 1. Sum of per-copy amortized potentials -/

/-- Sum of `copySlotPot` across copies `0, 1, ..., len - 1`. -/
def sumCopyPot (stepCred KSetup KStep n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumCopyPot stepCred KSetup KStep n m Δ slots k +
      copySlotPot stepCred KSetup KStep n m Δ k (slots k)

theorem sumCopyPot_ge_at (stepCred KSetup KStep n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) {r j : ℕ} (hj : j < r) :
    copySlotPot stepCred KSetup KStep n m Δ j (slots j) ≤
      sumCopyPot stepCred KSetup KStep n m Δ slots r := by
  induction r with
  | zero => omega
  | succ k ih =>
    simp only [sumCopyPot]
    by_cases hjk : j = k
    · subst hjk; omega
    · have := ih (by omega); omega

theorem sumCopyPot_update (stepCred KSetup KStep n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) (S' : CopySlotState G Δ α β) {r j : ℕ} (hj : j < r) :
    sumCopyPot stepCred KSetup KStep n m Δ (Function.update slots j S') r +
      copySlotPot stepCred KSetup KStep n m Δ j (slots j) =
    sumCopyPot stepCred KSetup KStep n m Δ slots r +
      copySlotPot stepCred KSetup KStep n m Δ j S' := by
  induction r with
  | zero => omega
  | succ k ih =>
    simp only [sumCopyPot]
    by_cases hjk : j = k
    · subst hjk
      have hcongr : ∀ t, t ≤ j →
          sumCopyPot stepCred KSetup KStep n m Δ (Function.update slots j S') t =
          sumCopyPot stepCred KSetup KStep n m Δ slots t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t' ih' =>
          simp only [sumCopyPot, ih' (by omega), Function.update_of_ne (by omega : t' ≠ j)]
      rw [hcongr j le_rfl, Function.update_self]
      omega
    · have hrec := ih (by omega)
      rw [Function.update_of_ne (by omega : k ≠ j)]
      omega

theorem sumCopyPot_init_le (stepCred KSetup KStep n m Δ r : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} :
    sumCopyPot stepCred KSetup KStep n m Δ (fun j => CopySlotState.init G Δ α β j) r ≤
      r * ((stepCred + 6 * KSetup + KStep + 1600) *
        ((parBudget m Δ + 1) * (Nat.log 2 (max n 2) + 1))) := by
  induction r with
  | zero => simp [sumCopyPot]
  | succ k ih =>
    simp only [sumCopyPot]
    have hk := copySlotPot_init_le stepCred KSetup KStep n m Δ k (G := G) (α := α) (β := β)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ### 2. Procedure `lemma32RunInterleaved` and batch data -/

/-- Interleaved virtual-clock scheduler: advances all `r` copies together on ticks
`1, 2, ..., parMaxTick - 1` until the first copy finishes (`done == 1`, ties to smallest `j`),
returning `win < r` on success or `r` if all copies fail. -/
wram_def lemma32RunInterleaved (fAdvanceCopy : ℕ) (bh, hdr, uArr) {
  r := mem[hdr + 8]
  B := mem[hdr + 9]
  maxTick := 8 * B + 2
  win := r
  tick := 1
  while tick < maxTick {
    if win == r {
      j := 0
      while j < r {
        if win == r {
          done := fAdvanceCopy(bh, hdr, uArr, j, tick)
          if done == 1 {
            win := j
          }
          j := j + 1
        } else {
          j := j + 1
        }
      }
      tick := tick + 1
    } else {
      return win
    }
  }
  return win
}

/-- Bundled batch context for `lemma32RunInterleaved`. -/
structure Lemma32RunData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  uList : List (Fin cfg.m)
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  baseABL : List ℕ
  xs : List ℕ

/-- Batch-level static validity (copy-independent part of `Lemma32BatchCtxValid`). -/
structure Lemma32RunCtxValid (w : ℕ) (D : Lemma32RunData) (hdr : ℕ) : Prop where
  bip : D.G.toSimpleGraph.IsBipartite
  Δ_ge : 2 ≤ D.cfg.Δ
  Δ_le_m : D.cfg.Δ ≤ D.cfg.m
  u_match : D.G.IsMatching D.U
  u_nodup : D.uList.Nodup
  u_finset : D.uList.toFinset = D.U
  u_pos : 1 ≤ D.uList.length
  u_le_m : D.uList.length ≤ D.cfg.m
  α_in : D.α ∈ Finset.Icc 1 D.cfg.Δ
  β_in : D.β ∈ Finset.Icc 1 D.cfg.Δ
  αβ : D.α ≠ D.β
  χ_part : D.G.IsPartialColoring D.cfg.Δ D.χ_base
  u_uncol : ∀ e ∈ D.U, D.χ_base e = none
  baseAB : BaseABSpec D.G D.χ_base D.α D.β D.kBaseA D.baseABL
  baseAB_le_B : D.baseABL.length ≤ parBudget D.cfg.m D.cfg.Δ
  xs_len : D.xs.length = parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ
  wb : lemma32ParWordBound D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
  scr_end : hdr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w

theorem Lemma32RunCtxValid.u_card_pos {w : ℕ} {D : Lemma32RunData} {hdr : ℕ}
    (h : Lemma32RunCtxValid w D hdr) : 0 < D.U.card := by
  rw [← h.u_finset, List.toFinset_card_of_nodup h.u_nodup]
  exact h.u_pos

theorem Lemma32RunCtxValid.toCopyCtx {w : ℕ} {D : Lemma32RunData} {hdr : ℕ}
    (h : Lemma32RunCtxValid w D hdr) {j tick ns : ℕ}
    {S : CopySlotState D.G D.cfg.Δ D.α D.β} {χ : Fin D.cfg.m → Option ℕ}
    (hj : j < parCopies D.cfg.n) (ht1 : 1 ≤ tick) (ht2 : tick < parMaxTick D.cfg.m D.cfg.Δ) :
    Lemma32BatchCtxValid w
      ⟨D.cfg, D.G, D.χ_base, D.missL0, D.U, D.uList, D.mask, D.α, D.β, D.kBaseA, D.baseABL, D.xs,
       j, tick, S, χ, ns⟩ hdr :=
  ⟨h.bip, h.Δ_ge, h.Δ_le_m, h.u_match, h.u_nodup, h.u_finset, h.u_pos, h.u_le_m,
   h.α_in, h.β_in, h.αβ, h.baseAB, h.baseAB_le_B, h.xs_len, hj, ht1, ht2, h.wb, h.scr_end⟩

/-- Winning-copy postcondition witness at index `win < parCopies D.cfg.n`. -/
def WinnerWitness (D : Lemma32RunData)
    (slots : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β)
    (χs : ℕ → Fin D.cfg.m → Option ℕ) (numSets : ℕ → ℕ) (win : ℕ) : Prop :=
  (slots win).phase = .forPhase ∧
  ∃ L, (slots win).forLive = some L ∧ L.fSt.Φ' = ∅ ∧
    ForViewLiveInv D.G D.cfg.Δ D.α D.β (slots win).phiL.toFinset (χs win) L ∧
    WhileInv D.G D.cfg.Δ D.U D.χ_base D.α D.β
      ⟨χs win, (slots win).phiL.toFinset, (slots win).cL.toFinset, D.α, D.β⟩ ∧
    ¬ whileCond D.U D.cfg.Δ
      ⟨χs win, (slots win).phiL.toFinset, (slots win).cL.toFinset, D.α, D.β⟩ ∧
    numSets win + 4 * L.M.K ≤ parViewCap D.cfg.m D.cfg.Δ

/-- Plain combined assertion for all `r` copy slots and `r` views. -/
noncomputable def copySlotsViews (hdr : ℕ) (D : Lemma32RunData)
    (slots : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β)
    (χs : ℕ → Fin D.cfg.m → Option ℕ) (numSets : ℕ → ℕ) : Assn :=
  copySlots (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
    (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ slots (parCopies D.cfg.n) *
  bipViews (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
    D.G D.χ_base D.missL0 χs numSets (parCopies D.cfg.n)

instance instAffineCopySlotsViews {hdr : ℕ} {D : Lemma32RunData}
    {slots : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β}
    {χs : ℕ → Fin D.cfg.m → Option ℕ} {numSets : ℕ → ℕ} :
    Affine (copySlotsViews hdr D slots χs numSets) := by
  unfold copySlotsViews copySlots bipViews
  infer_instance

/-! ### 3. Whole-batch single-copy step specification parameterized by `SlotInv` -/

/-- Whole-batch data for one `fAdvanceCopy(bh, hdr, uArr, j, tick)` step inside the scheduler. -/
structure Lemma32BatchStepData (D : Lemma32RunData) where
  j : ℕ
  tick : ℕ
  slots : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β
  χs : ℕ → Fin D.cfg.m → Option ℕ
  numSets : ℕ → ℕ

/-- Batch-level specification of `lemma32AdvanceCopy` maintaining an abstract tracking wrapper
`SlotInv bh hdr slots χs numSets` over all `r` copies. -/
def lemma32AdvBatchSpec (w stepCred KSetup KStep : ℕ) (D : Lemma32RunData) (h_base : Heap)
    (SlotInv : ℕ → ℕ → (ℕ → CopySlotState D.G D.cfg.Δ D.α D.β) →
      (ℕ → Fin D.cfg.m → Option ℕ) → (ℕ → ℕ) → Assn) :
    Spec (Lemma32BatchStepData D) where
  pre B args := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ),
    ⌜args = [bh, hdr, uArr, B.j, B.tick] ∧
      Lemma32RunCtxValid w D hdr ∧
      B.j < parCopies D.cfg.n ∧ 1 ≤ B.tick ∧ B.tick < parMaxTick D.cfg.m D.cfg.Δ ∧
      (∀ k < B.j, CopySlotInv D.G D.U D.χ_base D.baseABL k (B.tick + 1) (B.slots k) (B.χs k) (B.numSets k)) ∧
      (∀ k, B.j ≤ k → k < parCopies D.cfg.n →
        CopySlotInv D.G D.U D.χ_base D.baseABL k B.tick (B.slots k) (B.χs k) (B.numSets k))⌝ *
    $ (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.slots (parCopies D.cfg.n)) *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
      D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    SlotInv bh hdr B.slots B.χs B.numSets
  post B args ret := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ)
      (S' : CopySlotState D.G D.cfg.Δ D.α D.β) (χ' : Fin D.cfg.m → Option ℕ) (ns' : ℕ),
    let slots' := Function.update B.slots B.j S'
    let χs' := Function.update B.χs B.j χ'
    let numSets' := Function.update B.numSets B.j ns'
    ⌜args = [bh, hdr, uArr, B.j, B.tick] ∧ (ret = 0 ∨ ret = 1) ∧
      (ret = 0 →
        (∀ k < B.j + 1, CopySlotInv D.G D.U D.χ_base D.baseABL k (B.tick + 1) (slots' k) (χs' k) (numSets' k)) ∧
        (∀ k, B.j + 1 ≤ k → k < parCopies D.cfg.n →
          CopySlotInv D.G D.U D.χ_base D.baseABL k B.tick (slots' k) (χs' k) (numSets' k))) ∧
      (ret = 1 →
        (∀ k < parCopies D.cfg.n, CopySlotCleanValid D.U (slots' k) (numSets' k)) ∧
        WinnerWitness D slots' χs' numSets' B.j)⌝ *
    $ (if ret = 1 then 0 else sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ slots' (parCopies D.cfg.n)) *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
      D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    (if ret = 1 then copySlotsViews hdr D slots' χs' numSets' else SlotInv bh hdr slots' χs' numSets')

/-- Helper: rejoin `copySlots` after updating index `j < r`. -/
theorem copySlots_update_eq (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) (S' : CopySlotState G Δ α β) {r j : ℕ} (hj : j < r) :
    copySlotsRange ctrlBase copyBase n m Δ slots 0 j *
    copySlotMem ctrlBase copyBase n m Δ j S' *
    copySlotsRange ctrlBase copyBase n m Δ slots (j + 1) (r - j - 1) =
    copySlots ctrlBase copyBase n m Δ (Function.update slots j S') r := by
  rw [copySlots_split ctrlBase copyBase n m Δ (Function.update slots j S') hj]
  rw [Function.update_self]
  rw [copySlotsRange_congr ctrlBase copyBase n m Δ
    (s₁ := Function.update slots j S') (s₂ := slots)
    (fun k _ hk2 => by rw [Function.update_of_ne (by omega)])]
  rw [copySlotsRange_congr ctrlBase copyBase n m Δ
    (s₁ := Function.update slots j S') (s₂ := slots)
    (fun k hk1 _ => by rw [Function.update_of_ne (by omega)])]

/-- Helper: rejoin `bipViews` after updating index `j < r`. -/
theorem bipViews_update_eq (baseV : ℕ) (cfg : BipBaseCfg) (cap : ℕ)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ_base : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (χs : ℕ → Fin cfg.m → Option ℕ) (numSets : ℕ → ℕ)
    (χ' : Fin cfg.m → Option ℕ) (ns' : ℕ) {r j : ℕ} (hj : j < r) :
    bipViewsRange baseV cfg cap G χ_base missL0 χs numSets 0 j *
    bipView (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap j)
      (BipViewCfg.sequential (bipViewAddr baseV cfg.n cfg.m cfg.Δ cap j) cfg.n cfg.m cfg.Δ cap)
      G χ_base χ' missL0 ns' *
    bipViewsRange baseV cfg cap G χ_base missL0 χs numSets (j + 1) (r - j - 1) =
    bipViews baseV cfg cap G χ_base missL0 (Function.update χs j χ') (Function.update numSets j ns') r := by
  rw [bipViews_split baseV cfg cap G χ_base missL0
    (Function.update χs j χ') (Function.update numSets j ns') hj]
  rw [Function.update_self, Function.update_self]
  rw [bipViewsRange_congr (χs := Function.update χs j χ') (χs' := χs)
    (ns := Function.update numSets j ns') (ns' := numSets)
    (fun k _ hk2 => by rw [Function.update_of_ne (by omega)])
    (fun k _ hk2 => by rw [Function.update_of_ne (by omega)])]
  rw [bipViewsRange_congr (χs := Function.update χs j χ') (χs' := χs)
    (ns := Function.update numSets j ns') (ns' := numSets)
    (fun k hk1 _ => by rw [Function.update_of_ne (by omega)])
    (fun k hk1 _ => by rw [Function.update_of_ne (by omega)])]

/-- Plain (untracked) batch step theorem: lifts `lemma32AdvanceCopy_pin_meets` onto the full
`copySlotsViews` array of `r` copies. -/
theorem lemma32AdvBatch_plain_meets {w : ℕ} {p : Program}
    {fAdv stepCred KSetup KStep : ℕ} {D : Lemma32RunData} {h_base : Heap}
    (hAdv : Meets w p fAdv ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 140)) :
    Meets w p fAdv ((lemma32AdvBatchSpec w stepCred KSetup KStep D h_base
      (fun _ hdr slots χs numSets => copySlotsViews hdr D slots χs numSets)).withCost fun _ _ => 140) := by
  obtain ⟨body, hp, htri⟩ := hAdv
  refine ⟨body, hp, fun B args => ?_⟩
  intro st ω h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hpre1⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h_main, h_c, c_main, c_c, hd_mc, rfl, rfl, hmain0, ⟨rfl, hcc⟩⟩ := hpre1
  rw [Heap.union_empty] at hd hin hok
  simp only [lemma32AdvBatchSpec, Assn.iSup_apply] at hmain0
  obtain ⟨bh, hdr, uArr, hmain'⟩ := hmain0
  obtain ⟨h_rest, h_sv, c_rest, c_sv, hd_rsv, rfl, rfl, hrest', hsv'⟩ := hmain'
  obtain ⟨h_l4, h_uArr, c_l4, c_uArr, hd_l4, rfl, rfl, hl4', huArr'⟩ := hrest'
  obtain ⟨h_l3, h_xs, c_l3, c_xs, hd_l3, rfl, rfl, hl3', hxs'⟩ := hl4'
  obtain ⟨h_l2, h_ab, c_l2, c_ab, hd_l2, rfl, rfl, hl2', hab'⟩ := hl3'
  obtain ⟨h_l1, h_hdr, c_l1, c_hdr, hd_l1, rfl, rfl, hl1', hhdr'⟩ := hl2'
  obtain ⟨h_p, h_b, c_p, c_b, hd_pb, rfl, rfl, hp', hb'⟩ := hl1'
  obtain ⟨⟨hargs, hRCtx, hj_lt, ht1, ht2, hInv_lt, hInv_ge⟩, hp_e, hpot_eq⟩ := Assn.pure_mul_apply.mp hp'
  subst hp_e
  rw [Heap.empty_union] at hd_l1 hd_l2 hd_l3 hd_l4 hd_rsv hd hin hok
  -- Split `copySlotsViews` at `B.j`
  unfold copySlotsViews at hsv'
  rw [copySlots_split _ _ _ _ _ B.slots hj_lt,
      bipViews_split _ _ _ _ _ _ B.χs B.numSets hj_lt] at hsv'
  obtain ⟨h_sl, h_vw, c_sl, c_vw, hd_slvw, rfl, rfl, hsl', hvw'⟩ := hsv'
  obtain ⟨h_sl0j, h_sl_hi, c_sl0j, c_sl_hi, hd_slhi, rfl, rfl, hsl0j', hsl_hi'⟩ := hsl'
  obtain ⟨h_sl_lo, h_sl_j, c_sl_lo, c_sl_j, hd_sllo, rfl, rfl, hsl_lo', hsl_j'⟩ := hsl0j'
  obtain ⟨h_vw0j, h_vw_hi, c_vw0j, c_vw_hi, hd_vwhi, rfl, rfl, hvw0j', hvw_hi'⟩ := hvw'
  obtain ⟨h_vw_lo, h_vw_j, c_vw_lo, c_vw_j, hd_vwlo, rfl, rfl, hvw_lo', hvw_j'⟩ := hvw0j'
  -- Build call data `CD` for copy `B.j`
  let CD : Lemma32CopyStepData :=
    ⟨D.cfg, D.G, D.χ_base, D.missL0, D.U, D.uList, D.mask, D.α, D.β, D.kBaseA, D.baseABL, D.xs,
     B.j, B.tick, B.slots B.j, B.χs B.j, B.numSets B.j⟩
  let h_l : Heap := (((h_b.union h_hdr).union h_ab).union h_xs).union h_uArr
  let h_call : Heap := (h_l.union h_sl_j).union h_vw_j
  let h_oth : Heap := (h_sl_lo.union h_sl_hi).union (h_vw_lo.union h_vw_hi)
  have hpot_ge := sumCopyPot_ge_at stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.slots hj_lt
  let remPot : ℕ :=
    sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.slots (parCopies D.cfg.n) -
    copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.j (B.slots B.j)
  have hd_l_sl : h_l.Disjoint ((h_sl_lo.union h_sl_j).union h_sl_hi) := (Heap.disjoint_union_right.mp hd_rsv).1
  have hd_l_vw : h_l.Disjoint ((h_vw_lo.union h_vw_j).union h_vw_hi) := (Heap.disjoint_union_right.mp hd_rsv).2
  have hd_main_hf : (h_l.union (((h_sl_lo.union h_sl_j).union h_sl_hi).union
      ((h_vw_lo.union h_vw_j).union h_vw_hi))).Disjoint hf := hd
  have hd_call_parts : h_l.Disjoint h_sl_j ∧ (h_l.union h_sl_j).Disjoint h_vw_j ∧
      h_call.Disjoint h_oth ∧ h_call.Disjoint hf ∧ h_oth.Disjoint hf := by
    simp only [h_call, h_oth, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_l_sl hd_l_vw hd_slvw hd_slhi hd_sllo hd_vwhi hd_vwlo hd_main_hf ⊢
    exact ⟨hd_l_sl.1.2,
      ⟨hd_l_vw.1.2, hd_slvw.1.2.1.2⟩,
      ⟨⟨⟨⟨hd_l_sl.1.1, hd_sllo.symm⟩, hd_slvw.1.2.1.1.symm⟩,
        ⟨⟨hd_l_sl.2, hd_slhi.2⟩, hd_slvw.1.2.2.symm⟩⟩,
       ⟨⟨⟨hd_l_vw.1.1, hd_slvw.1.1.1.2⟩, hd_vwlo.symm⟩,
        ⟨⟨hd_l_vw.2, hd_slvw.2.1.2⟩, hd_vwhi.2⟩⟩⟩,
      ⟨⟨hd_main_hf.1, hd_main_hf.2.1.1.2⟩, hd_main_hf.2.2.1.2⟩,
      ⟨⟨hd_main_hf.2.1.1.1, hd_main_hf.2.1.2⟩, ⟨hd_main_hf.2.2.1.1, hd_main_hf.2.2.2⟩⟩⟩
  have hd_call_fr : h_call.Disjoint (h_oth.union hf) :=
    Heap.disjoint_union_right.mpr ⟨hd_call_parts.2.2.1, hd_call_parts.2.2.2.1⟩
  have hin_call : (h_call.union (h_oth.union hf)).In st.mem := by
    have h1 := (Heap.in_union hd_main_hf).mp hin
    have h2 := (Heap.in_union hd_rsv).mp h1.1
    have h3 := (Heap.in_union hd_slvw).mp h2.2
    have h4 := (Heap.in_union hd_slhi).mp h3.1
    have h5 := (Heap.in_union hd_sllo).mp h4.1
    have h6 := (Heap.in_union hd_vwhi).mp h3.2
    have h7 := (Heap.in_union hd_vwlo).mp h6.1
    have hd_sl_lohi : h_sl_lo.Disjoint h_sl_hi := (Heap.disjoint_union_left.mp hd_slhi).1
    have hd_vw_lohi : h_vw_lo.Disjoint h_vw_hi := (Heap.disjoint_union_left.mp hd_vwhi).1
    have hd_oth_parts : (h_sl_lo.union h_sl_hi).Disjoint (h_vw_lo.union h_vw_hi) := by
      simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_slvw ⊢
      exact ⟨⟨hd_slvw.1.1.1.1, hd_slvw.1.1.2⟩, ⟨hd_slvw.2.1.1, hd_slvw.2.2⟩⟩
    exact (Heap.in_union hd_call_fr).mpr
      ⟨(Heap.in_union hd_call_parts.2.1).mpr ⟨(Heap.in_union hd_call_parts.1).mpr ⟨h2.1, h5.2⟩, h7.2⟩,
       (Heap.in_union hd_call_parts.2.2.2.2).mpr
        ⟨(Heap.in_union hd_oth_parts).mpr
          ⟨(Heap.in_union hd_sl_lohi).mpr ⟨h5.1, h4.2⟩, (Heap.in_union hd_vw_lohi).mpr ⟨h7.1, h6.2⟩⟩, h1.2⟩⟩
  have hok_main : (h_l.union (((h_sl_lo.union h_sl_j).union h_sl_hi).union
      ((h_vw_lo.union h_vw_j).union h_vw_hi))).AddrOk w := hok
  have hok_call : h_call.AddrOk w := by
    simp only [h_call, Heap.addrOk_union] at hok_main ⊢
    exact ⟨⟨hok_main.1, hok_main.2.1.1.2⟩, hok_main.2.2.1.2⟩
  have hok_oth : h_oth.AddrOk w := by
    simp only [h_oth, Heap.addrOk_union] at hok_main ⊢
    exact ⟨⟨hok_main.2.1.1.1, hok_main.2.1.2⟩, ⟨hok_main.2.2.1.1, hok_main.2.2.2⟩⟩
  have hInv_j := hInv_ge B.j le_rfl hj_lt
  have hpre_call : ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 140).pre
      CD args h_call
      ((copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.j (B.slots B.j) : ℤ) +
        c_b + c_hdr + c_ab + c_xs + c_uArr + c_sl_j + c_vw_j + 140) := by
    refine ⟨h_call, Heap.empty, _, 140, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl,
      ?_, ⟨rfl, rfl⟩⟩
    simp only [lemma32AdvanceCopyPinSpec, Assn.iSup_apply]
    refine ⟨bh, hdr, uArr, h_l.union h_sl_j, h_vw_j, _, c_vw_j, hd_call_parts.2.1, rfl, rfl, ?_, hvw_j'⟩
    refine ⟨h_l, h_sl_j, _, c_sl_j, hd_call_parts.1, rfl, rfl, ?_, hsl_j'⟩
    refine ⟨_, h_uArr, _, c_uArr, hd_l4, rfl, rfl, ?_, huArr'⟩
    refine ⟨_, h_xs, _, c_xs, hd_l3, rfl, rfl, ?_, hxs'⟩
    refine ⟨_, h_ab, _, c_ab, hd_l2, rfl, rfl, ?_, hab'⟩
    refine ⟨h_b, h_hdr, _, c_hdr, hd_l1, rfl, rfl, ?_, hhdr'⟩
    refine ⟨Heap.empty, h_b, _, c_b, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl, ?_, hb'⟩
    rw [Assn.pure_mul_apply]
    exact ⟨⟨hargs, hRCtx.toCopyCtx hj_lt ht1 ht2, hInv_j⟩, rfl, rfl⟩
  let c_call : ℤ :=
    (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.j (B.slots B.j) : ℤ) +
    c_b + c_hdr + c_ab + c_xs + c_uArr + c_sl_j + c_vw_j + 140
  obtain ⟨o, st', k, h_out, c_out, hrun, hq, hd_out, hin_out, hok_out, hcost_out⟩ :=
    htri CD args st ω h_call (h_oth.union hf) c_call
      (by dsimp only; rw [Assn.pure_mul_apply]; exact ⟨hρ, hpre_call⟩)
      hd_call_fr hin_call hok_call hw
  -- Unpack `hq`
  obtain ⟨h_m, h_gc, c_m, c_gc, hd_gc, rfl, rfl, hm', hgc'⟩ := hq
  simp only [lemma32AdvanceCopyPinSpec, Spec.withCost, Assn.iSup_apply] at hm'
  obtain ⟨bh', hdr', uArr', S', χ', ns', hm6⟩ := hm'
  obtain ⟨hm5, h_vw_j', cm5, c_vw_j', hd_m5, rfl, rfl, hm5', hvw_j''⟩ := hm6
  obtain ⟨hm4, h_sl_j', cm4, c_sl_j', hd_m4, rfl, rfl, hm4', hsl_j''⟩ := hm5'
  obtain ⟨hm3, h_uArr', cm3, c_uArr', hd_m3, rfl, rfl, hm3', huArr''⟩ := hm4'
  obtain ⟨hm2, h_xs', cm2, c_xs', hd_m2, rfl, rfl, hm2', hxs''⟩ := hm3'
  obtain ⟨hm1, h_ab', cm1, c_ab', hd_m1, rfl, rfl, hm1', hab''⟩ := hm2'
  obtain ⟨hm0, h_hdr', cm0, c_hdr', hd_m0, rfl, rfl, hm0', hhdr''⟩ := hm1'
  obtain ⟨h_p', h_b', c_p', c_b', hd_p'b', rfl, rfl, hp'', hb''⟩ := hm0'
  obtain ⟨⟨hargs', ho01, hret0, hret1⟩, hp'_e, hpot'_eq⟩ := Assn.pure_mul_apply.mp hp''
  rw [hargs] at hargs'
  injection hargs' with hbh_eq ha1
  injection ha1 with hhdr_eq ha2
  injection ha2 with huArr_eq _
  subst hbh_eq hhdr_eq huArr_eq hp'_e
  rw [Heap.empty_union] at hd_m0 hd_m1 hd_m2 hd_m3 hd_m4 hd_m5 hd_gc hd_out hin_out hok_out
  -- Reassemble `h_out` + `h_oth`!
  let h_l' : Heap := (((h_b'.union h_hdr').union h_ab').union h_xs').union h_uArr'
  let h_sl' : Heap := (h_sl_lo.union h_sl_j').union h_sl_hi
  let h_vw' : Heap := (h_vw_lo.union h_vw_j').union h_vw_hi
  let h_sv' : Heap := h_sl'.union h_vw'
  let h_all' : Heap := h_l'.union h_sv'
  have hd_m_oth : ((h_l'.union h_sl_j').union h_vw_j').Disjoint h_oth :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_out).1).1
  have hd_m_hf : ((h_l'.union h_sl_j').union h_vw_j').Disjoint hf :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_out).1).2
  have hd_gc_oth : h_gc.Disjoint h_oth :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_out).2).1
  have hd_gc_hf : h_gc.Disjoint hf :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_out).2).2
  have hd_l'_slj' : h_l'.Disjoint h_sl_j' := hd_m4
  have hd_l'_vwj' : h_l'.Disjoint h_vw_j' := (Heap.disjoint_union_left.mp hd_m5).1
  have hd_slj'_vwj' : h_sl_j'.Disjoint h_vw_j' := (Heap.disjoint_union_left.mp hd_m5).2
  have hd_l'_gc : h_l'.Disjoint h_gc := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_gc).1).1
  have hd_slj'_gc : h_sl_j'.Disjoint h_gc := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_gc).1).2
  have hd_vwj'_gc : h_vw_j'.Disjoint h_gc := (Heap.disjoint_union_left.mp hd_gc).2
  have hd_reasm :
      h_sl_lo.Disjoint h_sl_j' ∧ (h_sl_lo.union h_sl_j').Disjoint h_sl_hi ∧
      h_vw_lo.Disjoint h_vw_j' ∧ (h_vw_lo.union h_vw_j').Disjoint h_vw_hi ∧
      h_sl'.Disjoint h_vw' ∧ h_l'.Disjoint h_sv' ∧
      h_all'.Disjoint h_gc ∧ (h_all'.union h_gc).Disjoint hf := by
    simp only [h_sl', h_vw', h_sv', h_all', h_oth, Heap.disjoint_union_left, Heap.disjoint_union_right]
      at hd_m_oth hd_m_hf hd_gc_oth hd_gc_hf hd_slvw hd_slhi hd_vwhi hd_call_parts ⊢
    exact ⟨hd_m_oth.1.1.1.2.symm,
      ⟨hd_slhi.1, hd_m_oth.1.2.1.2⟩,
      hd_m_oth.2.1.2.symm,
      ⟨hd_vwhi.1, hd_m_oth.2.2.2⟩,
      ⟨⟨⟨⟨hd_slvw.1.1.1.1, hd_m_oth.2.1.1.2⟩, hd_slvw.1.1.2⟩,
        ⟨⟨hd_m_oth.1.1.2.symm, hd_slj'_vwj'⟩, hd_m_oth.1.2.2.symm⟩⟩,
       ⟨⟨hd_slvw.2.1.1, hd_m_oth.2.2.1.2⟩, hd_slvw.2.2⟩⟩,
      ⟨⟨⟨hd_m_oth.1.1.1.1, hd_l'_slj'⟩, hd_m_oth.1.2.1.1⟩,
       ⟨⟨hd_m_oth.2.1.1.1, hd_l'_vwj'⟩, hd_m_oth.2.2.1.1⟩⟩,
      ⟨hd_l'_gc,
       ⟨⟨⟨hd_gc_oth.1.1.symm, hd_slj'_gc⟩, hd_gc_oth.1.2.symm⟩,
        ⟨⟨hd_gc_oth.2.1.symm, hd_vwj'_gc⟩, hd_gc_oth.2.2.symm⟩⟩⟩,
      ⟨⟨hd_m_hf.1.1,
        ⟨⟨⟨hd_call_parts.2.2.2.2.1.1, hd_m_hf.1.2⟩, hd_call_parts.2.2.2.2.1.2⟩,
         ⟨⟨hd_call_parts.2.2.2.2.2.1, hd_m_hf.2⟩, hd_call_parts.2.2.2.2.2.2⟩⟩⟩,
       hd_gc_hf⟩⟩
  have hin_all' : ((h_all'.union h_gc).union hf).In st'.mem := by
    have h1 := (Heap.in_union hd_out).mp hin_out
    have h2 := (Heap.in_union hd_gc).mp h1.1
    have h3 := (Heap.in_union hd_m5).mp h2.1
    have h4 := (Heap.in_union hd_m4).mp h3.1
    have h5 := (Heap.in_union hd_call_parts.2.2.2.2).mp h1.2
    have hd_oth_parts : (h_sl_lo.union h_sl_hi).Disjoint (h_vw_lo.union h_vw_hi) := by
      simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_slvw ⊢
      exact ⟨⟨hd_slvw.1.1.1.1, hd_slvw.1.1.2⟩, ⟨hd_slvw.2.1.1, hd_slvw.2.2⟩⟩
    have h6 := (Heap.in_union hd_oth_parts).mp h5.1
    have h7 := (Heap.in_union (Heap.disjoint_union_left.mp hd_slhi).1).mp h6.1
    have h8 := (Heap.in_union (Heap.disjoint_union_left.mp hd_vwhi).1).mp h6.2
    exact (Heap.in_union hd_reasm.2.2.2.2.2.2.2).mpr
      ⟨(Heap.in_union hd_reasm.2.2.2.2.2.2.1).mpr
        ⟨(Heap.in_union hd_reasm.2.2.2.2.2.1).mpr
          ⟨h4.1, (Heap.in_union hd_reasm.2.2.2.2.1).mpr
            ⟨(Heap.in_union hd_reasm.2.1).mpr ⟨(Heap.in_union hd_reasm.1).mpr ⟨h7.1, h4.2⟩, h7.2⟩,
             (Heap.in_union hd_reasm.2.2.2.1).mpr ⟨(Heap.in_union hd_reasm.2.2.1).mpr ⟨h8.1, h3.2⟩, h8.2⟩⟩⟩,
         h2.2⟩, h5.2⟩
  have hok_out' : (((h_l'.union h_sl_j').union h_vw_j').union h_gc).AddrOk w := hok_out
  have hok_all' : (h_all'.union h_gc).AddrOk w := by
    simp only [h_all', h_sv', h_sl', h_vw', h_oth, Heap.addrOk_union] at hok_out' hok_oth ⊢
    exact ⟨⟨hok_out'.1.1.1, ⟨⟨hok_oth.1.1, hok_out'.1.1.2⟩, hok_oth.1.2⟩,
      ⟨⟨hok_oth.2.1, hok_out'.1.2⟩, hok_oth.2.2⟩⟩, hok_out'.2⟩
  -- Build `copySlotsViews` for updated arrays!
  let slots' := Function.update B.slots B.j S'
  let χs' := Function.update B.χs B.j χ'
  let numSets' := Function.update B.numSets B.j ns'
  have hsv'_ok : copySlotsViews hdr D slots' χs' numSets' h_sv'
      ((c_sl_lo + c_sl_j' + c_sl_hi) + (c_vw_lo + c_vw_j' + c_vw_hi)) := by
    unfold copySlotsViews
    refine ⟨h_sl', h_vw', c_sl_lo + c_sl_j' + c_sl_hi, c_vw_lo + c_vw_j' + c_vw_hi,
      hd_reasm.2.2.2.2.1, rfl, rfl, ?_, ?_⟩
    · rw [← copySlots_update_eq _ _ _ _ _ B.slots S' hj_lt]
      exact ⟨h_sl_lo.union h_sl_j', h_sl_hi, c_sl_lo + c_sl_j', c_sl_hi, hd_reasm.2.1, rfl, rfl,
        ⟨h_sl_lo, h_sl_j', c_sl_lo, c_sl_j', hd_reasm.1, rfl, rfl, hsl_lo', hsl_j''⟩, hsl_hi'⟩
    · rw [← bipViews_update_eq _ _ _ _ _ _ B.χs B.numSets χ' ns' hj_lt]
      exact ⟨h_vw_lo.union h_vw_j', h_vw_hi, c_vw_lo + c_vw_j', c_vw_hi, hd_reasm.2.2.2.1, rfl, rfl,
        ⟨h_vw_lo, h_vw_j', c_vw_lo, c_vw_j', hd_reasm.2.2.1, rfl, rfl, hvw_lo', hvw_j''⟩, hvw_hi'⟩
  -- Non-negative credit accounting
  have hpot_upd := sumCopyPot_update stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.slots S' hj_lt
  have hgc_nonneg : 0 ≤ c_gc := hgc'
  have hnd_oth : 0 ≤ (c_sl_lo + c_sl_hi) + (c_vw_lo + c_vw_hi) := by
    have h1 := noDebt_copySlotsRange (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ B.slots 0 B.j h_sl_lo c_sl_lo hsl_lo'
    have h2 := noDebt_copySlotsRange (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ B.slots (B.j + 1) (parCopies D.cfg.n - B.j - 1) h_sl_hi c_sl_hi hsl_hi'
    have h3 := noDebt_bipViewsRange (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base D.missL0 B.χs B.numSets 0 B.j h_vw_lo c_vw_lo hvw_lo'
    have h4 := noDebt_bipViewsRange (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base D.missL0 B.χs B.numSets (B.j + 1) (parCopies D.cfg.n - B.j - 1) h_vw_hi c_vw_hi hvw_hi'
    omega
  let extraPot : ℤ := if o.value = 1 then (remPot : ℤ) else 0
  let c_final_pot : ℤ := if o.value = 1 then 0
    else (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ slots' (parCopies D.cfg.n) : ℤ)
  have hcp'_eq : c_p' + (remPot : ℤ) = c_final_pot + extraPot := by
    dsimp only [c_final_pot, extraPot, remPot]
    dsimp only [CD] at hpot'_eq
    split_ifs with h1
    · rw [hpot'_eq, ite_eq_left h1]
    · rw [hpot'_eq, ite_eq_right h1]
      have hpu : (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ slots' (parCopies D.cfg.n) : ℤ) +
          (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.j (B.slots B.j) : ℤ) =
        (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.slots (parCopies D.cfg.n) : ℤ) +
          (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.j S' : ℤ) := by
        exact_mod_cast hpot_upd
      dsimp only [slots'] at hpu ⊢
      omega
  refine ⟨o, st', k, h_all'.union h_gc,
    (c_final_pot + c_b' + c_hdr' + c_ab' + c_xs' + c_uArr' +
      ((c_sl_lo + c_sl_j' + c_sl_hi) + (c_vw_lo + c_vw_j' + c_vw_hi))) + (c_gc + extraPot),
    hrun, ?_, hd_reasm.2.2.2.2.2.2.2, hin_all', hok_all', ?_⟩
  · refine ⟨h_all', h_gc, _, c_gc + extraPot, hd_reasm.2.2.2.2.2.2.1, rfl, rfl, ?_, by
      change 0 ≤ c_gc + extraPot; dsimp only [extraPot]; split_ifs <;> omega⟩
    simp only [lemma32AdvBatchSpec, Spec.withCost, Assn.iSup_apply]
    refine ⟨bh, hdr, uArr, S', χ', ns', ?_⟩
    refine ⟨h_l', h_sv', _, _, hd_reasm.2.2.2.2.2.1, rfl, rfl, ?_, by
      split_ifs <;> exact hsv'_ok⟩
    refine ⟨_, h_uArr', _, c_uArr', hd_m3, rfl, rfl, ?_, huArr''⟩
    refine ⟨_, h_xs', _, c_xs', hd_m2, rfl, rfl, ?_, hxs''⟩
    refine ⟨_, h_ab', _, c_ab', hd_m1, rfl, rfl, ?_, hab''⟩
    refine ⟨h_b', h_hdr', _, c_hdr', hd_m0, rfl, rfl, ?_, hhdr''⟩
    refine ⟨Heap.empty, h_b', c_final_pot, c_b', Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
      ?_, hb''⟩
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hargs, ho01, ?_, ?_⟩, rfl, rfl⟩
    · intro hr0
      have hInv' := hret0 hr0
      refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
      · by_cases hkj : k = B.j
        · subst hkj; simpa [slots', χs', numSets'] using hInv'
        · simpa [slots', χs', numSets', Function.update_of_ne hkj] using hInv_lt k (by omega)
      · simpa [slots', χs', numSets', Function.update_of_ne (by omega : k ≠ B.j)] using
          hInv_ge k (by omega) hk2
    · intro hr1
      obtain ⟨hInv1, hph1, _, L', hfl', hPhi0, hFLI', hWInv', hnot', hns'⟩ := hret1 hr1
      refine ⟨fun k hk => ?_, ?_⟩
      · by_cases hkj : k = B.j
        · subst hkj; simpa [slots', numSets'] using hInv1.toCleanValid
        · by_cases hlt : k < B.j
          · simpa [slots', numSets', Function.update_of_ne hkj] using (hInv_lt k hlt).toCleanValid
          · simpa [slots', numSets', Function.update_of_ne hkj] using (hInv_ge k (by omega) hk).toCleanValid
      · simp only [WinnerWitness, Function.update_self]
        exact ⟨hph1, L', hfl', hPhi0, hFLI', hWInv', hnot', hns'⟩
  · -- Cost inequality!
    have hpot_sum : (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.slots (parCopies D.cfg.n) : ℤ) =
        (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ B.j (B.slots B.j) : ℤ) + (remPot : ℤ) := by
      dsimp only [remPot]; omega
    dsimp only [c_call] at hcost_out
    dsimp only at hcc
    omega

/-! ### 4. Generic scheduler proof (`lemma32RunInterleaved_generic_meets`) -/

/-- Specification of `lemma32RunInterleaved` parameterized by `NoWinOk : Prop` (`True` for all
tapes, `False` when a good copy guarantees `win < r`). -/
def lemma32RunInterleavedSpec (w : ℕ) (D : Lemma32RunData) (h_base : Heap)
    (SlotInv : ℕ → ℕ → (ℕ → CopySlotState D.G D.cfg.Δ D.α D.β) →
      (ℕ → Fin D.cfg.m → Option ℕ) → (ℕ → ℕ) → Assn)
    (NoWinOk : Prop) : Spec Unit where
  pre _ args := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ),
    ⌜args = [bh, hdr, uArr] ∧ Lemma32RunCtxValid w D hdr⌝ *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
      D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    SlotInv bh hdr (fun j => CopySlotState.init D.G D.cfg.Δ D.α D.β j) (fun _ => D.χ_base) (fun _ => 0)
  post _ args win := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ)
      (slots : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β)
      (χs : ℕ → Fin D.cfg.m → Option ℕ) (numSets : ℕ → ℕ),
    ⌜args = [bh, hdr, uArr] ∧ win ≤ parCopies D.cfg.n ∧
      (win = parCopies D.cfg.n → NoWinOk) ∧
      (∀ k < parCopies D.cfg.n, CopySlotCleanValid D.U (slots k) (numSets k)) ∧
      (win < parCopies D.cfg.n → WinnerWitness D slots χs numSets win)⌝ *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
      D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotsViews hdr D slots χs numSets

/-- Exact cost bound of `lemma32RunInterleaved` (`O((m / Δ + 1) * (log n + 1)^2)`). -/
def lemma32RunCost (stepCred KSetup KStep n m Δ : ℕ) : ℕ :=
  (stepCred + 6 * KSetup + KStep + 4000) *
    (parCopies n * ((parBudget m Δ + 1) * (Nat.log 2 (max n 2) + 1))) + 300

/-- Helper: monotonicity on the last element of a list product of assertions. -/
private theorem list_prod_snoc_le {A B : Assn} (xs : List Assn) (h : A ≤ B) :
    (xs ++ [A]).prod ≤ (xs ++ [B]).prod := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih => simpa using Assn.mul_le_mul_of_le le_rfl ih

/-- Unified scheduler proof for both all-tapes (`NoWinOk := True`) and good-copy (`NoWinOk := False`). -/
theorem lemma32RunInterleaved_generic_meets {w : ℕ} {p : Program}
    {f fAdv stepCred KSetup KStep : ℕ} {D : Lemma32RunData} {h_base : Heap}
    {SlotInv : ℕ → ℕ → (ℕ → CopySlotState D.G D.cfg.Δ D.α D.β) →
      (ℕ → Fin D.cfg.m → Option ℕ) → (ℕ → ℕ) → Assn}
    {NoWinOk : Prop}
    (hp : p.procs[f]? = some (lemma32RunInterleaved fAdv))
    (hAff : ∀ bh hdr slots χs numSets, Affine (SlotInv bh hdr slots χs numSets))
    (hExit : ∀ bh hdr slots χs numSets,
      (∀ k < parCopies D.cfg.n,
        CopySlotInv D.G D.U D.χ_base D.baseABL k (parMaxTick D.cfg.m D.cfg.Δ) (slots k) (χs k) (numSets k)) →
      SlotInv bh hdr slots χs numSets ≤ ⌜NoWinOk⌝ * copySlotsViews hdr D slots χs numSets)
    (hAdv : Meets w p fAdv ((lemma32AdvBatchSpec w stepCred KSetup KStep D h_base SlotInv).withCost
      fun _ _ => 140)) :
    Meets w p f ((lemma32RunInterleavedSpec w D h_base SlotInv NoWinOk).withCost
      fun _ _ => lemma32RunCost stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ) := by
  sep_enter _ with hRCtx
  sep_words
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set maxTick := parMaxTick D.cfg.m D.cfg.Δ
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
      D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hr_ge : 6 ≤ r := parCopies_ge_six D.cfg.n
  have hB_pos : 1 ≤ B := parBudget_pos D.cfg.m D.cfg.Δ
  have hB_le : B ≤ 34 * D.cfg.m + 1 := parBudget_le D.cfg.m D.cfg.Δ hRCtx.Δ_ge
  have hwb := hRCtx.wb; unfold lemma32ParWordBound at hwb
  have hsq : D.cfg.m ≤ (D.cfg.n + D.cfg.m + 2) ^ 2 := by
    have : D.cfg.m ≤ (D.cfg.n + D.cfg.m + 2) * (D.cfg.n + D.cfg.m + 2) := by nlinarith
    simpa only [sq] using this
  have hmaxTick_eq : maxTick = 8 * B + 2 := rfl
  have hmaxTick_w : maxTick < 2 ^ w := by omega
  have hr_w : r < 2 ^ w := by
    have hscr := hRCtx.scr_end
    unfold lemma32ParScratchSize at hscr; dsimp only at hscr
    change hdr + (20 + D.cfg.m + r * parMaxDraws D.cfg.m D.cfg.Δ + 8 * r +
      r * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ +
      bipMultiViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) r) ≤ 2 ^ w at hscr
    omega
  have hinit_inv : ∀ k < r, CopySlotInv D.G D.U D.χ_base D.baseABL k 1
      (CopySlotState.init D.G D.cfg.Δ D.α D.β k) D.χ_base 0 :=
    fun k _ => CopySlotInv.init hRCtx.χ_part hRCtx.u_uncol hRCtx.u_card_pos hRCtx.baseAB hRCtx.αβ k
  have hinit_pot := sumCopyPot_init_le stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ r
    (G := D.G) (α := D.α) (β := D.β)
  have hcost_budget :
      sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ
        (fun j => CopySlotState.init D.G D.cfg.Δ D.α D.β j) r +
      (maxTick - 1) * (r * 220 + 60) + 240 ≤
      lemma32RunCost stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ := by
    unfold lemma32RunCost
    have hlg : 1 ≤ Nat.log 2 (max D.cfg.n 2) + 1 := by omega
    have h1 : r * 220 + 60 ≤ 230 * r := by omega
    have h2 : maxTick - 1 ≤ 8 * (B + 1) := by omega
    have h3 : (maxTick - 1) * (r * 220 + 60) ≤ (8 * (B + 1)) * (230 * r) :=
      Nat.mul_le_mul h2 h1
    have h4 : (8 * (B + 1)) * (230 * r) = 1840 * (r * (B + 1)) := by ring
    have h5 : r * (B + 1) ≤ r * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) :=
      Nat.mul_le_mul_left r (Nat.le_mul_of_pos_right _ hlg)
    have h6 : 1840 * (r * (B + 1)) ≤ 1840 * (r * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) :=
      Nat.mul_le_mul_left 1840 h5
    have h7 : r * ((stepCred + 6 * KSetup + KStep + 1600) * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) =
        (stepCred + 6 * KSetup + KStep + 1600) * (r * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) := by ring
    have h8 : (stepCred + 6 * KSetup + KStep + 1600) * (r * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) +
        1840 * (r * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) ≤
        (stepCred + 6 * KSetup + KStep + 4000) * (r * ((B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) := by
      have : stepCred + 6 * KSetup + KStep + 1600 + 1840 ≤ stepCred + 6 * KSetup + KStep + 4000 := by omega
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ this
    linarith
  -- Read `r`, `B`, compute `maxTick`, initialize `win := r`, `tick := 1`
  sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hr_1 hB_1
  have hr_eq : r_1 = r := hr_1; clear hr_1; subst hr_eq
  have hB_eq : B_1 = B := hB_1; clear hB_1; subst hB_eq
  sep_step
  have hmt_eq : maxTick_1 = maxTick := hmaxTick_1; clear hmaxTick_1; subst hmt_eq
  sep_step; sep_step
  have _ : Affine (SlotInv bh hdr (fun j => CopySlotState.init D.G D.cfg.Δ D.α D.β j)
      (fun _ => D.χ_base) (fun _ => 0)) := hAff bh hdr _ _ _
  -- Outer loop over `tick = 1 .. maxTick - 1`
  let OuterState := ℕ × ℕ × ℕ × ℕ ×
    (ℕ → CopySlotState D.G D.cfg.Δ D.α D.β) × (ℕ → Fin D.cfg.m → Option ℕ) × (ℕ → ℕ)
  sep_while
    (fun q : OuterState =>
      let tick := q.1
      let win := q.2.1
      let jv := q.2.2.1
      let donev := q.2.2.2.1
      let slots := q.2.2.2.2.1
      let χs := q.2.2.2.2.2.1
      let numSets := q.2.2.2.2.2.2
      (⟨[bh, hdr, uArr, r, B, maxTick, win, tick, jv, donev],
        1 ≤ tick ∧ tick ≤ maxTick ∧ win ≤ r ∧
        (win = r → ∀ k < r, CopySlotInv D.G D.U D.χ_base D.baseABL k tick (slots k) (χs k) (numSets k)) ∧
        (win < r →
          (∀ k < r, CopySlotCleanValid D.U (slots k) (numSets k)) ∧
          WinnerWitness D slots χs numSets win),
        if win = r then
          (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ slots r : ℤ) +
            ((maxTick - tick) * (r * 220 + 60) : ℕ) + 160
        else 30,
        [pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base,
         Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
           D.α D.β D.kBaseA D.baseABL.length),
         Assn.list (parBaseAB hdr) D.baseABL,
         Assn.list (parTapeBase hdr D.cfg.m) D.xs,
         Assn.list uArr (edgeNatList D.uList),
         if win = r then SlotInv bh hdr slots χs numSets else copySlotsViews hdr D slots χs numSets]⟩ : SInv))
    (fun q => maxTick - q.1)
    from (1, r, 0, 0, (fun j => CopySlotState.init D.G D.cfg.Δ D.α D.β j), (fun _ => D.χ_base), (fun _ => 0))
    with ⟨tick, win, jv, donev, slots, χs, numSets⟩
  · -- Outer loop body (`tick < maxTick`)
    have _ : Affine (SlotInv bh hdr slots χs numSets) := hAff bh hdr slots χs numSets
    sep_step
    · -- `win == r`: run inner loop over `j = 0 .. r - 1`
      subst hcond_1
      simp only [↓reduceIte]
      have hInv_tick := hinv_3 rfl
      sep_step
      let InnerState := ℕ × ℕ × ℕ ×
        (ℕ → CopySlotState D.G D.cfg.Δ D.α D.β) × (ℕ → Fin D.cfg.m → Option ℕ) × (ℕ → ℕ)
      sep_while
        (fun q : InnerState =>
          let j := q.1
          let winI := q.2.1
          let doneI := q.2.2.1
          let slI := q.2.2.2.1
          let χsI := q.2.2.2.2.1
          let nsI := q.2.2.2.2.2
          (⟨[bh, hdr, uArr, r, B, maxTick, winI, tick, j, doneI],
            j ≤ r ∧ winI ≤ r ∧
            (winI = r →
              (∀ k < j, CopySlotInv D.G D.U D.χ_base D.baseABL k (tick + 1) (slI k) (χsI k) (nsI k)) ∧
              (∀ k, j ≤ k → k < r → CopySlotInv D.G D.U D.χ_base D.baseABL k tick (slI k) (χsI k) (nsI k))) ∧
            (winI < r →
              (∀ k < r, CopySlotCleanValid D.U (slI k) (nsI k)) ∧
              WinnerWitness D slI χsI nsI winI),
            if winI = r then
              (sumCopyPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ slI r : ℤ) +
                ((r - j) * 220 : ℕ) + ((maxTick - (tick + 1)) * (r * 220 + 60) : ℕ) + 180
            else ((r - j) * 80 : ℕ) + 60,
            [pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base,
             Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask
               D.α D.β D.kBaseA D.baseABL.length),
             Assn.list (parBaseAB hdr) D.baseABL,
             Assn.list (parTapeBase hdr D.cfg.m) D.xs,
             Assn.list uArr (edgeNatList D.uList),
             if winI = r then SlotInv bh hdr slI χsI nsI else copySlotsViews hdr D slI χsI nsI]⟩ : SInv))
        (fun q => r - q.1)
        from (0, r, donev, slots, χs, numSets)
        with ⟨j, winI, doneI, slI, χsI, nsI⟩
      · -- Inner loop body (`j < r`)
        have _ : Affine (SlotInv bh hdr slI χsI nsI) := hAff bh hdr slI χsI nsI
        sep_step
        · -- `winI == r`: advance copy `j` at tick `tick`!
          subst hcond_2
          simp only [↓reduceIte]
          obtain ⟨hI_lt, hI_ge⟩ := (by assumption : r = r → _ ∧ _) rfl
          set BS : Lemma32BatchStepData D := ⟨j, tick, slI, χsI, nsI⟩
          sep_step from BS with hret01 hret0 hret1
          have _ : Affine (SlotInv bh hdr (Function.update slI j S') (Function.update χsI j χ') (Function.update nsI j ns')) :=
            hAff bh hdr _ _ _
          sep_step
          · -- `done == 1`: copy `j` won!
            have hdone1 : done = 1 := by assumption
            subst hdone1
            simp only [↓reduceIte]
            obtain ⟨hClean', hWin'⟩ := hret1 rfl
            sep_step; sep_step
            refine le_trans ?_ (Assn.mul_le_mul_of_le
              (le_iSup _ (j + 1, j, 1,
                Function.update slI j S', Function.update χsI j χ', Function.update nsI j ns')) le_rfl)
            simp only [show j ≠ r by omega, ↓reduceIte]
            sep_entail
            · have hstep_j : (r - j) * 220 = 220 + (r - (j + 1)) * 220 := by
                rw [show r - j = 1 + (r - (j + 1)) by omega, Nat.add_mul, Nat.one_mul]
              have h80 : (r - (j + 1)) * 80 ≤ (r - (j + 1)) * 220 := Nat.mul_le_mul_left _ (by omega)
              rw [hstep_j]
              dsimp only [BS, r]
              push_cast at h80 ⊢
              have hnn : (0 : ℤ) ≤ ((maxTick - (tick + 1) : ℕ) : ℤ) * ((parCopies D.cfg.n : ℤ) * 220 + 60) := by
                positivity
              omega
            · exact fun h => h.elim
            · exact fun _ => ⟨hClean', hWin'⟩
          · -- `done == 0`: continue searching
            have hd0 : done = 0 := by omega
            subst hd0
            simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
            obtain ⟨hI_lt', hI_ge'⟩ := hret0 rfl
            sep_step; sep_step
            refine le_trans ?_ (Assn.mul_le_mul_of_le
              (le_iSup _ (j + 1, r, 0,
                Function.update slI j S', Function.update χsI j χ', Function.update nsI j ns')) le_rfl)
            simp only [↓reduceIte]
            sep_entail
            · have hstep_j : (r - j) * 220 = 220 + (r - (j + 1)) * 220 := by
                rw [show r - j = 1 + (r - (j + 1)) by omega, Nat.add_mul, Nat.one_mul]
              rw [hstep_j]
              dsimp only [BS, r]
              push_cast
              omega
            · exact fun _ => ⟨hI_lt', hI_ge'⟩
        · -- `winI ≠ r`: already won, skip copy `j`
          simp only [hcond_2, ↓reduceIte]
          sep_step
          refine le_trans ?_ (Assn.mul_le_mul_of_le
            (le_iSup _ (j + 1, winI, doneI, slI, χsI, nsI)) le_rfl)
          simp only [hcond_2, ↓reduceIte]
          sep_entail
          exact fun h => h.elim
      · -- Inner loop exit (`j = r`)
        have hj_eq : j = r := by omega
        subst hj_eq
        have _ : Affine (SlotInv bh hdr slI χsI nsI) := hAff bh hdr slI χsI nsI
        sep_step
      · -- Inner loop entry check
        simp only [↓reduceIte]
        sep_entail
      · exact fun _ => ⟨fun k hk => by omega, fun k _ hk => hInv_tick k hk⟩
    · -- `win ≠ r`: already won, return `win` immediately!
      simp only [hcond_1, ↓reduceIte]
      obtain ⟨hClean, hWin⟩ := hinv_4 (by omega)
      sep_run
  · -- Outer loop exit (`tick = maxTick`)
    have ht_eq : tick = maxTick := by omega
    subst ht_eq
    have _ : Affine (SlotInv bh hdr slots χs numSets) := hAff bh hdr slots χs numSets
    by_cases hwr : win = r
    · subst hwr
      simp only [↓reduceIte]
      have hInv_end := hinv_3 rfl
      sep_step
      refine le_trans (Assn.mul_le_mul_of_le le_rfl
        (list_prod_snoc_le [_, _, _, _, _] (hExit bh hdr slots χs numSets hInv_end))) ?_
      sep_entail
      exact fun k hk => (hInv_end k hk).toCleanValid
    · simp only [hwr, ↓reduceIte]
      obtain ⟨hClean, hWin⟩ := hinv_4 (by omega)
      sep_run
  · -- Outer loop entry check
    simp only [↓reduceIte]
    sep_entail

/-! ### 5. All-tapes instantiation (`lemma32RunInterleaved_meets`) -/

/-- All-tapes deterministic specification of `lemma32RunInterleaved` (returns `win ≤ r`). -/
def lemma32RunInterleavedAllSpec (w : ℕ) (D : Lemma32RunData) (h_base : Heap) :
    Spec Unit :=
  lemma32RunInterleavedSpec w D h_base
    (fun _ hdr slots χs numSets => copySlotsViews hdr D slots χs numSets) True

theorem lemma32RunInterleaved_all_meets {w : ℕ} {p : Program}
    {f fAdv stepCred KSetup KStep : ℕ} {D : Lemma32RunData} {h_base : Heap}
    (hp : p.procs[f]? = some (lemma32RunInterleaved fAdv))
    (hAdv : Meets w p fAdv ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep h_base).withCost
      fun _ _ => 140)) :
    Meets w p f ((lemma32RunInterleavedAllSpec w D h_base).withCost
      fun _ _ => lemma32RunCost stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ) :=
  lemma32RunInterleaved_generic_meets hp
    (fun _ _ _ _ _ => inferInstance)
    (fun _ _ _ _ _ _ => by rw [Assn.pure_true, one_mul])
    (lemma32AdvBatch_plain_meets hAdv)

/-! ### 6. Good-copy instantiation (`lemma32RunInterleaved_good_meets`, proving `win < r`) -/

/-- Domain coverage of `copySlotsRange` for any copy `k` in `[lo, lo + len)`. -/
private theorem copySlotsRange_dom_at {ctrlBase copyBase n m Δ α β : ℕ}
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

/-- Domain coverage of `bipViewsRange` for any copy `k` in `[lo, lo + len)`. -/
private theorem bipViewsRange_dom_at {baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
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

/-- Bundled procedure witnesses for `lemma32AdvanceCopy` needed to track `CopyTracksIso`. -/
structure AdvTrackProcs (w : ℕ) (p : Program) (stepCred KSetup KStep : ℕ) (h_base : Heap) where
  fDrawEdge : ℕ
  fWhileFinish : ℕ
  fStepWhile : ℕ
  fStepForSetup : ℕ
  fStepFor : ℕ
  fAdv : ℕ
  hDE : Meets w p fDrawEdge ((lemma32DrawEdgeSpec w).withCost fun D _ =>
    45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
      D.lenU, 0, D.xs, D.tmpDraw⟩ + 130)
  hpWF : p.procs[fWhileFinish]? = some lemma32WhileFinish
  hFS : Meets w p fStepForSetup
    ((lemma32StepForSetupPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 0)
  hSF : Meets w p fStepFor
    ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0)
  hpAdv : p.procs[fAdv]? = some (lemma32AdvanceCopy fStepWhile fStepForSetup fStepFor)
  hAdv : Meets w p fAdv
    ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 140)

/-- Tracking wrapper over `copySlotsViews`: asserts `CopyTracksIso` for good copy `jWin` on the
canonical memory `fun a => (C.h_base.union h a).getD 0`. -/
def trackedSlotsViews {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {b : ℕ} {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ}
    (hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hlt : ∀ x ∈ xs, x < 2 ^ b) (jWin : Fin (parCopies C.cfg.n))
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (htI : parBudget C.cfg.m C.cfg.Δ + 1 ≤
      (acceptedIndices uList.length (tapeSlice xs hxs hlt jWin)).card)
    (hdr : ℕ)
    (slots : ℕ → CopySlotState C.G C.cfg.Δ C.α C.β)
    (χs : ℕ → Fin C.cfg.m → Option ℕ) (numSets : ℕ → ℕ) : Assn :=
  fun h c =>
    copySlotsViews hdr
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
      slots χs numSets h c ∧
    CopyTracksIso C hxs hlt jWin seqIdx htI (fun a => (C.h_base.union h a).getD 0) (slots jWin.1)

/-- On every address in `copyRO` for copy `jWin`, the canonical heap memory
`(C.h_base.union h_sv a).getD 0` equals any full memory `mem` containing `C.h_base` and `h_sv`. -/
private theorem copySlotsViews_mem_eq_copyRO {w : ℕ} {p : Program} {stepCred : ℕ}
    (C : IsoCopyCtx w p stepCred)
    {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ} {hdrFix : ℕ}
    {jWin : Fin (parCopies C.cfg.n)} {tick : ℕ}
    {slots : ℕ → CopySlotState C.G C.cfg.Δ C.α C.β}
    {χs : ℕ → Fin C.cfg.m → Option ℕ} {numSets : ℕ → ℕ}
    {h_sv : Heap} {c_sv : ℤ} {mem : ℕ → ℕ}
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ jWin.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) jWin.1)
    (hsv : copySlotsViews hdrFix
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
      slots χs numSets h_sv c_sv)
    (hInv : CopySlotInv C.G C.U C.χ_base baseABL jWin.1 tick (slots jWin.1) (χs jWin.1) (numSets jWin.1))
    (hin_b : C.h_base.In mem) (hin_sv : h_sv.In mem) :
    ∀ a, copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a →
      (C.h_base.union h_sv a).getD 0 = mem a := by
  obtain ⟨h_sl, h_vw, _, _, _, rfl, _, hsl', hvw'⟩ := hsv
  intro a ha
  rcases ha with hb | (hc | hv)
  · cases hba : C.h_base a with
    | none => exact absurd hba hb
    | some v => simp [Heap.union, Option.or, hba, hin_b a v hba]
  · have hsl_ne : h_sl a ≠ none :=
      copySlotsRange_dom_at hsl' (Nat.zero_le _) (by simp [jWin.2]) hInv (hcb_eq ▸ hc)
    have hsv_ne : (h_sl.union h_vw) a ≠ none := (union_ne_none_iff a).mpr (Or.inl hsl_ne)
    cases hba : C.h_base a with
    | some v => simp [Heap.union, Option.or, hba, hin_b a v hba]
    | none =>
      cases hsva : (h_sl.union h_vw) a with
      | none => exact absurd hsva hsv_ne
      | some v =>
        show (C.h_base.union (h_sl.union h_vw) a).getD 0 = mem a
        rw [Heap.union, hba, hsva]
        simp [Option.or, hin_sv a v hsva]
  · have hvw_ne : h_vw a ≠ none :=
      bipViewsRange_dom_at hvw' (Nat.zero_le _) (by simp [jWin.2]) (hvh_eq ▸ hv)
    have hsv_ne : (h_sl.union h_vw) a ≠ none := (union_ne_none_iff a).mpr (Or.inr hvw_ne)
    cases hba : C.h_base a with
    | some v => simp [Heap.union, Option.or, hba, hin_b a v hba]
    | none =>
      cases hsva : (h_sl.union h_vw) a with
      | none => exact absurd hsva hsv_ne
      | some v =>
        show (C.h_base.union (h_sl.union h_vw) a).getD 0 = mem a
        rw [Heap.union, hba, hsva]
        simp [Option.or, hin_sv a v hsva]

/-- Helper for `lemma32AdvBatch_tracked_meets`: when advancing copy `B.j ≠ jWin.1`, copy `jWin`'s
`copyRO` footprint is preserved unchanged across `lemma32AdvanceCopy`. -/
private theorem tracked_step_ne {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {stepCred KSetup KStep : ℕ} (C : IsoCopyCtx w p stepCred)
    (AP : AdvTrackProcs w p stepCred KSetup KStep C.h_base)
    {b : ℕ} {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ} {hdrFix uArr : ℕ}
    {jWin : Fin (parCopies C.cfg.n)}
    {hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1))}
    {hlt : ∀ x ∈ xs, x < 2 ^ b}
    {seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length}
    {htI : parBudget C.cfg.m C.cfg.Δ + 1 ≤
      (acceptedIndices uList.length (tapeSlice xs hxs hlt jWin)).card}
    {B : Lemma32BatchStepData ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩}
    {h_hdr h_ab h_xs h_uArr h_sv hf : Heap}
    {c_hdr c_ab c_xs c_uArr c_sv : ℤ}
    {st st' : State} {o : Outcome} {k : ℕ}
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ jWin.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) jWin.1)
    (hne : B.j ≠ jWin.1)
    (hRCtx : Lemma32RunCtxValid w
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩ hdrFix)
    (hj_lt : B.j < parCopies C.cfg.n) (ht1 : 1 ≤ B.tick) (ht2 : B.tick < parMaxTick C.cfg.m C.cfg.Δ)
    (hInv_lt : ∀ k < B.j, CopySlotInv C.G C.U C.χ_base baseABL k (B.tick + 1) (B.slots k) (B.χs k) (B.numSets k))
    (hInv_ge : ∀ k, B.j ≤ k → k < parCopies C.cfg.n →
      CopySlotInv C.G C.U C.χ_base baseABL k B.tick (B.slots k) (B.χs k) (B.numSets k))
    (hhdr' : Assn.list hdrFix (parBatchHdr hdrFix C.cfg.n C.cfg.m C.cfg.Δ uList.length mask
      C.α C.β kBaseA baseABL.length) h_hdr c_hdr)
    (hab' : Assn.list (parBaseAB hdrFix) baseABL h_ab c_ab)
    (hxs' : Assn.list (parTapeBase hdrFix C.cfg.m) xs h_xs c_xs)
    (huArr' : Assn.list uArr (edgeNatList uList) h_uArr c_uArr)
    (hsv' : copySlotsViews hdrFix
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
      B.slots B.χs B.numSets h_sv c_sv)
    (hd_l1 : C.h_base.Disjoint h_hdr)
    (hd_l2 : (C.h_base.union h_hdr).Disjoint h_ab)
    (hd_l3 : ((C.h_base.union h_hdr).union h_ab).Disjoint h_xs)
    (hd_l4 : (((C.h_base.union h_hdr).union h_ab).union h_xs).Disjoint h_uArr)
    (hd_rsv : ((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).Disjoint h_sv)
    (hd : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv).Disjoint hf)
    (hin : ((((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv).union hf).In st.mem)
    (hok : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv).AddrOk w)
    (hw : WordsOk w st)
    (hρ : st.regs = argRegs [C.bh, hdrFix, uArr, B.j, B.tick])
    (hrun : Runs w p ω (lemma32AdvanceCopy AP.fStepWhile AP.fStepForSetup AP.fStepFor) st o st' k)
    (hin_b' : C.h_base.In st'.mem)
    (htr_st : CopyTracksIso C hxs hlt jWin seqIdx htI st.mem (B.slots jWin.1)) :
    CopyTracksIso C hxs hlt jWin seqIdx htI st'.mem (B.slots jWin.1) := by
  unfold copySlotsViews at hsv'
  rw [copySlots_split _ _ _ _ _ B.slots hj_lt,
      bipViews_split _ _ _ _ _ _ B.χs B.numSets hj_lt] at hsv'
  obtain ⟨h_sl, h_vw, c_sl, c_vw, hd_slvw, rfl, rfl, hsl', hvw'⟩ := hsv'
  obtain ⟨h_sl0j, h_sl_hi, c_sl0j, c_sl_hi, hd_slhi, rfl, rfl, hsl0j', hsl_hi'⟩ := hsl'
  obtain ⟨h_sl_lo, h_sl_j, c_sl_lo, c_sl_j, hd_sllo, rfl, rfl, hsl_lo', hsl_j'⟩ := hsl0j'
  obtain ⟨h_vw0j, h_vw_hi, c_vw0j, c_vw_hi, hd_vwhi, rfl, rfl, hvw0j', hvw_hi'⟩ := hvw'
  obtain ⟨h_vw_lo, h_vw_j, c_vw_lo, c_vw_j, hd_vwlo, rfl, rfl, hvw_lo', hvw_j'⟩ := hvw0j'
  let h_l : Heap := (((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr
  let h_call : Heap := (h_l.union h_sl_j).union h_vw_j
  let h_oth : Heap := (h_sl_lo.union h_sl_hi).union (h_vw_lo.union h_vw_hi)
  have hd_l_sl : h_l.Disjoint ((h_sl_lo.union h_sl_j).union h_sl_hi) := (Heap.disjoint_union_right.mp hd_rsv).1
  have hd_l_vw : h_l.Disjoint ((h_vw_lo.union h_vw_j).union h_vw_hi) := (Heap.disjoint_union_right.mp hd_rsv).2
  have hd_main_hf : (h_l.union (((h_sl_lo.union h_sl_j).union h_sl_hi).union
      ((h_vw_lo.union h_vw_j).union h_vw_hi))).Disjoint hf := hd
  have hd_call_parts : h_l.Disjoint h_sl_j ∧ (h_l.union h_sl_j).Disjoint h_vw_j ∧
      h_call.Disjoint h_oth ∧ h_call.Disjoint hf ∧ h_oth.Disjoint hf := by
    simp only [h_call, h_oth, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_l_sl hd_l_vw hd_slvw hd_slhi hd_sllo hd_vwhi hd_vwlo hd_main_hf ⊢
    exact ⟨hd_l_sl.1.2,
      ⟨hd_l_vw.1.2, hd_slvw.1.2.1.2⟩,
      ⟨⟨⟨⟨hd_l_sl.1.1, hd_sllo.symm⟩, hd_slvw.1.2.1.1.symm⟩,
        ⟨⟨hd_l_sl.2, hd_slhi.2⟩, hd_slvw.1.2.2.symm⟩⟩,
       ⟨⟨⟨hd_l_vw.1.1, hd_slvw.1.1.1.2⟩, hd_vwlo.symm⟩,
        ⟨⟨hd_l_vw.2, hd_slvw.2.1.2⟩, hd_vwhi.2⟩⟩⟩,
      ⟨⟨hd_main_hf.1, hd_main_hf.2.1.1.2⟩, hd_main_hf.2.2.1.2⟩,
      ⟨⟨hd_main_hf.2.1.1.1, hd_main_hf.2.1.2⟩, ⟨hd_main_hf.2.2.1.1, hd_main_hf.2.2.2⟩⟩⟩
  have hd_call_fr : h_call.Disjoint (h_oth.union hf) :=
    Heap.disjoint_union_right.mpr ⟨hd_call_parts.2.2.1, hd_call_parts.2.2.2.1⟩
  have hin_call : (h_call.union (h_oth.union hf)).In st.mem := by
    have h1 := (Heap.in_union hd_main_hf).mp hin
    have h2 := (Heap.in_union hd_rsv).mp h1.1
    have h3 := (Heap.in_union hd_slvw).mp h2.2
    have h4 := (Heap.in_union hd_slhi).mp h3.1
    have h5 := (Heap.in_union hd_sllo).mp h4.1
    have h6 := (Heap.in_union hd_vwhi).mp h3.2
    have h7 := (Heap.in_union hd_vwlo).mp h6.1
    have hd_sl_lohi : h_sl_lo.Disjoint h_sl_hi := (Heap.disjoint_union_left.mp hd_slhi).1
    have hd_vw_lohi : h_vw_lo.Disjoint h_vw_hi := (Heap.disjoint_union_left.mp hd_vwhi).1
    have hd_oth_parts : (h_sl_lo.union h_sl_hi).Disjoint (h_vw_lo.union h_vw_hi) := by
      simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_slvw ⊢
      exact ⟨⟨hd_slvw.1.1.1.1, hd_slvw.1.1.2⟩, ⟨hd_slvw.2.1.1, hd_slvw.2.2⟩⟩
    exact (Heap.in_union hd_call_fr).mpr
      ⟨(Heap.in_union hd_call_parts.2.1).mpr ⟨(Heap.in_union hd_call_parts.1).mpr ⟨h2.1, h5.2⟩, h7.2⟩,
       (Heap.in_union hd_call_parts.2.2.2.2).mpr
        ⟨(Heap.in_union hd_oth_parts).mpr
          ⟨(Heap.in_union hd_sl_lohi).mpr ⟨h5.1, h4.2⟩, (Heap.in_union hd_vw_lohi).mpr ⟨h7.1, h6.2⟩⟩, h1.2⟩⟩
  have hok_main : (h_l.union (((h_sl_lo.union h_sl_j).union h_sl_hi).union
      ((h_vw_lo.union h_vw_j).union h_vw_hi))).AddrOk w := hok
  have hok_call : h_call.AddrOk w := by
    simp only [h_call, Heap.addrOk_union] at hok_main ⊢
    exact ⟨⟨hok_main.1, hok_main.2.1.1.2⟩, hok_main.2.2.1.2⟩
  let CD : Lemma32CopyStepData :=
    ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs,
     B.j, B.tick, B.slots B.j, B.χs B.j, B.numSets B.j⟩
  have hpre_call : ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep C.h_base).withCost fun _ _ => 140).pre
      CD [C.bh, hdrFix, uArr, B.j, B.tick] h_call
      ((copySlotPot stepCred KSetup KStep C.cfg.n C.cfg.m C.cfg.Δ B.j (B.slots B.j) : ℤ) +
        0 + c_hdr + c_ab + c_xs + c_uArr + c_sl_j + c_vw_j + 140) := by
    refine ⟨h_call, Heap.empty, _, 140, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl,
      ?_, ⟨rfl, rfl⟩⟩
    simp only [lemma32AdvanceCopyPinSpec, Assn.iSup_apply]
    refine ⟨C.bh, hdrFix, uArr, h_l.union h_sl_j, h_vw_j, _, c_vw_j, hd_call_parts.2.1, rfl, rfl, ?_, hvw_j'⟩
    refine ⟨h_l, h_sl_j, _, c_sl_j, hd_call_parts.1, rfl, rfl, ?_, hsl_j'⟩
    refine ⟨_, h_uArr, _, c_uArr, hd_l4, rfl, rfl, ?_, huArr'⟩
    refine ⟨_, h_xs, _, c_xs, hd_l3, rfl, rfl, ?_, hxs'⟩
    refine ⟨_, h_ab, _, c_ab, hd_l2, rfl, rfl, ?_, hab'⟩
    refine ⟨C.h_base, h_hdr, _, c_hdr, hd_l1, rfl, rfl, ?_, hhdr'⟩
    refine ⟨Heap.empty, C.h_base, _, 0, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
      ?_, rfl, C.h_base_ok⟩
    rw [Assn.pure_mul_apply]
    exact ⟨⟨rfl, hRCtx.toCopyCtx hj_lt ht1 ht2, hInv_ge B.j le_rfl hj_lt⟩, rfl, rfl⟩
  have hst_eq : st = startState [C.bh, hdrFix, uArr, B.j, B.tick] st.mem st.pos := by
    cases st; simp only [startState] at hρ ⊢; exact congrArg (fun r => State.mk _ r _) hρ
  obtain ⟨_, _, _, hd_out2, hin_out2, _, _, _⟩ :=
    Meets.run_step AP.hAdv AP.hpAdv hpre_call hd_call_fr hin_call hok_call (hst_eq ▸ hw) (hst_eq ▸ hrun)
  have hin_oth' : h_oth.In st'.mem :=
    ((Heap.in_union hd_call_parts.2.2.2.2).mp ((Heap.in_union hd_out2).mp hin_out2).2).1
  have hin_oth : h_oth.In st.mem :=
    ((Heap.in_union hd_call_parts.2.2.2.2).mp ((Heap.in_union hd_call_fr).mp hin_call).2).1
  have hin_b : C.h_base.In st.mem := by
    have h1 := ((Heap.in_union hd).mp hin).1
    have h2 := ((Heap.in_union hd_rsv).mp h1).1
    have h3 := ((Heap.in_union hd_l4).mp h2).1
    have h4 := ((Heap.in_union hd_l3).mp h3).1
    have h5 := ((Heap.in_union hd_l2).mp h4).1
    exact ((Heap.in_union hd_l1).mp h5).1
  refine CopyTracksIso.of_mem_agree htr_st fun a ha => ?_
  rcases ha with hb | (hc | hv)
  · cases hba : C.h_base a with
    | none => exact absurd hba hb
    | some v => rw [hin_b' a v hba, hin_b a v hba]
  · have hne_oth : h_oth a ≠ none := by
      dsimp only [h_oth]
      rw [union_ne_none_iff]; left; rw [union_ne_none_iff]
      by_cases hlt_j : jWin.1 < B.j
      · left
        exact copySlotsRange_dom_at hsl_lo' (Nat.zero_le _) (by omega)
          (hInv_lt jWin.1 hlt_j) (hcb_eq ▸ hc)
      · right
        exact copySlotsRange_dom_at hsl_hi' (by omega) (by have := jWin.2; omega)
          (hInv_ge jWin.1 (by omega) jWin.2) (hcb_eq ▸ hc)
    cases hoa : h_oth a with
    | none => exact absurd hoa hne_oth
    | some v => rw [hin_oth' a v hoa, hin_oth a v hoa]
  · have hne_oth : h_oth a ≠ none := by
      dsimp only [h_oth]
      rw [union_ne_none_iff]; right; rw [union_ne_none_iff]
      by_cases hlt_j : jWin.1 < B.j
      · left
        exact bipViewsRange_dom_at hvw_lo' (Nat.zero_le _) (by omega) (hvh_eq ▸ hv)
      · right
        exact bipViewsRange_dom_at hvw_hi' (by omega) (by have := jWin.2; omega) (hvh_eq ▸ hv)
    cases hoa : h_oth a with
    | none => exact absurd hoa hne_oth
    | some v => rw [hin_oth' a v hoa, hin_oth a v hoa]

/-- Helper for `lemma32AdvBatch_tracked_meets`: when advancing copy `B.j = jWin.1`, lift
`lemma32AdvanceCopy_tracks_iso` from the split copy slot and view. -/
private theorem tracked_step_eq {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {stepCred KSetup KStep : ℕ} (C : IsoCopyCtx w p stepCred)
    (AP : AdvTrackProcs w p stepCred KSetup KStep C.h_base)
    (hpSW : p.procs[AP.fStepWhile]? = some (lemma32StepWhile AP.fDrawEdge C.P.fWhileStep AP.fWhileFinish))
    {b : ℕ} {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ} {hdrFix uArr : ℕ}
    {jWin : Fin (parCopies C.cfg.n)}
    {hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1))}
    {hlt : ∀ x ∈ xs, x < 2 ^ b}
    {seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length}
    {hex : tapeExtractSeq uList.length (tapeSlice xs hxs hlt jWin)
      (parBudget C.cfg.m C.cfg.Δ + 1) = some seqIdx}
    {tick : ℕ}
    {slots slots' : ℕ → CopySlotState C.G C.cfg.Δ C.α C.β}
    {χs χs' : ℕ → Fin C.cfg.m → Option ℕ} {numSets numSets' : ℕ → ℕ}
    {h_hdr h_ab h_xs h_uArr h_sv h_sv' hf : Heap}
    {c_hdr c_ab c_xs c_uArr c_sv c_sv' : ℤ}
    {st st' : State} {o : Outcome} {k : ℕ}
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ jWin.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) jWin.1)
    (hRCtx : Lemma32RunCtxValid w
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩ hdrFix)
    (ht1 : 1 ≤ tick) (ht2 : tick < parMaxTick C.cfg.m C.cfg.Δ)
    (hInv_j : CopySlotInv C.G C.U C.χ_base baseABL jWin.1 tick (slots jWin.1) (χs jWin.1) (numSets jWin.1))
    (hhdr' : Assn.list hdrFix (parBatchHdr hdrFix C.cfg.n C.cfg.m C.cfg.Δ uList.length mask
      C.α C.β kBaseA baseABL.length) h_hdr c_hdr)
    (hab' : Assn.list (parBaseAB hdrFix) baseABL h_ab c_ab)
    (hxs' : Assn.list (parTapeBase hdrFix C.cfg.m) xs h_xs c_xs)
    (huArr' : Assn.list uArr (edgeNatList uList) h_uArr c_uArr)
    (hsv' : copySlotsViews hdrFix
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
      slots χs numSets h_sv c_sv)
    (hsv'' : copySlotsViews hdrFix
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
      slots' χs' numSets' h_sv' c_sv')
    (hd_l1 : C.h_base.Disjoint h_hdr)
    (hd_l2 : (C.h_base.union h_hdr).Disjoint h_ab)
    (hd_l3 : ((C.h_base.union h_hdr).union h_ab).Disjoint h_xs)
    (hd_l4 : (((C.h_base.union h_hdr).union h_ab).union h_xs).Disjoint h_uArr)
    (hd_rsv : ((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).Disjoint h_sv)
    (hd : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv).Disjoint hf)
    (hin : ((((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv).union hf).In st.mem)
    (hok : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv).AddrOk w)
    (hw : WordsOk w st)
    (hρ : st.regs = argRegs [C.bh, hdrFix, uArr, jWin.1, tick])
    (hrun : Runs w p ω (lemma32AdvanceCopy AP.fStepWhile AP.fStepForSetup AP.fStepFor) st o st' k)
    (hin_sv' : h_sv'.In st'.mem)
    (htr_st : CopyTracksIso C hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) st.mem (slots jWin.1)) :
    CopyTracksIso C hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) st'.mem (slots' jWin.1) := by
  unfold copySlotsViews at hsv' hsv''
  rw [copySlots_split _ _ _ _ _ slots jWin.2,
      bipViews_split _ _ _ _ _ _ χs numSets jWin.2] at hsv'
  obtain ⟨h_sl, h_vw, _, _, hd_slvw, rfl, _, hsl', hvw'⟩ := hsv'
  obtain ⟨h_sl0j, h_sl_hi, _, _, hd_slhi, rfl, _, hsl0j', _⟩ := hsl'
  obtain ⟨h_sl_lo, h_sl_j, _, _, hd_sllo, rfl, _, _, hsl_j'⟩ := hsl0j'
  obtain ⟨h_vw0j, h_vw_hi, _, _, hd_vwhi, rfl, _, hvw0j', _⟩ := hvw'
  obtain ⟨h_vw_lo, h_vw_j, _, _, hd_vwlo, rfl, _, _, hvw_j'⟩ := hvw0j'
  rw [copySlots_split _ _ _ _ _ slots' jWin.2] at hsv''
  obtain ⟨h_sl', h_vw', _, _, hd_sv', rfl, _, hsl'', _⟩ := hsv''
  obtain ⟨h_sl0j', h_sl_hi', _, _, hd_slhi', rfl, _, hsl0j'', _⟩ := hsl''
  obtain ⟨h_sl_lo', h_sl_j', _, _, hd_sllo', rfl, _, _, hsl_j''⟩ := hsl0j''
  have hin_sl_j' : h_sl_j'.In st'.mem :=
    ((Heap.in_union hd_sllo').mp ((Heap.in_union hd_slhi').mp ((Heap.in_union hd_sv').mp hin_sv').1).1).2
  have hin_main : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union
      (((h_sl_lo.union h_sl_j).union h_sl_hi).union ((h_vw_lo.union h_vw_j).union h_vw_hi))).In st.mem :=
    ((Heap.in_union hd).mp hin).1
  have hin_rsv := (Heap.in_union hd_rsv).mp hin_main
  have hin_slvw := (Heap.in_union hd_slvw).mp hin_rsv.2
  have hin_sl_j : h_sl_j.In st.mem :=
    ((Heap.in_union hd_sllo).mp ((Heap.in_union hd_slhi).mp hin_slvw.1).1).2
  have hin_vw_j : h_vw_j.In st.mem :=
    ((Heap.in_union hd_vwlo).mp ((Heap.in_union hd_vwhi).mp hin_slvw.2).1).2
  have hd_l_sv : ((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).Disjoint (h_sl_j.union h_vw_j) := by
    simp only [Heap.disjoint_union_right] at hd_rsv ⊢
    exact ⟨hd_rsv.1.1.2, hd_rsv.2.1.2⟩
  have hd_slv_j : h_sl_j.Disjoint h_vw_j := by
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_slvw
    exact hd_slvw.1.2.1.2
  have hok_pre : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union
      (h_sl_j.union h_vw_j)).AddrOk w := by
    simp only [Heap.addrOk_union] at hok ⊢
    exact ⟨hok.1, hok.2.1.1.2, hok.2.2.1.2⟩
  have hin_pre : (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union
      (h_sl_j.union h_vw_j)).In st.mem :=
    (Heap.in_union hd_l_sv).mpr ⟨hin_rsv.1, (Heap.in_union hd_slv_j).mpr ⟨hin_sl_j, hin_vw_j⟩⟩
  have hst_eq : st = startState [C.bh, hdrFix, uArr, jWin.1, tick] st.mem st.pos := by
    cases st; simp only [startState] at hρ ⊢; exact congrArg (fun r => State.mk _ r _) hρ
  exact lemma32AdvanceCopy_tracks_iso C AP.hDE AP.hpWF hpSW AP.hFS AP.hSF
    hcb_eq hvh_eq (hRCtx.toCopyCtx jWin.2 ht1 ht2) hInv_j
    hhdr' hab' hxs' huArr' hsl_j' (hvh_eq ▸ hvw_j')
    ⟨hd_l1, hd_l2, hd_l3, hd_l4, hd_l_sv, hd_slv_j, hin_pre, hok_pre⟩
    (hst_eq ▸ hw) hxs hlt seqIdx hex htr_st (hst_eq ▸ hrun) hsl_j'' hin_sl_j'

/-- Tracked batch step theorem: lifts `lemma32AdvanceCopy_pin_meets` AND `lemma32AdvanceCopy_tracks_iso`
onto `trackedSlotsViews` for a good copy `jWin`! -/
theorem lemma32AdvBatch_tracked_meets {w : ℕ} {p : Program}
    {stepCred KSetup KStep : ℕ} (C : IsoCopyCtx w p stepCred)
    (AP : AdvTrackProcs w p stepCred KSetup KStep C.h_base)
    (hpSW : p.procs[AP.fStepWhile]? = some (lemma32StepWhile AP.fDrawEdge C.P.fWhileStep AP.fWhileFinish))
    {b : ℕ} {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ}
    {hdrFix : ℕ} {jWin : Fin (parCopies C.cfg.n)}
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ jWin.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) jWin.1)
    (hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hlt : ∀ x ∈ xs, x < 2 ^ b)
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (hex : tapeExtractSeq uList.length (tapeSlice xs hxs hlt jWin)
      (parBudget C.cfg.m C.cfg.Δ + 1) = some seqIdx) :
    let D : Lemma32RunData :=
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
    let SlotInv := fun bh hdr slots χs numSets =>
      ⌜bh = C.bh ∧ hdr = hdrFix⌝ *
      trackedSlotsViews C (mask := mask) (kBaseA := kBaseA) (baseABL := baseABL)
        hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) hdr slots χs numSets
    Meets w p AP.fAdv ((lemma32AdvBatchSpec w stepCred KSetup KStep D C.h_base SlotInv).withCost
      fun _ _ => 140) := by
  let D : Lemma32RunData :=
    ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
  have hPlain := lemma32AdvBatch_plain_meets (D := D) AP.hAdv
  obtain ⟨body, hp_p, htri_p⟩ := hPlain
  rw [AP.hpAdv] at hp_p; cases hp_p
  refine ⟨lemma32AdvanceCopy AP.fStepWhile AP.fStepForSetup AP.fStepFor, AP.hpAdv, fun B args => ?_⟩
  intro st ω h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hpre1⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h_main, h_c, c_main, c_c, hd_mc, rfl, rfl, hmain0, ⟨rfl, hcc⟩⟩ := hpre1
  rw [Heap.union_empty] at hd hin hok
  simp only [lemma32AdvBatchSpec, Assn.iSup_apply] at hmain0
  obtain ⟨bh, hdr, uArr, hmain'⟩ := hmain0
  obtain ⟨h_rest, h_sv, c_rest, c_sv, hd_rsv, rfl, rfl, hrest', hsv_wrap⟩ := hmain'
  obtain ⟨h_l4, h_uArr, c_l4, c_uArr, hd_l4, rfl, rfl, hl4', huArr'⟩ := hrest'
  obtain ⟨h_l3, h_xs, c_l3, c_xs, hd_l3, rfl, rfl, hl3', hxs'⟩ := hl4'
  obtain ⟨h_l2, h_ab, c_l2, c_ab, hd_l2, rfl, rfl, hl2', hab'⟩ := hl3'
  obtain ⟨h_l1, h_hdr, c_l1, c_hdr, hd_l1, rfl, rfl, hl1', hhdr'⟩ := hl2'
  obtain ⟨h_p, h_b, c_p, c_b, hd_pb, rfl, rfl, hp', hb'⟩ := hl1'
  obtain ⟨⟨hargs, hRCtx, hj_lt, ht1, ht2, hInv_lt, hInv_ge⟩, hp_e, hpot_eq⟩ := Assn.pure_mul_apply.mp hp'
  subst hp_e
  obtain ⟨⟨hbh_eq, hhdr_eq⟩, hsv', htr_pre⟩ := Assn.pure_mul_apply.mp hsv_wrap
  subst hbh_eq
  cases hhdr_eq
  rw [Heap.empty_union] at hd_l1 hd_l2 hd_l3 hd_l4 hd_rsv hd hin hok
  obtain ⟨rfl, hb_orig⟩ := hb'
  -- Run the plain batch step on the exact same heap!
  have hpre_plain :
      (⌜st.regs = argRegs args⌝ *
        ((lemma32AdvBatchSpec w stepCred KSetup KStep D C.h_base
          (fun _ hdr slots χs numSets => copySlotsViews hdr D slots χs numSets)).withCost fun _ _ => 140).pre B args)
      (((((C.h_base.union h_hdr).union h_ab).union h_xs).union h_uArr).union h_sv)
      ((c_p + c_b + c_hdr + c_ab + c_xs + c_uArr + c_sv) + c_c) := by
    rw [Assn.pure_mul_apply]
    refine ⟨hρ, _, Heap.empty, _, c_c, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl,
      ?_, rfl, hcc⟩
    simp only [lemma32AdvBatchSpec, Assn.iSup_apply]
    refine ⟨C.bh, hdrFix, uArr, _, h_sv, _, c_sv, hd_rsv, rfl, rfl, ?_, hsv'⟩
    refine ⟨_, h_uArr, _, c_uArr, hd_l4, rfl, rfl, ?_, huArr'⟩
    refine ⟨_, h_xs, _, c_xs, hd_l3, rfl, rfl, ?_, hxs'⟩
    refine ⟨_, h_ab, _, c_ab, hd_l2, rfl, rfl, ?_, hab'⟩
    refine ⟨C.h_base, h_hdr, c_p + c_b, c_hdr, hd_l1, rfl, rfl, ?_, hhdr'⟩
    refine ⟨Heap.empty, C.h_base, c_p, c_b, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
      ?_, rfl, hb_orig⟩
    rw [Assn.pure_mul_apply]
    exact ⟨⟨hargs, hRCtx, hj_lt, ht1, ht2, hInv_lt, hInv_ge⟩, rfl, hpot_eq⟩
  obtain ⟨o, st', k, h_out, c_out, hrun, hq, hd_out, hin_out, hok_out, hcost_out⟩ :=
    htri_p B args st ω _ hf _ hpre_plain hd hin hok hw
  -- Unpack `hq`
  obtain ⟨h_m, h_gc, c_m, c_gc, hd_gc, rfl, hc_out_eq, hm', hgc'⟩ := hq
  simp only [lemma32AdvBatchSpec, Spec.withCost, Assn.iSup_apply] at hm'
  obtain ⟨bh', hdr', uArr', S', χ', ns', hm6⟩ := hm'
  obtain ⟨hm5, h_sv', cm5, c_sv', hd_m5, hh_m_eq, hc_m_eq, hm5', hsv'_ok⟩ := hm6
  obtain ⟨hm4, h_uArr', cm4, c_uArr', hd_m4, rfl, rfl, hm4', huArr''⟩ := hm5'
  obtain ⟨hm3, h_xs', cm3, c_xs', hd_m3, rfl, rfl, hm3', hxs''⟩ := hm4'
  obtain ⟨hm2, h_ab', cm2, c_ab', hd_m2, rfl, rfl, hm2', hab''⟩ := hm3'
  obtain ⟨hm1, h_hdr', cm1, c_hdr', hd_m1, rfl, rfl, hm1', hhdr''⟩ := hm2'
  obtain ⟨h_p', h_b', c_p', c_b', hd_p'b', rfl, rfl, hp'', hb''⟩ := hm1'
  obtain ⟨⟨hargs', ho01, hret0, hret1⟩, hp'_e, hpot'_eq⟩ := Assn.pure_mul_apply.mp hp''
  rw [hargs] at hargs'
  injection hargs' with hbh_eq' ha1
  injection ha1 with hhdr_eq' ha2
  injection ha2 with huArr_eq' _
  subst hbh_eq' hhdr_eq' huArr_eq' hp'_e
  obtain ⟨rfl, hb'_orig⟩ := hb''
  rw [Heap.empty_union] at hd_m1 hd_m2 hd_m3 hd_m4 hd_m5 hh_m_eq
  subst hh_m_eq
  simp only [ite_self] at hsv'_ok
  let slots' := Function.update B.slots B.j S'
  let χs' := Function.update B.χs B.j χ'
  let numSets' := Function.update B.numSets B.j ns'
  refine ⟨o, st', k, _, c_out, hrun, ?_, hd_out, hin_out, hok_out, hcost_out⟩
  refine ⟨_, h_gc, c_m, c_gc, hd_gc, rfl, hc_out_eq, ?_, hgc'⟩
  simp only [lemma32AdvBatchSpec, Spec.withCost, Assn.iSup_apply]
  refine ⟨C.bh, hdrFix, uArr, S', χ', ns', ?_⟩
  refine ⟨_, h_sv', _, c_sv', hd_m5, rfl, hc_m_eq, ?_, ?_⟩
  · refine ⟨_, h_uArr', _, c_uArr', hd_m4, rfl, rfl, ?_, huArr''⟩
    refine ⟨_, h_xs', _, c_xs', hd_m3, rfl, rfl, ?_, hxs''⟩
    refine ⟨_, h_ab', _, c_ab', hd_m2, rfl, rfl, ?_, hab''⟩
    refine ⟨C.h_base, h_hdr', _, c_hdr', hd_m1, rfl, rfl, ?_, hhdr''⟩
    refine ⟨Heap.empty, C.h_base, c_p', c_b', Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl, ?_, rfl, hb'_orig⟩
    rw [Assn.pure_mul_apply]
    exact ⟨⟨hargs, ho01, hret0, hret1⟩, rfl, hpot'_eq⟩
  · split_ifs with hwin1
    · exact hsv'_ok
    · have ho0 : o.value = 0 := by omega
      obtain ⟨hInv'_lt, hInv'_ge⟩ := hret0 ho0
      rw [Assn.pure_mul_apply]
      refine ⟨⟨rfl, rfl⟩, hsv'_ok, ?_⟩
      -- Transfer `htr_pre` from `(C.h_base ∪ h_sv)` to `st.mem`
      have hin_main := ((Heap.in_union hd).mp hin).1
      have hin_rsv := (Heap.in_union hd_rsv).mp hin_main
      have hin_b : C.h_base.In st.mem :=
        ((Heap.in_union hd_l1).mp ((Heap.in_union hd_l2).mp ((Heap.in_union hd_l3).mp ((Heap.in_union hd_l4).mp hin_rsv.1).1).1).1).1
      have hInv_pre_jWin : ∃ t, CopySlotInv C.G C.U C.χ_base baseABL jWin.1 t (B.slots jWin.1) (B.χs jWin.1) (B.numSets jWin.1) := by
        by_cases hlt_j : jWin.1 < B.j
        · exact ⟨B.tick + 1, hInv_lt jWin.1 hlt_j⟩
        · exact ⟨B.tick, hInv_ge jWin.1 (by omega) jWin.2⟩
      obtain ⟨t_pre, hInv_pre⟩ := hInv_pre_jWin
      have htr_st : CopyTracksIso C hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) st.mem (B.slots jWin.1) :=
        CopyTracksIso.of_mem_agree htr_pre fun a ha =>
          (copySlotsViews_mem_eq_copyRO C hcb_eq hvh_eq hsv' hInv_pre hin_b hin_rsv.2 a ha).symm
      -- Extract `C.h_base.In st'.mem` and `h_sv'.In st'.mem`
      have hin_m' := ((Heap.in_union hd_gc).mp ((Heap.in_union hd_out).mp hin_out).1).1
      have hin_rsv' := (Heap.in_union hd_m5).mp hin_m'
      have hin_b' : C.h_base.In st'.mem :=
        ((Heap.in_union hd_m1).mp ((Heap.in_union hd_m2).mp ((Heap.in_union hd_m3).mp ((Heap.in_union hd_m4).mp hin_rsv'.1).1).1).1).1
      -- Advance `CopyTracksIso` to `st'.mem`
      have htr_st' : CopyTracksIso C hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) st'.mem (slots' jWin.1) := by
        by_cases hjeq : B.j = jWin.1
        · have hB_eq : B.j = jWin.1 := hjeq
          have hInv_j : CopySlotInv C.G C.U C.χ_base baseABL jWin.1 B.tick (B.slots jWin.1) (B.χs jWin.1) (B.numSets jWin.1) :=
            hB_eq ▸ hInv_ge B.j le_rfl hj_lt
          exact tracked_step_eq C AP hpSW (hex := hex) hcb_eq hvh_eq hRCtx ht1 ht2 hInv_j
            hhdr' hab' hxs' huArr' hsv' hsv'_ok hd_l1 hd_l2 hd_l3 hd_l4 hd_rsv hd hin hok hw
            (by rw [hρ, hargs, hB_eq]) hrun hin_rsv'.2 htr_st
        · have hupd : slots' jWin.1 = B.slots jWin.1 := Function.update_of_ne (Ne.symm hjeq) _ _
          rw [hupd]
          exact tracked_step_ne C AP hcb_eq hvh_eq hjeq hRCtx hj_lt ht1 ht2 hInv_lt hInv_ge
            hhdr' hab' hxs' huArr' hsv' hd_l1 hd_l2 hd_l3 hd_l4 hd_rsv hd hin hok hw
            (hargs ▸ hρ) hrun hin_b' htr_st
      -- Transfer `htr_st'` from `st'.mem` to `(C.h_base ∪ h_sv')`
      have hInv_post_jWin : ∃ t, CopySlotInv C.G C.U C.χ_base baseABL jWin.1 t (slots' jWin.1) (χs' jWin.1) (numSets' jWin.1) := by
        by_cases hlt_j : jWin.1 < B.j + 1
        · exact ⟨B.tick + 1, hInv'_lt jWin.1 hlt_j⟩
        · exact ⟨B.tick, hInv'_ge jWin.1 (by omega) jWin.2⟩
      obtain ⟨t_post, hInv_post⟩ := hInv_post_jWin
      exact CopyTracksIso.of_mem_agree htr_st' fun a ha =>
        copySlotsViews_mem_eq_copyRO C hcb_eq hvh_eq hsv'_ok hInv_post hin_b' hin_rsv'.2 a ha

/-- **Good-copy scheduler theorem**: when copy `jWin` extracts a good sequence `seqIdx` on its
tape slice, `lemma32RunInterleaved` is **guaranteed** to return a winning copy `win < parCopies`
with `WinnerWitness` (since `NoWinOk = False`)! -/
theorem lemma32RunInterleaved_good_meets {w : ℕ} {p : Program}
    {f stepCred KSetup KStep : ℕ} (C : IsoCopyCtx w p stepCred)
    (AP : AdvTrackProcs w p stepCred KSetup KStep C.h_base)
    (hp : p.procs[f]? = some (lemma32RunInterleaved AP.fAdv))
    (hpSW : p.procs[AP.fStepWhile]? = some (lemma32StepWhile AP.fDrawEdge C.P.fWhileStep AP.fWhileFinish))
    {b : ℕ} {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ}
    {hdrFix : ℕ} {jWin : Fin (parCopies C.cfg.n)}
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ jWin.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdrFix C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) jWin.1)
    (hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hlt : ∀ x ∈ xs, x < 2 ^ b)
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (hex : tapeExtractSeq uList.length (tapeSlice xs hxs hlt jWin)
      (parBudget C.cfg.m C.cfg.Δ + 1) = some seqIdx) :
    let D : Lemma32RunData :=
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
    let SlotInv := fun bh hdr slots χs numSets =>
      ⌜bh = C.bh ∧ hdr = hdrFix⌝ *
      trackedSlotsViews C (mask := mask) (kBaseA := kBaseA) (baseABL := baseABL)
        hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) hdr slots χs numSets
    Meets w p f ((lemma32RunInterleavedSpec w D C.h_base SlotInv False).withCost
      fun _ _ => lemma32RunCost stepCred KSetup KStep C.cfg.n C.cfg.m C.cfg.Δ) := by
  let D : Lemma32RunData :=
    ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs⟩
  let SlotInv := fun bh hdr slots χs numSets =>
    ⌜bh = C.bh ∧ hdr = hdrFix⌝ *
    trackedSlotsViews C (mask := mask) (kBaseA := kBaseA) (baseABL := baseABL)
      hxs hlt jWin seqIdx (tapeExtractSeq_card_ge hex) hdr slots χs numSets
  refine lemma32RunInterleaved_generic_meets (D := D) (SlotInv := SlotInv) (NoWinOk := False) hp
    (fun bh hdr slots χs numSets => ⟨fun h c hP => by
      obtain ⟨_, hsv, _⟩ := Assn.pure_mul_apply.mp hP
      exact (instAffineCopySlotsViews).noDebt h c hsv⟩)
    (fun bh hdr slots χs numSets hInv h c hP => by
      obtain ⟨_, _, htr⟩ := Assn.pure_mul_apply.mp hP
      exact absurd (CopyTracksIso.tick_lt_maxTick (hInv jWin.1 jWin.2) htr) (lt_irrefl _))
    (lemma32AdvBatch_tracked_meets C AP hpSW hcb_eq hvh_eq hxs hlt seqIdx hex)

end Sec3

end Vizing
