module

public import Vizing.Dict.DictProp56Transfer
public import Vizing.Dict.Prop56
import Vizing.Dict.DictProb
import Vizing.Dict.DictUniformPriv
import Mathlib.Tactic

/-!
# Discharging `DictProp56Hyp` (`Vizing/Dict/Prop56Hyp`)

Discharges the Proposition 5.6 interface `DictProp56Hyp` (`Vizing/DictWrap/Defs.lean`) used by
the restarting dictionary wrapper (`Vizing/DictWrap/AttemptAnalysis.lean`,
`Vizing/DictWrap/OneSession.lean`) and the final assemblies of Theorem 1.1 and Corollary C.1:

1. **Shift invariance of `DictBadEvent`** (`mem_dictBadEvent_iff_shift`):
   `ω ∈ DictBadEvent w k bWord ops pos ↔ (fun i => ω (pos + i)) ∈ DictBadEvent w k bWord ops 0`.
2. **Choice of `DictGood` on `k < K0`**:
   `dictProp56Good w k bWord ops ω := K0 ≤ k → ω ∉ DictBadEvent w k bWord ops 0`.
   For `1 ≤ k < K0`, the dictionary runs unconditionally in small (linear-pool) mode and never sets
   `HDR_FALLBACK ≠ 0` on any random tape `ω`, so the failure set `{ω | ¬ dictProp56Good ...}` is
   empty (measure `0 ≤ C_dictFail / k ^ 7`) without requiring any enlargement of `C_dictFail`.
   For `K0 ≤ k`, `coins_dictBadEvent_le` bounds the failure probability by `C_dictFail / k ^ 7`,
   and `dictCreate_good_tape`, `dictLookup_good_tape`, `dictDelete_good_tape`, and
   `dictInsert_good_tape` (`Vizing/Dict/Prop56.lean`) keep `HDR_FALLBACK = 0` throughout.
3. **Standalone and placed exports**:
   * `dictProgram_prop56Hyp`: discharges `DictProp56Hyp` for `dictProgram` at `dictIdx` with
     `H.C_fail = C_dictFail`.
   * `dictModules_prop56Hyp`: transfers `dictProgram_prop56Hyp` to any enclosing program `p` and
     index map `idx` placing `dictModules` (`∀ m ∈ dictModules, m.Placed p idx`) via
     `dictProp56Hyp_of_placed`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DictWrap

namespace Vizing.Dict

attribute [local irreducible] findPrimePure createBigPure

/-! ### 1. Tape-shift invariance of `DictBadEvent` -/

theorem randBitsList_shift (ω : ℕ → Bool) (q pos w b n totalBits : ℕ) :
    randBitsList (fun i => ω (q + i)) pos w b n totalBits =
      randBitsList ω (q + pos) w b n totalBits := by
  unfold randBitsList
  rw [randLimbsList_shift]

theorem drawA1A2Pure_shift (ω : ℕ → Bool) (q0 pos w bWord bk q : ℕ) (a1s0 a2s0 : List ℕ) :
    let r := drawA1A2Pure ω (q0 + pos) w bWord bk q a1s0 a2s0
    drawA1A2Pure (fun i => ω (q0 + i)) pos w bWord bk q a1s0 a2s0 = (r.1, r.2.1, r.2.2 - q0) ∧
    q0 + pos ≤ r.2.2 := by
  unfold drawA1A2Pure
  split_ifs
  · refine ⟨?_, by dsimp only; omega⟩
    simp only [randBitsList_shift, show q0 + (pos + 48 * w) = q0 + pos + 48 * w by omega,
      Prod.mk.injEq, true_and]
    omega
  · refine ⟨?_, by dsimp only; omega⟩
    simp only [randBitsList_shift, show q0 + (pos + 6 * w) = q0 + pos + 6 * w by omega,
      Prod.mk.injEq, true_and]
    omega

private def dictBadPred (k bWord : ℕ) (ops : List DictOp)
    (a1 a2 : List ℕ) (logp P : ℕ) (hOk : Bool) (hVals : List ℕ)
    (hqOk : Bool) (hqVals : List ℕ) (iwFn : List ℕ → List ℕ → (ℕ → ℕ) → ℕ → IdealWorker) : Prop :=
  let ic := if 3 * bWord < dictQ k then 1 else 0
  let K := newInsKeys ops
  let zVals := K.map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic a1 a2 x.1 x.2
  let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
  let aH : Fin dictD → ZMod P := fun i => (hVals.getD i.1 0 : ZMod P)
  let aQ : Fin dictDQ → ZMod P := fun i => (hqVals.getD i.1 0 : ZMod P)
  let arrs := zSeq.map (polyHash (dictS k) aH)
  let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
  (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
    evalKeyZVal bWord (dictBk k) (dictQ k) ic a1 a2 x.1 x.2 =
    evalKeyZVal bWord (dictBk k) (dictQ k) ic a1 a2 y.1 y.2) ∨
  (logp = 0 ∨ ¬ P.Prime) ∨
  (hOk = false ∨
    10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) zSeq.toFinset aH c) ^ 2 ∨
    (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) zSeq.toFinset aH c) ∨
    (∃ J ∈ zSeqBlocks k zSeq,
      7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x))) ∨
  (∃ t ≤ arrs.length, Nat.sqrt k < (iwFn zVals arrs B t).qSize) ∨
  (hqOk = false ∨
    ∃ t ≤ arrs.length,
      let iw := iwFn zVals arrs B t
      ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw) aQ c)

private theorem mem_dictBadEvent_eq_pred (w k bWord : ℕ) (ops : List DictOp) (pos0 : ℕ) (ω : ℕ → Bool) :
    (ω ∈ DictBadEvent w k bWord ops pos0) =
      let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
      let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
      let M := fp.1 / dictBk k + 1
      let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 M fp.2.1 (dictCoeffTrials k) dictD
      let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 M fp.2.1 (dictCoeffTrials k) dictDQ
      dictBadPred k bWord ops da.1 da.2.1 fp.1 fp.2.1 hR.1 hR.2.1 hqR.1 hqR.2.1
        (fun zVals arrs B t => (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M fp.2.1 ω hqR.2.2 t).1) :=
  rfl

/-- Tape-shift invariance of `DictBadEvent`: evaluating `DictBadEvent` on `ω` starting at `pos` is
equivalent to evaluating it on the shifted tape `fun i => ω (pos + i)` starting at `0`. -/
theorem mem_dictBadEvent_iff_shift (w k bWord : ℕ) (ops : List DictOp) (pos : ℕ) (ω : ℕ → Bool) :
    ω ∈ DictBadEvent w k bWord ops pos ↔
      (fun i => ω (pos + i)) ∈ DictBadEvent w k bWord ops 0 := by
  rw [mem_dictBadEvent_eq_pred, mem_dictBadEvent_eq_pred]
  dsimp only
  generalize hda : drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da
  have hda_sh := drawA1A2Pure_shift ω pos 0 w bWord (dictBk k) (dictQ k)
    (List.replicate 48 0) (List.replicate 48 0)
  rw [add_zero, hda] at hda_sh
  obtain ⟨hda_eq, hpos_da⟩ := hda_sh
  have hda_add : pos + (da.2.2 - pos) = da.2.2 := Nat.add_sub_of_le hpos_da
  rw [hda_eq]
  generalize hfp : findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp
  have hfp_sh := findPrimePure_shift ω pos (da.2.2 - pos) w (dictBk k) (dictQ k)
    (dictPrimeCands k) (dictMRRounds k)
  rw [hda_add, hfp] at hfp_sh
  obtain ⟨hfp_eq, hda_fp⟩ := hfp_sh
  have hpos_fp : pos ≤ fp.2.2 := le_trans hpos_da hda_fp
  have hfp_add : pos + (fp.2.2 - pos) = fp.2.2 := Nat.add_sub_of_le hpos_fp
  rw [hfp_eq]
  set M := fp.1 / dictBk k + 1
  generalize hhR : samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 M fp.2.1 (dictCoeffTrials k) dictD = hR
  have hhR_eq := samplePolyCoeffsPure_shift ω pos (fp.2.2 - pos) w (dictBk k)
    fp.1 M fp.2.1 (dictCoeffTrials k) dictD
  rw [hfp_add, hhR] at hhR_eq
  have hfp_hR : fp.2.2 ≤ hR.2.2 := by
    have hpos_eq := samplePolyCoeffsPure_pos ω fp.2.2 w (dictBk k) fp.1 M fp.2.1 (dictCoeffTrials k) dictD
    rw [hhR] at hpos_eq; omega
  have hpos_hR : pos ≤ hR.2.2 := le_trans hpos_fp hfp_hR
  have hhR_add : pos + (hR.2.2 - pos) = hR.2.2 := Nat.add_sub_of_le hpos_hR
  rw [hhR_eq]
  generalize hhqR : samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 M fp.2.1 (dictCoeffTrials k) dictDQ = hqR
  have hhqR_eq := samplePolyCoeffsPure_shift ω pos (hR.2.2 - pos) w (dictBk k)
    fp.1 M fp.2.1 (dictCoeffTrials k) dictDQ
  rw [hhR_add, hhqR] at hhqR_eq
  have hhR_hqR : hR.2.2 ≤ hqR.2.2 := by
    have hpos_eq := samplePolyCoeffsPure_pos ω hR.2.2 w (dictBk k) fp.1 M fp.2.1 (dictCoeffTrials k) dictDQ
    rw [hhqR] at hpos_eq; omega
  have hhqR_add : pos + (hqR.2.2 - pos) = hqR.2.2 := Nat.add_sub_of_le (le_trans hpos_hR hhR_hqR)
  rw [hhqR_eq]
  have hfn :
      (fun zVals arrs B t => (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M fp.2.1 ω hqR.2.2 t).1) =
      (fun zVals arrs B t => (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M fp.2.1
        (fun i => ω (pos + i)) (hqR.2.2 - pos) t).1) := by
    funext zVals arrs B t
    have hsh := simIdealTrace_shift zVals arrs B w (dictBk k) (dictQ k) M fp.2.1 ω pos
      (hqR.2.2 - pos) t
    rw [hhqR_add] at hsh
    rw [hsh]
  exact iff_of_eq (congrArg (dictBadPred k bWord ops da.1 da.2.1 fp.1 fp.2.1 hR.1 hR.2.1 hqR.1 hqR.2.1) hfn)

/-! ### 2. Small helpers for `DictOpWordsOk`, `AddrOkO`, and `HDR_FALLBACK` -/

theorem dictOpsValid_of_dictOpWordsOk {w : ℕ} {ops : List DictOp}
    (h4096 : 4096 < 2 ^ w) (hwords : ∀ op ∈ ops, DictOpWordsOk w op) :
    DictOpsValid w ops := by
  intro x hx
  simp only [encodeDictOps, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨op, hop, rfl⟩, hxop⟩ := hx
  have hw := hwords op hop
  cases op with
  | lookup k1 k2 =>
    simp only [encodeDictOp, List.mem_cons, List.not_mem_nil, or_false] at hxop
    rcases hxop with rfl | rfl | rfl | rfl <;> [omega; exact hw.1; exact hw.2; omega]
  | delete k1 k2 =>
    simp only [encodeDictOp, List.mem_cons, List.not_mem_nil, or_false] at hxop
    rcases hxop with rfl | rfl | rfl | rfl <;> [omega; exact hw.1; exact hw.2; omega]
  | insert k1 k2 val =>
    simp only [encodeDictOp, List.mem_cons, List.not_mem_nil, or_false] at hxop
    rcases hxop with rfl | rfl | rfl | rfl <;> [omega; exact hw.1; exact hw.2.1; exact hw.2.2]

private theorem startState_wordsOk {w : ℕ} {args : List ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    (hargs : ∀ a ∈ args, a < 2 ^ w) (hmem : ∀ a, mem a < 2 ^ w) :
    WordsOk w (startState args mem pos) := by
  refine ⟨fun r => ?_, hmem⟩
  simp only [startState]
  rcases Nat.lt_or_ge r args.length with hr | hr
  · rw [List.getD_eq_getElem _ _ hr]; exact hargs _ (List.getElem_mem hr)
  · rw [List.getD_eq_default _ _ hr]; exact Nat.two_pow_pos w

private theorem heapOfList_addrOkO_dictBuf {w k pBuf outPtr : ℕ} {xs : List ℕ}
    (hlen : xs.length = dictMemSize k) (hpBuf : pBuf + dictMemSize k ≤ 2 ^ w) :
    (heapOfList pBuf xs).AddrOkO (fun a => !dictBufPriv pBuf k outPtr a) w := by
  intro a v hav
  have hrange : pBuf ≤ a ∧ a < pBuf + xs.length := by
    by_contra h
    have hout : a < pBuf ∨ pBuf + xs.length ≤ a := by omega
    rw [heapOfList_apply_none hout] at hav
    simp at hav
  rw [hlen] at hrange
  refine ⟨by omega, ?_⟩
  simp [dictBufPriv, hrange.1, hrange.2]

private theorem single_addrOkO_dictBuf {w k pBuf outPtr v : ℕ}
    (hout : outPtr < 2 ^ w) :
    (Heap.single outPtr v).AddrOkO (fun a => !dictBufPriv pBuf k outPtr a) w :=
  Heap.addrOkO_single.mpr ⟨hout, by simp [dictBufPriv]⟩

private theorem memSlice_replicate_zero {mem : ℕ → ℕ} {pBuf n : ℕ}
    (hzero : ∀ a, pBuf ≤ a → a < pBuf + n → mem a = 0) :
    memSlice mem pBuf n = List.replicate n 0 := by
  refine List.ext_getElem (by simp [memSlice]) fun i hi _ => ?_
  simp only [memSlice, List.getElem_ofFn, List.getElem_replicate]
  exact hzero (pBuf + i) (by omega) (by simp only [memSlice, List.length_ofFn] at hi; omega)

private theorem memSlice_of_small_toAssn {k pBuf : ℕ} {dss : DictSmallState}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hk : k < K0) (hwf : dss.WF k)
    (hA : (dss.toAssn pBuf k * Assn.gc) h c) (hin : h.In mem) :
    memSlice mem pBuf (dictMemSize k) = dss.toList := by
  rw [dss.toAssn_eq_list hwf pBuf] at hA
  have h1 := memSlice_of_assn_list_mul hA hin
  rwa [dss.toList_length hk hwf] at h1

private theorem mem_add_hdr_of_small {k pBuf : ℕ} {dss : DictSmallState} {mem : ℕ → ℕ}
    (_hk : k < K0) (hwf : dss.WF k)
    (hmem : memSlice mem pBuf (dictMemSize k) = dss.toList) :
    mem (pBuf + HDR_FALLBACK) = dss.hdr.getD HDR_FALLBACK 0 := by
  have hhdr : HDR_FALLBACK < dss.hdr.length := by
    have := hwf.1; unfold HDR_FALLBACK HDR_SIZE at *; omega
  have hdm : HDR_FALLBACK < dictMemSize k := by unfold HDR_FALLBACK dictMemSize; omega
  have hget := congrArg (fun l : List ℕ => l.getD HDR_FALLBACK 0) hmem
  have hlhs : (memSlice mem pBuf (dictMemSize k)).getD HDR_FALLBACK 0 = mem (pBuf + HDR_FALLBACK) := by
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; exact hdm)]
    simp [memSlice]
  have hrhs : dss.toList.getD HDR_FALLBACK 0 = dss.hdr.getD HDR_FALLBACK 0 := by
    rw [DictSmallState.toList, List.append_assoc,
      List.getD_eq_getElem _ 0 (by simp; omega),
      List.getElem_append_left hhdr,
      List.getD_eq_getElem _ 0 hhdr]
  rw [← hlhs, hget, hrhs]

private theorem mem_add_hdr_of_big {k pBuf : ℕ} {dbs : DictBigState} {mem : ℕ → ℕ}
    (_hk : K0 ≤ k) (hwf : dbs.WF k)
    (hmem : memSlice mem pBuf (dictMemSize k) = dbs.toList) :
    mem (pBuf + HDR_FALLBACK) = dbs.hdr.getD HDR_FALLBACK 0 := by
  have hhdr : HDR_FALLBACK < dbs.hdr.length := by
    have := hwf.1; unfold HDR_FALLBACK at *; omega
  have hdm : HDR_FALLBACK < dictMemSize k := by unfold HDR_FALLBACK dictMemSize; omega
  have hget := congrArg (fun l : List ℕ => l.getD HDR_FALLBACK 0) hmem
  have hlhs : (memSlice mem pBuf (dictMemSize k)).getD HDR_FALLBACK 0 = mem (pBuf + HDR_FALLBACK) := by
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; exact hdm)]
    simp [memSlice]
  have hrhs : dbs.toList.getD HDR_FALLBACK 0 = dbs.hdr.getD HDR_FALLBACK 0 := by
    rw [DictBigState.toList, DictBigState.fixedList]
    simp only [List.append_assoc]
    rw [List.getD_eq_getElem _ 0 (by simp; omega),
      List.getElem_append_left hhdr,
      List.getD_eq_getElem _ 0 hhdr]
  rw [← hlhs, hget, hrhs]

/-! ### 3. Fast-mode execution for small mode (`1 ≤ k < K0`) -/

private theorem dictOpsStayFast_small {w k pBuf outPtr : ℕ} {ω : ℕ → Bool}
    (SP : DictProgramSpecsPriv w dictProgram dictIdx)
    (hk1 : 1 ≤ k) (hk : k < K0) (_hmem_w : dictMemSize k < 2 ^ w)
    (hpBuf : pBuf + dictMemSize k ≤ 2 ^ w) (hout : outPtr < 2 ^ w)
    (hdisj : outPtr < pBuf ∨ pBuf + dictMemSize k ≤ outPtr) :
    ∀ (rest : List DictOp) (mem : ℕ → ℕ) (pos : ℕ) (dss : DictSmallState) (ds : DictState),
      DictFullInv w k (.small dss) ds →
      dss.hdr.getD HDR_FALLBACK 0 = 0 →
      dss.hdr.getD HDR_POOLLEN 0 + rest.length ≤ k →
      (∀ op ∈ rest, DictOpWordsOk w op) →
      memSlice mem pBuf (dictMemSize k) = dss.toList →
      (∀ a, mem a < 2 ^ w) →
      DictOpsStayFast w dictProgram (dictIdx "dictLookup") (dictIdx "dictDelete")
        (dictIdx "dictInsert") ω k pBuf outPtr rest mem pos := by
  set isPriv : ℕ → Bool := fun a => !dictBufPriv pBuf k outPtr a
  have hpBuf_lt : pBuf < 2 ^ w := by unfold dictMemSize at hpBuf; omega
  intro rest
  induction rest with
  | nil =>
    intro mem pos dss ds hfull hfb _ _ hmem _
    exact .nil mem pos ((mem_add_hdr_of_small hk hfull.1.hwf.2 hmem).trans hfb)
  | cons op rest ih =>
    intro mem pos dss ds hfull hfb hplen hwords hmem hmem_lt
    have hwf : dss.WF k := hfull.1.hwf.2
    have hlen : dss.toList.length = dictMemSize k := dss.toList_length hk hwf
    have hfb_mem : mem (pBuf + HDR_FALLBACK) = 0 :=
      (mem_add_hdr_of_small hk hwf hmem).trans hfb
    have hop_w : DictOpWordsOk w op := hwords op (by simp)
    have hrest_w : ∀ op' ∈ rest, DictOpWordsOk w op' := fun op' h => hwords op' (by simp [h])
    cases op with
    | lookup k1 k2 =>
      obtain ⟨body, hproc, htri⟩ := SP.hLookup.priv isPriv
      set outVal0 := mem outPtr
      set h0 := (heapOfList pBuf dss.toList).union (Heap.single outPtr outVal0)
      have hd0 : (heapOfList pBuf dss.toList).Disjoint (Heap.single outPtr outVal0) :=
        (Heap.disjoint_single_left.mpr (heapOfList_apply_none (by rw [hlen]; exact hdisj))).symm
      have hpre : (((dictLookupSpec w).withCost fun x _ =>
          (if x.2.1.isFast then SP.K_ff else SP.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100).pre
          (k, .small dss, k1, k2, outVal0) [pBuf, k1, k2, outPtr]) h0
          ((if (DictMemState.small dss).isFast then SP.K_ff
            else SP.K_ps * ((DictMemState.small dss).hdr.getD HDR_POOLLEN 0 + 1)) + 100) := by
        refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
          (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
        dsimp only [dictLookupSpec]
        rw [Assn.iSup_apply]; refine ⟨pBuf, ?_⟩
        rw [Assn.iSup_apply]; refine ⟨outPtr, ?_⟩
        refine ⟨heapOfList pBuf dss.toList, Heap.single outPtr outVal0, 0, 0, hd0, rfl,
          (add_zero 0).symm, ?_, ⟨rfl, rfl⟩⟩
        refine Assn.pure_mul_apply.mpr
          ⟨⟨rfl, hfull.toFindReady, hfull.findEntryVal_bound k1 k2⟩, ?_⟩
        change dss.toAssn pBuf k _ 0
        rw [dss.toAssn_eq_list hwf pBuf]; exact assn_list_heapOfList pBuf _
      have hin0 : (h0.union Heap.empty).In mem := by
        rw [Heap.union_empty]
        exact (Heap.in_union hd0).mpr
          ⟨heapOfList_in_of_memSlice (by rw [hlen]; exact hmem),
           fun a v hav => by
             simp only [Heap.single] at hav; split_ifs at hav with heq
             subst heq; exact Option.some.inj hav⟩
      have hok0 : h0.AddrOkO isPriv w :=
        Heap.addrOkO_union.mpr ⟨heapOfList_addrOkO_dictBuf hlen hpBuf, single_addrOkO_dictBuf hout⟩
      have hst_ok : WordsOk w (startState [pBuf, k1, k2, outPtr] mem pos) :=
        startState_wordsOk (by simp [hpBuf_lt, hop_w.1, hop_w.2, hout]) hmem_lt
      obtain ⟨o, st', ⟨⟩, c, h', c', hrun, hq, _, hin', _, _⟩ :=
        htri (k, .small dss, k1, k2, outVal0) [pBuf, k1, k2, outPtr] ()
          (startState [pBuf, k1, k2, outPtr] mem pos) () ω h0 Heap.empty _
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
      rw [Heap.union_empty] at hin'
      obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
      dsimp only [Spec.toOSpec, Spec.withCost, dictLookupSpec] at hpost
      obtain ⟨_, hpost⟩ := Assn.pure_mul_apply.mp hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨pOut', hpost⟩ := hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨ms', hpost⟩ := hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨outVal', hpost⟩ := hpost
      obtain ⟨hm1, hm2, cm1, cm2, hdm, rfl, rfl, hms_pure, hpt_a⟩ := hpost
      obtain ⟨⟨hargs, _, _, _, hrel⟩, hms_a⟩ := Assn.pure_mul_apply.mp hms_pure
      have hbuf' : buf' = pBuf := (List.cons.inj hargs).1.symm; subst buf'
      cases ms' with
      | big _ => exact False.elim hrel
      | small dss' =>
        have hfull_pl := hfull.lookup_preserves (ms' := .small dss') hrel
        dsimp only at hrel; subst dss'
        have hcm2 : 0 ≤ cm2 := Assn.noDebt_pointsTo _ _ hm2 cm2 hpt_a
        have hc2 : 0 ≤ c2 := Assn.noDebt_gc h2 c2 hgc
        have hA : (dss.toAssn pBuf k * Assn.gc) (hm1.union (hm2.union h2)) (cm1 + (cm2 + c2)) :=
          ⟨hm1, hm2.union h2, cm1, cm2 + c2,
            Heap.disjoint_union_right.mpr ⟨hdm, (Heap.disjoint_union_left.mp hd).1⟩,
            rfl, rfl, hms_a, show 0 ≤ cm2 + c2 by omega⟩
        rw [Heap.union_assoc] at hin'
        have hmem' : memSlice st'.mem pBuf (dictMemSize k) = dss.toList :=
          memSlice_of_small_toAssn hk hwf hA hin'
        exact .cons_lookup hfb_mem hproc hrun
          (ih st'.mem st'.pos dss ds hfull_pl.1 hfb
            (by simp only [List.length_cons] at hplen; omega)
            hrest_w hmem' (RunsO.wordsOk hrun hst_ok).1.2)
    | delete k1 k2 =>
      obtain ⟨body, hproc, htri⟩ := SP.hDelete.priv isPriv
      set h0 := heapOfList pBuf dss.toList
      have hpre : (((dictDeleteSpec w).withCost fun x _ =>
          (if x.2.1.isFast then SP.K_ff else SP.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90).pre
          (k, .small dss, k1, k2) [pBuf, k1, k2]) h0
          ((if (DictMemState.small dss).isFast then SP.K_ff
            else SP.K_ps * ((DictMemState.small dss).hdr.getD HDR_POOLLEN 0 + 1)) + 90) := by
        refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
          (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
        dsimp only [dictDeleteSpec]
        rw [Assn.iSup_apply]; refine ⟨pBuf, ?_⟩
        refine Assn.pure_mul_apply.mpr
          ⟨⟨rfl, hfull.toFindReady, hfull.findEntryVal_bound k1 k2⟩, ?_⟩
        change dss.toAssn pBuf k _ 0
        rw [dss.toAssn_eq_list hwf pBuf]; exact assn_list_heapOfList pBuf _
      have hin0 : (h0.union Heap.empty).In mem := by
        rw [Heap.union_empty]
        exact heapOfList_in_of_memSlice (by rw [hlen]; exact hmem)
      have hok0 : h0.AddrOkO isPriv w := heapOfList_addrOkO_dictBuf hlen hpBuf
      have hst_ok : WordsOk w (startState [pBuf, k1, k2] mem pos) :=
        startState_wordsOk (by simp [hpBuf_lt, hop_w.1, hop_w.2]) hmem_lt
      obtain ⟨o, st', ⟨⟩, c, h', c', hrun, hq, _, hin', _, _⟩ :=
        htri (k, .small dss, k1, k2) [pBuf, k1, k2] ()
          (startState [pBuf, k1, k2] mem pos) () ω h0 Heap.empty _
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
      rw [Heap.union_empty] at hin'
      obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
      dsimp only [Spec.toOSpec, Spec.withCost, dictDeleteSpec] at hpost
      obtain ⟨_, hpost⟩ := Assn.pure_mul_apply.mp hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨ms', hpost⟩ := hpost
      obtain ⟨⟨hargs, _, hwf_ms', hrel⟩, hms_a⟩ := Assn.pure_mul_apply.mp hpost
      have hbuf' : buf' = pBuf := (List.cons.inj hargs).1.symm; subst buf'
      cases ms' with
      | big _ => exact False.elim hrel
      | small dss' =>
        have hfull_pl := hfull.delete_preserves hwf_ms' hrel
        have hfb' : dss'.hdr.getD HDR_FALLBACK 0 = 0 := by rw [hrel]; exact hfb
        have hmem' : memSlice st'.mem pBuf (dictMemSize k) = dss'.toList :=
          memSlice_of_small_toAssn hk hwf_ms'.2 ⟨h1, h2, c1, c2, hd, rfl, rfl, hms_a, hgc⟩ hin'
        exact .cons_delete hfb_mem hproc hrun
          (ih st'.mem st'.pos dss' ((DictOp.delete k1 k2).eval ds).1 hfull_pl.1 hfb'
            (by rw [show dss'.hdr.getD HDR_POOLLEN 0 = dss.hdr.getD HDR_POOLLEN 0 from hfull_pl.2]
                simp only [List.length_cons] at hplen; omega)
            hrest_w hmem' (RunsO.wordsOk hrun hst_ok).1.2)
    | insert k1 k2 val =>
      obtain ⟨body, hproc, htri⟩ := SP.hInsert.priv isPriv
      set h0 := heapOfList pBuf dss.toList
      have hpl_lt : dictFindEntryVal (.small dss) k1 k2 = 0 →
          (DictMemState.small dss).hdr.getD HDR_POOLLEN 0 < k := by
        intro _; simp only [List.length_cons] at hplen; dsimp only [DictMemState.hdr]; omega
      have hpre : (((dictInsertSpec w).withCost fun x _ =>
          (if x.2.1.isFast then SP.K_ff + SP.K_inf
           else SP.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).pre
          (k, .small dss, k1, k2, val, BigInv w k) [pBuf, k1, k2, val]) h0
          ((if (DictMemState.small dss).isFast then SP.K_ff + SP.K_inf
            else SP.K_ps * ((DictMemState.small dss).hdr.getD HDR_POOLLEN 0 + 1)) + 160) := by
        refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
          (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
        dsimp only [dictInsertSpec]
        rw [Assn.iSup_apply]; refine ⟨pBuf, ?_⟩
        refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull.insert_pre k1 k2 val hpl_lt⟩, ?_⟩
        change dss.toAssn pBuf k _ 0
        rw [dss.toAssn_eq_list hwf pBuf]; exact assn_list_heapOfList pBuf _
      have hin0 : (h0.union Heap.empty).In mem := by
        rw [Heap.union_empty]
        exact heapOfList_in_of_memSlice (by rw [hlen]; exact hmem)
      have hok0 : h0.AddrOkO isPriv w := heapOfList_addrOkO_dictBuf hlen hpBuf
      have hst_ok : WordsOk w (startState [pBuf, k1, k2, val] mem pos) :=
        startState_wordsOk (by simp [hpBuf_lt, hop_w.1, hop_w.2.1, hop_w.2.2]) hmem_lt
      obtain ⟨o, st', ⟨⟩, c, h', c', hrun, hq, _, hin', _, _⟩ :=
        htri (k, .small dss, k1, k2, val, BigInv w k) [pBuf, k1, k2, val] ()
          (startState [pBuf, k1, k2, val] mem pos) () ω h0 Heap.empty _
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
      rw [Heap.union_empty] at hin'
      obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
      dsimp only [Spec.toOSpec, Spec.withCost, dictInsertSpec] at hpost
      obtain ⟨_, hpost⟩ := Assn.pure_mul_apply.mp hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
      rw [Assn.iSup_apply] at hpost; obtain ⟨ms', hpost⟩ := hpost
      obtain ⟨⟨hargs, _, hwf_ms', hrel⟩, hms_a⟩ := Assn.pure_mul_apply.mp hpost
      have hbuf' : buf' = pBuf := (List.cons.inj hargs).1.symm; subst buf'
      cases ms' with
      | big _ => exact False.elim hrel
      | small dss' =>
        have hfull_pl := hfull.insert_preserves hwf_ms' hpl_lt hrel
        have hfb' : dss'.hdr.getD HDR_FALLBACK 0 = 0 := by
          unfold DictInsertPost at hrel
          dsimp only at hrel
          split_ifs at hrel
          · rw [hrel]; exact hfb
          · rw [hrel]; exact (inv_getD_set_ne (by decide)).trans hfb
        have hmem' : memSlice st'.mem pBuf (dictMemSize k) = dss'.toList :=
          memSlice_of_small_toAssn hk hwf_ms'.2 ⟨h1, h2, c1, c2, hd, rfl, rfl, hms_a, hgc⟩ hin'
        exact .cons_insert hfb_mem hproc hrun
          (ih st'.mem st'.pos dss' ((DictOp.insert k1 k2 val).eval ds).1 hfull_pl.1 hfb'
            (by have := hfull_pl.2; dsimp only [DictMemState.hdr] at this
                simp only [List.length_cons] at hplen; omega)
            hrest_w hmem' (RunsO.wordsOk hrun hst_ok).1.2)

/-! ### 4. Fast-mode execution for big mode (`K0 ≤ k`) -/

private theorem dictOpsStayFast_big {ctx : TapeCtx} {pBuf outPtr : ℕ}
    (SP : DictProgramSpecsPriv ctx.w dictProgram dictIdx)
    (S : DictProgramSpecs ctx.w) (D : DictDetSpecs ctx.w)
    (hSff : S.K_ff = K_dictFindFast) (hSinf : S.K_inf = K_dictInsertNewFast)
    (hFE : Meets ctx.w dictProgram (dictIdx "dictFindEntry")
      ((dictFindEntrySpec ctx.w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (hg : ctx.Good)
    (hpBuf : pBuf + dictMemSize ctx.k ≤ 2 ^ ctx.w) (hout : outPtr < 2 ^ ctx.w)
    (hdisj : outPtr < pBuf ∨ pBuf + dictMemSize ctx.k ≤ outPtr)
    (hwords : ∀ op ∈ ctx.ops, DictOpWordsOk ctx.w op) :
    ∀ (rest : List DictOp) (i : ℕ) (mem : ℕ → ℕ) (pos : ℕ) (dbs : DictBigState) (ds : DictState),
      i ≤ ctx.ops.length →
      rest = ctx.ops.drop i →
      DictFullInv ctx.w ctx.k (.big dbs) ds →
      TapeCoupled ctx dbs (newInsKeys (ctx.ops.take i)).length pos →
      memSlice mem pBuf (dictMemSize ctx.k) = dbs.toList →
      (∀ a, mem a < 2 ^ ctx.w) →
      DictOpsStayFast ctx.w dictProgram (dictIdx "dictLookup") (dictIdx "dictDelete")
        (dictIdx "dictInsert") ctx.ω ctx.k pBuf outPtr rest mem pos := by
  set isPriv : ℕ → Bool := fun a => !dictBufPriv pBuf ctx.k outPtr a
  have hpBuf_lt : pBuf < 2 ^ ctx.w := by unfold dictMemSize at hpBuf; omega
  have pOps : dictOps1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have pDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hlk_proc : dictProgram.procs[dictIdx "dictLookup"]? =
      some (dictLookup (dictIdx "dictFindEntry")) :=
    pOps.get (n := "dictLookup") (b := fun i => dictLookup (i "dictFindEntry")) (by simp [dictOps1Mod])
  have hdel_proc : dictProgram.procs[dictIdx "dictDelete"]? =
      some (dictDelete (dictIdx "dictFindEntry")) :=
    pOps.get (n := "dictDelete") (b := fun i => dictDelete (i "dictFindEntry")) (by simp [dictOps1Mod])
  have hins_proc : dictProgram.procs[dictIdx "dictInsert"]? =
      some (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) :=
    pDrv.get (n := "dictInsert") (b := fun i => dictInsert (i "dictFindEntry") (i "dictInsertNewFast"))
      (by simp [dictDriverMod])
  intro rest
  induction rest with
  | nil =>
    intro i mem pos dbs ds _ _ _ hc hmem _
    exact .nil mem pos ((mem_add_hdr_of_big hg.hk hc.hbf.wf hmem).trans hc.hbf.hfb)
  | cons op rest ih =>
    intro i mem pos dbs ds hi hdrop hfull hc hmem hmem_lt
    have hi_lt : i < ctx.ops.length := by
      have hlen_drop : (ctx.ops.drop i).length = rest.length + 1 := by rw [← hdrop]; rfl
      rw [List.length_drop] at hlen_drop; omega
    have hop_eq : ctx.ops[i] = op := by
      have h1 : (ctx.ops.drop i)[0]'(by rw [← hdrop]; simp) = op := by simp [← hdrop]
      simpa [List.getElem_drop] using h1
    have hrest_drop : rest = ctx.ops.drop (i + 1) := by
      have h1 : ctx.ops.drop i = ctx.ops[i] :: ctx.ops.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      rw [← hdrop, hop_eq] at h1
      exact (List.cons.inj h1).2
    have hop_w : DictOpWordsOk ctx.w op := hwords op (hop_eq ▸ List.getElem_mem hi_lt)
    have hwf : dbs.WF ctx.k := hc.hbf.wf
    have hlen : dbs.toList.length = dictMemSize ctx.k := dbs.toList_length hg.hk hwf
    have hfb_mem : mem (pBuf + HDR_FALLBACK) = 0 :=
      (mem_add_hdr_of_big hg.hk hwf hmem).trans hc.hbf.hfb
    set t := (newInsKeys (ctx.ops.take i)).length
    cases op with
    | lookup k1 k2 =>
      obtain ⟨body, hproc, htri⟩ := SP.hLookup.priv isPriv
      rw [hlk_proc, Option.some.injEq] at hproc; subst hproc
      set outVal0 := mem outPtr
      set h0 := (heapOfList pBuf dbs.toList).union (Heap.single outPtr outVal0)
      have hd0 : (heapOfList pBuf dbs.toList).Disjoint (Heap.single outPtr outVal0) :=
        (Heap.disjoint_single_left.mpr (heapOfList_apply_none (by rw [hlen]; exact hdisj))).symm
      have hpre : (((dictLookupSpec ctx.w).withCost fun x _ =>
          (if x.2.1.isFast then SP.K_ff else SP.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100).pre
          (ctx.k, .big dbs, k1, k2, outVal0) [pBuf, k1, k2, outPtr]) h0
          ((if (DictMemState.big dbs).isFast then SP.K_ff
            else SP.K_ps * ((DictMemState.big dbs).hdr.getD HDR_POOLLEN 0 + 1)) + 100) := by
        refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
          (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
        dsimp only [dictLookupSpec]
        rw [Assn.iSup_apply]; refine ⟨pBuf, ?_⟩
        rw [Assn.iSup_apply]; refine ⟨outPtr, ?_⟩
        refine ⟨heapOfList pBuf dbs.toList, Heap.single outPtr outVal0, 0, 0, hd0, rfl,
          (add_zero 0).symm, ?_, ⟨rfl, rfl⟩⟩
        refine Assn.pure_mul_apply.mpr
          ⟨⟨rfl, hfull.toFindReady, hfull.findEntryVal_bound k1 k2⟩, ?_⟩
        change dbs.toAssn pBuf ctx.k _ 0
        rw [dbs.toAssn_eq_list hwf pBuf]; exact assn_list_heapOfList pBuf _
      have hin0 : (h0.union Heap.empty).In mem := by
        rw [Heap.union_empty]
        exact (Heap.in_union hd0).mpr
          ⟨heapOfList_in_of_memSlice (by rw [hlen]; exact hmem),
           fun a v hav => by
             simp only [Heap.single] at hav; split_ifs at hav with heq
             subst heq; exact Option.some.inj hav⟩
      have hok0 : h0.AddrOkO isPriv ctx.w :=
        Heap.addrOkO_union.mpr ⟨heapOfList_addrOkO_dictBuf hlen hpBuf, single_addrOkO_dictBuf hout⟩
      have hst_ok : WordsOk ctx.w (startState [pBuf, k1, k2, outPtr] mem pos) :=
        startState_wordsOk (by simp [hpBuf_lt, hop_w.1, hop_w.2, hout]) hmem_lt
      obtain ⟨o, st', ⟨⟩, c, _, _, hrunO, _, _, _, _, _⟩ :=
        htri (ctx.k, .big dbs, k1, k2, outVal0) [pBuf, k1, k2, outPtr] ()
          (startState [pBuf, k1, k2, outPtr] mem pos) () ctx.ω h0 Heap.empty _
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
      obtain ⟨_, _, _, _, dbs', hslice', hfull', hc'⟩ :=
        dictLookup_good_tape S hSff hg hfull (hc.hpos ▸ hc) hpBuf hdisj hout
          rfl hc.hpos hst_ok rfl hmem (runsO_priv_to_runs hrunO)
      have ht'_eq : t = (newInsKeys (ctx.ops.take (i + 1))).length := by
        rw [newInsKeys_take_succ ctx.ops hi_lt, hop_eq]
      exact .cons_lookup hfb_mem hlk_proc hrunO
        (ih (i + 1) st'.mem st'.pos dbs' ds (by omega) hrest_drop hfull'
          (ht'_eq ▸ hc') hslice' (RunsO.wordsOk hrunO hst_ok).1.2)
    | delete k1 k2 =>
      obtain ⟨body, hproc, htri⟩ := SP.hDelete.priv isPriv
      rw [hdel_proc, Option.some.injEq] at hproc; subst hproc
      set h0 := heapOfList pBuf dbs.toList
      have hpre : (((dictDeleteSpec ctx.w).withCost fun x _ =>
          (if x.2.1.isFast then SP.K_ff else SP.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90).pre
          (ctx.k, .big dbs, k1, k2) [pBuf, k1, k2]) h0
          ((if (DictMemState.big dbs).isFast then SP.K_ff
            else SP.K_ps * ((DictMemState.big dbs).hdr.getD HDR_POOLLEN 0 + 1)) + 90) := by
        refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
          (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
        dsimp only [dictDeleteSpec]
        rw [Assn.iSup_apply]; refine ⟨pBuf, ?_⟩
        refine Assn.pure_mul_apply.mpr
          ⟨⟨rfl, hfull.toFindReady, hfull.findEntryVal_bound k1 k2⟩, ?_⟩
        change dbs.toAssn pBuf ctx.k _ 0
        rw [dbs.toAssn_eq_list hwf pBuf]; exact assn_list_heapOfList pBuf _
      have hin0 : (h0.union Heap.empty).In mem := by
        rw [Heap.union_empty]
        exact heapOfList_in_of_memSlice (by rw [hlen]; exact hmem)
      have hok0 : h0.AddrOkO isPriv ctx.w := heapOfList_addrOkO_dictBuf hlen hpBuf
      have hst_ok : WordsOk ctx.w (startState [pBuf, k1, k2] mem pos) :=
        startState_wordsOk (by simp [hpBuf_lt, hop_w.1, hop_w.2]) hmem_lt
      obtain ⟨o, st', ⟨⟩, c, _, _, hrunO, _, _, _, _, _⟩ :=
        htri (ctx.k, .big dbs, k1, k2) [pBuf, k1, k2] ()
          (startState [pBuf, k1, k2] mem pos) () ctx.ω h0 Heap.empty _
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
      obtain ⟨_, _, _, dbs', hslice', hfull', hc'⟩ :=
        dictDelete_good_tape S hSff hg hfull (hc.hpos ▸ hc) hpBuf
          rfl hc.hpos hst_ok hmem (runsO_priv_to_runs hrunO)
      have ht'_eq : t = (newInsKeys (ctx.ops.take (i + 1))).length := by
        rw [newInsKeys_take_succ ctx.ops hi_lt, hop_eq]
      exact .cons_delete hfb_mem hdel_proc hrunO
        (ih (i + 1) st'.mem st'.pos dbs' ((DictOp.delete k1 k2).eval ds).1 (by omega) hrest_drop
          hfull' (ht'_eq ▸ hc') hslice' (RunsO.wordsOk hrunO hst_ok).1.2)
    | insert k1 k2 val =>
      obtain ⟨body, hproc, htri⟩ := SP.hInsert.priv isPriv
      rw [hins_proc, Option.some.injEq] at hproc; subst hproc
      have hpl_lt : dictFindEntryVal (.big dbs) k1 k2 = 0 →
          (DictMemState.big dbs).hdr.getD HDR_POOLLEN 0 < ctx.k := by
        intro _
        dsimp only [DictMemState.hdr]
        have hlen_le := newInsKeys_length_le (ctx.ops.take i)
        have htk_len : (ctx.ops.take i).length = i := List.length_take_of_le (by omega)
        have hops_le := hg.hops_len
        have hplen := hc.hplen
        omega
      set h0 := heapOfList pBuf dbs.toList
      have hpre : (((dictInsertSpec ctx.w).withCost fun x _ =>
          (if x.2.1.isFast then SP.K_ff + SP.K_inf
           else SP.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).pre
          (ctx.k, .big dbs, k1, k2, val, BigInv ctx.w ctx.k) [pBuf, k1, k2, val]) h0
          ((if (DictMemState.big dbs).isFast then SP.K_ff + SP.K_inf
            else SP.K_ps * ((DictMemState.big dbs).hdr.getD HDR_POOLLEN 0 + 1)) + 160) := by
        refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
          (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
        dsimp only [dictInsertSpec]
        rw [Assn.iSup_apply]; refine ⟨pBuf, ?_⟩
        refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull.insert_pre k1 k2 val hpl_lt⟩, ?_⟩
        change dbs.toAssn pBuf ctx.k _ 0
        rw [dbs.toAssn_eq_list hwf pBuf]; exact assn_list_heapOfList pBuf _
      have hin0 : (h0.union Heap.empty).In mem := by
        rw [Heap.union_empty]
        exact heapOfList_in_of_memSlice (by rw [hlen]; exact hmem)
      have hok0 : h0.AddrOkO isPriv ctx.w := heapOfList_addrOkO_dictBuf hlen hpBuf
      have hst_ok : WordsOk ctx.w (startState [pBuf, k1, k2, val] mem pos) :=
        startState_wordsOk (by simp [hpBuf_lt, hop_w.1, hop_w.2.1, hop_w.2.2]) hmem_lt
      obtain ⟨o, st', ⟨⟩, c, _, _, hrunO, _, _, _, _, _⟩ :=
        htri (ctx.k, .big dbs, k1, k2, val, BigInv ctx.w ctx.k) [pBuf, k1, k2, val] ()
          (startState [pBuf, k1, k2, val] mem pos) () ctx.ω h0 Heap.empty _
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
      have htk_eq : newInsKeys (ctx.ops.take i) = ctx.K.take t := newInsKeys_take_eq_take ctx.ops i
      have hnext : (k1, k2) ∈ ctx.K.take t ∨ ∃ ht : t < ctx.K.length, ctx.K[t] = (k1, k2) := by
        by_cases hm : (k1, k2) ∈ newInsKeys (ctx.ops.take i)
        · exact Or.inl (htk_eq ▸ hm)
        · right
          have hsucc := newInsKeys_take_succ ctx.ops hi_lt
          rw [hop_eq] at hsucc; dsimp only at hsucc; simp only [hm, ↓reduceIte] at hsucc
          obtain ⟨suf, hsuf⟩ := newInsKeys_take_prefix ctx.ops (i + 1)
          rw [hsucc] at hsuf
          have ht_lt : t < ctx.K.length := by
            change t < (newInsKeys ctx.ops).length; rw [hsuf]; simp [t]
          refine ⟨ht_lt, ?_⟩
          have h1 : (newInsKeys (ctx.ops.take i) ++ [(k1, k2)] ++ suf)[t]'(by rw [← hsuf]; exact ht_lt) =
              (k1, k2) := by
            rw [List.getElem_append_left (by simp [t]), List.getElem_append_right (by simp [t])]
            simp [t]
          change (newInsKeys ctx.ops)[t]'ht_lt = (k1, k2)
          simpa [hsuf] using h1
      obtain ⟨_, _, dbs', hslice', hfull', hc'⟩ :=
        dictInsert_good_tape S D hSff hSinf hFE hg hfull (hc.hpos ▸ hc) hnext hpBuf
          rfl hc.hpos hst_ok hmem (runsO_priv_to_runs hrunO)
      have ht'_eq : (if (k1, k2) ∈ ctx.K.take t then t else t + 1) =
          (newInsKeys (ctx.ops.take (i + 1))).length := by
        rw [newInsKeys_take_succ ctx.ops hi_lt, hop_eq]; dsimp only
        by_cases hm : (k1, k2) ∈ newInsKeys (ctx.ops.take i)
        · simp only [htk_eq ▸ hm, hm, ↓reduceIte]; rfl
        · simp only [htk_eq ▸ hm, hm, ↓reduceIte, List.length_append, List.length_singleton, t]
      exact .cons_insert hfb_mem hins_proc hrunO
        (ih (i + 1) st'.mem st'.pos dbs' ((DictOp.insert k1 k2 val).eval ds).1 (by omega) hrest_drop
          hfull' (ht'_eq ▸ hc') hslice' (RunsO.wordsOk hrunO hst_ok).1.2)

/-! ### 5. Discharging `DictProp56Hyp` for `dictProgram` and for any placing program -/

/-- Good-tape predicate for `DictProp56Hyp`: vacuously `True` in small mode (`k < K0`, where the
dictionary is deterministically fast with zero failure probability) and `ω ∉ DictBadEvent ... 0`
in big mode (`K0 ≤ k`). -/
def dictProp56Good (w k bWord : ℕ) (ops : List DictOp) (ω : ℕ → Bool) : Prop :=
  K0 ≤ k → ω ∉ DictBadEvent w k bWord ops 0

theorem dictProgram_prop56_prob (w k bWord : ℕ) (ops : List DictOp)
    (_hk1 : 1 ≤ k) (h4096 : 4096 < 2 ^ w) (_hmem : dictMemSize k < 2 ^ w)
    (hbig : K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w)
    (hops : ops.length ≤ k) (hwords : ∀ op ∈ ops, DictOpWordsOk w op) :
    coins {ω | ¬ dictProp56Good w k bWord ops ω} ≤ (C_dictFail : ENNReal) / (k : ENNReal) ^ 7 := by
  by_cases hk : K0 ≤ k
  · obtain ⟨hbw1, h2bw, hw3bw, hbkbw, _⟩ := hbig hk
    have hset : {ω | ¬ dictProp56Good w k bWord ops ω} = DictBadEvent w k bWord ops 0 := by
      ext ω; simp [dictProp56Good, hk]
    rw [hset]
    exact coins_dictBadEvent_le hk hbw1 (by omega) h2bw hw3bw hbkbw
      (dictOpsValid_of_dictOpWordsOk h4096 hwords) hops
  · have hset : {ω | ¬ dictProp56Good w k bWord ops ω} = ∅ := by
      ext ω; simp [dictProp56Good, hk]
    rw [hset, MeasureTheory.measure_empty]
    exact bot_le

theorem dictProgram_prop56_staysFast (w k bWord pBuf outPtr : ℕ) (ops : List DictOp)
    (mem : ℕ → ℕ) (pos : ℕ) (ω : ℕ → Bool)
    (hk1 : 1 ≤ k) (h4096 : 4096 < 2 ^ w) (hmem_w : dictMemSize k < 2 ^ w)
    (hpBuf : pBuf + dictMemSize k ≤ 2 ^ w) (hout : outPtr < 2 ^ w)
    (hdisj : outPtr < pBuf ∨ pBuf + dictMemSize k ≤ outPtr)
    (hbig : K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w)
    (hbw_w : bWord < 2 ^ w) (hops : ops.length ≤ k)
    (hwords : ∀ op ∈ ops, DictOpWordsOk w op)
    (hzero : ∀ a, pBuf ≤ a → a < pBuf + dictMemSize k → mem a = 0)
    (hmem_lt : ∀ a, mem a < 2 ^ w)
    (hgood : dictProp56Good w k bWord ops (fun i => ω (pos + i))) :
    DictAttemptStaysFast w dictProgram (dictIdx "dictCreate") (dictIdx "dictLookup")
      (dictIdx "dictDelete") (dictIdx "dictInsert") k bWord pBuf outPtr ops mem pos ω := by
  have hw2 : 2 < 2 ^ w := by omega
  set SP := dictProgram_specsPriv_uniform hw2
  set isPriv : ℕ → Bool := fun a => !dictBufPriv pBuf k outPtr a
  have hpBuf_lt : pBuf < 2 ^ w := by unfold dictMemSize at hpBuf; omega
  have hk_lt : k < 2 ^ w := by unfold dictMemSize at hmem_w; omega
  have hslice0 : memSlice mem pBuf (dictMemSize k) = List.replicate (dictMemSize k) 0 :=
    memSlice_replicate_zero hzero
  obtain ⟨body, hproc, htri⟩ := SP.hCreate.priv isPriv
  set h0 := heapOfList pBuf (List.replicate (dictMemSize k) 0)
  have hpre : (((dictCreateSpec w).withCost fun x _ => SP.K_cr * (x.1 + 1)).pre
      (k, bWord) [pBuf, k, bWord]) h0 (SP.K_cr * (k + 1)) := by
    refine ⟨h0, Heap.empty, 0, SP.K_cr * (k + 1), Heap.disjoint_empty_right _,
      (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [dictCreateSpec]
    rw [Assn.iSup_apply]
    refine ⟨pBuf, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk1, h4096, hmem_w, hbig⟩, assn_list_heapOfList pBuf _⟩⟩
  have hin0 : (h0.union Heap.empty).In mem := by
    rw [Heap.union_empty]
    exact heapOfList_in_of_memSlice (by simpa using hslice0)
  have hok0 : h0.AddrOkO isPriv w :=
    heapOfList_addrOkO_dictBuf List.length_replicate hpBuf
  have hst_ok : WordsOk w (startState [pBuf, k, bWord] mem pos) :=
    startState_wordsOk (by simp [hpBuf_lt, hk_lt, hbw_w]) hmem_lt
  obtain ⟨o, st₀, ⟨⟩, c₀, h', c', hrunO, hq, _, hin', _, _⟩ :=
    htri (k, bWord) [pBuf, k, bWord] ()
      (startState [pBuf, k, bWord] mem pos) () ω h0 Heap.empty (SP.K_cr * (k + 1))
      (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hpre⟩) (Heap.disjoint_empty_right _) hin0 hok0 hst_ok
  refine ⟨body, o, st₀, c₀, hproc, hrunO, ?_⟩
  have hmem_lt₀ : ∀ a, st₀.mem a < 2 ^ w := (RunsO.wordsOk hrunO hst_ok).1.2
  by_cases hk : K0 ≤ k
  · obtain ⟨hbw1, h2bw, hw3bw, hbkbw, h6bw⟩ := hbig hk
    have pOps : dictOps1Mod.Placed dictProgram dictIdx :=
      link_placed dictModules_nodup (by simp [dictModules])
    have hcr_proc : dictProgram.procs[dictIdx "dictCreate"]? =
        some (dictCreate (dictIdx "dictCreateBig")) :=
      pOps.get (n := "dictCreate") (b := fun i => dictCreate (i "dictCreateBig"))
        (by simp [dictOps1Mod])
    rw [hcr_proc, Option.some.injEq] at hproc; subst hproc
    obtain ⟨S, hScr, _, _, hSff, hSinf⟩ := dictProgram_specs_uniform hw2
    obtain ⟨D⟩ := dictDetSpecs hw2
    have hFE := dictFindEntry_meets_uniform hw2
    have hnotbad : ω ∉ DictBadEvent w k bWord ops pos :=
      (mem_dictBadEvent_iff_shift w k bWord ops pos ω).not.mpr (hgood hk)
    have hcr := dictCreate_good_tape S D hScr (st := startState [pBuf, k, bWord] mem pos)
      rfl hst_ok hk hops h4096 hmem_w hpBuf hbw1 h2bw hw3bw hbkbw h6bw
      hslice0 (by dsimp only [startState]; exact hnotbad) (runsO_priv_to_runs hrunO)
    set r := createBigPure ω pos w k bWord
    set ctx : TapeCtx :=
      { w := w, k := k, bWord := bWord, ops := ops, ω := ω,
        a1 := r.2.1, a2 := r.2.2.1, logp := r.2.2.2.1, P := r.2.2.2.2.1,
        hVals := r.2.2.2.2.2.1, hqVals := r.2.2.2.2.2.2.1, posStart := r.2.2.2.2.2.2.2 }
    obtain ⟨_, _, _, dbs, hslice_b, hfull_b, hc_b, hg⟩ := hcr
    exact dictOpsStayFast_big (ctx := ctx) SP S D hSff hSinf hFE hg hpBuf hout hdisj hwords
      ops 0 st₀.mem st₀.pos dbs DictState.empty (Nat.zero_le _) rfl hfull_b hc_b hslice_b hmem_lt₀
  · have hk_lt_K0 : k < K0 := by omega
    rw [Heap.union_empty] at hin'
    obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
    dsimp only [Spec.toOSpec, Spec.withCost, dictCreateSpec] at hpost
    obtain ⟨_, hpost⟩ := Assn.pure_mul_apply.mp hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨ms, hpost⟩ := hpost
    obtain ⟨⟨hargs, _, hpc⟩, hms_a⟩ := Assn.pure_mul_apply.mp hpost
    have hbuf' : buf' = pBuf := (List.cons.inj hargs).1.symm; subst buf'
    cases ms with
    | big _ => exact absurd hpc.1 (by omega)
    | small dss =>
      have hfull_s : DictFullInv w k (.small dss) DictState.empty :=
        DictFullInv.of_postCreate hk1 hmem_w hpc
      have hfb_s : dss.hdr.getD HDR_FALLBACK 0 = 0 := hpc.2.2.2.2.2.1
      have hplen_s : dss.hdr.getD HDR_POOLLEN 0 = 0 := hpc.2.2.2.2.2.2.1
      have hslice_s : memSlice st₀.mem pBuf (dictMemSize k) = dss.toList :=
        memSlice_of_small_toAssn hk_lt_K0 hpc.2.1 ⟨h1, h2, c1, c2, hd, rfl, rfl, hms_a, hgc⟩ hin'
      exact dictOpsStayFast_small SP hk1 hk_lt_K0 hmem_w hpBuf hout hdisj
        ops st₀.mem st₀.pos dss DictState.empty hfull_s hfb_s
        (by rw [hplen_s, zero_add]; exact hops) hwords hslice_s hmem_lt₀

/-- Discharges `DictProp56Hyp` for the standalone `dictProgram` at `dictIdx` with
`H.C_fail = C_dictFail`, uniformly in the word size `w`. -/
def dictProgram_prop56Hyp (w : ℕ) :
    { H : DictProp56Hyp w dictProgram (dictIdx "dictCreate") (dictIdx "dictLookup")
        (dictIdx "dictDelete") (dictIdx "dictInsert") //
      H.C_fail = C_dictFail } :=
  ⟨{ C_fail := C_dictFail
     DictGood := dictProp56Good w
     dictGood_prob := dictProgram_prop56_prob w
     dictGood_staysFast := dictProgram_prop56_staysFast w }, rfl⟩

/-- **Placed corollary of `dictProgram_prop56Hyp`**: discharges `DictProp56Hyp` with
`H.C_fail = C_dictFail` for any enclosing WordRAM program `p` and index map `idx` placing
`dictModules` (`∀ m ∈ dictModules, m.Placed p idx`). -/
def dictModules_prop56Hyp (w : ℕ) {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    { H : DictProp56Hyp w p (idx "dictCreate") (idx "dictLookup")
        (idx "dictDelete") (idx "dictInsert") //
      H.C_fail = C_dictFail } :=
  ⟨dictProp56Hyp_of_placed (dictProgram_prop56Hyp w).1 hplaced, (dictProgram_prop56Hyp w).2⟩

@[simp] theorem dictProgram_prop56Hyp_C_fail (w : ℕ) :
    (dictProgram_prop56Hyp w).1.C_fail = C_dictFail := rfl

@[simp] theorem dictModules_prop56Hyp_C_fail (w : ℕ) {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_prop56Hyp w hplaced).1.C_fail = C_dictFail := rfl

end Vizing.Dict
