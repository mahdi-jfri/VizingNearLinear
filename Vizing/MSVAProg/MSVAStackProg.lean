module

public import Vizing.MSVA.MSVASpec
public import Vizing.MSVAProg.TracePathProg
public import Vizing.MSVAProg.MSVAHelpers

/-!
# MSVA Fixed-Stride Stack Programs

This file implements and verifies the flat, fixed-stride stack operations used by Algorithm 5.3
(`MSVAStepProg.lean`, `MSVALoopProg.lean`):

* `msvaStackAssn`: separation-logic assertion owning the three flat stack arrays
  `stkMeta[6 * maxCap]`, `stkFan[fanCap * maxCap]`, `stkPath[pathCap * maxCap]` encoding a list
  `steps : List (StepRecord (Fin n) (Fin m))` (with all unused slots `r ≥ steps.length` zeroed).
* `pushFrameProg`: pushes `(candF, candP, truncLen, pivot, alpha, beta)` into stack slot `k` and
  zeroes `candF[0..fLen)` and `candP[0..pLen)`.
* `popFrameUnshiftProg`: pops top frame `r`, unshifts `P_r` then `F_r` in `col`, clears `visV`
  and `visE` for frame `r`, and zeroes stack slot `r`.
* `popFrameRestoreProg`: pops top frame `r`, unshifts `P_r` then `F_r`, clears `visV` and `visE`,
  copies `F_r` and `fullP_r` into zeroed `candF`/`candP`, writes `[fLen, pLen, pivot, alpha, beta]`
  into `out5[0..4]`, and zeroes stack slot `r`.
* `popFrameCleanOnlyProg`: pops top frame `r` without touching `col` (after `.done` augmentation),
  clearing `visV` and `visE` and zeroing stack slot `r`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### 1. Flat stack encoding and splitting lemmas -/

/-- Six metadata words stored for one committed step record:
`[fan.length, fullPath.length, truncLen, pivot, alpha, beta]`. -/
def frameMetaCells {n m : ℕ} (sr : StepRecord (Fin n) (Fin m)) : List ℕ :=
  [sr.fan.length, sr.fullPath.length, sr.truncLen, sr.pivot.val, sr.alpha, sr.beta]

@[simp, sep_len] theorem length_frameMetaCells {n m : ℕ} (sr : StepRecord (Fin n) (Fin m)) :
    (frameMetaCells sr).length = 6 := rfl

/-- Flat `6 * maxCap`-word metadata array for `steps` (`steps.length ≤ maxCap`). -/
def stackMetaList {n m : ℕ} (maxCap : ℕ) (steps : List (StepRecord (Fin n) (Fin m))) : List ℕ :=
  steps.flatMap frameMetaCells ++ List.replicate (6 * (maxCap - steps.length)) 0

/-- Flat `fanCap * maxCap`-word fan buffer array for `steps`. -/
def stackFanList {n m : ℕ} (fanCap maxCap : ℕ)
    (steps : List (StepRecord (Fin n) (Fin m))) : List ℕ :=
  (steps.flatMap fun sr => finPad fanCap sr.fan) ++
    List.replicate (fanCap * (maxCap - steps.length)) 0

/-- Flat `pathCap * maxCap`-word path buffer array for `steps`. -/
def stackPathList {n m : ℕ} (pathCap maxCap : ℕ)
    (steps : List (StepRecord (Fin n) (Fin m))) : List ℕ :=
  (steps.flatMap fun sr => finPad pathCap sr.fullPath) ++
    List.replicate (pathCap * (maxCap - steps.length)) 0

theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    ring

theorem length_stackMetaList {n m : ℕ} {maxCap : ℕ} {steps : List (StepRecord (Fin n) (Fin m))}
    (hle : steps.length ≤ maxCap) :
    (stackMetaList maxCap steps).length = 6 * maxCap := by
  unfold stackMetaList
  rw [List.length_append, length_flatMap_const _ _ 6 (fun _ _ => rfl), List.length_replicate]
  omega

theorem length_stackFanList {n m : ℕ} {fanCap maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))}
    (hle : steps.length ≤ maxCap) (hF : ∀ sr ∈ steps, sr.fan.length ≤ fanCap) :
    (stackFanList fanCap maxCap steps).length = fanCap * maxCap := by
  unfold stackFanList
  rw [List.length_append,
    length_flatMap_const _ _ fanCap (fun sr hsr => length_finPad (hF sr hsr)),
    List.length_replicate]
  have h1 : steps.length * fanCap + fanCap * (maxCap - steps.length) = fanCap * maxCap := by
    rw [Nat.mul_comm steps.length fanCap, ← Nat.mul_add, Nat.add_sub_of_le hle]
  exact h1

theorem length_stackPathList {n m : ℕ} {pathCap maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))}
    (hle : steps.length ≤ maxCap) (hP : ∀ sr ∈ steps, sr.fullPath.length ≤ pathCap) :
    (stackPathList pathCap maxCap steps).length = pathCap * maxCap := by
  unfold stackPathList
  rw [List.length_append,
    length_flatMap_const _ _ pathCap (fun sr hsr => length_finPad (hP sr hsr)),
    List.length_replicate]
  have h1 : steps.length * pathCap + pathCap * (maxCap - steps.length) = pathCap * maxCap := by
    rw [Nat.mul_comm steps.length pathCap, ← Nat.mul_add, Nat.add_sub_of_le hle]
  exact h1

theorem stackMetaList_nil {n m : ℕ} (maxCap : ℕ) :
    stackMetaList (n := n) (m := m) maxCap [] = List.replicate (6 * maxCap) 0 := by
  simp [stackMetaList]

theorem stackFanList_nil {n m : ℕ} (fanCap maxCap : ℕ) :
    stackFanList (n := n) (m := m) fanCap maxCap [] = List.replicate (fanCap * maxCap) 0 := by
  simp [stackFanList]

theorem stackPathList_nil {n m : ℕ} (pathCap maxCap : ℕ) :
    stackPathList (n := n) (m := m) pathCap maxCap [] = List.replicate (pathCap * maxCap) 0 := by
  simp [stackPathList]

/-- Split a `finPad cap xs` into its length-`k` prefix `finPad k (xs.take k)` and its drop. -/
theorem finPad_split_take {m : ℕ} {cap : ℕ} {xs : List (Fin m)} {k : ℕ}
    (hk : k ≤ xs.length) (hcap : xs.length ≤ cap) :
    finPad cap xs = finPad k (xs.take k) ++ (finPad cap xs).drop k := by
  have hpref : finPad k (xs.take k) = (finPad cap xs).take k := by
    have h1 : (finPad k (xs.take k)).length = k := length_finPad (by simp [hk])
    have h2 : ((finPad cap xs).take k).length = k := by
      rw [List.length_take, length_finPad hcap]; omega
    refine List.ext_getElem (by rw [h1, h2]) fun i hi₁ hi₂ => ?_
    have hik : i < k := by rw [h1] at hi₁; exact hi₁
    rw [finPad_getElem (by simp; omega) hi₁, List.getElem_take, List.getElem_take,
        finPad_getElem (by omega) (by rw [length_finPad hcap]; omega)]
  rw [hpref, List.take_append_drop]

/-- Combined separation-logic assertion owning the three flat stack arrays. -/
def msvaStackAssn {n m : ℕ} (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    (steps : List (StepRecord (Fin n) (Fin m))) : Assn :=
  Assn.list stkMetaP (stackMetaList maxCap steps) *
  Assn.list stkFanP (stackFanList fanCap maxCap steps) *
  Assn.list stkPathP (stackPathList pathCap maxCap steps)

theorem msvaStackAssn_nil {n m : ℕ} (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ) :
    msvaStackAssn (n := n) (m := m) stkMetaP stkFanP stkPathP fanCap pathCap maxCap [] =
      Assn.list stkMetaP (List.replicate (6 * maxCap) 0) *
      Assn.list stkFanP (List.replicate (fanCap * maxCap) 0) *
      Assn.list stkPathP (List.replicate (pathCap * maxCap) 0) := by
  simp [msvaStackAssn, stackMetaList_nil, stackFanList_nil, stackPathList_nil]

private theorem replicate_mul_succ (c r : ℕ) :
    List.replicate (c * (r + 1)) 0 = List.replicate c 0 ++ List.replicate (c * r) 0 := by
  rw [Nat.mul_succ, Nat.add_comm, List.replicate_add]

theorem stackMetaList_split_empty {n m : ℕ} {maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))} (hlt : steps.length < maxCap) :
    stackMetaList maxCap steps =
      steps.flatMap frameMetaCells ++
        (List.replicate 6 0 ++ List.replicate (6 * (maxCap - (steps.length + 1))) 0) := by
  unfold stackMetaList
  have hsub : maxCap - steps.length = (maxCap - (steps.length + 1)) + 1 := by omega
  rw [hsub, replicate_mul_succ]

theorem stackMetaList_split_push {n m : ℕ} {maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))} {sr : StepRecord (Fin n) (Fin m)}
    (_hlt : steps.length < maxCap) :
    stackMetaList maxCap (steps ++ [sr]) =
      steps.flatMap frameMetaCells ++
        (frameMetaCells sr ++ List.replicate (6 * (maxCap - (steps.length + 1))) 0) := by
  unfold stackMetaList
  simp only [List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton,
    List.append_assoc]

theorem stackFanList_split_empty {n m : ℕ} {fanCap maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))} (hlt : steps.length < maxCap) :
    stackFanList fanCap maxCap steps =
      (steps.flatMap fun sr => finPad fanCap sr.fan) ++
        (List.replicate fanCap 0 ++ List.replicate (fanCap * (maxCap - (steps.length + 1))) 0) := by
  unfold stackFanList
  have hsub : maxCap - steps.length = (maxCap - (steps.length + 1)) + 1 := by omega
  rw [hsub, replicate_mul_succ]

theorem stackFanList_split_push {n m : ℕ} {fanCap maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))} {sr : StepRecord (Fin n) (Fin m)}
    (_hlt : steps.length < maxCap) :
    stackFanList fanCap maxCap (steps ++ [sr]) =
      (steps.flatMap fun sr => finPad fanCap sr.fan) ++
        (finPad fanCap sr.fan ++ List.replicate (fanCap * (maxCap - (steps.length + 1))) 0) := by
  unfold stackFanList
  simp only [List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton,
    List.append_assoc]

theorem stackPathList_split_empty {n m : ℕ} {pathCap maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))} (hlt : steps.length < maxCap) :
    stackPathList pathCap maxCap steps =
      (steps.flatMap fun sr => finPad pathCap sr.fullPath) ++
        (List.replicate pathCap 0 ++ List.replicate (pathCap * (maxCap - (steps.length + 1))) 0) := by
  unfold stackPathList
  have hsub : maxCap - steps.length = (maxCap - (steps.length + 1)) + 1 := by omega
  rw [hsub, replicate_mul_succ]

theorem stackPathList_split_push {n m : ℕ} {pathCap maxCap : ℕ}
    {steps : List (StepRecord (Fin n) (Fin m))} {sr : StepRecord (Fin n) (Fin m)}
    (_hlt : steps.length < maxCap) :
    stackPathList pathCap maxCap (steps ++ [sr]) =
      (steps.flatMap fun sr => finPad pathCap sr.fullPath) ++
        (finPad pathCap sr.fullPath ++ List.replicate (pathCap * (maxCap - (steps.length + 1))) 0) := by
  unfold stackPathList
  simp only [List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton,
    List.append_assoc]

/-- Helper for splitting `Assn.list p (a ++ b ++ c)` cleanly via `sep_apply`. -/
theorem assn_list_split3 (p : ℕ) (a b c : List ℕ) :
    Assn.list p (a ++ (b ++ c)) =
      Assn.list p a * Assn.list (p + a.length) b * Assn.list (p + a.length + b.length) c := by
  rw [Assn.list_append, Assn.list_append, mul_assoc]

/-- Six consecutive points-to cells equal `Assn.list p [a0, a1, a2, a3, a4, a5]`. -/
theorem assn_list_six (p a0 a1 a2 a3 a4 a5 : ℕ) :
    Assn.list p [a0, a1, a2, a3, a4, a5] =
      (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) *
      ((p + 3) ↦ a3) * ((p + 4) ↦ a4) * ((p + 5) ↦ a5) := by
  simp only [Assn.list, mul_one, mul_assoc]

/-- Helper: `Assn.list p (List.replicate 6 0)` as six zeroed points-to cells. -/
theorem assn_list_six_zero (p : ℕ) :
    Assn.list p (List.replicate 6 0) =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) *
      ((p + 3) ↦ 0) * ((p + 4) ↦ 0) * ((p + 5) ↦ 0) :=
  assn_list_six p 0 0 0 0 0 0

/-- Split `msvaStackAssn` to expose empty slot `steps.length` (`steps.length < maxCap`). -/
theorem msvaStackAssn_split_empty {n m : ℕ}
    (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    {steps : List (StepRecord (Fin n) (Fin m))}
    (hlt : steps.length < maxCap)
    (hF : ∀ sr ∈ steps, sr.fan.length ≤ fanCap)
    (hP : ∀ sr ∈ steps, sr.fullPath.length ≤ pathCap) :
    msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps =
      (Assn.list stkMetaP (steps.flatMap frameMetaCells) *
       Assn.list (stkMetaP + 6 * steps.length + 6) (List.replicate (6 * (maxCap - (steps.length + 1))) 0) *
       Assn.list stkFanP (steps.flatMap fun sr => finPad fanCap sr.fan) *
       Assn.list (stkFanP + steps.length * fanCap + fanCap) (List.replicate (fanCap * (maxCap - (steps.length + 1))) 0) *
       Assn.list stkPathP (steps.flatMap fun sr => finPad pathCap sr.fullPath) *
       Assn.list (stkPathP + steps.length * pathCap + pathCap) (List.replicate (pathCap * (maxCap - (steps.length + 1))) 0)) *
      (((stkMetaP + 6 * steps.length) ↦ 0) * ((stkMetaP + 6 * steps.length + 1) ↦ 0) *
       ((stkMetaP + 6 * steps.length + 2) ↦ 0) * ((stkMetaP + 6 * steps.length + 3) ↦ 0) *
       ((stkMetaP + 6 * steps.length + 4) ↦ 0) * ((stkMetaP + 6 * steps.length + 5) ↦ 0) *
       Assn.list (stkFanP + steps.length * fanCap) (List.replicate fanCap 0) *
       Assn.list (stkPathP + steps.length * pathCap) (List.replicate pathCap 0)) := by
  have hm_len : (steps.flatMap frameMetaCells).length = 6 * steps.length := by
    rw [length_flatMap_const _ _ 6 (fun _ _ => rfl), Nat.mul_comm]
  have hf_len : (steps.flatMap fun sr => finPad fanCap sr.fan).length = steps.length * fanCap :=
    length_flatMap_const _ _ fanCap (fun sr hsr => length_finPad (hF sr hsr))
  have hp_len : (steps.flatMap fun sr => finPad pathCap sr.fullPath).length = steps.length * pathCap :=
    length_flatMap_const _ _ pathCap (fun sr hsr => length_finPad (hP sr hsr))
  unfold msvaStackAssn
  rw [stackMetaList_split_empty hlt, stackFanList_split_empty hlt, stackPathList_split_empty hlt,
      assn_list_split3, assn_list_split3, assn_list_split3,
      hm_len, hf_len, hp_len, List.length_replicate, List.length_replicate, List.length_replicate,
      assn_list_six_zero]
  ac_rfl

/-- Split `msvaStackAssn` on `steps ++ [sr]` to expose top slot `steps.length`. -/
theorem msvaStackAssn_split_push {n m : ℕ}
    (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    {steps : List (StepRecord (Fin n) (Fin m))} {sr : StepRecord (Fin n) (Fin m)}
    (hlt : steps.length < maxCap)
    (hF : ∀ r ∈ steps, r.fan.length ≤ fanCap)
    (hP : ∀ r ∈ steps, r.fullPath.length ≤ pathCap)
    (hsrF : sr.fan.length ≤ fanCap) (hsrP : sr.fullPath.length ≤ pathCap) :
    msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps ++ [sr]) =
      (Assn.list stkMetaP (steps.flatMap frameMetaCells) *
       Assn.list (stkMetaP + 6 * steps.length + 6) (List.replicate (6 * (maxCap - (steps.length + 1))) 0) *
       Assn.list stkFanP (steps.flatMap fun r => finPad fanCap r.fan) *
       Assn.list (stkFanP + steps.length * fanCap + fanCap) (List.replicate (fanCap * (maxCap - (steps.length + 1))) 0) *
       Assn.list stkPathP (steps.flatMap fun r => finPad pathCap r.fullPath) *
       Assn.list (stkPathP + steps.length * pathCap + pathCap) (List.replicate (pathCap * (maxCap - (steps.length + 1))) 0)) *
      (((stkMetaP + 6 * steps.length) ↦ sr.fan.length) *
       ((stkMetaP + 6 * steps.length + 1) ↦ sr.fullPath.length) *
       ((stkMetaP + 6 * steps.length + 2) ↦ sr.truncLen) *
       ((stkMetaP + 6 * steps.length + 3) ↦ sr.pivot.val) *
       ((stkMetaP + 6 * steps.length + 4) ↦ sr.alpha) *
       ((stkMetaP + 6 * steps.length + 5) ↦ sr.beta) *
       Assn.list (stkFanP + steps.length * fanCap) (finPad fanCap sr.fan) *
       Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath)) := by
  have hm_len : (steps.flatMap frameMetaCells).length = 6 * steps.length := by
    rw [length_flatMap_const _ _ 6 (fun _ _ => rfl), Nat.mul_comm]
  have hf_len : (steps.flatMap fun r => finPad fanCap r.fan).length = steps.length * fanCap :=
    length_flatMap_const _ _ fanCap (fun r hr => length_finPad (hF r hr))
  have hp_len : (steps.flatMap fun r => finPad pathCap r.fullPath).length = steps.length * pathCap :=
    length_flatMap_const _ _ pathCap (fun r hr => length_finPad (hP r hr))
  unfold msvaStackAssn
  rw [stackMetaList_split_push hlt, stackFanList_split_push hlt, stackPathList_split_push hlt,
      assn_list_split3, assn_list_split3, assn_list_split3,
      hm_len, hf_len, hp_len, length_frameMetaCells, length_finPad hsrF, length_finPad hsrP,
      frameMetaCells, assn_list_six]
  ac_rfl

/-- Untouched prefix/suffix atoms of `msvaStackAssn` around slot `steps.length`. -/
private def stackRestAssn {n m : ℕ} (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    (steps : List (StepRecord (Fin n) (Fin m))) : Assn :=
  Assn.list stkMetaP (steps.flatMap frameMetaCells) *
  Assn.list (stkMetaP + 6 * steps.length + 6) (List.replicate (6 * (maxCap - (steps.length + 1))) 0) *
  Assn.list stkFanP (steps.flatMap fun sr => finPad fanCap sr.fan) *
  Assn.list (stkFanP + steps.length * fanCap + fanCap) (List.replicate (fanCap * (maxCap - (steps.length + 1))) 0) *
  Assn.list stkPathP (steps.flatMap fun sr => finPad pathCap sr.fullPath) *
  Assn.list (stkPathP + steps.length * pathCap + pathCap) (List.replicate (pathCap * (maxCap - (steps.length + 1))) 0)

private theorem msvaStackAssn_split_empty_rest {n m : ℕ}
    (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    {steps : List (StepRecord (Fin n) (Fin m))}
    (hlt : steps.length < maxCap)
    (hF : ∀ sr ∈ steps, sr.fan.length ≤ fanCap)
    (hP : ∀ sr ∈ steps, sr.fullPath.length ≤ pathCap) :
    msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps =
      stackRestAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps *
      (((stkMetaP + 6 * steps.length) ↦ 0) * ((stkMetaP + 6 * steps.length + 1) ↦ 0) *
       ((stkMetaP + 6 * steps.length + 2) ↦ 0) * ((stkMetaP + 6 * steps.length + 3) ↦ 0) *
       ((stkMetaP + 6 * steps.length + 4) ↦ 0) * ((stkMetaP + 6 * steps.length + 5) ↦ 0) *
       Assn.list (stkFanP + steps.length * fanCap) (List.replicate fanCap 0) *
       Assn.list (stkPathP + steps.length * pathCap) (List.replicate pathCap 0)) :=
  msvaStackAssn_split_empty stkMetaP stkFanP stkPathP fanCap pathCap maxCap hlt hF hP

private theorem msvaStackAssn_split_push_rest {n m : ℕ}
    (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    {steps : List (StepRecord (Fin n) (Fin m))} {sr : StepRecord (Fin n) (Fin m)}
    (hlt : steps.length < maxCap)
    (hF : ∀ r ∈ steps, r.fan.length ≤ fanCap)
    (hP : ∀ r ∈ steps, r.fullPath.length ≤ pathCap)
    (hsrF : sr.fan.length ≤ fanCap) (hsrP : sr.fullPath.length ≤ pathCap) :
    msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps ++ [sr]) =
      stackRestAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps *
      (((stkMetaP + 6 * steps.length) ↦ sr.fan.length) *
       ((stkMetaP + 6 * steps.length + 1) ↦ sr.fullPath.length) *
       ((stkMetaP + 6 * steps.length + 2) ↦ sr.truncLen) *
       ((stkMetaP + 6 * steps.length + 3) ↦ sr.pivot.val) *
       ((stkMetaP + 6 * steps.length + 4) ↦ sr.alpha) *
       ((stkMetaP + 6 * steps.length + 5) ↦ sr.beta) *
       Assn.list (stkFanP + steps.length * fanCap) (finPad fanCap sr.fan) *
       Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath)) :=
  msvaStackAssn_split_push stkMetaP stkFanP stkPathP fanCap pathCap maxCap hlt hF hP hsrF hsrP

/-- Unified amortized rollback potential per stack frame: covers all three pop operations. -/
def frameRbCost (fanCap pathCap : ℕ) : ℕ :=
  240 * fanCap + 200 * pathCap + 540

private theorem frameRbCost_eq (fanCap pathCap : ℕ) :
    frameRbCost fanCap pathCap = 240 * fanCap + 200 * pathCap + 540 := rfl

/-- Cost of `pushFrameProg`. -/
def pushFrameCost (fanCap pathCap : ℕ) : ℕ :=
  90 * fanCap + 90 * pathCap + 260

/-! ### 2. `pushFrameProg` -/

/-- Push candidate `(candF, candP, truncLen, pivot, alpha, beta)` into stack slot `k`
and zero `candF[0..fLen)` and `candP[0..pLen)`. -/
wram_def pushFrameProg (copyP zeroP : ℕ)
    (stkMeta, stkFan, stkPath, fanCap, pathCap, k, candF, candP,
      fLen, pLen, truncLen, pivot, alpha, beta) {
  mPtr := stkMeta + 6 * k
  mem[mPtr] := fLen
  mem[mPtr + 1] := pLen
  mem[mPtr + 2] := truncLen
  mem[mPtr + 3] := pivot
  mem[mPtr + 4] := alpha
  mem[mPtr + 5] := beta
  fPtr := stkFan + k * fanCap
  pPtr := stkPath + k * pathCap
  r := copyP(fPtr, candF, fLen)
  r := zeroP(candF, 0, fLen)
  r := copyP(pPtr, candP, pLen)
  r := zeroP(candP, 0, pLen)
  return 0
}

structure PushFrameArg where
  n : ℕ
  m : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  steps : List (StepRecord (Fin n) (Fin m))
  sr : StepRecord (Fin n) (Fin m)

def pushFrameSpec (w : ℕ) : Spec PushFrameArg where
  pre := fun a args =>
    ⨆ (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ) (candFP : ℕ) (candPP : ℕ),
      ⌜args = [stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap, a.steps.length,
          candFP, candPP, a.sr.fan.length, a.sr.fullPath.length, a.sr.truncLen,
          a.sr.pivot.val, a.sr.alpha, a.sr.beta] ∧
        a.steps.length < a.maxCap ∧
        (∀ r ∈ a.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.steps, r.fullPath.length ≤ a.pathCap) ∧
        a.sr.fan.length ≤ a.fanCap ∧ a.sr.fullPath.length ≤ a.pathCap ∧
        1 ≤ a.fanCap ∧ 1 ≤ a.pathCap ∧ 6 < 2 ^ w⌝ *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.steps *
      Assn.list candFP (finPad a.fanCap a.sr.fan) *
      Assn.list candPP (finPad a.pathCap a.sr.fullPath)
  post := fun a args r =>
    ⨆ (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ) (candFP : ℕ) (candPP : ℕ),
      ⌜args = [stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap, a.steps.length,
          candFP, candPP, a.sr.fan.length, a.sr.fullPath.length, a.sr.truncLen,
          a.sr.pivot.val, a.sr.alpha, a.sr.beta] ∧ r = 0⌝ *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap (a.steps ++ [a.sr]) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0)

private theorem pushFrameProg_omeets {w : ℕ} {p : Program} {f copyP zeroP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (pushFrameProg copyP zeroP))
    (hcopy : OMeets (Oracle.priv isPriv) w p copyP
      (((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((pushFrameSpec w).withCost fun a _ => pushFrameCost a.fanCap a.pathCap).toOSpec Unit) := by
  sep_enter ⟨n, m, fanCap, pathCap, maxCap, steps, sr⟩
    with hlt hF hP hsrF hsrP hfc1 hpc1 hw
  have hstack_eq := msvaStackAssn_split_empty stkMetaP stkFanP stkPathP fanCap pathCap maxCap hlt hF hP
  have hstack_post := msvaStackAssn_split_push stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP hsrF hsrP
  sep_apply hstack_eq
  sep_words
  have hFpad : (finPad fanCap sr.fan).length = fanCap := length_finPad hsrF
  have hPpad : (finPad pathCap sr.fullPath).length = pathCap := length_finPad hsrP
  have hFrep : (List.replicate fanCap 0).length = fanCap := List.length_replicate
  have hPrep : (List.replicate pathCap 0).length = pathCap := List.length_replicate
  have hcopyF : copyPrefixList (List.replicate fanCap 0) (finPad fanCap sr.fan) sr.fan.length =
      finPad fanCap sr.fan := copyPrefixList_finPad hsrF hsrF
  have hzeroF : zeroSliceList (finPad fanCap sr.fan) 0 sr.fan.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all hsrF
  have hcopyP : copyPrefixList (List.replicate pathCap 0) (finPad pathCap sr.fullPath) sr.fullPath.length =
      finPad pathCap sr.fullPath := copyPrefixList_finPad hsrP hsrP
  have hzeroP : zeroSliceList (finPad pathCap sr.fullPath) 0 sr.fullPath.length =
      List.replicate pathCap 0 := zeroSliceList_finPad_all hsrP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (List.replicate fanCap 0, finPad fanCap sr.fan, sr.fan.length)
  sep_step from (finPad fanCap sr.fan, 0, sr.fan.length)
  sep_step from (List.replicate pathCap 0, finPad pathCap sr.fullPath, sr.fullPath.length)
  sep_step from (finPad pathCap sr.fullPath, 0, sr.fullPath.length)
  sep_apply (congrArg (Assn.list (stkFanP + steps.length * fanCap)) hcopyF)
  sep_apply (congrArg (Assn.list candFP) hzeroF)
  sep_apply (congrArg (Assn.list (stkPathP + steps.length * pathCap)) hcopyP)
  sep_apply (congrArg (Assn.list candPP) hzeroP)
  sep_apply hstack_post.symm
  sep_run
  unfold pushFrameCost; omega

theorem pushFrameProg_meetsPriv {w : ℕ} {p : Program} {f copyP zeroP : ℕ}
    (hp : p.procs[f]? = some (pushFrameProg copyP zeroP))
    (hcopy : MeetsPriv w p copyP ((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPriv w p f ((pushFrameSpec w).withCost fun a _ => pushFrameCost a.fanCap a.pathCap) :=
  fun isPriv => pushFrameProg_omeets isPriv hp (hcopy isPriv) (hzero isPriv)

theorem pushFrameProg_meets {w : ℕ} {p : Program} {f copyP zeroP : ℕ}
    (hp : p.procs[f]? = some (pushFrameProg copyP zeroP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    Meets w p f ((pushFrameSpec w).withCost fun a _ => pushFrameCost a.fanCap a.pathCap) :=
  meets_iff_omeets_none.mpr <|
    pushFrameProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcopy)
      (meets_iff_omeets_none.mp hzero)

/-! ### 3. `popFrameUnshiftProg` -/

/-- Pop top frame `r`: unshift `P_r` then `F_r` in `col`, clear `visV` and `visE` on frame `r`,
and zero stack slot `r`. -/
wram_def popFrameUnshiftProg (unshiftP markFVP markPEP zeroP : ℕ)
    (edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, r) {
  mPtr := stkMeta + 6 * r
  fLen := mem[mPtr]
  pLen := mem[mPtr + 1]
  truncLen := mem[mPtr + 2]
  pivot := mem[mPtr + 3]
  fPtr := stkFan + r * fanCap
  pPtr := stkPath + r * pathCap
  z := unshiftP(col, pPtr, truncLen)
  z := unshiftP(col, fPtr, fLen)
  z := markFVP(edges, visV, fPtr, fLen, pivot, 0)
  z := markPEP(visE, pPtr, truncLen, 0)
  mem[mPtr] := 0
  mem[mPtr + 1] := 0
  mem[mPtr + 2] := 0
  mem[mPtr + 3] := 0
  mem[mPtr + 4] := 0
  mem[mPtr + 5] := 0
  z := zeroP(fPtr, 0, fLen)
  z := zeroP(pPtr, 0, pLen)
  return 0
}

structure PopFrameArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  steps : List (StepRecord (Fin n) (Fin es.length))
  sr : StepRecord (Fin n) (Fin es.length)
  ψ : Fin es.length → Option ℕ
  visV : Fin n → Option ℕ
  visE : Fin es.length → Option ℕ

def popFrameUnshiftSpec (w : ℕ) : Spec PopFrameArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧
        a.steps.length < a.maxCap ∧
        (∀ r ∈ a.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.steps, r.fullPath.length ≤ a.pathCap) ∧
        1 ≤ a.sr.fan.length ∧ a.sr.fan.length ≤ a.fanCap ∧
        1 ≤ a.sr.truncLen ∧ a.sr.truncLen ≤ a.sr.fullPath.length ∧
        a.sr.fullPath.length ≤ a.pathCap ∧
        a.sr.path = a.sr.fullPath.take a.sr.truncLen ∧
        a.sr.fan.Nodup ∧ a.sr.path.Nodup ∧
        (∀ e ∈ a.sr.fan, a.sr.pivot ∈ G.ends e) ∧
        (∀ e : Fin a.es.length, a.ψ e ≠ some 0) ∧
        (∀ e : Fin a.es.length, shift a.ψ a.sr.path.reverse e ≠ some 0) ∧
        6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList a.ψ) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap (a.steps ++ [a.sr])
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let ψ' := shift (shift a.ψ a.sr.path.reverse) a.sr.fan.reverse
    let visV' := markVerts a.visV (a.sr.pivot :: fanLeaves G a.sr.pivot a.sr.fan) none
    let visE' := markEdges a.visE a.sr.path.tail.dropLast none
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList ψ') *
      Assn.list visVP (visVList visV') *
      Assn.list visEP (visEList visE') *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.steps

attribute [local irreducible] stackRestAssn frameRbCost in
private theorem popFrameUnshiftProg_omeets {w : ℕ} {p : Program}
    {f unshiftP markFVP markPEP zeroP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (popFrameUnshiftProg unshiftP markFVP markPEP zeroP))
    (hunshift : OMeets (Oracle.priv isPriv) w p unshiftP
      (((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30).toOSpec Unit))
    (hmarkFV : OMeets (Oracle.priv isPriv) w p markFVP
      (((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55).toOSpec Unit))
    (hmarkPE : OMeets (Oracle.priv isPriv) w p markPEP
      (((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((popFrameUnshiftSpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, fanCap, pathCap, maxCap, steps, sr, ψ, visV, visE⟩
    with hlt hF hP hsrF1 hsrF htr1 htrP hsrP hpathEq hndF hndP hFinc hψ0 hψ1 hw
  have hstack_eq := msvaStackAssn_split_push_rest stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP hsrF hsrP
  have hstack_post := msvaStackAssn_split_empty_rest stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP
  sep_apply hstack_eq
  sep_words
  have hPsplit : Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath) =
      Assn.list (stkPathP + steps.length * pathCap) (finPad sr.truncLen sr.path) *
      Assn.list (stkPathP + steps.length * pathCap + sr.truncLen) ((finPad pathCap sr.fullPath).drop sr.truncLen) := by
    conv_lhs => rw [finPad_split_take htrP hsrP]
    rw [Assn.list_append, length_finPad (by simp [htrP]), ← hpathEq]
  have hPlen_eq : sr.path.length = sr.truncLen := by rw [hpathEq]; simp; wr_omega
  have hFne : sr.fan ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hPne : sr.path ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hFpad : (finPad fanCap sr.fan).length = fanCap := length_finPad hsrF
  have hPpad : (finPad pathCap sr.fullPath).length = pathCap := length_finPad hsrP
  have hPtr_pad : (finPad sr.truncLen sr.path).length = sr.truncLen := length_finPad (by wr_omega)
  sep_apply hPsplit
  sep_step; subst hmPtr
  sep_step; sep_step; sep_step; sep_step
  sep_step; subst hfPtr
  sep_step; subst hpPtr
  sep_step from ⟨es.length, ψ, sr.path, sr.truncLen⟩
  sep_step from ⟨es.length, shift ψ sr.path.reverse, sr.fan, fanCap⟩
  sep_step from ⟨n, es, hloop, visV, sr.fan, fanCap, sr.pivot, 0⟩
  sep_step from ⟨es.length, visE, sr.path, sr.truncLen, 0⟩
  have hPjoin :
      Assn.list (stkPathP + steps.length * pathCap) (finPad sr.truncLen sr.path) *
      Assn.list (stkPathP + steps.length * pathCap + sr.truncLen) ((finPad pathCap sr.fullPath).drop sr.truncLen) =
      Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath) := hPsplit.symm
  sep_apply hPjoin
  have hzeroF : zeroSliceList (finPad fanCap sr.fan) 0 sr.fan.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all hsrF
  have hzeroP : zeroSliceList (finPad pathCap sr.fullPath) 0 sr.fullPath.length =
      List.replicate pathCap 0 := zeroSliceList_finPad_all hsrP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (finPad fanCap sr.fan, 0, sr.fan.length)
  sep_step from (finPad pathCap sr.fullPath, 0, sr.fullPath.length)
  sep_apply (congrArg (Assn.list (stkFanP + steps.length * fanCap)) hzeroF)
  sep_apply (congrArg (Assn.list (stkPathP + steps.length * pathCap)) hzeroP)
  sep_apply hstack_post.symm
  sep_run
  have hcr := frameRbCost_eq fanCap pathCap
  wr_omega

theorem popFrameUnshiftProg_meetsPriv {w : ℕ} {p : Program}
    {f unshiftP markFVP markPEP zeroP : ℕ}
    (hp : p.procs[f]? = some (popFrameUnshiftProg unshiftP markFVP markPEP zeroP))
    (hunshift : MeetsPriv w p unshiftP ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30))
    (hmarkFV : MeetsPriv w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkPE : MeetsPriv w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPriv w p f ((popFrameUnshiftSpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap) :=
  fun isPriv => popFrameUnshiftProg_omeets isPriv hp (hunshift isPriv) (hmarkFV isPriv)
    (hmarkPE isPriv) (hzero isPriv)

theorem popFrameUnshiftProg_meets {w : ℕ} {p : Program}
    {f unshiftP markFVP markPEP zeroP : ℕ}
    (hp : p.procs[f]? = some (popFrameUnshiftProg unshiftP markFVP markPEP zeroP))
    (hunshift : Meets w p unshiftP ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30))
    (hmarkFV : Meets w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkPE : Meets w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    Meets w p f ((popFrameUnshiftSpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap) :=
  meets_iff_omeets_none.mpr <|
    popFrameUnshiftProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hunshift)
      (meets_iff_omeets_none.mp hmarkFV) (meets_iff_omeets_none.mp hmarkPE)
      (meets_iff_omeets_none.mp hzero)

/-! ### 4. `popFrameRestoreProg` -/

/-- Pop top frame `r`, unshift `P_r` then `F_r`, clear `visV`/`visE`, copy `F_r` and `fullP_r`
into zeroed `candF`/`candP`, write `[fLen, pLen, pivot, alpha, beta]` into `out5[0..4]`,
and zero stack slot `r`. -/
wram_def popFrameRestoreProg (unshiftP markFVP markPEP copyP zeroP : ℕ)
    (edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, r, candF, candP, out5) {
  mPtr := stkMeta + 6 * r
  fLen := mem[mPtr]
  pLen := mem[mPtr + 1]
  truncLen := mem[mPtr + 2]
  pivot := mem[mPtr + 3]
  alpha := mem[mPtr + 4]
  beta := mem[mPtr + 5]
  fPtr := stkFan + r * fanCap
  pPtr := stkPath + r * pathCap
  z := unshiftP(col, pPtr, truncLen)
  z := unshiftP(col, fPtr, fLen)
  z := markFVP(edges, visV, fPtr, fLen, pivot, 0)
  z := markPEP(visE, pPtr, truncLen, 0)
  z := copyP(candF, fPtr, fLen)
  z := copyP(candP, pPtr, pLen)
  mem[out5] := fLen
  mem[out5 + 1] := pLen
  mem[out5 + 2] := pivot
  mem[out5 + 3] := alpha
  mem[out5 + 4] := beta
  mem[mPtr] := 0
  mem[mPtr + 1] := 0
  mem[mPtr + 2] := 0
  mem[mPtr + 3] := 0
  mem[mPtr + 4] := 0
  mem[mPtr + 5] := 0
  z := zeroP(fPtr, 0, fLen)
  z := zeroP(pPtr, 0, pLen)
  return 0
}

structure PopFrameRestoreArg where
  base : PopFrameArg
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ
  o4 : ℕ

def popFrameRestoreSpec (w : ℕ) : Spec PopFrameRestoreArg where
  pre := fun a args =>
    let b := a.base
    let G := EdgeGraph.ofEdgeList b.es b.hloop
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (outP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          b.fanCap, b.pathCap, b.steps.length, candFP, candPP, outP] ∧
        b.steps.length < b.maxCap ∧
        (∀ r ∈ b.steps, r.fan.length ≤ b.fanCap) ∧
        (∀ r ∈ b.steps, r.fullPath.length ≤ b.pathCap) ∧
        1 ≤ b.sr.fan.length ∧ b.sr.fan.length ≤ b.fanCap ∧
        1 ≤ b.sr.truncLen ∧ b.sr.truncLen ≤ b.sr.fullPath.length ∧
        b.sr.fullPath.length ≤ b.pathCap ∧
        b.sr.path = b.sr.fullPath.take b.sr.truncLen ∧
        b.sr.fan.Nodup ∧ b.sr.path.Nodup ∧
        (∀ e ∈ b.sr.fan, b.sr.pivot ∈ G.ends e) ∧
        (∀ e : Fin b.es.length, b.ψ e ≠ some 0) ∧
        (∀ e : Fin b.es.length, shift b.ψ b.sr.path.reverse e ≠ some 0) ∧
        6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges b.es)) *
      Assn.list colP (colList b.ψ) *
      Assn.list visVP (visVList b.visV) *
      Assn.list visEP (visEList b.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP b.fanCap b.pathCap b.maxCap (b.steps ++ [b.sr]) *
      Assn.list candFP (List.replicate b.fanCap 0) *
      Assn.list candPP (List.replicate b.pathCap 0) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2) *
      ((outP + 3) ↦ a.o3) * ((outP + 4) ↦ a.o4)
  post := fun a args r =>
    let b := a.base
    let G := EdgeGraph.ofEdgeList b.es b.hloop
    let ψ' := shift (shift b.ψ b.sr.path.reverse) b.sr.fan.reverse
    let visV' := markVerts b.visV (b.sr.pivot :: fanLeaves G b.sr.pivot b.sr.fan) none
    let visE' := markEdges b.visE b.sr.path.tail.dropLast none
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (outP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          b.fanCap, b.pathCap, b.steps.length, candFP, candPP, outP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges b.es)) *
      Assn.list colP (colList ψ') *
      Assn.list visVP (visVList visV') *
      Assn.list visEP (visEList visE') *
      msvaStackAssn stkMetaP stkFanP stkPathP b.fanCap b.pathCap b.maxCap b.steps *
      Assn.list candFP (finPad b.fanCap b.sr.fan) *
      Assn.list candPP (finPad b.pathCap b.sr.fullPath) *
      (outP ↦ b.sr.fan.length) * ((outP + 1) ↦ b.sr.fullPath.length) *
      ((outP + 2) ↦ b.sr.pivot.val) * ((outP + 3) ↦ b.sr.alpha) * ((outP + 4) ↦ b.sr.beta)

attribute [local irreducible] stackRestAssn frameRbCost in
private theorem popFrameRestoreProg_omeets {w : ℕ} {p : Program}
    {f unshiftP markFVP markPEP copyP zeroP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (popFrameRestoreProg unshiftP markFVP markPEP copyP zeroP))
    (hunshift : OMeets (Oracle.priv isPriv) w p unshiftP
      (((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30).toOSpec Unit))
    (hmarkFV : OMeets (Oracle.priv isPriv) w p markFVP
      (((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55).toOSpec Unit))
    (hmarkPE : OMeets (Oracle.priv isPriv) w p markPEP
      (((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50).toOSpec Unit))
    (hcopy : OMeets (Oracle.priv isPriv) w p copyP
      (((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((popFrameRestoreSpec w).withCost fun a _ => frameRbCost a.base.fanCap a.base.pathCap).toOSpec Unit) := by
  sep_enter ⟨⟨n, es, hloop, fanCap, pathCap, maxCap, steps, sr, ψ, visV, visE⟩, o0, o1, o2, o3, o4⟩
    with hlt hF hP hsrF1 hsrF htr1 htrP hsrP hpathEq hndF hndP hFinc hψ0 hψ1 hw
  have hstack_eq := msvaStackAssn_split_push_rest stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP hsrF hsrP
  have hstack_post := msvaStackAssn_split_empty_rest stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP
  sep_apply hstack_eq
  sep_words
  have hPsplit : Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath) =
      Assn.list (stkPathP + steps.length * pathCap) (finPad sr.truncLen sr.path) *
      Assn.list (stkPathP + steps.length * pathCap + sr.truncLen) ((finPad pathCap sr.fullPath).drop sr.truncLen) := by
    conv_lhs => rw [finPad_split_take htrP hsrP]
    rw [Assn.list_append, length_finPad (by simp [htrP]), ← hpathEq]
  have hPlen_eq : sr.path.length = sr.truncLen := by rw [hpathEq]; simp; wr_omega
  have hFne : sr.fan ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hPne : sr.path ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hFpad : (finPad fanCap sr.fan).length = fanCap := length_finPad hsrF
  have hPpad : (finPad pathCap sr.fullPath).length = pathCap := length_finPad hsrP
  have hPtr_pad : (finPad sr.truncLen sr.path).length = sr.truncLen := length_finPad (by wr_omega)
  sep_apply hPsplit
  sep_step; subst hmPtr
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; subst hfPtr
  sep_step; subst hpPtr
  sep_step from ⟨es.length, ψ, sr.path, sr.truncLen⟩
  sep_step from ⟨es.length, shift ψ sr.path.reverse, sr.fan, fanCap⟩
  sep_step from ⟨n, es, hloop, visV, sr.fan, fanCap, sr.pivot, 0⟩
  sep_step from ⟨es.length, visE, sr.path, sr.truncLen, 0⟩
  have hPjoin :
      Assn.list (stkPathP + steps.length * pathCap) (finPad sr.truncLen sr.path) *
      Assn.list (stkPathP + steps.length * pathCap + sr.truncLen) ((finPad pathCap sr.fullPath).drop sr.truncLen) =
      Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath) := hPsplit.symm
  sep_apply hPjoin
  have hcopyF : copyPrefixList (List.replicate fanCap 0) (finPad fanCap sr.fan) sr.fan.length =
      finPad fanCap sr.fan := copyPrefixList_finPad hsrF hsrF
  have hcopyP : copyPrefixList (List.replicate pathCap 0) (finPad pathCap sr.fullPath) sr.fullPath.length =
      finPad pathCap sr.fullPath := copyPrefixList_finPad hsrP hsrP
  have hzeroF : zeroSliceList (finPad fanCap sr.fan) 0 sr.fan.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all hsrF
  have hzeroP : zeroSliceList (finPad pathCap sr.fullPath) 0 sr.fullPath.length =
      List.replicate pathCap 0 := zeroSliceList_finPad_all hsrP
  sep_step from (List.replicate fanCap 0, finPad fanCap sr.fan, sr.fan.length)
  sep_step from (List.replicate pathCap 0, finPad pathCap sr.fullPath, sr.fullPath.length)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (finPad fanCap sr.fan, 0, sr.fan.length)
  sep_step from (finPad pathCap sr.fullPath, 0, sr.fullPath.length)
  sep_apply (congrArg (Assn.list candFP) hcopyF)
  sep_apply (congrArg (Assn.list candPP) hcopyP)
  sep_apply (congrArg (Assn.list (stkFanP + steps.length * fanCap)) hzeroF)
  sep_apply (congrArg (Assn.list (stkPathP + steps.length * pathCap)) hzeroP)
  sep_apply hstack_post.symm
  sep_run
  have hcr := frameRbCost_eq fanCap pathCap
  wr_omega

theorem popFrameRestoreProg_meetsPriv {w : ℕ} {p : Program}
    {f unshiftP markFVP markPEP copyP zeroP : ℕ}
    (hp : p.procs[f]? = some (popFrameRestoreProg unshiftP markFVP markPEP copyP zeroP))
    (hunshift : MeetsPriv w p unshiftP ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30))
    (hmarkFV : MeetsPriv w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkPE : MeetsPriv w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hcopy : MeetsPriv w p copyP ((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPriv w p f ((popFrameRestoreSpec w).withCost fun a _ => frameRbCost a.base.fanCap a.base.pathCap) :=
  fun isPriv => popFrameRestoreProg_omeets isPriv hp (hunshift isPriv) (hmarkFV isPriv)
    (hmarkPE isPriv) (hcopy isPriv) (hzero isPriv)

theorem popFrameRestoreProg_meets {w : ℕ} {p : Program}
    {f unshiftP markFVP markPEP copyP zeroP : ℕ}
    (hp : p.procs[f]? = some (popFrameRestoreProg unshiftP markFVP markPEP copyP zeroP))
    (hunshift : Meets w p unshiftP ((unshiftChainSpec w).withCost fun a _ => 45 * a.C.length + 30))
    (hmarkFV : Meets w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkPE : Meets w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    Meets w p f ((popFrameRestoreSpec w).withCost fun a _ => frameRbCost a.base.fanCap a.base.pathCap) :=
  meets_iff_omeets_none.mpr <|
    popFrameRestoreProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hunshift)
      (meets_iff_omeets_none.mp hmarkFV) (meets_iff_omeets_none.mp hmarkPE)
      (meets_iff_omeets_none.mp hcopy) (meets_iff_omeets_none.mp hzero)

/-! ### 5. `popFrameCleanOnlyProg` -/

/-- Pop top frame `r` without touching `col` (for post-augmentation cleanup): clears `visV` and
`visE` on frame `r` and zeroes stack slot `r`. -/
wram_def popFrameCleanOnlyProg (markFVP markPEP zeroP : ℕ)
    (edges, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, r) {
  mPtr := stkMeta + 6 * r
  fLen := mem[mPtr]
  pLen := mem[mPtr + 1]
  truncLen := mem[mPtr + 2]
  pivot := mem[mPtr + 3]
  fPtr := stkFan + r * fanCap
  pPtr := stkPath + r * pathCap
  z := markFVP(edges, visV, fPtr, fLen, pivot, 0)
  z := markPEP(visE, pPtr, truncLen, 0)
  mem[mPtr] := 0
  mem[mPtr + 1] := 0
  mem[mPtr + 2] := 0
  mem[mPtr + 3] := 0
  mem[mPtr + 4] := 0
  mem[mPtr + 5] := 0
  z := zeroP(fPtr, 0, fLen)
  z := zeroP(pPtr, 0, pLen)
  return 0
}

structure PopFrameCleanArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  steps : List (StepRecord (Fin n) (Fin es.length))
  sr : StepRecord (Fin n) (Fin es.length)
  visV : Fin n → Option ℕ
  visE : Fin es.length → Option ℕ

def popFrameCleanOnlySpec (w : ℕ) : Spec PopFrameCleanArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧
        a.steps.length < a.maxCap ∧
        (∀ r ∈ a.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.steps, r.fullPath.length ≤ a.pathCap) ∧
        1 ≤ a.sr.fan.length ∧ a.sr.fan.length ≤ a.fanCap ∧
        1 ≤ a.sr.truncLen ∧ a.sr.truncLen ≤ a.sr.fullPath.length ∧
        a.sr.fullPath.length ≤ a.pathCap ∧
        a.sr.path = a.sr.fullPath.take a.sr.truncLen ∧
        (∀ e ∈ a.sr.fan, a.sr.pivot ∈ G.ends e) ∧
        6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap (a.steps ++ [a.sr])
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let visV' := markVerts a.visV (a.sr.pivot :: fanLeaves G a.sr.pivot a.sr.fan) none
    let visE' := markEdges a.visE a.sr.path.tail.dropLast none
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList visV') *
      Assn.list visEP (visEList visE') *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.steps

attribute [local irreducible] stackRestAssn frameRbCost in
private theorem popFrameCleanOnlyProg_omeets {w : ℕ} {p : Program}
    {f markFVP markPEP zeroP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (popFrameCleanOnlyProg markFVP markPEP zeroP))
    (hmarkFV : OMeets (Oracle.priv isPriv) w p markFVP
      (((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55).toOSpec Unit))
    (hmarkPE : OMeets (Oracle.priv isPriv) w p markPEP
      (((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((popFrameCleanOnlySpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, fanCap, pathCap, maxCap, steps, sr, visV, visE⟩
    with hlt hF hP hsrF1 hsrF htr1 htrP hsrP hpathEq hFinc hw
  have hstack_eq := msvaStackAssn_split_push_rest stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP hsrF hsrP
  have hstack_post := msvaStackAssn_split_empty_rest stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    hlt hF hP
  sep_apply hstack_eq
  sep_words
  have hPsplit : Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath) =
      Assn.list (stkPathP + steps.length * pathCap) (finPad sr.truncLen sr.path) *
      Assn.list (stkPathP + steps.length * pathCap + sr.truncLen) ((finPad pathCap sr.fullPath).drop sr.truncLen) := by
    conv_lhs => rw [finPad_split_take htrP hsrP]
    rw [Assn.list_append, length_finPad (by simp [htrP]), ← hpathEq]
  have hPlen_eq : sr.path.length = sr.truncLen := by rw [hpathEq]; simp; wr_omega
  have hFne : sr.fan ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hPne : sr.path ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hFpad : (finPad fanCap sr.fan).length = fanCap := length_finPad hsrF
  have hPpad : (finPad pathCap sr.fullPath).length = pathCap := length_finPad hsrP
  have hPtr_pad : (finPad sr.truncLen sr.path).length = sr.truncLen := length_finPad (by wr_omega)
  sep_apply hPsplit
  sep_step; subst hmPtr
  sep_step; sep_step; sep_step; sep_step
  sep_step; subst hfPtr
  sep_step; subst hpPtr
  sep_step from ⟨n, es, hloop, visV, sr.fan, fanCap, sr.pivot, 0⟩
  sep_step from ⟨es.length, visE, sr.path, sr.truncLen, 0⟩
  have hPjoin :
      Assn.list (stkPathP + steps.length * pathCap) (finPad sr.truncLen sr.path) *
      Assn.list (stkPathP + steps.length * pathCap + sr.truncLen) ((finPad pathCap sr.fullPath).drop sr.truncLen) =
      Assn.list (stkPathP + steps.length * pathCap) (finPad pathCap sr.fullPath) := hPsplit.symm
  sep_apply hPjoin
  have hzeroF : zeroSliceList (finPad fanCap sr.fan) 0 sr.fan.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all hsrF
  have hzeroP : zeroSliceList (finPad pathCap sr.fullPath) 0 sr.fullPath.length =
      List.replicate pathCap 0 := zeroSliceList_finPad_all hsrP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (finPad fanCap sr.fan, 0, sr.fan.length)
  sep_step from (finPad pathCap sr.fullPath, 0, sr.fullPath.length)
  sep_apply (congrArg (Assn.list (stkFanP + steps.length * fanCap)) hzeroF)
  sep_apply (congrArg (Assn.list (stkPathP + steps.length * pathCap)) hzeroP)
  sep_apply hstack_post.symm
  sep_run
  have hcr := frameRbCost_eq fanCap pathCap
  wr_omega

theorem popFrameCleanOnlyProg_meetsPriv {w : ℕ} {p : Program}
    {f markFVP markPEP zeroP : ℕ}
    (hp : p.procs[f]? = some (popFrameCleanOnlyProg markFVP markPEP zeroP))
    (hmarkFV : MeetsPriv w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkPE : MeetsPriv w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPriv w p f ((popFrameCleanOnlySpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap) :=
  fun isPriv => popFrameCleanOnlyProg_omeets isPriv hp (hmarkFV isPriv) (hmarkPE isPriv)
    (hzero isPriv)

theorem popFrameCleanOnlyProg_meets {w : ℕ} {p : Program}
    {f markFVP markPEP zeroP : ℕ}
    (hp : p.procs[f]? = some (popFrameCleanOnlyProg markFVP markPEP zeroP))
    (hmarkFV : Meets w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkPE : Meets w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    Meets w p f ((popFrameCleanOnlySpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap) :=
  meets_iff_omeets_none.mpr <|
    popFrameCleanOnlyProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hmarkFV)
      (meets_iff_omeets_none.mp hmarkPE) (meets_iff_omeets_none.mp hzero)

end Vizing.MSVAProg
