module

public import Vizing.Dict.DictQueueProb
public import Vizing.Dict.DictUniform
public import Vizing.Dict.Restart
public import WordRAM.Sep.ProbSpec
import Vizing.Dict.DictTapePlaced
import Mathlib.Tactic

/-!
# Proposition 5.6: Dynamic Dictionary in `O(1)` Worst-Case Time and `O(k)` Space (`Prop56`)

Proves Proposition 5.6 of Assadi et al. (arXiv:2410.05240v3, Section 5.2, `prelim.tex`), citing
Dietzfelbinger and Meyer auf der Heide [DietzfelbingerH90]:

1. **Exact-tape lockstep coupling (`TapeCtx`, `TapeCoupled`)**: on any good tape
   `ω ∉ DictBadEvent w k bWord ops pos0` (`K0 ≤ k`), `dictCreate`, `dictLookup`, `dictDelete`,
   and `dictInsert` keep `fallback = 0` and follow `simIdealTrace` in exact lockstep, executing
   every single dictionary operation in `≤ C_dictOp` steps (`O(1)` worst-case, uniform in `w`).
2. **Batch execution on good tapes (`dictRunOps_good_tape`)**: for both `1 ≤ k < K0`
   (unconditionally, failure probability `0`) and `K0 ≤ k` (on `ω ∉ DictBadEvent`), `dictRunOps`
   completes in `≤ C_dictTotal * (k + 1)` total steps, with every individual operation iteration
   finishing in `≤ C_dictOp + 80` steps (and every individual dictionary call in `≤ C_dictOp` steps).
3. **`MeetsP` specification (`dictRunOps_meetsP`)**: `dictRunOps` meets `dictRunOpsSpec w` with
   uniform `w`-independent cost `C_dictTotal * (k + 1)` and failure probability `≤ C_dictFail / k^7`.
4. **Main theorem (`Vizing.proposition_5_6`)** and concrete non-vacuity `example`s.

## Departures from [DietzfelbingerH90]

Proposition 5.6 cites Dietzfelbinger and Meyer auf der Heide [DietzfelbingerH90] (ICALP 1990,
LNCS 443, pp. 6–19). While the two-level secondary tables of size `4 c_i^2`, capacity doubling,
tombstones across a `k`-op phase, and `O(1)` background steps per insertion follow
[DietzfelbingerH90] §§3–5 (pp. 10–17), our formalization departs from [DietzfelbingerH90] in two
categories:

* **Hash family and overflow buffer (proof simplification, not forced by WordRAM):** The top-level
  hash `h` and overflow-buffer hash `h_Q` use `d`-wise independent polynomials over `ZMod P`
  (`dictD = 68`, `dictDQ = 20`) together with a fixed-capacity-20 open table `Q_tab`, replacing
  [DietzfelbingerH90]'s table-based hash class `R(m, r, d)` (§2, pp. 8–10) and its auxiliary queue
  dictionary (§5, pp. 14–17). This yields a larger fixed constant `C_dictFail` while preserving the
  exact `O(1)` worst-case time, `O(k)` space, and `1 - O(1/k^7)` failure probability of
  Proposition 5.6.
* **WordRAM-forced adaptations (minimal):**
  1. *Universe reduction (`(k1, k2) ↦ z ∈ [2^q]` via multi-limb multiply-shift):* Keys are pairs of
     `w`-bit words `(k1, k2)` that can exceed `2^w` at `linearWordSize`; reducing to
     `q = 10 (⌊log₂ k⌋ + 1)` bits keeps all arithmetic in `L = 24` limbs of `b_k = ⌊(log₂ k)/2⌋`
     bits and `dictCreate` in `O(k)` time uniformly in `w`.
  2. *Runtime random prime via Miller–Rabin:* Because a single fixed WordRAM program serves all
     inputs, no prime table can be hardcoded; testing `O(q log k)` odd candidates in
     `[2^q, 2^(q+3))` with `O(log k)` Miller–Rabin rounds runs in `O((log k)^4) = O(k)` time inside
     `dictCreate`.
  3. *Barrett reduction:* Since bit-by-bit `limbsDivMod` costs `O(log k)` per division, precomputing
     `μ = ⌊B^{2M} / p⌋` once per prime yields `O(1)` exact `mod p` in every lookup, insertion, and
     background rehash step.
  4. *Alternating secondary buffers `S_i`/`S_alt_i` and linear-scan `HDR_FALLBACK = 1` fallback:*
     Alternating two buffers per bucket caps total arena allocation at `44 * ∑ B_i^2 ≤ 500 * k` in
     WordRAM's no-free linear space, and the `HDR_FALLBACK = 1` linear-scan fallback provides
     unconditional exactness on every tape `ω` together with `O(1)` failure detection for restarts.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory Finset

namespace Vizing.Dict

/-! ### 1. `newInsKeys` prefix lemmas and `TapeCtx` -/

theorem newInsKeysAux_append (ops1 ops2 : List DictOp) (acc : List (ℕ × ℕ)) :
    newInsKeysAux (ops1 ++ ops2) acc = newInsKeysAux ops2 (newInsKeysAux ops1 acc) := by
  induction ops1 generalizing acc with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | lookup _ _ => exact ih acc
    | delete _ _ => exact ih acc
    | insert k1 k2 _ =>
      simp only [List.cons_append, newInsKeysAux]
      split_ifs <;> exact ih _

theorem newInsKeysAux_prefix (ops : List DictOp) (acc : List (ℕ × ℕ)) :
    ∃ suf, newInsKeysAux ops acc = acc ++ suf := by
  induction ops generalizing acc with
  | nil => exact ⟨[], by simp [newInsKeysAux]⟩
  | cons op rest ih =>
    cases op with
    | lookup _ _ => exact ih acc
    | delete _ _ => exact ih acc
    | insert k1 k2 _ =>
      simp only [newInsKeysAux]
      split_ifs
      · exact ih acc
      · obtain ⟨suf, hsuf⟩ := ih (acc ++ [(k1, k2)])
        exact ⟨(k1, k2) :: suf, by simpa [List.append_assoc] using hsuf⟩

theorem newInsKeys_take_prefix (ops : List DictOp) (i : ℕ) :
    ∃ suf, newInsKeys ops = newInsKeys (ops.take i) ++ suf := by
  have h1 : newInsKeys ops = newInsKeysAux (ops.drop i) (newInsKeys (ops.take i)) := by
    unfold newInsKeys
    rw [← newInsKeysAux_append, List.take_append_drop]
  rw [h1]
  exact newInsKeysAux_prefix (ops.drop i) _

theorem newInsKeys_take_eq_take (ops : List DictOp) (i : ℕ) :
    newInsKeys (ops.take i) = (newInsKeys ops).take (newInsKeys (ops.take i)).length := by
  obtain ⟨suf, hsuf⟩ := newInsKeys_take_prefix ops i
  rw [hsuf, List.take_left]

theorem newInsKeys_take_succ (ops : List DictOp) {i : ℕ} (hi : i < ops.length) :
    newInsKeys (ops.take (i + 1)) =
      match ops[i] with
      | .lookup _ _ => newInsKeys (ops.take i)
      | .delete _ _ => newInsKeys (ops.take i)
      | .insert k1 k2 _ =>
        if (k1, k2) ∈ newInsKeys (ops.take i) then newInsKeys (ops.take i)
        else newInsKeys (ops.take i) ++ [(k1, k2)] := by
  have htk : ops.take (i + 1) = ops.take i ++ [ops[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  unfold newInsKeys
  rw [htk, newInsKeysAux_append]
  cases ops[i] with
  | lookup _ _ => rfl
  | delete _ _ => rfl
  | insert k1 k2 _ =>
    simp only [newInsKeysAux]

theorem poolFindIdx_ne_zero_iff_mem_take {pool : List ℕ} {K : List (ℕ × ℕ)} {t k1 k2 : ℕ}
    (ht : t ≤ K.length)
    (hkeys : ∀ j < t, pool.getD (4 * j) 0 = (K.getD j (0, 0)).1 ∧
                      pool.getD (4 * j + 1) 0 = (K.getD j (0, 0)).2) :
    poolFindIdx pool t k1 k2 ≠ 0 ↔ (k1, k2) ∈ K.take t := by
  induction t with
  | zero => simp [poolFindIdx]
  | succ m ih =>
    have hm_lt : m < K.length := by omega
    have htk : K.take (m + 1) = K.take m ++ [K[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]; rfl
    have hprev := ih (by omega) (fun j hj => hkeys j (by omega))
    have hm := hkeys m (by omega)
    rw [List.getD_eq_getElem K (0, 0) hm_lt] at hm
    simp only [poolFindIdx, hm.1, hm.2, htk, List.mem_append, List.mem_singleton]
    by_cases hkm : K[m].1 = k1 ∧ K[m].2 = k2
    · have hpair : (k1, k2) = K[m] := Prod.ext hkm.1.symm hkm.2.symm
      simp only [hkm, and_self, ↓reduceIte, hpair, or_true, iff_true]
      split_ifs <;> omega
    · have hpair : (k1, k2) ≠ K[m] := fun h => hkm ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
      simp only [hkm, ↓reduceIte, hpair, or_false]
      split_ifs with hp
      · exact ⟨fun _ => hprev.mp hp, fun _ => hp⟩
      · exact ⟨fun h => absurd rfl h, fun h => absurd (hprev.mpr h) hp⟩

/-- Fixed tape-derived parameters for a good execution of `dictCreateBig` + `dictRunOps`. -/
structure TapeCtx where
  w : ℕ
  k : ℕ
  bWord : ℕ
  ops : List DictOp
  ω : ℕ → Bool
  a1 : List ℕ
  a2 : List ℕ
  logp : ℕ
  P : ℕ
  hVals : List ℕ
  hqVals : List ℕ
  posStart : ℕ

namespace TapeCtx

def bk (ctx : TapeCtx) : ℕ := dictBk ctx.k
def q (ctx : TapeCtx) : ℕ := dictQ ctx.k
def s (ctx : TapeCtx) : ℕ := dictS ctx.k
def M (ctx : TapeCtx) : ℕ := ctx.logp / ctx.bk + 1
def ic (ctx : TapeCtx) : ℕ := if 3 * ctx.bWord < ctx.q then 1 else 0
def K (ctx : TapeCtx) : List (ℕ × ℕ) := newInsKeys ctx.ops
def zVals (ctx : TapeCtx) : List ℕ :=
  ctx.K.map fun x => evalKeyZVal ctx.bWord ctx.bk ctx.q ctx.ic ctx.a1 ctx.a2 x.1 x.2
def zSeq (ctx : TapeCtx) : List (ZMod ctx.P) := ctx.zVals.map (fun z : ℕ => (z : ZMod ctx.P))
def aH (ctx : TapeCtx) : Fin dictD → ZMod ctx.P := fun i => (ctx.hVals.getD i.1 0 : ZMod ctx.P)
def aQ (ctx : TapeCtx) : Fin dictDQ → ZMod ctx.P := fun i => (ctx.hqVals.getD i.1 0 : ZMod ctx.P)
def arrs (ctx : TapeCtx) : List ℕ := ctx.zSeq.map (polyHash ctx.s ctx.aH)
def B (ctx : TapeCtx) : ℕ → ℕ := fun b => (ctx.arrs.filter (· == b)).length
def trace (ctx : TapeCtx) (t : ℕ) : IdealWorker × Bool × ℕ :=
  simIdealTrace ctx.zVals ctx.arrs ctx.B ctx.w ctx.bk ctx.q ctx.M ctx.P ctx.ω ctx.posStart t

theorem zVals_length (ctx : TapeCtx) : ctx.zVals.length = ctx.K.length := by
  unfold zVals; exact List.length_map _
theorem zSeq_length (ctx : TapeCtx) : ctx.zSeq.length = ctx.K.length := by
  simp only [zSeq, List.length_map, zVals_length]
theorem arrs_length (ctx : TapeCtx) : ctx.arrs.length = ctx.K.length := by
  simp only [arrs, List.length_map, zSeq_length]

/-- All deterministic properties of `ctx` unpacked from `ω ∉ DictBadEvent w k bWord ops pos0`. -/
structure Good (ctx : TapeCtx) : Prop where
  hk : K0 ≤ ctx.k
  hops_len : ctx.ops.length ≤ ctx.k
  hbw1 : 1 ≤ ctx.bWord
  h2bw : 2 * ctx.bWord ≤ ctx.w
  hw3bw : ctx.w ≤ 3 * ctx.bWord
  hbkbw : ctx.bk ≤ ctx.bWord
  hP_prime : ctx.P.Prime
  hlogp_lo : ctx.q ≤ ctx.logp
  hlogp_hi : ctx.logp ≤ ctx.q + 2
  hP_lo : 2 ^ ctx.logp ≤ ctx.P
  hP_hi : ctx.P < 2 ^ (ctx.logp + 1)
  hz_nodup : ctx.zVals.Nodup
  hz_lt : ∀ z ∈ ctx.zVals, z < ctx.P
  hzSeq_nodup : ctx.zSeq.Nodup
  harrs_lt : ∀ b ∈ ctx.arrs, b < ctx.s
  hB_max : ∀ b < ctx.s, ctx.B b ≤ dictMaxBucket ctx.k
  hB_space : 44 * ∑ b ∈ Finset.range ctx.s, (ctx.B b) ^ 2 ≤ dictArenaMax ctx.k
  hQ_load : ∀ t ≤ ctx.arrs.length, ∀ c < ctx.s,
    bucketLoad ctx.s (simQSet ctx.zSeq ctx.arrs t (ctx.trace t).1) ctx.aQ c < dictBQ

theorem hornerVal_mod_eq_polyHash {P d s z : ℕ} [Fact P.Prime] {vals : List ℕ}
    (hlen : vals.length = d) (hlt : ∀ v ∈ vals, v < P) :
    hornerVal P z vals % s = polyHash s (fun i : Fin d => (vals.getD i.1 0 : ZMod P)) (z : ZMod P) := by
  have hvals_eq : vals = List.ofFn (fun i : Fin d => ((vals.getD i.1 0 : ZMod P)).val) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, ZMod.val_natCast]
    have hi_lt : i < vals.length := hi1
    rw [List.getD_eq_getElem vals 0 hi_lt, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hi_lt))]
  conv_lhs => rw [hvals_eq]
  rw [hornerVal_eq_polyEval]
  rfl

private theorem createBigPure_of_ok {ω : ℕ → Bool} {pos w k bWord : ℕ}
    {da : List ℕ × List ℕ × ℕ} {fp : ℕ × ℕ × ℕ} {hR hqR : Bool × List ℕ × ℕ}
    (hda : drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da)
    (hfp : findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp)
    (hhR : samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1
      (dictCoeffTrials k) dictD = hR)
    (hhqR : samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1
      (dictCoeffTrials k) dictDQ = hqR)
    (hfp0 : fp.1 ≠ 0) (hh : hR.1 = true) (hhq : hqR.1 = true) :
    createBigPure ω pos w k bWord =
      (true, da.1, da.2.1, fp.1, fp.2.1, hR.2.1, hqR.2.1, hqR.2.2) := by
  unfold createBigPure
  rw [hda]
  simp only [hfp, hfp0, ↓reduceIte, hhR, hh, Bool.not_true, Bool.false_eq_true, hhqR, hhq]

attribute [local irreducible] findPrimePure drawA1A2Pure samplePolyCoeffsPure

/-- Extract a `TapeCtx` and its `Good` properties from `ω ∉ DictBadEvent w k bWord ops pos0`. -/
theorem of_not_bad {w k bWord : ℕ} {ops : List DictOp} {pos0 : ℕ} {ω : ℕ → Bool}
    (hk : K0 ≤ k) (hops_len : ops.length ≤ k) (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w)
    (hw3bw : w ≤ 3 * bWord) (hbkbw : dictBk k ≤ bWord)
    (hgood : ω ∉ DictBadEvent w k bWord ops pos0) :
    let r := createBigPure ω pos0 w k bWord
    let ctx : TapeCtx :=
      { w := w, k := k, bWord := bWord, ops := ops, ω := ω,
        a1 := r.2.1, a2 := r.2.2.1, logp := r.2.2.2.1, P := r.2.2.2.2.1,
        hVals := r.2.2.2.2.2.1, hqVals := r.2.2.2.2.2.2.1, posStart := r.2.2.2.2.2.2.2 }
    r.1 = true ∧ ctx.Good := by
  dsimp only [DictBadEvent, Set.mem_ofPred_eq] at hgood
  obtain ⟨da, hda⟩ : ∃ x, drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = x := ⟨_, rfl⟩
  rw [hda] at hgood
  obtain ⟨fp, hfp⟩ : ∃ x, findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = x := ⟨_, rfl⟩
  rw [hfp] at hgood
  obtain ⟨hR, hhR⟩ : ∃ x, samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictD = x := ⟨_, rfl⟩
  rw [hhR] at hgood
  obtain ⟨hqR, hhqR⟩ : ∃ x, samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictDQ = x := ⟨_, rfl⟩
  rw [hhqR] at hgood
  have h1 : ¬ (∃ x ∈ newInsKeys ops, ∃ y ∈ newInsKeys ops, x ≠ y ∧
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2 =
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 y.1 y.2) :=
    fun h => hgood (Or.inl h)
  have h2 : ¬ (fp.1 = 0 ∨ ¬ fp.2.1.Prime) := fun h => hgood (Or.inr (Or.inl h))
  have hfp0 : fp.1 ≠ 0 := fun h => h2 (Or.inl h)
  have hPpr : fp.2.1.Prime := Classical.byContradiction fun h => h2 (Or.inr h)
  have h3 : ¬ (hR.1 = false ∨
      10 * k < ∑ c ∈ Finset.range (dictS k),
        (bucketLoad (dictS k)
          ((((newInsKeys ops).map fun x =>
            evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
            (fun z : ℕ => (z : ZMod fp.2.1))).toFinset)
          (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)) c) ^ 2 ∨
      (∃ c < dictS k, dictMaxBucket k ≤
        bucketLoad (dictS k)
          ((((newInsKeys ops).map fun x =>
            evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
            (fun z : ℕ => (z : ZMod fp.2.1))).toFinset)
          (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)) c) ∨
      (∃ J ∈ zSeqBlocks k
        (((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
          (fun z : ℕ => (z : ZMod fp.2.1))),
        7 * dictBlockLen k ≤ ∑ x ∈ J,
          bucketLoad (dictS k)
            ((((newInsKeys ops).map fun x =>
              evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
              (fun z : ℕ => (z : ZMod fp.2.1))).toFinset)
            (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1))
            (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)) x))) :=
    fun h => hgood (Or.inr (Or.inr (Or.inl h)))
  have h5 : ¬ (hqR.1 = false ∨
      ∃ t ≤ ((((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
          (fun z : ℕ => (z : ZMod fp.2.1))).map
          (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)))).length,
        let zVals := (newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2
        let zSeq : List (ZMod fp.2.1) := zVals.map (fun z : ℕ => (z : ZMod fp.2.1))
        let arrs := zSeq.map (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)))
        let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
        let iw := (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) (fp.1 / dictBk k + 1) fp.2.1 ω hqR.2.2 t).1
        ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw)
          (fun i : Fin dictDQ => (hqR.2.1.getD i.1 0 : ZMod fp.2.1)) c) :=
    fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hh_ok : hR.1 = true := by cases h : hR.1 with | true => rfl | false => exact absurd (Or.inl h) h3
  have hhq_ok : hqR.1 = true := by cases h : hqR.1 with | true => rfl | false => exact absurd (Or.inl h) h5
  have hsum_le : ∑ c ∈ Finset.range (dictS k),
      (bucketLoad (dictS k)
        ((((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
          (fun z : ℕ => (z : ZMod fp.2.1))).toFinset)
        (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)) c) ^ 2 ≤ 10 * k :=
    le_of_not_gt fun h => h3 (Or.inr (Or.inl h))
  have hmax_lt : ∀ c < dictS k,
      bucketLoad (dictS k)
        ((((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
          (fun z : ℕ => (z : ZMod fp.2.1))).toFinset)
        (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)) c < dictMaxBucket k :=
    fun c hc => lt_of_not_ge fun h => h3 (Or.inr (Or.inr (Or.inl ⟨c, hc, h⟩)))
  have hrg := findPrimePure_range (hfp ▸ hfp0)
  rw [hfp] at hrg
  obtain ⟨hlp_lo, hlp_hi, hPlo, hPhi⟩ := hrg
  have hcb_eq := createBigPure_of_ok hda hfp hhR hhqR hfp0 hh_ok hhq_ok
  clear hda hfp hhR hhqR hgood h2 h3
  dsimp only
  rw [hcb_eq]
  refine ⟨rfl, ?_⟩
  set ctx : TapeCtx :=
    { w := w, k := k, bWord := bWord, ops := ops, ω := ω,
      a1 := da.1, a2 := da.2.1, logp := fp.1, P := fp.2.1,
      hVals := hR.2.1, hqVals := hqR.2.1, posStart := hqR.2.2 }
  have hq_lt : ∀ t ≤ ctx.arrs.length, ∀ c < ctx.s,
      bucketLoad ctx.s (simQSet ctx.zSeq ctx.arrs t (ctx.trace t).1) ctx.aQ c < dictBQ := by
    intro t ht c hc
    dsimp only [ctx, arrs, s, zSeq, zVals, K, aH, aQ, B, trace, bk, q, M, ic] at ht hc ⊢
    exact lt_of_not_ge fun h => h5 (Or.inr ⟨t, ht, c, hc, h⟩)
  clear h5
  have hz_lt : ∀ z ∈ ctx.zVals, z < ctx.P := by
    intro z hz
    simp only [ctx, zVals, K, List.mem_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    have hq_le : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt hk
    have hltq : evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0)
        da.1 da.2.1 x.1 x.2 < 2 ^ dictQ k :=
      evalKeyZVal_lt (fun h0 => by split_ifs at h0; omega) (fun _ => by omega)
    have h2q : 2 ^ dictQ k ≤ 2 ^ fp.1 := Nat.pow_le_pow_right (by norm_num) hlp_lo
    exact lt_of_lt_of_le hltq (le_trans h2q hPlo)
  have hz_nodup : ctx.zVals.Nodup := by
    refine List.Nodup.map_on (fun x hx y hy heq => ?_) (newInsKeys_nodup ops)
    exact Classical.byContradiction fun hne => h1 ⟨x, hx, y, hy, hne, heq⟩
  have hzSeq_nodup : ctx.zSeq.Nodup := by
    unfold zSeq
    refine List.Nodup.map_on (fun x hx y hy heq => ?_) hz_nodup
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (hz_lt x hx), Nat.mod_eq_of_lt (hz_lt y hy)] at hval
    exact hval
  have hB_eq : ∀ c, ctx.B c = bucketLoad ctx.s ctx.zSeq.toFinset ctx.aH c := by
    intro c
    unfold B arrs bucketLoad
    rw [List.filter_map, List.length_map]
    have hnod : (ctx.zSeq.filter ((· == c) ∘ polyHash ctx.s ctx.aH)).Nodup :=
      hzSeq_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext z
    simp [beq_iff_eq]
  have hs_pos : 0 < ctx.s := Nat.two_pow_pos _
  refine ⟨hk, hops_len, hbw1, h2bw, hw3bw, hbkbw, hPpr, hlp_lo, hlp_hi, hPlo, hPhi,
    hz_nodup, hz_lt, hzSeq_nodup, ?_, ?_, ?_, hq_lt⟩
  · intro b hb
    simp only [arrs, List.mem_map] at hb
    obtain ⟨z, _, rfl⟩ := hb
    exact Nat.mod_lt _ hs_pos
  · intro b hb
    rw [hB_eq b]
    dsimp only [ctx, s, zSeq, zVals, K, aH, bk, q, ic] at hb ⊢
    exact le_of_lt (hmax_lt b hb)
  · have hsum_B : ∑ b ∈ Finset.range ctx.s, (ctx.B b) ^ 2 ≤ 10 * k := by
      have : ∀ b ∈ Finset.range ctx.s, (ctx.B b) ^ 2 =
          (bucketLoad ctx.s ctx.zSeq.toFinset ctx.aH b) ^ 2 := fun b _ => by rw [hB_eq b]
      rw [Finset.sum_congr rfl this]
      dsimp only [ctx, s, zSeq, zVals, K, aH, bk, q, ic]
      exact hsum_le
    change 44 * ∑ b ∈ Finset.range ctx.s, (ctx.B b) ^ 2 ≤ dictArenaMax k
    unfold dictArenaMax
    omega

end TapeCtx

/-! ### 2. `TapeCoupled` and lockstep simulation helpers -/

/-- Exact synchronization between a `DictBigState` `dbs` (at tape position `pos`) and the pure
tape-fed trace `ctx.trace t` (`0 ≤ t ≤ ctx.K.length`). -/
structure TapeCoupled (ctx : TapeCtx) (dbs : DictBigState) (t pos : ℕ) : Prop where
  ht_le : t ≤ ctx.K.length
  hplen : dbs.hdr.getD HDR_POOLLEN 0 = t
  hbw : dbs.hdr.getD HDR_BWORD 0 = ctx.bWord
  hic : dbs.hdr.getD HDR_CASE 0 = ctx.ic
  ha1 : dbs.a1s = ctx.a1
  ha2 : dbs.a2s = ctx.a2
  hlogp : dbs.hdr.getD HDR_LOGP 0 = ctx.logp
  hM : dbs.hdr.getD HDR_M 0 = ctx.M
  hP : Nat.ofDigits (2 ^ ctx.bk) dbs.ps = ctx.P
  hH : dbs.hCoeffs.map (Nat.ofDigits (2 ^ ctx.bk)) = ctx.hVals
  hHQ : dbs.hqCoeffs.map (Nat.ofDigits (2 ^ ctx.bk)) = ctx.hqVals
  hpool_keys : ∀ j < t,
    dbs.pool.getD (4 * j) 0 = (ctx.K.getD j (0, 0)).1 ∧
    dbs.pool.getD (4 * j + 1) 0 = (ctx.K.getD j (0, 0)).2
  hbf : BigFastInv ctx.w ctx.k dbs (ctx.trace t).1
  hpos : pos = (ctx.trace t).2.2

/-- Mid-insertion version of `TapeCoupled` for the `while step < 512` loop inside
`dictInsertNewFast`, parameterized by an arbitrary intermediate `iw`. -/
structure TapeCoupledStep (ctx : TapeCtx) (dbs : DictBigState) (t : ℕ)
    (iw : IdealWorker) : Prop where
  ht_le : t ≤ ctx.K.length
  hplen : dbs.hdr.getD HDR_POOLLEN 0 = t
  hbw : dbs.hdr.getD HDR_BWORD 0 = ctx.bWord
  hic : dbs.hdr.getD HDR_CASE 0 = ctx.ic
  ha1 : dbs.a1s = ctx.a1
  ha2 : dbs.a2s = ctx.a2
  hlogp : dbs.hdr.getD HDR_LOGP 0 = ctx.logp
  hM : dbs.hdr.getD HDR_M 0 = ctx.M
  hP : Nat.ofDigits (2 ^ ctx.bk) dbs.ps = ctx.P
  hH : dbs.hCoeffs.map (Nat.ofDigits (2 ^ ctx.bk)) = ctx.hVals
  hHQ : dbs.hqCoeffs.map (Nat.ofDigits (2 ^ ctx.bk)) = ctx.hqVals
  hpool_keys : ∀ j < t,
    dbs.pool.getD (4 * j) 0 = (ctx.K.getD j (0, 0)).1 ∧
    dbs.pool.getD (4 * j + 1) 0 = (ctx.K.getD j (0, 0)).2
  hbf : BigFastInv ctx.w ctx.k dbs iw

theorem TapeCoupledStep.evalKeyBucketH_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw) (k1 k2 : ℕ) :
    evalKeyBucketH dbs k1 k2 =
      polyHash ctx.s ctx.aH
        ((evalKeyZVal ctx.bWord ctx.bk ctx.q ctx.ic ctx.a1 ctx.a2 k1 k2 : ℕ) : ZMod ctx.P) := by
  have : Fact ctx.P.Prime := ⟨hg.hP_prime⟩
  unfold evalKeyBucketH
  rw [hc.hbw, hc.hbf.hLogK, hc.hbf.hBk, hc.hbf.hQ, hc.hic, hc.ha1, hc.ha2]
  change hornerVal (Nat.ofDigits (2 ^ ctx.bk) dbs.ps)
      (evalKeyZVal ctx.bWord ctx.bk ctx.q ctx.ic ctx.a1 ctx.a2 k1 k2)
      (dbs.hCoeffs.map (Nat.ofDigits (2 ^ ctx.bk))) % ctx.s = _
  rw [hc.hP, hc.hH]
  have hlen : ctx.hVals.length = dictD := by
    rw [← hc.hH, List.length_map, DictBigState.hCoeffs, listChunks_length]
  have hlt : ∀ v ∈ ctx.hVals, v < ctx.P := by
    intro v hv
    rw [← hc.hH, List.mem_map] at hv
    obtain ⟨c, hcm, rfl⟩ := hv
    have hlt0 := (hc.hbf.hHCoeffs c hcm).2.2
    change Nat.ofDigits (2 ^ ctx.bk) c < Nat.ofDigits (2 ^ ctx.bk) dbs.ps at hlt0
    rwa [hc.hP] at hlt0
  exact TapeCtx.hornerVal_mod_eq_polyHash hlen hlt

theorem TapeCoupledStep.evalKeyBucketQ_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw) (k1 k2 : ℕ) :
    evalKeyBucketQ dbs k1 k2 =
      polyHash ctx.s ctx.aQ
        ((evalKeyZVal ctx.bWord ctx.bk ctx.q ctx.ic ctx.a1 ctx.a2 k1 k2 : ℕ) : ZMod ctx.P) := by
  have : Fact ctx.P.Prime := ⟨hg.hP_prime⟩
  unfold evalKeyBucketQ
  rw [hc.hbw, hc.hbf.hLogK, hc.hbf.hBk, hc.hbf.hQ, hc.hic, hc.ha1, hc.ha2]
  change hornerVal (Nat.ofDigits (2 ^ ctx.bk) dbs.ps)
      (evalKeyZVal ctx.bWord ctx.bk ctx.q ctx.ic ctx.a1 ctx.a2 k1 k2)
      (dbs.hqCoeffs.map (Nat.ofDigits (2 ^ ctx.bk))) % ctx.s = _
  rw [hc.hP, hc.hHQ]
  have hlen : ctx.hqVals.length = dictDQ := by
    rw [← hc.hHQ, List.length_map, DictBigState.hqCoeffs, listChunks_length]
  have hlt : ∀ v ∈ ctx.hqVals, v < ctx.P := by
    intro v hv
    rw [← hc.hHQ, List.mem_map] at hv
    obtain ⟨c, hcm, rfl⟩ := hv
    have hlt0 := (hc.hbf.hHQCoeffs c hcm).2.2
    change Nat.ofDigits (2 ^ ctx.bk) c < Nat.ofDigits (2 ^ ctx.bk) dbs.ps at hlt0
    rwa [hc.hP] at hlt0
  exact TapeCtx.hornerVal_mod_eq_polyHash hlen hlt

theorem TapeCoupledStep.poolEntryZ_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hc : TapeCoupledStep ctx dbs t iw) {e : ℕ} (he1 : 1 ≤ e) (het : e ≤ t) :
    poolEntryZ dbs.hdr dbs.a1s dbs.a2s dbs.pool e = ctx.zVals.getD (e - 1) 0 := by
  unfold poolEntryZ
  have hj := hc.hpool_keys (e - 1) (by omega)
  rw [hj.1, hj.2, hc.hbw, hc.hbf.hBk, hc.hbf.hQ, hc.hic, hc.ha1, hc.ha2]
  have hlt : e - 1 < ctx.K.length := by have := hc.ht_le; omega
  dsimp only [TapeCtx.zVals]
  rw [List.getD_eq_getElem _ 0 (by simp [hlt]), List.getElem_map, List.getD_eq_getElem _ (0, 0) hlt]
  rfl

theorem TapeCoupledStep.poolEntryBucketH_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw)
    {e : ℕ} (he1 : 1 ≤ e) (het : e ≤ t) :
    poolEntryBucketH dbs e = ctx.arrs.getD (e - 1) 0 := by
  unfold poolEntryBucketH poolEntryK1 poolEntryK2
  have hj := hc.hpool_keys (e - 1) (by omega)
  rw [hj.1, hj.2, hc.evalKeyBucketH_eq hg]
  have hlt : e - 1 < ctx.K.length := by have := hc.ht_le; omega
  dsimp only [TapeCtx.arrs, TapeCtx.zSeq, TapeCtx.zVals]
  rw [List.getD_eq_getElem _ 0 (by simp [hlt]), List.getElem_map, List.getElem_map, List.getElem_map,
      List.getD_eq_getElem _ (0, 0) hlt]

theorem TapeCoupledStep.poolEntryBucketQ_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw)
    {e : ℕ} (he1 : 1 ≤ e) (het : e ≤ t) :
    poolEntryBucketQ dbs e = polyHash ctx.s ctx.aQ (ctx.zSeq.getD (e - 1) 0) := by
  unfold poolEntryBucketQ poolEntryK1 poolEntryK2
  have hj := hc.hpool_keys (e - 1) (by omega)
  rw [hj.1, hj.2, hc.evalKeyBucketQ_eq hg]
  have hlt : e - 1 < ctx.K.length := by have := hc.ht_le; omega
  dsimp only [TapeCtx.zSeq, TapeCtx.zVals]
  rw [List.getD_eq_getElem _ 0 (by simp [hlt]), List.getElem_map, List.getElem_map,
      List.getD_eq_getElem _ (0, 0) hlt]

theorem TapeCoupledStep.bucketEntries_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw) (b : ℕ) :
    bucketEntries dbs b = simBucketEntries ctx.arrs t b := by
  unfold bucketEntries simBucketEntries
  rw [hc.hplen]
  refine List.filter_congr fun e he => ?_
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [hc.poolEntryBucketH_eq hg (by omega) (by omega)]

theorem TapeCoupledStep.activeSnap_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw)
    {b : ℕ} (hb : b < ctx.s) :
    activeSnap dbs b = simActiveSnap ctx.arrs t iw b := by
  unfold activeSnap simActiveSnap
  rw [hc.bucketEntries_eq hg b, hc.hbf.hMeta_pend b hb]

theorem TapeCoupledStep.activeQEntries_subset {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw) :
    activeQEntries dbs ⊆ simActiveQSuper ctx.arrs t iw := by
  classical
  intro e he
  unfold activeQEntries at he
  rw [Finset.mem_filter, Finset.mem_Icc, hc.hplen] at he
  obtain ⟨⟨he1, het⟩, hinQ⟩ := he
  unfold inActiveQ at hinQ
  dsimp only at hinQ
  have hbh := hc.poolEntryBucketH_eq hg he1 het
  have hb_lt : ctx.arrs.getD (e - 1) 0 < ctx.s := by
    have hlt : e - 1 < ctx.arrs.length := by rw [ctx.arrs_length]; have := hc.ht_le; omega
    rw [List.getD_eq_getElem _ 0 hlt]
    exact hg.harrs_lt _ (List.getElem_mem hlt)
  rw [hbh, hc.bucketEntries_eq hg, hc.hbf.hMeta_pend _ hb_lt] at hinQ
  unfold simActiveQSuper
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨he1, het⟩, ?_⟩
  rcases hinQ with h1 | ⟨hbkt, h2⟩
  · exact Or.inl h1
  · right
    have hph := hc.hbf.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle => rw [hp] at hph; rcases h2 with ⟨hws, _⟩ | ⟨hws, _⟩ <;> omega
    | copy b0 bs0 oi0 rem0 =>
      rw [hp] at hph
      have hb0 : b0 = ctx.arrs.getD (e - 1) 0 := by rw [← hph.2.2.1, hbkt]
      refine ⟨by simp [IdealPhase.activeBucket, hb0], ?_⟩
      rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
      · rwa [← hph.2.2.2.1]
      · omega
    | pickG b0 bs0 oi0 ni0 td0 =>
      rw [hp] at hph
      have hb0 : b0 = ctx.arrs.getD (e - 1) 0 := by rw [← hph.2.2.1, hbkt]
      refine ⟨by simp [IdealPhase.activeBucket, hb0], ?_⟩
      rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
      · rwa [← hph.2.2.2.1]
      · omega
    | insertG b0 bs0 oi0 ni0 td0 rem0 fl0 =>
      rw [hp] at hph
      have hb0 : b0 = ctx.arrs.getD (e - 1) 0 := by rw [← hph.2.2.1, hbkt]
      refine ⟨by simp [IdealPhase.activeBucket, hb0], ?_⟩
      rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
      · rwa [← hph.2.2.2.1]
      · omega
    | clearG b0 bs0 oi0 ni0 td0 rem0 =>
      rw [hp] at hph
      have hb0 : b0 = ctx.arrs.getD (e - 1) 0 := by rw [← hph.2.2.1, hbkt]
      refine ⟨by simp [IdealPhase.activeBucket, hb0], ?_⟩
      rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
      · rwa [← hph.2.2.2.1]
      · omega
    | commit b0 bs0 rem0 =>
      rw [hp] at hph
      have hb0 : b0 = ctx.arrs.getD (e - 1) 0 := by rw [← hph.2.2.1, hbkt]
      refine ⟨by simp [IdealPhase.activeBucket, hb0], ?_⟩
      rcases h2 with ⟨hws, _⟩ | ⟨_, hm⟩
      · omega
      · have hwb : dbs.wBuf.take (dbs.hdr.getD HDR_WBATCH 0) =
            ((simBucketEntries ctx.arrs t (ctx.arrs.getD (e - 1) 0)).drop
              (iw.buckets (ctx.arrs.getD (e - 1) 0)).pending).take bs0 := by
          rw [hph.2.2.2.1]
          have htk := congrArg (List.take bs0) hph.2.2.2.2.2.2.2.2.2.1
          rw [List.take_take, Nat.min_eq_left (by omega)] at htk
          rw [htk, hc.activeSnap_eq hg hph.2.1, hb0]; rfl
        rw [hwb] at hm
        exact List.mem_of_mem_drop hm

theorem TapeCoupledStep.activeQEntries_filter_card_le {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw) (bQ : ℕ) :
    ((activeQEntries dbs).filter (fun e => poolEntryBucketQ dbs e = bQ)).card ≤
      bucketLoad ctx.s (simQSet ctx.zSeq ctx.arrs t iw) ctx.aQ bQ := by
  classical
  set A := (activeQEntries dbs).filter (fun e => poolEntryBucketQ dbs e = bQ)
  set f : ℕ → ZMod ctx.P := fun e => ctx.zSeq.getD (e - 1) 0
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro e1 he1 e2 he2 hfeq
    simp only [Finset.mem_coe, A, Finset.mem_filter, activeQEntries, Finset.mem_Icc, hc.hplen] at he1 he2
    have hlt1 : e1 - 1 < ctx.zSeq.length := by rw [ctx.zSeq_length]; have := hc.ht_le; omega
    have hlt2 : e2 - 1 < ctx.zSeq.length := by rw [ctx.zSeq_length]; have := hc.ht_le; omega
    dsimp only [f] at hfeq
    rw [List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2] at hfeq
    have hidx := (List.Nodup.getElem_inj_iff hg.hzSeq_nodup).mp hfeq
    omega
  have hsub : A.image f ⊆ (simQSet ctx.zSeq ctx.arrs t iw).filter (fun z => polyHash ctx.s ctx.aQ z = bQ) := by
    intro z hz
    obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hz
    have heF := Finset.mem_filter.mp heA
    have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp heF.1).1
    rw [hc.hplen] at heI
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨e, hc.activeQEntries_subset hg heF.1, rfl⟩, ?_⟩
    rw [← hc.poolEntryBucketQ_eq hg heI.1 heI.2]
    exact heF.2
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((simQSet ctx.zSeq ctx.arrs t iw).filter (fun z => polyHash ctx.s ctx.aQ z = bQ)).card :=
        Finset.card_le_card hsub

theorem TapeCoupledStep.pickOracleRes_eq {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ}
    {iw : IdealWorker} (hg : ctx.Good) (hc : TapeCoupledStep ctx dbs t iw)
    {wg1' wg2' : List ℕ} {g1 g2 : ℕ}
    (hph_pick : ∃ b bs oi ni td, iw.phase = .pickG b bs oi ni td)
    (hg1 : Nat.ofDigits (2 ^ ctx.bk) wg1' = g1)
    (hg2 : Nat.ofDigits (2 ^ ctx.bk) wg2' = g2) :
    pickOracleRes dbs wg1' wg2' = simPickOracle ctx.zVals ctx.arrs ctx.P t g1 g2 iw := by
  obtain ⟨b, bs, oi, ni, td, hphase⟩ := hph_pick
  have hph := hc.hbf.hPhase
  rw [hphase] at hph
  obtain ⟨_, hb, _, _, _, hni, hoi_eq, _, hni_eq, hwb_eq, _, _, hncap, _⟩ := hph
  unfold pickOracleRes simPickOracle
  rw [hphase, hni, hncap]
  dsimp only
  have hslot_eq : ∀ r < ni,
      wBufSlot dbs wg1' wg2' (nextPow2 ni) r =
        secSlotVal ctx.P g1 g2 (ctx.zVals.getD ((simActiveSnap ctx.arrs t iw b).getD r 0 - 1) 0) (nextPow2 ni) := by
    intro r hr
    have hsnap_eq : activeSnap dbs b = simActiveSnap ctx.arrs t iw b := hc.activeSnap_eq hg hb
    have hsnap_len : (simActiveSnap ctx.arrs t iw b).length = ni := by
      have hba := hc.hbf.hBucket_acct b hb
      unfold bucketAccounted at hba; rw [hphase] at hba; simp only [↓reduceIte] at hba
      rw [← hsnap_eq]; unfold activeSnap; rw [List.length_drop, hc.hbf.hMeta_pend b hb]; omega
    have hr_wb : dbs.wBuf.getD r 0 = (simActiveSnap ctx.arrs t iw b).getD r 0 := by
      have h1 : dbs.wBuf.getD r 0 = (dbs.wBuf.take ni).getD r 0 := by
        have hlt_wb : r < dbs.wBuf.length := by
          have := congrArg List.length hwb_eq
          rw [hsnap_eq, hsnap_len, List.length_take] at this; omega
        rw [List.getD_eq_getElem _ 0 hlt_wb,
            List.getD_eq_getElem _ 0 (by rw [List.length_take]; omega), List.getElem_take]
      rw [h1, hwb_eq, hsnap_eq]
    have he_mem : (simActiveSnap ctx.arrs t iw b).getD r 0 ∈ simBucketEntries ctx.arrs t b := by
      rw [List.getD_eq_getElem _ 0 (by omega)]
      exact List.mem_of_mem_drop (List.getElem_mem _)
    have he_bnds : 1 ≤ (simActiveSnap ctx.arrs t iw b).getD r 0 ∧
        (simActiveSnap ctx.arrs t iw b).getD r 0 ≤ t := by
      simp only [simBucketEntries, List.mem_filter, List.mem_map, List.mem_reverse, List.mem_range] at he_mem
      obtain ⟨⟨j, hj, hje⟩, _⟩ := he_mem
      omega
    unfold wBufSlot poolEntrySecSlot
    rw [hr_wb, hc.hbf.hBk, hc.poolEntryZ_eq he_bnds.1 he_bnds.2]
    change secSlotVal (Nat.ofDigits (2 ^ ctx.bk) dbs.ps) (Nat.ofDigits (2 ^ ctx.bk) wg1')
      (Nat.ofDigits (2 ^ ctx.bk) wg2') _ _ = _
    rw [hc.hP, hg1, hg2]
  have hfc : firstCollIdx (wBufSlot dbs wg1' wg2' (nextPow2 ni)) ni =
      firstCollIdx (fun r => secSlotVal ctx.P g1 g2
        (ctx.zVals.getD ((simActiveSnap ctx.arrs t iw b).getD r 0 - 1) 0) (nextPow2 ni)) ni := by
    have haux : ∀ m ≤ ni,
        firstCollIdx (wBufSlot dbs wg1' wg2' (nextPow2 ni)) m =
        firstCollIdx (fun r => secSlotVal ctx.P g1 g2
          (ctx.zVals.getD ((simActiveSnap ctx.arrs t iw b).getD r 0 - 1) 0) (nextPow2 ni)) m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [firstCollIdx, ih (by omega)]
        cases firstCollIdx _ m with
        | some c => rfl
        | none =>
          have hiff : (∃ j < m, wBufSlot dbs wg1' wg2' (nextPow2 ni) j =
              wBufSlot dbs wg1' wg2' (nextPow2 ni) m) ↔
            (∃ j < m, secSlotVal ctx.P g1 g2
              (ctx.zVals.getD ((simActiveSnap ctx.arrs t iw b).getD j 0 - 1) 0) (nextPow2 ni) =
              secSlotVal ctx.P g1 g2
              (ctx.zVals.getD ((simActiveSnap ctx.arrs t iw b).getD m 0 - 1) 0) (nextPow2 ni)) := by
            constructor <;> (rintro ⟨j, hj, heq⟩; refine ⟨j, hj, ?_⟩)
            · rwa [← hslot_eq j (by omega), ← hslot_eq m (by omega)]
            · rwa [hslot_eq j (by omega), hslot_eq m (by omega)]
          simp only [hiff]
    exact haux ni le_rfl
  rw [hfc]; rfl

theorem TapeCoupled.toStep {ctx : TapeCtx} {dbs : DictBigState} {t pos : ℕ}
    (hc : TapeCoupled ctx dbs t pos) : TapeCoupledStep ctx dbs t (ctx.trace t).1 :=
  ⟨hc.ht_le, hc.hplen, hc.hbw, hc.hic, hc.ha1, hc.ha2, hc.hlogp, hc.hM,
   hc.hP, hc.hH, hc.hHQ, hc.hpool_keys, hc.hbf⟩

/-! ### 3. Memory-slice helpers and exact-tape good-run theorems -/

private theorem memSlice_of_big_toAssn {k buf : ℕ} {dbs : DictBigState} {h : Heap} {c : ℤ}
    {mem : ℕ → ℕ} (hk : K0 ≤ k) (hwf : dbs.WF k)
    (hP : (dbs.toAssn buf k * Assn.gc) h c) (hin : h.In mem) :
    memSlice mem buf (dictMemSize k) = dbs.toList := by
  rw [dbs.toAssn_eq_list hwf buf] at hP
  have h1 := memSlice_of_assn_list_mul hP hin
  rwa [dbs.toList_length hk hwf] at h1

private theorem memSlice_of_small_toAssn {k buf : ℕ} {dss : DictSmallState} {h : Heap} {c : ℤ}
    {mem : ℕ → ℕ} (hk : k < K0) (hwf : dss.WF k)
    (hP : ((DictMemState.small dss).toAssn buf k * Assn.gc) h c) (hin : h.In mem) :
    memSlice mem buf (dictMemSize k) = dss.toList := by
  change (dss.toAssn buf k * Assn.gc) h c at hP
  rw [dss.toAssn_eq_list hwf buf] at hP
  have h1 := memSlice_of_assn_list_mul hP hin
  rwa [dss.toList_length hk hwf] at h1

private theorem memSlice_take_eq {mem : ℕ → ℕ} {a m n : ℕ} (hmn : m ≤ n) :
    (memSlice mem a n).take m = memSlice mem a m := by
  refine List.ext_getElem (by simp [memSlice]; omega) fun i hi1 _ => ?_
  have hi : i < m := by simp [memSlice] at hi1; omega
  simp [memSlice]

private theorem memSlice_getD_eq {mem : ℕ → ℕ} {a n j : ℕ} (hj : j < n) :
    (memSlice mem a n).getD j 0 = mem (a + j) := by
  rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; exact hj)]
  simp [memSlice]

private theorem memSlice_update_eq {mem : ℕ → ℕ} {a n off v : ℕ} (_h : off < n) :
    memSlice (Function.update mem (a + off) v) a n = (memSlice mem a n).set off v := by
  refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
  have hi : i < n := by simp [memSlice] at hi1; exact hi1
  simp only [memSlice, List.getElem_ofFn, List.getElem_set]
  by_cases hio : off = i
  · subst hio; simp
  · simp [hio, Function.update_of_ne (by omega : a + i ≠ a + off)]

private theorem list_set_append_left {xs ys : List ℕ} {i v : ℕ} (hi : i < xs.length) :
    (xs ++ ys).set i v = xs.set i v ++ ys := by
  refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  by_cases hji : j = i
  · subst hji; rw [List.getElem_set_self, List.getElem_append_left (by simp; omega), List.getElem_set_self]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hjx : j < xs.length
    · rw [List.getElem_append_left hjx, List.getElem_append_left (by simp; omega),
          List.getElem_set_ne (Ne.symm hji)]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp

private theorem list_set_append_right {xs ys : List ℕ} {i v : ℕ} :
    (xs ++ ys).set (xs.length + i) v = xs ++ ys.set i v := by
  refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  by_cases hjx : j < xs.length
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left hjx, List.getElem_append_left hjx]
  · rw [List.getElem_append_right (by omega)]
    by_cases hji : j = xs.length + i
    · subst hji
      rw [List.getElem_set_self]
      have hsub : xs.length + i - xs.length = i := by omega
      simp [hsub]
    · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_append_right (by omega),
          List.getElem_set_ne (by omega)]

private theorem dictBigState_eq_of_toList_eq {k : ℕ} {a b : DictBigState}
    (ha : a.WF k) (hb : b.WF k) (heq : a.toList = b.toList) : a = b := by
  have hfix : a.fixedList = b.fixedList ∧ a.dynList = b.dynList :=
    List.append_inj heq (by rw [a.fixedList_length ha, b.fixedList_length hb])
  rcases ha with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩
  rcases hb with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21⟩
  have ⟨e1, e2⟩ := hfix
  unfold DictBigState.fixedList at e1
  unfold DictBigState.dynList at e2
  -- Peel `fixedList` and `dynList` left-to-right via `List.append_inj`.
  have f1 := List.append_inj e1 (by simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11])
  have f2 := List.append_inj f1.1 (by simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10])
  have f3 := List.append_inj f2.1 (by simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9])
  have f4 := List.append_inj f3.1 (by simp [a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8])
  have f5 := List.append_inj f4.1 (by simp [a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7])
  have f6 := List.append_inj f5.1 (by simp [a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6])
  have f7 := List.append_inj f6.1 (by simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5])
  have f8 := List.append_inj f7.1 (by simp [a1, a2, a3, a4, b1, b2, b3, b4])
  have f9 := List.append_inj f8.1 (by simp [a1, a2, a3, b1, b2, b3])
  have f10 := List.append_inj f9.1 (by simp [a1, a2, b1, b2])
  have f11 := List.append_inj f10.1 (by simp [a1, b1])
  have d1 := List.append_inj e2 (by simp [a13, a14, a15, a16, a17, a18, a19, a20, b13, b14, b15, b16, b17, b18, b19, b20])
  have d2 := List.append_inj d1.1 (by simp [a13, a14, a15, a16, a17, a18, a19, b13, b14, b15, b16, b17, b18, b19])
  have d3 := List.append_inj d2.1 (by simp [a13, a14, a15, a16, a17, a18, b13, b14, b15, b16, b17, b18])
  have d4 := List.append_inj d3.1 (by simp [a13, a14, a15, a16, a17, b13, b14, b15, b16, b17])
  have d5 := List.append_inj d4.1 (by simp [a13, a14, a15, a16, b13, b14, b15, b16])
  have d6 := List.append_inj d5.1 (by simp [a13, a14, a15, b13, b14, b15])
  have d7 := List.append_inj d6.1 (by simp [a13, a14, b13, b14])
  have d8 := List.append_inj d7.1 (by simp [a13, b13])
  cases a; cases b
  dsimp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 d1 d2 d3 d4 d5 d6 d7 d8
  rcases f1 with ⟨_, rfl⟩; rcases f2 with ⟨_, rfl⟩; rcases f3 with ⟨_, rfl⟩
  rcases f4 with ⟨_, rfl⟩; rcases f5 with ⟨_, rfl⟩; rcases f6 with ⟨_, rfl⟩
  rcases f7 with ⟨_, rfl⟩; rcases f8 with ⟨_, rfl⟩; rcases f9 with ⟨_, rfl⟩
  rcases f10 with ⟨_, rfl⟩; rcases f11 with ⟨rfl, rfl⟩
  rcases d1 with ⟨_, rfl⟩; rcases d2 with ⟨_, rfl⟩; rcases d3 with ⟨_, rfl⟩
  rcases d4 with ⟨_, rfl⟩; rcases d5 with ⟨_, rfl⟩; rcases d6 with ⟨_, rfl⟩
  rcases d7 with ⟨_, rfl⟩; rcases d8 with ⟨rfl, rfl⟩
  rfl

private theorem memSlice_big_sub {k buf : ℕ} {dbs : DictBigState} {mem : ℕ → ℕ}
    (hk : K0 ≤ k) (hwf : dbs.WF k) (hmem : memSlice mem buf (dictMemSize k) = dbs.toList) :
    memSlice mem buf 32 = dbs.hdr ∧
    memSlice mem (buf + 32) 48 = dbs.a1s ∧
    memSlice mem (buf + 80) 48 = dbs.a2s ∧
    memSlice mem (buf + 128) 24 = dbs.pBuf ∧
    memSlice mem (buf + 177) 1632 = dbs.hBuf ∧
    memSlice mem (buf + 1809) 480 = dbs.hqBuf ∧
    memSlice mem (buf + OFF_WG1) 24 = dbs.wg1Buf ∧
    memSlice mem (buf + OFF_WG2) 24 = dbs.wg2Buf ∧
    memSlice mem (buf + offPoolNext k) k = dbs.poolNext ∧
    memSlice mem (buf + offMeta k) (META_STRIDE * dictS k) = dbs.marr ∧
    memSlice mem (buf + offQueue k) (2 * k + 1) = dbs.queue ∧
    memSlice mem (buf + offQTab k) (dictBQ * dictS k) = dbs.qtab := by
  have hheap : (dbs.toAssn buf k) (heapOfList buf dbs.toList) 0 := by
    rw [dbs.toAssn_eq_list hwf buf]; exact assn_list_heapOfList buf dbs.toList
  have hin : (heapOfList buf dbs.toList).In mem :=
    heapOfList_in_of_memSlice (by rw [dbs.toList_length hk hwf]; exact hmem)
  rcases hwf with ⟨w1, w2, w3, w4, _, w6, w7, w8, w9, _, _, _, _, w14, w15, w16, w17, _⟩
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn at hheap
  obtain ⟨hfix, hdyn, wfix, wdyn, hd_fd, hheq, _, hfixP, hdynP⟩ := hheap
  rw [hheq] at hin
  have hinf := hin.of_union_left
  have hind := ((Heap.in_union hd_fd).mp hin).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA : (Assn.list buf dbs.hdr *
        (Assn.list (buf + OFF_A1) dbs.a1s * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [w1] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_A1) dbs.a1s *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [OFF_A1, w2] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_A2) dbs.a2s *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [OFF_A2, w3] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_P) dbs.pBuf *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [OFF_P, w4] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_H) dbs.hBuf *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [OFF_H, w6] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_HQ) dbs.hqBuf *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [OFF_HQ, w7] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_WG1) dbs.wg1Buf *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG2) dbs.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [w8] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + OFF_WG2) dbs.wg2Buf *
        (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s * Assn.list (buf + OFF_A2) dbs.a2s *
         Assn.list (buf + OFF_P) dbs.pBuf * Assn.list (buf + OFF_MU) dbs.muBuf *
         Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
         Assn.list (buf + OFF_WG1) dbs.wg1Buf *
         Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) dbs.scr)) hfix wfix :=
      Eq.mpr (congrArg (fun P : Assn => P hfix wfix) (by ac_rfl)) hfixP
    simpa [w9] using memSlice_of_assn_list_mul hA hinf
  · have hA : (Assn.list (buf + offPoolNext k) dbs.poolNext *
        (Assn.list (buf + OFF_FIXED) dbs.pool * Assn.list (buf + offMeta k) dbs.marr *
         Assn.list (buf + offQueue k) dbs.queue * Assn.list (buf + offQTab k) dbs.qtab *
         Assn.list (buf + offWBuf k) dbs.wBuf * Assn.list (buf + offPow2 k) dbs.pow2 *
         Assn.list (buf + offArena k) dbs.arena *
         Assn.list (buf + offArena k + dictArenaMax k) dbs.tailPad)) hdyn wdyn :=
      Eq.mpr (congrArg (fun P : Assn => P hdyn wdyn) (by ac_rfl)) hdynP
    simpa [w14] using memSlice_of_assn_list_mul hA hind
  · have hA : (Assn.list (buf + offMeta k) dbs.marr *
        (Assn.list (buf + OFF_FIXED) dbs.pool * Assn.list (buf + offPoolNext k) dbs.poolNext *
         Assn.list (buf + offQueue k) dbs.queue * Assn.list (buf + offQTab k) dbs.qtab *
         Assn.list (buf + offWBuf k) dbs.wBuf * Assn.list (buf + offPow2 k) dbs.pow2 *
         Assn.list (buf + offArena k) dbs.arena *
         Assn.list (buf + offArena k + dictArenaMax k) dbs.tailPad)) hdyn wdyn :=
      Eq.mpr (congrArg (fun P : Assn => P hdyn wdyn) (by ac_rfl)) hdynP
    simpa [w15] using memSlice_of_assn_list_mul hA hind
  · have hA : (Assn.list (buf + offQueue k) dbs.queue *
        (Assn.list (buf + OFF_FIXED) dbs.pool * Assn.list (buf + offPoolNext k) dbs.poolNext *
         Assn.list (buf + offMeta k) dbs.marr * Assn.list (buf + offQTab k) dbs.qtab *
         Assn.list (buf + offWBuf k) dbs.wBuf * Assn.list (buf + offPow2 k) dbs.pow2 *
         Assn.list (buf + offArena k) dbs.arena *
         Assn.list (buf + offArena k + dictArenaMax k) dbs.tailPad)) hdyn wdyn :=
      Eq.mpr (congrArg (fun P : Assn => P hdyn wdyn) (by ac_rfl)) hdynP
    simpa [w16] using memSlice_of_assn_list_mul hA hind
  · have hA : (Assn.list (buf + offQTab k) dbs.qtab *
        (Assn.list (buf + OFF_FIXED) dbs.pool * Assn.list (buf + offPoolNext k) dbs.poolNext *
         Assn.list (buf + offMeta k) dbs.marr * Assn.list (buf + offQueue k) dbs.queue *
         Assn.list (buf + offWBuf k) dbs.wBuf * Assn.list (buf + offPow2 k) dbs.pow2 *
         Assn.list (buf + offArena k) dbs.arena *
         Assn.list (buf + offArena k + dictArenaMax k) dbs.tailPad)) hdyn wdyn :=
      Eq.mpr (congrArg (fun P : Assn => P hdyn wdyn) (by ac_rfl)) hdynP
    simpa [w17] using memSlice_of_assn_list_mul hA hind

private theorem dictBigState_toList_set_hdr {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    {j v : ℕ} (hj : j < 32) :
    st.toList.set j v = ({ st with hdr := st.hdr.set j v } : DictBigState).toList := by
  have h1 := hwf.1
  unfold DictBigState.toList DictBigState.fixedList
  repeat rw [list_set_append_left (by simp [h1]; omega)]
  rfl

private theorem dictBigState_toList_set_pool {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    {j v : ℕ} (hj : j < 4 * k) :
    st.toList.set (OFF_FIXED + j) v = ({ st with pool := st.pool.set j v } : DictBigState).toList := by
  have hfix := st.fixedList_length hwf
  have h13 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold DictBigState.toList DictBigState.dynList
  rw [← hfix, list_set_append_right]
  repeat rw [list_set_append_left (by simp [h13]; omega)]
  rfl

private theorem dictBigState_toList_set_poolNext {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    {j v : ℕ} (hj : j < k) :
    st.toList.set (offPoolNext k + j) v = ({ st with poolNext := st.poolNext.set j v } : DictBigState).toList := by
  have hfix := st.fixedList_length hwf
  have h13 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h14 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoff : offPoolNext k + j = st.fixedList.length + (st.pool.length + j) := by
    unfold offPoolNext; rw [hfix, h13]; omega
  unfold DictBigState.toList DictBigState.dynList
  rw [hoff, list_set_append_right]
  repeat rw [list_set_append_left (by simp [h13, h14]; omega)]
  rw [list_set_append_right]
  rfl

private theorem dictBigState_toList_set_marr {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    {j v : ℕ} (hj : j < META_STRIDE * dictS k) :
    st.toList.set (offMeta k + j) v = ({ st with marr := st.marr.set j v } : DictBigState).toList := by
  have hfix := st.fixedList_length hwf
  have h13 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h14 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h15 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoff : offMeta k + j = st.fixedList.length + ((st.pool ++ st.poolNext).length + j) := by
    simp only [offMeta, List.length_append, hfix, h13, h14]; omega
  unfold DictBigState.toList DictBigState.dynList
  rw [hoff, list_set_append_right]
  repeat rw [list_set_append_left (by simp [h13, h14, h15]; omega)]
  rw [list_set_append_right]
  rfl

private theorem dictBigState_toList_set_queue {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    {j v : ℕ} (hj : j < 2 * k + 1) :
    st.toList.set (offQueue k + j) v = ({ st with queue := st.queue.set j v } : DictBigState).toList := by
  have hfix := st.fixedList_length hwf
  have h13 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h14 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h15 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hoff : offQueue k + j = st.fixedList.length + ((st.pool ++ st.poolNext ++ st.marr).length + j) := by
    simp only [offQueue, List.length_append, hfix, h13, h14, h15]; omega
  unfold DictBigState.toList DictBigState.dynList
  rw [hoff, list_set_append_right]
  repeat rw [list_set_append_left (by simp [h13, h14, h15, h16]; omega)]
  rw [list_set_append_right]
  rfl

private theorem dictBigState_toList_replace_fixed {k buf : ℕ} {st st' : DictBigState}
    {mem mem' : ℕ → ℕ} (hk : K0 ≤ k) (hwf : st.WF k) (_hwf' : st'.WF k)
    (hmem : memSlice mem buf (dictMemSize k) = st.toList)
    (hfix : memSlice mem' buf OFF_FIXED = st'.fixedList)
    (hrest : ∀ a, buf + OFF_FIXED ≤ a → a < buf + dictMemSize k → mem' a = mem a)
    (hdyn : st'.dynList = st.dynList) :
    memSlice mem' buf (dictMemSize k) = st'.toList := by
  have hlen : OFF_FIXED ≤ dictMemSize k := by unfold OFF_FIXED dictMemSize K0 at *; omega
  have hsp : memSlice mem' buf (dictMemSize k) =
      memSlice mem' buf OFF_FIXED ++ memSlice mem' (buf + OFF_FIXED) (dictMemSize k - OFF_FIXED) := by
    conv_lhs => rw [show dictMemSize k = OFF_FIXED + (dictMemSize k - OFF_FIXED) by omega]
    exact memSlice_append mem' buf OFF_FIXED (dictMemSize k - OFF_FIXED)
  have hsp0 : memSlice mem buf (dictMemSize k) =
      memSlice mem buf OFF_FIXED ++ memSlice mem (buf + OFF_FIXED) (dictMemSize k - OFF_FIXED) := by
    conv_lhs => rw [show dictMemSize k = OFF_FIXED + (dictMemSize k - OFF_FIXED) by omega]
    exact memSlice_append mem buf OFF_FIXED (dictMemSize k - OFF_FIXED)
  have hdyn_eq : memSlice mem (buf + OFF_FIXED) (dictMemSize k - OFF_FIXED) = st.dynList := by
    rw [hsp0] at hmem
    exact (List.append_inj hmem (by rw [memSlice_length, st.fixedList_length hwf])).2
  have hcongr : memSlice mem' (buf + OFF_FIXED) (dictMemSize k - OFF_FIXED) =
      memSlice mem (buf + OFF_FIXED) (dictMemSize k - OFF_FIXED) :=
    memSlice_congr fun x hx1 hx2 => hrest x hx1 (by omega)
  rw [hsp, hfix, hcongr, hdyn_eq, ← hdyn]; rfl

private theorem dictBigState_toList_replace_qtab {k buf : ℕ} {st : DictBigState} {qt' : List ℕ}
    {mem mem' : ℕ → ℕ} (hk : K0 ≤ k) (hwf : st.WF k) (hqt_len : qt'.length = dictBQ * dictS k)
    (hmem : memSlice mem buf (dictMemSize k) = st.toList)
    (hqt : memSlice mem' (buf + offQTab k) (dictBQ * dictS k) = qt')
    (hrest : ∀ a, a < buf + offQTab k ∨ buf + offQTab k + dictBQ * dictS k ≤ a → mem' a = mem a) :
    memSlice mem' buf (dictMemSize k) = ({ st with qtab := qt' } : DictBigState).toList := by
  set st' : DictBigState := { st with qtab := qt' }
  have hwf' : st'.WF k := by
    rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, _, w18, w19, w20, w21⟩
    exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, hqt_len, w18, w19, w20, w21⟩
  have hlen1 : st'.toList.length = dictMemSize k := st'.toList_length hk hwf'
  have hlen0 : st.toList.length = dictMemSize k := st.toList_length hk hwf
  have hfix := st.fixedList_length hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  refine List.ext_getElem (by rw [memSlice_length, hlen1]) fun i hi1 hi2 => ?_
  have hi : i < dictMemSize k := by rw [memSlice_length] at hi1; exact hi1
  simp only [memSlice, List.getElem_ofFn]
  set p := st.fixedList ++ st.pool ++ st.poolNext ++ st.marr ++ st.queue
  set suf := st.wBuf ++ st.pow2 ++ st.arena ++ st.tailPad
  have hp_len : p.length = offQTab k := by
    simp only [p, List.length_append, hfix, w13, w14, w15, w16, offQTab]; omega
  have hst_eq : st.toList = p ++ st.qtab ++ suf := by
    simp only [DictBigState.toList, DictBigState.dynList, p, suf, List.append_assoc]
  have hst'_eq : st'.toList = p ++ qt' ++ suf := by
    simp only [st', DictBigState.toList, DictBigState.dynList, DictBigState.fixedList, p, suf, List.append_assoc]
  by_cases h1 : i < offQTab k
  · have hmem_i : mem' (buf + i) = mem (buf + i) := hrest (buf + i) (Or.inl (by omega))
    rw [hmem_i]
    have h0 := congrArg (fun l => l.getD i 0) hmem
    rw [List.getD_eq_getElem _ 0 (by rw [memSlice_length]; exact hi),
        List.getD_eq_getElem _ 0 (by rw [hlen0]; exact hi)] at h0
    simp only [memSlice, List.getElem_ofFn] at h0
    rw [h0]
    simp only [hst_eq, hst'_eq]
    have hip : i < p.length := by omega
    rw [List.getElem_append_left (as := p ++ st.qtab) (by rw [List.length_append]; omega),
        List.getElem_append_left (as := p) hip,
        List.getElem_append_left (as := p ++ qt') (by rw [List.length_append]; omega),
        List.getElem_append_left (as := p) hip]
  · by_cases h2 : i < offQTab k + dictBQ * dictS k
    · have hj : i - offQTab k < dictBQ * dictS k := by omega
      have hq := congrArg (fun l => l.getD (i - offQTab k) 0) hqt
      rw [List.getD_eq_getElem _ 0 (by rw [memSlice_length]; exact hj),
          List.getD_eq_getElem _ 0 (by rw [hqt_len]; exact hj)] at hq
      simp only [memSlice, List.getElem_ofFn, show buf + offQTab k + (i - offQTab k) = buf + i by omega] at hq
      rw [hq]
      simp only [hst'_eq]
      rw [List.getElem_append_left (by simp [hp_len, hqt_len]; omega),
          List.getElem_append_right (by omega)]
      have heq_sub : i - p.length = i - offQTab k := by rw [hp_len]
      simp only [heq_sub]
    · have hmem_i : mem' (buf + i) = mem (buf + i) := hrest (buf + i) (Or.inr (by omega))
      rw [hmem_i]
      have h0 := congrArg (fun l => l.getD i 0) hmem
      rw [List.getD_eq_getElem _ 0 (by rw [memSlice_length]; exact hi),
          List.getD_eq_getElem _ 0 (by rw [hlen0]; exact hi)] at h0
      simp only [memSlice, List.getElem_ofFn] at h0
      rw [h0]
      simp only [hst_eq, hst'_eq]
      have hge1 : (p ++ st.qtab).length ≤ i := by simp [hp_len, w17]; omega
      have hge2 : (p ++ qt').length ≤ i := by simp [hp_len, hqt_len]; omega
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      have heq_idx : i - (p ++ st.qtab).length = i - (p ++ qt').length := by simp [hp_len, w17, hqt_len]
      simp only [heq_idx]

private theorem noDebt_dictMemState {k buf : ℕ} {ms : DictMemState} :
    Assn.NoDebt (ms.toAssn buf k) := by
  cases ms with
  | small st =>
    unfold DictMemState.toAssn DictSmallState.toAssn
    exact ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)
  | big st =>
    unfold DictMemState.toAssn DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn
    have L := Assn.noDebt_list
    have hfix : Assn.NoDebt
        (Assn.list buf st.hdr * Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
         Assn.list (buf + OFF_P) st.pBuf * Assn.list (buf + OFF_MU) st.muBuf *
         Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
         Assn.list (buf + OFF_WG1) st.wg1Buf * Assn.list (buf + OFF_WG2) st.wg2Buf *
         Assn.list (buf + OFF_WOLDG1) st.woldg1Buf * Assn.list (buf + OFF_WOLDG2) st.woldg2Buf *
         Assn.list (buf + OFF_SCRATCH) st.scr) :=
      (((((((((((L _ _).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul
        (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)
    have hdyn : Assn.NoDebt
        (Assn.list (buf + OFF_FIXED) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
         Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
         Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
         Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
         Assn.list (buf + offArena k + dictArenaMax k) st.tailPad) :=
      ((((((((L _ _).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul (L _ _)).mul
        (L _ _)).mul (L _ _)).mul (L _ _)
    exact hfix.mul hdyn

private theorem TapeCtx.trace_zero (ctx : TapeCtx) :
    ctx.trace 0 = (IdealWorker.empty, false, ctx.posStart) := rfl

private theorem le_C_dictOp_small : K_dictPoolScan * K0 + 160 ≤ C_dictOp := le_max_left _ _

private theorem le_C_dictOp_fast : K_dictFindFast + K_dictInsertNewFast + 160 ≤ C_dictOp := le_max_right _ _

private theorem dictCreate_tapeCoupled {w k bWord buf posEnd : ℕ} {ops : List DictOp}
    {ω : ℕ → Bool} {a1 a2 hVals hqVals : List ℕ} {logp P posStart : ℕ}
    {dbs : DictBigState} {mem : ℕ → ℕ}
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w)
    (hwf : dbs.WF k) (hpc : DictPostCreate w k bWord (.big dbs))
    (hslice : memSlice mem buf (dictMemSize k) = dbs.toList)
    (hlogp_hi : logp ≤ dictQ k + 2)
    (hpos : posEnd = posStart)
    (hfb0 : mem (buf + 3) = 0)
    (ha1_s : memSlice mem (buf + 32) 48 = a1)
    (ha2_s : memSlice mem (buf + 80) 48 = a2)
    (hlp_s : mem (buf + 30) = logp)
    (hM_s : mem (buf + 9) = logp / dictBk k + 1)
    (hP_s : Nat.ofDigits (2 ^ dictBk k) (memSlice mem (buf + 128) (logp / dictBk k + 1)) = P)
    (hH_s : (listChunks (memSlice mem (buf + 177) (dictD * (logp / dictBk k + 1))) dictD (logp / dictBk k + 1)).map
      (Nat.ofDigits (2 ^ dictBk k)) = hVals)
    (hHQ_s : (listChunks (memSlice mem (buf + 1809) (dictDQ * (logp / dictBk k + 1))) dictDQ (logp / dictBk k + 1)).map
      (Nat.ofDigits (2 ^ dictBk k)) = hqVals) :
    TapeCoupled (TapeCtx.mk w k bWord ops ω a1 a2 logp P hVals hqVals posStart)
      dbs 0 posEnd := by
  have hsub := memSlice_big_sub (mem := mem) hk hwf hslice
  have hhdr_at : ∀ j < 32, dbs.hdr.getD j 0 = mem (buf + j) := fun j hj => by
    rw [← hsub.1, memSlice_getD_eq hj]
  have hfb_dbs : dbs.hdr.getD HDR_FALLBACK 0 = 0 := by
    rw [hhdr_at HDR_FALLBACK (by unfold HDR_FALLBACK; omega)]; exact hfb0
  have hM24 : logp / dictBk k + 1 ≤ 24 := by
    have hq3 := dictQ_add_three_lt hk
    have hbk_pos : 0 < dictBk k := by have := dictBk_ge hk; omega
    have : logp / dictBk k < 24 :=
      (Nat.div_lt_iff_lt_mul hbk_pos).mpr (by unfold dictL at hq3; omega)
    omega
  have hM_dbs : dbs.hdr.getD HDR_M 0 = logp / dictBk k + 1 := by
    rw [hhdr_at HDR_M (by unfold HDR_M; omega)]; unfold HDR_M; exact hM_s
  have hbf0 : BigFastInv w k dbs IdealWorker.empty := BigFastInv.of_postCreate hk hmem_w hpc.2 hfb_dbs
  have hic_dbs : dbs.hdr.getD HDR_CASE 0 = if 3 * bWord < dictQ k then 1 else 0 := by
    rcases hbf0.hHash with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hic01, hic0, hic1⟩
    have hq_eq : dbs.hdr.getD HDR_Q 0 = dictQ k := hbf0.hQ
    have hbw_eq : dbs.hdr.getD HDR_BWORD 0 = bWord := hpc.2.2.2.1
    rcases hic01 with h0 | h1
    · have hle := (hic0 h0).1; rw [hq_eq, hbw_eq] at hle; rw [h0]; simp only [show ¬(3 * bWord < dictQ k) by omega, ↓reduceIte]
    · have hlt := (hic1 h1).1; rw [hq_eq, hbw_eq] at hlt; rw [h1]; simp only [hlt, ↓reduceIte]
  have hps_eq : dbs.ps = memSlice mem (buf + 128) (logp / dictBk k + 1) := by
    unfold DictBigState.ps
    rw [hM_dbs, ← hsub.2.2.2.1, memSlice_take_eq hM24]
  have hH_eq : dbs.hCoeffs = listChunks (memSlice mem (buf + 177) (dictD * (logp / dictBk k + 1)))
      dictD (logp / dictBk k + 1) := by
    unfold DictBigState.hCoeffs
    rw [hM_dbs, ← hsub.2.2.2.2.1]
    have hle : dictD * (logp / dictBk k + 1) ≤ 1632 := by unfold dictD; omega
    unfold listChunks
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    have hj_le : j.1 * (logp / dictBk k + 1) + (logp / dictBk k + 1) ≤ dictD * (logp / dictBk k + 1) := by
      have : (j.1 + 1) * (logp / dictBk k + 1) ≤ dictD * (logp / dictBk k + 1) := Nat.mul_le_mul_right _ j.2
      linarith
    rw [← memSlice_take_eq hle, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hHQ_eq : dbs.hqCoeffs = listChunks (memSlice mem (buf + 1809) (dictDQ * (logp / dictBk k + 1)))
      dictDQ (logp / dictBk k + 1) := by
    unfold DictBigState.hqCoeffs
    rw [hM_dbs, ← hsub.2.2.2.2.2.1]
    have hle : dictDQ * (logp / dictBk k + 1) ≤ 480 := by unfold dictDQ; omega
    unfold listChunks
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    have hj_le : j.1 * (logp / dictBk k + 1) + (logp / dictBk k + 1) ≤ dictDQ * (logp / dictBk k + 1) := by
      have : (j.1 + 1) * (logp / dictBk k + 1) ≤ dictDQ * (logp / dictBk k + 1) := Nat.mul_le_mul_right _ j.2
      linarith
    rw [← memSlice_take_eq hle, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨Nat.zero_le _, hpc.2.2.2.2.2.2.1, hpc.2.2.2.1, hic_dbs,
    by rw [← hsub.2.1, ha1_s],
    by rw [← hsub.2.2.1, ha2_s],
    by rw [hhdr_at HDR_LOGP (by unfold HDR_LOGP; omega)]; unfold HDR_LOGP; exact hlp_s,
    hM_dbs,
    by rw [hps_eq]; exact hP_s,
    by rw [hH_eq]; exact hH_s,
    by rw [hHQ_eq]; exact hHQ_s,
    fun _ hj => absurd hj (Nat.not_lt_zero _),
    by rw [TapeCtx.trace_zero]; exact hbf0,
    by rw [TapeCtx.trace_zero]; exact hpos⟩

/-- `dictCreate` on a good tape (`K0 ≤ k`, `ω ∉ DictBadEvent`) returns a `DictBigState`
satisfying `DictFullInv` and `TapeCoupled` at `t = 0`, in `≤ K_dictCreate * (k + 1)` steps. -/
theorem dictCreate_good_tape {w k bWord buf : ℕ} {ops : List DictOp} {ω : ℕ → Bool}
    (S : DictProgramSpecs w) (D : DictDetSpecs w)
    (hScr : S.K_cr = K_dictCreate)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord]) (hw : WordsOk w st)
    (hk : K0 ≤ k) (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w)
    (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hgood : ω ∉ DictBadEvent w k bWord ops st.pos)
    (hrun : Runs w dictProgram ω (dictCreate (dictIdx "dictCreateBig")) st o st' cost) :
    let r := createBigPure ω st.pos w k bWord
    let ctx : TapeCtx :=
      { w := w, k := k, bWord := bWord, ops := ops, ω := ω,
        a1 := r.2.1, a2 := r.2.2.1, logp := r.2.2.2.1, P := r.2.2.2.2.1,
        hVals := r.2.2.2.2.2.1, hqVals := r.2.2.2.2.2.2.1, posStart := r.2.2.2.2.2.2.2 }
    o = .returned 0 ∧ cost ≤ K_dictCreate * (k + 1) ∧
    (∀ a, a < buf ∨ buf + dictMemSize k ≤ a → st'.mem a = st.mem a) ∧
    ∃ dbs : DictBigState,
      memSlice st'.mem buf (dictMemSize k) = dbs.toList ∧
      DictFullInv w k (.big dbs) DictState.empty ∧
      TapeCoupled ctx dbs 0 st'.pos ∧ ctx.Good := by
  have pOps : dictOps1Mod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hcr_proc : dictProgram.procs[dictIdx "dictCreate"]? = some (dictCreate (dictIdx "dictCreateBig")) :=
    pOps.get (n := "dictCreate") (b := fun idx => dictCreate (idx "dictCreateBig")) (by simp [dictOps1Mod])
  have hcb_proc : dictProgram.procs[dictIdx "dictCreateBig"]? =
      some (dictCreateBig (dictIdx "initMathParams") (dictIdx "dictDrawA1A2")
        (dictIdx "findPrime") (dictIdx "samplePolyCoeffs")) :=
    pOps.get (n := "dictCreateBig") (b := fun idx => dictCreateBig (idx "initMathParams")
      (idx "dictDrawA1A2") (idx "findPrime") (idx "samplePolyCoeffs")) (by simp [dictOps1Mod])
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hpre : ((dictCreateSpec w).withCost fun x _ => S.K_cr * (x.1 + 1)).pre (k, bWord)
      [buf, k, bWord] (heapOfList buf (List.replicate (dictMemSize k) 0)) (S.K_cr * (k + 1)) := by
    refine ⟨heapOfList buf (List.replicate (dictMemSize k) 0), Heap.empty, 0, S.K_cr * (k + 1),
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [dictCreateSpec]
    rw [Assn.iSup_apply]
    refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hk1, h4096, hmem_w, fun _ => ⟨hbw1, h2bw, hw3bw, hbkbw, h6bw⟩⟩,
      assn_list_heapOfList buf _⟩⟩
  have hin : (heapOfList buf (List.replicate (dictMemSize k) 0)).In st.mem :=
    heapOfList_in_of_memSlice (by simpa using hzero)
  have hok : (heapOfList buf (List.replicate (dictMemSize k) 0)).AddrOk w :=
    heapOfList_addrOk (by simpa using hbuf)
  obtain ⟨⟨h', c', hq, hin', _, hcost, hframe⟩, _⟩ :=
    Meets.apply_runs S.hCreate hcr_proc hregs hpre hin hok hw hrun
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
  dsimp only [Spec.withCost, dictCreateSpec] at hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨ms, hpost⟩ := hpost
  obtain ⟨⟨hargs, _, hpc⟩, hms_assn⟩ := Assn.pure_mul_apply.mp hpost
  have hbuf' : buf' = buf := (List.cons.inj hargs).1.symm
  subst buf'
  have hc1 : 0 ≤ c1 := noDebt_dictMemState h1 c1 hms_assn
  have hc2 : 0 ≤ c2 := Assn.noDebt_gc h2 c2 hgc
  have hcost_le : cost ≤ K_dictCreate * (k + 1) := by
    have hcast : (↑(S.K_cr * (k + 1)) : ℤ) = ↑S.K_cr * (↑k + 1) := by push_cast; rfl
    rw [← hScr]; omega
  cases ms with
  | small dss => exfalso; have := hpc.1; unfold K0 at *; omega
  | big dbs =>
    have hfull : DictFullInv w k (.big dbs) DictState.empty :=
      DictFullInv.of_postCreate hk1 hmem_w hpc
    have hwf : dbs.WF k := hfull.1.hwf.2
    have hslice : memSlice st'.mem buf (dictMemSize k) = dbs.toList :=
      memSlice_of_big_toAssn hk hwf ⟨h1, h2, c1, c2, hd, rfl, rfl, hms_assn, hgc⟩ hin'
    unfold dictCreate at hrun
    obtain ⟨s1, _, _, hcond, hret, _⟩ := runs_seq_of_noRet rfl hrun
    obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hcond
    have hvc0 : vc = 0 := by
      have hkn : ¬ k < 4096 := by unfold K0 at hk; omega
      simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_succ, List.getD_cons_zero,
        h4096, hkn, ↓reduceIte, Nat.two_pow_pos w, Option.some.injEq] at hvc
      exact hvc.symm
    subst hvc0
    obtain ⟨vs_cb, body_cb, o_cb, sb_cb, _, ha_cb, hp_cb, hbod_cb, _, rfl, _⟩ := runs_call_iff.mp hbr
    rw [hcb_proc, Option.some.injEq] at hp_cb; subst hp_cb
    have hvs_cb : vs_cb = [buf, k, bWord] := by
      simp only [evalArgs, Expr.eval, hregs, argRegs, List.getD_cons_succ, List.getD_cons_zero,
        Option.some.injEq] at ha_cb
      exact ha_cb.symm
    subst hvs_cb
    have hcb := dictCreateBig_tape D (st := startState [buf, k, bWord] st.mem st.pos)
      rfl (wordsOk_startState (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> unfold dictMemSize at hbuf hmem_w <;> omega) hw.2)
      hk hmem_w hbuf hbw1 h2bw hw3bw hbkbw h6bw hzero hbod_cb
    obtain ⟨vr, hvr, ho_eq, hst'_eq, _⟩ := runs_ret_iff.mp hret
    have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
    subst hvr0
    dsimp only [startState] at hcb
    obtain ⟨hr1, hctx_good⟩ := TapeCtx.of_not_bad hk hops_len hbw1 h2bw hw3bw hbkbw hgood
    generalize createBigPure ω st.pos w k bWord = r at hcb hr1 hctx_good ⊢
    dsimp only at hctx_good ⊢
    have hmem_cb : st'.mem = sb_cb.mem := by rw [hst'_eq]
    have hpos_cb : st'.pos = sb_cb.pos := by rw [hst'_eq]
    obtain ⟨hfb0, ha1_s, ha2_s, hlp_s, hM_s, hP_s, hH_s, hHQ_s⟩ := hcb.2.2 hr1
    refine ⟨ho_eq, hcost_le, fun a ha => hframe a (heapOfList_apply_none (by simpa using ha)),
      dbs, hslice, hfull, ?_, hctx_good⟩
    exact dictCreate_tapeCoupled hk hmem_w hwf hpc (hmem_cb ▸ hslice) hctx_good.hlogp_hi
      (hpos_cb.trans hcb.2.1) hfb0 ha1_s ha2_s hlp_s hM_s hP_s hH_s hHQ_s

/-- Helper: `bgStep` preserves `TapeCoupledStep` and advances `(iw, pos)` by `simBgStep` on a
good tape, keeping `fallback = 0`. -/
private theorem bgStep_good_tape {ctx : TapeCtx} {dbs : DictBigState} {t : ℕ} {iw : IdealWorker}
    {buf : ℕ} (D : DictDetSpecs ctx.w) (hg : ctx.Good)
    (hc : TapeCoupledStep ctx dbs t iw) (hsa : SizeArenaInv ctx.s ctx.B iw)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk ctx.w st)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    (hmem : memSlice st.mem buf (dictMemSize ctx.k) = dbs.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω (bgStep (dictIdx "bgStepIdle") (dictIdx "bgStepCopy")
      (dictIdx "bgStepPick") (dictIdx "bgStepInsert") (dictIdx "bgStepClear")
      (dictIdx "bgStepCommit")) st o st' cost) :
    let step := simBgStep ctx.zVals ctx.arrs ctx.B ctx.w ctx.bk ctx.q ctx.M ctx.P t ctx.ω iw st.pos
    o = .returned 0 ∧ st'.pos = step.2.2 ∧
    (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = st.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      BgStepPost dbs dbs' ∧
      TapeCoupledStep ctx dbs' t step.1 ∧
      SizeArenaInv ctx.s ctx.B step.1 := by
  have pBgS : dictBgStepMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hbg_proc : dictProgram.procs[dictIdx "bgStep"]? =
      some (bgStep (dictIdx "bgStepIdle") (dictIdx "bgStepCopy") (dictIdx "bgStepPick")
        (dictIdx "bgStepInsert") (dictIdx "bgStepClear") (dictIdx "bgStepCommit")) :=
    pBgS.get (n := "bgStep") (b := fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy")
      (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))
      (by simp [dictBgStepMod])
  have hsafe : BgStepSafe ctx.w ctx.k dbs := hc.hbf.toBgStepSafe
  have hwf := hc.hbf.wf
  have hpre : ((bgStepSpec ctx.w).withCost fun _ _ => D.K_bg).pre (ctx.k, dbs) [buf]
      (heapOfList buf dbs.toList) D.K_bg := by
    refine ⟨heapOfList buf dbs.toList, Heap.empty, 0, D.K_bg,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [bgStepSpec]
    rw [Assn.iSup_apply]
    refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hsafe⟩, ?_⟩⟩
    rw [dbs.toAssn_eq_list hwf buf]; exact assn_list_heapOfList buf _
  have hin : (heapOfList buf dbs.toList).In st.mem :=
    heapOfList_in_of_memSlice (by rw [dbs.toList_length hg.hk hwf]; exact hmem)
  have hok : (heapOfList buf dbs.toList).AddrOk ctx.w :=
    heapOfList_addrOk (by rw [dbs.toList_length hg.hk hwf]; exact hbuf)
  obtain ⟨⟨h', c', hq, hin', _, _, hframe⟩, _⟩ :=
    Meets.apply_runs D.hBgStep hbg_proc hregs hpre hin hok hw hrun
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
  dsimp only [Spec.withCost, bgStepSpec] at hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨dbs', hpost⟩ := hpost
  obtain ⟨⟨hargs, _, hwf', hstep⟩, hdbs'_assn⟩ := Assn.pure_mul_apply.mp hpost
  have hbuf' : buf' = buf := (List.cons.inj hargs).1.symm
  subst buf'
  have hslice' : memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList :=
    memSlice_of_big_toAssn hg.hk hwf' ⟨h1, h2, c1, c2, hd, rfl, rfl, hdbs'_assn, hgc⟩ hin'
  have htp := bgStep_tape D hregs hw hsafe hbuf hmem hrun
  dsimp only at htp
  rw [hc.hM, hc.hbf.hBk, hc.hbf.hQ] at htp
  change o = .returned 0 ∧
    (if dbs.hdr.getD HDR_WSTATE 0 = 2 then
       let r := pickSecParamsPure ctx.ω st.pos ctx.w ctx.bk ctx.q ctx.M (Nat.ofDigits (2 ^ ctx.bk) dbs.ps)
       st'.pos = r.2.2 ∧
       Nat.ofDigits (2 ^ ctx.bk) (memSlice st'.mem (buf + OFF_WG1) ctx.M) = r.1 ∧
       Nat.ofDigits (2 ^ ctx.bk) (memSlice st'.mem (buf + OFF_WG2) ctx.M) = r.2.1
     else st'.pos = st.pos) at htp
  rw [hc.hP] at htp
  obtain ⟨_, hbf'⟩ := bgStepPost_no_fallback ctx.B ctx.B hc.hbf hsa hg.hB_max hg.hB_space hstep
  have hcore := bgStepPost_preserves_hdr_core hstep hwf.1
  have hfixed_pres : dbs'.a1s = dbs.a1s ∧ dbs'.a2s = dbs.a2s ∧ dbs'.pBuf = dbs.pBuf ∧
      dbs'.hBuf = dbs.hBuf ∧ dbs'.hqBuf = dbs.hqBuf ∧
      dbs'.hdr.getD HDR_LOGP 0 = dbs.hdr.getD HDR_LOGP 0 := by
    unfold BgStepPost at hstep; dsimp only at hstep
    split_ifs at hstep with h0 h1' h2' h3' h4' h5'
    · subst hstep; refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [bgIdlePure]; split_ifs
      · repeat rw [inv_getD_set_ne (by decide)]
      · rfl
    · subst hstep; refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [bgCopyPure]; split_ifs
      · repeat rw [inv_getD_set_ne (by decide)]
      · rw [inv_getD_set_ne (by decide)]
      · rw [inv_getD_set_ne (by decide)]
      · dsimp only [bgCopyAllocPure]; split_ifs <;> repeat rw [inv_getD_set_ne (by decide)]
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hstep
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩; repeat rw [inv_getD_set_ne (by decide)]
    · obtain ⟨_, _, rfl⟩ := hstep; refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [bgInsertPure]; split_ifs
      · dsimp only [bgInsertElemPure]; split_ifs <;> repeat rw [inv_getD_set_ne (by decide)]
      · dsimp only [bgInstallBucketPure]; split_ifs <;> repeat rw [inv_getD_set_ne (by decide)]
    · obtain ⟨_, _, rfl⟩ := hstep; refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [bgClearPure]; split_ifs <;> rw [inv_getD_set_ne (by decide)]
    · obtain ⟨_, _, rfl⟩ := hstep; refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [bgCommitPure]; split_ifs
      · dsimp only [bgCommitQDelPure]; rw [inv_getD_set_ne (by decide)]
      · dsimp only [bgCommitOldClrPure]; split_ifs <;> rw [inv_getD_set_ne (by decide)]
      · dsimp only [bgCommitFinishPure]; split_ifs <;> repeat rw [inv_getD_set_ne (by decide)]
    · subst hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hps' : dbs'.ps = dbs.ps := by unfold DictBigState.ps; rw [hfixed_pres.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hH' : dbs'.hCoeffs = dbs.hCoeffs := by unfold DictBigState.hCoeffs; rw [hfixed_pres.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hHQ' : dbs'.hqCoeffs = dbs.hqCoeffs := by unfold DictBigState.hqCoeffs; rw [hfixed_pres.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hM24 : ctx.M ≤ 24 := by
    have hq3 := dictQ_add_three_lt hg.hk
    have hlp := hg.hlogp_hi
    have hbk_pos : 0 < ctx.bk := by have := dictBk_ge hg.hk; unfold TapeCtx.bk; omega
    have : ctx.logp / ctx.bk < 24 := (Nat.div_lt_iff_lt_mul hbk_pos).mpr (by unfold TapeCtx.q TapeCtx.bk dictL at *; omega)
    unfold TapeCtx.M; omega
  have hstep_match :
      st'.pos = (simBgStep ctx.zVals ctx.arrs ctx.B ctx.w ctx.bk ctx.q ctx.M ctx.P t ctx.ω iw st.pos).2.2 ∧
      (iw.bgStep ctx.B (fun _ => pickOracleRes dbs dbs'.wg1 dbs'.wg2)).1 =
        (simBgStep ctx.zVals ctx.arrs ctx.B ctx.w ctx.bk ctx.q ctx.M ctx.P t ctx.ω iw st.pos).1 := by
    have hph := hc.hbf.hPhase
    dsimp only at hph
    cases hphase : iw.phase with
    | pickG b bs oi ni td =>
      rw [hphase] at hph
      have hws2 : dbs.hdr.getD HDR_WSTATE 0 = 2 := hph.1
      simp only [hws2, ↓reduceIte] at htp
      simp only [simBgStep, hphase]
      have hsub' := memSlice_big_sub hg.hk hwf' hslice'
      have hwg1_eq : dbs'.wg1 = memSlice st'.mem (buf + OFF_WG1) ctx.M := by
        unfold DictBigState.wg1; rw [hcore.2.2.2.2.2.2.2.2.2.1, hc.hM, ← hsub'.2.2.2.2.2.2.1, memSlice_take_eq hM24]
      have hwg2_eq : dbs'.wg2 = memSlice st'.mem (buf + OFF_WG2) ctx.M := by
        unfold DictBigState.wg2; rw [hcore.2.2.2.2.2.2.2.2.2.1, hc.hM, ← hsub'.2.2.2.2.2.2.2.1, memSlice_take_eq hM24]
      have hor : pickOracleRes dbs dbs'.wg1 dbs'.wg2 =
          simPickOracle ctx.zVals ctx.arrs ctx.P t
            (pickSecParamsPure ctx.ω st.pos ctx.w ctx.bk ctx.q ctx.M ctx.P).1
            (pickSecParamsPure ctx.ω st.pos ctx.w ctx.bk ctx.q ctx.M ctx.P).2.1 iw :=
        hc.pickOracleRes_eq hg ⟨b, bs, oi, ni, td, hphase⟩
          (by rw [hwg1_eq]; exact htp.2.2.1) (by rw [hwg2_eq]; exact htp.2.2.2)
      refine ⟨htp.2.1, ?_⟩
      rw [hor]
    | idle =>
      rw [hphase] at hph
      have hws_ne : dbs.hdr.getD HDR_WSTATE 0 ≠ 2 := by omega
      simp only [hws_ne, ↓reduceIte] at htp
      simp only [simBgStep, hphase]
      exact ⟨htp.2, by unfold IdealWorker.bgStep; simp only [hphase]⟩
    | copy _ _ _ _ =>
      rw [hphase] at hph
      have hws_ne : dbs.hdr.getD HDR_WSTATE 0 ≠ 2 := by have := hph.1; omega
      simp only [hws_ne, ↓reduceIte] at htp
      simp only [simBgStep, hphase]
      exact ⟨htp.2, by unfold IdealWorker.bgStep; simp only [hphase]⟩
    | insertG _ _ _ _ _ _ _ =>
      rw [hphase] at hph
      have hws_ne : dbs.hdr.getD HDR_WSTATE 0 ≠ 2 := by have := hph.1; omega
      simp only [hws_ne, ↓reduceIte] at htp
      simp only [simBgStep, hphase]
      exact ⟨htp.2, by unfold IdealWorker.bgStep; simp only [hphase]⟩
    | clearG _ _ _ _ _ _ =>
      rw [hphase] at hph
      have hws_ne : dbs.hdr.getD HDR_WSTATE 0 ≠ 2 := by have := hph.1; omega
      simp only [hws_ne, ↓reduceIte] at htp
      simp only [simBgStep, hphase]
      exact ⟨htp.2, by unfold IdealWorker.bgStep; simp only [hphase]⟩
    | commit _ _ _ =>
      rw [hphase] at hph
      have hws_ne : dbs.hdr.getD HDR_WSTATE 0 ≠ 2 := by have := hph.1; omega
      simp only [hws_ne, ↓reduceIte] at htp
      simp only [simBgStep, hphase]
      exact ⟨htp.2, by unfold IdealWorker.bgStep; simp only [hphase]⟩
  rw [hstep_match.2] at hbf'
  refine ⟨htp.1, hstep_match.1, fun a ha => hframe a (heapOfList_apply_none (by rw [dbs.toList_length hg.hk hwf]; exact ha)),
    dbs', hslice', hstep, ?_, simBgStep_sizeArenaInv hc.hbf.hWorker hsa⟩
  exact ⟨hc.ht_le, hcore.2.2.2.2.1.trans hc.hplen, hcore.2.2.1.trans hc.hbw,
    hcore.2.2.2.2.2.2.2.2.2.2.1.trans hc.hic,
    hfixed_pres.1.trans hc.ha1, hfixed_pres.2.1.trans hc.ha2,
    hfixed_pres.2.2.2.2.2.trans hc.hlogp, hcore.2.2.2.2.2.2.2.2.2.1.trans hc.hM,
    by rw [hps']; exact hc.hP, by rw [hH']; exact hc.hH, by rw [hHQ']; exact hc.hHQ,
    fun j hj => by rw [hcore.1]; exact hc.hpool_keys j hj, hbf'⟩

/-- Helper: `while step < 512` loop in `dictInsertNewFast` executes `512` `simBgStep` transitions
in exact lockstep with `simRunBgSteps` on a good tape (register indices: `0 = buf`, `19 = step`,
`20 = fb`, `21 = u`). -/
private theorem dictInsertNewFast_loop_good_tape {ctx : TapeCtx} {t buf : ℕ}
    (D : DictDetSpecs ctx.w) (hg : ctx.Good)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w) :
    ∀ (rem step : ℕ) (dbs : DictBigState) (iw : IdealWorker) (st st' : State)
      (o : Outcome) (cost : ℕ),
      step + rem = 512 →
      st.regs 0 = buf → st.regs 19 = step → WordsOk ctx.w st →
      memSlice st.mem buf (dictMemSize ctx.k) = dbs.toList →
      TapeCoupledStep ctx dbs t iw →
      SizeArenaInv ctx.s ctx.B iw →
      Runs ctx.w dictProgram ctx.ω
        (.loop (.bin .lt (.reg 19) (.const 512))
          (.seq (.assign 20 (.load (.bin .add (.reg 0) (.const 3))))
            (.seq (.cond (.bin .eq (.reg 20) (.const 0))
              (.call 21 (dictIdx "bgStep") [.reg 0]) .nop)
              (.assign 19 (.bin .add (.reg 19) (.const 1))))))
        st o st' cost →
      let res := simRunBgSteps ctx.zVals ctx.arrs ctx.B ctx.w ctx.bk ctx.q ctx.M ctx.P t ctx.ω rem iw st.pos
      o = .normal ∧ st'.pos = res.2.2 ∧
      (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = st.mem a) ∧
      ∃ dbs' : DictBigState,
        memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
        TapeCoupledStep ctx dbs' t res.1 := by
  have pBgS : dictBgStepMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hbg_proc : dictProgram.procs[dictIdx "bgStep"]? =
      some (bgStep (dictIdx "bgStepIdle") (dictIdx "bgStepCopy") (dictIdx "bgStepPick")
        (dictIdx "bgStepInsert") (dictIdx "bgStepClear") (dictIdx "bgStepCommit")) :=
    pBgS.get (n := "bgStep") (b := fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy")
      (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))
      (by simp [dictBgStepMod])
  have h512w : 512 < 2 ^ ctx.w := by have := hg.hk; unfold K0 at this; unfold dictMemSize at hbuf; omega
  have h3w : 3 < 2 ^ ctx.w := by omega
  have h1w : 1 < 2 ^ ctx.w := by omega
  have hb3w : buf + 3 < 2 ^ ctx.w := by unfold dictMemSize at hbuf; omega
  intro rem
  induction rem with
  | zero =>
    intro step dbs iw st st' o cost hsum _ hr19 _ hmem hc _ hrun
    have hstep512 : step = 512 := by omega
    rcases runs_loop_iff.mp hrun with ⟨_, ho, hst', _⟩ | ⟨vc, _, _, hvc, hne, _⟩ | ⟨vc, _, _, _, hvc, hne, _⟩
    · subst hst'
      exact ⟨ho, rfl, fun _ _ => rfl, dbs, hmem, hc⟩
    · exfalso
      simp only [Expr.eval, BinOp.eval, hr19, hstep512, h512w, lt_irrefl, ↓reduceIte,
        Nat.two_pow_pos ctx.w, Option.some.injEq] at hvc
      exact hne hvc.symm
    · exfalso
      simp only [Expr.eval, BinOp.eval, hr19, hstep512, h512w, lt_irrefl, ↓reduceIte,
        Nat.two_pow_pos ctx.w, Option.some.injEq] at hvc
      exact hne hvc.symm
  | succ r ih =>
    intro step dbs iw st st' o cost hsum hr0 hr19 hw hmem hc hsa hrun
    rcases runs_loop_iff.mp hrun with ⟨hvc, _⟩ | ⟨_, _, _, _, _, hbod, _⟩ |
        ⟨vc, s1, k1, k2, hvc, _, hbod, hrest, _⟩
    · exfalso
      simp only [Expr.eval, BinOp.eval, hr19, h512w, show step < 512 by omega, ↓reduceIte,
        h1w, Option.some.injEq] at hvc
      omega
    · exfalso
      have hno := Runs.normal_of_noRet rfl hbod
      cases hno
    · obtain ⟨sa, _, _, ha20, r1, _⟩ := runs_seq_of_noRet rfl hbod
      obtain ⟨v20, hv20, _, rfl, _⟩ := runs_assign_iff.mp ha20
      have hv20_0 : v20 = 0 := by
        have hfb_mem : st.mem (buf + 3) = 0 := by
          have hsub := memSlice_big_sub hg.hk hc.hbf.wf hmem
          have h3 : (memSlice st.mem buf 32).getD 3 0 = st.mem (buf + 3) := memSlice_getD_eq (by omega)
          rw [← h3, hsub.1]; exact hc.hbf.hfb
        simp only [Expr.eval, BinOp.eval, hr0, h3w, hb3w, ↓reduceIte, Option.map_some, hfb_mem,
          Option.some.injEq] at hv20
        exact hv20.symm
      subst hv20_0
      obtain ⟨sb, _, _, hif, ha19, _⟩ := runs_seq_of_noRet rfl r1
      obtain ⟨vc0, _, hvc0, hbr, _⟩ := runs_cond_iff.mp hif
      have hvc0_1 : vc0 = 1 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, Nat.two_pow_pos ctx.w, ↓reduceIte,
          h1w, Option.some.injEq] at hvc0
        exact hvc0.symm
      subst hvc0_1
      obtain ⟨vs_bg, body_bg, o_bg, sb_bg, _, ha_bg, hp_bg, hbod_bg, _, rfl, _⟩ := runs_call_iff.mp hbr
      rw [hbg_proc, Option.some.injEq] at hp_bg; subst hp_bg
      have hvs_bg : vs_bg = [buf] := by
        simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 20), hr0,
          Option.some.injEq] at ha_bg
        exact ha_bg.symm
      subst hvs_bg
      have hst_bg_w : WordsOk ctx.w (startState [buf] st.mem st.pos) :=
        wordsOk_startState (fun v hv => by simp at hv; subst hv; unfold dictMemSize at hbuf; omega) hw.2
      have hbg := bgStep_good_tape D hg hc hsa (st := startState [buf] st.mem st.pos)
        rfl hst_bg_w hbuf hmem hbod_bg
      dsimp only [startState] at hbg
      obtain ⟨_, hpos_bg, hframe_bg, dbs1, hmem1, _, hc1, hsa1⟩ := hbg
      obtain ⟨v19, hv19, _, rfl, _⟩ := runs_assign_iff.mp ha19
      have hv19_eq : v19 = step + 1 := by
        have hs1w : step + 1 < 2 ^ ctx.w := by omega
        simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (19 : ℕ) ≠ 21),
          Function.update_of_ne (by decide : (19 : ℕ) ≠ 20), hr19, h1w, hs1w, ↓reduceIte,
          Option.some.injEq] at hv19
        exact hv19.symm
      subst hv19_eq
      have hw_s1 : WordsOk ctx.w
          ({ mem := sb_bg.mem,
             regs := Function.update (Function.update (Function.update st.regs 20 0) 21 o_bg.value) 19 (step + 1),
             pos := sb_bg.pos } : State) := (Runs.wordsOk hbod hw).1
      have hih := ih (step + 1) dbs1 _ _ st' o k2 (by omega)
        (by simp [hr0]) (by simp) hw_s1 hmem1 hc1 hsa1 hrest
      dsimp only at hih
      rw [hpos_bg] at hih
      obtain ⟨ho_eq, hpos_f, hframe_f, dbs2, hmem2, hc2⟩ := hih
      refine ⟨ho_eq, hpos_f, fun a ha => (hframe_f a ha).trans (hframe_bg a ha), dbs2, hmem2, hc2⟩

private abbrev dictInsertNewFastTailStmt : Stmt :=
  .seq
    (.cond (.bin .eq (.reg 15) (.const 0))
      (.store (.bin .add (.reg 0) (.const 3)) (.const 1))
      (.seq (.assign 16 (.load (.bin .add (.bin .add (.reg 9) (.reg 12)) (.const 5))))
        (.seq (.store (.bin .add (.bin .add (.reg 9) (.reg 12)) (.const 5)) (.bin .add (.reg 16) (.const 1)))
          (.seq (.assign 17 (.load (.bin .add (.bin .add (.reg 9) (.reg 12)) (.const 6))))
            (.seq
              (.cond (.bin .eq (.reg 17) (.const 0))
                (.seq (.store (.bin .add (.bin .add (.reg 9) (.reg 12)) (.const 6)) (.const 1))
                  (.seq (.assign 18 (.load (.bin .add (.reg 0) (.const 14))))
                    (.seq (.store (.bin .add (.reg 10) (.reg 18)) (.reg 6))
                      (.store (.bin .add (.reg 0) (.const 14)) (.bin .add (.reg 18) (.const 1))))))
                .nop)
              (.seq (.assign 19 (.const 0))
                (.loop (.bin .lt (.reg 19) (.const 512))
                  (.seq (.assign 20 (.load (.bin .add (.reg 0) (.const 3))))
                    (.seq (.cond (.bin .eq (.reg 20) (.const 0))
                      (.call 21 (dictIdx "bgStep") [.reg 0]) .nop)
                      (.assign 19 (.bin .add (.reg 19) (.const 1))))))))))))
    (.ret (.const 0))

/-- Second half of `dictInsertNewFast` (after `qTabInsert` succeeds with `ok = 1`): increments
`pending`, enqueues bucket `b0` if not already queued, runs 512 `bgStep` iterations in lockstep
with `ctx.trace (t + 1)`, and returns `0`. -/
private theorem dictInsertNewFast_after_qins {ctx : TapeCtx} {dbs st3 rMid : DictBigState}
    {t buf k1 k2 val : ℕ} (D : DictDetSpecs ctx.w) (hg : ctx.Good)
    (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (ht_lt : t < ctx.K.length) (hk_eq : ctx.K[t] = (k1, k2))
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    (hwf_st3 : st3.WF ctx.k)
    (hbf_mid : BigFastInv ctx.w ctx.k rMid ((ctx.trace t).1.arrive (evalKeyBucketH dbs k1 k2)))
    (hrm_eq :
      rMid = if (st3.marr.set (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5)
                  (st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 + 1)).getD
                  (META_STRIDE * evalKeyBucketH dbs k1 k2 + 6) 0 = 0 then
        { st3 with hdr := st3.hdr.set HDR_QTAIL (st3.hdr.getD HDR_QTAIL 0 + 1),
                   marr := (st3.marr.set (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5)
                             (st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 + 1)).set
                             (META_STRIDE * evalKeyBucketH dbs k1 k2 + 6) 1,
                   queue := st3.queue.set (st3.hdr.getD HDR_QTAIL 0) (evalKeyBucketH dbs k1 k2) }
      else { st3 with marr := st3.marr.set (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5)
                                (st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 + 1) })
    (hm5_eq : st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 =
      ((ctx.trace t).1.buckets (evalKeyBucketH dbs k1 k2)).pending)
    (hqt_eq : st3.hdr.getD HDR_QTAIL 0 = dbs.hdr.getD HDR_QTAIL 0)
    (hrm_fields :
      rMid.hdr.getD HDR_POOLLEN 0 = t + 1 ∧
      rMid.hdr.getD HDR_BWORD 0 = dbs.hdr.getD HDR_BWORD 0 ∧
      rMid.hdr.getD HDR_CASE 0 = dbs.hdr.getD HDR_CASE 0 ∧
      rMid.hdr.getD HDR_LOGP 0 = dbs.hdr.getD HDR_LOGP 0 ∧
      rMid.hdr.getD HDR_M 0 = dbs.hdr.getD HDR_M 0 ∧
      rMid.a1s = dbs.a1s ∧ rMid.a2s = dbs.a2s ∧ rMid.pBuf = dbs.pBuf ∧
      rMid.hBuf = dbs.hBuf ∧ rMid.hqBuf = dbs.hqBuf ∧
      rMid.pool = poolWriteNew dbs.pool t k1 k2 val)
    {s14 st' : State} {o : Outcome} {cost : ℕ}
    (hs14_pos : s14.pos = (ctx.trace t).2.2)
    (hs14_r0 : s14.regs 0 = buf)
    (hs14_r6 : s14.regs 6 = evalKeyBucketH dbs k1 k2)
    (hs14_r9 : s14.regs 9 = buf + offMeta ctx.k)
    (hs14_r10 : s14.regs 10 = buf + offQueue ctx.k)
    (hs14_r12 : s14.regs 12 = META_STRIDE * evalKeyBucketH dbs k1 k2)
    (hs14_r15 : s14.regs 15 = 1)
    (hw_s14 : WordsOk ctx.w s14)
    (hmem_st3 : memSlice s14.mem buf (dictMemSize ctx.k) = st3.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω dictInsertNewFastTailStmt s14 o st' cost) :
    o = .returned 0 ∧
    (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = s14.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      TapeCoupled ctx dbs' (t + 1) st'.pos := by
  set b0 := evalKeyBucketH dbs k1 k2
  have hwf_dbs := hc.hbf.wf
  have hk1 : 1 ≤ ctx.k := by have := hg.hk; unfold K0 at this; omega
  have hmem_w : dictMemSize ctx.k < 2 ^ ctx.w := hc.hbf.hmem_w
  have hb0_lt : b0 < ctx.s := by
    unfold b0 evalKeyBucketH TapeCtx.s dictS; rw [hc.hbf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hoff_chain :
      OFF_FIXED = 3200 ∧
      OFF_FIXED + 4 * ctx.k = offPoolNext ctx.k ∧
      offPoolNext ctx.k + ctx.k = offMeta ctx.k ∧
      offMeta ctx.k + META_STRIDE * ctx.s = offQueue ctx.k ∧
      offQueue ctx.k + (2 * ctx.k + 1) = offQTab ctx.k ∧
      offQTab ctx.k + dictBQ * ctx.s ≤ offArena ctx.k ∧
      offArena ctx.k + dictArenaMax ctx.k ≤ dictMemSize ctx.k ∧
      0 < dictArenaMax ctx.k := by
    have := offArena_add_max_le hg.hk
    unfold offArena offQTab offQueue offMeta offPoolNext OFF_FIXED META_STRIDE TapeCtx.s dictArenaMax at *
    omega
  have hmb_lt : META_STRIDE * b0 + 8 ≤ META_STRIDE * ctx.s := by
    have : META_STRIDE * (b0 + 1) ≤ META_STRIDE * ctx.s := Nat.mul_le_mul_left _ hb0_lt
    unfold META_STRIDE at *; omega
  have hmb_w : buf + offMeta ctx.k + META_STRIDE * b0 < 2 ^ ctx.w := by omega
  have h1w : 1 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h5w : 5 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h6w : 6 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h14w : 14 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have hsub3 := memSlice_big_sub hg.hk hwf_st3 hmem_st3
  obtain ⟨s_after_if, _, _, hif_ok, hret0, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vc_ok, _, hvc_ok, hbr_ok, _⟩ := runs_cond_iff.mp hif_ok
  have hvc_ok_0 : vc_ok = 0 := by
    simp only [Expr.eval, BinOp.eval, hs14_r15, Nat.two_pow_pos ctx.w,
      one_ne_zero, ↓reduceIte, Option.some.injEq] at hvc_ok
    exact hvc_ok.symm
  subst hvc_ok_0
  obtain ⟨s15, _, _, ha16, r15, _⟩ := runs_seq_of_noRet rfl hbr_ok
  obtain ⟨v16, hv16, _, rfl, _⟩ := runs_assign_iff.mp ha16
  have hv16_eq : v16 = st3.marr.getD (META_STRIDE * b0 + 5) 0 := by
    have hm5 : s14.mem (buf + offMeta ctx.k + META_STRIDE * b0 + 5) = st3.marr.getD (META_STRIDE * b0 + 5) 0 := by
      have := memSlice_getD_eq (mem := s14.mem) (a := buf + offMeta ctx.k)
        (n := META_STRIDE * dictS ctx.k) (j := META_STRIDE * b0 + 5) (by unfold TapeCtx.s at hmb_lt; omega)
      rw [show buf + offMeta ctx.k + (META_STRIDE * b0 + 5) = buf + offMeta ctx.k + META_STRIDE * b0 + 5 by omega] at this
      rw [← this, hsub3.2.2.2.2.2.2.2.2.2.1]
    simp only [Expr.eval, BinOp.eval, hs14_r9, hs14_r12,
      hmb_w, h5w, show buf + offMeta ctx.k + META_STRIDE * b0 + 5 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.map_some, hm5, Option.some.injEq] at hv16
    exact hv16.symm
  subst v16
  have hpend_lt : st3.marr.getD (META_STRIDE * b0 + 5) 0 + 1 < 2 ^ ctx.w := by
    have hp2 : ((ctx.trace t).1.buckets b0).pending ≤ ctx.k := by
      have := hc.hbf.hBucket_acct b0 hb0_lt; unfold bucketAccounted at this
      have hbl := bucketEntries_sum_length hc.hbf.hLogK
      have h1 : (bucketEntries dbs b0).length ≤ ∑ j ∈ Finset.range ctx.s, (bucketEntries dbs j).length :=
        Finset.single_le_sum (f := fun j => (bucketEntries dbs j).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hb0_lt)
      have h2 := hc.hbf.hPlen; unfold TapeCtx.s at h1; omega
    unfold dictMemSize at hmem_w; omega
  obtain ⟨s16, _, _, hst_p, r16, _⟩ := runs_seq_of_noRet rfl r15
  obtain ⟨x_p, v_p, hx_p, hv_p, _, rfl, _⟩ := runs_store_iff.mp hst_p
  have hx_p_eq : x_p = buf + offMeta ctx.k + META_STRIDE * b0 + 5 := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 16),
      Function.update_of_ne (by decide : (12 : ℕ) ≠ 16),
      hs14_r9, hs14_r12, hmb_w, h5w,
      show buf + offMeta ctx.k + META_STRIDE * b0 + 5 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.some.injEq] at hx_p
    exact hx_p.symm
  have hv_p_eq : v_p = st3.marr.getD (META_STRIDE * b0 + 5) 0 + 1 := by
    simp only [Expr.eval, BinOp.eval, Function.update_self, h1w, hpend_lt, ↓reduceIte, Option.some.injEq] at hv_p
    exact hv_p.symm
  subst x_p; subst v_p
  set m2 := st3.marr.set (META_STRIDE * b0 + 5) (st3.marr.getD (META_STRIDE * b0 + 5) 0 + 1)
  set st4 : DictBigState := { st3 with marr := m2 }
  have hwf_st4 : st4.WF ctx.k := by
    rcases hwf_st3 with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, by simp [st4, m2, w15],
      w16, w17, w18, w19, w20, w21⟩
  set mem_s16 := Function.update s14.mem (buf + offMeta ctx.k + META_STRIDE * b0 + 5)
    (st3.marr.getD (META_STRIDE * b0 + 5) 0 + 1)
  have hmem_st4 : memSlice mem_s16 buf (dictMemSize ctx.k) = st4.toList := by
    have ha : buf + offMeta ctx.k + META_STRIDE * b0 + 5 = buf + (offMeta ctx.k + (META_STRIDE * b0 + 5)) := by omega
    have hlt : offMeta ctx.k + (META_STRIDE * b0 + 5) < dictMemSize ctx.k := by omega
    dsimp only [mem_s16]; rw [ha, memSlice_update_eq hlt, hmem_st3]
    exact dictBigState_toList_set_marr hwf_st3 (by unfold TapeCtx.s at hmb_lt; omega)
  have hsub4 := memSlice_big_sub hg.hk hwf_st4 hmem_st4
  obtain ⟨s17, _, _, ha17, r17, _⟩ := runs_seq_of_noRet rfl r16
  obtain ⟨v17, hv17, _, rfl, _⟩ := runs_assign_iff.mp ha17
  have hv17_eq : v17 = m2.getD (META_STRIDE * b0 + 6) 0 := by
    have hm6 : mem_s16 (buf + offMeta ctx.k + META_STRIDE * b0 + 6) = m2.getD (META_STRIDE * b0 + 6) 0 := by
      have := memSlice_getD_eq (mem := mem_s16) (a := buf + offMeta ctx.k)
        (n := META_STRIDE * dictS ctx.k) (j := META_STRIDE * b0 + 6) (by unfold TapeCtx.s at hmb_lt; omega)
      rw [show buf + offMeta ctx.k + (META_STRIDE * b0 + 6) = buf + offMeta ctx.k + META_STRIDE * b0 + 6 by omega] at this
      rw [← this, hsub4.2.2.2.2.2.2.2.2.2.1]
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 16),
      Function.update_of_ne (by decide : (12 : ℕ) ≠ 16),
      hs14_r9, hs14_r12, hmb_w, h6w,
      show buf + offMeta ctx.k + META_STRIDE * b0 + 6 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.map_some, hm6, Option.some.injEq] at hv17
    exact hv17.symm
  subst v17
  obtain ⟨s18, _, _, hif_inq, r18, _⟩ := runs_seq_of_noRet rfl r17
  have hmid_reach :
      s18.pos = (ctx.trace t).2.2 ∧ s18.regs 0 = buf ∧
      memSlice s18.mem buf (dictMemSize ctx.k) = rMid.toList ∧
      (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → s18.mem a = s14.mem a) := by
    obtain ⟨vci, _, hvci, hbri, _⟩ := runs_cond_iff.mp hif_inq
    by_cases hinq : m2.getD (META_STRIDE * b0 + 6) 0 = 0
    · have hvci1 : vci = 1 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hinq, Nat.two_pow_pos ctx.w,
          ↓reduceIte, h1w, Option.some.injEq] at hvci; exact hvci.symm
      subst hvci1
      obtain ⟨sa1, _, _, hst_iq, rb1, _⟩ := runs_seq_of_noRet rfl hbri
      obtain ⟨xiq, viq, hxiq, hviq, _, rfl, _⟩ := runs_store_iff.mp hst_iq
      have hxiq_eq : xiq = buf + offMeta ctx.k + META_STRIDE * b0 + 6 := by
        simp only [Expr.eval, BinOp.eval,
          Function.update_of_ne (by decide : (9 : ℕ) ≠ 17), Function.update_of_ne (by decide : (9 : ℕ) ≠ 16),
          Function.update_of_ne (by decide : (12 : ℕ) ≠ 17), Function.update_of_ne (by decide : (12 : ℕ) ≠ 16),
          hs14_r9, hs14_r12, hmb_w, h6w, show buf + offMeta ctx.k + META_STRIDE * b0 + 6 < 2 ^ ctx.w by omega,
          ↓reduceIte, Option.some.injEq] at hxiq
        exact hxiq.symm
      have hviq_eq : viq = 1 := by simp [Expr.eval, h1w] at hviq; exact hviq.symm
      subst xiq; subst viq
      obtain ⟨sa2, _, _, ha18, rb2, _⟩ := runs_seq_of_noRet rfl rb1
      obtain ⟨v18, hv18, _, rfl, _⟩ := runs_assign_iff.mp ha18
      have hqt_mem : Function.update mem_s16 (buf + offMeta ctx.k + META_STRIDE * b0 + 6) 1 (buf + 14) =
          st3.hdr.getD HDR_QTAIL 0 := by
        rw [Function.update_of_ne (by omega)]
        dsimp only [mem_s16]; rw [Function.update_of_ne (by omega)]
        have := memSlice_getD_eq (mem := s14.mem) (a := buf) (n := 32) (j := 14) (by omega)
        rw [← this, hsub3.1]; rfl
      have hv18_eq : v18 = st3.hdr.getD HDR_QTAIL 0 := by
        simp only [Expr.eval, BinOp.eval,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 17), Function.update_of_ne (by decide : (0 : ℕ) ≠ 16),
          hs14_r0, h14w, show buf + 14 < 2 ^ ctx.w by omega, ↓reduceIte,
          Option.map_some, hqt_mem, Option.some.injEq] at hv18
        exact hv18.symm
      subst v18
      have hqt_lt : st3.hdr.getD HDR_QTAIL 0 < 2 * ctx.k + 1 := by
        have hle := hc.hbf.qTail_le_plen.2
        have hpl := hc.hbf.hPlen
        omega
      obtain ⟨sa3, _, _, hst_q, hst_qt, _⟩ := runs_seq_of_noRet rfl rb2
      obtain ⟨xq, vq, hxq, hvq, _, rfl, _⟩ := runs_store_iff.mp hst_q
      have hxq_eq : xq = buf + offQueue ctx.k + st3.hdr.getD HDR_QTAIL 0 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self,
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 18), Function.update_of_ne (by decide : (10 : ℕ) ≠ 17),
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 16), hs14_r10,
          show buf + offQueue ctx.k + st3.hdr.getD HDR_QTAIL 0 < 2 ^ ctx.w by omega,
          ↓reduceIte, Option.some.injEq] at hxq
        exact hxq.symm
      have hvq_eq : vq = b0 := by
        simp only [Expr.eval,
          Function.update_of_ne (by decide : (6 : ℕ) ≠ 18), Function.update_of_ne (by decide : (6 : ℕ) ≠ 17),
          Function.update_of_ne (by decide : (6 : ℕ) ≠ 16), hs14_r6, Option.some.injEq] at hvq
        exact hvq.symm
      subst xq; subst vq
      obtain ⟨xqt, vqt, hxqt, hvqt, _, hs18_eq, _⟩ := runs_store_iff.mp hst_qt
      have hxqt_eq : xqt = buf + 14 := by
        simp only [Expr.eval, BinOp.eval,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 18), Function.update_of_ne (by decide : (0 : ℕ) ≠ 17),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 16), hs14_r0, h14w,
          show buf + 14 < 2 ^ ctx.w by omega, ↓reduceIte, Option.some.injEq] at hxqt
        exact hxqt.symm
      have hvqt_eq : vqt = st3.hdr.getD HDR_QTAIL 0 + 1 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, h1w,
          show st3.hdr.getD HDR_QTAIL 0 + 1 < 2 ^ ctx.w by unfold dictMemSize at hmem_w; omega,
          ↓reduceIte, Option.some.injEq] at hvqt
        exact hvqt.symm
      subst xqt; subst vqt
      rw [hs18_eq, hrm_eq]; simp only [hinq, ↓reduceIte]
      refine ⟨hs14_pos, by simp [hs14_r0], ?_, fun a ha => ?_⟩
      · have hlt1 : offMeta ctx.k + (META_STRIDE * b0 + 6) < dictMemSize ctx.k := by omega
        have hlt2 : offQueue ctx.k + st3.hdr.getD HDR_QTAIL 0 < dictMemSize ctx.k := by omega
        have hlt3 : 14 < dictMemSize ctx.k := by unfold dictMemSize; omega
        rw [show buf + offMeta ctx.k + META_STRIDE * b0 + 6 = buf + (offMeta ctx.k + (META_STRIDE * b0 + 6)) by omega,
            show buf + offQueue ctx.k + st3.hdr.getD HDR_QTAIL 0 = buf + (offQueue ctx.k + st3.hdr.getD HDR_QTAIL 0) by omega]
        rw [memSlice_update_eq hlt3, memSlice_update_eq hlt2, memSlice_update_eq hlt1, hmem_st4,
            dictBigState_toList_set_marr hwf_st4 (by unfold TapeCtx.s at hmb_lt; omega)]
        have hwf_a : ({ st4 with marr := m2.set (META_STRIDE * b0 + 6) 1 } : DictBigState).WF ctx.k := by
          rcases hwf_st4 with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _, w16, w17, w18, w19, w20, w21⟩
          exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
            by simp [m2, hwf_st3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], w16, w17, w18, w19, w20, w21⟩
        rw [dictBigState_toList_set_queue hwf_a hqt_lt]
        have hwf_b : ({ { st4 with marr := m2.set (META_STRIDE * b0 + 6) 1 } with
            queue := st3.queue.set (st3.hdr.getD HDR_QTAIL 0) b0 } : DictBigState).WF ctx.k := by
          rcases hwf_a with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, _, w17, w18, w19, w20, w21⟩
          exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
            by simp [hwf_st3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], w17, w18, w19, w20, w21⟩
        exact dictBigState_toList_set_hdr hwf_b (by omega)
      · dsimp only [mem_s16]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · have hvci0 : vci = 0 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hinq, Nat.two_pow_pos ctx.w,
          ↓reduceIte, Option.some.injEq] at hvci; exact hvci.symm
      subst hvci0
      obtain ⟨_, hs18_eq, _⟩ := runs_nop_iff.mp hbri
      rw [hs18_eq, hrm_eq]; simp only [hinq, ↓reduceIte]
      refine ⟨hs14_pos, by simp [hs14_r0], hmem_st4, fun a ha => ?_⟩
      dsimp only [mem_s16]
      rw [Function.update_of_ne (by omega)]
  obtain ⟨s19, _, _, ha19, hloop, _⟩ := runs_seq_of_noRet rfl r18
  obtain ⟨v19, hv19, _, hs19, _⟩ := runs_assign_iff.mp ha19
  have hv19_0 : v19 = 0 := by simp [Expr.eval, Nat.two_pow_pos ctx.w] at hv19; exact hv19.symm
  subst v19
  have ht_lt_k : t < ctx.k := lt_of_lt_of_le ht_lt (le_trans (newInsKeys_length_le ctx.ops) hg.hops_len)
  have hb0_arr : evalKeyBucketH dbs k1 k2 = ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt) := by
    rw [hc.toStep.evalKeyBucketH_eq hg]
    simp only [TapeCtx.arrs, TapeCtx.zSeq, TapeCtx.zVals, List.getElem_map, hk_eq]
  have hmid_step : TapeCoupledStep ctx rMid (t + 1) ((ctx.trace t).1.arrive (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt))) := by
    rw [← hb0_arr]
    have hps_m : rMid.ps = dbs.ps := by unfold DictBigState.ps; rw [hrm_fields.2.2.2.2.2.2.2.1, hrm_fields.2.2.2.2.1]
    have hH_m : rMid.hCoeffs = dbs.hCoeffs := by unfold DictBigState.hCoeffs; rw [hrm_fields.2.2.2.2.2.2.2.2.1, hrm_fields.2.2.2.2.1]
    have hHQ_m : rMid.hqCoeffs = dbs.hqCoeffs := by unfold DictBigState.hqCoeffs; rw [hrm_fields.2.2.2.2.2.2.2.2.2.1, hrm_fields.2.2.2.2.1]
    refine ⟨by omega, hrm_fields.1, hrm_fields.2.1.trans hc.hbw, hrm_fields.2.2.1.trans hc.hic,
      hrm_fields.2.2.2.2.2.1.trans hc.ha1, hrm_fields.2.2.2.2.2.2.1.trans hc.ha2,
      hrm_fields.2.2.2.1.trans hc.hlogp, hrm_fields.2.2.2.2.1.trans hc.hM,
      by rw [hps_m]; exact hc.hP, by rw [hH_m]; exact hc.hH, by rw [hHQ_m]; exact hc.hHQ, ?_, hbf_mid⟩
    intro j hj
    rw [hrm_fields.2.2.2.2.2.2.2.2.2.2]
    have hpw := poolWriteNew_getD (pool := dbs.pool) (plen := t) (k1 := k1) (k2 := k2) (val := val)
      (i := j) (by rw [hwf_dbs.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
    rw [hpw.1, hpw.2.1]
    by_cases hjt : j = t
    · subst hjt
      simp only [↓reduceIte, List.getD_eq_getElem _ (0, 0) ht_lt, hk_eq, and_self]
    · simp only [hjt, ↓reduceIte]
      exact hc.hpool_keys j (by omega)
  have hsa_mid : SizeArenaInv ctx.s ctx.B ((ctx.trace t).1.arrive (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt))) := by
    have hsa_t := simIdealTrace_sizeArenaInv (zVals := ctx.zVals) (bw := ctx.B) (w := ctx.w)
      (bk := ctx.bk) (q := ctx.q) (M := ctx.M) (P := ctx.P) (ω := ctx.ω) (pos0 := ctx.posStart)
      hg.harrs_lt t
    have hac : bucketAccounted (ctx.trace t).1 (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt)) + 1 ≤
        ctx.B (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt)) := by
      unfold TapeCtx.trace
      rw [simIdealTrace_bucketAccounted hg.harrs_lt t]
      have h1 : arrsCount ctx.arrs t (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt)) + 1 =
          arrsCount ctx.arrs (t + 1) (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt)) := by
        unfold arrsCount
        rw [List.take_succ_eq_append_getElem (by rw [ctx.arrs_length]; exact ht_lt),
            List.filter_append, List.length_append]
        simp
      rw [h1]
      exact arrsCount_le_total ctx.arrs (t + 1) _
    exact hsa_t.arrive hac
  have hw_s19 : WordsOk ctx.w s19 :=
    (Runs.wordsOk ha19 (Runs.wordsOk hif_inq (Runs.wordsOk ha17 (Runs.wordsOk hst_p
      (Runs.wordsOk ha16 hw_s14).1).1).1).1).1
  have hlp := dictInsertNewFast_loop_good_tape D hg hbuf 512 0 rMid _ s19 s_after_if _ _ (by omega)
    (by rw [hs19]; simp [hmid_reach.2.1]) (by rw [hs19]; simp) hw_s19
    (by rw [hs19]; exact hmid_reach.2.2.1) hmid_step hsa_mid hloop
  dsimp only at hlp
  rw [hs19] at hlp; dsimp only at hlp
  rw [hmid_reach.1] at hlp
  obtain ⟨_, hpos_lp, hframe_lp, dbs', hmem_dbs', hc_dbs'⟩ := hlp
  obtain ⟨vr, hvr, ho_eq, hst'_eq, _⟩ := runs_ret_iff.mp hret0
  have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos ctx.w] at hvr; exact hvr.symm
  subst hvr0
  have htrace_succ : ctx.trace (t + 1) =
      simRunBgSteps ctx.zVals ctx.arrs ctx.B ctx.w ctx.bk ctx.q ctx.M ctx.P (t + 1) ctx.ω dictCbg
        ((ctx.trace t).1.arrive (ctx.arrs[t]'(by rw [ctx.arrs_length]; exact ht_lt))) (ctx.trace t).2.2 := by
    simp only [TapeCtx.trace, simIdealTrace, List.getElem?_eq_getElem (by rw [ctx.arrs_length]; exact ht_lt)]
  rw [hst'_eq]
  refine ⟨ho_eq, fun a ha => (hframe_lp a ha).trans (hmid_reach.2.2.2 a ha), dbs', hmem_dbs', ?_⟩
  refine ⟨hc_dbs'.ht_le, hc_dbs'.hplen, hc_dbs'.hbw, hc_dbs'.hic, hc_dbs'.ha1, hc_dbs'.ha2,
    hc_dbs'.hlogp, hc_dbs'.hM, hc_dbs'.hP, hc_dbs'.hH, hc_dbs'.hHQ, hc_dbs'.hpool_keys, ?_, ?_⟩
  · rw [htrace_succ]; exact hc_dbs'.hbf
  · rw [htrace_succ]; exact hpos_lp

private abbrev dictInsertNewFastMidStmt : Stmt :=
  .seq (.assign 7 (.load (.bin .add (.reg 0) (.const 31))))
    (.seq (.assign 8 (.bin .add (.bin .add (.reg 0) (.const 3200)) (.bin .mul (.const 4) (.reg 4))))
      (.seq (.assign 9 (.bin .add (.reg 8) (.reg 4)))
        (.seq (.assign 10 (.bin .add (.reg 9) (.bin .mul (.const 64) (.reg 5))))
          (.seq (.assign 11 (.bin .add (.bin .add (.reg 10) (.bin .mul (.const 2) (.reg 4))) (.const 1)))
            (.seq (.assign 12 (.bin .mul (.const 64) (.reg 6)))
              (.seq (.assign 13 (.load (.bin .add (.bin .add (.reg 9) (.reg 12)) (.const 7))))
                (.seq (.assign 14 (.bin .sub (.reg 3) (.const 1)))
                  (.seq (.store (.bin .add (.reg 8) (.reg 14)) (.reg 13))
                    (.seq (.store (.bin .add (.bin .add (.reg 9) (.reg 12)) (.const 7)) (.reg 3))
                      (.seq (.call 15 (dictIdx "qTabInsert") [.reg 11, .reg 7, .reg 3])
                        dictInsertNewFastTailStmt))))))))))

/-- First part of `dictInsertNewFastMidStmt`: computes section offsets and links entry `t` into
bucket `b0`'s pool chain (`poolNext[t]` and `marr[64*b0 + 7]`), stopping right before `qTabInsert`. -/
private theorem dictInsertNewFast_link_bucket {ctx : TapeCtx} {dbs : DictBigState}
    {t buf k1 k2 val : ℕ} {scr0 scr1 : List ℕ}
    (hg : ctx.Good)
    (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (ht_lt_k : t < ctx.k)
    (hscr0 : scr0.length = 815) (hscr1 : scr1.length = 815)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    {s3 st' : State} {o : Outcome} {cost : ℕ}
    (hs3_r0 : s3.regs 0 = buf)
    (hs3_r3 : s3.regs 3 = t + 1)
    (hs3_r4 : s3.regs 4 = ctx.k)
    (hs3_r5 : s3.regs 5 = ctx.s)
    (hs3_r6 : s3.regs 6 = evalKeyBucketH dbs k1 k2)
    (hw_s3 : WordsOk ctx.w s3)
    (hmem_st1 :
      let stApp : DictBigState :=
        { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
                   pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 }
      let st1 : DictBigState :=
        { stApp with hdr := stApp.hdr.set HDR_TMPBQ (evalKeyBucketQ dbs k1 k2), scr := scr1 }
      memSlice s3.mem buf (dictMemSize ctx.k) = st1.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω dictInsertNewFastMidStmt s3 o st' cost) :
    let b0 := evalKeyBucketH dbs k1 k2
    let bQ0 := evalKeyBucketQ dbs k1 k2
    let stApp : DictBigState :=
      { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
                 pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 }
    let st2 : DictBigState :=
      { stApp with hdr := stApp.hdr.set HDR_TMPBQ bQ0, scr := scr1,
                   poolNext := dbs.poolNext.set t (dbs.marr.getD (META_STRIDE * b0 + 7) 0),
                   marr := dbs.marr.set (META_STRIDE * b0 + 7) (t + 1) }
    ∃ (s13 : State) (c_q : ℕ),
      Runs ctx.w dictProgram ctx.ω
        (.seq (.call 15 (dictIdx "qTabInsert") [.reg 11, .reg 7, .reg 3]) dictInsertNewFastTailStmt)
        s13 o st' c_q ∧
      s13.pos = s3.pos ∧ WordsOk ctx.w s13 ∧
      s13.regs 0 = buf ∧ s13.regs 3 = t + 1 ∧ s13.regs 6 = b0 ∧ s13.regs 7 = bQ0 ∧
      s13.regs 9 = buf + offMeta ctx.k ∧ s13.regs 10 = buf + offQueue ctx.k ∧
      s13.regs 11 = buf + offQTab ctx.k ∧ s13.regs 12 = META_STRIDE * b0 ∧
      memSlice s13.mem buf (dictMemSize ctx.k) = st2.toList ∧
      (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → s13.mem a = s3.mem a) := by
  set b0 := evalKeyBucketH dbs k1 k2
  set bQ0 := evalKeyBucketQ dbs k1 k2
  set stApp : DictBigState :=
    { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
               pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 }
  set st1 : DictBigState := { stApp with hdr := stApp.hdr.set HDR_TMPBQ bQ0, scr := scr1 }
  have hwf_dbs := hc.hbf.wf
  have hwf_app : stApp.WF ctx.k := by
    rcases hwf_dbs with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨by simp [stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr0,
      by simp [stApp, poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hwf_st1 : st1.WF ctx.k := by
    rcases hwf_app with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨by simp [st1, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr1,
      w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hk1 : 1 ≤ ctx.k := by have := hg.hk; unfold K0 at this; omega
  have hmem_w : dictMemSize ctx.k < 2 ^ ctx.w := hc.hbf.hmem_w
  have hs_le : ctx.s ≤ 2 * ctx.k := dictS_le hk1
  have hb0_lt : b0 < ctx.s := by
    unfold b0 evalKeyBucketH TapeCtx.s dictS; rw [hc.hbf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hoff_chain :
      OFF_FIXED = 3200 ∧
      OFF_FIXED + 4 * ctx.k = offPoolNext ctx.k ∧
      offPoolNext ctx.k + ctx.k = offMeta ctx.k ∧
      offMeta ctx.k + META_STRIDE * ctx.s = offQueue ctx.k ∧
      offQueue ctx.k + (2 * ctx.k + 1) = offQTab ctx.k ∧
      offQTab ctx.k + dictBQ * ctx.s ≤ offArena ctx.k ∧
      offArena ctx.k + dictArenaMax ctx.k ≤ dictMemSize ctx.k ∧
      0 < dictArenaMax ctx.k := by
    have := offArena_add_max_le hg.hk
    unfold offArena offQTab offQueue offMeta offPoolNext OFF_FIXED META_STRIDE TapeCtx.s dictArenaMax at *
    omega
  have h1w : 1 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h2w : 2 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h4w : 4 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h7w : 7 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h31w : 31 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h64w : 64 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h3200w : 3200 < 2 ^ ctx.w := by have := hg.hk; unfold K0 at this; unfold dictMemSize at hmem_w; omega
  have hmb_lt : META_STRIDE * b0 + 8 ≤ META_STRIDE * ctx.s := by
    have : META_STRIDE * (b0 + 1) ≤ META_STRIDE * ctx.s := Nat.mul_le_mul_left _ hb0_lt
    unfold META_STRIDE at *; omega
  have hmb_w : buf + offMeta ctx.k + META_STRIDE * b0 < 2 ^ ctx.w := by omega
  have hsub1 := memSlice_big_sub hg.hk hwf_st1 hmem_st1
  obtain ⟨s4, _, _, ha7, r4, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v7, hv7, _, rfl, _⟩ := runs_assign_iff.mp ha7
  have hv7_eq : v7 = bQ0 := by
    have hm31 : s3.mem (buf + 31) = bQ0 := by
      have := memSlice_getD_eq (mem := s3.mem) (a := buf) (n := 32) (j := 31) (by omega)
      rw [← this, hsub1.1]; dsimp only [st1, HDR_TMPBQ]; exact inv_getD_set_self (by rw [hwf_app.1]; omega)
    simp only [Expr.eval, BinOp.eval, hs3_r0, h31w,
      show buf + 31 < 2 ^ ctx.w by omega, ↓reduceIte, Option.map_some, hm31, Option.some.injEq] at hv7
    exact hv7.symm
  subst v7
  obtain ⟨s5, _, _, ha8, r5, _⟩ := runs_seq_of_noRet rfl r4
  obtain ⟨v8, hv8, _, rfl, _⟩ := runs_assign_iff.mp ha8
  have hv8_eq : v8 = buf + offPoolNext ctx.k := by
    have h4kw : 4 * ctx.k < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have hb3200 : buf + 3200 < 2 ^ ctx.w := by omega
    have hbPN : buf + 3200 + 4 * ctx.k < 2 ^ ctx.w := by omega
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
      hs3_r0, hs3_r4, h3200w, hb3200, h4w, h4kw, hbPN, ↓reduceIte, Option.some.injEq] at hv8
    omega
  subst v8
  obtain ⟨s6, _, _, ha9, r6, _⟩ := runs_seq_of_noRet rfl r5
  obtain ⟨v9, hv9, _, rfl, _⟩ := runs_assign_iff.mp ha9
  have hv9_eq : v9 = buf + offMeta ctx.k := by
    have hbM : buf + offPoolNext ctx.k + ctx.k < 2 ^ ctx.w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 8), Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
      hs3_r4, hbM, ↓reduceIte, Option.some.injEq] at hv9
    omega
  subst v9
  obtain ⟨s7, _, _, ha10, r7, _⟩ := runs_seq_of_noRet rfl r6
  obtain ⟨v10, hv10, _, rfl, _⟩ := runs_assign_iff.mp ha10
  have hv10_eq : v10 = buf + offQueue ctx.k := by
    have h64sw : 64 * ctx.s < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have hbQ : buf + offMeta ctx.k + 64 * ctx.s < 2 ^ ctx.w := by unfold META_STRIDE at hoff_chain; omega
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 9), Function.update_of_ne (by decide : (5 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hs3_r5,
      h64w, h64sw, hbQ, ↓reduceIte, Option.some.injEq] at hv10
    unfold META_STRIDE at hoff_chain; omega
  subst v10
  obtain ⟨s8, _, _, ha11, r8, _⟩ := runs_seq_of_noRet rfl r7
  obtain ⟨v11, hv11, _, rfl, _⟩ := runs_assign_iff.mp ha11
  have hv11_eq : v11 = buf + offQTab ctx.k := by
    have h2kw : 2 * ctx.k < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have hbQ2k : buf + offQueue ctx.k + 2 * ctx.k < 2 ^ ctx.w := by omega
    have hbQT : buf + offQueue ctx.k + 2 * ctx.k + 1 < 2 ^ ctx.w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 10), Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 8), Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
      hs3_r4, h2w, h2kw, hbQ2k, h1w, hbQT, ↓reduceIte, Option.some.injEq] at hv11
    omega
  subst v11
  obtain ⟨s9, _, _, ha12, r9, _⟩ := runs_seq_of_noRet rfl r8
  obtain ⟨v12, hv12, _, rfl, _⟩ := runs_assign_iff.mp ha12
  have hv12_eq : v12 = META_STRIDE * b0 := by
    have h64b : 64 * b0 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 11), Function.update_of_ne (by decide : (6 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 9), Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), hs3_r6,
      h64w, h64b, ↓reduceIte, Option.some.injEq] at hv12
    rw [← hv12]; rfl
  subst v12
  obtain ⟨s10, _, _, ha13, r10, _⟩ := runs_seq_of_noRet rfl r9
  obtain ⟨v13, hv13, _, rfl, _⟩ := runs_assign_iff.mp ha13
  have hv13_eq : v13 = dbs.marr.getD (META_STRIDE * b0 + 7) 0 := by
    have hm_old : s3.mem (buf + offMeta ctx.k + META_STRIDE * b0 + 7) = dbs.marr.getD (META_STRIDE * b0 + 7) 0 := by
      have := memSlice_getD_eq (mem := s3.mem) (a := buf + offMeta ctx.k)
        (n := META_STRIDE * dictS ctx.k) (j := META_STRIDE * b0 + 7) (by unfold TapeCtx.s at hmb_lt; omega)
      rw [show buf + offMeta ctx.k + (META_STRIDE * b0 + 7) = buf + offMeta ctx.k + META_STRIDE * b0 + 7 by omega] at this
      rw [← this, hsub1.2.2.2.2.2.2.2.2.2.1]
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 12), Function.update_of_ne (by decide : (9 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 10),
      hmb_w, h7w, show buf + offMeta ctx.k + META_STRIDE * b0 + 7 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.map_some, hm_old, Option.some.injEq] at hv13
    exact hv13.symm
  subst v13
  obtain ⟨s11, _, _, ha14, r11, _⟩ := runs_seq_of_noRet rfl r10
  obtain ⟨v14, hv14, _, rfl, _⟩ := runs_assign_iff.mp ha14
  have hv14_eq : v14 = t := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 13), Function.update_of_ne (by decide : (3 : ℕ) ≠ 12),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 11), Function.update_of_ne (by decide : (3 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), Function.update_of_ne (by decide : (3 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), hs3_r3, h1w,
      show t + 1 - 1 = t by omega, show t < 2 ^ ctx.w by unfold dictMemSize at hmem_w; omega,
      ↓reduceIte, Option.some.injEq] at hv14
    exact hv14.symm
  subst v14
  obtain ⟨s12, _, _, hst_pn, r12, _⟩ := runs_seq_of_noRet rfl r11
  obtain ⟨x_pn, v_pn, hx_pn, hv_pn, _, rfl, _⟩ := runs_store_iff.mp hst_pn
  have hx_pn_eq : x_pn = buf + offPoolNext ctx.k + t := by
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 14), Function.update_of_ne (by decide : (8 : ℕ) ≠ 13),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 12), Function.update_of_ne (by decide : (8 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 10), Function.update_of_ne (by decide : (8 : ℕ) ≠ 9),
      show buf + offPoolNext ctx.k + t < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.some.injEq] at hx_pn
    exact hx_pn.symm
  have hv_pn_eq : v_pn = dbs.marr.getD (META_STRIDE * b0 + 7) 0 := by
    simp only [Expr.eval, Function.update_of_ne (by decide : (13 : ℕ) ≠ 14), Function.update_self,
      Option.some.injEq] at hv_pn
    exact hv_pn.symm
  subst x_pn; subst v_pn
  obtain ⟨s13, _, _, hst_hd, r13, _⟩ := runs_seq_of_noRet rfl r12
  obtain ⟨x_hd, v_hd, hx_hd, hv_hd, _, hs13_eq, _⟩ := runs_store_iff.mp hst_hd
  have hx_hd_eq : x_hd = buf + offMeta ctx.k + META_STRIDE * b0 + 7 := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 14), Function.update_of_ne (by decide : (9 : ℕ) ≠ 13),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 12), Function.update_of_ne (by decide : (9 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (12 : ℕ) ≠ 14), Function.update_of_ne (by decide : (12 : ℕ) ≠ 13),
      Function.update_self, hmb_w, h7w,
      show buf + offMeta ctx.k + META_STRIDE * b0 + 7 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.some.injEq] at hx_hd
    exact hx_hd.symm
  have hv_hd_eq : v_hd = t + 1 := by
    simp only [Expr.eval,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 14), Function.update_of_ne (by decide : (3 : ℕ) ≠ 13),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 12), Function.update_of_ne (by decide : (3 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 10), Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 8), Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
      hs3_r3, Option.some.injEq] at hv_hd
    exact hv_hd.symm
  subst x_hd; subst v_hd
  have hw_s13 : WordsOk ctx.w s13 :=
    (Runs.wordsOk hst_hd (Runs.wordsOk hst_pn (Runs.wordsOk ha14
      (Runs.wordsOk ha13 (Runs.wordsOk ha12 (Runs.wordsOk ha11 (Runs.wordsOk ha10
        (Runs.wordsOk ha9 (Runs.wordsOk ha8 (Runs.wordsOk ha7 hw_s3).1).1).1).1).1).1).1).1).1).1
  set pn1 := dbs.poolNext.set t (dbs.marr.getD (META_STRIDE * b0 + 7) 0)
  set m1 := dbs.marr.set (META_STRIDE * b0 + 7) (t + 1)
  have hmem_st2 : memSlice s13.mem buf (dictMemSize ctx.k) = ({ st1 with poolNext := pn1, marr := m1 } : DictBigState).toList := by
    have ha1 : buf + offPoolNext ctx.k + t = buf + (offPoolNext ctx.k + t) := by omega
    have ha2 : buf + offMeta ctx.k + META_STRIDE * b0 + 7 = buf + (offMeta ctx.k + (META_STRIDE * b0 + 7)) := by omega
    have hpn_lt : offPoolNext ctx.k + t < dictMemSize ctx.k := by omega
    have hm_lt : offMeta ctx.k + (META_STRIDE * b0 + 7) < dictMemSize ctx.k := by omega
    rw [hs13_eq]; dsimp only
    rw [ha1, ha2, memSlice_update_eq hm_lt, memSlice_update_eq hpn_lt, hmem_st1,
        dictBigState_toList_set_poolNext hwf_st1 ht_lt_k]
    have hwf_tmp : ({ st1 with poolNext := pn1 } : DictBigState).WF ctx.k := by
      rcases hwf_st1 with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, _, w15, w16, w17, w18, w19, w20, w21⟩
      exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
        by simp [pn1, hwf_dbs.2.2.2.2.2.2.2.2.2.2.2.2.2.1], w15, w16, w17, w18, w19, w20, w21⟩
    exact dictBigState_toList_set_marr hwf_tmp (by unfold TapeCtx.s at hmb_lt; omega)
  have hfr_s13 : ∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → s13.mem a = s3.mem a := fun a ha => by
    rw [hs13_eq]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨s13, _, r13, by rw [hs13_eq], hw_s13,
    by rw [hs13_eq]; simp [hs3_r0], by rw [hs13_eq]; simp [hs3_r3],
    by rw [hs13_eq]; simp [hs3_r6], by rw [hs13_eq]; simp,
    by rw [hs13_eq]; simp, by rw [hs13_eq]; simp,
    by rw [hs13_eq]; simp, by rw [hs13_eq]; simp,
    hmem_st2, hfr_s13⟩

/-- Middle + tail of `dictInsertNewFast` (after `evalKeyBuckets` writes `b0` to `r6` and `bQ0` to
`buf + 31`): computes pointers, links `t` into bucket `b0`'s pool chain, inserts into `qtab`, and
hands off to `dictInsertNewFast_after_qins`. -/
private theorem dictInsertNewFast_mid_qins {ctx : TapeCtx} {dbs : DictBigState}
    {t buf k1 k2 val : ℕ} {scr0 scr1 : List ℕ}
    (D : DictDetSpecs ctx.w) (hg : ctx.Good)
    (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (ht_lt : t < ctx.K.length) (hk_eq : ctx.K[t] = (k1, k2))
    (hscr0 : scr0.length = 815) (hscr1 : scr1.length = 815)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    {s3 st' : State} {o : Outcome} {cost : ℕ}
    (hs3_pos : s3.pos = (ctx.trace t).2.2)
    (hs3_r0 : s3.regs 0 = buf)
    (hs3_r3 : s3.regs 3 = t + 1)
    (hs3_r4 : s3.regs 4 = ctx.k)
    (hs3_r5 : s3.regs 5 = ctx.s)
    (hs3_r6 : s3.regs 6 = evalKeyBucketH dbs k1 k2)
    (hw_s3 : WordsOk ctx.w s3)
    (hmem_st1 :
      let stApp : DictBigState :=
        { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
                   pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 }
      let st1 : DictBigState :=
        { stApp with hdr := stApp.hdr.set HDR_TMPBQ (evalKeyBucketQ dbs k1 k2), scr := scr1 }
      memSlice s3.mem buf (dictMemSize ctx.k) = st1.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω dictInsertNewFastMidStmt s3 o st' cost) :
    o = .returned 0 ∧
    (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = s3.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      TapeCoupled ctx dbs' (t + 1) st'.pos := by
  have pTab : dictTableMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hqi_proc : dictProgram.procs[dictIdx "qTabInsert"]? = some qTabInsert :=
    pTab.get (n := "qTabInsert") (b := fun _ => qTabInsert) (by simp [dictTableMod])
  set b0 := evalKeyBucketH dbs k1 k2
  set bQ0 := evalKeyBucketQ dbs k1 k2
  set stApp : DictBigState :=
    { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
               pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 }
  set st1 : DictBigState := { stApp with hdr := stApp.hdr.set HDR_TMPBQ bQ0, scr := scr1 }
  set pn1 := dbs.poolNext.set t (dbs.marr.getD (META_STRIDE * b0 + 7) 0)
  set m1 := dbs.marr.set (META_STRIDE * b0 + 7) (t + 1)
  set st2 : DictBigState := { st1 with poolNext := pn1, marr := m1 }
  have hwf_dbs := hc.hbf.wf
  have hqtab_len : dbs.qtab.length = dictBQ * dictS ctx.k := hwf_dbs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwf_st2 : st2.WF ctx.k := by
    rcases hwf_dbs with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨by simp [st2, st1, stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr1,
      by simp [st2, st1, stApp, poolWriteNew, w13], by simp [st2, pn1, w14], by simp [st2, m1, w15],
      w16, w17, w18, w19, w20, w21⟩
  have hb0_app : evalKeyBucketH stApp k1 k2 = b0 := by
    unfold b0 evalKeyBucketH
    have hps_eq : stApp.ps = dbs.ps := by unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    have hH_eq : stApp.hCoeffs = dbs.hCoeffs := by unfold DictBigState.hCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    dsimp only [stApp]; rw [hps_eq, hH_eq]; repeat rw [inv_getD_set_ne (by decide)]
  have hbQ0_app : evalKeyBucketQ stApp k1 k2 = bQ0 := by
    unfold bQ0 evalKeyBucketQ
    have hps_eq : stApp.ps = dbs.ps := by unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    have hHQ_eq : stApp.hqCoeffs = dbs.hqCoeffs := by unfold DictBigState.hqCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    dsimp only [stApp]; rw [hps_eq, hHQ_eq]; repeat rw [inv_getD_set_ne (by decide)]
  have hk1 : 1 ≤ ctx.k := by have := hg.hk; unfold K0 at this; omega
  have ht_lt_k : t < ctx.k := lt_of_lt_of_le ht_lt (le_trans (newInsKeys_length_le ctx.ops) hg.hops_len)
  have hmem_w : dictMemSize ctx.k < 2 ^ ctx.w := hc.hbf.hmem_w
  have hb0_lt : b0 < ctx.s := by
    unfold b0 evalKeyBucketH TapeCtx.s dictS; rw [hc.hbf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbQ0_lt : bQ0 < ctx.s := by
    unfold bQ0 evalKeyBucketQ TapeCtx.s dictS; rw [hc.hbf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hoff_qtab : offQTab ctx.k + dictBQ * dictS ctx.k ≤ dictMemSize ctx.k := by
    have := offArena_add_max_le hg.hk
    unfold offArena offQTab dictArenaMax at *; omega
  obtain ⟨s13, _, r13, hs13_pos, hw_s13, hs13_r0, hs13_r3, hs13_r6, hs13_r7, hs13_r9, hs13_r10,
    hs13_r11, hs13_r12, hmem_st2, hfr_s13⟩ :=
    dictInsertNewFast_link_bucket hg hc ht_lt_k hscr0 hscr1 hbuf
      hs3_r0 hs3_r3 hs3_r4 hs3_r5 hs3_r6 hw_s3 hmem_st1 hrun
  have hsub2 := memSlice_big_sub hg.hk hwf_st2 hmem_st2
  obtain ⟨s14, _, _, hc_qi, r14, _⟩ := runs_seq_of_noRet rfl r13
  obtain ⟨vs_q, body_q, o_q, sb_q, _, ha_q, hp_q, hbod_q, _, hs14_eq, _⟩ := runs_call_iff.mp hc_qi
  rw [hqi_proc, Option.some.injEq] at hp_q; subst hp_q
  have hvs_q : vs_q = [buf + offQTab ctx.k, bQ0, t + 1] := by
    simp only [evalArgs, Expr.eval, hs13_r11, hs13_r7, hs13_r3, Option.some.injEq] at ha_q
    exact ha_q.symm
  subst hvs_q
  have hpos_q : sb_q.pos = s13.pos := by
    simpa [startState] using dictProgram_det_pos_eq isDictDet_qTabInsert hqi_proc hbod_q
  have hqtab_w : buf + offQTab ctx.k + dbs.qtab.length ≤ 2 ^ ctx.w := by rw [hqtab_len]; omega
  have hpre_qi : ((qTabInsertSpec ctx.w).withCost fun _ _ => D.K_qins).pre (dbs.qtab, bQ0, t + 1)
      [buf + offQTab ctx.k, bQ0, t + 1] (heapOfList (buf + offQTab ctx.k) dbs.qtab) D.K_qins := by
    refine ⟨heapOfList (buf + offQTab ctx.k) dbs.qtab, Heap.empty, 0, D.K_qins,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [qTabInsertSpec]
    rw [Assn.iSup_apply]
    refine ⟨buf + offQTab ctx.k, Assn.pure_mul_apply.mpr ⟨⟨rfl, ?_, by unfold dictMemSize at hmem_w; omega⟩,
      assn_list_heapOfList _ _⟩⟩
    rw [hqtab_len]; exact Nat.mul_le_mul_left _ hbQ0_lt
  have hw_stq : WordsOk ctx.w (startState [buf + offQTab ctx.k, bQ0, t + 1] s13.mem s13.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hs_le : ctx.s ≤ 2 * ctx.k := dictS_le hk1
      have hbq_pos : 0 < dictBQ * dictS ctx.k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      rcases hv with rfl | rfl | rfl <;> unfold dictMemSize at * <;> omega) hw_s13.2
  obtain ⟨⟨h_q, c_q, hq_q, hin_q, _, _, hframe_q⟩, _⟩ :=
    Meets.apply_runs D.hQIns hqi_proc rfl hpre_qi
      (heapOfList_in_of_memSlice (by rw [hqtab_len]; exact hsub2.2.2.2.2.2.2.2.2.2.2.2))
      (heapOfList_addrOk hqtab_w) hw_stq hbod_q
  obtain ⟨hq1, hq2, cq1, cq2, hdq, rfl, rfl, hpost_q, hgcq⟩ := hq_q
  dsimp only [Spec.withCost, qTabInsertSpec] at hpost_q
  rw [Assn.iSup_apply] at hpost_q; obtain ⟨pq', hpost_q⟩ := hpost_q
  obtain ⟨⟨hargs_q, hoq_val⟩, hqt_assn⟩ := Assn.pure_mul_apply.mp hpost_q
  have hpq' : pq' = buf + offQTab ctx.k := (List.cons.inj hargs_q).1.symm; subst hpq'
  have hload_lt : ((activeQEntries dbs).filter (fun e => poolEntryBucketQ dbs e = bQ0)).card < dictBQ := by
    have h1 := hc.toStep.activeQEntries_filter_card_le hg bQ0
    have h2 := hg.hQ_load t (by rw [ctx.arrs_length]; omega) bQ0 hbQ0_lt
    exact lt_of_le_of_lt h1 h2
  have hmid := insertNewFastMid_ok_of_load_lt (val := val) hc.hbf (by rw [hc.hplen]; exact ht_lt_k) hscr0 hscr1 hload_lt
  dsimp only at hmid
  rw [hc.hplen] at hmid
  set rMid := dictInsertNewFastMid stApp k1 k2 (t + 1) scr1
  have hbf_mid : BigFastInv ctx.w ctx.k rMid.1 ((ctx.trace t).1.arrive b0) := hmid.2
  have hq_ok : (qTabInsAux dbs.qtab bQ0 dictBQ (t + 1)).2 = true := by
    have : rMid.2 = (qTabInsAux dbs.qtab bQ0 dictBQ (t + 1)).2 := by
      unfold rMid dictInsertNewFastMid; dsimp only; rw [hb0_app, hbQ0_app]; dsimp only [stApp]; split_ifs <;> simp_all
    rw [← this]; exact hmid.1
  have hoq_1 : o_q.value = 1 := by rw [hoq_val, hq_ok]; rfl
  have hs14_mem : s14.mem = sb_q.mem := by rw [hs14_eq]
  have hs14_pos : s14.pos = sb_q.pos := by rw [hs14_eq]
  have hs14_r0 : s14.regs 0 = buf := by rw [hs14_eq]; simp [hs13_r0]
  have hs14_r6 : s14.regs 6 = b0 := by dsimp only [b0]; rw [hs14_eq]; simp [hs13_r6]
  have hs14_r9 : s14.regs 9 = buf + offMeta ctx.k := by rw [hs14_eq]; simp [hs13_r9]
  have hs14_r10 : s14.regs 10 = buf + offQueue ctx.k := by rw [hs14_eq]; simp [hs13_r10]
  have hs14_r12 : s14.regs 12 = META_STRIDE * b0 := by dsimp only [b0]; rw [hs14_eq]; simp [hs13_r12]
  have hs14_r15 : s14.regs 15 = 1 := by rw [hs14_eq]; simp [hoq_1]
  set qt1 := (qTabInsAux dbs.qtab bQ0 dictBQ (t + 1)).1
  have hqt1_len : qt1.length = dictBQ * ctx.s := by
    rw [qTabInsAux_length, hqtab_len]; rfl
  have hmem_qt1 : memSlice sb_q.mem (buf + offQTab ctx.k) (dictBQ * ctx.s) = qt1 := by
    have h1 := memSlice_of_assn_list_mul ⟨hq1, hq2, cq1, cq2, hdq, rfl, rfl, hqt_assn, hgcq⟩ hin_q
    rwa [hqt1_len] at h1
  set st3 : DictBigState := { st2 with qtab := qt1 }
  have hwf_st3 : st3.WF ctx.k := by
    rcases hwf_st2 with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, _, w18, w19, w20, w21⟩
    exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, hqt1_len, w18, w19, w20, w21⟩
  have hmem_st3 : memSlice sb_q.mem buf (dictMemSize ctx.k) = st3.toList :=
    dictBigState_toList_replace_qtab hg.hk hwf_st2 hqt1_len hmem_st2 hmem_qt1
      fun a ha => hframe_q a (heapOfList_apply_none (by rwa [hqtab_len]))
  have hframe_q0 : ∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → sb_q.mem a = s3.mem a := fun a ha =>
    (hframe_q a (heapOfList_apply_none (by rw [hqtab_len]; omega))).trans (hfr_s13 a ha)
  have hrm_eq :
      rMid.1 = if (st3.marr.set (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5)
                    (st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 + 1)).getD
                    (META_STRIDE * evalKeyBucketH dbs k1 k2 + 6) 0 = 0 then
        { st3 with hdr := st3.hdr.set HDR_QTAIL (st3.hdr.getD HDR_QTAIL 0 + 1),
                   marr := (st3.marr.set (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5)
                             (st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 + 1)).set
                             (META_STRIDE * evalKeyBucketH dbs k1 k2 + 6) 1,
                   queue := st3.queue.set (st3.hdr.getD HDR_QTAIL 0) (evalKeyBucketH dbs k1 k2) }
      else { st3 with marr := st3.marr.set (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5)
                                (st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 + 1) } := by
    unfold rMid dictInsertNewFastMid; dsimp only
    rw [hb0_app, hbQ0_app]
    have hq_ok' : (qTabInsAux stApp.qtab bQ0 dictBQ (t + 1)).2 = true := hq_ok
    rw [hq_ok']; simp only [↓reduceIte]
    split_ifs <;> rfl
  have hm5_eq : st3.marr.getD (META_STRIDE * evalKeyBucketH dbs k1 k2 + 5) 0 =
      ((ctx.trace t).1.buckets (evalKeyBucketH dbs k1 k2)).pending := by
    dsimp only [st3, st2, m1, b0]; rw [inv_getD_set_ne (by omega)]
    exact hc.hbf.hMeta_pend b0 hb0_lt
  have hqt_eq : st3.hdr.getD HDR_QTAIL 0 = dbs.hdr.getD HDR_QTAIL 0 := by
    dsimp only [st3, st2, st1, stApp]; rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
  have hrm_fields :
      rMid.1.hdr.getD HDR_POOLLEN 0 = t + 1 ∧
      rMid.1.hdr.getD HDR_BWORD 0 = dbs.hdr.getD HDR_BWORD 0 ∧
      rMid.1.hdr.getD HDR_CASE 0 = dbs.hdr.getD HDR_CASE 0 ∧
      rMid.1.hdr.getD HDR_LOGP 0 = dbs.hdr.getD HDR_LOGP 0 ∧
      rMid.1.hdr.getD HDR_M 0 = dbs.hdr.getD HDR_M 0 ∧
      rMid.1.a1s = dbs.a1s ∧ rMid.1.a2s = dbs.a2s ∧ rMid.1.pBuf = dbs.pBuf ∧
      rMid.1.hBuf = dbs.hBuf ∧ rMid.1.hqBuf = dbs.hqBuf ∧
      rMid.1.pool = poolWriteNew dbs.pool t k1 k2 val := by
    rw [hrm_eq]
    split_ifs
    · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · dsimp only [st3, st2, st1, stApp]; rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
          inv_getD_set_self (by rw [hwf_dbs.1]; unfold HDR_POOLLEN; omega)]
      all_goals (dsimp only [st3, st2, st1, stApp]; repeat rw [inv_getD_set_ne (by decide)])
    · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · dsimp only [st3, st2, st1, stApp]; rw [inv_getD_set_ne (by decide),
          inv_getD_set_self (by rw [hwf_dbs.1]; unfold HDR_POOLLEN; omega)]
      all_goals (dsimp only [st3, st2, st1, stApp]; repeat rw [inv_getD_set_ne (by decide)])
  have hw_s14 : WordsOk ctx.w s14 := (Runs.wordsOk hc_qi hw_s13).1
  obtain ⟨ho_eq, hfr_tail, dbs', hmem_dbs', hc_dbs'⟩ :=
    dictInsertNewFast_after_qins D hg hc ht_lt hk_eq hbuf hwf_st3 hbf_mid hrm_eq hm5_eq hqt_eq hrm_fields
      (hs14_pos.trans (hpos_q.trans (hs13_pos.trans hs3_pos))) hs14_r0 hs14_r6 hs14_r9 hs14_r10 hs14_r12 hs14_r15
      hw_s14 (by rw [hs14_mem]; exact hmem_st3) r14
  exact ⟨ho_eq, fun a ha => (hfr_tail a ha).trans (by rw [hs14_mem]; exact hframe_q0 a ha), dbs', hmem_dbs', hc_dbs'⟩

/-- Exact-tape good-run theorem for `dictInsertNewFast`: when `t < ctx.K.length` and `(k1, k2) = ctx.K[t]`,
starting from `dbs` coupled at `t` with `(k1, k2, val, 1)` appended at pool index `t`, `dictInsertNewFast`
runs without fallback and ends `TapeCoupled` at `t + 1`. -/
private theorem dictInsertNewFast_good_tape {ctx : TapeCtx} {dbs : DictBigState} {t buf k1 k2 val : ℕ}
    {scr0 : List ℕ} (D : DictDetSpecs ctx.w) (hg : ctx.Good)
    (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (ht_lt : t < ctx.K.length) (hk_eq : ctx.K[t] = (k1, k2))
    (hscr0 : scr0.length = 815) (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf, k1, k2, t + 1]) (hpos : st.pos = (ctx.trace t).2.2)
    (hw : WordsOk ctx.w st)
    (hmem : memSlice st.mem buf (dictMemSize ctx.k) =
      ({ dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
                  pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 } : DictBigState).toList)
    (hrun : Runs ctx.w dictProgram ctx.ω
      (dictInsertNewFast (dictIdx "evalKeyBuckets") (dictIdx "qTabInsert") (dictIdx "bgStep"))
      st o st' cost) :
    o = .returned 0 ∧
    (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = st.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      TapeCoupled ctx dbs' (t + 1) st'.pos := by
  have pBgS : dictBgStepMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pTab : dictTableMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hekb_proc : dictProgram.procs[dictIdx "evalKeyBuckets"]? =
      some (evalKeyBuckets (dictIdx "evalKeyZ") (dictIdx "evalPolyBucket")) :=
    pBgS.get (n := "evalKeyBuckets") (b := fun idx => evalKeyBuckets (idx "evalKeyZ")
      (idx "evalPolyBucket")) (by simp [dictBgStepMod])
  have hqi_proc : dictProgram.procs[dictIdx "qTabInsert"]? = some qTabInsert :=
    pTab.get (n := "qTabInsert") (b := fun _ => qTabInsert) (by simp [dictTableMod])
  set stApp : DictBigState :=
    { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
               pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr0 }
  have hwf_dbs := hc.hbf.wf
  have hwf_app : stApp.WF ctx.k := by
    rcases hwf_dbs with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨by simp [stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr0,
      by simp [stApp, poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hk1 : 1 ≤ ctx.k := by have := hg.hk; unfold K0 at this; omega
  have hK_le : ctx.K.length ≤ ctx.k := le_trans (newInsKeys_length_le ctx.ops) hg.hops_len
  have ht_lt_k : t < ctx.k := lt_of_lt_of_le ht_lt hK_le
  have hmem_w : dictMemSize ctx.k < 2 ^ ctx.w := hc.hbf.hmem_w
  have hs_le : ctx.s ≤ 2 * ctx.k := dictS_le hk1
  have hbuf_fix : buf + OFF_FIXED ≤ 2 ^ ctx.w := by
    have hk_ge := hg.hk; unfold K0 at hk_ge; unfold dictMemSize at hbuf; unfold OFF_FIXED; linarith
  have hbuf_ar : buf + offArena ctx.k + dictArenaMax ctx.k ≤ 2 ^ ctx.w := by
    have := offArena_add_max_le hg.hk; omega
  have hoff_chain :
      OFF_FIXED = 3200 ∧
      OFF_FIXED + 4 * ctx.k = offPoolNext ctx.k ∧
      offPoolNext ctx.k + ctx.k = offMeta ctx.k ∧
      offMeta ctx.k + META_STRIDE * ctx.s = offQueue ctx.k ∧
      offQueue ctx.k + (2 * ctx.k + 1) = offQTab ctx.k ∧
      offQTab ctx.k + dictBQ * ctx.s ≤ offArena ctx.k ∧
      offArena ctx.k + dictArenaMax ctx.k ≤ dictMemSize ctx.k ∧
      0 < dictArenaMax ctx.k := by
    have := offArena_add_max_le hg.hk
    unfold offArena offQTab offQueue offMeta offPoolNext OFF_FIXED META_STRIDE TapeCtx.s dictArenaMax at *
    omega
  have h1w : 1 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h2w : 2 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h4w : 4 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h5w : 5 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h6w : 6 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h7w : 7 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h14w : 14 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h31w : 31 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h64w : 64 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h3200w : 3200 < 2 ^ ctx.w := by have := hg.hk; unfold K0 at this; unfold dictMemSize at hmem_w; omega
  have hsub0 := memSlice_big_sub hg.hk hwf_app hmem
  have hhdr_app : ∀ j < 32, st.mem (buf + j) = stApp.hdr.getD j 0 := fun j hj => by
    rw [← hsub0.1, memSlice_getD_eq hj]
  -- Invert `dictInsertNewFast` lines 108-121: `k, s, b := ekb, bQ, ptrs, mb, oldHead, e1, 2 stores, ok := qins`
  unfold dictInsertNewFast at hrun
  obtain ⟨s1, _, _, ha4, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v4, hv4, _, rfl, _⟩ := runs_assign_iff.mp ha4
  have hv4_eq : v4 = ctx.k := by
    have hm0 : st.mem buf = ctx.k := by
      have := hhdr_app 0 (by omega); simp only [add_zero] at this
      rw [this]; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]; exact hc.hbf.hK
    simp only [Expr.eval, hregs, argRegs, List.getD_cons_zero, Option.map_some, hm0,
      Option.some.injEq] at hv4; exact hv4.symm
  subst v4
  obtain ⟨s2, _, _, ha5, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨v5, hv5, _, rfl, _⟩ := runs_assign_iff.mp ha5
  have hv5_eq : v5 = ctx.s := by
    have hm6 : st.mem (buf + 6) = ctx.s := by
      rw [hhdr_app 6 (by omega)]; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]; exact hc.hbf.hS
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), hregs, argRegs,
      List.getD_cons_zero, h6w, show buf + 6 < 2 ^ ctx.w by unfold OFF_FIXED at hbuf_fix; omega,
      ↓reduceIte, Option.map_some, hm6, Option.some.injEq] at hv5
    exact hv5.symm
  subst v5
  obtain ⟨s3, _, _, hc_ekb, r3, _⟩ := runs_seq_of_noRet rfl r2
  obtain ⟨vs_e, body_e, o_e, sb_e, _, ha_e, hp_e, hbod_e, _, hs3_eq, _⟩ := runs_call_iff.mp hc_ekb
  rw [hekb_proc, Option.some.injEq] at hp_e; subst hp_e
  have hvs_e : vs_e = [buf, k1, k2] := by
    simp only [evalArgs, Expr.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 5), Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 5), Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
      hregs, argRegs, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq] at ha_e
    exact ha_e.symm
  subst hvs_e
  have hpos_e : sb_e.pos = st.pos := by
    simpa [startState] using dictProgram_det_pos_eq isDictDet_evalKeyBuckets hekb_proc hbod_e
  -- Apply `D.hEKB` on `stApp.fixedAssn buf`!
  have hekb_pre : EvalKeyBucketsPre ctx.w stApp := by
    have hpre0 := hc.hbf.toEvalKeyBucketsPre
    have hhv : DictHashValid ctx.w stApp.hdr stApp.a1s stApp.a2s stApp.ps stApp.mus := by
      have hps_eq : stApp.ps = dbs.ps := by
        unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      have hmus_eq : stApp.mus = dbs.mus := by
        unfold DictBigState.mus; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      rw [hps_eq, hmus_eq]
      exact dictHashValid_congr_hdr hpre0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [stApp, hwf_dbs.1, HDR_SIZE])
        (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide))
        (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide))
    refine ⟨hwf_app.1, hwf_app.2.1, hwf_app.2.2.1, hwf_app.2.2.2.1, hwf_app.2.2.2.2.1,
      hwf_app.2.2.2.2.2.1, hwf_app.2.2.2.2.2.2.1, hwf_app.2.2.2.2.2.2.2.1,
      hwf_app.2.2.2.2.2.2.2.2.1, hwf_app.2.2.2.2.2.2.2.2.2.1, hwf_app.2.2.2.2.2.2.2.2.2.2.1,
      hwf_app.2.2.2.2.2.2.2.2.2.2.2.1, hhv, ?_, ?_⟩
    · have h1 : stApp.hCoeffs = dbs.hCoeffs := by unfold DictBigState.hCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      have h2 : stApp.ps = dbs.ps := by unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      rw [h1, h2]; dsimp only [stApp]
      rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
      exact hpre0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · have h1 : stApp.hqCoeffs = dbs.hqCoeffs := by unfold DictBigState.hqCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      have h2 : stApp.ps = dbs.ps := by unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      rw [h1, h2]; dsimp only [stApp]
      rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
      exact hpre0.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpre_ekb : ((evalKeyBucketsSpec ctx.w).withCost fun _ _ => D.K_ekb).pre (stApp, k1, k2)
      [buf, k1, k2] (heapOfList buf stApp.fixedList) D.K_ekb := by
    refine ⟨heapOfList buf stApp.fixedList, Heap.empty, 0, D.K_ekb,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [evalKeyBucketsSpec]
    rw [Assn.iSup_apply]
    refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hekb_pre, hbuf_fix⟩, ?_⟩⟩
    rw [stApp.fixedAssn_eq_list hwf_app buf]; exact assn_list_heapOfList buf _
  have hmem_fix0 : memSlice st.mem buf OFF_FIXED = stApp.fixedList := by
    have hsp := memSlice_take_eq (mem := st.mem) (a := buf) (m := OFF_FIXED) (n := dictMemSize ctx.k)
      (by have hk_ge := hg.hk; unfold K0 at hk_ge; unfold OFF_FIXED dictMemSize; omega)
    rw [← hsp, hmem, DictBigState.toList, ← stApp.fixedList_length hwf_app, List.take_left]
  have hw_ste : WordsOk ctx.w (startState [buf, k1, k2] st.mem st.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · unfold dictMemSize at hbuf; omega
      · simpa [hregs, argRegs] using hw.1 1
      · simpa [hregs, argRegs] using hw.1 2) hw.2
  obtain ⟨⟨h_e, c_e, hq_e, hin_e, _, _, hframe_e⟩, hw_sbe⟩ :=
    Meets.apply_runs D.hEKB hekb_proc rfl hpre_ekb
      (heapOfList_in_of_memSlice (by rw [stApp.fixedList_length hwf_app]; exact hmem_fix0))
      (heapOfList_addrOk (by rw [stApp.fixedList_length hwf_app]; exact hbuf_fix))
      hw_ste hbod_e
  obtain ⟨he1, he2, ce1, ce2, hde, rfl, rfl, hpost_e, hgce⟩ := hq_e
  dsimp only [Spec.withCost, evalKeyBucketsSpec] at hpost_e
  rw [Assn.iSup_apply] at hpost_e; obtain ⟨buf_e, hpost_e⟩ := hpost_e
  rw [Assn.iSup_apply] at hpost_e; obtain ⟨scr1, hpost_e⟩ := hpost_e
  obtain ⟨⟨hargs_e, hscr1_len, hoe_val⟩, hfix_e⟩ := Assn.pure_mul_apply.mp hpost_e
  have hbuf_e : buf_e = buf := (List.cons.inj hargs_e).1.symm; subst buf_e
  set b0 := evalKeyBucketH stApp k1 k2
  set bQ0 := evalKeyBucketQ stApp k1 k2
  have hb0_dbs : b0 = evalKeyBucketH dbs k1 k2 := by
    unfold b0 evalKeyBucketH
    have hps_eq : stApp.ps = dbs.ps := by unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    have hH_eq : stApp.hCoeffs = dbs.hCoeffs := by unfold DictBigState.hCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    dsimp only [stApp]; rw [hps_eq, hH_eq]
    repeat rw [inv_getD_set_ne (by decide)]
  have hbQ0_dbs : bQ0 = evalKeyBucketQ dbs k1 k2 := by
    unfold bQ0 evalKeyBucketQ
    have hps_eq : stApp.ps = dbs.ps := by unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    have hHQ_eq : stApp.hqCoeffs = dbs.hqCoeffs := by unfold DictBigState.hqCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
    dsimp only [stApp]; rw [hps_eq, hHQ_eq]
    repeat rw [inv_getD_set_ne (by decide)]
  have hb0_lt : b0 < ctx.s := by
    rw [hb0_dbs]; unfold evalKeyBucketH TapeCtx.s dictS; rw [hc.hbf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbQ0_lt : bQ0 < ctx.s := by
    rw [hbQ0_dbs]; unfold evalKeyBucketQ TapeCtx.s dictS; rw [hc.hbf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  set st1 : DictBigState := { stApp with hdr := stApp.hdr.set HDR_TMPBQ bQ0, scr := scr1 }
  have hwf_st1 : st1.WF ctx.k := by
    rcases hwf_app with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨by simp [st1, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr1_len,
      w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hmem_st1 : memSlice sb_e.mem buf (dictMemSize ctx.k) = st1.toList := by
    have hfix1 : memSlice sb_e.mem buf OFF_FIXED = st1.fixedList := by
      have hA : (Assn.list buf st1.fixedList * Assn.gc) (he1.union he2) (ce1 + ce2) := by
        rw [← st1.fixedAssn_eq_list hwf_st1 buf]
        exact ⟨he1, he2, ce1, ce2, hde, rfl, rfl, hfix_e, hgce⟩
      have h1 := memSlice_of_assn_list_mul hA hin_e
      rwa [st1.fixedList_length hwf_st1] at h1
    exact dictBigState_toList_replace_fixed hg.hk hwf_app hwf_st1 hmem hfix1
      (fun a ha1 _ => hframe_e a (heapOfList_apply_none (Or.inr (by rw [stApp.fixedList_length hwf_app]; exact ha1)))) rfl
  have hs3_mem : s3.mem = sb_e.mem := by rw [hs3_eq]
  have hs3_pos : s3.pos = sb_e.pos := by rw [hs3_eq]
  have hs3_r0 : s3.regs 0 = buf := by rw [hs3_eq]; simp [hregs, argRegs]
  have hs3_r3 : s3.regs 3 = t + 1 := by rw [hs3_eq]; simp [hregs, argRegs]
  have hs3_r4 : s3.regs 4 = ctx.k := by rw [hs3_eq]; simp
  have hs3_r5 : s3.regs 5 = ctx.s := by rw [hs3_eq]; simp
  have hs3_r6 : s3.regs 6 = evalKeyBucketH dbs k1 k2 := by rw [hs3_eq]; simp [hoe_val, hb0_dbs]
  have hw_s3 : WordsOk ctx.w s3 := (Runs.wordsOk hc_ekb (Runs.wordsOk ha5 (Runs.wordsOk ha4 hw).1).1).1
  have hmem_st1' :
      let st1' : DictBigState :=
        { stApp with hdr := stApp.hdr.set HDR_TMPBQ (evalKeyBucketQ dbs k1 k2), scr := scr1 }
      memSlice s3.mem buf (dictMemSize ctx.k) = st1'.toList := by
    rw [hs3_mem, ← hbQ0_dbs]; exact hmem_st1
  obtain ⟨ho_eq, hfr_mid, dbs', hmem_dbs', hc_dbs'⟩ :=
    dictInsertNewFast_mid_qins D hg hc ht_lt hk_eq hscr0 hscr1_len hbuf
      (hs3_pos.trans (hpos_e.trans hpos)) hs3_r0 hs3_r3 hs3_r4 hs3_r5 hs3_r6 hw_s3 hmem_st1' r3
  refine ⟨ho_eq, fun a ha => (hfr_mid a ha).trans ?_, dbs', hmem_dbs', hc_dbs'⟩
  rw [hs3_mem]
  exact hframe_e a (heapOfList_apply_none (by rw [stApp.fixedList_length hwf_app]; omega))

/-- Exact-tape good-run theorem for `dictLookup` (`K0 ≤ k`, `TapeCoupled`): runs in
`≤ K_dictFindFast + 100 ≤ C_dictOp` steps, preserves `TapeCoupled` at the same `(t, pos)`, and
returns the exact `DictState` lookup answer. -/
theorem dictLookup_good_tape {ctx : TapeCtx} {dbs : DictBigState} {ds : DictState}
    {t buf k1 k2 pOut outVal0 : ℕ}
    (S : DictProgramSpecs ctx.w) (hSff : S.K_ff = K_dictFindFast) (hg : ctx.Good)
    (hfull : DictFullInv ctx.w ctx.k (.big dbs) ds) (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    (hdisj : pOut < buf ∨ buf + dictMemSize ctx.k ≤ pOut)
    (hpOut_w : pOut < 2 ^ ctx.w)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf, k1, k2, pOut]) (hpos : st.pos = (ctx.trace t).2.2)
    (hw : WordsOk ctx.w st) (hpOut_eq : st.mem pOut = outVal0)
    (hmem : memSlice st.mem buf (dictMemSize ctx.k) = dbs.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω (dictLookup (dictIdx "dictFindEntry")) st o st' cost) :
    cost ≤ C_dictOp ∧ st'.pos = (ctx.trace t).2.2 ∧
    (match ds (k1, k2) with
     | none => o = .returned 0 ∧ st'.mem pOut = outVal0
     | some v => o = .returned 1 ∧ st'.mem pOut = v) ∧
    (∀ a, a ≠ pOut → (a < buf ∨ buf + dictMemSize ctx.k ≤ a) → st'.mem a = st.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      DictFullInv ctx.w ctx.k (.big dbs') ds ∧
      TapeCoupled ctx dbs' t st'.pos := by
  have pOps : dictOps1Mod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hlk_proc : dictProgram.procs[dictIdx "dictLookup"]? = some (dictLookup (dictIdx "dictFindEntry")) :=
    pOps.get (n := "dictLookup") (b := fun idx => dictLookup (idx "dictFindEntry")) (by simp [dictOps1Mod])
  have hpos_eq : st'.pos = st.pos := dictProgram_det_pos_eq isDictDet_dictLookup hlk_proc hrun
  have hwf := hc.hbf.wf
  have hfast : (DictMemState.big dbs).isFast = true := by
    simp only [DictMemState.isFast, hc.hbf.hfb, decide_true]
  set h0 := (heapOfList buf dbs.toList).union (Heap.single pOut outVal0)
  have hd0 : (heapOfList buf dbs.toList).Disjoint (Heap.single pOut outVal0) :=
    (Heap.disjoint_single_left.mpr (heapOfList_apply_none (by rw [dbs.toList_length hg.hk hwf]; exact hdisj))).symm
  have hpre : ((dictLookupSpec ctx.w).withCost fun x _ =>
      (if x.2.1.isFast then S.K_ff else S.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100).pre
      (ctx.k, .big dbs, k1, k2, outVal0) [buf, k1, k2, pOut] h0 (S.K_ff + 100) := by
    refine ⟨h0, Heap.empty, 0, S.K_ff + 100,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
    · dsimp only [dictLookupSpec]
      rw [Assn.iSup_apply]; refine ⟨buf, ?_⟩
      rw [Assn.iSup_apply]; refine ⟨pOut, ?_⟩
      refine ⟨heapOfList buf dbs.toList, Heap.single pOut outVal0, 0, 0, hd0, rfl, (add_zero 0).symm, ?_, ⟨rfl, rfl⟩⟩
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull.toFindReady, hfull.findEntryVal_bound k1 k2⟩, ?_⟩
      change dbs.toAssn buf ctx.k _ 0
      rw [dbs.toAssn_eq_list hwf buf]; exact assn_list_heapOfList buf _
    · simp only [hfast, ↓reduceIte]; exact ⟨rfl, rfl⟩
  have hin0 : h0.In st.mem :=
    (Heap.in_union hd0).mpr ⟨heapOfList_in_of_memSlice (by rw [dbs.toList_length hg.hk hwf]; exact hmem),
      fun a v hav => by simp only [Heap.single] at hav; split_ifs at hav with heq; subst heq; rw [hpOut_eq]; exact Option.some.inj hav⟩
  have hok0 : h0.AddrOk ctx.w :=
    Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by rw [dbs.toList_length hg.hk hwf]; exact hbuf),
      fun a v hav => by simp only [Heap.single] at hav; split_ifs at hav with heq; subst heq; exact hpOut_w⟩
  obtain ⟨⟨h', c', hq, hin', _, hcost, hframe⟩, _⟩ :=
    Meets.apply_runs S.hLookup hlk_proc hregs hpre hin0 hok0 hw hrun
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
  dsimp only [Spec.withCost, dictLookupSpec] at hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨pOut', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨ms', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨outVal', hpost⟩ := hpost
  obtain ⟨hm1, hm2, cm1, cm2, hdm, rfl, rfl, hms_pure, hpt_a⟩ := hpost
  obtain ⟨⟨hargs, ho_val, hout', _, hrel⟩, hms_a⟩ := Assn.pure_mul_apply.mp hms_pure
  have hbuf' : buf' = buf := (List.cons.inj hargs).1.symm; subst buf'
  have hpOut' : pOut' = pOut :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2).2).1.symm
  subst pOut'
  have hcm1 : 0 ≤ cm1 := noDebt_dictMemState hm1 cm1 hms_a
  have hcm2 : 0 ≤ cm2 := Assn.noDebt_pointsTo _ _ hm2 cm2 hpt_a
  have hc2 : 0 ≤ c2 := Assn.noDebt_gc h2 c2 hgc
  have hcost_le : cost ≤ C_dictOp := by
    have := le_C_dictOp_fast; rw [← hSff] at this; omega
  cases ms' with
  | small _ => exact False.elim hrel
  | big dbs' =>
    obtain ⟨scr', hscr'_len, rfl⟩ := hrel
    have hfull' : DictFullInv ctx.w ctx.k (.big { dbs with scr := scr' }) ds :=
      (hfull.lookup_preserves (ms' := .big { dbs with scr := scr' }) ⟨scr', hscr'_len, rfl⟩).1
    have hwf' : ({ dbs with scr := scr' } : DictBigState).WF ctx.k := hfull'.1.hwf.2
    have hslice' : memSlice st'.mem buf (dictMemSize ctx.k) = ({ dbs with scr := scr' } : DictBigState).toList := by
      have hA : (({ dbs with scr := scr' } : DictBigState).toAssn buf ctx.k * Assn.gc) (hm1.union (hm2.union h2)) (cm1 + (cm2 + c2)) := by
        refine ⟨hm1, hm2.union h2, cm1, cm2 + c2, ?_, rfl, rfl, hms_a, ?_⟩
        · exact Heap.disjoint_union_right.mpr ⟨hdm, (Heap.disjoint_union_left.mp hd).1⟩
        · change 0 ≤ cm2 + c2; omega
      rw [Heap.union_assoc] at hin'
      exact memSlice_of_big_toAssn hg.hk hwf' hA hin'
    have hmem_pOut' : st'.mem pOut = outVal' := by
      rcases hpt_a with ⟨rfl, _⟩
      exact ((Heap.in_union hdm).mp hin'.of_union_left).2 pOut outVal' (by simp [Heap.single])
    have hans := hfull.lookup_ans k1 k2 outVal0
    have ho_ret : o = .returned o.value := by
      unfold dictLookup at hrun
      obtain ⟨_, _, _, _, r1, _⟩ := runs_seq_of_noRet rfl hrun
      rcases runs_seq_iff.mp r1 with ⟨_, _, _, ho1, _⟩ | ⟨_, _, _, _, r2, _⟩
      · rw [ho1]; rfl
      · obtain ⟨_, _, _, _, r3, _⟩ := runs_seq_of_noRet rfl r2
        obtain ⟨_, _, _, _, r4, _⟩ := runs_seq_of_noRet rfl r3
        obtain ⟨_, _, _, _, r5, _⟩ := runs_seq_of_noRet rfl r4
        obtain ⟨_, _, _, _, r6, _⟩ := runs_seq_of_noRet rfl r5
        obtain ⟨_, _, _, _, r7, _⟩ := runs_seq_of_noRet rfl r6
        rcases runs_seq_iff.mp r7 with ⟨_, _, _, ho2, _⟩ | ⟨_, _, _, _, r8, _⟩
        · rw [ho2]; rfl
        · obtain ⟨_, _, _, _, r9, _⟩ := runs_seq_of_noRet rfl r8
          obtain ⟨_, _, ho_r, _, _⟩ := runs_ret_iff.mp r9; rw [ho_r]; rfl
    have hbf' : BigFastInv ctx.w ctx.k { dbs with scr := scr' } (ctx.trace t).1 :=
      hc.hbf.congr_scr_val_pres hwf' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ => ⟨rfl, rfl⟩)
    refine ⟨hcost_le, hpos_eq.trans hpos, ?_, ?_, { dbs with scr := scr' }, hslice', hfull', ?_⟩
    · cases hds : ds (k1, k2) with
      | none =>
        rw [hds] at hans; dsimp only at hans
        rw [ho_ret, ho_val, hmem_pOut', hout', hans]; exact ⟨rfl, rfl⟩
      | some v =>
        rw [hds] at hans; dsimp only at hans
        rw [ho_ret, ho_val, hmem_pOut', hout', hans]; exact ⟨rfl, rfl⟩
    · intro a hne ha
      apply hframe a
      have h1 : heapOfList buf dbs.toList a = none := heapOfList_apply_none (by rw [dbs.toList_length hg.hk hwf]; exact ha)
      have h2 : Heap.single pOut outVal0 a = none := by simp [Heap.single, hne]
      simp [h0, Heap.union, h1, h2]
    · exact ⟨hc.ht_le, hc.hplen, hc.hbw, hc.hic, hc.ha1, hc.ha2, hc.hlogp, hc.hM,
        hc.hP, hc.hH, hc.hHQ, hc.hpool_keys, hbf', hpos_eq.trans hpos⟩

/-- Exact-tape good-run theorem for `dictDelete` (`K0 ≤ k`, `TapeCoupled`): runs in
`≤ K_dictFindFast + 90 ≤ C_dictOp` steps, preserves `TapeCoupled` at the same `(t, pos)`, and
updates the dictionary state to `DictState.delete ds k1 k2`. -/
theorem dictDelete_good_tape {ctx : TapeCtx} {dbs : DictBigState} {ds : DictState}
    {t buf k1 k2 : ℕ}
    (S : DictProgramSpecs ctx.w) (hSff : S.K_ff = K_dictFindFast) (hg : ctx.Good)
    (hfull : DictFullInv ctx.w ctx.k (.big dbs) ds) (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf, k1, k2]) (hpos : st.pos = (ctx.trace t).2.2)
    (hw : WordsOk ctx.w st)
    (hmem : memSlice st.mem buf (dictMemSize ctx.k) = dbs.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω (dictDelete (dictIdx "dictFindEntry")) st o st' cost) :
    cost ≤ C_dictOp ∧ st'.pos = (ctx.trace t).2.2 ∧
    (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = st.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      DictFullInv ctx.w ctx.k (.big dbs') ((DictOp.delete k1 k2).eval ds).1 ∧
      TapeCoupled ctx dbs' t st'.pos := by
  have pOps : dictOps1Mod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hdel_proc : dictProgram.procs[dictIdx "dictDelete"]? = some (dictDelete (dictIdx "dictFindEntry")) :=
    pOps.get (n := "dictDelete") (b := fun idx => dictDelete (idx "dictFindEntry")) (by simp [dictOps1Mod])
  have hpos_eq : st'.pos = st.pos := dictProgram_det_pos_eq isDictDet_dictDelete hdel_proc hrun
  have hwf := hc.hbf.wf
  have hfast : (DictMemState.big dbs).isFast = true := by simp only [DictMemState.isFast, hc.hbf.hfb, decide_true]
  have hpre : ((dictDeleteSpec ctx.w).withCost fun x _ =>
      (if x.2.1.isFast then S.K_ff else S.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90).pre
      (ctx.k, .big dbs, k1, k2) [buf, k1, k2] (heapOfList buf dbs.toList) (S.K_ff + 90) := by
    refine ⟨heapOfList buf dbs.toList, Heap.empty, 0, S.K_ff + 90,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
    · dsimp only [dictDeleteSpec]
      rw [Assn.iSup_apply]; refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull.toFindReady, hfull.findEntryVal_bound k1 k2⟩, ?_⟩⟩
      change dbs.toAssn buf ctx.k _ 0
      rw [dbs.toAssn_eq_list hwf buf]; exact assn_list_heapOfList buf _
    · simp only [hfast, ↓reduceIte]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨h', c', hq, hin', _, hcost, hframe⟩, _⟩ :=
    Meets.apply_runs S.hDelete hdel_proc hregs hpre
      (heapOfList_in_of_memSlice (by rw [dbs.toList_length hg.hk hwf]; exact hmem))
      (heapOfList_addrOk (by rw [dbs.toList_length hg.hk hwf]; exact hbuf)) hw hrun
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
  dsimp only [Spec.withCost, dictDeleteSpec] at hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨ms', hpost⟩ := hpost
  obtain ⟨⟨hargs, _, hwf_ms', hrel⟩, hms_assn⟩ := Assn.pure_mul_apply.mp hpost
  have hbuf' : buf' = buf := (List.cons.inj hargs).1.symm; subst buf'
  have hc1 : 0 ≤ c1 := noDebt_dictMemState h1 c1 hms_assn
  have hc2 : 0 ≤ c2 := Assn.noDebt_gc h2 c2 hgc
  have hcost_le : cost ≤ C_dictOp := by have := le_C_dictOp_fast; rw [← hSff] at this; omega
  cases ms' with
  | small _ => exact False.elim hrel
  | big dbs' =>
    have hfull' : DictFullInv ctx.w ctx.k (.big dbs') ((DictOp.delete k1 k2).eval ds).1 :=
      (hfull.delete_preserves hwf_ms' hrel).1
    have hwf' : dbs'.WF ctx.k := hfull'.1.hwf.2
    have hslice' : memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList :=
      memSlice_of_big_toAssn hg.hk hwf' ⟨h1, h2, c1, c2, hd, rfl, rfl, hms_assn, hgc⟩ hin'
    obtain ⟨scr', _, hdel_eq⟩ := hrel
    have hkeys : ∀ i, dbs'.pool.getD (4 * i) 0 = dbs.pool.getD (4 * i) 0 ∧
        dbs'.pool.getD (4 * i + 1) 0 = dbs.pool.getD (4 * i + 1) 0 := by
      intro i
      rw [hdel_eq]; dsimp only [dictDeletePool]
      split_ifs
      · exact ⟨rfl, rfl⟩
      · exact ⟨inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)⟩
    have hbf' : BigFastInv ctx.w ctx.k dbs' (ctx.trace t).1 := by
      have hf : dbs'.hdr = dbs.hdr ∧ dbs'.a1s = dbs.a1s ∧ dbs'.a2s = dbs.a2s ∧
          dbs'.pBuf = dbs.pBuf ∧ dbs'.muBuf = dbs.muBuf ∧ dbs'.hBuf = dbs.hBuf ∧
          dbs'.hqBuf = dbs.hqBuf ∧ dbs'.wg1Buf = dbs.wg1Buf ∧ dbs'.wg2Buf = dbs.wg2Buf ∧
          dbs'.woldg1Buf = dbs.woldg1Buf ∧ dbs'.woldg2Buf = dbs.woldg2Buf ∧
          dbs'.poolNext = dbs.poolNext ∧ dbs'.marr = dbs.marr ∧ dbs'.queue = dbs.queue ∧
          dbs'.qtab = dbs.qtab ∧ dbs'.wBuf = dbs.wBuf ∧ dbs'.pow2 = dbs.pow2 ∧
          dbs'.arena = dbs.arena := by
        rw [hdel_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact hc.hbf.congr_scr_val_pres hwf' hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
        hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.1
        hf.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.1
        hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hkeys
    have hf2 : dbs'.hdr = dbs.hdr ∧ dbs'.a1s = dbs.a1s ∧ dbs'.a2s = dbs.a2s ∧
        dbs'.ps = dbs.ps ∧ dbs'.hCoeffs = dbs.hCoeffs ∧ dbs'.hqCoeffs = dbs.hqCoeffs := by
      rw [hdel_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hcost_le, hpos_eq.trans hpos,
      fun a ha => hframe a (heapOfList_apply_none (by rw [dbs.toList_length hg.hk hwf]; exact ha)),
      dbs', hslice', hfull', ?_⟩
    exact ⟨hc.ht_le, hf2.1 ▸ hc.hplen, hf2.1 ▸ hc.hbw, hf2.1 ▸ hc.hic,
      hf2.2.1 ▸ hc.ha1, hf2.2.2.1 ▸ hc.ha2, hf2.1 ▸ hc.hlogp, hf2.1 ▸ hc.hM,
      hf2.2.2.2.1 ▸ hc.hP, hf2.2.2.2.2.1 ▸ hc.hH, hf2.2.2.2.2.2 ▸ hc.hHQ,
      fun j hj => by rw [(hkeys j).1, (hkeys j).2]; exact hc.hpool_keys j hj,
      hbf', hpos_eq.trans hpos⟩

private theorem dictInsert_good_tape_new {ctx : TapeCtx} {dbs : DictBigState}
    {t buf k1 k2 val uReg : ℕ} {scr1 : List ℕ}
    (D : DictDetSpecs ctx.w)
    (hg : ctx.Good)
    (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (ht_lt : t < ctx.K.length) (hk_eq : ctx.K[t] = (k1, k2))
    (hscr1_len : scr1.length = 815)
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    (hinf_proc : dictProgram.procs[dictIdx "dictInsertNewFast"]? =
      some (dictInsertNewFast (dictIdx "evalKeyBuckets") (dictIdx "qTabInsert") (dictIdx "bgStep")))
    {s st' : State} {o : Outcome} {cost : ℕ}
    (hrun : Runs ctx.w dictProgram ctx.ω
      (.seq (.assign 8 (.load (.bin .add (.reg 0) (.const 4))))
      (.seq (.assign 7 (.bin .mul (.const 4) (.reg 8)))
      (.seq (.store (.bin .add (.reg 6) (.reg 7)) (.reg 1))
      (.seq (.store (.bin .add (.bin .add (.reg 6) (.reg 7)) (.const 1)) (.reg 2))
      (.seq (.store (.bin .add (.bin .add (.reg 6) (.reg 7)) (.const 2)) (.reg 3))
      (.seq (.store (.bin .add (.bin .add (.reg 6) (.reg 7)) (.const 3)) (.const 1))
      (.seq (.assign 4 (.bin .add (.reg 8) (.const 1)))
      (.seq (.store (.bin .add (.reg 0) (.const 4)) (.reg 4))
      (.seq (.cond (.reg 5)
        (.seq (.assign 9 (.load (.bin .add (.reg 0) (.const 3))))
          (.cond (.bin .eq (.reg 9) (.const 0))
            (.call uReg (dictIdx "dictInsertNewFast") [.reg 0, .reg 1, .reg 2, .reg 4]) .nop))
        .nop)
      (.ret (.const 0))))))))))) s o st' cost)
    (hr0 : s.regs 0 = buf) (hr1 : s.regs 1 = k1) (hr2 : s.regs 2 = k2)
    (hr3 : s.regs 3 = val) (hr5 : s.regs 5 = 1) (hr6 : s.regs 6 = buf + 3200)
    (hpos : s.pos = (ctx.trace t).2.2)
    (hk1_w : k1 < 2 ^ ctx.w) (hk2_w : k2 < 2 ^ ctx.w) (hval_w : val < 2 ^ ctx.w)
    (hw_mem : ∀ a, s.mem a < 2 ^ ctx.w)
    (hmem_s : memSlice s.mem buf (dictMemSize ctx.k) = ({ dbs with scr := scr1 } : DictBigState).toList) :
    ∃ dbs_inf : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs_inf.toList ∧
      TapeCoupled ctx dbs_inf (t + 1) st'.pos := by
  have hwf := hc.hbf.wf
  have hwf_fe : ({ dbs with scr := scr1 } : DictBigState).WF ctx.k := by
    rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr1_len, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hsub_fe := memSlice_big_sub hg.hk hwf_fe hmem_s
  have hhdr_fe : ∀ j < 32, s.mem (buf + j) = dbs.hdr.getD j 0 := fun j hj => by
    rw [← memSlice_getD_eq (mem := s.mem) (a := buf) (n := 32) hj, hsub_fe.1]
  have hmem_w := hc.hbf.hmem_w
  have hk_ge : K0 ≤ ctx.k := hg.hk
  have hK_le : ctx.K.length ≤ ctx.k := le_trans (newInsKeys_length_le ctx.ops) hg.hops_len
  have ht_lt_k : t < ctx.k := lt_of_lt_of_le ht_lt hK_le
  have h1w : 1 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h2w : 2 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h3w : 3 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have h4w : 4 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
  have hbuf_pool : buf + 3200 + 4 * ctx.k < 2 ^ ctx.w := by
    unfold K0 at hk_ge; unfold dictMemSize at hbuf; omega
  have hb3200_4t : buf + 3200 + 4 * t < 2 ^ ctx.w := by omega
  obtain ⟨s6, _, _, ha8, r6, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v8, hv8, _, rfl, _⟩ := runs_assign_iff.mp ha8
  have hv8_eq : v8 = t := by
    have hpl4 : dbs.hdr.getD 4 0 = t := hc.hplen
    simp only [Expr.eval, BinOp.eval, hr0, h4w, show buf + 4 < 2 ^ ctx.w by omega, ↓reduceIte,
      Option.map_some, hhdr_fe 4 (by omega), hpl4, Option.some.injEq] at hv8
    exact hv8.symm
  subst v8
  obtain ⟨s7, _, _, ha7, r7, _⟩ := runs_seq_of_noRet rfl r6
  obtain ⟨v7, hv7, _, rfl, _⟩ := runs_assign_iff.mp ha7
  have hv7_eq : v7 = 4 * t := by
    simp only [Expr.eval, BinOp.eval, Function.update_self, h4w,
      show 4 * t < 2 ^ ctx.w by unfold dictMemSize at hmem_w; omega, ↓reduceIte, Option.some.injEq] at hv7
    exact hv7.symm
  subst v7
  obtain ⟨s8, _, _, hst_k1, r8, _⟩ := runs_seq_of_noRet rfl r7
  obtain ⟨xk1, vk1, hxk1, hvk1, _, rfl, _⟩ := runs_store_iff.mp hst_k1
  have hxk1_eq : xk1 = buf + 3200 + 4 * t := by
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
      hr6, hb3200_4t, ↓reduceIte, Option.some.injEq] at hxk1; exact hxk1.symm
  have hvk1_eq : vk1 = k1 := by
    simp only [Expr.eval, Function.update_of_ne (by decide : (1 : ℕ) ≠ 7),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 8), hr1, Option.some.injEq] at hvk1; exact hvk1.symm
  subst xk1; subst vk1
  obtain ⟨s9, _, _, hst_k2, r9, _⟩ := runs_seq_of_noRet rfl r8
  obtain ⟨xk2, vk2, hxk2, hvk2, _, rfl, _⟩ := runs_store_iff.mp hst_k2
  have hxk2_eq : xk2 = buf + 3200 + 4 * t + 1 := by
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
      hr6, hb3200_4t, h1w, show buf + 3200 + 4 * t + 1 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.some.injEq] at hxk2; exact hxk2.symm
  have hvk2_eq : vk2 = k2 := by
    simp only [Expr.eval, Function.update_of_ne (by decide : (2 : ℕ) ≠ 7),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 8), hr2, Option.some.injEq] at hvk2; exact hvk2.symm
  subst xk2; subst vk2
  obtain ⟨s10, _, _, hst_v, r10, _⟩ := runs_seq_of_noRet rfl r9
  obtain ⟨xv, vv, hxv, hvv, _, rfl, _⟩ := runs_store_iff.mp hst_v
  have hxv_eq : xv = buf + 3200 + 4 * t + 2 := by
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
      hr6, hb3200_4t, h2w, show buf + 3200 + 4 * t + 2 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.some.injEq] at hxv; exact hxv.symm
  have hvv_eq : vv = val := by
    simp only [Expr.eval, Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 8), hr3, Option.some.injEq] at hvv; exact hvv.symm
  subst xv; subst vv
  obtain ⟨s11, _, _, hst_pr, r11, _⟩ := runs_seq_of_noRet rfl r10
  obtain ⟨xpr, vpr, hxpr, hvpr, _, rfl, _⟩ := runs_store_iff.mp hst_pr
  have hxpr_eq : xpr = buf + 3200 + 4 * t + 3 := by
    simp only [Expr.eval, BinOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
      hr6, hb3200_4t, h3w, show buf + 3200 + 4 * t + 3 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.some.injEq] at hxpr; exact hxpr.symm
  have hvpr_eq : vpr = 1 := by simp [Expr.eval, h1w] at hvpr; exact hvpr.symm
  subst xpr; subst vpr
  obtain ⟨s12, _, _, ha4, r12, _⟩ := runs_seq_of_noRet rfl r11
  obtain ⟨v4, hv4, _, rfl, _⟩ := runs_assign_iff.mp ha4
  have hv4_eq : v4 = t + 1 := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (8 : ℕ) ≠ 7),
      Function.update_self, h1w, show t + 1 < 2 ^ ctx.w by unfold dictMemSize at hmem_w; omega,
      ↓reduceIte, Option.some.injEq] at hv4; exact hv4.symm
  subst v4
  obtain ⟨s13, _, _, hst_pl, r13, _⟩ := runs_seq_of_noRet rfl r12
  obtain ⟨xpl, vpl, hxpl, hvpl, _, hs13, _⟩ := runs_store_iff.mp hst_pl
  have hxpl_eq : xpl = buf + 4 := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
      hr0, h4w, show buf + 4 < 2 ^ ctx.w by omega, ↓reduceIte, Option.some.injEq] at hxpl; exact hxpl.symm
  have hvpl_eq : vpl = t + 1 := by simp [Expr.eval] at hvpl; exact hvpl.symm
  subst xpl; subst vpl
  set stApp : DictBigState :=
    { dbs with hdr := dbs.hdr.set HDR_POOLLEN (t + 1),
               pool := poolWriteNew dbs.pool t k1 k2 val, scr := scr1 }
  have hmem_s13 : memSlice s13.mem buf (dictMemSize ctx.k) = stApp.toList := by
    have hlt0 : OFF_FIXED + 4 * t < dictMemSize ctx.k := by unfold K0 at hk_ge; unfold OFF_FIXED dictMemSize; omega
    have hlt1 : OFF_FIXED + (4 * t + 1) < dictMemSize ctx.k := by unfold K0 at hk_ge; unfold OFF_FIXED dictMemSize; omega
    have hlt2 : OFF_FIXED + (4 * t + 2) < dictMemSize ctx.k := by unfold K0 at hk_ge; unfold OFF_FIXED dictMemSize; omega
    have hlt3 : OFF_FIXED + (4 * t + 3) < dictMemSize ctx.k := by unfold K0 at hk_ge; unfold OFF_FIXED dictMemSize; omega
    have hlt4 : 4 < dictMemSize ctx.k := by unfold dictMemSize; omega
    rw [hs13]
    dsimp only
    rw [show buf + 3200 + 4 * t + 3 = buf + (OFF_FIXED + (4 * t + 3)) by unfold OFF_FIXED; omega,
        show buf + 3200 + 4 * t + 2 = buf + (OFF_FIXED + (4 * t + 2)) by unfold OFF_FIXED; omega,
        show buf + 3200 + 4 * t + 1 = buf + (OFF_FIXED + (4 * t + 1)) by unfold OFF_FIXED; omega,
        show buf + 3200 + 4 * t = buf + (OFF_FIXED + 4 * t) by unfold OFF_FIXED; omega]
    rw [memSlice_update_eq hlt4, memSlice_update_eq hlt3, memSlice_update_eq hlt2,
        memSlice_update_eq hlt1, memSlice_update_eq hlt0, hmem_s]
    rw [dictBigState_toList_set_pool hwf_fe (by omega)]
    have hwfa : ({ dbs with scr := scr1, pool := dbs.pool.set (4 * t) k1 } : DictBigState).WF ctx.k := by
      rcases hwf_fe with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
      exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, by simp [w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
    rw [dictBigState_toList_set_pool hwfa (by omega)]
    have hwfb : ({ dbs with scr := scr1, pool := (dbs.pool.set (4 * t) k1).set (4 * t + 1) k2 } : DictBigState).WF ctx.k := by
      rcases hwfa with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
      exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, by simp [w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
    rw [dictBigState_toList_set_pool hwfb (by omega)]
    have hwfc : ({ dbs with scr := scr1, pool := ((dbs.pool.set (4 * t) k1).set (4 * t + 1) k2).set (4 * t + 2) val } : DictBigState).WF ctx.k := by
      rcases hwfb with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
      exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, by simp [w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
    rw [dictBigState_toList_set_pool hwfc (by omega)]
    have hwfd : ({ dbs with scr := scr1, pool := poolWriteNew dbs.pool t k1 k2 val } : DictBigState).WF ctx.k := by
      rcases hwfc with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
      exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, by simp [poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact dictBigState_toList_set_hdr hwfd (by omega)
  obtain ⟨s14, _, _, hif_m2, hret0, _⟩ := runs_seq_of_noRet rfl r13
  obtain ⟨vm2, _, hvm2, hbr_m2, _⟩ := runs_cond_iff.mp hif_m2
  have hvm2_1 : vm2 = 1 := by
    rw [hs13] at hvm2
    simp only [Expr.eval, Function.update_of_ne (by decide : (5 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), Function.update_of_ne (by decide : (5 : ℕ) ≠ 8),
      hr5, Option.some.injEq] at hvm2
    exact hvm2.symm
  subst hvm2_1
  obtain ⟨s15, _, _, ha9, hif_fb, _⟩ := runs_seq_of_noRet rfl hbr_m2
  obtain ⟨v9, hv9, _, rfl, _⟩ := runs_assign_iff.mp ha9
  have hv9_0 : v9 = 0 := by
    have hm3 : s13.mem (buf + 3) = 0 := by
      rw [hs13]; dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hhdr_fe 3 (by omega)]
      exact hc.hbf.hfb
    rw [hs13] at hv9
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
      hr0, h3w, show buf + 3 < 2 ^ ctx.w by omega,
      ↓reduceIte, Option.map_some, Option.some.injEq] at hv9
    rw [← hv9]; rw [hs13] at hm3; exact hm3
  subst v9
  obtain ⟨vfb, _, hvfb, hc_inf, _⟩ := runs_cond_iff.mp hif_fb
  have hvfb_1 : vfb = 1 := by
    simp only [Expr.eval, BinOp.eval, Function.update_self, Nat.two_pow_pos ctx.w,
      ↓reduceIte, h1w, Option.some.injEq] at hvfb; exact hvfb.symm
  subst hvfb_1
  obtain ⟨vs_inf, body_inf, o_inf, sb_inf, _, ha_inf, hp_inf, hbod_inf, _, hs14_eq, _⟩ := runs_call_iff.mp hc_inf
  rw [hinf_proc, Option.some.injEq] at hp_inf; subst hp_inf
  have hvs_inf : vs_inf = [buf, k1, k2, t + 1] := by
    rw [hs13] at ha_inf
    simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), Function.update_of_ne (by decide : (0 : ℕ) ≠ 7),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 9), Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 7), Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 9), Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 7), Function.update_of_ne (by decide : (2 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 9), Function.update_self,
      hr0, hr1, hr2, Option.some.injEq] at ha_inf
    exact ha_inf.symm
  subst hvs_inf
  have hs13_pos : s13.pos = s.pos := by rw [hs13]
  have hw_s13_mem : ∀ a, s13.mem a < 2 ^ ctx.w := by
    intro a
    rw [hs13]; dsimp only
    have hupd : ∀ (m : ℕ → ℕ) (x v : ℕ), (∀ y, m y < 2 ^ ctx.w) → v < 2 ^ ctx.w →
        ∀ y, Function.update m x v y < 2 ^ ctx.w := fun m x v hm hv y => by
      by_cases hxy : y = x
      · subst hxy; simpa using hv
      · rw [Function.update_of_ne hxy]; exact hm y
    have ht1_w : t + 1 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    exact hupd _ _ _ (hupd _ _ _ (hupd _ _ _ (hupd _ _ _ (hupd _ _ _ hw_mem hk1_w) hk2_w) hval_w) h1w) ht1_w a
  have hw_stinf : WordsOk ctx.w (startState [buf, k1, k2, t + 1] s13.mem s13.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · unfold dictMemSize at hbuf; omega
      · exact hk1_w
      · exact hk2_w
      · unfold dictMemSize at hmem_w; omega) hw_s13_mem
  have hinf_good := dictInsertNewFast_good_tape D hg hc ht_lt hk_eq hscr1_len hbuf
    (st := startState [buf, k1, k2, t + 1] s13.mem s13.pos) rfl (hs13_pos.trans hpos)
    hw_stinf hmem_s13 hbod_inf
  obtain ⟨_, _, dbs_inf, hmem_inf, hc_inf'⟩ := hinf_good
  obtain ⟨_, _, _, hst'_eq, _⟩ := runs_ret_iff.mp hret0
  have hmem_eq_fin : st'.mem = sb_inf.mem := by rw [hst'_eq, hs14_eq]
  have hpos_eq_fin : st'.pos = sb_inf.pos := by rw [hst'_eq, hs14_eq]
  exact ⟨dbs_inf, hmem_eq_fin ▸ hmem_inf, hpos_eq_fin ▸ hc_inf'⟩

/-- Exact-tape good-run theorem for `dictInsert` (`K0 ≤ k`, `TapeCoupled`): when `(k1, k2)` is
either already in `ctx.K.take t` or equals `ctx.K[t]` (with `t < ctx.K.length`), `dictInsert` runs
in `≤ K_dictFindFast + K_dictInsertNewFast + 160 ≤ C_dictOp` steps, preserves `DictFullInv` and
`TapeCoupled` at `t' = if (k1, k2) ∈ ctx.K.take t then t else t + 1`. -/
theorem dictInsert_good_tape {ctx : TapeCtx} {dbs : DictBigState} {ds : DictState}
    {t buf k1 k2 val : ℕ}
    (S : DictProgramSpecs ctx.w) (D : DictDetSpecs ctx.w)
    (hSff : S.K_ff = K_dictFindFast) (hSinf : S.K_inf = K_dictInsertNewFast)
    (hFE : Meets ctx.w dictProgram (dictIdx "dictFindEntry")
      ((dictFindEntrySpec ctx.w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (hg : ctx.Good)
    (hfull : DictFullInv ctx.w ctx.k (.big dbs) ds) (hc : TapeCoupled ctx dbs t (ctx.trace t).2.2)
    (hnext : (k1, k2) ∈ ctx.K.take t ∨ ∃ ht : t < ctx.K.length, ctx.K[t] = (k1, k2))
    (hbuf : buf + dictMemSize ctx.k ≤ 2 ^ ctx.w)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf, k1, k2, val]) (hpos : st.pos = (ctx.trace t).2.2)
    (hw : WordsOk ctx.w st)
    (hmem : memSlice st.mem buf (dictMemSize ctx.k) = dbs.toList)
    (hrun : Runs ctx.w dictProgram ctx.ω
      (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) st o st' cost) :
    let t' := if (k1, k2) ∈ ctx.K.take t then t else t + 1
    cost ≤ C_dictOp ∧
    (∀ a, a < buf ∨ buf + dictMemSize ctx.k ≤ a → st'.mem a = st.mem a) ∧
    ∃ dbs' : DictBigState,
      memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList ∧
      DictFullInv ctx.w ctx.k (.big dbs') ((DictOp.insert k1 k2 val).eval ds).1 ∧
      TapeCoupled ctx dbs' t' st'.pos := by
  have pDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have pOps : dictOps1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hins_proc : dictProgram.procs[dictIdx "dictInsert"]? =
      some (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) :=
    pDrv.get (n := "dictInsert") (b := fun idx => dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast"))
      (by simp [dictDriverMod])
  have hfe_proc : dictProgram.procs[dictIdx "dictFindEntry"]? =
      some (dictFindEntry (dictIdx "poolScan") (dictIdx "dictFindFast")) :=
    pOps.get (n := "dictFindEntry") (b := fun idx => dictFindEntry (idx "poolScan") (idx "dictFindFast"))
      (by simp [dictOps1Mod])
  have hinf_proc : dictProgram.procs[dictIdx "dictInsertNewFast"]? =
      some (dictInsertNewFast (dictIdx "evalKeyBuckets") (dictIdx "qTabInsert") (dictIdx "bgStep")) :=
    pDrv.get (n := "dictInsertNewFast") (b := fun idx => dictInsertNewFast (idx "evalKeyBuckets")
      (idx "qTabInsert") (idx "bgStep")) (by simp [dictDriverMod])
  have hwf := hc.hbf.wf
  have hfast : (DictMemState.big dbs).isFast = true := by simp only [DictMemState.isFast, hc.hbf.hfb, decide_true]
  have hK_le : ctx.K.length ≤ ctx.k := le_trans (newInsKeys_length_le ctx.ops) hg.hops_len
  have he_eq : dictFindEntryVal (.big dbs) k1 k2 = poolFindIdx dbs.pool t k1 k2 := by
    rw [hfull.findEntryVal_eq, DictMemState.hdr, hc.hplen]; rfl
  have hmem_iff : poolFindIdx dbs.pool t k1 k2 ≠ 0 ↔ (k1, k2) ∈ ctx.K.take t :=
    poolFindIdx_ne_zero_iff_mem_take hc.ht_le hc.hpool_keys
  have hpl_lt_of_zero : dictFindEntryVal (.big dbs) k1 k2 = 0 → (DictMemState.big dbs).hdr.getD HDR_POOLLEN 0 < ctx.k := by
    intro he0
    rw [he_eq] at he0
    have hnot : (k1, k2) ∉ ctx.K.take t := fun hm => (hmem_iff.mpr hm) he0
    rcases hnext with hm | ⟨ht_lt, _⟩
    · exact absurd hm hnot
    · change dbs.hdr.getD HDR_POOLLEN 0 < ctx.k; rw [hc.hplen]; omega
  -- Apply `Meets.apply_runs S.hInsert` for `cost ≤ C_dictOp`, `DictFullInv`, and frame preservation!
  have hins_pre_data := hfull.insert_pre k1 k2 val hpl_lt_of_zero
  have hpre_ins : ((dictInsertSpec ctx.w).withCost fun x _ =>
      (if x.2.1.isFast then S.K_ff + S.K_inf else S.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).pre
      (ctx.k, .big dbs, k1, k2, val, BigInv ctx.w ctx.k) [buf, k1, k2, val]
      (heapOfList buf dbs.toList) (S.K_ff + S.K_inf + 160) := by
    refine ⟨heapOfList buf dbs.toList, Heap.empty, 0, S.K_ff + S.K_inf + 160,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
    · dsimp only [dictInsertSpec]
      rw [Assn.iSup_apply]; refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hins_pre_data.1, hins_pre_data.2.1,
        hins_pre_data.2.2.1, hins_pre_data.2.2.2⟩, ?_⟩⟩
      change dbs.toAssn buf ctx.k _ 0
      rw [dbs.toAssn_eq_list hwf buf]; exact assn_list_heapOfList buf _
    · simp only [hfast, ↓reduceIte]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨h', c', hq, hin', _, hcost, hframe⟩, _⟩ :=
    Meets.apply_runs S.hInsert hins_proc hregs hpre_ins
      (heapOfList_in_of_memSlice (by rw [dbs.toList_length hg.hk hwf]; exact hmem))
      (heapOfList_addrOk (by rw [dbs.toList_length hg.hk hwf]; exact hbuf)) hw hrun
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
  dsimp only [Spec.withCost, dictInsertSpec] at hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨ms', hpost⟩ := hpost
  obtain ⟨⟨hargs, _, hwf_ms', hrel_ins⟩, hms_assn⟩ := Assn.pure_mul_apply.mp hpost
  have hbuf' : buf' = buf := (List.cons.inj hargs).1.symm; subst buf'
  have hc1 : 0 ≤ c1 := noDebt_dictMemState h1 c1 hms_assn
  have hc2 : 0 ≤ c2 := Assn.noDebt_gc h2 c2 hgc
  have hcost_le : cost ≤ C_dictOp := by have := le_C_dictOp_fast; rw [← hSff, ← hSinf] at this; omega
  cases ms' with
  | small _ => exact False.elim hrel_ins
  | big dbs' =>
    have hfull' : DictFullInv ctx.w ctx.k (.big dbs') ((DictOp.insert k1 k2 val).eval ds).1 :=
      (hfull.insert_preserves hwf_ms' hpl_lt_of_zero hrel_ins).1
    have hwf' : dbs'.WF ctx.k := hfull'.1.hwf.2
    have hslice' : memSlice st'.mem buf (dictMemSize ctx.k) = dbs'.toList :=
      memSlice_of_big_toAssn hg.hk hwf' ⟨h1, h2, c1, c2, hd, rfl, rfl, hms_assn, hgc⟩ hin'
    -- Invert `dictInsert` to maintain `TapeCoupled` and `st'.pos`.
    have hmem_w := hc.hbf.hmem_w
    have h1w : 1 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have h2w : 2 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have h3w : 3 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have h4w : 4 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have h32w : 32 < 2 ^ ctx.w := by unfold dictMemSize at hmem_w; omega
    have h3200w : 3200 < 2 ^ ctx.w := by have := hg.hk; unfold K0 at this; unfold dictMemSize at hmem_w; omega
    unfold dictInsert at hrun
    obtain ⟨s1, _, _, hc_fe, r1, _⟩ := runs_seq_of_noRet rfl hrun
    obtain ⟨vs_fe, body_fe, o_fe, sb_fe, _, ha_fe, hp_fe, hbod_fe, _, rfl, _⟩ := runs_call_iff.mp hc_fe
    rw [hfe_proc, Option.some.injEq] at hp_fe; subst hp_fe
    have hvs_fe : vs_fe = [buf, k1, k2] := by
      simp only [evalArgs, Expr.eval, hregs, argRegs, List.getD_cons_succ, List.getD_cons_zero,
        Option.some.injEq] at ha_fe
      exact ha_fe.symm
    subst hvs_fe
    have hpos_fe : sb_fe.pos = st.pos := by
      simpa [startState] using dictProgram_det_pos_eq isDictDet_dictFindEntry hfe_proc hbod_fe
    have hpre_fe : ((dictFindEntrySpec ctx.w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)).pre
        (ctx.k, .big dbs, k1, k2) [buf, k1, k2] (heapOfList buf dbs.toList) K_dictFindFast := by
      refine ⟨heapOfList buf dbs.toList, Heap.empty, 0, K_dictFindFast,
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
      · dsimp only [dictFindEntrySpec]
        rw [Assn.iSup_apply]; refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull.toFindReady⟩, ?_⟩⟩
        change dbs.toAssn buf ctx.k _ 0
        rw [dbs.toAssn_eq_list hwf buf]; exact assn_list_heapOfList buf _
      · simp only [hfast, ↓reduceIte]; exact ⟨rfl, rfl⟩
    have hw_stfe : WordsOk ctx.w (startState [buf, k1, k2] st.mem st.pos) :=
      wordsOk_startState (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · unfold dictMemSize at hbuf; omega
        · simpa [hregs, argRegs] using hw.1 1
        · simpa [hregs, argRegs] using hw.1 2) hw.2
    obtain ⟨⟨h_fe, c_fe, hq_fe, hin_fe, _, _, _⟩, hw_sbfe⟩ :=
      Meets.apply_runs hFE hfe_proc rfl hpre_fe
        (heapOfList_in_of_memSlice (by rw [dbs.toList_length hg.hk hwf]; exact hmem))
        (heapOfList_addrOk (by rw [dbs.toList_length hg.hk hwf]; exact hbuf)) hw_stfe hbod_fe
    obtain ⟨hf1, hf2, cf1, cf2, hdf, rfl, rfl, hpost_fe, hgcf⟩ := hq_fe
    dsimp only [Spec.withCost, dictFindEntrySpec] at hpost_fe
    rw [Assn.iSup_apply] at hpost_fe; obtain ⟨buf_fe, hpost_fe⟩ := hpost_fe
    rw [Assn.iSup_apply] at hpost_fe; obtain ⟨ms_fe, hpost_fe⟩ := hpost_fe
    obtain ⟨⟨hargs_fe, hofe_val, _, hrel_fe⟩, hms_fe⟩ := Assn.pure_mul_apply.mp hpost_fe
    have hbuf_fe : buf_fe = buf := (List.cons.inj hargs_fe).1.symm; subst buf_fe
    cases ms_fe with
    | small _ => exact False.elim hrel_fe
    | big dbs_fe =>
      obtain ⟨scr1, hscr1_len, rfl⟩ := hrel_fe
      have hwf_fe : ({ dbs with scr := scr1 } : DictBigState).WF ctx.k := by
        rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
        exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr1_len, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
      have hmem_fe : memSlice sb_fe.mem buf (dictMemSize ctx.k) = ({ dbs with scr := scr1 } : DictBigState).toList :=
        memSlice_of_big_toAssn hg.hk hwf_fe ⟨hf1, hf2, cf1, cf2, hdf, rfl, rfl, hms_fe, hgcf⟩ hin_fe
      have hsub_fe := memSlice_big_sub hg.hk hwf_fe hmem_fe
      have hk_ge : K0 ≤ ctx.k := hg.hk
      have hbuf_pool : buf + 3200 + 4 * ctx.k < 2 ^ ctx.w := by
        unfold K0 at hk_ge; unfold dictMemSize at hbuf; omega
      have hhdr_fe : ∀ j < 32, sb_fe.mem (buf + j) = dbs.hdr.getD j 0 := fun j hj => by
        rw [← memSlice_getD_eq (mem := sb_fe.mem) (a := buf) (n := 32) hj, hsub_fe.1]
      obtain ⟨s2, _, _, ha5, r2, _⟩ := runs_seq_of_noRet rfl r1
      obtain ⟨v5, hv5, _, rfl, _⟩ := runs_assign_iff.mp ha5
      have hv5_1 : v5 = 1 := by
        have hmd : dbs.hdr.getD 2 0 = 1 := hc.hbf.hMode
        simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), hregs, argRegs,
          List.getD_cons_zero, h2w, show buf + 2 < 2 ^ ctx.w by omega, ↓reduceIte,
          Option.map_some, hhdr_fe 2 (by omega), hmd, Option.some.injEq] at hv5
        exact hv5.symm
      subst v5
      obtain ⟨s3, _, _, ha6, r3, _⟩ := runs_seq_of_noRet rfl r2
      obtain ⟨v6, hv6, _, rfl, _⟩ := runs_assign_iff.mp ha6
      have hv6_eq : v6 = buf + 32 := by
        simp only [Expr.eval, BinOp.eval,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
          hregs, argRegs, List.getD_cons_zero, h32w, show buf + 32 < 2 ^ ctx.w by omega,
          ↓reduceIte, Option.some.injEq] at hv6
        exact hv6.symm
      subst v6
      obtain ⟨s4, _, _, hif_m, r4, _⟩ := runs_seq_of_noRet rfl r3
      obtain ⟨vm, _, hvm, hbr_m, _⟩ := runs_cond_iff.mp hif_m
      have hvm1 : vm = 1 := by
        simp only [Expr.eval, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), Function.update_self,
          Option.some.injEq] at hvm; exact hvm.symm
      subst hvm1
      obtain ⟨vp, hvp, _, rfl, _⟩ := runs_assign_iff.mp hbr_m
      have hvp_eq : vp = buf + 3200 := by
        simp only [Expr.eval, BinOp.eval,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 6), Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), hregs, argRegs, List.getD_cons_zero, h3200w,
          show buf + 3200 < 2 ^ ctx.w by omega, ↓reduceIte, Option.some.injEq] at hvp
        exact hvp.symm
      subst vp
      have hofe_eq : o_fe.value = poolFindIdx dbs.pool t k1 k2 := hofe_val.trans he_eq
      by_cases hmem_k : (k1, k2) ∈ ctx.K.take t
      · -- Existing key (`e ≠ 0`): early return with `st'.pos = st.pos`, only pool val/pres changed!
        have he_ne : poolFindIdx dbs.pool t k1 k2 ≠ 0 := hmem_iff.mpr hmem_k
        have hpos_early : st'.pos = st.pos := by
          rcases runs_seq_iff.mp r4 with ⟨_, _, hif_e, _, _⟩ | ⟨_, _, _, hif_e, _, _⟩
          · obtain ⟨ve, _, hve, hbre, _⟩ := runs_cond_iff.mp hif_e
            have hve_eq : ve = o_fe.value := by
              simp only [Expr.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Function.update_self, Option.some.injEq] at hve
              exact hve.symm
            subst hve_eq
            simp only [hofe_eq, he_ne, ↓reduceIte] at hbre
            have hnr : stmtNoRandIn isDictDet
                (.seq (.assign 7 (.bin .mul (.const 4) (.bin .sub (.reg 4) (.const 1))))
                  (.seq (.store (.bin .add (.bin .add (.reg 6) (.reg 7)) (.const 2)) (.reg 3))
                    (.seq (.store (.bin .add (.bin .add (.reg 6) (.reg 7)) (.const 3)) (.const 1))
                      (.ret (.const 0))))) = true := rfl
            exact (Runs.pos_eq_of_noRandIn dictProgram_det_closed hnr hbre).trans hpos_fe
          · exfalso
            obtain ⟨ve, _, hve, hbre, _⟩ := runs_cond_iff.mp hif_e
            have hve_eq : ve = o_fe.value := by
              simp only [Expr.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Function.update_self, Option.some.injEq] at hve
              exact hve.symm
            subst hve_eq; simp only [hofe_eq, he_ne, ↓reduceIte] at hbre
            obtain ⟨_, _, _, _, r_a, _⟩ := runs_seq_of_noRet rfl hbre
            obtain ⟨_, _, _, _, r_b, _⟩ := runs_seq_of_noRet rfl r_a
            obtain ⟨_, _, _, _, r_c, _⟩ := runs_seq_of_noRet rfl r_b
            obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp r_c; cases hno
        have hrel_e : ∃ scr2, scr2.length = 815 ∧
            dbs' = { dbs with pool := poolUpdateVal dbs.pool (dictFindEntryVal (.big dbs) k1 k2) val, scr := scr2 } := by
          unfold DictInsertPost at hrel_ins
          dsimp only at hrel_ins
          have hne' : dictFindEntryVal (.big dbs) k1 k2 ≠ 0 := by rw [he_eq]; exact he_ne
          rw [ite_eq_left hne'] at hrel_ins
          exact hrel_ins
        obtain ⟨scr2, _, rfl⟩ := hrel_e
        have hbf' : BigFastInv ctx.w ctx.k
            { dbs with pool := poolUpdateVal dbs.pool (dictFindEntryVal (.big dbs) k1 k2) val, scr := scr2 }
            (ctx.trace t).1 :=
          hc.hbf.congr_scr_val_pres hwf' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ => poolUpdateVal_key_getD)
        dsimp only; simp only [hmem_k, ↓reduceIte]
        refine ⟨hcost_le, fun a ha => hframe a (heapOfList_apply_none (by rw [dbs.toList_length hg.hk hwf]; exact ha)),
          _, hslice', hfull', ?_⟩
        exact ⟨hc.ht_le, hc.hplen, hc.hbw, hc.hic, hc.ha1, hc.ha2, hc.hlogp, hc.hM,
          hc.hP, hc.hH, hc.hHQ,
          fun j hj => by
            dsimp only
            rw [poolUpdateVal_key_getD.1, poolUpdateVal_key_getD.2]
            exact hc.hpool_keys j hj,
          hbf', hpos_early.trans hpos⟩
      · -- New key (`e = 0`): writes `(k1, k2, val, 1)` to pool[t], sets `hdr[4] := t+1`, calls `dictInsertNewFast`!
        have he_0 : poolFindIdx dbs.pool t k1 k2 = 0 := Classical.byContradiction fun hne => hmem_k (hmem_iff.mp hne)
        rcases hnext with hm | ⟨ht_lt, hk_eq⟩
        · exact absurd hm hmem_k
        rcases runs_seq_iff.mp r4 with ⟨_, _, hif_e, _, _⟩ | ⟨s5, _, _, hif_e, r5, _⟩
        · exfalso
          obtain ⟨ve, _, hve, hbre, _⟩ := runs_cond_iff.mp hif_e
          have hve_0 : ve = 0 := by
            simp only [Expr.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
              Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Function.update_self, hofe_eq, he_0,
              Option.some.injEq] at hve; exact hve.symm
          subst hve_0; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbre; cases hno
        obtain ⟨ve, _, hve, hbre, _⟩ := runs_cond_iff.mp hif_e
        have hve_0 : ve = 0 := by
          simp only [Expr.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
            Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Function.update_self, hofe_eq, he_0,
            Option.some.injEq] at hve; exact hve.symm
        subst hve_0
        obtain ⟨_, hs5_eq, _⟩ := runs_nop_iff.mp hbre
        rw [hs5_eq] at r5
        obtain ⟨dbs_inf, hmem_inf, hc_inf'⟩ := dictInsert_good_tape_new (val := val) D hg hc ht_lt hk_eq hscr1_len hbuf hinf_proc r5
          (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
          (by simp [hregs, argRegs]) (by simp) (by simp)
          (hpos_fe.trans hpos)
          (by simpa [hregs, argRegs] using hw.1 1) (by simpa [hregs, argRegs] using hw.1 2)
          (by simpa [hregs, argRegs] using hw.1 3) hw_sbfe.2 hmem_fe
        have hdbs_eq : dbs_inf = dbs' := dictBigState_eq_of_toList_eq hc_inf'.hbf.wf hwf'
          (by rw [← hmem_inf, hslice'])
        subst hdbs_eq
        dsimp only; simp only [hmem_k, ↓reduceIte]
        refine ⟨hcost_le, fun a ha => hframe a (heapOfList_apply_none (by rw [dbs.toList_length hg.hk hwf]; exact ha)),
          dbs_inf, hslice', hfull', hc_inf'⟩

/-! ### 4. Batch driver `dictRunOps` on good tapes (total `O(k)` AND per-operation `O(1)`) -/

/-- Exact body of one iteration of the `while i < nOps` loop in `dictRunOps`: decodes operation `i`
from `opsBuf`, executes `dictLookup` / `dictInsert` / `dictDelete`, writes the 2-word answer to
`ansBuf`, and increments `i`. -/
def dictRunOpsIterStmt : Stmt :=
  .seq (.assign 8 (.bin .mul (.const 4) (.reg 7)))
  (.seq (.assign 9 (.load (.bin .add (.reg 3) (.reg 8))))
  (.seq (.assign 10 (.load (.bin .add (.bin .add (.reg 3) (.reg 8)) (.const 1))))
  (.seq (.assign 11 (.load (.bin .add (.bin .add (.reg 3) (.reg 8)) (.const 2))))
  (.seq (.assign 12 (.load (.bin .add (.bin .add (.reg 3) (.reg 8)) (.const 3))))
  (.seq (.assign 13 (.bin .mul (.const 2) (.reg 7)))
  (.seq (.cond (.bin .eq (.reg 9) (.const 0))
    (.seq (.call 14 (dictIdx "dictLookup")
      [.reg 0, .reg 10, .reg 11, .bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)])
      (.store (.bin .add (.reg 5) (.reg 13)) (.reg 14)))
    (.seq (.store (.bin .add (.reg 5) (.reg 13)) (.const 0))
    (.seq (.store (.bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)) (.const 0))
      (.cond (.bin .eq (.reg 9) (.const 1))
        (.call 6 (dictIdx "dictInsert") [.reg 0, .reg 10, .reg 11, .reg 12])
        (.call 6 (dictIdx "dictDelete") [.reg 0, .reg 10, .reg 11])))))
  (.assign 7 (.bin .add (.reg 7) (.const 1)))))))))

/-- Exact loop invariant state for the `while i < nOps` loop of `dictRunOps`, covering both small
mode (`1 ≤ k < K0`, unconditional) and big mode (`K0 ≤ k`, `TapeCoupled`). -/
private def RunLoopInv (w k bWord buf opsBuf ansBuf : ℕ) (ops : List DictOp)
    (ctxOpt : Option TapeCtx) (i : ℕ) (st : State) : Prop :=
  st.regs 0 = buf ∧ st.regs 1 = k ∧ st.regs 2 = bWord ∧
  st.regs 3 = opsBuf ∧ st.regs 4 = ops.length ∧ st.regs 5 = ansBuf ∧
  st.regs 7 = i ∧ WordsOk w st ∧
  memSlice st.mem opsBuf (4 * ops.length) = encodeDictOps ops ∧
  (∀ j, 2 * i ≤ j → j < 2 * ops.length → st.mem (ansBuf + j) = 0) ∧
  match ctxOpt with
  | none =>
    ∃ dss : DictSmallState,
      memSlice st.mem buf (dictMemSize k) = dss.toList ∧
      DictFullInv w k (.small dss) (evalAllOps DictState.empty (ops.take i)).1 ∧
      dss.hdr.getD HDR_POOLLEN 0 ≤ i
  | some ctx =>
    ∃ dbs : DictBigState,
      memSlice st.mem buf (dictMemSize k) = dbs.toList ∧
      DictFullInv w k (.big dbs) (evalAllOps DictState.empty (ops.take i)).1 ∧
      TapeCoupled ctx dbs (newInsKeys (ops.take i)).length st.pos

private def CtxMatch (w k bWord : ℕ) (ops : List DictOp) (ω : ℕ → Bool) : Option TapeCtx → Prop
  | none => k < K0
  | some ctx => ctx.w = w ∧ ctx.k = k ∧ ctx.bWord = bWord ∧ ctx.ops = ops ∧ ctx.ω = ω ∧ ctx.Good

private def dictRunOpsBranchStmt : Stmt :=
  .seq (.cond (.bin .eq (.reg 9) (.const 0))
    (.seq (.call 14 (dictIdx "dictLookup")
      [.reg 0, .reg 10, .reg 11, .bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)])
      (.store (.bin .add (.reg 5) (.reg 13)) (.reg 14)))
    (.seq (.store (.bin .add (.reg 5) (.reg 13)) (.const 0))
    (.seq (.store (.bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)) (.const 0))
      (.cond (.bin .eq (.reg 9) (.const 1))
        (.call 6 (dictIdx "dictInsert") [.reg 0, .reg 10, .reg 11, .reg 12])
        (.call 6 (dictIdx "dictDelete") [.reg 0, .reg 10, .reg 11])))))
  (.assign 7 (.bin .add (.reg 7) (.const 1)))

private theorem dictRunOps_iter_lookup {w k bWord buf opsBuf ansBuf i lk1 lk2 : ℕ}
    {ops : List DictOp} {ω : ℕ → Bool} {ctxOpt : Option TapeCtx}
    (S : DictProgramSpecs w) (hSps : S.K_ps = K_dictPoolScan) (hSff : S.K_ff = K_dictFindFast)
    (hlk_proc : dictProgram.procs[dictIdx "dictLookup"]? = some (dictLookup (dictIdx "dictFindEntry")))
    (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hops_w : opsBuf + 4 * ops.length ≤ 2 ^ w) (hans_w : ansBuf + 2 * ops.length ≤ 2 ^ w)
    (hdisj_bo : buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba : buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hdisj_oa : opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf)
    (hctx : CtxMatch w k bWord ops ω ctxOpt)
    (hi : i < ops.length) (hop : ops[i] = .lookup lk1 lk2)
    (heval_succ : (evalAllOps DictState.empty (ops.take (i + 1))).1 =
      (evalAllOps DictState.empty (ops.take i)).1)
    {s6 st' : State} {o : Outcome} {k6r : ℕ}
    (hinv6 : RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt i s6)
    (hr9 : s6.regs 9 = 0) (hr10 : s6.regs 10 = lk1) (hr11 : s6.regs 11 = lk2)
    (hr13 : s6.regs 13 = 2 * i)
    (hrun : Runs w dictProgram ω dictRunOpsBranchStmt s6 o st' k6r) :
    o = .normal ∧ k6r ≤ C_dictOp + 35 ∧
    RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt (i + 1) st' := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr7, hw6, hops_m, hans_z, hstate⟩ := hinv6
  have h1w : 1 < 2 ^ w := by omega
  have h2i_lt : 2 * i + 2 ≤ 2 * ops.length := by omega
  unfold dictRunOpsBranchStmt at hrun
  obtain ⟨s7, k7c, k7r, hif0, ha7, hck7⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v7, hv7, ho_eq, hst'_eq, hk7⟩ := runs_assign_iff.mp ha7
  obtain ⟨vc0, kbr0, hvc0, hbr0, hk_if0⟩ := runs_cond_iff.mp hif0
  have hvc0_1 : vc0 = 1 := by
    simp only [Expr.eval, BinOp.eval, hr9, Nat.two_pow_pos w, ↓reduceIte, h1w, Option.some.injEq] at hvc0
    exact hvc0.symm
  subst hvc0_1
  obtain ⟨sa, ka, kb, hc_lk, hst_ans, hk_br0⟩ := runs_seq_of_noRet rfl hbr0
  obtain ⟨vs_l, body_l, o_l, sb_l, k_l, ha_l, hp_l, hbod_l, _, rfl, hk_lk⟩ := runs_call_iff.mp hc_lk
  rw [hlk_proc, Option.some.injEq] at hp_l; subst hp_l
  have hvs_l : vs_l = [buf, lk1, lk2, ansBuf + 2 * i + 1] := by
    simp only [evalArgs, Expr.eval, BinOp.eval, hr0, hr10, hr11, hr5, hr13,
      show ansBuf + 2 * i < 2 ^ w by omega, h1w, show ansBuf + 2 * i + 1 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at ha_l
    exact ha_l.symm
  subst hvs_l
  obtain ⟨xa, va, hxa, hva, _, hs7_eq, hk_sta⟩ := runs_store_iff.mp hst_ans
  have hxa_eq : xa = ansBuf + 2 * i := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (5 : ℕ) ≠ 14),
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 14), hr5, hr13,
      show ansBuf + 2 * i < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hxa
    exact hxa.symm
  subst xa
  have hv7_eq : v7 = i + 1 := by
    rw [hs7_eq] at hv7
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (7 : ℕ) ≠ 14),
      hr7, h1w, show i + 1 < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hv7
    exact hv7.symm
  subst v7
  have hw_stl : WordsOk w (startState [buf, lk1, lk2, ansBuf + 2 * i + 1] s6.mem s6.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · unfold dictMemSize at hbuf; omega
      · rw [← hr10]; exact hw6.1 10
      · rw [← hr11]; exact hw6.1 11
      · omega) hw6.2
  have hkl_and_inv : k_l ≤ C_dictOp ∧
      (∀ a, a ≠ ansBuf + 2 * i + 1 → (a < buf ∨ buf + dictMemSize k ≤ a) → sb_l.mem a = s6.mem a) ∧
      match ctxOpt with
      | none =>
        ∃ dss' : DictSmallState,
          memSlice sb_l.mem buf (dictMemSize k) = dss'.toList ∧
          DictFullInv w k (.small dss') (evalAllOps DictState.empty (ops.take (i + 1))).1 ∧
          dss'.hdr.getD HDR_POOLLEN 0 ≤ i + 1
      | some ctx =>
        ∃ dbs' : DictBigState,
          memSlice sb_l.mem buf (dictMemSize k) = dbs'.toList ∧
          DictFullInv w k (.big dbs') (evalAllOps DictState.empty (ops.take (i + 1))).1 ∧
          TapeCoupled ctx dbs' (newInsKeys (ops.take (i + 1))).length sb_l.pos := by
    cases ctxOpt with
    | none =>
      obtain ⟨dss, hmem_s, hfull_s, hpl_s⟩ := hstate
      have hk_lt : k < K0 := hctx
      have hwf_s : dss.WF k := hfull_s.1.hwf.2
      have hdisj_p : ansBuf + 2 * i + 1 < buf ∨ buf + dictMemSize k ≤ ansBuf + 2 * i + 1 := by omega
      set h0 := (heapOfList buf dss.toList).union (Heap.single (ansBuf + 2 * i + 1) 0)
      have hd0 : (heapOfList buf dss.toList).Disjoint (Heap.single (ansBuf + 2 * i + 1) 0) :=
        (Heap.disjoint_single_left.mpr (heapOfList_apply_none (by rw [dss.toList_length hk_lt hwf_s]; exact hdisj_p))).symm
      have hpre_l : ((dictLookupSpec w).withCost fun x _ =>
          (if x.2.1.isFast then S.K_ff else S.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100).pre
          (k, .small dss, lk1, lk2, 0) [buf, lk1, lk2, ansBuf + 2 * i + 1]
          h0 (S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) + 100) := by
        refine ⟨h0, Heap.empty, 0, S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) + 100,
          Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
        · dsimp only [dictLookupSpec]
          rw [Assn.iSup_apply]; refine ⟨buf, ?_⟩; rw [Assn.iSup_apply]; refine ⟨ansBuf + 2 * i + 1, ?_⟩
          refine ⟨heapOfList buf dss.toList, Heap.single (ansBuf + 2 * i + 1) 0, 0, 0, hd0, rfl, (add_zero 0).symm, ?_, ⟨rfl, rfl⟩⟩
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull_s.toFindReady, hfull_s.findEntryVal_bound lk1 lk2⟩, ?_⟩
          change dss.toAssn buf k _ 0; rw [dss.toAssn_eq_list hwf_s buf]; exact assn_list_heapOfList buf _
        · simp only [DictMemState.isFast, DictMemState.hdr, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
      have hin0 : h0.In (startState [buf, lk1, lk2, ansBuf + 2 * i + 1] s6.mem s6.pos).mem :=
        (Heap.in_union hd0).mpr ⟨heapOfList_in_of_memSlice (by rw [dss.toList_length hk_lt hwf_s]; exact hmem_s),
          fun a v hav => by
            simp only [Heap.single] at hav; split_ifs at hav with heq; subst heq
            change s6.mem (ansBuf + 2 * i + 1) = v
            rw [add_assoc, hans_z (2 * i + 1) (by omega) (by omega)]; exact Option.some.inj hav⟩
      have hok0 : h0.AddrOk w :=
        Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by rw [dss.toList_length hk_lt hwf_s]; exact hbuf),
          fun a v hav => by simp only [Heap.single] at hav; split_ifs at hav with heq; subst heq; omega⟩
      obtain ⟨⟨h', c', hq, hin', _, hcost_l, hfr_l⟩, _⟩ :=
        Meets.apply_runs S.hLookup hlk_proc rfl hpre_l hin0 hok0 hw_stl hbod_l
      obtain ⟨hl1, hl2, cl1, cl2, hdl, rfl, rfl, hpost_l, hgcl⟩ := hq
      dsimp only [Spec.withCost, dictLookupSpec] at hpost_l
      rw [Assn.iSup_apply] at hpost_l; obtain ⟨buf', hpost_l⟩ := hpost_l
      rw [Assn.iSup_apply] at hpost_l; obtain ⟨pOut', hpost_l⟩ := hpost_l
      rw [Assn.iSup_apply] at hpost_l; obtain ⟨ms', hpost_l⟩ := hpost_l
      rw [Assn.iSup_apply] at hpost_l; obtain ⟨outVal', hpost_l⟩ := hpost_l
      obtain ⟨hm1, hm2, cm1, cm2, hdm, rfl, rfl, hms_pure, hpt_a⟩ := hpost_l
      obtain ⟨⟨hargs_l, _, _, _, hrel_l⟩, hms_a⟩ := Assn.pure_mul_apply.mp hms_pure
      have hbuf' : buf' = buf := (List.cons.inj hargs_l).1.symm; subst buf'
      have hcm1 : 0 ≤ cm1 := noDebt_dictMemState hm1 cm1 hms_a
      have hcm2 : 0 ≤ cm2 := Assn.noDebt_pointsTo _ _ hm2 cm2 hpt_a
      have hc2 : 0 ≤ cl2 := Assn.noDebt_gc hl2 cl2 hgcl
      have hkl_le : k_l ≤ C_dictOp := by
        have := le_C_dictOp_small; rw [← hSps] at this
        have hmul : S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) ≤ S.K_ps * K0 :=
          Nat.mul_le_mul_left _ (by omega)
        have hcast : (↑(S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1)) : ℤ) =
            ↑S.K_ps * (↑(dss.hdr.getD HDR_POOLLEN 0) + 1) := by push_cast; rfl
        omega
      cases ms' with
      | big _ => exact False.elim hrel_l
      | small dss' =>
        subst dss'
        have hslice_s : memSlice sb_l.mem buf (dictMemSize k) = dss.toList := by
          have hA : ((DictMemState.small dss).toAssn buf k * Assn.gc) (hm1.union (hm2.union hl2)) (cm1 + (cm2 + cl2)) := by
            refine ⟨hm1, hm2.union hl2, cm1, cm2 + cl2,
              Heap.disjoint_union_right.mpr ⟨hdm, (Heap.disjoint_union_left.mp hdl).1⟩, rfl, rfl, hms_a, ?_⟩
            change 0 ≤ cm2 + cl2; omega
          rw [Heap.union_assoc] at hin'
          exact memSlice_of_small_toAssn hk_lt hwf_s hA hin'
        refine ⟨hkl_le, fun a hne ha => hfr_l a (by
          have h1 : heapOfList buf dss.toList a = none := heapOfList_apply_none (by rw [dss.toList_length hk_lt hwf_s]; exact ha)
          have h2 : Heap.single (ansBuf + 2 * i + 1) 0 a = none := by simp [Heap.single, hne]
          simp [h0, Heap.union, h1, h2]),
          dss, hslice_s, heval_succ ▸ hfull_s, by omega⟩
    | some ctx =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hg⟩ := hctx
      obtain ⟨dbs, hmem_b, hfull_b, hc_b⟩ := hstate
      have hlk := dictLookup_good_tape (pOut := ansBuf + 2 * i + 1) (outVal0 := 0)
        S hSff hg hfull_b (hc_b.hpos ▸ hc_b) hbuf (by omega) (by omega)
        (st := startState [buf, lk1, lk2, ansBuf + 2 * i + 1] s6.mem s6.pos)
        rfl hc_b.hpos hw_stl
        (by change s6.mem (ansBuf + 2 * i + 1) = 0; rw [add_assoc]; exact hans_z (2 * i + 1) (by omega) (by omega))
        hmem_b hbod_l
      obtain ⟨hkl_le, _, _, hfr_l, dbs', hslice', hfull', hc'⟩ := hlk
      have hnik : newInsKeys (ctx.ops.take (i + 1)) = newInsKeys (ctx.ops.take i) := by
        rw [newInsKeys_take_succ ctx.ops hi, hop]
      exact ⟨hkl_le, hfr_l, dbs', hslice', heval_succ ▸ hfull', hnik ▸ hc'⟩
  obtain ⟨hkl_le, hfr_l, hstate'⟩ := hkl_and_inv
  have hcost_tot : k6r ≤ C_dictOp + 35 := by
    have hk_if : k7c ≤ k_l + 30 := by
      rw [hk_if0, hk_br0, hk_lk, hk_sta]; simp only [Expr.size, argsSize]; omega
    have hk7_4 : k7r = 4 := by rw [hk7]; decide
    omega
  have hmem_s7 : st'.mem = Function.update sb_l.mem (ansBuf + 2 * i) va := by rw [hst'_eq, hs7_eq]
  have hpos_s7 : st'.pos = sb_l.pos := by rw [hst'_eq, hs7_eq]
  have hbuf_same : memSlice st'.mem buf (dictMemSize k) = memSlice sb_l.mem buf (dictMemSize k) :=
    memSlice_congr fun a ha1 ha2 => by rw [hmem_s7, Function.update_of_ne (by omega)]
  have hops_same : memSlice st'.mem opsBuf (4 * ops.length) = encodeDictOps ops := by
    rw [← hops_m]; refine memSlice_congr fun a ha1 ha2 => ?_
    rw [hmem_s7, Function.update_of_ne (by omega)]
    exact hfr_l a (by omega) (by omega)
  have hans_same : ∀ j, 2 * (i + 1) ≤ j → j < 2 * ops.length → st'.mem (ansBuf + j) = 0 := fun j hj1 hj2 => by
    rw [hmem_s7, Function.update_of_ne (by omega), hfr_l (ansBuf + j) (by omega) (by omega)]
    exact hans_z j (by omega) hj2
  refine ⟨ho_eq, hcost_tot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (Runs.wordsOk hrun hw6).1, hops_same, hans_same, ?_⟩
  · rw [hst'_eq, hs7_eq]; simp [hr0]
  · rw [hst'_eq, hs7_eq]; simp [hr1]
  · rw [hst'_eq, hs7_eq]; simp [hr2]
  · rw [hst'_eq, hs7_eq]; simp [hr3]
  · rw [hst'_eq, hs7_eq]; simp [hr4]
  · rw [hst'_eq, hs7_eq]; simp [hr5]
  · rw [hst'_eq]; simp
  · cases ctxOpt with
    | none => obtain ⟨dss', h1, h2, h3⟩ := hstate'; exact ⟨dss', hbuf_same.trans h1, h2, h3⟩
    | some ctx => obtain ⟨dbs', h1, h2, h3⟩ := hstate'; exact ⟨dbs', hbuf_same.trans h1, h2, hpos_s7 ▸ h3⟩

private theorem dictRunOps_iter_insert {w k bWord buf opsBuf ansBuf i ik1 ik2 ival : ℕ}
    {ops : List DictOp} {ω : ℕ → Bool} {ctxOpt : Option TapeCtx}
    (S : DictProgramSpecs w) (D : DictDetSpecs w)
    (hSps : S.K_ps = K_dictPoolScan) (hSff : S.K_ff = K_dictFindFast)
    (hSinf : S.K_inf = K_dictInsertNewFast)
    (hFE : Meets w dictProgram (dictIdx "dictFindEntry")
      ((dictFindEntrySpec w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (hins_proc : dictProgram.procs[dictIdx "dictInsert"]? =
      some (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")))
    (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hops_w : opsBuf + 4 * ops.length ≤ 2 ^ w) (hans_w : ansBuf + 2 * ops.length ≤ 2 ^ w)
    (hdisj_bo : buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba : buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hdisj_oa : opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf)
    (hctx : CtxMatch w k bWord ops ω ctxOpt)
    (hi : i < ops.length) (hop : ops[i] = .insert ik1 ik2 ival)
    (heval_succ : (evalAllOps DictState.empty (ops.take (i + 1))).1 =
      ((DictOp.insert ik1 ik2 ival).eval (evalAllOps DictState.empty (ops.take i)).1).1)
    {s6 st' : State} {o : Outcome} {k6r : ℕ}
    (hinv6 : RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt i s6)
    (hr9 : s6.regs 9 = 1) (hr10 : s6.regs 10 = ik1) (hr11 : s6.regs 11 = ik2)
    (hr12 : s6.regs 12 = ival) (hr13 : s6.regs 13 = 2 * i)
    (hrun : Runs w dictProgram ω dictRunOpsBranchStmt s6 o st' k6r) :
    o = .normal ∧ k6r ≤ C_dictOp + 35 ∧
    RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt (i + 1) st' := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr7, hw6, hops_m, hans_z, hstate⟩ := hinv6
  have h1w : 1 < 2 ^ w := by omega
  have h2i_lt : 2 * i + 2 ≤ 2 * ops.length := by omega
  unfold dictRunOpsBranchStmt at hrun
  obtain ⟨s7, k7c, k7r, hif0, ha7, hck7⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v7, hv7, ho_eq, hst'_eq, hk7⟩ := runs_assign_iff.mp ha7
  obtain ⟨vc0, kbr0, hvc0, hbr0, hk_if0⟩ := runs_cond_iff.mp hif0
  have hvc0_0 : vc0 = 0 := by
    simp only [Expr.eval, BinOp.eval, hr9, Nat.two_pow_pos w, one_ne_zero, ↓reduceIte, Option.some.injEq] at hvc0
    exact hvc0.symm
  subst hvc0_0
  obtain ⟨sa1, ka1, kb1, hst_a0, rb1, hk_br0⟩ := runs_seq_of_noRet rfl hbr0
  obtain ⟨xa0, va0, hxa0, hva0, _, rfl, hk_sa0⟩ := runs_store_iff.mp hst_a0
  have hxa0_eq : xa0 = ansBuf + 2 * i := by
    simp only [Expr.eval, BinOp.eval, hr5, hr13,
      show ansBuf + 2 * i < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hxa0; exact hxa0.symm
  have hva0_eq : va0 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hva0; exact hva0.symm
  subst xa0; subst va0
  obtain ⟨sa2, ka2, kb2, hst_a1, hif1, hk_rb1⟩ := runs_seq_of_noRet rfl rb1
  obtain ⟨xa1, va1, hxa1, hva1, _, rfl, hk_sa1⟩ := runs_store_iff.mp hst_a1
  have hxa1_eq : xa1 = ansBuf + 2 * i + 1 := by
    simp only [Expr.eval, BinOp.eval, hr5, hr13,
      show ansBuf + 2 * i < 2 ^ w by omega, h1w, show ansBuf + 2 * i + 1 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hxa1; exact hxa1.symm
  have hva1_eq : va1 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hva1; exact hva1.symm
  subst xa1; subst va1
  obtain ⟨vc1, kbr1, hvc1, hc_ins, hk_if1⟩ := runs_cond_iff.mp hif1
  have hvc1_1 : vc1 = 1 := by
    simp only [Expr.eval, BinOp.eval, hr9, h1w, ↓reduceIte, Option.some.injEq] at hvc1
    exact hvc1.symm
  subst hvc1_1
  obtain ⟨vs_i, body_i, o_i, sb_i, k_i, ha_i, hp_i, hbod_i, _, hs7_eq, hk_ins⟩ := runs_call_iff.mp hc_ins
  rw [hins_proc, Option.some.injEq] at hp_i; subst hp_i
  have hvs_i : vs_i = [buf, ik1, ik2, ival] := by
    simp only [evalArgs, Expr.eval, hr0, hr10, hr11, hr12, Option.some.injEq] at ha_i
    exact ha_i.symm
  subst hvs_i
  dsimp only at hbod_i
  have hv7_eq : v7 = i + 1 := by
    rw [hs7_eq] at hv7
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (7 : ℕ) ≠ 6),
      hr7, h1w, show i + 1 < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hv7
    exact hv7.symm
  subst v7
  set mem_a := Function.update (Function.update s6.mem (ansBuf + 2 * i) 0) (ansBuf + 2 * i + 1) 0
  have hmem_a_eq : ∀ a, a ≠ ansBuf + 2 * i → a ≠ ansBuf + 2 * i + 1 → mem_a a = s6.mem a := fun a h1 h2 => by
    dsimp only [mem_a]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hbuf_a : memSlice mem_a buf (dictMemSize k) = memSlice s6.mem buf (dictMemSize k) :=
    memSlice_congr fun a ha1 ha2 => hmem_a_eq a (by omega) (by omega)
  have hw_sti : WordsOk w (startState [buf, ik1, ik2, ival] mem_a s6.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · unfold dictMemSize at hbuf; omega
      · rw [← hr10]; exact hw6.1 10
      · rw [← hr11]; exact hw6.1 11
      · rw [← hr12]; exact hw6.1 12)
      (fun a => by
        dsimp only [mem_a]
        by_cases h1 : a = ansBuf + 2 * i + 1; · subst h1; simp [Nat.two_pow_pos w]
        · rw [Function.update_of_ne h1]
          by_cases h2 : a = ansBuf + 2 * i; · subst h2; simp [Nat.two_pow_pos w]
          · rw [Function.update_of_ne h2]; exact hw6.2 a)
  have hki_and_inv : k_i ≤ C_dictOp ∧
      (∀ a, a < buf ∨ buf + dictMemSize k ≤ a → sb_i.mem a = mem_a a) ∧
      match ctxOpt with
      | none =>
        ∃ dss' : DictSmallState,
          memSlice sb_i.mem buf (dictMemSize k) = dss'.toList ∧
          DictFullInv w k (.small dss') (evalAllOps DictState.empty (ops.take (i + 1))).1 ∧
          dss'.hdr.getD HDR_POOLLEN 0 ≤ i + 1
      | some ctx =>
        ∃ dbs' : DictBigState,
          memSlice sb_i.mem buf (dictMemSize k) = dbs'.toList ∧
          DictFullInv w k (.big dbs') (evalAllOps DictState.empty (ops.take (i + 1))).1 ∧
          TapeCoupled ctx dbs' (newInsKeys (ops.take (i + 1))).length sb_i.pos := by
    cases ctxOpt with
    | none =>
      obtain ⟨dss, hmem_s, hfull_s, hpl_s⟩ := hstate
      have hk_lt : k < K0 := hctx
      have hwf_s : dss.WF k := hfull_s.1.hwf.2
      have hins_p := hfull_s.insert_pre ik1 ik2 ival (fun _ => by change dss.hdr.getD HDR_POOLLEN 0 < k; omega)
      have hpre_i : ((dictInsertSpec w).withCost fun x _ =>
          (if x.2.1.isFast then S.K_ff + S.K_inf else S.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).pre
          (k, .small dss, ik1, ik2, ival, BigInv w k) [buf, ik1, ik2, ival]
          (heapOfList buf dss.toList) (S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) + 160) := by
        refine ⟨heapOfList buf dss.toList, Heap.empty, 0, S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) + 160,
          Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
        · dsimp only [dictInsertSpec]
          rw [Assn.iSup_apply]; refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hins_p.1, hins_p.2.1, hins_p.2.2.1, hins_p.2.2.2⟩, ?_⟩⟩
          change dss.toAssn buf k _ 0; rw [dss.toAssn_eq_list hwf_s buf]; exact assn_list_heapOfList buf _
        · simp only [DictMemState.isFast, DictMemState.hdr, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
      obtain ⟨⟨h', c', hq, hin', _, hcost_i, hfr_i⟩, _⟩ :=
        Meets.apply_runs S.hInsert hins_proc rfl hpre_i
          (heapOfList_in_of_memSlice (by change memSlice mem_a buf dss.toList.length = dss.toList; rw [dss.toList_length hk_lt hwf_s, hbuf_a]; exact hmem_s))
          (heapOfList_addrOk (by rw [dss.toList_length hk_lt hwf_s]; exact hbuf)) hw_sti hbod_i
      obtain ⟨hi1, hi2, ci1, ci2, hdi, rfl, rfl, hpost_i, hgci⟩ := hq
      dsimp only [Spec.withCost, dictInsertSpec] at hpost_i
      rw [Assn.iSup_apply] at hpost_i; obtain ⟨buf', hpost_i⟩ := hpost_i
      rw [Assn.iSup_apply] at hpost_i; obtain ⟨ms', hpost_i⟩ := hpost_i
      obtain ⟨⟨hargs_i, _, hwf_ms_i, hrel_i⟩, hms_i⟩ := Assn.pure_mul_apply.mp hpost_i
      have hbuf' : buf' = buf := (List.cons.inj hargs_i).1.symm; subst buf'
      have hc1 : 0 ≤ ci1 := noDebt_dictMemState hi1 ci1 hms_i
      have hc2 : 0 ≤ ci2 := Assn.noDebt_gc hi2 ci2 hgci
      have hki_le : k_i ≤ C_dictOp := by
        have := le_C_dictOp_small; rw [← hSps] at this
        have hmul : S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) ≤ S.K_ps * K0 :=
          Nat.mul_le_mul_left _ (by omega)
        have hcast : (↑(S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1)) : ℤ) =
            ↑S.K_ps * (↑(dss.hdr.getD HDR_POOLLEN 0) + 1) := by push_cast; rfl
        omega
      cases ms' with
      | big _ => exact False.elim hrel_i
      | small dss' =>
        have hfull_s' := (hfull_s.insert_preserves hwf_ms_i (fun _ => by change dss.hdr.getD HDR_POOLLEN 0 < k; omega) hrel_i).1
        have hwf_s' : dss'.WF k := hfull_s'.1.hwf.2
        have hslice_s' := memSlice_of_small_toAssn hk_lt hwf_s' ⟨hi1, hi2, ci1, ci2, hdi, rfl, rfl, hms_i, hgci⟩ hin'
        have hpl_s' : dss'.hdr.getD HDR_POOLLEN 0 ≤ i + 1 := by
          unfold DictInsertPost at hrel_i; dsimp only at hrel_i
          split_ifs at hrel_i
          · subst dss'; exact le_trans hpl_s (Nat.le_succ _)
          · subst dss'; dsimp only [DictMemState.hdr]
            rw [inv_getD_set_self (by rw [hwf_s.1]; unfold HDR_POOLLEN HDR_SIZE; omega)]; omega
        exact ⟨hki_le, fun a ha => hfr_i a (heapOfList_apply_none (by rw [dss.toList_length hk_lt hwf_s]; exact ha)),
          dss', hslice_s', heval_succ ▸ hfull_s', hpl_s'⟩
    | some ctx =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hg⟩ := hctx
      obtain ⟨dbs, hmem_b, hfull_b, hc_b⟩ := hstate
      set t := (newInsKeys (ctx.ops.take i)).length
      have htk_eq : newInsKeys (ctx.ops.take i) = ctx.K.take t := newInsKeys_take_eq_take ctx.ops i
      have hnext : (ik1, ik2) ∈ ctx.K.take t ∨ ∃ ht : t < ctx.K.length, ctx.K[t] = (ik1, ik2) := by
        by_cases hm : (ik1, ik2) ∈ newInsKeys (ctx.ops.take i)
        · exact Or.inl (htk_eq ▸ hm)
        · right
          have hsucc := newInsKeys_take_succ ctx.ops hi
          rw [hop] at hsucc; dsimp only at hsucc; simp only [hm, ↓reduceIte] at hsucc
          obtain ⟨suf, hsuf⟩ := newInsKeys_take_prefix ctx.ops (i + 1)
          rw [hsucc] at hsuf
          have ht_lt : t < ctx.K.length := by
            change t < (newInsKeys ctx.ops).length; rw [hsuf]; simp [t]
          refine ⟨ht_lt, ?_⟩
          have hget_t : (newInsKeys ctx.ops)[t]'(ht_lt) = (ik1, ik2) := by
            have h1 : (newInsKeys (ctx.ops.take i) ++ [(ik1, ik2)] ++ suf)[t]'(by rw [← hsuf]; exact ht_lt) = (ik1, ik2) := by
              rw [List.getElem_append_left (by simp [t]), List.getElem_append_right (by simp [t])]
              simp [t]
            simpa [hsuf] using h1
          exact hget_t
      have hins := dictInsert_good_tape S D hSff hSinf hFE hg hfull_b (hc_b.hpos ▸ hc_b) hnext hbuf
        (st := startState [buf, ik1, ik2, ival] mem_a s6.pos) rfl hc_b.hpos hw_sti
        (hbuf_a.trans hmem_b) hbod_i
      obtain ⟨hki_le, hfr_i, dbs', hslice', hfull', hc'⟩ := hins
      have ht'_eq : (if (ik1, ik2) ∈ ctx.K.take t then t else t + 1) = (newInsKeys (ctx.ops.take (i + 1))).length := by
        rw [newInsKeys_take_succ ctx.ops hi, hop]; dsimp only
        by_cases hm : (ik1, ik2) ∈ newInsKeys (ctx.ops.take i)
        · simp only [htk_eq ▸ hm, hm, ↓reduceIte]; rfl
        · simp only [htk_eq ▸ hm, hm, ↓reduceIte, List.length_append, List.length_singleton, t]
      exact ⟨hki_le, hfr_i, dbs', hslice', heval_succ ▸ hfull', ht'_eq ▸ hc'⟩
  obtain ⟨hki_le, hfr_i, hstate'⟩ := hki_and_inv
  have hcost_tot : k6r ≤ C_dictOp + 35 := by
    have hk_if : k7c ≤ k_i + 30 := by
      rw [hk_if0, hk_br0, hk_sa0, hk_rb1, hk_sa1, hk_if1, hk_ins]; simp only [Expr.size, argsSize]; omega
    have hk7_4 : k7r = 4 := by rw [hk7]; decide
    omega
  have hmem_s7 : st'.mem = sb_i.mem := by rw [hst'_eq, hs7_eq]
  have hpos_s7 : st'.pos = sb_i.pos := by rw [hst'_eq, hs7_eq]
  have hops_same : memSlice st'.mem opsBuf (4 * ops.length) = encodeDictOps ops := by
    rw [← hops_m]; refine memSlice_congr fun a ha1 ha2 => ?_
    rw [hmem_s7, hfr_i a (by omega), hmem_a_eq a (by omega) (by omega)]
  have hans_same : ∀ j, 2 * (i + 1) ≤ j → j < 2 * ops.length → st'.mem (ansBuf + j) = 0 := fun j hj1 hj2 => by
    rw [hmem_s7, hfr_i (ansBuf + j) (by omega), hmem_a_eq (ansBuf + j) (by omega) (by omega)]
    exact hans_z j (by omega) hj2
  refine ⟨ho_eq, hcost_tot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (Runs.wordsOk hrun hw6).1, hops_same, hans_same, ?_⟩
  · rw [hst'_eq, hs7_eq]; simp [hr0]
  · rw [hst'_eq, hs7_eq]; simp [hr1]
  · rw [hst'_eq, hs7_eq]; simp [hr2]
  · rw [hst'_eq, hs7_eq]; simp [hr3]
  · rw [hst'_eq, hs7_eq]; simp [hr4]
  · rw [hst'_eq, hs7_eq]; simp [hr5]
  · rw [hst'_eq]; simp
  · cases ctxOpt with
    | none => obtain ⟨dss', h1, h2, h3⟩ := hstate'; exact ⟨dss', by rw [hmem_s7]; exact h1, h2, h3⟩
    | some ctx => obtain ⟨dbs', h1, h2, h3⟩ := hstate'; exact ⟨dbs', by rw [hmem_s7]; exact h1, h2, hpos_s7 ▸ h3⟩

private theorem dictRunOps_iter_delete {w k bWord buf opsBuf ansBuf i dk1 dk2 : ℕ}
    {ops : List DictOp} {ω : ℕ → Bool} {ctxOpt : Option TapeCtx}
    (S : DictProgramSpecs w) (hSps : S.K_ps = K_dictPoolScan) (hSff : S.K_ff = K_dictFindFast)
    (hdel_proc : dictProgram.procs[dictIdx "dictDelete"]? = some (dictDelete (dictIdx "dictFindEntry")))
    (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hops_w : opsBuf + 4 * ops.length ≤ 2 ^ w) (hans_w : ansBuf + 2 * ops.length ≤ 2 ^ w)
    (hdisj_bo : buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba : buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hdisj_oa : opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf)
    (hctx : CtxMatch w k bWord ops ω ctxOpt)
    (hi : i < ops.length) (hop : ops[i] = .delete dk1 dk2)
    (heval_succ : (evalAllOps DictState.empty (ops.take (i + 1))).1 =
      ((DictOp.delete dk1 dk2).eval (evalAllOps DictState.empty (ops.take i)).1).1)
    {s6 st' : State} {o : Outcome} {k6r : ℕ}
    (hinv6 : RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt i s6)
    (hr9 : s6.regs 9 = 2) (hr10 : s6.regs 10 = dk1) (hr11 : s6.regs 11 = dk2)
    (hr13 : s6.regs 13 = 2 * i)
    (hrun : Runs w dictProgram ω dictRunOpsBranchStmt s6 o st' k6r) :
    o = .normal ∧ k6r ≤ C_dictOp + 35 ∧
    RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt (i + 1) st' := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr7, hw6, hops_m, hans_z, hstate⟩ := hinv6
  have h1w : 1 < 2 ^ w := by omega
  have h2i_lt : 2 * i + 2 ≤ 2 * ops.length := by omega
  unfold dictRunOpsBranchStmt at hrun
  obtain ⟨s7, k7c, k7r, hif0, ha7, hck7⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v7, hv7, ho_eq, hst'_eq, hk7⟩ := runs_assign_iff.mp ha7
  obtain ⟨vc0, kbr0, hvc0, hbr0, hk_if0⟩ := runs_cond_iff.mp hif0
  have hvc0_0 : vc0 = 0 := by
    simp only [Expr.eval, BinOp.eval, hr9, Nat.two_pow_pos w, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
      Option.some.injEq] at hvc0
    exact hvc0.symm
  subst hvc0_0
  obtain ⟨sa1, ka1, kb1, hst_a0, rb1, hk_br0⟩ := runs_seq_of_noRet rfl hbr0
  obtain ⟨xa0, va0, hxa0, hva0, _, rfl, hk_sa0⟩ := runs_store_iff.mp hst_a0
  have hxa0_eq : xa0 = ansBuf + 2 * i := by
    simp only [Expr.eval, BinOp.eval, hr5, hr13,
      show ansBuf + 2 * i < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hxa0; exact hxa0.symm
  have hva0_eq : va0 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hva0; exact hva0.symm
  subst xa0; subst va0
  obtain ⟨sa2, ka2, kb2, hst_a1, hif1, hk_rb1⟩ := runs_seq_of_noRet rfl rb1
  obtain ⟨xa1, va1, hxa1, hva1, _, rfl, hk_sa1⟩ := runs_store_iff.mp hst_a1
  have hxa1_eq : xa1 = ansBuf + 2 * i + 1 := by
    simp only [Expr.eval, BinOp.eval, hr5, hr13,
      show ansBuf + 2 * i < 2 ^ w by omega, h1w, show ansBuf + 2 * i + 1 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hxa1; exact hxa1.symm
  have hva1_eq : va1 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hva1; exact hva1.symm
  subst xa1; subst va1
  obtain ⟨vc1, kbr1, hvc1, hc_del, hk_if1⟩ := runs_cond_iff.mp hif1
  have hvc1_0 : vc1 = 0 := by
    simp only [Expr.eval, BinOp.eval, hr9, h1w, show (2 : ℕ) ≠ 1 by decide, Nat.two_pow_pos w,
      ↓reduceIte, Option.some.injEq] at hvc1
    exact hvc1.symm
  subst hvc1_0
  obtain ⟨vs_d, body_d, o_d, sb_d, k_d, ha_d, hp_d, hbod_d, _, hs7_eq, hk_del⟩ := runs_call_iff.mp hc_del
  rw [hdel_proc, Option.some.injEq] at hp_d; subst hp_d
  have hvs_d : vs_d = [buf, dk1, dk2] := by
    simp only [evalArgs, Expr.eval, hr0, hr10, hr11, Option.some.injEq] at ha_d
    exact ha_d.symm
  subst hvs_d
  dsimp only at hbod_d
  have hv7_eq : v7 = i + 1 := by
    rw [hs7_eq] at hv7
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (7 : ℕ) ≠ 6),
      hr7, h1w, show i + 1 < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hv7
    exact hv7.symm
  subst v7
  set mem_a := Function.update (Function.update s6.mem (ansBuf + 2 * i) 0) (ansBuf + 2 * i + 1) 0
  have hmem_a_eq : ∀ a, a ≠ ansBuf + 2 * i → a ≠ ansBuf + 2 * i + 1 → mem_a a = s6.mem a := fun a h1 h2 => by
    dsimp only [mem_a]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hbuf_a : memSlice mem_a buf (dictMemSize k) = memSlice s6.mem buf (dictMemSize k) :=
    memSlice_congr fun a ha1 ha2 => hmem_a_eq a (by omega) (by omega)
  have hw_std : WordsOk w (startState [buf, dk1, dk2] mem_a s6.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · unfold dictMemSize at hbuf; omega
      · rw [← hr10]; exact hw6.1 10
      · rw [← hr11]; exact hw6.1 11)
      (fun a => by
        dsimp only [mem_a]
        by_cases h1 : a = ansBuf + 2 * i + 1; · subst h1; simp [Nat.two_pow_pos w]
        · rw [Function.update_of_ne h1]
          by_cases h2 : a = ansBuf + 2 * i; · subst h2; simp [Nat.two_pow_pos w]
          · rw [Function.update_of_ne h2]; exact hw6.2 a)
  have hkd_and_inv : k_d ≤ C_dictOp ∧
      (∀ a, a < buf ∨ buf + dictMemSize k ≤ a → sb_d.mem a = mem_a a) ∧
      match ctxOpt with
      | none =>
        ∃ dss' : DictSmallState,
          memSlice sb_d.mem buf (dictMemSize k) = dss'.toList ∧
          DictFullInv w k (.small dss') (evalAllOps DictState.empty (ops.take (i + 1))).1 ∧
          dss'.hdr.getD HDR_POOLLEN 0 ≤ i + 1
      | some ctx =>
        ∃ dbs' : DictBigState,
          memSlice sb_d.mem buf (dictMemSize k) = dbs'.toList ∧
          DictFullInv w k (.big dbs') (evalAllOps DictState.empty (ops.take (i + 1))).1 ∧
          TapeCoupled ctx dbs' (newInsKeys (ops.take (i + 1))).length sb_d.pos := by
    cases ctxOpt with
    | none =>
      obtain ⟨dss, hmem_s, hfull_s, hpl_s⟩ := hstate
      have hk_lt : k < K0 := hctx
      have hwf_s : dss.WF k := hfull_s.1.hwf.2
      have hpre_d : ((dictDeleteSpec w).withCost fun x _ =>
          (if x.2.1.isFast then S.K_ff else S.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90).pre
          (k, .small dss, dk1, dk2) [buf, dk1, dk2]
          (heapOfList buf dss.toList) (S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) + 90) := by
        refine ⟨heapOfList buf dss.toList, Heap.empty, 0, S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) + 90,
          Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ?_⟩
        · dsimp only [dictDeleteSpec]
          rw [Assn.iSup_apply]; refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hfull_s.toFindReady, hfull_s.findEntryVal_bound dk1 dk2⟩, ?_⟩⟩
          change dss.toAssn buf k _ 0; rw [dss.toAssn_eq_list hwf_s buf]; exact assn_list_heapOfList buf _
        · simp only [DictMemState.isFast, DictMemState.hdr, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩
      obtain ⟨⟨h', c', hq, hin', _, hcost_d, hfr_d⟩, _⟩ :=
        Meets.apply_runs S.hDelete hdel_proc rfl hpre_d
          (heapOfList_in_of_memSlice (by change memSlice mem_a buf dss.toList.length = dss.toList; rw [dss.toList_length hk_lt hwf_s, hbuf_a]; exact hmem_s))
          (heapOfList_addrOk (by rw [dss.toList_length hk_lt hwf_s]; exact hbuf)) hw_std hbod_d
      obtain ⟨hd1, hd2, cd1, cd2, hdd, rfl, rfl, hpost_d, hgcd⟩ := hq
      dsimp only [Spec.withCost, dictDeleteSpec] at hpost_d
      rw [Assn.iSup_apply] at hpost_d; obtain ⟨buf', hpost_d⟩ := hpost_d
      rw [Assn.iSup_apply] at hpost_d; obtain ⟨ms', hpost_d⟩ := hpost_d
      obtain ⟨⟨hargs_d, _, hwf_ms_d, hrel_d⟩, hms_d⟩ := Assn.pure_mul_apply.mp hpost_d
      have hbuf' : buf' = buf := (List.cons.inj hargs_d).1.symm; subst buf'
      have hc1 : 0 ≤ cd1 := noDebt_dictMemState hd1 cd1 hms_d
      have hc2 : 0 ≤ cd2 := Assn.noDebt_gc hd2 cd2 hgcd
      have hkd_le : k_d ≤ C_dictOp := by
        have := le_C_dictOp_small; rw [← hSps] at this
        have hmul : S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1) ≤ S.K_ps * K0 :=
          Nat.mul_le_mul_left _ (by omega)
        have hcast : (↑(S.K_ps * (dss.hdr.getD HDR_POOLLEN 0 + 1)) : ℤ) =
            ↑S.K_ps * (↑(dss.hdr.getD HDR_POOLLEN 0) + 1) := by push_cast; rfl
        omega
      cases ms' with
      | big _ => exact False.elim hrel_d
      | small dss' =>
        have hfull_s' := (hfull_s.delete_preserves hwf_ms_d hrel_d).1
        have hwf_s' : dss'.WF k := hfull_s'.1.hwf.2
        have hslice_s' := memSlice_of_small_toAssn hk_lt hwf_s' ⟨hd1, hd2, cd1, cd2, hdd, rfl, rfl, hms_d, hgcd⟩ hin'
        have hpl_s' : dss'.hdr.getD HDR_POOLLEN 0 ≤ i + 1 := by
          have : dss'.hdr = dss.hdr := by rw [hrel_d]
          rw [this]; omega
        exact ⟨hkd_le, fun a ha => hfr_d a (heapOfList_apply_none (by rw [dss.toList_length hk_lt hwf_s]; exact ha)),
          dss', hslice_s', heval_succ ▸ hfull_s', hpl_s'⟩
    | some ctx =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hg⟩ := hctx
      obtain ⟨dbs, hmem_b, hfull_b, hc_b⟩ := hstate
      have hdel := dictDelete_good_tape S hSff hg hfull_b (hc_b.hpos ▸ hc_b) hbuf
        (st := startState [buf, dk1, dk2] mem_a s6.pos) rfl hc_b.hpos hw_std (hbuf_a.trans hmem_b) hbod_d
      obtain ⟨hkd_le, _, hfr_d, dbs', hslice', hfull', hc'⟩ := hdel
      have hnik : newInsKeys (ctx.ops.take (i + 1)) = newInsKeys (ctx.ops.take i) := by
        rw [newInsKeys_take_succ ctx.ops hi, hop]
      exact ⟨hkd_le, hfr_d, dbs', hslice', heval_succ ▸ hfull', hnik ▸ hc'⟩
  obtain ⟨hkd_le, hfr_d, hstate'⟩ := hkd_and_inv
  have hcost_tot : k6r ≤ C_dictOp + 35 := by
    have hk_if : k7c ≤ k_d + 30 := by
      rw [hk_if0, hk_br0, hk_sa0, hk_rb1, hk_sa1, hk_if1, hk_del]; simp only [Expr.size, argsSize]; omega
    have hk7_4 : k7r = 4 := by rw [hk7]; decide
    omega
  have hmem_s7 : st'.mem = sb_d.mem := by rw [hst'_eq, hs7_eq]
  have hpos_s7 : st'.pos = sb_d.pos := by rw [hst'_eq, hs7_eq]
  have hops_same : memSlice st'.mem opsBuf (4 * ops.length) = encodeDictOps ops := by
    rw [← hops_m]; refine memSlice_congr fun a ha1 ha2 => ?_
    rw [hmem_s7, hfr_d a (by omega), hmem_a_eq a (by omega) (by omega)]
  have hans_same : ∀ j, 2 * (i + 1) ≤ j → j < 2 * ops.length → st'.mem (ansBuf + j) = 0 := fun j hj1 hj2 => by
    rw [hmem_s7, hfr_d (ansBuf + j) (by omega), hmem_a_eq (ansBuf + j) (by omega) (by omega)]
    exact hans_z j (by omega) hj2
  refine ⟨ho_eq, hcost_tot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (Runs.wordsOk hrun hw6).1, hops_same, hans_same, ?_⟩
  · rw [hst'_eq, hs7_eq]; simp [hr0]
  · rw [hst'_eq, hs7_eq]; simp [hr1]
  · rw [hst'_eq, hs7_eq]; simp [hr2]
  · rw [hst'_eq, hs7_eq]; simp [hr3]
  · rw [hst'_eq, hs7_eq]; simp [hr4]
  · rw [hst'_eq, hs7_eq]; simp [hr5]
  · rw [hst'_eq]; simp
  · cases ctxOpt with
    | none => obtain ⟨dss', h1, h2, h3⟩ := hstate'; exact ⟨dss', by rw [hmem_s7]; exact h1, h2, h3⟩
    | some ctx => obtain ⟨dbs', h1, h2, h3⟩ := hstate'; exact ⟨dbs', by rw [hmem_s7]; exact h1, h2, hpos_s7 ▸ h3⟩

/-- One iteration of `dictRunOpsIterStmt` preserves `RunLoopInv` and finishes in `≤ C_dictOp + 80`
steps (with the underlying dictionary call itself taking `≤ C_dictOp` steps). -/
private theorem dictRunOps_iter_good {w k bWord buf opsBuf ansBuf : ℕ} {ops : List DictOp}
    {ω : ℕ → Bool} {ctxOpt : Option TapeCtx}
    (S : DictProgramSpecs w) (D : DictDetSpecs w)
    (hSps : S.K_ps = K_dictPoolScan) (hSff : S.K_ff = K_dictFindFast)
    (hSinf : S.K_inf = K_dictInsertNewFast)
    (hFE : Meets w dictProgram (dictIdx "dictFindEntry")
      ((dictFindEntrySpec w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (_hk1 : 1 ≤ k) (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w)
    (_hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hops_w : opsBuf + 4 * ops.length ≤ 2 ^ w) (hans_w : ansBuf + 2 * ops.length ≤ 2 ^ w)
    (hdisj_bo_ : 0 < ops.length → buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba_ : 0 < ops.length → buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hdisj_oa_ : 0 < ops.length → opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf)
    (hctx : CtxMatch w k bWord ops ω ctxOpt)
    {i : ℕ} (hi : i < ops.length)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hinv : RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt i st)
    (hrun : Runs w dictProgram ω dictRunOpsIterStmt st o st' cost) :
    o = .normal ∧ cost ≤ C_dictOp + 80 ∧
    RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt (i + 1) st' := by
  have hdisj_bo := hdisj_bo_ (by omega)
  have hdisj_ba := hdisj_ba_ (by omega)
  have hdisj_oa := hdisj_oa_ (by omega)
  have pOps : dictOps1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have pDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hlk_proc : dictProgram.procs[dictIdx "dictLookup"]? = some (dictLookup (dictIdx "dictFindEntry")) :=
    pOps.get (n := "dictLookup") (b := fun idx => dictLookup (idx "dictFindEntry")) (by simp [dictOps1Mod])
  have hdel_proc : dictProgram.procs[dictIdx "dictDelete"]? = some (dictDelete (dictIdx "dictFindEntry")) :=
    pOps.get (n := "dictDelete") (b := fun idx => dictDelete (idx "dictFindEntry")) (by simp [dictOps1Mod])
  have hins_proc : dictProgram.procs[dictIdx "dictInsert"]? =
      some (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) :=
    pDrv.get (n := "dictInsert") (b := fun idx => dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast"))
      (by simp [dictDriverMod])
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr7, hw, hops_m, hans_z, hstate⟩ := hinv
  have h1w : 1 < 2 ^ w := by omega
  have h2w : 2 < 2 ^ w := by omega
  have h3w : 3 < 2 ^ w := by omega
  have h4w : 4 < 2 ^ w := by omega
  have h4i_lt : 4 * i + 4 ≤ 4 * ops.length := by omega
  have h2i_lt : 2 * i + 2 ≤ 2 * ops.length := by omega
  have hget := encodeDictOps_getD ops hi
  have hops_at : ∀ r (hr : r < 4), st.mem (opsBuf + 4 * i + r) =
      (encodeDictOps ops)[4 * i + r]'(by rw [encodeDictOps_length]; omega) := fun r hr => by
    have h1 := memSlice_getD_eq (mem := st.mem) (a := opsBuf) (n := 4 * ops.length) (j := 4 * i + r) (by omega)
    rw [show opsBuf + (4 * i + r) = opsBuf + 4 * i + r by omega] at h1
    rw [← h1, hops_m, List.getD_eq_getElem _ 0 (by rw [encodeDictOps_length]; omega)]
  have htake_succ : ops.take (i + 1) = ops.take i ++ [ops[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have heval_succ : (evalAllOps DictState.empty (ops.take (i + 1))).1 =
      (ops[i].eval (evalAllOps DictState.empty (ops.take i)).1).1 := by
    rw [htake_succ, evalAllOps_append]; simp [evalAllOps]
  -- Peel the 6 header assignments of `dictRunOpsIterStmt`
  unfold dictRunOpsIterStmt at hrun
  obtain ⟨s1, k1c, k1r, ha8, r1, hck1⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v8, hv8, _, rfl, hk8⟩ := runs_assign_iff.mp ha8
  have hv8_eq : v8 = 4 * i := by
    simp only [Expr.eval, BinOp.eval, hr7, h4w, show 4 * i < 2 ^ w by omega, ↓reduceIte, Option.some.injEq] at hv8
    exact hv8.symm
  subst v8
  obtain ⟨s2, k2c, k2r, ha9, r2, hck2⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨v9, hv9, _, rfl, hk9⟩ := runs_assign_iff.mp ha9
  have hv9_eq : v9 = (encodeDictOps ops)[4 * i]'(by rw [encodeDictOps_length]; omega) := by
    have h0 := hops_at 0 (by omega); simp only [add_zero] at h0
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (3 : ℕ) ≠ 8),
      Function.update_self, hr3, show opsBuf + 4 * i < 2 ^ w by omega, ↓reduceIte,
      Option.map_some, h0, Option.some.injEq] at hv9
    exact hv9.symm
  subst v9
  obtain ⟨s3, k3c, k3r, ha10, r3, hck3⟩ := runs_seq_of_noRet rfl r2
  obtain ⟨v10, hv10, _, rfl, hk10⟩ := runs_assign_iff.mp ha10
  have hv10_eq : v10 = (encodeDictOps ops)[4 * i + 1]'(by rw [encodeDictOps_length]; omega) := by
    have h1 := hops_at 1 (by omega)
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), Function.update_of_ne (by decide : (3 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_self, hr3,
      show opsBuf + 4 * i < 2 ^ w by omega, h1w, show opsBuf + 4 * i + 1 < 2 ^ w by omega,
      ↓reduceIte, Option.map_some, h1, Option.some.injEq] at hv10
    exact hv10.symm
  subst v10
  obtain ⟨s4, k4c, k4r, ha11, r4, hck4⟩ := runs_seq_of_noRet rfl r3
  obtain ⟨v11, hv11, _, rfl, hk11⟩ := runs_assign_iff.mp ha11
  have hv11_eq : v11 = (encodeDictOps ops)[4 * i + 2]'(by rw [encodeDictOps_length]; omega) := by
    have h2 := hops_at 2 (by omega)
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 10), Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 8), Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_self, hr3,
      show opsBuf + 4 * i < 2 ^ w by omega, h2w, show opsBuf + 4 * i + 2 < 2 ^ w by omega,
      ↓reduceIte, Option.map_some, h2, Option.some.injEq] at hv11
    exact hv11.symm
  subst v11
  obtain ⟨s5, k5c, k5r, ha12, r5, hck5⟩ := runs_seq_of_noRet rfl r4
  obtain ⟨v12, hv12, _, rfl, hk12⟩ := runs_assign_iff.mp ha12
  have hv12_eq : v12 = (encodeDictOps ops)[4 * i + 3]'(by rw [encodeDictOps_length]; omega) := by
    have h3 := hops_at 3 (by omega)
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 11), Function.update_of_ne (by decide : (3 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), Function.update_of_ne (by decide : (3 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 11), Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_self, hr3,
      show opsBuf + 4 * i < 2 ^ w by omega, h3w, show opsBuf + 4 * i + 3 < 2 ^ w by omega,
      ↓reduceIte, Option.map_some, h3, Option.some.injEq] at hv12
    exact hv12.symm
  subst v12
  obtain ⟨s6, k6c, k6r, ha13, r6, hck6⟩ := runs_seq_of_noRet rfl r5
  obtain ⟨v13, hv13, _, hs6, hk13⟩ := runs_assign_iff.mp ha13
  have hv13_eq : v13 = 2 * i := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 12), Function.update_of_ne (by decide : (7 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), hr7, h2w, show 2 * i < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hv13
    exact hv13.symm
  subst v13
  have hpre_cost : k1c + k2c + k3c + k4c + k5c + k6c = 34 := by
    rw [hk8, hk9, hk10, hk11, hk12, hk13]; decide
  have hw_s6 : WordsOk w s6 :=
    (Runs.wordsOk ha13 (Runs.wordsOk ha12 (Runs.wordsOk ha11 (Runs.wordsOk ha10
      (Runs.wordsOk ha9 (Runs.wordsOk ha8 hw).1).1).1).1).1).1
  have hr_s6 : s6.regs 0 = buf ∧ s6.regs 1 = k ∧ s6.regs 2 = bWord ∧
      s6.regs 3 = opsBuf ∧ s6.regs 4 = ops.length ∧ s6.regs 5 = ansBuf ∧ s6.regs 7 = i ∧
      s6.regs 9 = (encodeDictOps ops)[4 * i]'(by rw [encodeDictOps_length]; omega) ∧
      s6.regs 10 = (encodeDictOps ops)[4 * i + 1]'(by rw [encodeDictOps_length]; omega) ∧
      s6.regs 11 = (encodeDictOps ops)[4 * i + 2]'(by rw [encodeDictOps_length]; omega) ∧
      s6.regs 12 = (encodeDictOps ops)[4 * i + 3]'(by rw [encodeDictOps_length]; omega) ∧
      s6.regs 13 = 2 * i := by
    rw [hs6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hr0, hr1, hr2, hr3, hr4, hr5, hr7]
  have hs6_mem : s6.mem = st.mem := by rw [hs6]
  have hs6_pos : s6.pos = st.pos := by rw [hs6]
  have hinv6 : RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt i s6 :=
    ⟨hr_s6.1, hr_s6.2.1, hr_s6.2.2.1, hr_s6.2.2.2.1, hr_s6.2.2.2.2.1, hr_s6.2.2.2.2.2.1,
      hr_s6.2.2.2.2.2.2.1, hw_s6, hs6_mem ▸ hops_m, hs6_mem ▸ hans_z, by
        cases ctxOpt <;> simpa [hs6_mem, hs6_pos] using hstate⟩
  have hcost_eq : cost = 40 + k6r := by omega
  cases hop : ops[i] with
  | lookup lk1 lk2 =>
    rw [hop] at hget heval_succ; dsimp only [DictOp.eval] at hget heval_succ
    obtain ⟨ho, hk6, hinv'⟩ := dictRunOps_iter_lookup S hSps hSff hlk_proc hops_len h4096 hbuf
      hops_w hans_w hdisj_bo hdisj_ba hdisj_oa hctx hi hop heval_succ hinv6
      (hr_s6.2.2.2.2.2.2.2.1.trans hget.1) (hr_s6.2.2.2.2.2.2.2.2.1.trans hget.2.1)
      (hr_s6.2.2.2.2.2.2.2.2.2.1.trans hget.2.2.1) hr_s6.2.2.2.2.2.2.2.2.2.2.2 r6
    exact ⟨ho, by omega, hinv'⟩
  | insert ik1 ik2 ival =>
    rw [hop] at hget heval_succ; dsimp only [DictOp.eval] at hget heval_succ
    obtain ⟨ho, hk6, hinv'⟩ := dictRunOps_iter_insert S D hSps hSff hSinf hFE hins_proc hops_len h4096 hbuf
      hops_w hans_w hdisj_bo hdisj_ba hdisj_oa hctx hi hop heval_succ hinv6
      (hr_s6.2.2.2.2.2.2.2.1.trans hget.1) (hr_s6.2.2.2.2.2.2.2.2.1.trans hget.2.1)
      (hr_s6.2.2.2.2.2.2.2.2.2.1.trans hget.2.2.1) (hr_s6.2.2.2.2.2.2.2.2.2.2.1.trans hget.2.2.2)
      hr_s6.2.2.2.2.2.2.2.2.2.2.2 r6
    exact ⟨ho, by omega, hinv'⟩
  | delete dk1 dk2 =>
    rw [hop] at hget heval_succ; dsimp only [DictOp.eval] at hget heval_succ
    obtain ⟨ho, hk6, hinv'⟩ := dictRunOps_iter_delete S hSps hSff hdel_proc hops_len h4096 hbuf
      hops_w hans_w hdisj_bo hdisj_ba hdisj_oa hctx hi hop heval_succ hinv6
      (hr_s6.2.2.2.2.2.2.2.1.trans hget.1) (hr_s6.2.2.2.2.2.2.2.2.1.trans hget.2.1)
      (hr_s6.2.2.2.2.2.2.2.2.2.1.trans hget.2.2.1) hr_s6.2.2.2.2.2.2.2.2.2.2.2 r6
    exact ⟨ho, by omega, hinv'⟩

/-- Loop induction for `while i < nOps { dictRunOpsIterStmt }`, tracking BOTH total loop cost
`≤ rem * (C_dictOp + 84) + 4` AND the exact per-operation trace with every single iteration costing
`≤ C_dictOp + 80` steps. -/
private theorem dictRunOps_loop_good {w k bWord buf opsBuf ansBuf : ℕ} {ops : List DictOp}
    {ω : ℕ → Bool} {ctxOpt : Option TapeCtx}
    (S : DictProgramSpecs w) (D : DictDetSpecs w)
    (hSps : S.K_ps = K_dictPoolScan) (hSff : S.K_ff = K_dictFindFast)
    (hSinf : S.K_inf = K_dictInsertNewFast)
    (hFE : Meets w dictProgram (dictIdx "dictFindEntry")
      ((dictFindEntrySpec w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (hk1 : 1 ≤ k) (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w)
    (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hops_w : opsBuf + 4 * ops.length ≤ 2 ^ w) (hans_w : ansBuf + 2 * ops.length ≤ 2 ^ w)
    (hdisj_bo : 0 < ops.length → buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba : 0 < ops.length → buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hdisj_oa : 0 < ops.length → opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf)
    (hctx : CtxMatch w k bWord ops ω ctxOpt) :
    ∀ (rem i : ℕ) (st st' : State) (o : Outcome) (cost : ℕ),
      i + rem = ops.length →
      RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt i st →
      Runs w dictProgram ω (.loop (.bin .lt (.reg 7) (.reg 4)) dictRunOpsIterStmt) st o st' cost →
      o = .normal ∧ cost ≤ rem * (C_dictOp + 84) + 4 ∧
      RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt ops.length st' ∧
      ∃ (stStep : Fin (rem + 1) → State) (opCost : Fin rem → ℕ),
        stStep 0 = st ∧ stStep ⟨rem, Nat.lt_succ_self rem⟩ = st' ∧
        ∀ j : Fin rem,
          Runs w dictProgram ω dictRunOpsIterStmt (stStep j.castSucc) .normal (stStep j.succ) (opCost j) ∧
          opCost j ≤ C_dictOp + 80 := by
  intro rem
  induction rem with
  | zero =>
    intro i st st' o cost hsum hinv hrun
    have hi_eq : i = ops.length := by omega
    rcases runs_loop_iff.mp hrun with ⟨_, ho, hst', hkc⟩ | ⟨vc, _, _, hvc, hne, _⟩ | ⟨vc, _, _, _, hvc, hne, _⟩
    · rw [hst']
      refine ⟨ho, by rw [hkc]; simp [Expr.size], hi_eq ▸ hinv,
        fun _ => st, fun j => Fin.elim0 j, rfl, rfl, fun j => Fin.elim0 j⟩
    · exfalso
      simp only [Expr.eval, BinOp.eval, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.1, hi_eq, lt_irrefl,
        ↓reduceIte, Nat.two_pow_pos w, Option.some.injEq] at hvc
      exact hne hvc.symm
    · exfalso
      simp only [Expr.eval, BinOp.eval, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.1, hi_eq, lt_irrefl,
        ↓reduceIte, Nat.two_pow_pos w, Option.some.injEq] at hvc
      exact hne hvc.symm
  | succ r ih =>
    intro i st st' o cost hsum hinv hrun
    rcases runs_loop_iff.mp hrun with ⟨hvc, _⟩ | ⟨_, _, _, _, _, hbod, _⟩ |
        ⟨vc, s1, k1, k2, hvc, _, hbod, hrest, hkc⟩
    · exfalso
      have h1w : 1 < 2 ^ w := by omega
      simp only [Expr.eval, BinOp.eval, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.1, show i < ops.length by omega,
        ↓reduceIte, h1w, Option.some.injEq] at hvc
      omega
    · exfalso
      have hno := Runs.normal_of_noRet rfl hbod
      cases hno
    · have hiter := dictRunOps_iter_good S D hSps hSff hSinf hFE hk1 hops_len h4096 hmem_w hbuf
        hops_w hans_w hdisj_bo hdisj_ba hdisj_oa hctx (by omega) hinv hbod
      obtain ⟨_, hk1_le, hinv1⟩ := hiter
      have hih := ih (i + 1) s1 st' o k2 (by omega) hinv1 hrest
      obtain ⟨ho, hk2_le, hinv_end, stSub, costSub, hsub0, hsubEnd, hsubStep⟩ := hih
      refine ⟨ho, ?_, hinv_end,
        Fin.cons st stSub, Fin.cons k1 costSub, rfl, ?_, fun j => ?_⟩
      · have hsz : (Expr.bin .lt (.reg 7) (.reg 4)).size = 3 := rfl
        have hmul : (r + 1) * (C_dictOp + 84) = (C_dictOp + 84) + r * (C_dictOp + 84) := by ring
        omega
      · simp [Fin.cons, hsubEnd]
      · refine Fin.cases ?_ ?_ j
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one]
          rw [show (1 : Fin (r + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, hsub0]
          exact ⟨hbod, hk1_le⟩
        · intro j'
          simp only [Fin.castSucc_succ, Fin.cons_succ]
          exact hsubStep j'

private theorem dictClearSpec_pre_of_heapOfList {w k buf K_clr : ℕ} {xs : List ℕ}
    (hlen : xs.length = dictMemSize k) (hmem_w : dictMemSize k < 2 ^ w) :
    ((dictClearSpec w).withCost fun x _ => K_clr * (x.1 + 1)).pre
      (k, xs) [buf, k] (heapOfList buf xs) (K_clr * (k + 1)) := by
  refine ⟨heapOfList buf xs, Heap.empty, 0, K_clr * (k + 1),
    Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
  dsimp only [dictClearSpec]
  rw [Assn.iSup_apply]
  exact ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hlen, hmem_w⟩, assn_list_heapOfList buf xs⟩⟩

private theorem dictRunOps_good_init {w k bWord buf opsBuf ansBuf k_cr : ℕ} {ops : List DictOp}
    {ω : ℕ → Bool}
    (S : DictProgramSpecs w) (D : DictDetSpecs w) (hScr : S.K_cr = K_dictCreate)
    (hcr_proc : dictProgram.procs[dictIdx "dictCreate"]? = some (dictCreate (dictIdx "dictCreateBig")))
    {st sb_cr s2 : State} {o_cr : Outcome}
    (hregs : st.regs = argRegs [buf, k, bWord, opsBuf, ops.length, ansBuf]) (hw : WordsOk w st)
    (hw_s2 : WordsOk w s2)
    (hs2 : s2 = { sb_cr with regs := Function.update (Function.update st.regs 6 o_cr.value) 7 0 })
    (hk1 : 1 ≤ k) (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w)
    (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hdisj_bo : 0 < ops.length → buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba : 0 < ops.length → buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hbig : K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hops_m : memSlice st.mem opsBuf (4 * ops.length) = encodeDictOps ops)
    (hans_z_at : ∀ j, 0 ≤ j → j < 2 * ops.length → st.mem (ansBuf + j) = 0)
    (hgood : K0 ≤ k → ω ∉ DictBadEvent w k bWord ops st.pos)
    (hbod_cr : Runs w dictProgram ω (dictCreate (dictIdx "dictCreateBig"))
      (startState [buf, k, bWord] st.mem st.pos) o_cr sb_cr k_cr) :
    ∃ ctxOpt : Option TapeCtx,
      k_cr ≤ K_dictCreate * (k + 1) ∧
      CtxMatch w k bWord ops ω ctxOpt ∧
      RunLoopInv w k bWord buf opsBuf ansBuf ops ctxOpt 0 s2 := by
  have hw_stcr : WordsOk w (startState [buf, k, bWord] st.mem st.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · unfold dictMemSize at hbuf; omega
      · unfold dictMemSize at hmem_w; omega
      · simpa [hregs, argRegs] using hw.1 2) hw.2
  by_cases hk : K0 ≤ k
  · obtain ⟨hbw1, h2bw, hw3bw, hbkbw, h6bw⟩ := hbig hk
    have hcr := dictCreate_good_tape S D hScr (st := startState [buf, k, bWord] st.mem st.pos)
      rfl hw_stcr hk hops_len h4096 hmem_w hbuf hbw1 h2bw hw3bw hbkbw h6bw
      (by dsimp only [startState]; exact hzero) (by dsimp only [startState]; exact hgood hk) hbod_cr
    dsimp only [startState] at hcr
    obtain ⟨_, hkcr_le, hfr_cr, dbs0, hmem0, hfull0, hc0, hg0⟩ := hcr
    refine ⟨some _, hkcr_le, ⟨rfl, rfl, rfl, rfl, rfl, hg0⟩,
      by rw [hs2]; simp [hregs, argRegs], by rw [hs2]; simp [hregs, argRegs],
      by rw [hs2]; simp [hregs, argRegs], by rw [hs2]; simp [hregs, argRegs],
      by rw [hs2]; simp [hregs, argRegs], by rw [hs2]; simp [hregs, argRegs],
      by rw [hs2]; simp, hw_s2, ?_, ?_, dbs0, by rw [hs2]; exact hmem0, hfull0, by rw [hs2]; exact hc0⟩
    · by_cases ho0 : ops.length = 0
      · rw [ho0]; simp [memSlice, encodeDictOps, List.eq_nil_of_length_eq_zero ho0]
      · have hbo := hdisj_bo (by omega)
        rw [hs2, ← hops_m]; exact memSlice_congr fun a ha1 ha2 => hfr_cr a (by omega)
    · intro j hj1 hj2
      have hba := hdisj_ba (by omega)
      rw [hs2, hfr_cr (ansBuf + j) (by omega)]; exact hans_z_at j (by omega) hj2
  · have hk_lt : k < K0 := by omega
    have hpre_cr : ((dictCreateSpec w).withCost fun x _ => S.K_cr * (x.1 + 1)).pre (k, bWord)
        [buf, k, bWord] (heapOfList buf (List.replicate (dictMemSize k) 0)) (S.K_cr * (k + 1)) := by
      refine ⟨heapOfList buf (List.replicate (dictMemSize k) 0), Heap.empty, 0, S.K_cr * (k + 1),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
      dsimp only [dictCreateSpec]
      rw [Assn.iSup_apply]
      refine ⟨buf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hk1, h4096, hmem_w, fun h => absurd h hk⟩,
        assn_list_heapOfList buf _⟩⟩
    obtain ⟨⟨h', c', hq, hin', _, hcost_cr, hfr_cr⟩, _⟩ :=
      Meets.apply_runs S.hCreate hcr_proc rfl hpre_cr
        (heapOfList_in_of_memSlice (by simpa [startState] using hzero))
        (heapOfList_addrOk (by simpa using hbuf)) hw_stcr hbod_cr
    obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
    dsimp only [Spec.withCost, dictCreateSpec] at hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨ms0, hpost⟩ := hpost
    obtain ⟨⟨hargs, _, hpc⟩, hms0⟩ := Assn.pure_mul_apply.mp hpost
    have hbuf' : buf' = buf := (List.cons.inj hargs).1.symm; subst buf'
    have hc1 : 0 ≤ c1 := noDebt_dictMemState h1 c1 hms0
    have hc2 : 0 ≤ c2 := Assn.noDebt_gc h2 c2 hgc
    have hkcr_le : k_cr ≤ K_dictCreate * (k + 1) := by
      have hcast : (↑(S.K_cr * (k + 1)) : ℤ) = ↑S.K_cr * (↑k + 1) := by push_cast; rfl
      rw [← hScr]; omega
    cases ms0 with
    | big _ => exfalso; exact hk hpc.1
    | small dss0 =>
      have hfull0 : DictFullInv w k (.small dss0) DictState.empty := DictFullInv.of_postCreate hk1 hmem_w hpc
      have hslice0 : memSlice sb_cr.mem buf (dictMemSize k) = dss0.toList :=
        memSlice_of_small_toAssn hk_lt hfull0.1.hwf.2 ⟨h1, h2, c1, c2, hd, rfl, rfl, hms0, hgc⟩ hin'
      have hpl0 : dss0.hdr.getD HDR_POOLLEN 0 = 0 := hpc.2.2.2.2.2.2.1
      refine ⟨none, hkcr_le, hk_lt,
        by rw [hs2]; simp [hregs, argRegs], by rw [hs2]; simp [hregs, argRegs],
        by rw [hs2]; simp [hregs, argRegs], by rw [hs2]; simp [hregs, argRegs],
        by rw [hs2]; simp [hregs, argRegs], by rw [hs2]; simp [hregs, argRegs],
        by rw [hs2]; simp, hw_s2, ?_, ?_, dss0, by rw [hs2]; exact hslice0, hfull0, by omega⟩
      · by_cases ho0 : ops.length = 0
        · rw [ho0]; simp [memSlice, encodeDictOps, List.eq_nil_of_length_eq_zero ho0]
        · have hbo := hdisj_bo (by omega)
          rw [hs2, ← hops_m]; exact memSlice_congr fun a ha1 ha2 => hfr_cr a (heapOfList_apply_none (by simp; omega))
      · intro j hj1 hj2
        have hba := hdisj_ba (by omega)
        rw [hs2, hfr_cr (ansBuf + j) (heapOfList_apply_none (by simp; omega))]; exact hans_z_at j (by omega) hj2

/-- **Exact-tape execution of `dictRunOps` on good tapes**:
- For `1 ≤ k < K0`: holds for EVERY `ω : ℕ → Bool` (failure probability `0`).
- For `K0 ≤ k`: holds for every `ω ∉ DictBadEvent w k bWord ops st.pos`.

Proves BOTH:
1. Total execution cost `cost ≤ C_dictTotal * (k + 1)` (`O(k)`, uniform in `w`), AND
2. Explicit per-operation worst-case time bound linked to this run: `dictCreate; i := 0` runs from
   `st` to `stStep 0` in `≤ K_dictCreate * (k + 1) + 10` steps, every iteration `j < ops.length`
   runs `dictRunOpsIterStmt` from `stStep j.castSucc` to `stStep j.succ` in `≤ C_dictOp + 80` steps
   (uniform `O(1)` constant), and `dictClear; return 0` runs from `stStep ops.length` to `st'` in
   `≤ K_dictClear * (k + 1) + 10` steps. -/
theorem dictRunOps_good_tape {w k bWord buf opsBuf ansBuf : ℕ} {ops : List DictOp} {ω : ℕ → Bool}
    (hw2 : 2 < 2 ^ w)
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord, opsBuf, ops.length, ansBuf]) (hw : WordsOk w st)
    (hk1 : 1 ≤ k) (hops_len : ops.length ≤ k) (h4096 : 4096 < 2 ^ w)
    (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hops_w : opsBuf + 4 * ops.length ≤ 2 ^ w) (hans_w : ansBuf + 2 * ops.length ≤ 2 ^ w)
    (hdisj_bo : 0 < ops.length → buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf)
    (hdisj_ba : 0 < ops.length → buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf)
    (hdisj_oa : 0 < ops.length → opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf)
    (hbig : K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hops_m : memSlice st.mem opsBuf (4 * ops.length) = encodeDictOps ops)
    (hans_z : memSlice st.mem ansBuf (2 * ops.length) = List.replicate (2 * ops.length) 0)
    (hgood : K0 ≤ k → ω ∉ DictBadEvent w k bWord ops st.pos)
    (hrun : Runs w dictProgram ω (dictRunOps (dictIdx "dictCreate") (dictIdx "dictLookup")
      (dictIdx "dictDelete") (dictIdx "dictInsert") (dictIdx "dictClear")) st o st' cost) :
    o = .returned 0 ∧ cost ≤ C_dictTotal * (k + 1) ∧
    ∃ (stStep : Fin (ops.length + 1) → State) (opCost : Fin ops.length → ℕ) (k_cr k_clr : ℕ),
      Runs w dictProgram ω
        (.seq (.call 6 (dictIdx "dictCreate") [.reg 0, .reg 1, .reg 2]) (.assign 7 (.const 0)))
        st .normal (stStep 0) k_cr ∧
      k_cr ≤ K_dictCreate * (k + 1) + 10 ∧
      Runs w dictProgram ω
        (.seq (.call 6 (dictIdx "dictClear") [.reg 0, .reg 1]) (.ret (.const 0)))
        (stStep ⟨ops.length, Nat.lt_succ_self _⟩) (.returned 0) st' k_clr ∧
      k_clr ≤ K_dictClear * (k + 1) + 10 ∧
      ∀ j : Fin ops.length,
        Runs w dictProgram ω dictRunOpsIterStmt (stStep j.castSucc) .normal (stStep j.succ) (opCost j) ∧
        opCost j ≤ C_dictOp + 80 := by
  obtain ⟨S, hScr, hSclr, hSps, hSff, hSinf⟩ := dictProgram_specs_uniform hw2
  obtain ⟨D⟩ := dictDetSpecs hw2
  have hFE := dictFindEntry_meets_uniform hw2
  have pOps : dictOps1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have pTab : dictTableMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hcr_proc : dictProgram.procs[dictIdx "dictCreate"]? = some (dictCreate (dictIdx "dictCreateBig")) :=
    pOps.get (n := "dictCreate") (b := fun idx => dictCreate (idx "dictCreateBig")) (by simp [dictOps1Mod])
  have hclr_proc : dictProgram.procs[dictIdx "dictClear"]? = some (dictClear (dictIdx "fill")) :=
    pTab.get (n := "dictClear") (b := fun idx => dictClear (idx "fill")) (by simp [dictTableMod])
  -- Peel `u := cr(buf, k, bWord); i := 0; while i < nOps { ... }; u := clr(buf, k); return 0`
  unfold dictRunOps at hrun
  obtain ⟨s1, k_cr_call, k_r1, hc_cr, r1, hck0⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vs_cr, body_cr, o_cr, sb_cr, k_cr, ha_cr, hp_cr, hbod_cr, _, rfl, hk_cr_c⟩ := runs_call_iff.mp hc_cr
  rw [hcr_proc, Option.some.injEq] at hp_cr; subst hp_cr
  have hvs_cr : vs_cr = [buf, k, bWord] := by
    simp only [evalArgs, Expr.eval, hregs, argRegs, List.getD_cons_succ, List.getD_cons_zero,
      Option.some.injEq] at ha_cr
    exact ha_cr.symm
  subst hvs_cr
  obtain ⟨s2, k_i0, k_r2, ha7, r2, hck1⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨vi0, hvi0, _, hs2, hk_i0⟩ := runs_assign_iff.mp ha7
  have hvi0_0 : vi0 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvi0; exact hvi0.symm
  subst vi0
  obtain ⟨s3, k_lp, k_r3, hloop, r3, hck2⟩ := runs_seq_of_noRet rfl r2
  obtain ⟨s4, k_clr_call, k_ret, hc_clr, hret0, hck3⟩ := runs_seq_of_noRet rfl r3
  obtain ⟨vs_clr, body_clr, o_clr, sb_clr, k_clr, ha_clr, hp_clr, hbod_clr, _, rfl, hk_clr_c⟩ := runs_call_iff.mp hc_clr
  rw [hclr_proc, Option.some.injEq] at hp_clr; subst hp_clr
  obtain ⟨vr, hvr, ho_eq, _, hk_ret⟩ := runs_ret_iff.mp hret0
  have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
  subst hvr0
  have hw_s2 : WordsOk w s2 := (Runs.wordsOk ha7 (Runs.wordsOk hc_cr hw).1).1
  have hans_z_at : ∀ j, 0 ≤ j → j < 2 * ops.length → st.mem (ansBuf + j) = 0 := fun j _ hj => by
    have h1 := memSlice_getD_eq (mem := st.mem) (a := ansBuf) (n := 2 * ops.length) hj
    rw [← h1, hans_z, List.getD_eq_getElem _ 0 (by simp; exact hj), List.getElem_replicate]
  dsimp only at hs2
  obtain ⟨ctxOpt, hkcr_le, hctx, hinv0⟩ :=
    dictRunOps_good_init S D hScr hcr_proc hregs hw hw_s2 hs2 hk1 hops_len h4096 hmem_w hbuf
      hdisj_bo hdisj_ba hbig hzero hops_m hans_z_at hgood hbod_cr
  have hlp := dictRunOps_loop_good S D hSps hSff hSinf hFE hk1 hops_len h4096 hmem_w hbuf
    hops_w hans_w hdisj_bo hdisj_ba hdisj_oa hctx ops.length 0 s2 s3 _ k_lp (by omega) hinv0 hloop
  obtain ⟨_, hklp_le, hinv_end, stStep, opCost, hst0, hst_last, hsteps⟩ := hlp
  -- Bound `k_clr ≤ K_dictClear * (k + 1)` via `Meets.apply_runs S.hClear`!
  have hvs_clr : vs_clr = [buf, k] := by
    simp only [evalArgs, Expr.eval, hinv_end.1, hinv_end.2.1, Option.some.injEq] at ha_clr; exact ha_clr.symm
  subst hvs_clr
  have hpre_clr : ((dictClearSpec w).withCost fun x _ => S.K_clr * (x.1 + 1)).pre
      (k, memSlice s3.mem buf (dictMemSize k)) [buf, k]
      (heapOfList buf (memSlice s3.mem buf (dictMemSize k))) (S.K_clr * (k + 1)) :=
    dictClearSpec_pre_of_heapOfList (memSlice_length s3.mem buf (dictMemSize k)) hmem_w
  have hw_stclr : WordsOk w (startState [buf, k] s3.mem s3.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> unfold dictMemSize at * <;> omega) hinv_end.2.2.2.2.2.2.2.1.2
  obtain ⟨⟨h_cl, c_cl, hq_cl, _, _, hcost_clr, _⟩, _⟩ :=
    Meets.apply_runs S.hClear hclr_proc rfl hpre_clr
      (show (heapOfList buf (memSlice s3.mem buf (dictMemSize k))).In (startState [buf, k] s3.mem s3.pos).mem from
        heapOfList_in_self s3.mem buf (dictMemSize k))
      (heapOfList_addrOk (by rw [memSlice_length]; exact hbuf)) hw_stclr hbod_clr
  obtain ⟨hcl1, hcl2, ccl1, ccl2, _, _, rfl, hpost_cl, hgc_cl⟩ := hq_cl
  dsimp only [Spec.withCost, dictClearSpec] at hpost_cl
  rw [Assn.iSup_apply] at hpost_cl; obtain ⟨_, hpost_cl⟩ := hpost_cl
  obtain ⟨_, hlist_cl⟩ := Assn.pure_mul_apply.mp hpost_cl
  have hccl1 : 0 ≤ ccl1 := Assn.noDebt_list _ _ hcl1 ccl1 hlist_cl
  have hccl2 : 0 ≤ ccl2 := Assn.noDebt_gc hcl2 ccl2 hgc_cl
  have hkclr_le : k_clr ≤ K_dictClear * (k + 1) := by
    have hcast : (↑(S.K_clr * (k + 1)) : ℤ) = ↑S.K_clr * (↑k + 1) := by push_cast; rfl
    rw [← hSclr]; omega
  -- Combine all step counts into `cost ≤ C_dictTotal * (k + 1)`!
  have hcost_tot : cost ≤ C_dictTotal * (k + 1) := by
    have hcr_sz : argsSize [.reg 0, .reg 1, .reg 2] = 3 := rfl
    have hclr_sz : argsSize [.reg 0, .reg 1] = 2 := rfl
    have hi0_sz : (Expr.const 0).size = 1 := rfl
    have htot_eq : cost = k_cr + k_lp + k_clr + 15 := by
      rw [hck0, hck1, hck2, hck3, hk_cr_c, hk_i0, hk_clr_c, hk_ret, hcr_sz, hclr_sz, hi0_sz]; omega
    have hmul_ops : ops.length * (C_dictOp + 84) ≤ (k + 1) * (C_dictOp + 84) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsum_le : K_dictCreate * (k + 1) + ((k + 1) * (C_dictOp + 84) + 4) + K_dictClear * (k + 1) + 15 ≤
        C_dictTotal * (k + 1) := by
      have hdist : (K_dictCreate + (C_dictOp + 84) + K_dictClear + 19) * (k + 1) =
          K_dictCreate * (k + 1) + (k + 1) * (C_dictOp + 84) + K_dictClear * (k + 1) + 19 * (k + 1) := by ring
      have hct : K_dictCreate + (C_dictOp + 84) + K_dictClear + 19 ≤ C_dictTotal := by
        unfold C_dictTotal; omega
      have hmul := Nat.mul_le_mul_right (k + 1) hct
      omega
    omega
  have hrun_cr : Runs w dictProgram ω
      (.seq (.call 6 (dictIdx "dictCreate") [.reg 0, .reg 1, .reg 2]) (.assign 7 (.const 0)))
      st .normal (stStep 0) (k_cr_call + k_i0 + 1) :=
    hst0.symm ▸ runs_seq_iff.mpr (Or.inr ⟨_, k_cr_call, k_i0, hc_cr, ha7, rfl⟩)
  have hrun_clr : Runs w dictProgram ω
      (.seq (.call 6 (dictIdx "dictClear") [.reg 0, .reg 1]) (.ret (.const 0)))
      (stStep ⟨ops.length, Nat.lt_succ_self _⟩) (.returned 0) st' (k_clr_call + k_ret + 1) :=
    hst_last.symm ▸ runs_seq_iff.mpr (Or.inr ⟨_, k_clr_call, k_ret, hc_clr, ho_eq ▸ hret0, rfl⟩)
  have hk_cr_bd : k_cr_call + k_i0 + 1 ≤ K_dictCreate * (k + 1) + 10 := by
    have hcr_sz : argsSize [.reg 0, .reg 1, .reg 2] = 3 := rfl
    have hi0_sz : (Expr.const 0).size = 1 := rfl
    rw [hk_cr_c, hk_i0, hcr_sz, hi0_sz]; omega
  have hk_clr_bd : k_clr_call + k_ret + 1 ≤ K_dictClear * (k + 1) + 10 := by
    have hclr_sz : argsSize [.reg 0, .reg 1] = 2 := rfl
    have hret_sz : (Expr.const 0).size = 1 := rfl
    rw [hk_clr_c, hk_ret, hclr_sz, hret_sz]; omega
  exact ⟨ho_eq, hcost_tot, stStep, opCost, k_cr_call + k_i0 + 1, k_clr_call + k_ret + 1,
    hrun_cr, hk_cr_bd, hrun_clr, hk_clr_bd, hsteps⟩

/-! ### 5. `dictRunOps_meetsP`, `Vizing.proposition_5_6`, and non-vacuity examples -/

/-- Helper: extract the `buf, opsBuf, ansBuf` heap-disjointness and memory slices from
`(dictRunOpsSpec w).pre`. -/
private theorem dictRunOpsSpec_pre_extract {w k bWord : ℕ} {ops : List DictOp} {args : List ℕ}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hpre : (dictRunOpsSpec w).pre (k, bWord, ops) args h c)
    (hin : h.In mem) (hok : h.AddrOk w) :
    ∃ buf opsBuf ansBuf,
      args = [buf, k, bWord, opsBuf, ops.length, ansBuf] ∧
      c = 0 ∧
      1 ≤ k ∧ ops.length ≤ k ∧ 4096 < 2 ^ w ∧ dictMemSize k < 2 ^ w ∧
      (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w) ∧
      DictOpsValid w ops ∧
      buf + dictMemSize k ≤ 2 ^ w ∧
      (0 < ops.length → opsBuf + 4 * ops.length ≤ 2 ^ w) ∧
      (0 < ops.length → ansBuf + 2 * ops.length ≤ 2 ^ w) ∧
      (0 < ops.length → buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf) ∧
      (0 < ops.length → buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf) ∧
      (0 < ops.length → opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf) ∧
      memSlice mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0 ∧
      memSlice mem opsBuf (4 * ops.length) = encodeDictOps ops ∧
      memSlice mem ansBuf (2 * ops.length) = List.replicate (2 * ops.length) 0 := by
  dsimp only [dictRunOpsSpec] at hpre
  rw [Assn.iSup_apply] at hpre; obtain ⟨buf, hpre⟩ := hpre
  rw [Assn.iSup_apply] at hpre; obtain ⟨opsBuf, hpre⟩ := hpre
  rw [Assn.iSup_apply] at hpre; obtain ⟨ansBuf, hpre⟩ := hpre
  obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, h12P, h3P⟩ := hpre
  obtain ⟨h1, h2, c1, c2, hd1_2, rfl, rfl, h1P, h2P⟩ := h12P
  obtain ⟨⟨hargs, hk1, hops_len, h4096, hmem_w, hbig, hvalid⟩, hbufP⟩ := Assn.pure_mul_apply.mp h1P
  have hin12 : (h1.union h2).In mem := hin.of_union_left
  have hin1 : h1.In mem := hin12.of_union_left
  have hin2 : h2.In mem := ((Heap.in_union hd1_2).mp hin12).2
  have hin3 : h3.In mem := ((Heap.in_union hd12_3).mp hin).2
  have hok12 : (h1.union h2).AddrOk w := (Heap.addrOk_union.mp hok).1
  have hok1 : h1.AddrOk w := (Heap.addrOk_union.mp hok12).1
  have hok2 : h2.AddrOk w := (Heap.addrOk_union.mp hok12).2
  have hok3 : h3.AddrOk w := (Heap.addrOk_union.mp hok).2
  have hd13 : h1.Disjoint h3 := (Heap.disjoint_union_left.mp hd12_3).1
  have hd23 : h2.Disjoint h3 := (Heap.disjoint_union_left.mp hd12_3).2
  have hc1 : c1 = 0 := by
    have hge := Assn.noDebt_list buf (List.replicate (dictMemSize k) 0) h1 c1 hbufP
    -- Actually `Assn.list` forces `c = 0` directly!
    have h0 : ∀ a (xs : List ℕ) h' c', Assn.list a xs h' c' → c' = 0 := by
      intro a xs; induction xs generalizing a with
      | nil => intro h' c' hp; exact hp.2
      | cons x rest ih =>
        intro h' c' hp
        rw [Assn.list_cons] at hp
        obtain ⟨ha, hb, ca, cb, _, _, rfl, ⟨_, hca⟩, hrest⟩ := hp
        rw [hca, ih _ _ _ hrest]; ring
    exact h0 _ _ _ _ hbufP
  have hc2 : c2 = 0 := by
    have h0 : ∀ a (xs : List ℕ) h' c', Assn.list a xs h' c' → c' = 0 := by
      intro a xs; induction xs generalizing a with
      | nil => intro h' c' hp; exact hp.2
      | cons x rest ih =>
        intro h' c' hp; rw [Assn.list_cons] at hp
        obtain ⟨_, _, _, _, _, _, rfl, ⟨_, hca⟩, hrest⟩ := hp; rw [hca, ih _ _ _ hrest]; ring
    exact h0 _ _ _ _ h2P
  have hc3 : c3 = 0 := by
    have h0 : ∀ a (xs : List ℕ) h' c', Assn.list a xs h' c' → c' = 0 := by
      intro a xs; induction xs generalizing a with
      | nil => intro h' c' hp; exact hp.2
      | cons x rest ih =>
        intro h' c' hp; rw [Assn.list_cons] at hp
        obtain ⟨_, _, _, _, _, _, rfl, ⟨_, hca⟩, hrest⟩ := hp; rw [hca, ih _ _ _ hrest]; ring
    exact h0 _ _ _ _ h3P
  have hlist_dom : ∀ a (xs : List ℕ) h' c', Assn.list a xs h' c' →
      (∀ x, a ≤ x → x < a + xs.length → ∃ v, h' x = some v) ∧
      (xs ≠ [] → h'.AddrOk w → a + xs.length ≤ 2 ^ w) := by
    intro a xs h' c' hp
    have hdom : ∀ x, a ≤ x → x < a + xs.length → ∃ v, h' x = some v := fun x hx1 hx2 => by
      have hi : x - a < xs.length := by omega
      have hle := Assn.list_le_pointsTo hi h' c' hp
      obtain ⟨ha, hb, _, _, _, rfl, _, ⟨rfl, _⟩, _⟩ := hle
      exact ⟨xs[x - a], Heap.union_apply_of_some (by simp [Heap.single, show a + (x - a) = x by omega])⟩
    refine ⟨hdom, fun hne hok' => ?_⟩
    have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
    obtain ⟨v, hv⟩ := hdom (a + xs.length - 1) (by omega) (by omega)
    have hlt := hok' (a + xs.length - 1) v hv
    omega
  have hbuf_dom := hlist_dom buf _ h1 c1 hbufP
  have hops_dom := hlist_dom opsBuf _ h2 c2 h2P
  have hans_dom := hlist_dom ansBuf _ h3 c3 h3P
  have hbuf_w : buf + dictMemSize k ≤ 2 ^ w := by
    have hne : List.replicate (dictMemSize k) 0 ≠ [] :=
      List.ne_nil_of_length_pos (by simp [dictMemSize])
    simpa using hbuf_dom.2 hne hok1
  have hdisj_range : ∀ a1 n1 a2 n2 (hA hB : Heap),
      0 < n1 → 0 < n2 →
      hA.Disjoint hB →
      (∀ x, a1 ≤ x → x < a1 + n1 → ∃ v, hA x = some v) →
      (∀ x, a2 ≤ x → x < a2 + n2 → ∃ v, hB x = some v) →
      a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1 := by
    intro a1 n1 a2 n2 hA hB hn1 hn2 hd hA_d hB_d
    by_contra hnot
    push Not at hnot
    obtain ⟨h1', h2'⟩ := hnot
    rcases le_total a1 a2 with hle | hle
    · obtain ⟨v1, hv1⟩ := hA_d a2 hle h1'
      obtain ⟨v2, hv2⟩ := hB_d a2 le_rfl (by omega)
      rcases hd a2 with h | h <;> simp_all
    · obtain ⟨v1, hv1⟩ := hA_d a1 le_rfl (by omega)
      obtain ⟨v2, hv2⟩ := hB_d a1 hle h2'
      rcases hd a1 with h | h <;> simp_all
  have hbo : 0 < ops.length → buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf := fun hpos =>
    hdisj_range buf (dictMemSize k) opsBuf (4 * ops.length) h1 h2 (by unfold dictMemSize; omega) (by omega) hd1_2
      (by simpa using hbuf_dom.1) (by rw [← encodeDictOps_length]; exact hops_dom.1)
  have hba : 0 < ops.length → buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf := fun hpos =>
    hdisj_range buf (dictMemSize k) ansBuf (2 * ops.length) h1 h3 (by unfold dictMemSize; omega) (by omega) hd13
      (by simpa using hbuf_dom.1) (by simpa using hans_dom.1)
  have hoa : 0 < ops.length → opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf := fun hpos =>
    hdisj_range opsBuf (4 * ops.length) ansBuf (2 * ops.length) h2 h3 (by omega) (by omega) hd23
      (by rw [← encodeDictOps_length]; exact hops_dom.1) (by simpa using hans_dom.1)
  have hops_w : 0 < ops.length → opsBuf + 4 * ops.length ≤ 2 ^ w := fun hpos => by
    have hne : encodeDictOps ops ≠ [] := List.ne_nil_of_length_pos (by rw [encodeDictOps_length]; omega)
    have := hops_dom.2 hne hok2; rwa [encodeDictOps_length] at this
  have hans_w : 0 < ops.length → ansBuf + 2 * ops.length ≤ 2 ^ w := fun hpos => by
    have hne : List.replicate (2 * ops.length) 0 ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    simpa using hans_dom.2 hne hok3
  refine ⟨buf, opsBuf, ansBuf, hargs, by omega, hk1, hops_len, h4096, hmem_w, hbig, hvalid,
    hbuf_w, hops_w, hans_w, hbo, hba, hoa,
    by simpa using memSlice_of_assn_list_in hbufP hin1,
    by simpa [encodeDictOps_length] using memSlice_of_assn_list_in h2P hin2,
    by simpa using memSlice_of_assn_list_in h3P hin3⟩

private theorem dictRunOpsSpec_post_zero_credits {w k bWord : ℕ} {ops : List DictOp} {args : List ℕ}
    {v : ℕ} {h : Heap} {c : ℤ}
    (hp : ((dictRunOpsSpec w).post (k, bWord, ops) args v * Assn.gc) h c) :
    ((dictRunOpsSpec w).post (k, bWord, ops) args v * Assn.gc) h 0 := by
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, _⟩ := hp
  have hc1 : c1 = 0 := by
    dsimp only [dictRunOpsSpec] at hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨buf, hpost⟩ := hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨opsBuf, hpost⟩ := hpost
    rw [Assn.iSup_apply] at hpost; obtain ⟨ansBuf, hpost⟩ := hpost
    obtain ⟨ha, hb, ca, cb, _, _, rfl, haP, hbP⟩ := hpost
    obtain ⟨hc_, hd_, cc, cd, _, _, rfl, hcP, hdP⟩ := haP
    obtain ⟨_, hlist1⟩ := Assn.pure_mul_apply.mp hcP
    have h0 : ∀ a (xs : List ℕ) h' c', Assn.list a xs h' c' → c' = 0 := by
      intro a xs; induction xs generalizing a with
      | nil => intro h' c' hp'; exact hp'.2
      | cons x rest ih =>
        intro h' c' hp'; rw [Assn.list_cons] at hp'
        obtain ⟨_, _, _, _, _, _, rfl, ⟨_, hca⟩, hrest⟩ := hp'; rw [hca, ih _ _ _ hrest]; ring
    rw [h0 _ _ _ _ hlist1, h0 _ _ _ _ hdP, h0 _ _ _ _ hbP]; ring
  exact ⟨h1, h2, 0, 0, hd, rfl, (add_zero 0).symm, hc1 ▸ hpost, le_rfl⟩

/-- **`MeetsP` specification of `dictRunOps`**: for every word size `w` with `2 < 2 ^ w`,
`dictRunOps` meets `dictRunOpsSpec w` in uniform `w`-independent `O(k)` time `C_dictTotal * (k + 1)`
with failure probability at most `C_dictFail / k ^ 7`. -/
theorem dictRunOps_meetsP {w : ℕ} (hw : 2 < 2 ^ w) :
    MeetsP w dictProgram (dictIdx "dictRunOps")
      ((dictRunOpsSpec w).withCost fun x _ => C_dictTotal * (x.1 + 1))
      (fun x _ => (C_dictFail : ENNReal) / (x.1 : ENNReal) ^ 7) := by
  have pDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hp : dictProgram.procs[dictIdx "dictRunOps"]? =
      some (dictRunOps (dictIdx "dictCreate") (dictIdx "dictLookup")
        (dictIdx "dictDelete") (dictIdx "dictInsert") (dictIdx "dictClear")) :=
    pDrv.get (n := "dictRunOps") (b := fun idx => dictRunOps (idx "dictCreate") (idx "dictLookup")
      (idx "dictDelete") (idx "dictInsert") (idx "dictClear")) (by simp [dictDriverMod])
  obtain ⟨S, _⟩ := dictProgram_specs_uniform hw
  have hDet := dictRunOps_meets S
  refine ⟨_, hp, fun ⟨k, bWord, ops⟩ args st h hf c hpre hd hin hok hw_st => ?_⟩
  obtain ⟨hregs, hpre_c⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre0, hcred⟩ := hpre_c
  obtain ⟨rfl, rfl⟩ := hcred
  rw [Heap.union_empty] at hd hin hok
  obtain ⟨buf, opsBuf, ansBuf, hargs, hc1_0, hk1, hops_len, h4096, hmem_w, hbig, hvalid,
    hbuf_w, hops_w, hans_w, hbo, hba, hoa, hzero, hops_m, hans_z⟩ :=
    dictRunOpsSpec_pre_extract hpre0 hin.of_union_left hok
  subst hc1_0
  set Bad : Set (ℕ → Bool) := if K0 ≤ k then DictBadEvent w k bWord ops st.pos else ∅
  have hsub : {ω | ¬ EndsOk w dictProgram ω
      (dictRunOps (dictIdx "dictCreate") (dictIdx "dictLookup") (dictIdx "dictDelete")
        (dictIdx "dictInsert") (dictIdx "dictClear"))
      (fun o _ => (dictRunOpsSpec w).post (k, bWord, ops) args o.value) st hf
      (0 + (C_dictTotal * (k + 1) : ℤ))} ⊆ Bad := by
    intro ω hnot_ok
    by_contra hnot_bad
    apply hnot_ok
    -- Obtain the unconditional run from `dictRunOps_meets S`!
    set Cbig : ℕ := (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (k + 1) ^ 2
    have hpre_big : (⌜st.regs = argRegs args⌝ *
        ((dictRunOpsSpec w).withCost fun x _ =>
          (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (x.1 + 1) ^ 2).pre
        (k, bWord, ops) args) h1 (Cbig : ℤ) :=
      Assn.pure_mul_apply.mpr ⟨hregs, h1, Heap.empty, 0, Cbig,
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm,
        hpre0, ⟨rfl, rfl⟩⟩
    obtain ⟨o, st', cost, h', c', hrun, hq, hd', hin', hok', _⟩ :=
      hDet.tri hp (k, bWord, ops) args st ω h1 hf (Cbig : ℤ) hpre_big hd hin hok hw_st
    have hgood : K0 ≤ k → ω ∉ DictBadEvent w k bWord ops st.pos := fun hk => by
      simpa [Bad, hk] using hnot_bad
    have hops_w' : opsBuf + 4 * ops.length ≤ 2 ^ w := by
      by_cases h0 : ops.length = 0
      · rw [h0]; have := hw_st.1 3; rw [hregs, hargs] at this; simp [argRegs] at this; omega
      · exact hops_w (by omega)
    have hans_w' : ansBuf + 2 * ops.length ≤ 2 ^ w := by
      by_cases h0 : ops.length = 0
      · rw [h0]; have := hw_st.1 5; rw [hregs, hargs] at this; simp [argRegs] at this; omega
      · exact hans_w (by omega)
    have hfast := dictRunOps_good_tape hw (hregs.trans (by rw [hargs])) hw_st hk1 hops_len
      h4096 hmem_w hbuf_w hops_w' hans_w' hbo hba hoa hbig hzero hops_m hans_z hgood hrun
    have hcast : (↑(C_dictTotal * (k + 1)) : ℤ) = ↑C_dictTotal * (↑k + 1) := by push_cast; rfl
    exact ⟨o, st', cost, h', 0, hrun, dictRunOpsSpec_post_zero_credits hq, hd', hin', hok', by omega⟩
  refine le_trans (measure_mono hsub) ?_
  by_cases hk : K0 ≤ k
  · simp only [Bad, hk, ↓reduceIte]
    obtain ⟨hbw1, h2bw, hw3bw, hbkbw, _⟩ := hbig hk
    exact coins_dictBadEvent_le hk hbw1 (by omega) h2bw hw3bw hbkbw hvalid hops_len
  · simp only [Bad, hk, ↓reduceIte, measure_empty]
    exact bot_le

end Vizing.Dict

namespace Vizing

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory Vizing.Dict

/-- **Proposition 5.6** (Assadi et al., arXiv:2410.05240v3, Section 5.2, `prelim.tex`, citing
[DietzfelbingerH90]).

There exists a non-recursive WordRAM dynamic dictionary (`dictProgram`, with procedures
`dictCreate`, `dictLookup`, `dictDelete`, `dictInsert`, `dictEnum`, `dictClear`, and batch driver
`dictRunOps`) with fixed `w`-independent constants `C_dictOp`, `C_dictTotal`, `C_dictFail` such
that for every capacity parameter `k ≥ 1`, word size `w` with `2 < 2 ^ w`, and every fixed
sequence `ops` of at most `k` operations (independent of the dictionary's random bits):
1. **Non-recursion & `O(k)` space**: `dictProgram.IsNonRecursive`, using `dictMemSize k = 700 * (k + 1)`
   cells (all-zero on entry and cleared back to all-zero on exit).
2. **Unconditional exactness**: for EVERY random tape `ω : ℕ → Bool`, `dictRunOps` halts with the
   exact mathematical answers `evalAllOps DictState.empty ops` and returns the buffer all-zero.
3. **`MeetsP` in uniform `O(k)` total time with failure probability `≤ C_dictFail / k ^ 7`**:
   `dictRunOps_meetsP` holds with cost `C_dictTotal * (k + 1)` and error bound `C_dictFail / k ^ 7`.
4. **`O(1)` worst-case time per operation with probability `≥ 1 - C_dictFail / k ^ 7`**: for any
   valid starting state of `dictRunOps`, there is an event `Bad` with
   `coins Bad ≤ C_dictFail / k ^ 7` such that for every `ω ∉ Bad`, the run completes in
   `≤ C_dictTotal * (k + 1)` total steps AND its linked iteration trace `stStep` (starting from
   `st` via `dictCreate; i := 0` in `≤ K_dictCreate * (k + 1) + 10` steps and ending at `st'` via
   `dictClear; return 0` in `≤ K_dictClear * (k + 1) + 10` steps) executes every single operation
   `j < ops.length` in `≤ C_dictOp + 80` steps.
5. **Uniform per-procedure specifications**: `dictCreate`, `dictClear`, `dictLookup`, `dictDelete`,
   `dictInsert`, and `dictEnum` all satisfy their `Meets` specifications with `w`-independent
   constants (`K_dictCreate`, `K_dictClear`, `K_dictPoolScan`, `K_dictFindFast`,
   `K_dictInsertNewFast`), ready for the restart scheme (`Restart.lean`: `restart_theorem_1_1`,
   `restart_corollary_C_1`). -/
theorem proposition_5_6 :
    dictProgram.IsNonRecursive ∧
    (∀ k, dictMemSize k = 700 * (k + 1)) ∧
    (∀ {w : ℕ}, 2 < 2 ^ w →
      -- (1) Unconditional always-correct `Meets` for `dictRunOps` (uniform `w`-independent constant)
      Meets w dictProgram (dictIdx "dictRunOps")
        ((dictRunOpsSpec w).withCost fun x _ =>
          (K_dictCreate + K_dictClear + K_dictPoolScan + K_dictFindFast + K_dictInsertNewFast + 400) *
            (x.1 + 1) ^ 2) ∧
      -- (2) High-probability `O(k)` `MeetsP` with uniform `w`-independent constants
      MeetsP w dictProgram (dictIdx "dictRunOps")
        ((dictRunOpsSpec w).withCost fun x _ => C_dictTotal * (x.1 + 1))
        (fun x _ => (C_dictFail : ENNReal) / (x.1 : ENNReal) ^ 7) ∧
      -- (3) Explicit per-operation `O(1)` worst-case time bound with probability `≥ 1 - C_dictFail / k^7`,
      --     linked at both endpoints to the `dictRunOps` run `st ⇝ st'`
      (∀ (k bWord buf opsBuf ansBuf : ℕ) (ops : List DictOp) (st : State),
        st.regs = argRegs [buf, k, bWord, opsBuf, ops.length, ansBuf] → WordsOk w st →
        1 ≤ k → ops.length ≤ k → 4096 < 2 ^ w → dictMemSize k < 2 ^ w →
        buf + dictMemSize k ≤ 2 ^ w → opsBuf + 4 * ops.length ≤ 2 ^ w →
        ansBuf + 2 * ops.length ≤ 2 ^ w →
        (buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf) →
        (buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf) →
        (opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf) →
        (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w) →
        DictOpsValid w ops →
        memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0 →
        memSlice st.mem opsBuf (4 * ops.length) = encodeDictOps ops →
        memSlice st.mem ansBuf (2 * ops.length) = List.replicate (2 * ops.length) 0 →
        ∃ Bad : Set (ℕ → Bool),
          coins Bad ≤ (C_dictFail : ENNReal) / (k : ENNReal) ^ 7 ∧
          ∀ ω ∉ Bad, ∃ st' cost,
            Runs w dictProgram ω (dictRunOps (dictIdx "dictCreate") (dictIdx "dictLookup")
              (dictIdx "dictDelete") (dictIdx "dictInsert") (dictIdx "dictClear"))
              st (.returned 0) st' cost ∧
            cost ≤ C_dictTotal * (k + 1) ∧
            memSlice st'.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0 ∧
            memSlice st'.mem ansBuf (2 * ops.length) =
              encodeDictAnss (evalAllOps DictState.empty ops).2 ∧
            ∃ (stStep : Fin (ops.length + 1) → State) (opCost : Fin ops.length → ℕ)
                (k_cr k_clr : ℕ),
              Runs w dictProgram ω
                (.seq (.call 6 (dictIdx "dictCreate") [.reg 0, .reg 1, .reg 2]) (.assign 7 (.const 0)))
                st .normal (stStep 0) k_cr ∧
              k_cr ≤ K_dictCreate * (k + 1) + 10 ∧
              Runs w dictProgram ω
                (.seq (.call 6 (dictIdx "dictClear") [.reg 0, .reg 1]) (.ret (.const 0)))
                (stStep ⟨ops.length, Nat.lt_succ_self _⟩) (.returned 0) st' k_clr ∧
              k_clr ≤ K_dictClear * (k + 1) + 10 ∧
              ∀ j : Fin ops.length,
                Runs w dictProgram ω dictRunOpsIterStmt
                  (stStep j.castSucc) .normal (stStep j.succ) (opCost j) ∧
                opCost j ≤ C_dictOp + 80) ∧
      -- (4) Uniform `w`-independent per-procedure specifications
      (∃ S : DictProgramSpecs w,
        S.K_cr = K_dictCreate ∧ S.K_clr = K_dictClear ∧ S.K_ps = K_dictPoolScan ∧
        S.K_ff = K_dictFindFast ∧ S.K_inf = K_dictInsertNewFast)) := by
  refine ⟨dictProgram_isNonRecursive, fun _ => rfl, fun {w} hw => ?_⟩
  obtain ⟨S, hScr, hSclr, hSps, hSff, hSinf⟩ := dictProgram_specs_uniform hw
  have hDet : Meets w dictProgram (dictIdx "dictRunOps")
      ((dictRunOpsSpec w).withCost fun x _ =>
        (K_dictCreate + K_dictClear + K_dictPoolScan + K_dictFindFast + K_dictInsertNewFast + 400) *
          (x.1 + 1) ^ 2) := by
    rw [← hScr, ← hSclr, ← hSps, ← hSff, ← hSinf]
    exact dictRunOps_meets S
  refine ⟨hDet, dictRunOps_meetsP hw, ?_, ⟨S, hScr, hSclr, hSps, hSff, hSinf⟩⟩
  intro k bWord buf opsBuf ansBuf ops st hregs hw_st hk1 hops_len h4096 hmem_w
    hbuf_w hops_w hans_w hbo hba hoa hbig hvalid hzero hops_m hans_z
  set Bad : Set (ℕ → Bool) := if K0 ≤ k then DictBadEvent w k bWord ops st.pos else ∅
  have hBad_prob : coins Bad ≤ (C_dictFail : ENNReal) / (k : ENNReal) ^ 7 := by
    by_cases hk : K0 ≤ k
    · simp only [Bad, hk, ↓reduceIte]
      obtain ⟨hbw1, h2bw, hw3bw, hbkbw, _⟩ := hbig hk
      exact coins_dictBadEvent_le hk hbw1 (by omega) h2bw hw3bw hbkbw hvalid hops_len
    · simp only [Bad, hk, ↓reduceIte, measure_empty]; exact bot_le
  refine ⟨Bad, hBad_prob, fun ω hnot_bad => ?_⟩
  have pDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hp : dictProgram.procs[dictIdx "dictRunOps"]? =
      some (dictRunOps (dictIdx "dictCreate") (dictIdx "dictLookup")
        (dictIdx "dictDelete") (dictIdx "dictInsert") (dictIdx "dictClear")) :=
    pDrv.get (n := "dictRunOps") (b := fun idx => dictRunOps (idx "dictCreate") (idx "dictLookup")
      (idx "dictDelete") (idx "dictInsert") (idx "dictClear")) (by simp [dictDriverMod])
  -- Construct owned heap for `buf`, `opsBuf`, `ansBuf` and apply `dictRunOps_meets S` for exact postcondition!
  set h1 := heapOfList buf (List.replicate (dictMemSize k) 0)
  set h2 := heapOfList opsBuf (encodeDictOps ops)
  set h3 := heapOfList ansBuf (List.replicate (2 * ops.length) 0)
  have hd12 : h1.Disjoint h2 := heapOfList_disjoint (by simpa [encodeDictOps_length] using hbo)
  have hd13 : h1.Disjoint h3 := heapOfList_disjoint (by simpa using hba)
  have hd23 : h2.Disjoint h3 := heapOfList_disjoint (by simpa [encodeDictOps_length] using hoa)
  have hd12_3 : (h1.union h2).Disjoint h3 := Heap.disjoint_union_left.mpr ⟨hd13, hd23⟩
  set h0 := (h1.union h2).union h3
  set Cbig : ℕ := (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (k + 1) ^ 2
  have hpre0 : (dictRunOpsSpec w).pre (k, bWord, ops) [buf, k, bWord, opsBuf, ops.length, ansBuf] h0 0 := by
    dsimp only [dictRunOpsSpec]
    rw [Assn.iSup_apply]; refine ⟨buf, ?_⟩
    rw [Assn.iSup_apply]; refine ⟨opsBuf, ?_⟩
    rw [Assn.iSup_apply]; refine ⟨ansBuf, ?_⟩
    refine ⟨h1.union h2, h3, 0, 0, hd12_3, rfl, (add_zero 0).symm, ?_, assn_list_heapOfList _ _⟩
    refine ⟨h1, h2, 0, 0, hd12, rfl, (add_zero 0).symm,
      Assn.pure_mul_apply.mpr ⟨⟨rfl, hk1, hops_len, h4096, hmem_w, hbig, hvalid⟩, assn_list_heapOfList _ _⟩,
      assn_list_heapOfList _ _⟩
  have hpre_big : (⌜st.regs = argRegs [buf, k, bWord, opsBuf, ops.length, ansBuf]⌝ *
      ((dictRunOpsSpec w).withCost fun x _ =>
        (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (x.1 + 1) ^ 2).pre
      (k, bWord, ops) [buf, k, bWord, opsBuf, ops.length, ansBuf]) h0 (Cbig : ℤ) :=
    Assn.pure_mul_apply.mpr ⟨hregs, h0, Heap.empty, 0, Cbig,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, (zero_add _).symm,
      hpre0, ⟨rfl, rfl⟩⟩
  have hin0 : h0.In st.mem :=
    (Heap.in_union hd12_3).mpr ⟨(Heap.in_union hd12).mpr
      ⟨heapOfList_in_of_memSlice (by simpa using hzero),
       heapOfList_in_of_memSlice (by simpa [encodeDictOps_length] using hops_m)⟩,
      heapOfList_in_of_memSlice (by simpa using hans_z)⟩
  have hok0 : h0.AddrOk w :=
    Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr
      ⟨heapOfList_addrOk (by simpa using hbuf_w),
       heapOfList_addrOk (by simpa [encodeDictOps_length] using hops_w)⟩,
      heapOfList_addrOk (by simpa using hans_w)⟩
  obtain ⟨o, st', cost, h', _, hrun, hq, _, hin', _, _⟩ :=
    (dictRunOps_meets S).tri hp (k, bWord, ops) [buf, k, bWord, opsBuf, ops.length, ansBuf]
      st ω h0 Heap.empty (Cbig : ℤ) hpre_big (Heap.disjoint_empty_right _)
      (by rwa [Heap.union_empty]) hok0 hw_st
  have hgood : K0 ≤ k → ω ∉ DictBadEvent w k bWord ops st.pos := fun hk => by
    simpa [Bad, hk] using hnot_bad
  have hfast := dictRunOps_good_tape hw hregs hw_st hk1 hops_len h4096 hmem_w hbuf_w hops_w hans_w
    (fun _ => hbo) (fun _ => hba) (fun _ => hoa) hbig hzero hops_m hans_z hgood hrun
  obtain ⟨ho_eq, hcost_le, stStep, opCost, k_cr, k_clr, hrun_cr, hk_cr_bd, hrun_clr, hk_clr_bd, hsteps⟩ := hfast
  subst ho_eq
  -- Extract `buf` all-zero and `ansBuf = encodeDictAnss (evalAllOps DictState.empty ops).2` from `hq`!
  rw [Heap.union_empty] at hin'
  obtain ⟨hp1, _, _, _, _, rfl, _, hpost, _⟩ := hq
  dsimp only [Spec.withCost, dictRunOpsSpec] at hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨buf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨opsBuf', hpost⟩ := hpost
  rw [Assn.iSup_apply] at hpost; obtain ⟨ansBuf', hpost⟩ := hpost
  obtain ⟨hp12, hp3, _, _, hdp12_3, rfl, _, hp12P, hp3P⟩ := hpost
  obtain ⟨hp_b, _, _, _, _, rfl, _, hpbP, _⟩ := hp12P
  obtain ⟨⟨hargs', _⟩, hbufP⟩ := Assn.pure_mul_apply.mp hpbP
  have hbuf' : buf' = buf := (List.cons.inj hargs').1.symm
  have hans' : ansBuf' = ansBuf :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hargs').2).2).2).2).2).1.symm
  subst buf'; subst ansBuf'
  have hbuf_out : memSlice st'.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0 := by
    simpa using memSlice_of_assn_list_in hbufP hin'.of_union_left.of_union_left.of_union_left
  have hans_out : memSlice st'.mem ansBuf (2 * ops.length) =
      encodeDictAnss (evalAllOps DictState.empty ops).2 := by
    have h1 := memSlice_of_assn_list_in hp3P ((Heap.in_union hdp12_3).mp hin'.of_union_left).2
    rwa [encodeDictAnss_length, evalAllOps_length] at h1
  exact ⟨st', cost, hrun, hcost_le, hbuf_out, hans_out, stStep, opCost, k_cr, k_clr,
    hrun_cr, hk_cr_bd, hrun_clr, hk_clr_bd, hsteps⟩

/-! ### 6. Non-vacuity examples (small-`k` and large-`k` regimes) -/

/-- Non-vacuity check (small `k < K0` regime): all preconditions of `Vizing.proposition_5_6`
hold simultaneously for `w = 16`, `k = 2`, `bWord = 6`, `ops = [.insert 1 2 3, .lookup 1 2]`. -/
example :
    ∃ (w k bWord buf opsBuf ansBuf : ℕ) (ops : List DictOp) (st : State),
      2 < 2 ^ w ∧
      st.regs = argRegs [buf, k, bWord, opsBuf, ops.length, ansBuf] ∧ WordsOk w st ∧
      1 ≤ k ∧ ops.length ≤ k ∧ 4096 < 2 ^ w ∧ dictMemSize k < 2 ^ w ∧
      buf + dictMemSize k ≤ 2 ^ w ∧ opsBuf + 4 * ops.length ≤ 2 ^ w ∧
      ansBuf + 2 * ops.length ≤ 2 ^ w ∧
      (buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf) ∧
      (buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf) ∧
      (opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf) ∧
      (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w) ∧
      DictOpsValid w ops ∧
      memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0 ∧
      memSlice st.mem opsBuf (4 * ops.length) = encodeDictOps ops ∧
      memSlice st.mem ansBuf (2 * ops.length) = List.replicate (2 * ops.length) 0 := by
  let ops : List DictOp := [.insert 1 2 3, .lookup 1 2]
  let mem : ℕ → ℕ := fun a =>
    if 3000 ≤ a ∧ a < 3008 then (encodeDictOps ops).getD (a - 3000) 0 else 0
  refine ⟨16, 2, 6, 0, 3000, 3100, ops,
    { mem := mem, regs := argRegs [0, 2, 6, 3000, 2, 3100], pos := 0 },
    by norm_num, rfl, ?_, by norm_num, by simp [ops], by norm_num,
    by unfold dictMemSize; norm_num, by unfold dictMemSize; norm_num,
    by simp [ops], by simp [ops], Or.inl (by unfold dictMemSize; norm_num),
    Or.inl (by unfold dictMemSize; norm_num), Or.inl (by simp [ops]),
    fun hk => by unfold K0 at hk; omega, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun r => ?_, fun a => ?_⟩
    · rcases r with _ | _ | _ | _ | _ | _ | r <;> simp [argRegs]
    · dsimp only [mem]; split_ifs with h
      · have hlt : a - 3000 < 8 := by omega
        have hlen : (encodeDictOps ops).length = 8 := by decide
        have hmem : (encodeDictOps ops).getD (a - 3000) 0 ∈ encodeDictOps ops := by
          rw [List.getD_eq_getElem _ 0 (by omega)]; exact List.getElem_mem _
        have hall : ∀ x ∈ encodeDictOps ops, x < 2 ^ 16 := by decide
        exact hall _ hmem
      · norm_num
  · intro x hx
    have hall : ∀ y ∈ encodeDictOps ops, y < 2 ^ 16 := by decide
    exact hall x hx
  · refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
    have hi : i < dictMemSize 2 := by simp [memSlice] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, List.getElem_replicate, zero_add, mem]
    unfold dictMemSize at hi; simp only [show ¬(3000 ≤ i ∧ i < 3008) by omega, ↓reduceIte]
  · refine List.ext_getElem (by simp [memSlice, encodeDictOps_length, ops]) fun i hi1 _ => ?_
    have hi : i < 8 := by simp [memSlice, ops] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, mem]
    simp only [show 3000 ≤ 3000 + i by omega, show 3000 + i < 3008 by omega, and_self, ↓reduceIte,
        show 3000 + i - 3000 = i by omega]
    rw [List.getD_eq_getElem _ 0 (by rw [encodeDictOps_length]; simp [ops]; exact hi)]
  · refine List.ext_getElem (by simp [memSlice, ops]) fun i hi1 _ => ?_
    have hi : i < 4 := by simp [memSlice, ops] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, List.getElem_replicate, mem]
    simp only [show ¬(3000 ≤ 3100 + i ∧ 3100 + i < 3008) by omega, ↓reduceIte]

/-- Non-vacuity check (large `k ≥ K0` two-level hashing regime): all preconditions of
`Vizing.proposition_5_6` hold simultaneously for `w = 24`, `k = K0 = 4096`, `bWord = 8`,
`ops = [.insert 1 2 3, .lookup 1 2, .delete 1 2]`. -/
example :
    ∃ (w k bWord buf opsBuf ansBuf : ℕ) (ops : List DictOp) (st : State),
      2 < 2 ^ w ∧
      st.regs = argRegs [buf, k, bWord, opsBuf, ops.length, ansBuf] ∧ WordsOk w st ∧
      K0 ≤ k ∧ 1 ≤ k ∧ ops.length ≤ k ∧ 4096 < 2 ^ w ∧ dictMemSize k < 2 ^ w ∧
      buf + dictMemSize k ≤ 2 ^ w ∧ opsBuf + 4 * ops.length ≤ 2 ^ w ∧
      ansBuf + 2 * ops.length ≤ 2 ^ w ∧
      (buf + dictMemSize k ≤ opsBuf ∨ opsBuf + 4 * ops.length ≤ buf) ∧
      (buf + dictMemSize k ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ buf) ∧
      (opsBuf + 4 * ops.length ≤ ansBuf ∨ ansBuf + 2 * ops.length ≤ opsBuf) ∧
      (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w) ∧
      DictOpsValid w ops ∧
      memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0 ∧
      memSlice st.mem opsBuf (4 * ops.length) = encodeDictOps ops ∧
      memSlice st.mem ansBuf (2 * ops.length) = List.replicate (2 * ops.length) 0 := by
  let ops : List DictOp := [.insert 1 2 3, .lookup 1 2, .delete 1 2]
  let mem : ℕ → ℕ := fun a =>
    if 3000000 ≤ a ∧ a < 3000012 then (encodeDictOps ops).getD (a - 3000000) 0 else 0
  have hbk : dictBk K0 = 6 := by decide
  refine ⟨24, K0, 8, 0, 3000000, 3000100, ops,
    { mem := mem, regs := argRegs [0, K0, 8, 3000000, 3, 3000100], pos := 0 },
    by norm_num, rfl, ?_, le_rfl, by unfold K0; norm_num, by unfold K0; simp [ops], by norm_num,
    by unfold dictMemSize K0; norm_num, by unfold dictMemSize K0; norm_num,
    by simp [ops], by simp [ops], Or.inl (by unfold dictMemSize K0; norm_num),
    Or.inl (by unfold dictMemSize K0; norm_num), Or.inl (by simp [ops]),
    fun _ => ⟨by norm_num, by norm_num, by norm_num, by rw [hbk]; norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨fun r => ?_, fun a => ?_⟩
    · rcases r with _ | _ | _ | _ | _ | _ | r <;> simp [argRegs, K0]
    · dsimp only [mem]; split_ifs with h
      · have hlt : a - 3000000 < 12 := by omega
        have hlen : (encodeDictOps ops).length = 12 := by decide
        have hmem : (encodeDictOps ops).getD (a - 3000000) 0 ∈ encodeDictOps ops := by
          rw [List.getD_eq_getElem _ 0 (by omega)]; exact List.getElem_mem _
        have hall : ∀ x ∈ encodeDictOps ops, x < 2 ^ 24 := by decide
        exact hall _ hmem
      · norm_num
  · intro x hx
    have hall : ∀ y ∈ encodeDictOps ops, y < 2 ^ 24 := by decide
    exact hall x hx
  · refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
    have hi : i < dictMemSize K0 := by simp [memSlice] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, List.getElem_replicate, zero_add, mem]
    unfold dictMemSize K0 at hi; simp only [show ¬(3000000 ≤ i ∧ i < 3000012) by omega, ↓reduceIte]
  · refine List.ext_getElem (by simp [memSlice, encodeDictOps_length, ops]) fun i hi1 _ => ?_
    have hi : i < 12 := by simp [memSlice, ops] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, mem]
    simp only [show 3000000 ≤ 3000000 + i by omega, show 3000000 + i < 3000012 by omega, and_self, ↓reduceIte,
        show 3000000 + i - 3000000 = i by omega]
    rw [List.getD_eq_getElem _ 0 (by rw [encodeDictOps_length]; simp [ops]; exact hi)]
  · refine List.ext_getElem (by simp [memSlice, ops]) fun i hi1 _ => ?_
    have hi : i < 6 := by simp [memSlice, ops] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, List.getElem_replicate, mem]
    simp only [show ¬(3000000 ≤ 3000100 + i ∧ 3000100 + i < 3000012) by omega, ↓reduceIte]

end Vizing

