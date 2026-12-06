module

public import Vizing.Dict.ProgBg
import Mathlib.Tactic

/-!
# Background worker phases `PICK_G`, `INSERT_G`, `CLEAR_G`, and `COMMIT` (`ProgBg2`)

Completes the `O(1)` worst-case background worker steps corresponding to `IdealWorker.bgStep`
in `Vizing/Dict/Model.lean`:
1. `bgStepPick`: `PICK_G` (`wState = 2`), draws `(wG1, wG2)` via `pickSecParams` and moves to
   `INSERT_G` (`wState = 3`).
2. `bgInstallBucket`: end-of-`INSERT_G` (`wPos = wNewInst`) installation of `(wNewCap, wNewPtr,
   wG1, wG2)` into `Meta[wBkt]`, saving old table parameters into `(wOldPtr, wOldCap, wOldG1,
   wOldG2)` when `wIsSwap = 1`, and transitioning to `COMMIT` (`wState = 5`).
3. `bgStepInsertElem` / `bgStepInsert`: `INSERT_G` (`wState = 3`), inserts one entry `WBuf[wPos]`
   into `Arena[wNewPtr + slot]` or records collision at `wColl := wPos` and switches to `CLEAR_G`
   (`wState = 4`).
4. `bgStepClear`: `CLEAR_G` (`wState = 4`), clears slot of `WBuf[wPos]` when `wPos < wColl`, and
   returns to `PICK_G` (`wState = 2`) when `wPos = wNewInst`.
5. `bgCommitQDel`, `bgCommitOldClr`, `bgCommitFinish`, `bgStepCommit`: `COMMIT` (`wState = 5`),
   deletes batch entries from `Q_tab`, zeroes old table entries in `Arena[wOldPtr + oldSlot]` when
   `wIsSwap = 1`, and re-enqueues `wBkt` (or clears `inQueue`) before returning to `IDLE`
   (`wState = 0`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. Reusable hash-validity predicate and `listWriteAt` helper -/

/-- Overwrite `ys.length` consecutive elements of `xs` starting at `off` with `ys`. -/
def listWriteAt (xs : List ℕ) (off : ℕ) (ys : List ℕ) : List ℕ :=
  xs.take off ++ ys ++ xs.drop (off + ys.length)

theorem listWriteAt_length {xs ys : List ℕ} {off : ℕ} (h : off + ys.length ≤ xs.length) :
    (listWriteAt xs off ys).length = xs.length := by
  unfold listWriteAt
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- Split `Assn.list p xs` into `[0..off)`, `[off..off+len)`, and `[off+len..)` when
`off + len ≤ xs.length`. -/
theorem dict_list_split3 (p : ℕ) {xs : List ℕ} {off len : ℕ}
    (h : off + len ≤ xs.length) :
    Assn.list p xs =
      Assn.list p (xs.take off) *
      Assn.list (p + off) ((xs.drop off).take len) *
      Assn.list (p + off + len) (xs.drop (off + len)) := by
  rw [dict_list_split p (h := off) (by omega),
    dict_list_split (p + off) (xs := xs.drop off) (h := len) (by simp; omega),
    List.drop_drop, ← mul_assoc]

theorem listWriteAt_self_slice {xs : List ℕ} {off len : ℕ} (h : off + len ≤ xs.length) :
    listWriteAt xs off ((xs.drop off).take len) = xs := by
  unfold listWriteAt
  have hlen : ((xs.drop off).take len).length = len := by simp; omega
  rw [hlen, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- Rejoin three contiguous regions into `Assn.list p (listWriteAt xs off ys)`. -/
theorem dict_list_join3 (p : ℕ) {xs ys : List ℕ} {off : ℕ}
    (h : off + ys.length ≤ xs.length) :
    Assn.list p (xs.take off) *
      Assn.list (p + off) ys *
      Assn.list (p + off + ys.length) (xs.drop (off + ys.length)) =
    Assn.list p (listWriteAt xs off ys) := by
  unfold listWriteAt
  have hlen1 : (xs.take off).length = off := by simp; omega
  have hlen12 : (xs.take off ++ ys).length = off + ys.length := by simp [hlen1]
  rw [dict_list_join p (h := off) hlen1, Nat.add_assoc, dict_list_join p (h := off + ys.length) hlen12]

/-- Validity invariant for the fixed hash parameters stored in `buf[0 .. OFF_FIXED)`. -/
def DictHashValid (w : ℕ) (hdr a1s a2s ps mus : List ℕ) : Prop :=
  let bw := hdr.getD HDR_BWORD 0
  let logk := hdr.getD HDR_LOGK 0
  let bk := hdr.getD HDR_BK 0
  let q := hdr.getD HDR_Q 0
  let M := hdr.getD HDR_M 0
  let ic := hdr.getD HDR_CASE 0
  let P := Nat.ofDigits (2 ^ bk) ps
  hdr.length = HDR_SIZE ∧ a1s.length = 48 ∧ a2s.length = 48 ∧
  ps.length = M ∧ mus.length = M + 1 ∧ 3 ≤ M ∧ M ≤ 24 ∧
  Limbs bk ps ∧ Limbs bk mus ∧
  1 ≤ bk ∧ 2 * bk ≤ w ∧ 1 ≤ bw ∧ 2 * bw ≤ w ∧ bk ≤ bw ∧ w ≤ 3 * bw ∧
  2 * bk < logk + 1 ∧ logk + 1 < 3 * bk ∧ 2 ^ (logk + 1) < 2 ^ w ∧
  q ≤ bk * M ∧ q + 6 ≤ bk * (2 * M) ∧ q < 24 * bk ∧
  48 * bk < 2 ^ w ∧ 6 * bw < 2 ^ w ∧ 3200 < 2 ^ w ∧
  (2 ^ bk) ^ (M - 1) < P ∧ 2 ^ q ≤ P ∧
  Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * M) / P ∧
  (ic = 0 ∨ ic = 1) ∧
  (ic = 0 → q ≤ 3 * bw ∧ Limbs bw (a1s.take 6) ∧ Limbs bw (a2s.take 6)) ∧
  (ic = 1 → 3 * bw < q ∧ Limbs bk a1s ∧ Limbs bk a2s)

/-- Pure `evalKeyZ` value for the pool entry `e` (1-based) stored in `pool`. -/
def poolEntryZ (hdr a1s a2s pool : List ℕ) (e : ℕ) : ℕ :=
  evalKeyZVal (hdr.getD HDR_BWORD 0) (hdr.getD HDR_BK 0) (hdr.getD HDR_Q 0)
    (hdr.getD HDR_CASE 0) a1s a2s
    (pool.getD (4 * (e - 1)) 0) (pool.getD (4 * (e - 1) + 1) 0)

/-! ### 2. `bgStepPick`: `PICK_G` (`wState = 2`) -/

/-- Execute one `PICK_G` (`wState = 2`) step: sample `(wG1, wG2)` via `pickSecParams`, reset
`wPos := 0`, `wColl := 0`, and transition to `INSERT_G` (`wState = 3`). Runs in `O(1)` time. -/
wram_def bgStepPick (pick : ℕ) (buf) {
  M := mem[buf + 9]
  bk := mem[buf + 7]
  q := mem[buf + 8]
  u := pick(buf + 2289, buf + 2313, buf + 128, buf + 152, buf + 2385, M, bk, q)
  mem[buf + 20] := 0
  mem[buf + 26] := 0
  mem[buf + 15] := 3
  return 0
}

def bgStepPickSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, ps, mus, wg1, wg2, scr) args =>
    ⨆ (buf : ℕ),
      let bk := hdr.getD HDR_BK 0
      let q := hdr.getD HDR_Q 0
      let M := hdr.getD HDR_M 0
      ⌜args = [buf] ∧ hdr.length = HDR_SIZE ∧
        ps.length = M ∧ mus.length = M + 1 ∧ wg1.length = M ∧ wg2.length = M ∧
        scr.length = 815 ∧ 1 ≤ M ∧ M ≤ 24 ∧
        Limbs bk ps ∧ Limbs bk mus ∧ 1 ≤ bk ∧ 2 * bk ≤ w ∧
        q + 6 ≤ bk * (2 * M) ∧ bk * (2 * M) < 2 ^ w ∧
        (2 ^ bk) ^ (M - 1) < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * M) / Nat.ofDigits (2 ^ bk) ps ∧
        buf + OFF_FIXED ≤ 2 ^ w⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_SCRATCH) scr
  post := fun (hdr, ps, mus, _, _, _) args v =>
    ⨆ (buf : ℕ) (wg1' : List ℕ) (wg2' : List ℕ) (scr' : List ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      ⌜args = [buf] ∧ v = 0 ∧
        wg1'.length = M ∧ wg2'.length = M ∧ scr'.length = 815 ∧
        Limbs bk wg1' ∧ Limbs bk wg2' ∧
        Nat.ofDigits (2 ^ bk) wg1' < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) wg2' < Nat.ofDigits (2 ^ bk) ps⌝ *
      Assn.list buf (((hdr.set HDR_WPOS 0).set HDR_WCOLL 0).set HDR_WSTATE 3) *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1' * Assn.list (buf + OFF_WG2) wg2' *
      Assn.list (buf + OFF_SCRATCH) scr'

private theorem bgStepPick_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f pick Kpk : ℕ}
    (hp : p.procs[f]? = some (bgStepPick pick))
    (hpk : OMeets (Oracle.priv isPriv) w p pick (((pickSecParamsSpec w).withCost fun x _ =>
      Kpk * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgStepPickSpec w).withCost fun _ _ => 577 * Kpk + 120).toOSpec Unit) := by
  sep_enter ⟨hdr, ps, mus, wg1, wg2, scr⟩
  simp only [bgStepPickSpec, OFF_P, OFF_MU, OFF_WG1, OFF_WG2, OFF_SCRATCH, OFF_FIXED] at *
  sep_words
  have hhdr_len : hdr.length = 32 := h
  set M := hdr.getD HDR_M 0
  set bk := hdr.getD HDR_BK 0
  set q := hdr.getD HDR_Q 0
  have hM_get : hdr[9]'(by omega) = M := by
    unfold M HDR_M; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hbk_get : hdr[7]'(by omega) = bk := by
    unfold bk HDR_BK; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hq_get : hdr[8]'(by omega) = q := by
    unfold q HDR_Q; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have h8M4_le : 8 * M + 4 ≤ 815 := by omega
  have hoff_lt : buf + 3200 ≤ 2 ^ w := ‹buf + 3200 ≤ 2 ^ w›
  have hps_lo : (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps := by rw [h_1]; exact h_14
  have hmu_eq : Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps := by
    rw [h_1]; exact h_15
  have hq6_ps : q + 6 ≤ bk * (2 * ps.length) := by rw [h_1]; exact h_12
  have hbk2ps : bk * (2 * ps.length) < 2 ^ w := by rw [h_1]; exact h_13
  sep_apply dict_list_split (buf + 2385) (xs := scr) (h := 8 * M + 4) (by omega)
  sep_step -- M := mem[buf + 9]
  sep_step -- bk := mem[buf + 7]
  sep_step -- q := mem[buf + 8]
  rw [hM_get, hbk_get, hq_get]
  sep_step -- pick(...)
  have htmps_len : tmps'.length = 8 * M + 4 := by rw [‹tmps'.length = 8 * ps.length + 4›, h_1]
  sep_apply dict_list_join (buf + 2385) (xs := tmps') (ys := scr.drop (8 * M + 4))
    (h := 8 * M + 4) htmps_len
  sep_run
  have hM2 : M ^ 2 ≤ 576 := by
    have : M * M ≤ 24 * 24 := Nat.mul_le_mul h_7 h_7
    nlinarith
  rw [h_1]
  clear * - hM2
  push_cast; nlinarith

theorem bgStepPick_meetsPriv {w : ℕ} {p : Program} {f pick Kpk : ℕ}
    (hp : p.procs[f]? = some (bgStepPick pick))
    (hpk : MeetsPriv w p pick ((pickSecParamsSpec w).withCost fun x _ =>
      Kpk * (x.2.2.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((bgStepPickSpec w).withCost fun _ _ => 577 * Kpk + 120) :=
  fun isPriv => bgStepPick_omeets isPriv hp (hpk isPriv)

theorem bgStepPick_meetsPrivO {w : ℕ} {p : Program} {f pick : ℕ}
    (hp : p.procs[f]? = some (bgStepPick pick))
    (hpk : MeetsPrivO w p pick (pickSecParamsSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (bgStepPickSpec w) fun _ _ => 1 := by
  obtain ⟨Kpk, hKpk⟩ := hpk
  exact MeetsPrivO.of_meetsPriv (bgStepPick_meetsPriv hp hKpk)
    ⟨577 * Kpk + 120, fun _ => by dsimp only; omega⟩

theorem bgStepPick_meets {w : ℕ} {p : Program} {f pick Kpk : ℕ}
    (hp : p.procs[f]? = some (bgStepPick pick))
    (hpk : Meets w p pick ((pickSecParamsSpec w).withCost fun x _ =>
      Kpk * (x.2.2.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((bgStepPickSpec w).withCost fun _ _ => 577 * Kpk + 120) :=
  meets_iff_omeets_none.mpr <| bgStepPick_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hpk)

theorem bgStepPick_meetsO {w : ℕ} {p : Program} {f pick : ℕ}
    (hp : p.procs[f]? = some (bgStepPick pick))
    (hpk : MeetsO w p pick (pickSecParamsSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (bgStepPickSpec w) fun _ _ => 1 := by
  obtain ⟨Kpk, hKpk⟩ := hpk
  exact MeetsO.of_meets (bgStepPick_meets hp hKpk) ⟨577 * Kpk + 120, fun _ => by dsimp only; omega⟩

/-! ### 3. `bgInstallBucket`: end of `INSERT_G` (`wPos = wNewInst`) -/

/-- Pure state transition of `bgInstallBucket` on `(hdr, woldg1, woldg2, marr)`. -/
def bgInstallBucketPure (hdr wg1 wg2 woldg1 woldg2 marr : List ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  let bkt := hdr.getD HDR_WBKT 0
  let ninst := hdr.getD HDR_WNEWINST 0
  let ncap := hdr.getD HDR_WNEWCAP 0
  let nptr := hdr.getD HDR_WNEWPTR 0
  let isswap := hdr.getD HDR_WISSWAP 0
  let M := hdr.getD HDR_M 0
  let mb := META_STRIDE * bkt
  let (hdr1, og1, og2, m1) :=
    if isswap ≠ 0 then
      let ocap := marr.getD (mb + 1) 0
      let optr := marr.getD (mb + 2) 0
      ((hdr.set HDR_WOLDPTR optr).set HDR_WOLDCAP ocap,
       metaG1 marr bkt M, metaG2 marr bkt M,
       (marr.set (mb + 3) 1).set (mb + 4) optr)
    else
      (hdr, woldg1, woldg2, (marr.set (mb + 3) 0).set (mb + 4) 0)
  let m2 := ((m1.set mb ninst).set (mb + 1) ncap).set (mb + 2) nptr
  let m3 := listWriteAt (listWriteAt m2 (mb + 8) wg1) (mb + 32) wg2
  let hdr2 := (hdr1.set HDR_WPOS 0).set HDR_WSTATE 5
  (hdr2, og1, og2, m3)

/-- Install the newly constructed secondary table `(wNewCap, wNewPtr, wG1, wG2)` into
`Meta[wBkt]`, saving the old table when `wIsSwap ≠ 0`, and enter `COMMIT` (`wState = 5`). -/
wram_def bgInstallBucket (cp : ℕ) (buf, pMeta) {
  bkt := mem[buf + 16]
  ninst := mem[buf + 19]
  ncap := mem[buf + 22]
  nptr := mem[buf + 23]
  isswap := mem[buf + 25]
  M := mem[buf + 9]
  mb := 64 * bkt
  if isswap {
    ocap := mem[pMeta + mb + 1]
    optr := mem[pMeta + mb + 2]
    mem[buf + 27] := optr
    mem[buf + 28] := ocap
    u := cp(pMeta + mb + 8, buf + 2337, M)
    u := cp(pMeta + mb + 32, buf + 2361, M)
    mem[pMeta + mb + 3] := 1
    mem[pMeta + mb + 4] := optr
  } else {
    mem[pMeta + mb + 3] := 0
    mem[pMeta + mb + 4] := 0
  }
  mem[pMeta + mb] := ninst
  mem[pMeta + mb + 1] := ncap
  mem[pMeta + mb + 2] := nptr
  u := cp(buf + 2289, pMeta + mb + 8, M)
  u := cp(buf + 2313, pMeta + mb + 32, M)
  mem[buf + 20] := 0
  mem[buf + 15] := 5
  return 0
}

def bgInstallBucketSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, wg1, wg2, woldg1, woldg2, marr) args =>
    ⨆ (buf : ℕ) (pMeta : ℕ),
      let M := hdr.getD HDR_M 0
      let bkt := hdr.getD HDR_WBKT 0
      ⌜args = [buf, pMeta] ∧ hdr.length = HDR_SIZE ∧
        wg1.length = M ∧ wg2.length = M ∧ woldg1.length = M ∧ woldg2.length = M ∧
        1 ≤ M ∧ M ≤ 24 ∧ META_STRIDE * (bkt + 1) ≤ marr.length ∧
        buf + OFF_FIXED ≤ 2 ^ w⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_WOLDG1) woldg1 * Assn.list (buf + OFF_WOLDG2) woldg2 *
      Assn.list pMeta marr
  post := fun (hdr, wg1, wg2, woldg1, woldg2, marr) args v =>
    ⨆ (buf : ℕ) (pMeta : ℕ),
      let r := bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr
      ⌜args = [buf, pMeta] ∧ v = 0⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_WOLDG1) r.2.1 * Assn.list (buf + OFF_WOLDG2) r.2.2.1 *
      Assn.list pMeta r.2.2.2

private lemma meta_join_g1_g2 (pMeta : ℕ) (marr wg1 wg2 : List ℕ) (bkt M : ℕ)
    (hb : META_STRIDE * (bkt + 1) ≤ marr.length) (hM : M ≤ 24)
    (h1 : wg1.length = M) (h2 : wg2.length = M) :
    Assn.list pMeta (marr.take (META_STRIDE * bkt + 8)) *
      Assn.list (pMeta + (META_STRIDE * bkt + 8)) wg1 *
      Assn.list (pMeta + (META_STRIDE * bkt + 8) + M)
        ((marr.drop (META_STRIDE * bkt + 8 + M)).take (24 - M)) *
      Assn.list (pMeta + (META_STRIDE * bkt + 32)) wg2 *
      Assn.list (pMeta + (META_STRIDE * bkt + 32) + M)
        (marr.drop (META_STRIDE * bkt + 32 + M)) =
    Assn.list pMeta (listWriteAt (listWriteAt marr (META_STRIDE * bkt + 8) wg1)
      (META_STRIDE * bkt + 32) wg2) := by
  set m1 := listWriteAt marr (META_STRIDE * bkt + 8) wg1
  have hm1_len : m1.length = marr.length := by
    rw [listWriteAt_length (by unfold META_STRIDE at hb ⊢; omega)]
  have hm1_eq : listWriteAt m1 (META_STRIDE * bkt + 32) wg2 =
      marr.take (META_STRIDE * bkt + 8) ++ wg1 ++
      (marr.drop (META_STRIDE * bkt + 8 + M)).take (24 - M) ++ wg2 ++
      marr.drop (META_STRIDE * bkt + 32 + M) := by
    have ht1 : (marr.take (META_STRIDE * bkt + 8)).length = META_STRIDE * bkt + 8 := by
      simp; unfold META_STRIDE at hb ⊢; omega
    have hpre_len : (marr.take (META_STRIDE * bkt + 8) ++ wg1).length = META_STRIDE * bkt + 8 + M := by
      simp [ht1, h1]
    have htake32 : m1.take (META_STRIDE * bkt + 32) =
        marr.take (META_STRIDE * bkt + 8) ++ wg1 ++
        (marr.drop (META_STRIDE * bkt + 8 + M)).take (24 - M) := by
      dsimp only [m1, listWriteAt]
      rw [h1, List.take_append, List.take_of_length_le (by rw [hpre_len]; omega),
        hpre_len, show META_STRIDE * bkt + 32 - (META_STRIDE * bkt + 8 + M) = 24 - M by omega]
    have hdrop32M : m1.drop (META_STRIDE * bkt + 32 + M) = marr.drop (META_STRIDE * bkt + 32 + M) := by
      dsimp only [m1, listWriteAt]
      rw [h1, List.drop_append, List.drop_eq_nil_of_le (by rw [hpre_len]; omega), List.nil_append,
        hpre_len, List.drop_drop]
      congr 1; omega
    dsimp only [listWriteAt]; rw [h2, htake32, hdrop32M]
  rw [hm1_eq, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  have l1 : (marr.take (META_STRIDE * bkt + 8)).length = META_STRIDE * bkt + 8 := by
    simp; unfold META_STRIDE at hb ⊢; omega
  have l3 : ((marr.drop (META_STRIDE * bkt + 8 + M)).take (24 - M)).length = 24 - M := by
    simp; unfold META_STRIDE at hb ⊢; omega
  simp only [List.length_append, l1, h1, l3, h2]
  rw [show pMeta + (META_STRIDE * bkt + 8 + M) = pMeta + (META_STRIDE * bkt + 8) + M by omega,
    show pMeta + (META_STRIDE * bkt + 8 + M + (24 - M)) = pMeta + (META_STRIDE * bkt + 32) by omega,
    show pMeta + (META_STRIDE * bkt + 8 + M + (24 - M) + M) = pMeta + (META_STRIDE * bkt + 32) + M by omega]

private theorem bgInstallBucket_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f cp Kcp : ℕ}
    (hp : p.procs[f]? = some (bgInstallBucket cp))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgInstallBucketSpec w).withCost fun _ _ => 100 * Kcp + 220).toOSpec Unit) := by
  sep_enter ⟨hdr, wg1, wg2, woldg1, woldg2, marr⟩
  simp only [bgInstallBucketSpec, OFF_WG1, OFF_WG2, OFF_WOLDG1, OFF_WOLDG2, OFF_FIXED] at *
  sep_words
  have hhdr_len : hdr.length = 32 := h
  set bkt := hdr.getD HDR_WBKT 0
  set ninst := hdr.getD HDR_WNEWINST 0
  set ncap := hdr.getD HDR_WNEWCAP 0
  set nptr := hdr.getD HDR_WNEWPTR 0
  set isswap := hdr.getD HDR_WISSWAP 0
  set M := hdr.getD HDR_M 0
  have hmb_le : 64 * (bkt + 1) ≤ marr.length := h_7
  have hm_w : pMeta + marr.length ≤ 2 ^ w :=
    ‹marr ≠ [] → pMeta + marr.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have h64b : 64 * bkt < 2 ^ w := by omega
  have hbkt_get : hdr[16]'(by omega) = bkt := by
    unfold bkt HDR_WBKT; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hninst_get : hdr[19]'(by omega) = ninst := by
    unfold ninst HDR_WNEWINST; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hncap_get : hdr[22]'(by omega) = ncap := by
    unfold ncap HDR_WNEWCAP; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hnptr_get : hdr[23]'(by omega) = nptr := by
    unfold nptr HDR_WNEWPTR; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hisswap_get : hdr[25]'(by omega) = isswap := by
    unfold isswap HDR_WISSWAP; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hM_get : hdr[9]'(by omega) = M := by
    unfold M HDR_M; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hoff_lt : buf + 3200 ≤ 2 ^ w := h_8
  sep_step -- bkt
  sep_step -- ninst
  sep_step -- ncap
  sep_step -- nptr
  sep_step -- isswap
  sep_step -- M
  rw [hbkt_get, hninst_get, hncap_get, hnptr_get, hisswap_get, hM_get]
  sep_step -- mb := 64 * bkt
  sep_step -- if isswap
  · have hocap_get : marr[64 * bkt + 1]'(by omega) = marr.getD (META_STRIDE * bkt + 1) 0 := by
      unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
    have hoptr_get : marr[64 * bkt + 2]'(by omega) = marr.getD (META_STRIDE * bkt + 2) 0 := by
      unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
    sep_step; sep_step -- ocap := mem[pMeta + mb + 1]
    subst hocap; rw [hocap_get]
    sep_step; sep_step -- optr := mem[pMeta + mb + 2]
    subst hoptr; rw [hoptr_get]
    sep_step; sep_step -- mem[buf + 27] := optr
    sep_step; sep_step -- mem[buf + 28] := ocap
    -- Copy old g1 and g2 from marr into woldg1 and woldg2
    sep_apply meta_split_g1_g2 pMeta marr bkt M h_7 h_6
    have hp1 : pMeta + 64 * bkt + 8 = pMeta + (META_STRIDE * bkt + 8) := by unfold META_STRIDE; omega
    have hp2 : pMeta + 64 * bkt + 32 = pMeta + (META_STRIDE * bkt + 32) := by unfold META_STRIDE; omega
    have hlen_g1 : (metaG1 marr bkt M).length = M := metaG1_length h_7 h_6
    have hlen_g2 : (metaG2 marr bkt M).length = M := metaG2_length h_7 h_6
    sep_step; sep_step -- cp(pMeta + mb + 8, buf + 2337, M)
    sep_step; sep_step -- cp(pMeta + mb + 32, buf + 2361, M)
    sep_apply (meta_split_g1_g2 pMeta marr bkt M h_7 h_6).symm
    sep_step; sep_step -- mem[pMeta + mb + 3] := 1
    sep_step -- mem[pMeta + mb + 4] := optr
    sep_step -- mem[pMeta + mb] := ninst
    sep_step -- mem[pMeta + mb + 1] := ncap
    sep_step -- mem[pMeta + mb + 2] := nptr
    set m2 := ((((marr.set (64 * bkt + 3) 1).set (64 * bkt + 4) (marr.getD (META_STRIDE * bkt + 2) 0)).set
      (64 * bkt) ninst).set (64 * bkt + 1) ncap).set (64 * bkt + 2) nptr
    have hm2_len : m2.length = marr.length := by simp [m2]
    have hm2_mb : META_STRIDE * (bkt + 1) ≤ m2.length := by rw [hm2_len]; exact h_7
    have hm2_g1 : (metaG1 m2 bkt M).length = M := metaG1_length hm2_mb h_6
    have hm2_g2 : (metaG2 m2 bkt M).length = M := metaG2_length hm2_mb h_6
    sep_apply meta_split_g1_g2 pMeta m2 bkt M hm2_mb h_6
    sep_step -- cp(buf + 2289, pMeta + mb + 8, M)
    sep_step -- cp(buf + 2313, pMeta + mb + 32, M)
    sep_apply meta_join_g1_g2 pMeta m2 wg1 wg2 bkt M hm2_mb h_6 h_1 h_2
    dsimp only [isswap] at hcond
    sep_run
    · dsimp only [bgInstallBucketPure]; simp only [eq_true hcond, ↓reduceIte]; rfl
    · dsimp only [bgInstallBucketPure]; simp only [eq_true hcond, ↓reduceIte]; rfl
    · dsimp only [bgInstallBucketPure]; simp only [eq_true hcond, ↓reduceIte]; rfl
    · dsimp only [bgInstallBucketPure]; simp only [eq_true hcond, ↓reduceIte]; rfl
    · rw [hlen_g1, hlen_g2, h_1, h_2]
      clear * - h_6
      push_cast; nlinarith
  · have hnswap : ¬ hdr.getD HDR_WISSWAP 0 ≠ 0 := by dsimp only [isswap] at hcond; omega
    sep_step; sep_step -- mem[pMeta + mb + 3] := 0
    sep_step -- mem[pMeta + mb + 4] := 0
    sep_step -- mem[pMeta + mb] := ninst
    sep_step -- mem[pMeta + mb + 1] := ncap
    sep_step -- mem[pMeta + mb + 2] := nptr
    set m2 := ((((marr.set (64 * bkt + 3) 0).set (64 * bkt + 4) 0).set
      (64 * bkt) ninst).set (64 * bkt + 1) ncap).set (64 * bkt + 2) nptr
    have hm2_len : m2.length = marr.length := by simp [m2]
    have hm2_mb : META_STRIDE * (bkt + 1) ≤ m2.length := by rw [hm2_len]; exact h_7
    have hm2_g1 : (metaG1 m2 bkt M).length = M := metaG1_length hm2_mb h_6
    have hm2_g2 : (metaG2 m2 bkt M).length = M := metaG2_length hm2_mb h_6
    have hp1 : pMeta + 64 * bkt + 8 = pMeta + (META_STRIDE * bkt + 8) := by unfold META_STRIDE; omega
    have hp2 : pMeta + 64 * bkt + 32 = pMeta + (META_STRIDE * bkt + 32) := by unfold META_STRIDE; omega
    sep_apply meta_split_g1_g2 pMeta m2 bkt M hm2_mb h_6
    sep_step -- cp(buf + 2289, pMeta + mb + 8, M)
    sep_step -- cp(buf + 2313, pMeta + mb + 32, M)
    sep_apply meta_join_g1_g2 pMeta m2 wg1 wg2 bkt M hm2_mb h_6 h_1 h_2
    sep_run
    · dsimp only [bgInstallBucketPure]; simp only [eq_false hnswap, ↓reduceIte]; rfl
    · dsimp only [bgInstallBucketPure]; simp only [eq_false hnswap, ↓reduceIte]
    · dsimp only [bgInstallBucketPure]; simp only [eq_false hnswap, ↓reduceIte]
    · dsimp only [bgInstallBucketPure]; simp only [eq_false hnswap, ↓reduceIte]; rfl
    · rw [h_1, h_2]
      clear * - h_6
      push_cast; nlinarith

theorem bgInstallBucket_meetsPriv {w : ℕ} {p : Program} {f cp Kcp : ℕ}
    (hp : p.procs[f]? = some (bgInstallBucket cp))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    MeetsPriv w p f ((bgInstallBucketSpec w).withCost fun _ _ => 100 * Kcp + 220) :=
  fun isPriv => bgInstallBucket_omeets isPriv hp (hcp isPriv)

theorem bgInstallBucket_meetsPrivO {w : ℕ} {p : Program} {f cp : ℕ}
    (hp : p.procs[f]? = some (bgInstallBucket cp))
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsPrivO w p f (bgInstallBucketSpec w) fun _ _ => 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsPrivO.of_meetsPriv (bgInstallBucket_meetsPriv hp hKcp)
    ⟨100 * Kcp + 220, fun _ => by dsimp only; omega⟩

theorem bgInstallBucket_meets {w : ℕ} {p : Program} {f cp Kcp : ℕ}
    (hp : p.procs[f]? = some (bgInstallBucket cp))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    Meets w p f ((bgInstallBucketSpec w).withCost fun _ _ => 100 * Kcp + 220) :=
  meets_iff_omeets_none.mpr <| bgInstallBucket_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hcp)

theorem bgInstallBucket_meetsO {w : ℕ} {p : Program} {f cp : ℕ}
    (hp : p.procs[f]? = some (bgInstallBucket cp))
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (bgInstallBucketSpec w) fun _ _ => 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsO.of_meets (bgInstallBucket_meets hp hKcp) ⟨100 * Kcp + 220, fun _ => by dsimp only; omega⟩

/-! ### 4. `bgStepInsertElem` and `bgStepInsert`: `INSERT_G` (`wState = 3`) -/

/-- Pure state transition of `bgStepInsertElem` (`pos < ninst` branch of `INSERT_G`). -/
def bgInsertElemPure (hdr a1s a2s ps wg1 wg2 pool wBuf arena : List ℕ) : List ℕ × List ℕ :=
  let pos := hdr.getD HDR_WPOS 0
  let e := wBuf.getD pos 0
  let bk := hdr.getD HDR_BK 0
  let z := poolEntryZ hdr a1s a2s pool e
  let P := Nat.ofDigits (2 ^ bk) ps
  let ncap := hdr.getD HDR_WNEWCAP 0
  let nptr := hdr.getD HDR_WNEWPTR 0
  let slot := secSlotVal P (Nat.ofDigits (2 ^ bk) wg1) (Nat.ofDigits (2 ^ bk) wg2) z ncap
  if arena.getD (nptr + slot) 0 = 0 then
    (hdr.set HDR_WPOS (pos + 1), arena.set (nptr + slot) e)
  else
    (((hdr.set HDR_WCOLL pos).set HDR_WPOS 0).set HDR_WSTATE 4, arena)

/-- Shared `O(1)` helper: look up entry `e := WBuf[pos]`, read `(k1, k2) := Pool[4*(e-1)..+1]`,
evaluate `z := evalKeyZ(k1, k2)`, and return `secSlotVal p g1 g2 z cap`. -/
wram_def evalPoolEntrySecSlot (ekz esec : ℕ) (buf, pPool, pWBuf, pg1, pg2, pos, cap) {
  e := mem[pWBuf + pos]
  e1 := 4 * (e - 1)
  k1 := mem[pPool + e1]
  k2 := mem[pPool + e1 + 1]
  bw := mem[buf + 1]
  bk := mem[buf + 7]
  q := mem[buf + 8]
  M := mem[buf + 9]
  ic := mem[buf + 10]
  u := ekz(buf + 32, buf + 80, buf + 2385, buf + 2433, k1, k2, bw, bk, q, M, ic)
  slot := esec(pg1, pg2, buf + 2385, buf + 128, buf + 152, buf + 2409, buf + 2433, M, bk, cap)
  return slot
}

def evalPoolEntrySecSlotSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, g1s, g2s, scr, pool, wBuf, pos, cap) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pg1 : ℕ) (pg2 : ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pg1, pg2, pos, cap] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        g1s.length = M ∧ g2s.length = M ∧ scr.length = 815 ∧
        Limbs bk g1s ∧ Limbs bk g2s ∧
        Nat.ofDigits (2 ^ bk) g1s < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) g2s < Nat.ofDigits (2 ^ bk) ps ∧
        1 ≤ cap ∧ (4 * cap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
        pos < wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ pool.length ∧
        buf + OFF_FIXED ≤ 2 ^ w⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list pg1 g1s * Assn.list pg2 g2s * Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pWBuf wBuf
  post := fun (hdr, a1s, a2s, ps, mus, g1s, g2s, _, pool, wBuf, pos, cap) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pg1 : ℕ) (pg2 : ℕ) (scr' : List ℕ),
      let bk := hdr.getD HDR_BK 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pg1, pg2, pos, cap] ∧ scr'.length = 815 ∧
        v = secSlotVal (Nat.ofDigits (2 ^ bk) ps) (Nat.ofDigits (2 ^ bk) g1s)
              (Nat.ofDigits (2 ^ bk) g2s) (poolEntryZ hdr a1s a2s pool e) cap⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list pg1 g1s * Assn.list pg2 g2s * Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pWBuf wBuf

private lemma bg2_scr_split (buf M : ℕ) (scr : List ℕ) (hM : M ≤ 24) (hscr : scr.length = 815) :
    Assn.list (buf + 2385) scr =
      Assn.list (buf + 2385) (scr.take M) *
      Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
      Assn.list (buf + 2409) (((scr.drop M).drop (24 - M)).take M) *
      Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
      Assn.list (buf + 2433) (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).take 288) *
      Assn.list (buf + 2433 + 288)
        (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288) := by
  have hp_out : buf + 2385 + M + (24 - M) = buf + 2409 := by omega
  have hp_tmp : buf + 2409 + M + (24 - M) = buf + 2433 := by omega
  rw [dict_list_split (buf + 2385) (xs := scr) (h := M) (by omega),
    dict_list_split (buf + 2385 + M) (xs := scr.drop M) (h := 24 - M) (by simp [hscr]; omega),
    hp_out,
    dict_list_split (buf + 2409) (xs := (scr.drop M).drop (24 - M)) (h := M) (by simp [hscr]; omega),
    dict_list_split (buf + 2409 + M) (xs := ((scr.drop M).drop (24 - M)).drop M)
      (h := 24 - M) (by simp [hscr]; omega),
    hp_tmp,
    dict_list_split (buf + 2433) (xs := (((scr.drop M).drop (24 - M)).drop M).drop (24 - M))
      (h := 288) (by simp [hscr]; omega)]
  ac_rfl

private lemma bg2_scr_rejoin (buf M : ℕ) (zs outs tmps tmps0 scr : List ℕ)
    (hM : M ≤ 24) (hscr : scr.length = 815) (hzs : zs.length = M) (houts : outs.length = M)
    (htmps : tmps.length = 8 * M + 4) (htmps0 : tmps0.length = 288) :
    ∃ scrOut : List ℕ, scrOut.length = 815 ∧
      Assn.list (buf + 2385) zs * Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
      Assn.list (buf + 2409) outs *
      Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
      Assn.list (buf + 2433) tmps *
      Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4)) *
      Assn.list (buf + 2433 + 288)
        (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288) =
      Assn.list (buf + 2385) scrOut := by
  set t1 := tmps ++ tmps0.drop (8 * M + 4)
  have ht1_len : t1.length = 288 := by simp [t1, htmps, htmps0]; omega
  set sTail := t1 ++ (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288)
  have hsTail_len : sTail.length = 815 - 48 := by simp [sTail, ht1_len, hscr]; omega
  set sMid := outs ++ (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail)
  have hsMid_len : sMid.length = 815 - 24 := by simp [sMid, houts, hsTail_len, hscr]; omega
  refine ⟨zs ++ ((scr.drop M).take (24 - M) ++ sMid),
    by simp [hzs, hsMid_len, hscr]; omega, ?_⟩
  have h1 : Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4)) =
      Assn.list (buf + 2433) t1 := dict_list_join (buf + 2433) htmps
  have h2 : Assn.list (buf + 2433) t1 *
      Assn.list (buf + 2433 + 288) (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288) =
      Assn.list (buf + 2433) sTail := dict_list_join (buf + 2433) ht1_len
  have h3 : Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
      Assn.list (buf + 2433) sTail =
      Assn.list (buf + 2409 + M) (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail) := by
    have ha : buf + 2409 + M + (24 - M) = buf + 2433 := by omega
    rw [← ha]; exact dict_list_join (buf + 2409 + M) (by simp [hscr]; omega)
  have h4 : Assn.list (buf + 2409) outs *
      Assn.list (buf + 2409 + M) (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail) =
      Assn.list (buf + 2409) sMid := dict_list_join (buf + 2409) houts
  have h5 : Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) * Assn.list (buf + 2409) sMid =
      Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M) ++ sMid) := by
    have ha : buf + 2385 + M + (24 - M) = buf + 2409 := by omega
    rw [← ha]; exact dict_list_join (buf + 2385 + M) (by simp [hscr]; omega)
  have h6 : Assn.list (buf + 2385) zs * Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M) ++ sMid) =
      Assn.list (buf + 2385) (zs ++ ((scr.drop M).take (24 - M) ++ sMid)) := dict_list_join (buf + 2385) hzs
  calc _ = Assn.list (buf + 2385) zs * (Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
            (Assn.list (buf + 2409) outs *
             (Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
              ((Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4))) *
               Assn.list (buf + 2433 + 288) (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288))))) := by
        simp only [mul_assoc]
    _ = _ := by rw [h1, h2, h3, h4, h5, h6]

private theorem evalPoolEntrySecSlot_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f ekz esec Kekz Kesec : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntrySecSlot ekz esec))
    (hekz : OMeets (Oracle.priv isPriv) w p ekz
      (((evalKeyZSpec w).withCost fun _ _ => Kekz).toOSpec Unit))
    (hesec : OMeets (Oracle.priv isPriv) w p esec (((evalSecSlotSpec w).withCost fun x _ =>
      Kesec * (x.2.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Kekz + 577 * Kesec + 140).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, g1s, g2s, scr, pool, wBuf, pos, cap⟩
  simp only [evalPoolEntrySecSlotSpec, OFF_A1, OFF_A2, OFF_P, OFF_MU, OFF_SCRATCH, OFF_FIXED] at *
  obtain ⟨hhdr_len, ha1_len, ha2_len, hps_len, hmus_len, hM3, hM24,
    hps_lim, hmus_lim, hbk1, h2bkw, hbw1, h2bww, hbkbw, hw3bw,
    _, _, _, hq_bM, _, hq24, h48bk, h6bw, h3200, hP_lo, h2q_P, hmu_val,
    hic_01, hic0, hic1⟩ := h
  dsimp only [HDR_SIZE] at hhdr_len
  sep_words
  set e0 := wBuf.getD pos 0
  set bw := hdr.getD HDR_BWORD 0
  set bk := hdr.getD HDR_BK 0
  set q := hdr.getD HDR_Q 0
  set M := hdr.getD HDR_M 0
  set ic := hdr.getD HDR_CASE 0
  have hpool_w : pPool + pool.length ≤ 2 ^ w :=
    ‹pool ≠ [] → pPool + pool.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hwb_w : pWBuf + wBuf.length ≤ 2 ^ w :=
    ‹wBuf ≠ [] → pWBuf + wBuf.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hoff_lt : buf + 3200 ≤ 2 ^ w := ‹buf + 3200 ≤ 2 ^ w›
  have he_get : wBuf[pos]'(by omega) = e0 := (List.getD_eq_getElem wBuf 0 (by omega)).symm
  have hk1_get : pool[4 * (e0 - 1)]'(by omega) = pool.getD (4 * (e0 - 1)) 0 :=
    (List.getD_eq_getElem pool 0 (by omega)).symm
  have hk2_get : pool[4 * (e0 - 1) + 1]'(by omega) = pool.getD (4 * (e0 - 1) + 1) 0 :=
    (List.getD_eq_getElem pool 0 (by omega)).symm
  have hbw_get : hdr[1]'(by omega) = bw := by
    unfold bw HDR_BWORD; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hbk_get : hdr[7]'(by omega) = bk := by
    unfold bk HDR_BK; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hq_get : hdr[8]'(by omega) = q := by
    unfold q HDR_Q; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hM_get : hdr[9]'(by omega) = M := by
    unfold M HDR_M; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hic_get : hdr[10]'(by omega) = ic := by
    unfold ic HDR_CASE; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_apply bg2_scr_split buf M scr hM24 h_3
  sep_step -- e
  rw [he_get]
  sep_step -- e1
  subst e1
  sep_step -- k1
  subst k1; rw [hk1_get]
  sep_step -- k2
  subst k2; rw [hk2_get]
  sep_step; sep_step; sep_step; sep_step; sep_step -- bw, bk, q, M, ic
  rw [hbw_get, hbk_get, hq_get, hM_get, hic_get]
  have hq_take : q ≤ bk * (scr.take M).length := by
    rw [List.length_take, h_3, Nat.min_eq_left (by omega)]; exact hq_bM
  have hps_lo : (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps := by rw [hps_len]; exact hP_lo
  have hmu_eq : Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps := by
    rw [hps_len]; exact hmu_val
  sep_step -- ekz
  have hzs'_len : zs'.length = M := by
    rw [‹zs'.length = (scr.take M).length›]; simp; omega
  have htmps'_len : tmps'.length = 288 := ‹tmps'.length = 288›
  have hzs'_val : Nat.ofDigits (2 ^ bk) zs' = poolEntryZ hdr a1s a2s pool e0 :=
    ‹Nat.ofDigits (2 ^ bk) zs' = _›
  have hz_lt_P : Nat.ofDigits (2 ^ bk) zs' < Nat.ofDigits (2 ^ bk) ps :=
    lt_of_lt_of_le ‹Nat.ofDigits (2 ^ bk) zs' < 2 ^ q› h2q_P
  sep_apply dict_list_split (buf + 2433) (xs := tmps') (h := 8 * M + 4) (by omega)
  sep_step -- slot := esec(...)
  have houts'_len : outs'.length = M := by rw [‹outs'.length = ps.length›, hps_len]
  have htmps1_len : tmps'_1.length = 8 * M + 4 := by
    rw [‹tmps'_1.length = 8 * ps.length + 4›, hps_len]
  obtain ⟨scrOut, hscr'_len, hrejoin⟩ := bg2_scr_rejoin buf M zs' outs' tmps'_1 tmps' scr
    hM24 h_3 hzs'_len houts'_len htmps1_len htmps'_len
  sep_apply hrejoin
  have hM2 : M ^ 2 ≤ 576 := by
    calc M ^ 2 = M * M := sq M
      _ ≤ 24 * 24 := Nat.mul_le_mul hM24 hM24
      _ = 576 := rfl
  sep_run
  all_goals first
    | (rw [hslot, hzs'_val])
    | (rw [hps_len]; clear * - hM2; push_cast; nlinarith)

theorem evalPoolEntrySecSlot_meetsPriv {w : ℕ} {p : Program} {f ekz esec Kekz Kesec : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntrySecSlot ekz esec))
    (hekz : MeetsPriv w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hesec : MeetsPriv w p esec ((evalSecSlotSpec w).withCost fun x _ =>
      Kesec * (x.2.2.2.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Kekz + 577 * Kesec + 140) :=
  fun isPriv => evalPoolEntrySecSlot_omeets isPriv hp (hekz isPriv) (hesec isPriv)

theorem evalPoolEntrySecSlot_meetsPrivO {w : ℕ} {p : Program} {f ekz esec : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntrySecSlot ekz esec))
    (hekz : MeetsPrivO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hesec : MeetsPrivO w p esec (evalSecSlotSpec w) fun x _ => x.2.2.2.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (evalPoolEntrySecSlotSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kesec, hKesec⟩ := hesec
  exact MeetsPrivO.of_meetsPriv (evalPoolEntrySecSlot_meetsPriv hp hKekz hKesec)
    ⟨Kekz + 577 * Kesec + 140, fun _ => by dsimp only; omega⟩

theorem evalPoolEntrySecSlot_meets {w : ℕ} {p : Program} {f ekz esec Kekz Kesec : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntrySecSlot ekz esec))
    (hekz : Meets w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hesec : Meets w p esec ((evalSecSlotSpec w).withCost fun x _ =>
      Kesec * (x.2.2.2.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Kekz + 577 * Kesec + 140) :=
  meets_iff_omeets_none.mpr <| evalPoolEntrySecSlot_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hekz) (meets_iff_omeets_none.mp hesec)

theorem evalPoolEntrySecSlot_meetsO {w : ℕ} {p : Program} {f ekz esec : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntrySecSlot ekz esec))
    (hekz : MeetsO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hesec : MeetsO w p esec (evalSecSlotSpec w) fun x _ => x.2.2.2.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (evalPoolEntrySecSlotSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kesec, hKesec⟩ := hesec
  exact MeetsO.of_meets (evalPoolEntrySecSlot_meets hp hKekz hKesec)
    ⟨Kekz + 577 * Kesec + 140, fun _ => by dsimp only; omega⟩

/-- Insert entry `WBuf[wPos]` into `Arena[wNewPtr + slot]` during `INSERT_G` (`wPos < wNewInst`). -/
wram_def bgStepInsertElem (eps : ℕ) (buf, pPool, pWBuf, pArena) {
  pos := mem[buf + 20]
  e := mem[pWBuf + pos]
  ncap := mem[buf + 22]
  slot := eps(buf, pPool, pWBuf, buf + 2289, buf + 2313, pos, ncap)
  nptr := mem[buf + 23]
  cur := mem[pArena + nptr + slot]
  if cur == 0 {
    mem[pArena + nptr + slot] := e
    mem[buf + 20] := pos + 1
  } else {
    mem[buf + 26] := pos
    mem[buf + 20] := 0
    mem[buf + 15] := 4
  }
  return 0
}

def bgStepInsertElemSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, wg1, wg2, scr, pool, wBuf, arena) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pArena : ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      let pos := hdr.getD HDR_WPOS 0
      let ncap := hdr.getD HDR_WNEWCAP 0
      let nptr := hdr.getD HDR_WNEWPTR 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pArena] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        wg1.length = M ∧ wg2.length = M ∧ scr.length = 815 ∧
        Limbs bk wg1 ∧ Limbs bk wg2 ∧
        Nat.ofDigits (2 ^ bk) wg1 < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) wg2 < Nat.ofDigits (2 ^ bk) ps ∧
        1 ≤ ncap ∧ (4 * ncap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
        pos < wBuf.length ∧ pos + 1 < 2 ^ w ∧
        1 ≤ e ∧ 4 * e ≤ pool.length ∧ nptr + 4 * ncap ^ 2 ≤ arena.length ∧
        buf + OFF_FIXED ≤ 2 ^ w⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pWBuf wBuf * Assn.list pArena arena
  post := fun (hdr, a1s, a2s, ps, mus, wg1, wg2, _, pool, wBuf, arena) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pArena : ℕ) (scr' : List ℕ),
      let r := bgInsertElemPure hdr a1s a2s ps wg1 wg2 pool wBuf arena
      ⌜args = [buf, pPool, pWBuf, pArena] ∧ v = 0 ∧ scr'.length = 815⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pWBuf wBuf * Assn.list pArena r.2

private theorem bgStepInsertElem_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgStepInsertElem eps))
    (heps : OMeets (Oracle.priv isPriv) w p eps
      (((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgStepInsertElemSpec w).withCost fun _ _ => Keps + 120).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, wg1, wg2, scr, pool, wBuf, arena⟩
  simp only [bgStepInsertElemSpec, OFF_WG1, OFF_WG2] at *
  have hhdr_len : hdr.length = 32 := h.1
  sep_words
  set pos := hdr.getD HDR_WPOS 0
  set e0 := wBuf.getD pos 0
  set ncap := hdr.getD HDR_WNEWCAP 0
  set nptr := hdr.getD HDR_WNEWPTR 0
  have hwb_w : pWBuf + wBuf.length ≤ 2 ^ w :=
    ‹wBuf ≠ [] → pWBuf + wBuf.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have h4cap2_pos : 1 ≤ 4 * ncap ^ 2 := by nlinarith
  have harena_w : pArena + arena.length ≤ 2 ^ w :=
    ‹arena ≠ [] → pArena + arena.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hoff_lt : buf + 3200 ≤ 2 ^ w := ‹buf + OFF_FIXED ≤ 2 ^ w›
  have hpos_get : hdr[20]'(by omega) = pos := by
    unfold pos HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have he_get : wBuf[pos]'(by omega) = e0 := (List.getD_eq_getElem wBuf 0 (by omega)).symm
  have hncap_get : hdr[22]'(by omega) = ncap := by
    unfold ncap HDR_WNEWCAP; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hnptr_get : hdr[23]'(by omega) = nptr := by
    unfold nptr HDR_WNEWPTR; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- pos
  rw [hpos_get]
  sep_step -- e
  rw [he_get]
  sep_step -- ncap
  rw [hncap_get]
  sep_step -- slot := eps(...)
  have hslot_lt : slot < 4 * ncap ^ 2 := by
    rw [hslot]; unfold secSlotVal; exact Nat.mod_lt _ (by omega)
  sep_step -- nptr
  rw [hnptr_get]
  sep_step -- cur := mem[pArena + nptr + slot]
  have hcur_get : arena[nptr + slot]'(by omega) = arena.getD (nptr + slot) 0 :=
    (List.getD_eq_getElem arena 0 (by omega)).symm
  subst hcur; rw [hcur_get]
  sep_step -- if cur == 0
  · dsimp only [nptr] at hcond
    sep_run
    · dsimp only [bgInsertElemPure]; rw [← hslot]; simp only [eq_true hcond, ↓reduceIte]; rfl
    · dsimp only [bgInsertElemPure]; rw [← hslot]; simp only [eq_true hcond, ↓reduceIte]; rfl
  · have hne : ¬ arena.getD (hdr.getD HDR_WNEWPTR 0 + slot) 0 = 0 := by dsimp only [nptr] at hcond; omega
    sep_run
    · dsimp only [bgInsertElemPure]; rw [← hslot]; simp only [eq_false hne, ↓reduceIte]; rfl
    · dsimp only [bgInsertElemPure]; rw [← hslot]; simp only [eq_false hne, ↓reduceIte]

theorem bgStepInsertElem_meetsPriv {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgStepInsertElem eps))
    (heps : MeetsPriv w p eps ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps)) :
    MeetsPriv w p f ((bgStepInsertElemSpec w).withCost fun _ _ => Keps + 120) :=
  fun isPriv => bgStepInsertElem_omeets isPriv hp (heps isPriv)

theorem bgStepInsertElem_meetsPrivO {w : ℕ} {p : Program} {f eps : ℕ}
    (hp : p.procs[f]? = some (bgStepInsertElem eps))
    (heps : MeetsPrivO w p eps (evalPoolEntrySecSlotSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgStepInsertElemSpec w) fun _ _ => 1 := by
  obtain ⟨Keps, hKeps⟩ := heps
  exact MeetsPrivO.of_meetsPriv (bgStepInsertElem_meetsPriv hp hKeps)
    ⟨Keps + 120, fun _ => by dsimp only; omega⟩

theorem bgStepInsertElem_meets {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgStepInsertElem eps))
    (heps : Meets w p eps ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps)) :
    Meets w p f ((bgStepInsertElemSpec w).withCost fun _ _ => Keps + 120) :=
  meets_iff_omeets_none.mpr <| bgStepInsertElem_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp heps)

theorem bgStepInsertElem_meetsO {w : ℕ} {p : Program} {f eps : ℕ}
    (hp : p.procs[f]? = some (bgStepInsertElem eps))
    (heps : MeetsO w p eps (evalPoolEntrySecSlotSpec w) fun _ _ => 1) :
    MeetsO w p f (bgStepInsertElemSpec w) fun _ _ => 1 := by
  obtain ⟨Keps, hKeps⟩ := heps
  exact MeetsO.of_meets (bgStepInsertElem_meets hp hKeps) ⟨Keps + 120, fun _ => by dsimp only; omega⟩

/-- Pure state transition of `bgStepInsert` on `(hdr, woldg1, woldg2, marr, arena)`. -/
def bgInsertPure (hdr a1s a2s ps wg1 wg2 woldg1 woldg2 pool marr wBuf arena : List ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  if hdr.getD HDR_WPOS 0 < hdr.getD HDR_WNEWINST 0 then
    let r := bgInsertElemPure hdr a1s a2s ps wg1 wg2 pool wBuf arena
    (r.1, woldg1, woldg2, marr, r.2)
  else
    let r := bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr
    (r.1, r.2.1, r.2.2.1, r.2.2.2, arena)

/-- Execute one `INSERT_G` (`wState = 3`) step in `O(1)` time. -/
wram_def bgStepInsert (insElem inst : ℕ) (buf, pPool, pMeta, pWBuf, pArena) {
  pos := mem[buf + 20]
  ninst := mem[buf + 19]
  if pos < ninst {
    u := insElem(buf, pPool, pWBuf, pArena)
  } else {
    u := inst(buf, pMeta)
  }
  return 0
}

def bgStepInsertSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, wg1, wg2, woldg1, woldg2, scr, pool, marr, wBuf, arena) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pMeta : ℕ) (pWBuf : ℕ) (pArena : ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      let pos := hdr.getD HDR_WPOS 0
      let ninst := hdr.getD HDR_WNEWINST 0
      let bkt := hdr.getD HDR_WBKT 0
      let ncap := hdr.getD HDR_WNEWCAP 0
      let nptr := hdr.getD HDR_WNEWPTR 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pMeta, pWBuf, pArena] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        wg1.length = M ∧ wg2.length = M ∧ woldg1.length = M ∧ woldg2.length = M ∧
        scr.length = 815 ∧ buf + OFF_FIXED ≤ 2 ^ w ∧
        (pos < ninst →
          Limbs bk wg1 ∧ Limbs bk wg2 ∧
          Nat.ofDigits (2 ^ bk) wg1 < Nat.ofDigits (2 ^ bk) ps ∧
          Nat.ofDigits (2 ^ bk) wg2 < Nat.ofDigits (2 ^ bk) ps ∧
          1 ≤ ncap ∧ (4 * ncap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
          pos < wBuf.length ∧ pos + 1 < 2 ^ w ∧
          1 ≤ e ∧ 4 * e ≤ pool.length ∧ nptr + 4 * ncap ^ 2 ≤ arena.length) ∧
        (ninst ≤ pos → META_STRIDE * (bkt + 1) ≤ marr.length)⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_WOLDG1) woldg1 * Assn.list (buf + OFF_WOLDG2) woldg2 *
      Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pMeta marr * Assn.list pWBuf wBuf * Assn.list pArena arena
  post := fun (hdr, a1s, a2s, ps, mus, wg1, wg2, woldg1, woldg2, _, pool, marr, wBuf, arena) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pMeta : ℕ) (pWBuf : ℕ) (pArena : ℕ) (scr' : List ℕ),
      let r := bgInsertPure hdr a1s a2s ps wg1 wg2 woldg1 woldg2 pool marr wBuf arena
      ⌜args = [buf, pPool, pMeta, pWBuf, pArena] ∧ v = 0 ∧ scr'.length = 815⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_WOLDG1) r.2.1 * Assn.list (buf + OFF_WOLDG2) r.2.2.1 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pMeta r.2.2.2.1 * Assn.list pWBuf wBuf *
      Assn.list pArena r.2.2.2.2

private theorem bgStepInsert_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f insElem inst Kie Kin : ℕ}
    (hp : p.procs[f]? = some (bgStepInsert insElem inst))
    (hie : OMeets (Oracle.priv isPriv) w p insElem
      (((bgStepInsertElemSpec w).withCost fun _ _ => Kie).toOSpec Unit))
    (hin : OMeets (Oracle.priv isPriv) w p inst
      (((bgInstallBucketSpec w).withCost fun _ _ => Kin).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgStepInsertSpec w).withCost fun _ _ => Kie + Kin + 80).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, wg1, wg2, woldg1, woldg2, scr, pool, marr, wBuf, arena⟩
  have hhdr_len : hdr.length = 32 := h.1
  have hM3 : 3 ≤ hdr.getD HDR_M 0 := h.2.2.2.2.2.1
  have hM24 : hdr.getD HDR_M 0 ≤ 24 := h.2.2.2.2.2.2.1
  have hpos_get : hdr[20]'(by omega) = hdr.getD HDR_WPOS 0 := by
    unfold HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hninst_get : hdr[19]'(by omega) = hdr.getD HDR_WNEWINST 0 := by
    unfold HDR_WNEWINST; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- pos
  sep_step -- ninst
  rw [hpos_get, hninst_get]
  sep_step -- if pos < ninst
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h_7 hcond
    sep_step -- insElem(...)
    sep_run
    all_goals (dsimp only [bgInsertPure]; simp only [eq_true hcond, ↓reduceIte])
  · have hnlt : ¬ hdr.getD HDR_WPOS 0 < hdr.getD HDR_WNEWINST 0 := by omega
    have hmb_le : META_STRIDE * (hdr.getD HDR_WBKT 0 + 1) ≤ marr.length := h_8 (by omega)
    sep_step -- inst(...)
    sep_run
    all_goals (dsimp only [bgInsertPure]; simp only [eq_false hnlt, ↓reduceIte])

theorem bgStepInsert_meetsPriv {w : ℕ} {p : Program} {f insElem inst Kie Kin : ℕ}
    (hp : p.procs[f]? = some (bgStepInsert insElem inst))
    (hie : MeetsPriv w p insElem ((bgStepInsertElemSpec w).withCost fun _ _ => Kie))
    (hin : MeetsPriv w p inst ((bgInstallBucketSpec w).withCost fun _ _ => Kin)) :
    MeetsPriv w p f ((bgStepInsertSpec w).withCost fun _ _ => Kie + Kin + 80) :=
  fun isPriv => bgStepInsert_omeets isPriv hp (hie isPriv) (hin isPriv)

theorem bgStepInsert_meetsPrivO {w : ℕ} {p : Program} {f insElem inst : ℕ}
    (hp : p.procs[f]? = some (bgStepInsert insElem inst))
    (hie : MeetsPrivO w p insElem (bgStepInsertElemSpec w) fun _ _ => 1)
    (hin : MeetsPrivO w p inst (bgInstallBucketSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgStepInsertSpec w) fun _ _ => 1 := by
  obtain ⟨Kie, hKie⟩ := hie
  obtain ⟨Kin, hKin⟩ := hin
  exact MeetsPrivO.of_meetsPriv (bgStepInsert_meetsPriv hp hKie hKin)
    ⟨Kie + Kin + 80, fun _ => by dsimp only; omega⟩

theorem bgStepInsert_meets {w : ℕ} {p : Program} {f insElem inst Kie Kin : ℕ}
    (hp : p.procs[f]? = some (bgStepInsert insElem inst))
    (hie : Meets w p insElem ((bgStepInsertElemSpec w).withCost fun _ _ => Kie))
    (hin : Meets w p inst ((bgInstallBucketSpec w).withCost fun _ _ => Kin)) :
    Meets w p f ((bgStepInsertSpec w).withCost fun _ _ => Kie + Kin + 80) :=
  meets_iff_omeets_none.mpr <| bgStepInsert_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hie) (meets_iff_omeets_none.mp hin)

theorem bgStepInsert_meetsO {w : ℕ} {p : Program} {f insElem inst : ℕ}
    (hp : p.procs[f]? = some (bgStepInsert insElem inst))
    (hie : MeetsO w p insElem (bgStepInsertElemSpec w) fun _ _ => 1)
    (hin : MeetsO w p inst (bgInstallBucketSpec w) fun _ _ => 1) :
    MeetsO w p f (bgStepInsertSpec w) fun _ _ => 1 := by
  obtain ⟨Kie, hKie⟩ := hie
  obtain ⟨Kin, hKin⟩ := hin
  exact MeetsO.of_meets (bgStepInsert_meets hp hKie hKin)
    ⟨Kie + Kin + 80, fun _ => by dsimp only; omega⟩

/-! ### 5. `bgStepClear`: `CLEAR_G` (`wState = 4`) -/

/-- Pure state transition of `bgStepClear` on `(hdr, arena)`. -/
def bgClearPure (hdr a1s a2s ps wg1 wg2 pool wBuf arena : List ℕ) : List ℕ × List ℕ :=
  let pos := hdr.getD HDR_WPOS 0
  let ninst := hdr.getD HDR_WNEWINST 0
  if pos < ninst then
    let coll := hdr.getD HDR_WCOLL 0
    if pos < coll then
      let e := wBuf.getD pos 0
      let bk := hdr.getD HDR_BK 0
      let z := poolEntryZ hdr a1s a2s pool e
      let P := Nat.ofDigits (2 ^ bk) ps
      let ncap := hdr.getD HDR_WNEWCAP 0
      let nptr := hdr.getD HDR_WNEWPTR 0
      let slot := secSlotVal P (Nat.ofDigits (2 ^ bk) wg1) (Nat.ofDigits (2 ^ bk) wg2) z ncap
      (hdr.set HDR_WPOS (pos + 1), arena.set (nptr + slot) 0)
    else
      (hdr.set HDR_WPOS (pos + 1), arena)
  else
    (hdr.set HDR_WSTATE 2, arena)

/-- Execute one `CLEAR_G` (`wState = 4`) step in `O(1)` time. -/
wram_def bgStepClear (eps : ℕ) (buf, pPool, pWBuf, pArena) {
  pos := mem[buf + 20]
  ninst := mem[buf + 19]
  if pos < ninst {
    coll := mem[buf + 26]
    if pos < coll {
      ncap := mem[buf + 22]
      slot := eps(buf, pPool, pWBuf, buf + 2289, buf + 2313, pos, ncap)
      nptr := mem[buf + 23]
      mem[pArena + nptr + slot] := 0
    }
    mem[buf + 20] := pos + 1
  } else {
    mem[buf + 15] := 2
  }
  return 0
}

def bgStepClearSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, wg1, wg2, scr, pool, wBuf, arena) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pArena : ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      let pos := hdr.getD HDR_WPOS 0
      let ninst := hdr.getD HDR_WNEWINST 0
      let coll := hdr.getD HDR_WCOLL 0
      let ncap := hdr.getD HDR_WNEWCAP 0
      let nptr := hdr.getD HDR_WNEWPTR 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pArena] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        wg1.length = M ∧ wg2.length = M ∧ scr.length = 815 ∧ buf + OFF_FIXED ≤ 2 ^ w ∧
        (pos < ninst → pos + 1 < 2 ^ w ∧
          (pos < coll →
            Limbs bk wg1 ∧ Limbs bk wg2 ∧
            Nat.ofDigits (2 ^ bk) wg1 < Nat.ofDigits (2 ^ bk) ps ∧
            Nat.ofDigits (2 ^ bk) wg2 < Nat.ofDigits (2 ^ bk) ps ∧
            1 ≤ ncap ∧ (4 * ncap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
            pos < wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ pool.length ∧
            nptr + 4 * ncap ^ 2 ≤ arena.length))⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pWBuf wBuf * Assn.list pArena arena
  post := fun (hdr, a1s, a2s, ps, mus, wg1, wg2, _, pool, wBuf, arena) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pArena : ℕ) (scr' : List ℕ),
      let r := bgClearPure hdr a1s a2s ps wg1 wg2 pool wBuf arena
      ⌜args = [buf, pPool, pWBuf, pArena] ∧ v = 0 ∧ scr'.length = 815⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WG1) wg1 * Assn.list (buf + OFF_WG2) wg2 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pWBuf wBuf * Assn.list pArena r.2

private theorem bgStepClear_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgStepClear eps))
    (heps : OMeets (Oracle.priv isPriv) w p eps
      (((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgStepClearSpec w).withCost fun _ _ => Keps + 120).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, wg1, wg2, scr, pool, wBuf, arena⟩
  simp only [bgStepClearSpec, OFF_WG1, OFF_WG2] at *
  have hhdr_len : hdr.length = 32 := h.1
  sep_words
  set pos := hdr.getD HDR_WPOS 0
  set ninst := hdr.getD HDR_WNEWINST 0
  set coll := hdr.getD HDR_WCOLL 0
  set ncap := hdr.getD HDR_WNEWCAP 0
  set nptr := hdr.getD HDR_WNEWPTR 0
  have hoff_lt : buf + 3200 ≤ 2 ^ w := ‹buf + OFF_FIXED ≤ 2 ^ w›
  have hpos_get : hdr[20]'(by omega) = pos := by
    unfold pos HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hninst_get : hdr[19]'(by omega) = ninst := by
    unfold ninst HDR_WNEWINST; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hcoll_get : hdr[26]'(by omega) = coll := by
    unfold coll HDR_WCOLL; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- pos
  sep_step -- ninst
  rw [hpos_get, hninst_get]
  sep_step -- if pos < ninst
  · obtain ⟨hpos1_lt, hcoll_rest⟩ := h_5 hcond
    sep_step; sep_step -- coll := mem[buf + 26]
    rw [hcoll_get]
    sep_step; sep_step -- reassoc; if pos < coll
    · obtain ⟨hwg1_l, hwg2_l, hwg1_P, hwg2_P, hncap1, hncap_ov, hpos_wb, he1, he4, hna_le⟩ :=
        hcoll_rest hcond_1
      have h4cap2_pos : 1 ≤ 4 * ncap ^ 2 := by nlinarith
      have harena_w : pArena + arena.length ≤ 2 ^ w :=
        ‹arena ≠ [] → pArena + arena.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
      have hncap_get : hdr[22]'(by omega) = ncap := by
        unfold ncap HDR_WNEWCAP; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
      have hnptr_get : hdr[23]'(by omega) = nptr := by
        unfold nptr HDR_WNEWPTR; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
      sep_step; sep_step -- ncap
      rw [hncap_get]
      sep_step; sep_step -- slot := eps(...)
      have hslot_lt : slot < 4 * ncap ^ 2 := by
        rw [hslot]; unfold secSlotVal; exact Nat.mod_lt _ (by omega)
      sep_step; sep_step -- nptr
      rw [hnptr_get]
      dsimp only [pos, ninst, coll] at hcond hcond_1
      sep_run
      · dsimp only [bgClearPure]; simp only [eq_true hcond, eq_true hcond_1, ↓reduceIte]; rfl
      · dsimp only [bgClearPure]; rw [← hslot]; simp only [eq_true hcond, eq_true hcond_1, ↓reduceIte]; rfl
    · dsimp only [pos, ninst, coll] at hcond hcond_1
      have hncoll : ¬ hdr.getD HDR_WPOS 0 < hdr.getD HDR_WCOLL 0 := by omega
      sep_run
      · dsimp only [bgClearPure]; simp only [eq_true hcond, eq_false hncoll, ↓reduceIte]; rfl
      · dsimp only [bgClearPure]; simp only [eq_true hcond, eq_false hncoll, ↓reduceIte]
  · dsimp only [pos, ninst] at hcond
    have hnlt : ¬ hdr.getD HDR_WPOS 0 < hdr.getD HDR_WNEWINST 0 := by omega
    sep_run
    · dsimp only [bgClearPure]; simp only [eq_false hnlt, ↓reduceIte]; rfl
    · dsimp only [bgClearPure]; simp only [eq_false hnlt, ↓reduceIte]

theorem bgStepClear_meetsPriv {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgStepClear eps))
    (heps : MeetsPriv w p eps ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps)) :
    MeetsPriv w p f ((bgStepClearSpec w).withCost fun _ _ => Keps + 120) :=
  fun isPriv => bgStepClear_omeets isPriv hp (heps isPriv)

theorem bgStepClear_meetsPrivO {w : ℕ} {p : Program} {f eps : ℕ}
    (hp : p.procs[f]? = some (bgStepClear eps))
    (heps : MeetsPrivO w p eps (evalPoolEntrySecSlotSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgStepClearSpec w) fun _ _ => 1 := by
  obtain ⟨Keps, hKeps⟩ := heps
  exact MeetsPrivO.of_meetsPriv (bgStepClear_meetsPriv hp hKeps)
    ⟨Keps + 120, fun _ => by dsimp only; omega⟩

theorem bgStepClear_meets {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgStepClear eps))
    (heps : Meets w p eps ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps)) :
    Meets w p f ((bgStepClearSpec w).withCost fun _ _ => Keps + 120) :=
  meets_iff_omeets_none.mpr <| bgStepClear_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp heps)

theorem bgStepClear_meetsO {w : ℕ} {p : Program} {f eps : ℕ}
    (hp : p.procs[f]? = some (bgStepClear eps))
    (heps : MeetsO w p eps (evalPoolEntrySecSlotSpec w) fun _ _ => 1) :
    MeetsO w p f (bgStepClearSpec w) fun _ _ => 1 := by
  obtain ⟨Keps, hKeps⟩ := heps
  exact MeetsO.of_meets (bgStepClear_meets hp hKeps) ⟨Keps + 120, fun _ => by dsimp only; omega⟩

/-! ### 6. `COMMIT` (`wState = 5`): `bgCommitQDel`, `bgCommitOldClr`, `bgCommitFinish`, `bgStepCommit` -/

/-- Pure state transition of `bgCommitQDel` (`pos < batch` branch of `COMMIT`). -/
def bgCommitQDelPure (hdr a1s a2s ps : List ℕ) (hqCs : List (List ℕ))
    (pool qtab wBuf : List ℕ) : List ℕ × List ℕ :=
  let pos := hdr.getD HDR_WPOS 0
  let e := wBuf.getD pos 0
  let bk := hdr.getD HDR_BK 0
  let logk := hdr.getD HDR_LOGK 0
  let z := poolEntryZ hdr a1s a2s pool e
  let P := Nat.ofDigits (2 ^ bk) ps
  let bQ := hornerVal P z (hqCs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)
  (hdr.set HDR_WPOS (pos + 1), qTabDelAux qtab bQ dictBQ e)

/-- Shared `O(1)` helper: compute the overflow-table bucket `h_Q(z(WBuf[pos]))` for entry
`e := WBuf[pos]`. -/
wram_def evalPoolEntryQBucket (ekz epb : ℕ) (buf, pPool, pWBuf, pos) {
  e := mem[pWBuf + pos]
  e1 := 4 * (e - 1)
  k1 := mem[pPool + e1]
  k2 := mem[pPool + e1 + 1]
  bw := mem[buf + 1]
  logk := mem[buf + 5]
  bk := mem[buf + 7]
  q := mem[buf + 8]
  M := mem[buf + 9]
  ic := mem[buf + 10]
  u := ekz(buf + 32, buf + 80, buf + 2385, buf + 2433, k1, k2, bw, bk, q, M, ic)
  bQ := epb(buf + 1809, buf + 2385, buf + 128, buf + 152, buf + 2409, buf + 2433, 20, M, bk, logk)
  return bQ
}

def evalPoolEntryQBucketSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ) × List ℕ ×
      List ℕ × List ℕ × ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, hqCs, scr, pool, wBuf, pos) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pos] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        hqCs.length = 20 ∧
        (∀ c ∈ hqCs, c.length = M ∧ Limbs bk c ∧
          Nat.ofDigits (2 ^ bk) c < Nat.ofDigits (2 ^ bk) ps) ∧
        scr.length = 815 ∧ buf + OFF_FIXED ≤ 2 ^ w ∧
        pos < wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ pool.length⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_HQ) (coeffTable hqCs) * Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pWBuf wBuf
  post := fun (hdr, a1s, a2s, ps, mus, hqCs, _, pool, wBuf, pos) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (scr' : List ℕ),
      let bk := hdr.getD HDR_BK 0
      let logk := hdr.getD HDR_LOGK 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pos] ∧ scr'.length = 815 ∧
        v = hornerVal (Nat.ofDigits (2 ^ bk) ps) (poolEntryZ hdr a1s a2s pool e)
              (hqCs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_HQ) (coeffTable hqCs) * Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pWBuf wBuf

private theorem evalPoolEntryQBucket_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f ekz epb Kekz Kepb : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntryQBucket ekz epb))
    (hekz : OMeets (Oracle.priv isPriv) w p ekz
      (((evalKeyZSpec w).withCost fun _ _ => Kekz).toOSpec Unit))
    (hepb : OMeets (Oracle.priv isPriv) w p epb (((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalPoolEntryQBucketSpec w).withCost fun _ _ => Kekz + 12117 * Kepb + 140).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, hqCs, scr, pool, wBuf, pos⟩
  simp only [evalPoolEntryQBucketSpec, OFF_A1, OFF_A2, OFF_P, OFF_MU, OFF_HQ, OFF_SCRATCH, OFF_FIXED] at *
  obtain ⟨hhdr_len, ha1_len, ha2_len, hps_len, hmus_len, hM3, hM24,
    hps_lim, hmus_lim, hbk1, h2bkw, hbw1, h2bww, hbkbw, hw3bw,
    h2bk_lk, hlk_3bk, h2lk_w, hq_bM, _, hq24, h48bk, h6bw, h3200, hP_lo, h2q_P, hmu_val,
    hic_01, hic0, hic1⟩ := h
  dsimp only [HDR_SIZE] at hhdr_len
  sep_words
  set e0 := wBuf.getD pos 0
  set bw := hdr.getD HDR_BWORD 0
  set logk := hdr.getD HDR_LOGK 0
  set bk := hdr.getD HDR_BK 0
  set q := hdr.getD HDR_Q 0
  set M := hdr.getD HDR_M 0
  set ic := hdr.getD HDR_CASE 0
  have hpool_w : pPool + pool.length ≤ 2 ^ w :=
    ‹pool ≠ [] → pPool + pool.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hwb_w : pWBuf + wBuf.length ≤ 2 ^ w :=
    ‹wBuf ≠ [] → pWBuf + wBuf.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hoff_lt : buf + 3200 ≤ 2 ^ w := ‹buf + 3200 ≤ 2 ^ w›
  have he_get : wBuf[pos]'(by omega) = e0 := (List.getD_eq_getElem wBuf 0 (by omega)).symm
  have hk1_get : pool[4 * (e0 - 1)]'(by omega) = pool.getD (4 * (e0 - 1)) 0 :=
    (List.getD_eq_getElem pool 0 (by omega)).symm
  have hk2_get : pool[4 * (e0 - 1) + 1]'(by omega) = pool.getD (4 * (e0 - 1) + 1) 0 :=
    (List.getD_eq_getElem pool 0 (by omega)).symm
  have hbw_get : hdr[1]'(by omega) = bw := by
    unfold bw HDR_BWORD; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hlk_get : hdr[5]'(by omega) = logk := by
    unfold logk HDR_LOGK; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hbk_get : hdr[7]'(by omega) = bk := by
    unfold bk HDR_BK; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hq_get : hdr[8]'(by omega) = q := by
    unfold q HDR_Q; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hM_get : hdr[9]'(by omega) = M := by
    unfold M HDR_M; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hic_get : hdr[10]'(by omega) = ic := by
    unfold ic HDR_CASE; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_apply bg2_scr_split buf M scr hM24 h_3
  sep_step -- e
  rw [he_get]
  sep_step -- e1
  subst e1
  sep_step -- k1
  subst k1; rw [hk1_get]
  sep_step -- k2
  subst k2; rw [hk2_get]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- bw, logk, bk, q, M, ic
  rw [hbw_get, hlk_get, hbk_get, hq_get, hM_get, hic_get]
  have hq_take : q ≤ bk * (scr.take M).length := by
    rw [List.length_take, h_3, Nat.min_eq_left (by omega)]; exact hq_bM
  have hps_lo : (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps := by rw [hps_len]; exact hP_lo
  have hmu_eq : Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps := by
    rw [hps_len]; exact hmu_val
  sep_step -- ekz
  have hzs'_len : zs'.length = M := by
    rw [‹zs'.length = (scr.take M).length›]; simp; omega
  have htmps'_len : tmps'.length = 288 := ‹tmps'.length = 288›
  have hzs'_val : Nat.ofDigits (2 ^ bk) zs' = poolEntryZ hdr a1s a2s pool e0 :=
    ‹Nat.ofDigits (2 ^ bk) zs' = _›
  have hz_lt_P : Nat.ofDigits (2 ^ bk) zs' < Nat.ofDigits (2 ^ bk) ps :=
    lt_of_lt_of_le ‹Nat.ofDigits (2 ^ bk) zs' < 2 ^ q› h2q_P
  sep_apply dict_list_split (buf + 2433) (xs := tmps') (h := 8 * M + 4) (by omega)
  have h_2' : ∀ c ∈ hqCs, c.length = ps.length ∧ Limbs bk c ∧
      Nat.ofDigits (2 ^ bk) c < Nat.ofDigits (2 ^ bk) ps := by rw [hps_len]; exact h_2
  sep_step -- bQ := epb(...)
  have houts'_len : outs'.length = M := by rw [‹outs'.length = ps.length›, hps_len]
  have htmps1_len : tmps'_1.length = 8 * M + 4 := by
    rw [‹tmps'_1.length = 8 * ps.length + 4›, hps_len]
  obtain ⟨scrOut, hscr'_len, hrejoin⟩ := bg2_scr_rejoin buf M zs' outs' tmps'_1 tmps' scr
    hM24 h_3 hzs'_len houts'_len htmps1_len htmps'_len
  sep_apply hrejoin
  have hM2 : M ^ 2 ≤ 576 := by
    calc M ^ 2 = M * M := sq M
      _ ≤ 24 * 24 := Nat.mul_le_mul hM24 hM24
      _ = 576 := rfl
  sep_run
  all_goals first
    | (rw [hbQ, hzs'_val])
    | (rw [h_1, hps_len]; clear * - hM2; push_cast; nlinarith)

theorem evalPoolEntryQBucket_meetsPriv {w : ℕ} {p : Program} {f ekz epb Kekz Kepb : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntryQBucket ekz epb))
    (hekz : MeetsPriv w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hepb : MeetsPriv w p epb ((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))) :
    MeetsPriv w p f ((evalPoolEntryQBucketSpec w).withCost fun _ _ => Kekz + 12117 * Kepb + 140) :=
  fun isPriv => evalPoolEntryQBucket_omeets isPriv hp (hekz isPriv) (hepb isPriv)

theorem evalPoolEntryQBucket_meetsPrivO {w : ℕ} {p : Program} {f ekz epb : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntryQBucket ekz epb))
    (hekz : MeetsPrivO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hepb : MeetsPrivO w p epb (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)) :
    MeetsPrivO w p f (evalPoolEntryQBucketSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kepb, hKepb⟩ := hepb
  exact MeetsPrivO.of_meetsPriv (evalPoolEntryQBucket_meetsPriv hp hKekz hKepb)
    ⟨Kekz + 12117 * Kepb + 140, fun _ => by dsimp only; omega⟩

theorem evalPoolEntryQBucket_meets {w : ℕ} {p : Program} {f ekz epb Kekz Kepb : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntryQBucket ekz epb))
    (hekz : Meets w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hepb : Meets w p epb ((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))) :
    Meets w p f ((evalPoolEntryQBucketSpec w).withCost fun _ _ => Kekz + 12117 * Kepb + 140) :=
  meets_iff_omeets_none.mpr <| evalPoolEntryQBucket_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hekz) (meets_iff_omeets_none.mp hepb)

theorem evalPoolEntryQBucket_meetsO {w : ℕ} {p : Program} {f ekz epb : ℕ}
    (hp : p.procs[f]? = some (evalPoolEntryQBucket ekz epb))
    (hekz : MeetsO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hepb : MeetsO w p epb (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)) :
    MeetsO w p f (evalPoolEntryQBucketSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kepb, hKepb⟩ := hepb
  exact MeetsO.of_meets (evalPoolEntryQBucket_meets hp hKekz hKepb)
    ⟨Kekz + 12117 * Kepb + 140, fun _ => by dsimp only; omega⟩

/-- Delete `WBuf[wPos]` from `Q_tab` (for `wPos < wBatch`) and increment `wPos`. -/
wram_def bgCommitQDel (eqb qdel : ℕ) (buf, pPool, pQTab, pWBuf) {
  pos := mem[buf + 20]
  e := mem[pWBuf + pos]
  bQ := eqb(buf, pPool, pWBuf, pos)
  u := qdel(pQTab, bQ, e)
  mem[buf + 20] := pos + 1
  return 0
}

def bgCommitQDelSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ) × List ℕ ×
      List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, hqCs, scr, pool, qtab, wBuf) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pQTab : ℕ) (pWBuf : ℕ),
      let bk := hdr.getD HDR_BK 0
      let logk := hdr.getD HDR_LOGK 0
      let M := hdr.getD HDR_M 0
      let pos := hdr.getD HDR_WPOS 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pQTab, pWBuf] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        hqCs.length = 20 ∧
        (∀ c ∈ hqCs, c.length = M ∧ Limbs bk c ∧
          Nat.ofDigits (2 ^ bk) c < Nat.ofDigits (2 ^ bk) ps) ∧
        scr.length = 815 ∧ buf + OFF_FIXED ≤ 2 ^ w ∧
        pos < wBuf.length ∧ pos + 1 < 2 ^ w ∧
        1 ≤ e ∧ 4 * e ≤ pool.length ∧ dictBQ * 2 ^ (logk + 1) ≤ qtab.length⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_HQ) (coeffTable hqCs) * Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pQTab qtab * Assn.list pWBuf wBuf
  post := fun (hdr, a1s, a2s, ps, mus, hqCs, _, pool, qtab, wBuf) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pQTab : ℕ) (pWBuf : ℕ) (scr' : List ℕ),
      let r := bgCommitQDelPure hdr a1s a2s ps hqCs pool qtab wBuf
      ⌜args = [buf, pPool, pQTab, pWBuf] ∧ v = 0 ∧ scr'.length = 815⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_HQ) (coeffTable hqCs) * Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pQTab r.2 * Assn.list pWBuf wBuf

private theorem bgCommitQDel_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f eqb qdel Keqb Kqd : ℕ}
    (hp : p.procs[f]? = some (bgCommitQDel eqb qdel))
    (heqb : OMeets (Oracle.priv isPriv) w p eqb
      (((evalPoolEntryQBucketSpec w).withCost fun _ _ => Keqb).toOSpec Unit))
    (hqd : OMeets (Oracle.priv isPriv) w p qdel
      (((qTabDeleteSpec w).withCost fun _ _ => Kqd).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgCommitQDelSpec w).withCost fun _ _ => Keqb + Kqd + 100).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, hqCs, scr, pool, qtab, wBuf⟩
  have hhdr_len : hdr.length = 32 := h.1
  have h20_w : 20 < 2 ^ w := by
    have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  sep_words
  set pos := hdr.getD HDR_WPOS 0
  set e0 := wBuf.getD pos 0
  set logk := hdr.getD HDR_LOGK 0
  have hwb_w : pWBuf + wBuf.length ≤ 2 ^ w :=
    ‹wBuf ≠ [] → pWBuf + wBuf.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hpos_get : hdr[20]'(by omega) = pos := by
    unfold pos HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have he_get : wBuf[pos]'(by omega) = e0 := (List.getD_eq_getElem wBuf 0 (by omega)).symm
  sep_step -- pos
  rw [hpos_get]
  sep_step -- e
  rw [he_get]
  sep_step -- bQ := eqb(...)
  have hbQ_lt : bQ < 2 ^ (logk + 1) := by
    rw [hbQ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbQ_qtab : dictBQ * (bQ + 1) ≤ qtab.length := by
    have : dictBQ * (bQ + 1) ≤ dictBQ * 2 ^ (logk + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  sep_step -- qdel(pQTab, bQ, e)
  have hqt_eq : qTabDelAux qtab bQ dictBQ e0 =
      (bgCommitQDelPure hdr a1s a2s ps hqCs pool qtab wBuf).2 := by
    unfold bgCommitQDelPure; dsimp only
    rw [hbQ]
  rw [hqt_eq]
  sep_run

theorem bgCommitQDel_meetsPriv {w : ℕ} {p : Program} {f eqb qdel Keqb Kqd : ℕ}
    (hp : p.procs[f]? = some (bgCommitQDel eqb qdel))
    (heqb : MeetsPriv w p eqb ((evalPoolEntryQBucketSpec w).withCost fun _ _ => Keqb))
    (hqd : MeetsPriv w p qdel ((qTabDeleteSpec w).withCost fun _ _ => Kqd)) :
    MeetsPriv w p f ((bgCommitQDelSpec w).withCost fun _ _ => Keqb + Kqd + 100) :=
  fun isPriv => bgCommitQDel_omeets isPriv hp (heqb isPriv) (hqd isPriv)

theorem bgCommitQDel_meetsPrivO {w : ℕ} {p : Program} {f eqb qdel : ℕ}
    (hp : p.procs[f]? = some (bgCommitQDel eqb qdel))
    (heqb : MeetsPrivO w p eqb (evalPoolEntryQBucketSpec w) fun _ _ => 1)
    (hqd : MeetsPrivO w p qdel (qTabDeleteSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgCommitQDelSpec w) fun _ _ => 1 := by
  obtain ⟨Keqb, hKeqb⟩ := heqb
  obtain ⟨Kqd, hKqd⟩ := hqd
  exact MeetsPrivO.of_meetsPriv (bgCommitQDel_meetsPriv hp hKeqb hKqd)
    ⟨Keqb + Kqd + 100, fun _ => by dsimp only; omega⟩

theorem bgCommitQDel_meets {w : ℕ} {p : Program} {f eqb qdel Keqb Kqd : ℕ}
    (hp : p.procs[f]? = some (bgCommitQDel eqb qdel))
    (heqb : Meets w p eqb ((evalPoolEntryQBucketSpec w).withCost fun _ _ => Keqb))
    (hqd : Meets w p qdel ((qTabDeleteSpec w).withCost fun _ _ => Kqd)) :
    Meets w p f ((bgCommitQDelSpec w).withCost fun _ _ => Keqb + Kqd + 100) :=
  meets_iff_omeets_none.mpr <| bgCommitQDel_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp heqb) (meets_iff_omeets_none.mp hqd)

theorem bgCommitQDel_meetsO {w : ℕ} {p : Program} {f eqb qdel : ℕ}
    (hp : p.procs[f]? = some (bgCommitQDel eqb qdel))
    (heqb : MeetsO w p eqb (evalPoolEntryQBucketSpec w) fun _ _ => 1)
    (hqd : MeetsO w p qdel (qTabDeleteSpec w) fun _ _ => 1) :
    MeetsO w p f (bgCommitQDelSpec w) fun _ _ => 1 := by
  obtain ⟨Keqb, hKeqb⟩ := heqb
  obtain ⟨Kqd, hKqd⟩ := hqd
  exact MeetsO.of_meets (bgCommitQDel_meets hp hKeqb hKqd)
    ⟨Keqb + Kqd + 100, fun _ => by dsimp only; omega⟩

/-- Pure state transition of `bgCommitOldClr` (`batch ≤ pos < ninst` branch of `COMMIT`). -/
def bgCommitOldClrPure (hdr a1s a2s ps woldg1 woldg2 pool wBuf arena : List ℕ) :
    List ℕ × List ℕ :=
  let pos := hdr.getD HDR_WPOS 0
  let isswap := hdr.getD HDR_WISSWAP 0
  if isswap ≠ 0 then
    let e := wBuf.getD pos 0
    let bk := hdr.getD HDR_BK 0
    let z := poolEntryZ hdr a1s a2s pool e
    let P := Nat.ofDigits (2 ^ bk) ps
    let ocap := hdr.getD HDR_WOLDCAP 0
    let optr := hdr.getD HDR_WOLDPTR 0
    let slot := secSlotVal P (Nat.ofDigits (2 ^ bk) woldg1) (Nat.ofDigits (2 ^ bk) woldg2) z ocap
    (hdr.set HDR_WPOS (pos + 1), arena.set (optr + slot) 0)
  else
    (hdr.set HDR_WPOS (pos + 1), arena)

/-- Clear old-table slot of `WBuf[wPos]` when `wIsSwap ≠ 0` (`wBatch ≤ wPos < wNewInst`) and
increment `wPos`. -/
wram_def bgCommitOldClr (eps : ℕ) (buf, pPool, pWBuf, pArena) {
  pos := mem[buf + 20]
  isswap := mem[buf + 25]
  if isswap {
    ocap := mem[buf + 28]
    slot := eps(buf, pPool, pWBuf, buf + 2337, buf + 2361, pos, ocap)
    optr := mem[buf + 27]
    mem[pArena + optr + slot] := 0
  }
  mem[buf + 20] := pos + 1
  return 0
}

def bgCommitOldClrSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, woldg1, woldg2, scr, pool, wBuf, arena) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pArena : ℕ),
      let bk := hdr.getD HDR_BK 0
      let M := hdr.getD HDR_M 0
      let pos := hdr.getD HDR_WPOS 0
      let isswap := hdr.getD HDR_WISSWAP 0
      let ocap := hdr.getD HDR_WOLDCAP 0
      let optr := hdr.getD HDR_WOLDPTR 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pWBuf, pArena] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        woldg1.length = M ∧ woldg2.length = M ∧ scr.length = 815 ∧ buf + OFF_FIXED ≤ 2 ^ w ∧
        pos + 1 < 2 ^ w ∧
        (isswap ≠ 0 →
          Limbs bk woldg1 ∧ Limbs bk woldg2 ∧
          Nat.ofDigits (2 ^ bk) woldg1 < Nat.ofDigits (2 ^ bk) ps ∧
          Nat.ofDigits (2 ^ bk) woldg2 < Nat.ofDigits (2 ^ bk) ps ∧
          1 ≤ ocap ∧ (4 * ocap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
          pos < wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ pool.length ∧
          optr + 4 * ocap ^ 2 ≤ arena.length)⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WOLDG1) woldg1 * Assn.list (buf + OFF_WOLDG2) woldg2 *
      Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pWBuf wBuf * Assn.list pArena arena
  post := fun (hdr, a1s, a2s, ps, mus, woldg1, woldg2, _, pool, wBuf, arena) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pWBuf : ℕ) (pArena : ℕ) (scr' : List ℕ),
      let r := bgCommitOldClrPure hdr a1s a2s ps woldg1 woldg2 pool wBuf arena
      ⌜args = [buf, pPool, pWBuf, pArena] ∧ v = 0 ∧ scr'.length = 815⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_WOLDG1) woldg1 * Assn.list (buf + OFF_WOLDG2) woldg2 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pWBuf wBuf * Assn.list pArena r.2

private theorem bgCommitOldClr_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgCommitOldClr eps))
    (heps : OMeets (Oracle.priv isPriv) w p eps
      (((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgCommitOldClrSpec w).withCost fun _ _ => Keps + 120).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, woldg1, woldg2, scr, pool, wBuf, arena⟩
  simp only [bgCommitOldClrSpec, OFF_WOLDG1, OFF_WOLDG2] at *
  have hhdr_len : hdr.length = 32 := h.1
  sep_words
  set pos := hdr.getD HDR_WPOS 0
  set isswap := hdr.getD HDR_WISSWAP 0
  set ocap := hdr.getD HDR_WOLDCAP 0
  set optr := hdr.getD HDR_WOLDPTR 0
  have hoff_lt : buf + 3200 ≤ 2 ^ w := ‹buf + OFF_FIXED ≤ 2 ^ w›
  have hpos_get : hdr[20]'(by omega) = pos := by
    unfold pos HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hisswap_get : hdr[25]'(by omega) = isswap := by
    unfold isswap HDR_WISSWAP; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- pos
  sep_step -- isswap
  rw [hpos_get, hisswap_get]
  sep_step -- if isswap
  · obtain ⟨hwg1_l, hwg2_l, hwg1_P, hwg2_P, hocap1, hocap_ov, hpos_wb, he1, he4, hoa_le⟩ :=
      h_6 hcond
    have h4cap2_pos : 1 ≤ 4 * ocap ^ 2 := by nlinarith
    have harena_w : pArena + arena.length ≤ 2 ^ w :=
      ‹arena ≠ [] → pArena + arena.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
    have hocap_get : hdr[28]'(by omega) = ocap := by
      unfold ocap HDR_WOLDCAP; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
    have hoptr_get : hdr[27]'(by omega) = optr := by
      unfold optr HDR_WOLDPTR; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
    sep_step; sep_step -- ocap
    rw [hocap_get]
    sep_step; sep_step -- slot := eps(...)
    have hslot_lt : slot < 4 * ocap ^ 2 := by
      rw [hslot]; unfold secSlotVal; exact Nat.mod_lt _ (by omega)
    sep_step; sep_step -- optr
    rw [hoptr_get]
    dsimp only [isswap] at hcond
    sep_run
    · dsimp only [bgCommitOldClrPure]; simp only [eq_true hcond, ↓reduceIte]; rfl
    · dsimp only [bgCommitOldClrPure]; rw [← hslot]; simp only [eq_true hcond, ↓reduceIte]; rfl
  · have hnswap : ¬ hdr.getD HDR_WISSWAP 0 ≠ 0 := by dsimp only [isswap] at hcond; omega
    sep_run
    · dsimp only [bgCommitOldClrPure]; simp only [eq_false hnswap, ↓reduceIte]; rfl
    · dsimp only [bgCommitOldClrPure]; simp only [eq_false hnswap, ↓reduceIte]

theorem bgCommitOldClr_meetsPriv {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgCommitOldClr eps))
    (heps : MeetsPriv w p eps ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps)) :
    MeetsPriv w p f ((bgCommitOldClrSpec w).withCost fun _ _ => Keps + 120) :=
  fun isPriv => bgCommitOldClr_omeets isPriv hp (heps isPriv)

theorem bgCommitOldClr_meetsPrivO {w : ℕ} {p : Program} {f eps : ℕ}
    (hp : p.procs[f]? = some (bgCommitOldClr eps))
    (heps : MeetsPrivO w p eps (evalPoolEntrySecSlotSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgCommitOldClrSpec w) fun _ _ => 1 := by
  obtain ⟨Keps, hKeps⟩ := heps
  exact MeetsPrivO.of_meetsPriv (bgCommitOldClr_meetsPriv hp hKeps)
    ⟨Keps + 120, fun _ => by dsimp only; omega⟩

theorem bgCommitOldClr_meets {w : ℕ} {p : Program} {f eps Keps : ℕ}
    (hp : p.procs[f]? = some (bgCommitOldClr eps))
    (heps : Meets w p eps ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => Keps)) :
    Meets w p f ((bgCommitOldClrSpec w).withCost fun _ _ => Keps + 120) :=
  meets_iff_omeets_none.mpr <| bgCommitOldClr_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp heps)

theorem bgCommitOldClr_meetsO {w : ℕ} {p : Program} {f eps : ℕ}
    (hp : p.procs[f]? = some (bgCommitOldClr eps))
    (heps : MeetsO w p eps (evalPoolEntrySecSlotSpec w) fun _ _ => 1) :
    MeetsO w p f (bgCommitOldClrSpec w) fun _ _ => 1 := by
  obtain ⟨Keps, hKeps⟩ := heps
  exact MeetsO.of_meets (bgCommitOldClr_meets hp hKeps) ⟨Keps + 120, fun _ => by dsimp only; omega⟩

/-- Pure state transition of `bgCommitFinish` (`pos = ninst` branch of `COMMIT`). -/
def bgCommitFinishPure (hdr marr queue : List ℕ) : List ℕ × List ℕ × List ℕ :=
  let bkt := hdr.getD HDR_WBKT 0
  let mb := META_STRIDE * bkt
  let pend := marr.getD (mb + 5) 0
  if pend ≠ 0 then
    let qt := hdr.getD HDR_QTAIL 0
    ((hdr.set HDR_QTAIL (qt + 1)).set HDR_WSTATE 0, marr, queue.set qt bkt)
  else
    (hdr.set HDR_WSTATE 0, marr.set (mb + 6) 0, queue)

/-- Finish `COMMIT` (`wPos = wNewInst`): re-enqueue `wBkt` if `Meta[wBkt].pending > 0`,
otherwise clear `Meta[wBkt].inQueue := 0`, and return worker to `IDLE` (`wState = 0`). -/
wram_def bgCommitFinish (buf, pMeta, pQueue) {
  bkt := mem[buf + 16]
  mb := 64 * bkt
  pend := mem[pMeta + mb + 5]
  if pend {
    qt := mem[buf + 14]
    mem[pQueue + qt] := bkt
    mem[buf + 14] := qt + 1
  } else {
    mem[pMeta + mb + 6] := 0
  }
  mem[buf + 15] := 0
  return 0
}

def bgCommitFinishSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, marr, queue) args =>
    ⨆ (buf : ℕ) (pMeta : ℕ) (pQueue : ℕ),
      let bkt := hdr.getD HDR_WBKT 0
      let qt := hdr.getD HDR_QTAIL 0
      ⌜args = [buf, pMeta, pQueue] ∧ hdr.length = HDR_SIZE ∧ 64 < 2 ^ w ∧
        META_STRIDE * (bkt + 1) ≤ marr.length ∧
        (marr.getD (META_STRIDE * bkt + 5) 0 ≠ 0 → qt < queue.length ∧ qt + 1 < 2 ^ w)⌝ *
      Assn.list buf hdr * Assn.list pMeta marr * Assn.list pQueue queue
  post := fun (hdr, marr, queue) args v =>
    ⨆ (buf : ℕ) (pMeta : ℕ) (pQueue : ℕ),
      let r := bgCommitFinishPure hdr marr queue
      ⌜args = [buf, pMeta, pQueue] ∧ v = 0⌝ *
      Assn.list buf r.1 * Assn.list pMeta r.2.1 * Assn.list pQueue r.2.2

theorem bgCommitFinish_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCommitFinish) :
    MeetsPriv w p f ((bgCommitFinishSpec w).withCost fun _ _ => 120) := by
  intro isPriv
  sep_enter ⟨hdr, marr, queue⟩
  sep_words
  have hhdr_len : hdr.length = 32 := h
  have hhdr_w : buf + hdr.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  set bkt := hdr.getD HDR_WBKT 0
  set qt := hdr.getD HDR_QTAIL 0
  have hmb_le : 64 * (bkt + 1) ≤ marr.length := h_2
  have hm_w : pMeta + marr.length ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
  have h64b : 64 * bkt < 2 ^ w := by omega
  have hbkt_get : hdr[16]'(by omega) = bkt := by
    unfold bkt HDR_WBKT; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hpend_get : marr[64 * bkt + 5]'(by omega) = marr.getD (META_STRIDE * bkt + 5) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
  have hqt_get : hdr[14]'(by omega) = qt := by
    unfold qt HDR_QTAIL; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- bkt
  rw [hbkt_get]
  sep_step -- mb := 64 * bkt
  sep_step -- pend
  subst hpend; rw [hpend_get]
  sep_step -- if pend
  · obtain ⟨hqt_q, hqt1_w⟩ := h_3 hcond
    have hq_w : pQueue + queue.length ≤ 2 ^ w :=
      ‹queue ≠ [] → pQueue + queue.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
    sep_step; sep_step -- qt
    rw [hqt_get]
    dsimp only [bkt] at hcond
    sep_run
    all_goals (dsimp only [bgCommitFinishPure]; simp only [eq_true hcond, ↓reduceIte])
    all_goals rfl
  · have hnp : ¬ marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 5) 0 ≠ 0 := by
      dsimp only [bkt] at hcond; omega
    sep_run
    all_goals (dsimp only [bgCommitFinishPure]; simp only [eq_false hnp, ↓reduceIte])
    all_goals rfl

theorem bgCommitFinish_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCommitFinish) :
    MeetsPrivO w p f (bgCommitFinishSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (bgCommitFinish_meetsPriv hp) ⟨120, fun _ => by dsimp only; omega⟩

theorem bgCommitFinish_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCommitFinish) :
    Meets w p f ((bgCommitFinishSpec w).withCost fun _ _ => 120) :=
  (bgCommitFinish_meetsPriv hp).meets

theorem bgCommitFinish_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCommitFinish) :
    MeetsO w p f (bgCommitFinishSpec w) fun _ _ => 1 :=
  (bgCommitFinish_meetsPrivO hp).meetsO

/-- Pure state transition of `bgStepCommit` on `(hdr, marr, queue, qtab, arena)`. -/
def bgCommitPure (hdr a1s a2s ps : List ℕ) (hqCs : List (List ℕ))
    (woldg1 woldg2 pool marr queue qtab wBuf arena : List ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  let pos := hdr.getD HDR_WPOS 0
  let ninst := hdr.getD HDR_WNEWINST 0
  let batch := hdr.getD HDR_WBATCH 0
  if pos < ninst then
    if pos < batch then
      let r := bgCommitQDelPure hdr a1s a2s ps hqCs pool qtab wBuf
      (r.1, marr, queue, r.2, arena)
    else
      let r := bgCommitOldClrPure hdr a1s a2s ps woldg1 woldg2 pool wBuf arena
      (r.1, marr, queue, qtab, r.2)
  else
    let r := bgCommitFinishPure hdr marr queue
    (r.1, r.2.1, r.2.2, qtab, arena)

/-- Execute one `COMMIT` (`wState = 5`) step in `O(1)` time. -/
wram_def bgStepCommit (cqdel coclr cfin : ℕ) (buf, pPool, pMeta, pQueue, pQTab, pWBuf, pArena) {
  pos := mem[buf + 20]
  ninst := mem[buf + 19]
  if pos < ninst {
    batch := mem[buf + 17]
    if pos < batch {
      u := cqdel(buf, pPool, pQTab, pWBuf)
    } else {
      u := coclr(buf, pPool, pWBuf, pArena)
    }
  } else {
    u := cfin(buf, pMeta, pQueue)
  }
  return 0
}

def bgStepCommitSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ) ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, a1s, a2s, ps, mus, hqCs, woldg1, woldg2, scr,
              pool, marr, queue, qtab, wBuf, arena) args =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pMeta : ℕ) (pQueue : ℕ) (pQTab : ℕ) (pWBuf : ℕ) (pArena : ℕ),
      let bk := hdr.getD HDR_BK 0
      let logk := hdr.getD HDR_LOGK 0
      let M := hdr.getD HDR_M 0
      let pos := hdr.getD HDR_WPOS 0
      let ninst := hdr.getD HDR_WNEWINST 0
      let batch := hdr.getD HDR_WBATCH 0
      let bkt := hdr.getD HDR_WBKT 0
      let qt := hdr.getD HDR_QTAIL 0
      let isswap := hdr.getD HDR_WISSWAP 0
      let ocap := hdr.getD HDR_WOLDCAP 0
      let optr := hdr.getD HDR_WOLDPTR 0
      let e := wBuf.getD pos 0
      ⌜args = [buf, pPool, pMeta, pQueue, pQTab, pWBuf, pArena] ∧
        DictHashValid w hdr a1s a2s ps mus ∧
        hqCs.length = 20 ∧
        (∀ c ∈ hqCs, c.length = M ∧ Limbs bk c ∧
          Nat.ofDigits (2 ^ bk) c < Nat.ofDigits (2 ^ bk) ps) ∧
        woldg1.length = M ∧ woldg2.length = M ∧ scr.length = 815 ∧ buf + OFF_FIXED ≤ 2 ^ w ∧
        (pos < ninst → pos + 1 < 2 ^ w ∧
          (pos < batch →
            pos < wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ pool.length ∧
            dictBQ * 2 ^ (logk + 1) ≤ qtab.length) ∧
          (batch ≤ pos → isswap ≠ 0 →
            Limbs bk woldg1 ∧ Limbs bk woldg2 ∧
            Nat.ofDigits (2 ^ bk) woldg1 < Nat.ofDigits (2 ^ bk) ps ∧
            Nat.ofDigits (2 ^ bk) woldg2 < Nat.ofDigits (2 ^ bk) ps ∧
            1 ≤ ocap ∧ (4 * ocap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
            pos < wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ pool.length ∧
            optr + 4 * ocap ^ 2 ≤ arena.length)) ∧
        (ninst ≤ pos →
          META_STRIDE * (bkt + 1) ≤ marr.length ∧
          (marr.getD (META_STRIDE * bkt + 5) 0 ≠ 0 → qt < queue.length ∧ qt + 1 < 2 ^ w))⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_HQ) (coeffTable hqCs) *
      Assn.list (buf + OFF_WOLDG1) woldg1 * Assn.list (buf + OFF_WOLDG2) woldg2 *
      Assn.list (buf + OFF_SCRATCH) scr *
      Assn.list pPool pool * Assn.list pMeta marr * Assn.list pQueue queue *
      Assn.list pQTab qtab * Assn.list pWBuf wBuf * Assn.list pArena arena
  post := fun (hdr, a1s, a2s, ps, mus, hqCs, woldg1, woldg2, _,
               pool, marr, queue, qtab, wBuf, arena) args v =>
    ⨆ (buf : ℕ) (pPool : ℕ) (pMeta : ℕ) (pQueue : ℕ) (pQTab : ℕ) (pWBuf : ℕ) (pArena : ℕ)
      (scr' : List ℕ),
      let r := bgCommitPure hdr a1s a2s ps hqCs woldg1 woldg2 pool marr queue qtab wBuf arena
      ⌜args = [buf, pPool, pMeta, pQueue, pQTab, pWBuf, pArena] ∧ v = 0 ∧ scr'.length = 815⌝ *
      Assn.list buf r.1 * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s *
      Assn.list (buf + OFF_P) ps * Assn.list (buf + OFF_MU) mus *
      Assn.list (buf + OFF_HQ) (coeffTable hqCs) *
      Assn.list (buf + OFF_WOLDG1) woldg1 * Assn.list (buf + OFF_WOLDG2) woldg2 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list pPool pool * Assn.list pMeta r.2.1 * Assn.list pQueue r.2.2.1 *
      Assn.list pQTab r.2.2.2.1 * Assn.list pWBuf wBuf * Assn.list pArena r.2.2.2.2

private theorem bgStepCommit_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f cqdel coclr cfin Kqd Koc Kfn : ℕ}
    (hp : p.procs[f]? = some (bgStepCommit cqdel coclr cfin))
    (hqd : OMeets (Oracle.priv isPriv) w p cqdel
      (((bgCommitQDelSpec w).withCost fun _ _ => Kqd).toOSpec Unit))
    (hoc : OMeets (Oracle.priv isPriv) w p coclr
      (((bgCommitOldClrSpec w).withCost fun _ _ => Koc).toOSpec Unit))
    (hfn : OMeets (Oracle.priv isPriv) w p cfin
      (((bgCommitFinishSpec w).withCost fun _ _ => Kfn).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgStepCommitSpec w).withCost fun _ _ => Kqd + Koc + Kfn + 90).toOSpec Unit) := by
  sep_enter ⟨hdr, a1s, a2s, ps, mus, hqCs, woldg1, woldg2, scr,
             pool, marr, queue, qtab, wBuf, arena⟩
  have hhdr_len : hdr.length = 32 := h.1
  have h64_w : 64 < 2 ^ w := by
    have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hpos_get : hdr[20]'(by omega) = hdr.getD HDR_WPOS 0 := by
    unfold HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hninst_get : hdr[19]'(by omega) = hdr.getD HDR_WNEWINST 0 := by
    unfold HDR_WNEWINST; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hbatch_get : hdr[17]'(by omega) = hdr.getD HDR_WBATCH 0 := by
    unfold HDR_WBATCH; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- pos
  sep_step -- ninst
  rw [hpos_get, hninst_get]
  sep_step -- if pos < ninst
  · obtain ⟨hpos1, hlt_b, hge_b⟩ := h_7 hcond
    sep_step; sep_step -- batch := mem[buf + 17]
    rw [hbatch_get]
    sep_step -- if pos < batch
    · obtain ⟨_, _, _, _⟩ := hlt_b hcond_1
      sep_step -- cqdel(...)
      sep_run
      all_goals (dsimp only [bgCommitPure]; simp only [eq_true hcond, eq_true hcond_1, ↓reduceIte])
    · have hnb : ¬ hdr.getD HDR_WPOS 0 < hdr.getD HDR_WBATCH 0 := by omega
      have hge_b' := hge_b (by omega)
      sep_step -- coclr(...)
      sep_run
      all_goals (dsimp only [bgCommitPure]; simp only [eq_true hcond, eq_false hnb, ↓reduceIte])
  · have hnlt : ¬ hdr.getD HDR_WPOS 0 < hdr.getD HDR_WNEWINST 0 := by omega
    obtain ⟨hmb_le, hqt_rest⟩ := h_8 (by omega)
    sep_step -- cfin(...)
    sep_run
    all_goals (dsimp only [bgCommitPure]; simp only [eq_false hnlt, ↓reduceIte])

theorem bgStepCommit_meetsPriv {w : ℕ} {p : Program} {f cqdel coclr cfin Kqd Koc Kfn : ℕ}
    (hp : p.procs[f]? = some (bgStepCommit cqdel coclr cfin))
    (hqd : MeetsPriv w p cqdel ((bgCommitQDelSpec w).withCost fun _ _ => Kqd))
    (hoc : MeetsPriv w p coclr ((bgCommitOldClrSpec w).withCost fun _ _ => Koc))
    (hfn : MeetsPriv w p cfin ((bgCommitFinishSpec w).withCost fun _ _ => Kfn)) :
    MeetsPriv w p f ((bgStepCommitSpec w).withCost fun _ _ => Kqd + Koc + Kfn + 90) :=
  fun isPriv => bgStepCommit_omeets isPriv hp (hqd isPriv) (hoc isPriv) (hfn isPriv)

theorem bgStepCommit_meetsPrivO {w : ℕ} {p : Program} {f cqdel coclr cfin : ℕ}
    (hp : p.procs[f]? = some (bgStepCommit cqdel coclr cfin))
    (hqd : MeetsPrivO w p cqdel (bgCommitQDelSpec w) fun _ _ => 1)
    (hoc : MeetsPrivO w p coclr (bgCommitOldClrSpec w) fun _ _ => 1)
    (hfn : MeetsPrivO w p cfin (bgCommitFinishSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgStepCommitSpec w) fun _ _ => 1 := by
  obtain ⟨Kqd, hKqd⟩ := hqd
  obtain ⟨Koc, hKoc⟩ := hoc
  obtain ⟨Kfn, hKfn⟩ := hfn
  exact MeetsPrivO.of_meetsPriv (bgStepCommit_meetsPriv hp hKqd hKoc hKfn)
    ⟨Kqd + Koc + Kfn + 90, fun _ => by dsimp only; omega⟩

theorem bgStepCommit_meets {w : ℕ} {p : Program} {f cqdel coclr cfin Kqd Koc Kfn : ℕ}
    (hp : p.procs[f]? = some (bgStepCommit cqdel coclr cfin))
    (hqd : Meets w p cqdel ((bgCommitQDelSpec w).withCost fun _ _ => Kqd))
    (hoc : Meets w p coclr ((bgCommitOldClrSpec w).withCost fun _ _ => Koc))
    (hfn : Meets w p cfin ((bgCommitFinishSpec w).withCost fun _ _ => Kfn)) :
    Meets w p f ((bgStepCommitSpec w).withCost fun _ _ => Kqd + Koc + Kfn + 90) :=
  meets_iff_omeets_none.mpr <| bgStepCommit_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hqd) (meets_iff_omeets_none.mp hoc)
    (meets_iff_omeets_none.mp hfn)

theorem bgStepCommit_meetsO {w : ℕ} {p : Program} {f cqdel coclr cfin : ℕ}
    (hp : p.procs[f]? = some (bgStepCommit cqdel coclr cfin))
    (hqd : MeetsO w p cqdel (bgCommitQDelSpec w) fun _ _ => 1)
    (hoc : MeetsO w p coclr (bgCommitOldClrSpec w) fun _ _ => 1)
    (hfn : MeetsO w p cfin (bgCommitFinishSpec w) fun _ _ => 1) :
    MeetsO w p f (bgStepCommitSpec w) fun _ _ => 1 := by
  obtain ⟨Kqd, hKqd⟩ := hqd
  obtain ⟨Koc, hKoc⟩ := hoc
  obtain ⟨Kfn, hKfn⟩ := hfn
  exact MeetsO.of_meets (bgStepCommit_meets hp hKqd hKoc hKfn)
    ⟨Kqd + Koc + Kfn + 90, fun _ => by dsimp only; omega⟩

/-- Module packaging the `PICK_G`, `INSERT_G`, `CLEAR_G`, and `COMMIT` background worker
procedures (callers before callees). -/
def dictBg2Mod : Module String :=
  ⟨[("bgStepPick", fun idx => bgStepPick (idx "pickSecParams")),
    ("bgStepInsert", fun idx => bgStepInsert (idx "bgStepInsertElem") (idx "bgInstallBucket")),
    ("bgStepInsertElem", fun idx => bgStepInsertElem (idx "evalPoolEntrySecSlot")),
    ("bgInstallBucket", fun idx => bgInstallBucket (idx "copy")),
    ("bgStepClear", fun idx => bgStepClear (idx "evalPoolEntrySecSlot")),
    ("bgStepCommit", fun idx => bgStepCommit (idx "bgCommitQDel") (idx "bgCommitOldClr")
      (idx "bgCommitFinish")),
    ("bgCommitQDel", fun idx => bgCommitQDel (idx "evalPoolEntryQBucket") (idx "qTabDelete")),
    ("bgCommitOldClr", fun idx => bgCommitOldClr (idx "evalPoolEntrySecSlot")),
    ("bgCommitFinish", fun _ => bgCommitFinish),
    ("evalPoolEntrySecSlot", fun idx => evalPoolEntrySecSlot (idx "evalKeyZ") (idx "evalSecSlot")),
    ("evalPoolEntryQBucket", fun idx => evalPoolEntryQBucket (idx "evalKeyZ") (idx "evalPolyBucket"))]⟩

end Vizing.Dict
