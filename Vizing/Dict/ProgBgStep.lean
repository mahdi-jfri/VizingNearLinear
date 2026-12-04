module

public import Vizing.Dict.ProgOps
import Mathlib.Tactic

/-!
# Key bucket evaluation and unified background worker step (`ProgBgStep`)

Defines and verifies:
1. `evalKeyBuckets`: `O(1)` computation of both primary bucket `b = h(k1, k2)` (returned) and
   overflow bucket `bQ = h_Q(k1, k2)` (stored in spare header slot `HDR_TMPBQ = 31`).
2. `bgStep`: `O(1)` unified background worker step dispatching on `wState ∈ {0..5}` to
   `bgStepIdle`, `bgStepCopy`, `bgStepPick`, `bgStepInsert`, `bgStepClear`, and `bgStepCommit`
   on a `DictBigState`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. Spare header slot and `DictBigState` worker-parameter slices -/

/-- Spare header word (`31`) used by `evalKeyBuckets` to return `bQ = h_Q(k1, k2)`. -/
def HDR_TMPBQ : ℕ := 31

/-- Active worker `g1` limbs (`M` words). -/
def DictBigState.wg1 (st : DictBigState) : List ℕ := st.wg1Buf.take (st.hdr.getD HDR_M 0)

/-- Active worker `g2` limbs (`M` words). -/
def DictBigState.wg2 (st : DictBigState) : List ℕ := st.wg2Buf.take (st.hdr.getD HDR_M 0)

/-- Active saved old `g1` limbs (`M` words). -/
def DictBigState.woldg1 (st : DictBigState) : List ℕ := st.woldg1Buf.take (st.hdr.getD HDR_M 0)

/-- Active saved old `g2` limbs (`M` words). -/
def DictBigState.woldg2 (st : DictBigState) : List ℕ := st.woldg2Buf.take (st.hdr.getD HDR_M 0)

/-! ### 2. `evalKeyBuckets`: compute `(b, bQ)` in `O(1)` time -/

/-- Pure primary bucket `h(k1, k2)` for a `DictBigState`. -/
def evalKeyBucketH (st : DictBigState) (k1 k2 : ℕ) : ℕ :=
  let bw := st.hdr.getD HDR_BWORD 0
  let logk := st.hdr.getD HDR_LOGK 0
  let bk := st.hdr.getD HDR_BK 0
  let q := st.hdr.getD HDR_Q 0
  let ic := st.hdr.getD HDR_CASE 0
  let z := evalKeyZVal bw bk q ic st.a1s st.a2s k1 k2
  let P := Nat.ofDigits (2 ^ bk) st.ps
  hornerVal P z (st.hCoeffs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)

/-- Pure overflow bucket `h_Q(k1, k2)` for a `DictBigState`. -/
def evalKeyBucketQ (st : DictBigState) (k1 k2 : ℕ) : ℕ :=
  let bw := st.hdr.getD HDR_BWORD 0
  let logk := st.hdr.getD HDR_LOGK 0
  let bk := st.hdr.getD HDR_BK 0
  let q := st.hdr.getD HDR_Q 0
  let ic := st.hdr.getD HDR_CASE 0
  let z := evalKeyZVal bw bk q ic st.a1s st.a2s k1 k2
  let P := Nat.ofDigits (2 ^ bk) st.ps
  hornerVal P z (st.hqCoeffs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)

/-- Evaluate `b = h(k1, k2)` and `bQ = h_Q(k1, k2)`, storing `bQ` in `mem[buf + 31]` and
returning `b`. Runs in `O(1)` time. -/
wram_def evalKeyBuckets (ekz epb : ℕ) (buf, k1, k2) {
  bw := mem[buf + 1]
  logk := mem[buf + 5]
  bk := mem[buf + 7]
  q := mem[buf + 8]
  M := mem[buf + 9]
  ic := mem[buf + 10]
  u := ekz(buf + 32, buf + 80, buf + 2385, buf + 2433, k1, k2, bw, bk, q, M, ic)
  b := epb(buf + 177, buf + 2385, buf + 128, buf + 152, buf + 2409, buf + 2433, 68, M, bk, logk)
  bQ := epb(buf + 1809, buf + 2385, buf + 128, buf + 152, buf + 2409, buf + 2433, 20, M, bk, logk)
  mem[buf + 31] := bQ
  return b
}

/-- Precondition on `DictBigState` for `evalKeyBuckets`. -/
def EvalKeyBucketsPre (w : ℕ) (st : DictBigState) : Prop :=
  st.hdr.length = 32 ∧ st.a1s.length = 48 ∧ st.a2s.length = 48 ∧
  st.pBuf.length = 24 ∧ st.muBuf.length = 25 ∧ st.hBuf.length = 1632 ∧
  st.hqBuf.length = 480 ∧ st.wg1Buf.length = 24 ∧ st.wg2Buf.length = 24 ∧
  st.woldg1Buf.length = 24 ∧ st.woldg2Buf.length = 24 ∧ st.scr.length = 815 ∧
  DictHashValid w st.hdr st.a1s st.a2s st.ps st.mus ∧
  (∀ c ∈ st.hCoeffs, c.length = st.hdr.getD HDR_M 0 ∧
    Limbs (st.hdr.getD HDR_BK 0) c ∧
    Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) c < Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps) ∧
  (∀ c ∈ st.hqCoeffs, c.length = st.hdr.getD HDR_M 0 ∧
    Limbs (st.hdr.getD HDR_BK 0) c ∧
    Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) c < Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps)

def evalKeyBucketsSpec (w : ℕ) : Spec (DictBigState × ℕ × ℕ) where
  pre := fun (st, k1, k2) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k1, k2] ∧ EvalKeyBucketsPre w st ∧ buf + OFF_FIXED ≤ 2 ^ w⌝ *
      st.fixedAssn buf
  post := fun (st, k1, k2) args v =>
    ⨆ (buf : ℕ) (scr' : List ℕ),
      ⌜args = [buf, k1, k2] ∧ scr'.length = 815 ∧
        v = evalKeyBucketH st k1 k2⌝ *
      ({ st with hdr := st.hdr.set HDR_TMPBQ (evalKeyBucketQ st k1 k2), scr := scr' } :
        DictBigState).fixedAssn buf

private lemma evalKeyBuckets_scr_rejoin (buf M : ℕ) (zs outs tmps tmps0 scr : List ℕ)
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
  calc _ = Assn.list (buf + 2385) zs * Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
            Assn.list (buf + 2409) outs *
            Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
            ((Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4))) *
             Assn.list (buf + 2433 + 288) (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288)) := by ac_rfl
    _ = Assn.list (buf + 2385) zs * Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
          Assn.list (buf + 2409) outs *
          (Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
           Assn.list (buf + 2433) sTail) := by rw [h1, h2]; ac_rfl
    _ = Assn.list (buf + 2385) zs * (Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
          (Assn.list (buf + 2409) outs *
           Assn.list (buf + 2409 + M) (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail))) := by
        rw [h3]; ac_rfl
    _ = Assn.list (buf + 2385) (zs ++ ((scr.drop M).take (24 - M) ++ sMid)) := by rw [h4, h5, h6]

private def ekbFrame (buf M0 : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + 128 + M0) (st.pBuf.drop M0) *
  Assn.list (buf + 152 + (M0 + 1)) (st.muBuf.drop (M0 + 1)) *
  Assn.list (buf + 177 + 68 * M0) (st.hBuf.drop (68 * M0)) *
  Assn.list (buf + 1809 + 20 * M0) (st.hqBuf.drop (20 * M0)) *
  Assn.list (buf + 2289) st.wg1Buf * Assn.list (buf + 2313) st.wg2Buf *
  Assn.list (buf + 2337) st.woldg1Buf * Assn.list (buf + 2361) st.woldg2Buf *
  Assn.list (buf + 2385 + M0) ((st.scr.drop M0).take (24 - M0)) *
  Assn.list (buf + 2409 + M0) ((((st.scr.drop M0).drop (24 - M0)).drop M0).take (24 - M0)) *
  Assn.list (buf + 2433 + 288)
    (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).drop 288)

private lemma evalKeyBuckets_split (buf M0 : ℕ) (st : DictBigState)
    (hM0 : M0 = st.hdr.getD HDR_M 0) (hM24 : M0 ≤ 24)
    (hp : st.pBuf.length = 24) (hmu : st.muBuf.length = 25)
    (hh : st.hBuf.length = 1632) (hhq : st.hqBuf.length = 480) (hscr : st.scr.length = 815) :
    st.fixedAssn buf =
    Assn.list buf st.hdr * Assn.list (buf + 32) st.a1s * Assn.list (buf + 80) st.a2s *
      Assn.list (buf + 128) st.ps * Assn.list (buf + 152) st.mus *
      Assn.list (buf + 177) (coeffTable st.hCoeffs) *
      Assn.list (buf + 1809) (coeffTable st.hqCoeffs) *
      Assn.list (buf + 2385) (st.scr.take M0) *
      Assn.list (buf + 2409) (((st.scr.drop M0).drop (24 - M0)).take M0) *
      Assn.list (buf + 2433) (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).take 288) *
      ekbFrame buf M0 st := by
  have h2409 : buf + 2385 + M0 + (24 - M0) = buf + 2409 := by omega
  have h2433 : buf + 2409 + M0 + (24 - M0) = buf + 2433 := by omega
  have hM0' : st.hdr[HDR_M]?.getD 0 = M0 := by
    simpa [List.getD_eq_getElem?_getD] using hM0.symm
  have hh_ct : st.hBuf.take (68 * M0) = coeffTable st.hCoeffs := by
    have := coeffTable_listChunks (xs := st.hBuf) (d := dictD) (M := M0) (by unfold dictD; omega)
    simpa [DictBigState.hCoeffs, dictD, hM0'] using this.symm
  have hhq_ct : st.hqBuf.take (20 * M0) = coeffTable st.hqCoeffs := by
    have := coeffTable_listChunks (xs := st.hqBuf) (d := dictDQ) (M := M0) (by unfold dictDQ; omega)
    simpa [DictBigState.hqCoeffs, dictDQ, hM0'] using this.symm
  have hps_eq : st.pBuf.take M0 = st.ps := by simp [DictBigState.ps, hM0]
  have hmus_eq : st.muBuf.take (M0 + 1) = st.mus := by simp [DictBigState.mus, hM0]
  unfold DictBigState.fixedAssn ekbFrame
    OFF_A1 OFF_A2 OFF_P OFF_MU OFF_H OFF_HQ OFF_WG1 OFF_WG2 OFF_WOLDG1 OFF_WOLDG2 OFF_SCRATCH
  rw [dict_list_split (buf + 128) (xs := st.pBuf) (h := M0) (by omega), hps_eq,
    dict_list_split (buf + 152) (xs := st.muBuf) (h := M0 + 1) (by omega), hmus_eq,
    dict_list_split (buf + 177) (xs := st.hBuf) (h := 68 * M0) (by omega), hh_ct,
    dict_list_split (buf + 1809) (xs := st.hqBuf) (h := 20 * M0) (by omega), hhq_ct,
    dict_list_split (buf + 2385) (xs := st.scr) (h := M0) (by omega),
    dict_list_split (buf + 2385 + M0) (xs := st.scr.drop M0) (h := 24 - M0) (by simp [hscr]; omega),
    h2409,
    dict_list_split (buf + 2409) (xs := (st.scr.drop M0).drop (24 - M0)) (h := M0) (by simp [hscr]; omega),
    dict_list_split (buf + 2409 + M0) (xs := ((st.scr.drop M0).drop (24 - M0)).drop M0) (h := 24 - M0) (by simp [hscr]; omega),
    h2433,
    dict_list_split (buf + 2433) (xs := (((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)) (h := 288) (by simp [hscr]; omega)]
  ac_rfl

private lemma evalKeyBuckets_rejoin_fixedAssn (buf M0 bQ : ℕ) (st : DictBigState)
    (zs outs tmps tmps0 : List ℕ)
    (hM0 : M0 = st.hdr.getD HDR_M 0) (hM24 : M0 ≤ 24)
    (hpBuf : st.pBuf.length = 24) (hmuBuf : st.muBuf.length = 25)
    (hhBuf : st.hBuf.length = 1632) (hhqBuf : st.hqBuf.length = 480)
    (hscr : st.scr.length = 815)
    (hzs : zs.length = M0) (houts : outs.length = M0)
    (htmps : tmps.length = 8 * M0 + 4) (htmps0 : tmps0.length = 288) :
    ∃ scrOut : List ℕ, scrOut.length = 815 ∧
      Assn.list buf (st.hdr.set 31 bQ) * Assn.list (buf + 32) st.a1s *
      Assn.list (buf + 80) st.a2s *
      Assn.list (buf + 128) st.ps * Assn.list (buf + 152) st.mus *
      Assn.list (buf + 177) (coeffTable st.hCoeffs) *
      Assn.list (buf + 1809) (coeffTable st.hqCoeffs) *
      Assn.list (buf + 2385) zs * Assn.list (buf + 2409) outs *
      Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M0 + 4)) (tmps0.drop (8 * M0 + 4)) *
      ekbFrame buf M0 st =
      ({ st with hdr := st.hdr.set HDR_TMPBQ bQ, scr := scrOut } : DictBigState).fixedAssn buf := by
  obtain ⟨scrOut, hscrOut_len, hscr_join⟩ := evalKeyBuckets_scr_rejoin buf M0
    zs outs tmps tmps0 st.scr hM24 hscr hzs houts htmps htmps0
  refine ⟨scrOut, hscrOut_len, ?_⟩
  have hM0' : st.hdr[HDR_M]?.getD 0 = M0 := by
    simpa [List.getD_eq_getElem?_getD] using hM0.symm
  have hps_eq : st.pBuf.take M0 = st.ps := by simp [DictBigState.ps, hM0]
  have hmus_eq : st.muBuf.take (M0 + 1) = st.mus := by simp [DictBigState.mus, hM0]
  have hh_ct : st.hBuf.take (68 * M0) = coeffTable st.hCoeffs := by
    have := coeffTable_listChunks (xs := st.hBuf) (d := dictD) (M := M0) (by unfold dictD; omega)
    simpa [DictBigState.hCoeffs, dictD, hM0'] using this.symm
  have hhq_ct : st.hqBuf.take (20 * M0) = coeffTable st.hqCoeffs := by
    have := coeffTable_listChunks (xs := st.hqBuf) (d := dictDQ) (M := M0) (by unfold dictDQ; omega)
    simpa [DictBigState.hqCoeffs, dictDQ, hM0'] using this.symm
  have jp : Assn.list (buf + 128) st.ps * Assn.list (buf + 128 + M0) (st.pBuf.drop M0) =
      Assn.list (buf + 128) st.pBuf := by
    rw [← hps_eq, dict_list_join (buf + 128) (by simp [hpBuf]; omega), List.take_append_drop]
  have jmu : Assn.list (buf + 152) st.mus * Assn.list (buf + 152 + (M0 + 1)) (st.muBuf.drop (M0 + 1)) =
      Assn.list (buf + 152) st.muBuf := by
    rw [← hmus_eq, dict_list_join (buf + 152) (by simp [hmuBuf]; omega), List.take_append_drop]
  have jh : Assn.list (buf + 177) (coeffTable st.hCoeffs) * Assn.list (buf + 177 + 68 * M0) (st.hBuf.drop (68 * M0)) =
      Assn.list (buf + 177) st.hBuf := by
    rw [← hh_ct, dict_list_join (buf + 177) (by simp [hhBuf]; omega), List.take_append_drop]
  have jhq : Assn.list (buf + 1809) (coeffTable st.hqCoeffs) * Assn.list (buf + 1809 + 20 * M0) (st.hqBuf.drop (20 * M0)) =
      Assn.list (buf + 1809) st.hqBuf := by
    rw [← hhq_ct, dict_list_join (buf + 1809) (by simp [hhqBuf]; omega), List.take_append_drop]
  unfold ekbFrame
  have h1 : Assn.list buf (st.hdr.set 31 bQ) * Assn.list (buf + 32) st.a1s *
      Assn.list (buf + 80) st.a2s *
      Assn.list (buf + 128) st.ps * Assn.list (buf + 152) st.mus *
      Assn.list (buf + 177) (coeffTable st.hCoeffs) *
      Assn.list (buf + 1809) (coeffTable st.hqCoeffs) *
      Assn.list (buf + 2385) zs * Assn.list (buf + 2409) outs *
      Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M0 + 4)) (tmps0.drop (8 * M0 + 4)) *
      (Assn.list (buf + 128 + M0) (st.pBuf.drop M0) *
        Assn.list (buf + 152 + (M0 + 1)) (st.muBuf.drop (M0 + 1)) *
        Assn.list (buf + 177 + 68 * M0) (st.hBuf.drop (68 * M0)) *
        Assn.list (buf + 1809 + 20 * M0) (st.hqBuf.drop (20 * M0)) *
        Assn.list (buf + 2289) st.wg1Buf * Assn.list (buf + 2313) st.wg2Buf *
        Assn.list (buf + 2337) st.woldg1Buf * Assn.list (buf + 2361) st.woldg2Buf *
        Assn.list (buf + 2385 + M0) ((st.scr.drop M0).take (24 - M0)) *
        Assn.list (buf + 2409 + M0) ((((st.scr.drop M0).drop (24 - M0)).drop M0).take (24 - M0)) *
        Assn.list (buf + 2433 + 288)
          (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).drop 288)) =
      Assn.list buf (st.hdr.set 31 bQ) * Assn.list (buf + 32) st.a1s *
      Assn.list (buf + 80) st.a2s *
      (Assn.list (buf + 128) st.ps * Assn.list (buf + 128 + M0) (st.pBuf.drop M0)) *
      (Assn.list (buf + 152) st.mus * Assn.list (buf + 152 + (M0 + 1)) (st.muBuf.drop (M0 + 1))) *
      (Assn.list (buf + 177) (coeffTable st.hCoeffs) * Assn.list (buf + 177 + 68 * M0) (st.hBuf.drop (68 * M0))) *
      (Assn.list (buf + 1809) (coeffTable st.hqCoeffs) * Assn.list (buf + 1809 + 20 * M0) (st.hqBuf.drop (20 * M0))) *
      Assn.list (buf + 2289) st.wg1Buf * Assn.list (buf + 2313) st.wg2Buf *
      Assn.list (buf + 2337) st.woldg1Buf * Assn.list (buf + 2361) st.woldg2Buf *
      (Assn.list (buf + 2385) zs *
        Assn.list (buf + 2385 + M0) ((st.scr.drop M0).take (24 - M0)) *
        Assn.list (buf + 2409) outs *
        Assn.list (buf + 2409 + M0) ((((st.scr.drop M0).drop (24 - M0)).drop M0).take (24 - M0)) *
        Assn.list (buf + 2433) tmps *
        Assn.list (buf + 2433 + (8 * M0 + 4)) (tmps0.drop (8 * M0 + 4)) *
        Assn.list (buf + 2433 + 288)
          (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).drop 288)) := by ac_rfl
  rw [h1, jp, jmu, jh, jhq, hscr_join]
  unfold DictBigState.fixedAssn HDR_TMPBQ
    OFF_A1 OFF_A2 OFF_P OFF_MU OFF_H OFF_HQ OFF_WG1 OFF_WG2 OFF_WOLDG1 OFF_WOLDG2 OFF_SCRATCH
  dsimp only

private theorem evalKeyBuckets_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f ekz epb Kekz Kepb : ℕ}
    (hp : p.procs[f]? = some (evalKeyBuckets ekz epb))
    (hekz : OMeets (Oracle.priv isPriv) w p ekz
      (((evalKeyZSpec w).withCost fun _ _ => Kekz).toOSpec Unit))
    (hepb : OMeets (Oracle.priv isPriv) w p epb (((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((evalKeyBucketsSpec w).withCost fun _ _ =>
      Kekz + 52000 * Kepb + 200).toOSpec Unit) := by
  sep_enter ⟨st, k1, k2⟩
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hhv, hh_ok, hhq_ok⟩ := h
  set bw0 := st.hdr.getD HDR_BWORD 0
  set logk0 := st.hdr.getD HDR_LOGK 0
  set bk0 := st.hdr.getD HDR_BK 0
  set q0 := st.hdr.getD HDR_Q 0
  set M0 := st.hdr.getD HDR_M 0
  set ic0 := st.hdr.getD HDR_CASE 0
  obtain ⟨_, _, _, hps_len, hmus_len, hM3, hM24, hps_lim, hmus_lim, hbk1, h2bkw, hbw1, h2bww,
    hbkbw, hw3bw, h2bk_lk, hlk_3bk, h2lk_w, hq_bM, _, hq24, h48bk, h6bw, h3200, hP_pow, h2q_P,
    hmu_val, hic_or, hic0, hic1⟩ := hhv
  -- Split fixedAssn directly into active slices + opaque frame in one step
  sep_apply evalKeyBuckets_split buf M0 st rfl hM24 hw4 hw5 hw6 hw7 hw12
  have hhdr_w : buf + 32 ≤ 2 ^ w := by unfold OFF_FIXED at h_1; omega
  have h1_get : st.hdr[1]'(by omega) = bw0 := by
    unfold bw0 HDR_BWORD; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have h5_get : st.hdr[5]'(by omega) = logk0 := by
    unfold logk0 HDR_LOGK; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have h7_get : st.hdr[7]'(by omega) = bk0 := by
    unfold bk0 HDR_BK; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have h8_get : st.hdr[8]'(by omega) = q0 := by
    unfold q0 HDR_Q; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have h9_get : st.hdr[9]'(by omega) = M0 := by
    unfold M0 HDR_M; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have h10_get : st.hdr[10]'(by omega) = ic0 := by
    unfold ic0 HDR_CASE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  sep_step -- bw
  sep_step -- logk
  sep_step -- bk
  sep_step -- q
  sep_step -- M
  sep_step -- ic
  subst bw logk bk q M ic
  rw [h1_get, h5_get, h7_get, h8_get, h9_get, h10_get]
  have hz_len : (st.scr.take M0).length = M0 := by simp [hw12]; omega
  have hq_bM' : q0 ≤ bk0 * (st.scr.take M0).length := by rw [hz_len]; exact hq_bM
  have htmp0_len : (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).take 288).length = 288 := by
    simp [hw12]; omega
  have hps_lo : (2 ^ bk0) ^ (st.ps.length - 1) < Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hP_pow
  have hmu_eq : Nat.ofDigits (2 ^ bk0) st.mus =
      (2 ^ bk0) ^ (2 * st.ps.length) / Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hmu_val
  sep_step -- u := ekz(...)
  have hzs'_len : zs'.length = M0 := by
    rw [‹zs'.length = (st.scr.take M0).length›]; exact hz_len
  have htmps'_len : tmps'.length = 288 := ‹tmps'.length = 288›
  have hzs'_val : Nat.ofDigits (2 ^ bk0) zs' = evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2 :=
    ‹Nat.ofDigits (2 ^ bk0) zs' = _›
  have hz_lt_P : Nat.ofDigits (2 ^ bk0) zs' < Nat.ofDigits (2 ^ bk0) st.ps :=
    lt_of_lt_of_le ‹Nat.ofDigits (2 ^ bk0) zs' < 2 ^ q0› h2q_P
  sep_apply dict_list_split (buf + 2433) (xs := tmps') (h := 8 * M0 + 4) (by omega)
  have hh_len : st.hCoeffs.length = 68 := listChunks_length _ _ _
  have hhq_len : st.hqCoeffs.length = 20 := listChunks_length _ _ _
  have hh_ok' : ∀ c ∈ st.hCoeffs, c.length = st.ps.length ∧ Limbs bk0 c ∧
      Nat.ofDigits (2 ^ bk0) c < Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hh_ok
  have hhq_ok' : ∀ c ∈ st.hqCoeffs, c.length = st.ps.length ∧ Limbs bk0 c ∧
      Nat.ofDigits (2 ^ bk0) c < Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hhq_ok
  sep_step -- b := epb(..., 68, ...)
  have hb_val : b = evalKeyBucketH st k1 k2 := by
    rw [hb, hzs'_val]; rfl
  sep_step -- bQ := epb(..., 20, ...)
  have hbQ_val : bQ = evalKeyBucketQ st k1 k2 := by
    rw [hbQ, hzs'_val]; rfl
  have hbQ_lt_w : bQ < 2 ^ w := by
    rw [hbQ]
    exact lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) h2lk_w
  sep_step -- mem[buf + 31] := bQ
  -- Rejoin all fixed slices in one step
  rw [hbQ_val]
  obtain ⟨scrOut, hscrOut_len, hrejoin⟩ := evalKeyBuckets_rejoin_fixedAssn buf M0
    (evalKeyBucketQ st k1 k2) st zs' outs'_1 tmps'_2 tmps' rfl hM24 hw4 hw5 hw6 hw7 hw12
    hzs'_len (by rw [‹outs'_1.length = st.ps.length›, hps_len])
    (by rw [‹tmps'_2.length = 8 * st.ps.length + 4›, hps_len]) htmps'_len
  sep_apply hrejoin
  sep_run
  all_goals first
    | (unfold OFF_FIXED at h_1; omega)
    | (have hM2 : M0 ^ 2 ≤ 576 := by
         calc M0 ^ 2 = M0 * M0 := sq M0
           _ ≤ 24 * 24 := Nat.mul_le_mul hM24 hM24
           _ = 576 := rfl
       rw [hh_len, hhq_len, hps_len]
       clear * - hM2
       push_cast; nlinarith)

theorem evalKeyBuckets_meetsPriv {w : ℕ} {p : Program} {f ekz epb Kekz Kepb : ℕ}
    (hp : p.procs[f]? = some (evalKeyBuckets ekz epb))
    (hekz : MeetsPriv w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hepb : MeetsPriv w p epb ((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))) :
    MeetsPriv w p f ((evalKeyBucketsSpec w).withCost fun _ _ =>
      Kekz + 52000 * Kepb + 200) :=
  fun isPriv => evalKeyBuckets_omeets isPriv hp (hekz isPriv) (hepb isPriv)

theorem evalKeyBuckets_meetsPrivO {w : ℕ} {p : Program} {f ekz epb : ℕ}
    (hp : p.procs[f]? = some (evalKeyBuckets ekz epb))
    (hekz : MeetsPrivO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hepb : MeetsPrivO w p epb (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)) :
    MeetsPrivO w p f (evalKeyBucketsSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kepb, hKepb⟩ := hepb
  exact MeetsPrivO.of_meetsPriv (evalKeyBuckets_meetsPriv hp hKekz hKepb)
    ⟨Kekz + 52000 * Kepb + 200, fun _ => by dsimp only; omega⟩

theorem evalKeyBuckets_meets {w : ℕ} {p : Program} {f ekz epb Kekz Kepb : ℕ}
    (hp : p.procs[f]? = some (evalKeyBuckets ekz epb))
    (hekz : Meets w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hepb : Meets w p epb ((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))) :
    Meets w p f ((evalKeyBucketsSpec w).withCost fun _ _ =>
      Kekz + 52000 * Kepb + 200) :=
  meets_iff_omeets_none.mpr <| evalKeyBuckets_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hekz) (meets_iff_omeets_none.mp hepb)

theorem evalKeyBuckets_meetsO {w : ℕ} {p : Program} {f ekz epb : ℕ}
    (hp : p.procs[f]? = some (evalKeyBuckets ekz epb))
    (hekz : MeetsO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hepb : MeetsO w p epb (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)) :
    MeetsO w p f (evalKeyBucketsSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kepb, hKepb⟩ := hepb
  exact MeetsO.of_meets (evalKeyBuckets_meets hp hKekz hKepb)
    ⟨Kekz + 52000 * Kepb + 200, fun _ => by dsimp only; omega⟩

/-! ### 3. `bgStep`: unified `O(1)` background worker dispatcher -/

/-- Execute one background worker step (`wState ∈ {0..5}`) on the big-mode dictionary buffer
at `buf`. Runs in `O(1)` worst-case time. -/
wram_def bgStep (bi bc bp bins bclr bcom : ℕ) (buf) {
  ws := mem[buf + 15]
  k := mem[buf]
  s := mem[buf + 6]
  pPool := buf + 3200
  pPoolNext := pPool + 4 * k
  pMeta := pPoolNext + k
  pQueue := pMeta + 64 * s
  pQTab := pQueue + 2 * k + 1
  pWBuf := pQTab + 20 * s
  pPow2 := pWBuf + k
  pArena := pPow2 + k + 1
  if ws == 0 {
    u := bi(buf, pMeta, pQueue)
    return 0
  }
  if ws == 1 {
    u := bc(buf, pPoolNext, pMeta, pWBuf, pPow2)
    return 0
  }
  if ws == 2 {
    u := bp(buf)
    return 0
  }
  if ws == 3 {
    u := bins(buf, pPool, pMeta, pWBuf, pArena)
    return 0
  }
  if ws == 4 {
    u := bclr(buf, pPool, pWBuf, pArena)
    return 0
  }
  if ws == 5 {
    u := bcom(buf, pPool, pMeta, pQueue, pQTab, pWBuf, pArena)
  }
  return 0
}

/-- Minimal per-phase safety preconditions for `bgStep` on a `DictBigState`. -/
def BgStepSafe (w k : ℕ) (st : DictBigState) : Prop :=
  let ws := st.hdr.getD HDR_WSTATE 0
  let bk := st.hdr.getD HDR_BK 0
  let M := st.hdr.getD HDR_M 0
  let pos := st.hdr.getD HDR_WPOS 0
  let ninst := st.hdr.getD HDR_WNEWINST 0
  let batch := st.hdr.getD HDR_WBATCH 0
  let bkt := st.hdr.getD HDR_WBKT 0
  let qh := st.hdr.getD HDR_QHEAD 0
  let qt := st.hdr.getD HDR_QTAIL 0
  let maxb := st.hdr.getD HDR_MAXBKT 0
  let used := st.hdr.getD HDR_ARENA 0
  let ncap := st.hdr.getD HDR_WNEWCAP 0
  let nptr := st.hdr.getD HDR_WNEWPTR 0
  let coll := st.hdr.getD HDR_WCOLL 0
  let isswap := st.hdr.getD HDR_WISSWAP 0
  let ocap := st.hdr.getD HDR_WOLDCAP 0
  let optr := st.hdr.getD HDR_WOLDPTR 0
  let e := st.wBuf.getD pos 0
  st.WF k ∧ K0 ≤ k ∧ dictMemSize k < 2 ^ w ∧
  st.hdr.getD HDR_K 0 = k ∧ st.hdr.getD HDR_S 0 = dictS k ∧
  st.hdr.getD HDR_LOGK 0 = dictLogK k ∧
  DictHashValid w st.hdr st.a1s st.a2s st.ps st.mus ∧
  (∀ c ∈ st.hqCoeffs, c.length = M ∧ Limbs bk c ∧
    Nat.ofDigits (2 ^ bk) c < Nat.ofDigits (2 ^ bk) st.ps) ∧
  (ws = 0 →
    qh < qt →
      qh < st.queue.length ∧ qh + 1 < 2 ^ w ∧
      let qb := st.queue.getD qh 0
      META_STRIDE * (qb + 1) ≤ st.marr.length ∧
      st.marr.getD (META_STRIDE * qb) 0 + st.marr.getD (META_STRIDE * qb + 5) 0 < 2 ^ w) ∧
  (ws = 1 →
    (pos < ninst →
      pos < st.wBuf.length ∧ 1 ≤ st.hdr.getD HDR_WLISTCUR 0 ∧
      st.hdr.getD HDR_WLISTCUR 0 ≤ st.poolNext.length) ∧
    (ninst ≤ pos →
      2 * maxb < 2 ^ w ∧
      (ninst ≤ 2 * maxb →
        ninst < st.pow2.length ∧
        let ncap0 := st.pow2.getD ninst 0
        (ncap0 ≤ 2 * maxb →
          META_STRIDE * (bkt + 1) ≤ st.marr.length ∧
          let ocap0 := st.marr.getD (META_STRIDE * bkt + 1) 0
          4 * ncap0 * ncap0 + used < 2 ^ w ∧
          (ocap0 ≠ 0 → ncap0 ≤ ocap0 → 4 * ocap0 * ocap0 + used < 2 ^ w))))) ∧
  (ws = 3 →
    (pos < ninst →
      Limbs bk st.wg1 ∧ Limbs bk st.wg2 ∧
      Nat.ofDigits (2 ^ bk) st.wg1 < Nat.ofDigits (2 ^ bk) st.ps ∧
      Nat.ofDigits (2 ^ bk) st.wg2 < Nat.ofDigits (2 ^ bk) st.ps ∧
      1 ≤ ncap ∧ (4 * ncap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
      pos < st.wBuf.length ∧ pos + 1 < 2 ^ w ∧
      1 ≤ e ∧ 4 * e ≤ st.pool.length ∧ nptr + 4 * ncap ^ 2 ≤ st.arena.length) ∧
    (ninst ≤ pos → META_STRIDE * (bkt + 1) ≤ st.marr.length)) ∧
  (ws = 4 →
    pos < ninst → pos + 1 < 2 ^ w ∧
      (pos < coll →
        Limbs bk st.wg1 ∧ Limbs bk st.wg2 ∧
        Nat.ofDigits (2 ^ bk) st.wg1 < Nat.ofDigits (2 ^ bk) st.ps ∧
        Nat.ofDigits (2 ^ bk) st.wg2 < Nat.ofDigits (2 ^ bk) st.ps ∧
        1 ≤ ncap ∧ (4 * ncap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
        pos < st.wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ st.pool.length ∧
        nptr + 4 * ncap ^ 2 ≤ st.arena.length)) ∧
  (ws = 5 →
    (pos < ninst → pos + 1 < 2 ^ w ∧
      (pos < batch →
        pos < st.wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ st.pool.length ∧
        dictBQ * 2 ^ (st.hdr.getD HDR_LOGK 0 + 1) ≤ st.qtab.length) ∧
      (batch ≤ pos → isswap ≠ 0 →
        Limbs bk st.woldg1 ∧ Limbs bk st.woldg2 ∧
        Nat.ofDigits (2 ^ bk) st.woldg1 < Nat.ofDigits (2 ^ bk) st.ps ∧
        Nat.ofDigits (2 ^ bk) st.woldg2 < Nat.ofDigits (2 ^ bk) st.ps ∧
        1 ≤ ocap ∧ (4 * ocap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
        pos < st.wBuf.length ∧ 1 ≤ e ∧ 4 * e ≤ st.pool.length ∧
        optr + 4 * ocap ^ 2 ≤ st.arena.length)) ∧
    (ninst ≤ pos →
      META_STRIDE * (bkt + 1) ≤ st.marr.length ∧
      (st.marr.getD (META_STRIDE * bkt + 5) 0 ≠ 0 →
        qt < st.queue.length ∧ qt + 1 < 2 ^ w)))

/-- Exact relational postcondition of one `bgStep` transition on `DictBigState`. -/
def BgStepPost (st st' : DictBigState) : Prop :=
  let ws := st.hdr.getD HDR_WSTATE 0
  let M := st.hdr.getD HDR_M 0
  let bk := st.hdr.getD HDR_BK 0
  if ws = 0 then
    let r := bgIdlePure st.hdr st.marr st.queue
    st' = { st with hdr := r.1, marr := r.2 }
  else if ws = 1 then
    let r := bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2
    st' = { st with hdr := r.1, wBuf := r.2 }
  else if ws = 2 then
    ∃ wg1' wg2' scr',
      wg1'.length = M ∧ wg2'.length = M ∧ scr'.length = 815 ∧
      Limbs bk wg1' ∧ Limbs bk wg2' ∧
      Nat.ofDigits (2 ^ bk) wg1' < Nat.ofDigits (2 ^ bk) st.ps ∧
      Nat.ofDigits (2 ^ bk) wg2' < Nat.ofDigits (2 ^ bk) st.ps ∧
      st' = { st with
        hdr := ((st.hdr.set HDR_WPOS 0).set HDR_WCOLL 0).set HDR_WSTATE 3
        wg1Buf := wg1' ++ st.wg1Buf.drop M
        wg2Buf := wg2' ++ st.wg2Buf.drop M
        scr := scr' }
  else if ws = 3 then
    ∃ scr', scr'.length = 815 ∧
      let r := bgInsertPure st.hdr st.a1s st.a2s st.ps st.wg1 st.wg2 st.woldg1 st.woldg2
        st.pool st.marr st.wBuf st.arena
      st' = { st with
        hdr := r.1
        woldg1Buf := r.2.1 ++ st.woldg1Buf.drop M
        woldg2Buf := r.2.2.1 ++ st.woldg2Buf.drop M
        scr := scr'
        marr := r.2.2.2.1
        arena := r.2.2.2.2 }
  else if ws = 4 then
    ∃ scr', scr'.length = 815 ∧
      let r := bgClearPure st.hdr st.a1s st.a2s st.ps st.wg1 st.wg2 st.pool st.wBuf st.arena
      st' = { st with hdr := r.1, scr := scr', arena := r.2 }
  else if ws = 5 then
    ∃ scr', scr'.length = 815 ∧
      let r := bgCommitPure st.hdr st.a1s st.a2s st.ps st.hqCoeffs st.woldg1 st.woldg2
        st.pool st.marr st.queue st.qtab st.wBuf st.arena
      st' = { st with
        hdr := r.1, scr := scr', marr := r.2.1, queue := r.2.2.1,
        qtab := r.2.2.2.1, arena := r.2.2.2.2 }
  else
    st' = st

private lemma bgInstallBucketPure_lengths {hdr wg1 wg2 woldg1 woldg2 marr : List ℕ}
    (hM24 : hdr.getD HDR_M 0 ≤ 24)
    (hw1 : wg1.length = hdr.getD HDR_M 0) (hw2 : wg2.length = hdr.getD HDR_M 0)
    (ho1 : woldg1.length = hdr.getD HDR_M 0) (ho2 : woldg2.length = hdr.getD HDR_M 0)
    (hmb : META_STRIDE * (hdr.getD HDR_WBKT 0 + 1) ≤ marr.length) :
    let r := bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr
    r.1.length = hdr.length ∧ r.2.1.length = hdr.getD HDR_M 0 ∧
    r.2.2.1.length = hdr.getD HDR_M 0 ∧ r.2.2.2.length = marr.length := by
  dsimp only [bgInstallBucketPure]
  split_ifs with hsw
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [metaG1, List.length_take, List.length_drop, META_STRIDE] at hmb ⊢; omega
    · simp only [metaG2, List.length_take, List.length_drop, META_STRIDE] at hmb ⊢; omega
    · have hm2 : (((((marr.set (META_STRIDE * hdr.getD HDR_WBKT 0 + 3) 1).set
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 4) (marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 2) 0)).set
          (META_STRIDE * hdr.getD HDR_WBKT 0) (hdr.getD HDR_WNEWINST 0)).set
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) (hdr.getD HDR_WNEWCAP 0)).set
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 2) (hdr.getD HDR_WNEWPTR 0)).length = marr.length := by
        simp
      have hs1 : (listWriteAt (((((marr.set (META_STRIDE * hdr.getD HDR_WBKT 0 + 3) 1).set
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 4) (marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 2) 0)).set
          (META_STRIDE * hdr.getD HDR_WBKT 0) (hdr.getD HDR_WNEWINST 0)).set
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) (hdr.getD HDR_WNEWCAP 0)).set
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 2) (hdr.getD HDR_WNEWPTR 0))
          (META_STRIDE * hdr.getD HDR_WBKT 0 + 8) wg1).length = marr.length := by
        rw [listWriteAt_length (by rw [hm2, hw1]; unfold META_STRIDE at hmb ⊢; omega), hm2]
      rw [listWriteAt_length (by rw [hs1, hw2]; unfold META_STRIDE at hmb ⊢; omega), hs1]
  · refine ⟨by simp, ho1, ho2, ?_⟩
    have hm2 : (((((marr.set (META_STRIDE * hdr.getD HDR_WBKT 0 + 3) 0).set
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 4) 0).set
        (META_STRIDE * hdr.getD HDR_WBKT 0) (hdr.getD HDR_WNEWINST 0)).set
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 2) (hdr.getD HDR_WNEWPTR 0)).length = marr.length := by
      simp
    have hs1 : (listWriteAt (((((marr.set (META_STRIDE * hdr.getD HDR_WBKT 0 + 3) 0).set
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 4) 0).set
        (META_STRIDE * hdr.getD HDR_WBKT 0) (hdr.getD HDR_WNEWINST 0)).set
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 2) (hdr.getD HDR_WNEWPTR 0))
        (META_STRIDE * hdr.getD HDR_WBKT 0 + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hm2, hw1]; unfold META_STRIDE at hmb ⊢; omega), hm2]
    rw [listWriteAt_length (by rw [hs1, hw2]; unfold META_STRIDE at hmb ⊢; omega), hs1]

theorem bgStepPost_wf {w k : ℕ} {st st' : DictBigState}
    (hsafe : BgStepSafe w k st) (hp : BgStepPost st st') :
    st'.WF k := by
  obtain ⟨hwf, _, _, _, _, _, hhv, _, _, _, hins, _, _⟩ := hsafe
  have hM24 : st.hdr.getD HDR_M 0 ≤ 24 := hhv.2.2.2.2.2.2.1
  rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
    w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  unfold BgStepPost at hp
  dsimp only at hp
  split_ifs at hp with h0 h1 h2 h3 h4 h5
  · subst hp
    refine ⟨?_, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, ?_, w16, w17, w18, w19, w20, w21⟩
    · dsimp only [bgIdlePure]; split_ifs <;> simp [w1]
    · dsimp only [bgIdlePure]; split_ifs <;> simp [w15]
  · subst hp
    refine ⟨?_, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, w17, ?_, w19, w20, w21⟩
    · dsimp only [bgCopyPure, bgCopyAllocPure]; split_ifs <;> simp [w1]
    · dsimp only [bgCopyPure]; split_ifs <;> simp [w18]
  · obtain ⟨wg1', wg2', scr', h1l, h2l, hsl, _, _, _, _, rfl⟩ := hp
    refine ⟨by simp [w1], w2, w3, w4, w5, w6, w7,
      by simp only [List.length_append, List.length_drop, h1l, w8]; omega,
      by simp only [List.length_append, List.length_drop, h2l, w9]; omega, w10, w11, hsl,
      w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  · obtain ⟨scr', hsl, rfl⟩ := hp
    have hins3 := hins h3
    have hwg1_len : st.wg1.length = st.hdr.getD HDR_M 0 := by
      simp only [DictBigState.wg1, List.length_take, w8]; omega
    have hwg2_len : st.wg2.length = st.hdr.getD HDR_M 0 := by
      simp only [DictBigState.wg2, List.length_take, w9]; omega
    have hwog1_len : st.woldg1.length = st.hdr.getD HDR_M 0 := by
      simp only [DictBigState.woldg1, List.length_take, w10]; omega
    have hwog2_len : st.woldg2.length = st.hdr.getD HDR_M 0 := by
      simp only [DictBigState.woldg2, List.length_take, w11]; omega
    by_cases hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0
    · refine ⟨?_, w2, w3, w4, w5, w6, w7, w8, w9,
        ?_, ?_, hsl, w13, w14, ?_, w16, w17, w18, w19, ?_, w21⟩
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte]; dsimp only [bgInsertElemPure]
        split_ifs <;> simp [w1]
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, List.length_append, List.length_drop,
          hwog1_len, w10]; omega
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, List.length_append, List.length_drop,
          hwog2_len, w11]; omega
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, w15]
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte]; dsimp only [bgInsertElemPure]
        split_ifs <;> simp [w20]
    · have hmb := hins3.2 (by omega)
      obtain ⟨hl1, hl2, hl3, hl4⟩ :=
        bgInstallBucketPure_lengths hM24 hwg1_len hwg2_len hwog1_len hwog2_len hmb
      refine ⟨?_, w2, w3, w4, w5, w6, w7, w8, w9,
        ?_, ?_, hsl, w13, w14, ?_, w16, w17, w18, w19, ?_, w21⟩
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, hl1, w1]
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, List.length_append, List.length_drop,
          hl2, w10]; omega
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, List.length_append, List.length_drop,
          hl3, w11]; omega
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, hl4, w15]
      · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte, w20]
  · obtain ⟨scr', hsl, rfl⟩ := hp
    refine ⟨?_, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hsl,
      w13, w14, w15, w16, w17, w18, w19, ?_, w21⟩
    · dsimp only [bgClearPure]; split_ifs <;> simp [w1]
    · dsimp only [bgClearPure]; split_ifs <;> simp [w20]
  · obtain ⟨scr', hsl, rfl⟩ := hp
    refine ⟨?_, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hsl,
      w13, w14, ?_, ?_, ?_, w18, w19, ?_, w21⟩
    · dsimp only [bgCommitPure, bgCommitQDelPure, bgCommitOldClrPure, bgCommitFinishPure]
      split_ifs <;> simp [w1]
    · dsimp only [bgCommitPure, bgCommitFinishPure]; split_ifs <;> simp [w15]
    · dsimp only [bgCommitPure, bgCommitFinishPure]; split_ifs <;> simp [w16]
    · dsimp only [bgCommitPure, bgCommitQDelPure]; split_ifs <;> simp [qTabDelAux_length, w17]
    · dsimp only [bgCommitPure, bgCommitOldClrPure]; split_ifs <;> simp [w20]
  · subst hp
    exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, w17, w18, w19, w20, w21⟩

def bgStepSpec (w : ℕ) : Spec (ℕ × DictBigState) where
  pre := fun (k, st) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf] ∧ BgStepSafe w k st⌝ * st.toAssn buf k
  post := fun (k, st) args v =>
    ⨆ (buf : ℕ) (st' : DictBigState),
      ⌜args = [buf] ∧ v = 0 ∧ st'.WF k ∧ BgStepPost st st'⌝ * st'.toAssn buf k

private def bgFixedRest (buf : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
  Assn.list (buf + OFF_P) st.pBuf * Assn.list (buf + OFF_MU) st.muBuf *
  Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
  Assn.list (buf + OFF_WG1) st.wg1Buf * Assn.list (buf + OFF_WG2) st.wg2Buf *
  Assn.list (buf + OFF_WOLDG1) st.woldg1Buf * Assn.list (buf + OFF_WOLDG2) st.woldg2Buf *
  Assn.list (buf + OFF_SCRATCH) st.scr

private lemma bgSlice_lens {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    (hM : st.hdr.getD HDR_M 0 ≤ 24) :
    st.ps.length = st.hdr.getD HDR_M 0 ∧ st.mus.length = st.hdr.getD HDR_M 0 + 1 ∧
    st.wg1.length = st.hdr.getD HDR_M 0 ∧ st.wg2.length = st.hdr.getD HDR_M 0 ∧
    st.woldg1.length = st.hdr.getD HDR_M 0 ∧ st.woldg2.length = st.hdr.getD HDR_M 0 := by
  rcases hwf with ⟨_, _, _, w4, w5, _, _, w8, w9, w10, w11, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [DictBigState.ps, List.length_take, w4]; exact Nat.min_eq_left hM
  · simp only [DictBigState.mus, List.length_take, w5]; exact Nat.min_eq_left (by omega)
  · simp only [DictBigState.wg1, List.length_take, w8]; exact Nat.min_eq_left hM
  · simp only [DictBigState.wg2, List.length_take, w9]; exact Nat.min_eq_left hM
  · simp only [DictBigState.woldg1, List.length_take, w10]; exact Nat.min_eq_left hM
  · simp only [DictBigState.woldg2, List.length_take, w11]; exact Nat.min_eq_left hM

private def bgFrame2 (buf : ℕ) (st : DictBigState) : Assn :=
  let M := st.hdr.getD HDR_M 0
  Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
  Assn.list (buf + OFF_P + M) (st.pBuf.drop M) *
  Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) *
  Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
  Assn.list (buf + OFF_WG1 + M) (st.wg1Buf.drop M) *
  Assn.list (buf + OFF_WG2 + M) (st.wg2Buf.drop M) *
  Assn.list (buf + OFF_WOLDG1) st.woldg1Buf *
  Assn.list (buf + OFF_WOLDG2) st.woldg2Buf

private lemma bgSplit2 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) :
    bgFixedRest buf st =
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG2) st.wg2 *
      Assn.list (buf + OFF_SCRATCH) st.scr * bgFrame2 buf st := by
  rcases hwf with ⟨_, _, _, w4, w5, _, _, w8, w9, _⟩
  set M := st.hdr.getD HDR_M 0
  unfold bgFixedRest bgFrame2
  dsimp only [DictBigState.ps, DictBigState.mus, DictBigState.wg1, DictBigState.wg2]
  rw [dict_list_split (buf + OFF_P) (xs := st.pBuf) (h := M) (by omega),
    dict_list_split (buf + OFF_MU) (xs := st.muBuf) (h := M + 1) (by omega),
    dict_list_split (buf + OFF_WG1) (xs := st.wg1Buf) (h := M) (by omega),
    dict_list_split (buf + OFF_WG2) (xs := st.wg2Buf) (h := M) (by omega)]
  dsimp only [M]; ac_rfl

private lemma bgJoin2 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) {hdr' wg1' wg2' scr' : List ℕ}
    (hw1 : wg1'.length = st.hdr.getD HDR_M 0) (hw2 : wg2'.length = st.hdr.getD HDR_M 0) :
    Assn.list buf hdr' * Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_WG1) wg1' * Assn.list (buf + OFF_WG2) wg2' *
      Assn.list (buf + OFF_SCRATCH) scr' * bgFrame2 buf st * st.dynAssn buf k =
    ({ st with hdr := hdr',
               wg1Buf := wg1' ++ st.wg1Buf.drop (st.hdr.getD HDR_M 0),
               wg2Buf := wg2' ++ st.wg2Buf.drop (st.hdr.getD HDR_M 0),
               scr := scr' } : DictBigState).toAssn buf k := by
  obtain ⟨hps, hmus, _, _, _, _⟩ := bgSlice_lens hwf hM
  set M := st.hdr.getD HDR_M 0
  unfold DictBigState.toAssn DictBigState.fixedAssn bgFrame2
  have h1 : Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_P + M) (st.pBuf.drop M) =
      Assn.list (buf + OFF_P) st.pBuf := by
    rw [dict_list_join (buf + OFF_P) hps]; exact congrArg _ (List.take_append_drop M st.pBuf)
  have h2 : Assn.list (buf + OFF_MU) st.mus * Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) =
      Assn.list (buf + OFF_MU) st.muBuf := by
    rw [dict_list_join (buf + OFF_MU) hmus]; exact congrArg _ (List.take_append_drop (M + 1) st.muBuf)
  have h3 : Assn.list (buf + OFF_WG1) wg1' * Assn.list (buf + OFF_WG1 + M) (st.wg1Buf.drop M) =
      Assn.list (buf + OFF_WG1) (wg1' ++ st.wg1Buf.drop M) :=
    dict_list_join (buf + OFF_WG1) hw1
  have h4 : Assn.list (buf + OFF_WG2) wg2' * Assn.list (buf + OFF_WG2 + M) (st.wg2Buf.drop M) =
      Assn.list (buf + OFF_WG2) (wg2' ++ st.wg2Buf.drop M) :=
    dict_list_join (buf + OFF_WG2) hw2
  rw [← h1, ← h2, ← h3, ← h4]; dsimp only [M]; ac_rfl

private def bgFrame3 (buf k : ℕ) (st : DictBigState) : Assn :=
  let M := st.hdr.getD HDR_M 0
  Assn.list (buf + OFF_P + M) (st.pBuf.drop M) *
  Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) *
  Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
  Assn.list (buf + OFF_WG1 + M) (st.wg1Buf.drop M) *
  Assn.list (buf + OFF_WG2 + M) (st.wg2Buf.drop M) *
  Assn.list (buf + OFF_WOLDG1 + M) (st.woldg1Buf.drop M) *
  Assn.list (buf + OFF_WOLDG2 + M) (st.woldg2Buf.drop M) *
  Assn.list (buf + offPoolNext k) st.poolNext *
  Assn.list (buf + offQueue k) st.queue *
  Assn.list (buf + offQTab k) st.qtab *
  Assn.list (buf + offPow2 k) st.pow2 *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma bgSplit3 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) :
    bgFixedRest buf st * st.dynAssn buf k =
      Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG2) st.wg2 *
      Assn.list (buf + OFF_WOLDG1) st.woldg1 * Assn.list (buf + OFF_WOLDG2) st.woldg2 *
      Assn.list (buf + OFF_SCRATCH) st.scr *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offMeta k) st.marr *
      Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offArena k) st.arena *
      bgFrame3 buf k st := by
  rcases hwf with ⟨_, _, _, w4, w5, _, _, w8, w9, w10, w11, _⟩
  set M := st.hdr.getD HDR_M 0
  unfold bgFixedRest DictBigState.dynAssn bgFrame3 OFF_FIXED
  dsimp only [DictBigState.ps, DictBigState.mus, DictBigState.wg1, DictBigState.wg2,
    DictBigState.woldg1, DictBigState.woldg2]
  rw [dict_list_split (buf + OFF_P) (xs := st.pBuf) (h := M) (by omega),
    dict_list_split (buf + OFF_MU) (xs := st.muBuf) (h := M + 1) (by omega),
    dict_list_split (buf + OFF_WG1) (xs := st.wg1Buf) (h := M) (by omega),
    dict_list_split (buf + OFF_WG2) (xs := st.wg2Buf) (h := M) (by omega),
    dict_list_split (buf + OFF_WOLDG1) (xs := st.woldg1Buf) (h := M) (by omega),
    dict_list_split (buf + OFF_WOLDG2) (xs := st.woldg2Buf) (h := M) (by omega)]
  dsimp only [M]; ac_rfl

private lemma bgJoin3 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) {hdr' og1' og2' scr' marr' arena' : List ℕ}
    (ho1 : og1'.length = st.hdr.getD HDR_M 0) (ho2 : og2'.length = st.hdr.getD HDR_M 0) :
    Assn.list buf hdr' * Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG2) st.wg2 *
      Assn.list (buf + OFF_WOLDG1) og1' * Assn.list (buf + OFF_WOLDG2) og2' *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offMeta k) marr' *
      Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offArena k) arena' *
      bgFrame3 buf k st =
    ({ st with hdr := hdr',
               woldg1Buf := og1' ++ st.woldg1Buf.drop (st.hdr.getD HDR_M 0),
               woldg2Buf := og2' ++ st.woldg2Buf.drop (st.hdr.getD HDR_M 0),
               scr := scr', marr := marr', arena := arena' } : DictBigState).toAssn buf k := by
  obtain ⟨hps, hmus, hwg1, hwg2, _, _⟩ := bgSlice_lens hwf hM
  set M := st.hdr.getD HDR_M 0
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn bgFrame3 OFF_FIXED
  have h1 : Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_P + M) (st.pBuf.drop M) =
      Assn.list (buf + OFF_P) st.pBuf := by
    rw [dict_list_join (buf + OFF_P) hps]; exact congrArg _ (List.take_append_drop M st.pBuf)
  have h2 : Assn.list (buf + OFF_MU) st.mus * Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) =
      Assn.list (buf + OFF_MU) st.muBuf := by
    rw [dict_list_join (buf + OFF_MU) hmus]; exact congrArg _ (List.take_append_drop (M + 1) st.muBuf)
  have h3 : Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG1 + M) (st.wg1Buf.drop M) =
      Assn.list (buf + OFF_WG1) st.wg1Buf := by
    rw [dict_list_join (buf + OFF_WG1) hwg1]; exact congrArg _ (List.take_append_drop M st.wg1Buf)
  have h4 : Assn.list (buf + OFF_WG2) st.wg2 * Assn.list (buf + OFF_WG2 + M) (st.wg2Buf.drop M) =
      Assn.list (buf + OFF_WG2) st.wg2Buf := by
    rw [dict_list_join (buf + OFF_WG2) hwg2]; exact congrArg _ (List.take_append_drop M st.wg2Buf)
  have h5 : Assn.list (buf + OFF_WOLDG1) og1' * Assn.list (buf + OFF_WOLDG1 + M) (st.woldg1Buf.drop M) =
      Assn.list (buf + OFF_WOLDG1) (og1' ++ st.woldg1Buf.drop M) :=
    dict_list_join (buf + OFF_WOLDG1) ho1
  have h6 : Assn.list (buf + OFF_WOLDG2) og2' * Assn.list (buf + OFF_WOLDG2 + M) (st.woldg2Buf.drop M) =
      Assn.list (buf + OFF_WOLDG2) (og2' ++ st.woldg2Buf.drop M) :=
    dict_list_join (buf + OFF_WOLDG2) ho2
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]; dsimp only [M]; ac_rfl

private def bgFrame4 (buf k : ℕ) (st : DictBigState) : Assn :=
  let M := st.hdr.getD HDR_M 0
  Assn.list (buf + OFF_P + M) (st.pBuf.drop M) *
  Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) *
  Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
  Assn.list (buf + OFF_WG1 + M) (st.wg1Buf.drop M) *
  Assn.list (buf + OFF_WG2 + M) (st.wg2Buf.drop M) *
  Assn.list (buf + OFF_WOLDG1) st.woldg1Buf *
  Assn.list (buf + OFF_WOLDG2) st.woldg2Buf *
  Assn.list (buf + offPoolNext k) st.poolNext *
  Assn.list (buf + offMeta k) st.marr *
  Assn.list (buf + offQueue k) st.queue *
  Assn.list (buf + offQTab k) st.qtab *
  Assn.list (buf + offPow2 k) st.pow2 *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma bgSplit4 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) :
    bgFixedRest buf st * st.dynAssn buf k =
      Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG2) st.wg2 *
      Assn.list (buf + OFF_SCRATCH) st.scr *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offWBuf k) st.wBuf *
      Assn.list (buf + offArena k) st.arena * bgFrame4 buf k st := by
  rcases hwf with ⟨_, _, _, w4, w5, _, _, w8, w9, _⟩
  set M := st.hdr.getD HDR_M 0
  unfold bgFixedRest DictBigState.dynAssn bgFrame4 OFF_FIXED
  dsimp only [DictBigState.ps, DictBigState.mus, DictBigState.wg1, DictBigState.wg2]
  rw [dict_list_split (buf + OFF_P) (xs := st.pBuf) (h := M) (by omega),
    dict_list_split (buf + OFF_MU) (xs := st.muBuf) (h := M + 1) (by omega),
    dict_list_split (buf + OFF_WG1) (xs := st.wg1Buf) (h := M) (by omega),
    dict_list_split (buf + OFF_WG2) (xs := st.wg2Buf) (h := M) (by omega)]
  dsimp only [M]; ac_rfl

private lemma bgJoin4 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) {hdr' scr' arena' : List ℕ} :
    Assn.list buf hdr' * Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG2) st.wg2 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offWBuf k) st.wBuf *
      Assn.list (buf + offArena k) arena' * bgFrame4 buf k st =
    ({ st with hdr := hdr', scr := scr', arena := arena' } : DictBigState).toAssn buf k := by
  obtain ⟨hps, hmus, hwg1, hwg2, _, _⟩ := bgSlice_lens hwf hM
  set M := st.hdr.getD HDR_M 0
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn bgFrame4 OFF_FIXED
  have h1 : Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_P + M) (st.pBuf.drop M) =
      Assn.list (buf + OFF_P) st.pBuf := by
    rw [dict_list_join (buf + OFF_P) hps]; exact congrArg _ (List.take_append_drop M st.pBuf)
  have h2 : Assn.list (buf + OFF_MU) st.mus * Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) =
      Assn.list (buf + OFF_MU) st.muBuf := by
    rw [dict_list_join (buf + OFF_MU) hmus]; exact congrArg _ (List.take_append_drop (M + 1) st.muBuf)
  have h3 : Assn.list (buf + OFF_WG1) st.wg1 * Assn.list (buf + OFF_WG1 + M) (st.wg1Buf.drop M) =
      Assn.list (buf + OFF_WG1) st.wg1Buf := by
    rw [dict_list_join (buf + OFF_WG1) hwg1]; exact congrArg _ (List.take_append_drop M st.wg1Buf)
  have h4 : Assn.list (buf + OFF_WG2) st.wg2 * Assn.list (buf + OFF_WG2 + M) (st.wg2Buf.drop M) =
      Assn.list (buf + OFF_WG2) st.wg2Buf := by
    rw [dict_list_join (buf + OFF_WG2) hwg2]; exact congrArg _ (List.take_append_drop M st.wg2Buf)
  rw [← h1, ← h2, ← h3, ← h4]; dsimp only [M]; ac_rfl

private def bgFrame5 (buf k : ℕ) (st : DictBigState) : Assn :=
  let M := st.hdr.getD HDR_M 0
  Assn.list (buf + OFF_P + M) (st.pBuf.drop M) *
  Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) *
  Assn.list (buf + OFF_H) st.hBuf *
  Assn.list (buf + OFF_HQ + 20 * M) (st.hqBuf.drop (20 * M)) *
  Assn.list (buf + OFF_WG1) st.wg1Buf * Assn.list (buf + OFF_WG2) st.wg2Buf *
  Assn.list (buf + OFF_WOLDG1 + M) (st.woldg1Buf.drop M) *
  Assn.list (buf + OFF_WOLDG2 + M) (st.woldg2Buf.drop M) *
  Assn.list (buf + offPoolNext k) st.poolNext *
  Assn.list (buf + offPow2 k) st.pow2 *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma bgSplit5 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) :
    bgFixedRest buf st * st.dynAssn buf k =
      Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_HQ) (coeffTable st.hqCoeffs) *
      Assn.list (buf + OFF_WOLDG1) st.woldg1 * Assn.list (buf + OFF_WOLDG2) st.woldg2 *
      Assn.list (buf + OFF_SCRATCH) st.scr *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offMeta k) st.marr *
      Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) st.qtab *
      Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offArena k) st.arena *
      bgFrame5 buf k st := by
  rcases hwf with ⟨_, _, _, w4, w5, _, w7, _, _, w10, w11, _⟩
  set M := st.hdr.getD HDR_M 0
  have hhq : st.hqBuf.take (20 * M) = coeffTable st.hqCoeffs := by
    have := coeffTable_listChunks (xs := st.hqBuf) (d := dictDQ) (M := M) (by unfold dictDQ; omega)
    simpa [DictBigState.hqCoeffs, dictDQ, M] using this.symm
  unfold bgFixedRest DictBigState.dynAssn bgFrame5 OFF_FIXED
  dsimp only [DictBigState.ps, DictBigState.mus, DictBigState.woldg1, DictBigState.woldg2]
  rw [dict_list_split (buf + OFF_P) (xs := st.pBuf) (h := M) (by omega),
    dict_list_split (buf + OFF_MU) (xs := st.muBuf) (h := M + 1) (by omega),
    dict_list_split (buf + OFF_HQ) (xs := st.hqBuf) (h := 20 * M) (by omega), hhq,
    dict_list_split (buf + OFF_WOLDG1) (xs := st.woldg1Buf) (h := M) (by omega),
    dict_list_split (buf + OFF_WOLDG2) (xs := st.woldg2Buf) (h := M) (by omega)]
  dsimp only [M]; ac_rfl

private lemma bgJoin5 {k : ℕ} {st : DictBigState} (hwf : st.WF k) (hM : st.hdr.getD HDR_M 0 ≤ 24)
    (buf : ℕ) {hdr' scr' marr' queue' qtab' arena' : List ℕ} :
    Assn.list buf hdr' * Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_MU) st.mus *
      Assn.list (buf + OFF_HQ) (coeffTable st.hqCoeffs) *
      Assn.list (buf + OFF_WOLDG1) st.woldg1 * Assn.list (buf + OFF_WOLDG2) st.woldg2 *
      Assn.list (buf + OFF_SCRATCH) scr' *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offMeta k) marr' *
      Assn.list (buf + offQueue k) queue' * Assn.list (buf + offQTab k) qtab' *
      Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offArena k) arena' *
      bgFrame5 buf k st =
    ({ st with hdr := hdr', scr := scr', marr := marr', queue := queue',
               qtab := qtab', arena := arena' } : DictBigState).toAssn buf k := by
  obtain ⟨hps, hmus, _, _, hwog1, hwog2⟩ := bgSlice_lens hwf hM
  rcases hwf with ⟨_, _, _, _, _, _, w7, _⟩
  set M := st.hdr.getD HDR_M 0
  have hhq : st.hqBuf.take (20 * M) = coeffTable st.hqCoeffs := by
    have := coeffTable_listChunks (xs := st.hqBuf) (d := dictDQ) (M := M) (by unfold dictDQ; omega)
    simpa [DictBigState.hqCoeffs, dictDQ, M] using this.symm
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn bgFrame5 OFF_FIXED
  have h1 : Assn.list (buf + OFF_P) st.ps * Assn.list (buf + OFF_P + M) (st.pBuf.drop M) =
      Assn.list (buf + OFF_P) st.pBuf := by
    rw [dict_list_join (buf + OFF_P) hps]; exact congrArg _ (List.take_append_drop M st.pBuf)
  have h2 : Assn.list (buf + OFF_MU) st.mus * Assn.list (buf + OFF_MU + (M + 1)) (st.muBuf.drop (M + 1)) =
      Assn.list (buf + OFF_MU) st.muBuf := by
    rw [dict_list_join (buf + OFF_MU) hmus]; exact congrArg _ (List.take_append_drop (M + 1) st.muBuf)
  have h3 : Assn.list (buf + OFF_HQ) (coeffTable st.hqCoeffs) *
      Assn.list (buf + OFF_HQ + 20 * M) (st.hqBuf.drop (20 * M)) =
      Assn.list (buf + OFF_HQ) st.hqBuf := by
    rw [← hhq, dict_list_join (buf + OFF_HQ) (by simp [w7]; omega)]
    exact congrArg _ (List.take_append_drop (20 * M) st.hqBuf)
  have h4 : Assn.list (buf + OFF_WOLDG1) st.woldg1 * Assn.list (buf + OFF_WOLDG1 + M) (st.woldg1Buf.drop M) =
      Assn.list (buf + OFF_WOLDG1) st.woldg1Buf := by
    rw [dict_list_join (buf + OFF_WOLDG1) hwog1]; exact congrArg _ (List.take_append_drop M st.woldg1Buf)
  have h5 : Assn.list (buf + OFF_WOLDG2) st.woldg2 * Assn.list (buf + OFF_WOLDG2 + M) (st.woldg2Buf.drop M) =
      Assn.list (buf + OFF_WOLDG2) st.woldg2Buf := by
    rw [dict_list_join (buf + OFF_WOLDG2) hwog2]; exact congrArg _ (List.take_append_drop M st.woldg2Buf)
  rw [← h1, ← h2, ← h3, ← h4, ← h5]; dsimp only [M]; ac_rfl

set_option maxHeartbeats 400000 in
private theorem bgStep_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program}
    {f bi bc bp bins bclr bcom Kbi Kbc Kbp Kbins Kbclr Kbcom : ℕ}
    (hp : p.procs[f]? = some (bgStep bi bc bp bins bclr bcom))
    (hbi : OMeets (Oracle.priv isPriv) w p bi
      (((bgStepIdleSpec w).withCost fun _ _ => Kbi).toOSpec Unit))
    (hbc : OMeets (Oracle.priv isPriv) w p bc
      (((bgStepCopySpec w).withCost fun _ _ => Kbc).toOSpec Unit))
    (hbp : OMeets (Oracle.priv isPriv) w p bp
      (((bgStepPickSpec w).withCost fun _ _ => Kbp).toOSpec Unit))
    (hbins : OMeets (Oracle.priv isPriv) w p bins
      (((bgStepInsertSpec w).withCost fun _ _ => Kbins).toOSpec Unit))
    (hbclr : OMeets (Oracle.priv isPriv) w p bclr
      (((bgStepClearSpec w).withCost fun _ _ => Kbclr).toOSpec Unit))
    (hbcom : OMeets (Oracle.priv isPriv) w p bcom
      (((bgStepCommitSpec w).withCost fun _ _ => Kbcom).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((bgStepSpec w).withCost fun _ _ =>
      Kbi + Kbc + Kbp + Kbins + Kbclr + Kbcom + 260).toOSpec Unit) := by
  sep_enter ⟨k, st⟩
  have hsafe : BgStepSafe w k st := h
  obtain ⟨hwf, hk_ge, hmem_w, hk_hdr, hs_hdr, hlogk_hdr, hhv, hhq_ok,
    hidle_pre, hcopy_pre, hins_pre, hclr_pre, hcom_pre⟩ := h
  rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
    w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hwf_st : st.WF k :=
    ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
     w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  dsimp only [DictBigState.toAssn, DictBigState.fixedAssn, DictBigState.dynAssn, OFF_FIXED]
  sep_words
  have hk1 : 1 ≤ k := by unfold K0 at hk_ge; omega
  have hs_le : dictS k ≤ 2 * k := dictS_le hk1
  have harena_pos : 0 < st.arena.length := by rw [w20]; unfold dictArenaMax; omega
  have hbuf_ar : buf + offArena k + dictArenaMax k ≤ 2 ^ w := by
    have := ‹st.arena ≠ [] → buf + offArena k + st.arena.length ≤ 2 ^ w›
      (List.ne_nil_of_length_pos harena_pos)
    omega
  have hbuf_fix : buf + OFF_FIXED ≤ 2 ^ w := by
    have : OFF_FIXED ≤ offArena k := by unfold offArena; omega
    omega
  have hfr : bgFixedRest buf st =
      Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
      Assn.list (buf + OFF_P) st.pBuf * Assn.list (buf + OFF_MU) st.muBuf *
      Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
      Assn.list (buf + OFF_WG1) st.wg1Buf * Assn.list (buf + OFF_WG2) st.wg2Buf *
      Assn.list (buf + OFF_WOLDG1) st.woldg1Buf * Assn.list (buf + OFF_WOLDG2) st.woldg2Buf *
      Assn.list (buf + OFF_SCRATCH) st.scr := rfl
  have hdyn_fold :
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
      Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
      Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
      Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
      Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st.dynAssn buf k := rfl
  sep_apply hfr.symm
  sep_apply hdyn_fold
  set ws0 := st.hdr.getD HDR_WSTATE 0
  set M0 := st.hdr.getD HDR_M 0
  set bk0 := st.hdr.getD HDR_BK 0
  have hws_get : st.hdr[15]'(by omega) = ws0 := by
    unfold ws0 HDR_WSTATE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hk_get : st.hdr[0]'(by omega) = k := by
    rw [← hk_hdr]; unfold HDR_K; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hs_get : st.hdr[6]'(by omega) = dictS k := by
    rw [← hs_hdr]; unfold HDR_S; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  -- Pointer equalities and overflow bounds
  have h4k_lt : 4 * k < 2 ^ w := by unfold offArena at hbuf_ar; omega
  have h64s_lt : 64 * dictS k < 2 ^ w := by unfold offArena META_STRIDE at hbuf_ar; omega
  have h2k_lt : 2 * k < 2 ^ w := by omega
  have h2k1_lt : 2 * k + 1 < 2 ^ w := by unfold offArena at hbuf_ar; omega
  have h20s_lt : 20 * dictS k < 2 ^ w := by unfold offArena dictBQ at hbuf_ar; omega
  have hpPN_eq : buf + 3200 + 4 * k = buf + offPoolNext k := by
    unfold offPoolNext OFF_FIXED; omega
  have hpM_eq : buf + offPoolNext k + k = buf + offMeta k := by
    unfold offMeta offPoolNext; omega
  have hpQ_eq : buf + offMeta k + 64 * dictS k = buf + offQueue k := by
    unfold offQueue offMeta META_STRIDE; omega
  have hpQT_eq : buf + offQueue k + 2 * k + 1 = buf + offQTab k := by
    unfold offQTab offQueue; omega
  have hpWB_eq : buf + offQTab k + 20 * dictS k = buf + offWBuf k := by
    unfold offWBuf offQTab dictBQ; omega
  have hpP2_eq : buf + offWBuf k + k = buf + offPow2 k := by
    unfold offPow2 offWBuf; omega
  have hpAr_eq : buf + offPow2 k + k + 1 = buf + offArena k := by
    unfold offArena offPow2; omega
  have hpPN_lt : buf + offPoolNext k < 2 ^ w := by unfold offArena offPoolNext at *; omega
  have hpM_lt : buf + offMeta k < 2 ^ w := by unfold offArena offMeta at *; omega
  have hpQ_lt : buf + offQueue k < 2 ^ w := by unfold offArena offQueue at *; omega
  have hpQ2k_lt : buf + offQueue k + 2 * k < 2 ^ w := by unfold offArena offQueue at *; omega
  have hpQT_lt : buf + offQTab k < 2 ^ w := by unfold offArena offQTab at *; omega
  have hpWB_lt : buf + offWBuf k < 2 ^ w := by unfold offArena offWBuf at *; omega
  have hpP2_lt : buf + offPow2 k < 2 ^ w := by unfold offArena offPow2 at *; omega
  have hpP2k_lt : buf + offPow2 k + k < 2 ^ w := by unfold offArena offPow2 at *; omega
  have hpAr_lt : buf + offArena k < 2 ^ w := by unfold dictArenaMax at hbuf_ar; omega
  have h64_w : 64 < 2 ^ w := by
    have : 700 * (k + 1) < 2 ^ w := hmem_w
    unfold K0 at hk_ge; omega
  -- Step through header reads and pointer computation on the 3-atom heap
  sep_step -- ws
  sep_step -- k
  sep_step -- s
  subst ws k_1 s
  rw [hws_get, hk_get, hs_get]
  sep_step -- pPool
  sep_step -- pPoolNext
  subst pPoolNext; rw [hpPN_eq]
  sep_step -- pMeta
  subst pMeta; rw [hpM_eq]
  sep_step -- pQueue
  subst pQueue; rw [hpQ_eq]
  sep_step -- pQTab
  subst pQTab; rw [hpQT_eq]
  sep_step -- pWBuf
  subst pWBuf; rw [hpWB_eq]
  sep_step -- pPow2
  subst pPow2; rw [hpP2_eq]
  sep_step -- pArena
  subst pArena; rw [hpAr_eq]
  -- Dispatch on ws0 = 0..5
  sep_step -- if ws == 0
  · -- ws = 0: IDLE
    sep_apply hdyn_fold.symm
    have hpre0 := hidle_pre hcond
    sep_step; sep_step -- bi(buf, pMeta, pQueue)
    set r := bgIdlePure st.hdr st.marr st.queue
    set st1 : DictBigState := ({ st with hdr := r.1, marr := r.2 })
    have hpost0 : BgStepPost st st1 := by
      dsimp only [ws0] at hcond
      unfold BgStepPost; simp only [hcond, ↓reduceIte]; rfl
    have hwf1 : st1.WF k := bgStepPost_wf hsafe hpost0
    have hbf : Assn.list buf r.1 * bgFixedRest buf st = st1.fixedAssn buf := by
      rw [hfr]; simp only [DictBigState.fixedAssn, st1, mul_assoc]
    have hbd : Assn.list (buf + 3200) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
        Assn.list (buf + offMeta k) r.2 * Assn.list (buf + offQueue k) st.queue *
        Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
        Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
        Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st1.dynAssn buf k := rfl
    have hba : st1.fixedAssn buf * st1.dynAssn buf k = st1.toAssn buf k := rfl
    sep_apply hbf; sep_apply hbd; sep_apply hba
    sep_run
  · sep_step -- skip nop
    sep_step -- if ws == 1
    · -- ws = 1: COPY
      sep_apply hdyn_fold.symm
      have hpre1 := hcopy_pre hcond_1
      sep_step; sep_step -- bc(...)
      set r := bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2
      set st1 : DictBigState := ({ st with hdr := r.1, wBuf := r.2 })
      have hpost1 : BgStepPost st st1 := by
        dsimp only [ws0] at hcond_1
        unfold BgStepPost; simp only [hcond_1, Nat.reduceEqDiff, ↓reduceIte]; rfl
      have hwf1 : st1.WF k := bgStepPost_wf hsafe hpost1
      have hbf : Assn.list buf r.1 * bgFixedRest buf st = st1.fixedAssn buf := by
        rw [hfr]; simp only [DictBigState.fixedAssn, st1, mul_assoc]
      have hbd : Assn.list (buf + 3200) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
          Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
          Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) r.2 *
          Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
          Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st1.dynAssn buf k := rfl
      have hba : st1.fixedAssn buf * st1.dynAssn buf k = st1.toAssn buf k := rfl
      sep_apply hbf; sep_apply hbd; sep_apply hba
      sep_run
    · sep_step -- skip nop
      sep_step -- if ws == 2
      · -- ws = 2: PICK_G
        have hM3 : 3 ≤ M0 := hhv.2.2.2.2.2.1
        have hM24 : M0 ≤ 24 := hhv.2.2.2.2.2.2.1
        have hbk2M : bk0 * (2 * M0) < 2 ^ w := by
          have h48 : 48 * bk0 < 2 ^ w := hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hle : bk0 * (2 * M0) ≤ 48 * bk0 := by
            calc bk0 * (2 * M0) ≤ bk0 * 48 := Nat.mul_le_mul_left _ (by omega)
              _ = 48 * bk0 := by ring
          omega
        obtain ⟨hps_len, hmus_len, hwg1_len, hwg2_len, _, _⟩ := bgSlice_lens hwf_st hM24
        have hps_lim : Limbs bk0 st.ps := hhv.2.2.2.2.2.2.2.1
        have hmus_lim : Limbs bk0 st.mus := hhv.2.2.2.2.2.2.2.2.1
        have hbk1 : 1 ≤ bk0 := hhv.2.2.2.2.2.2.2.2.2.1
        have h2bkw : 2 * bk0 ≤ w := hhv.2.2.2.2.2.2.2.2.2.2.1
        have hq6 : st.hdr.getD HDR_Q 0 + 6 ≤ bk0 * (2 * M0) :=
          hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hP_pow : (2 ^ bk0) ^ (M0 - 1) < Nat.ofDigits (2 ^ bk0) st.ps :=
          hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hmu_val : Nat.ofDigits (2 ^ bk0) st.mus =
            (2 ^ bk0) ^ (2 * M0) / Nat.ofDigits (2 ^ bk0) st.ps :=
          hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        sep_apply bgSplit2 hwf_st hM24 buf
        sep_step; sep_step -- bp(buf)
        have hwg1'_len : wg1'.length = M0 := ‹wg1'.length = M0›
        have hwg2'_len : wg2'.length = M0 := ‹wg2'.length = M0›
        have hscr'_len : scr'.length = 815 := ‹scr'.length = 815›
        set st1 : DictBigState := ({ st with
          hdr := ((st.hdr.set HDR_WPOS 0).set HDR_WCOLL 0).set HDR_WSTATE 3
          wg1Buf := wg1' ++ st.wg1Buf.drop M0
          wg2Buf := wg2' ++ st.wg2Buf.drop M0
          scr := scr' })
        have hpost2 : BgStepPost st st1 := by
          dsimp only [ws0] at hcond_2
          unfold BgStepPost; simp only [hcond_2, Nat.reduceEqDiff, ↓reduceIte]
          exact ⟨wg1', wg2', scr', hwg1'_len, hwg2'_len, hscr'_len, ‹Limbs bk0 wg1'›,
            ‹Limbs bk0 wg2'›, ‹Nat.ofDigits (2 ^ bk0) wg1' < _›,
            ‹Nat.ofDigits (2 ^ bk0) wg2' < _›, rfl⟩
        have hwf1 : st1.WF k := bgStepPost_wf hsafe hpost2
        sep_apply bgJoin2 hwf_st hM24 buf hwg1'_len hwg2'_len
        sep_run
      · sep_step -- skip nop
        sep_step -- if ws == 3
        · -- ws = 3: INSERT_G
          have hM24 : M0 ≤ 24 := hhv.2.2.2.2.2.2.1
          have hpre3 := hins_pre hcond_3
          obtain ⟨hps_len, hmus_len, hwg1_len, hwg2_len, hwog1_len, hwog2_len⟩ :=
            bgSlice_lens hwf_st hM24
          have hpre3_1 := hpre3.1
          have hpre3_2 := hpre3.2
          sep_apply bgSplit3 hwf_st hM24 buf
          sep_step; sep_step -- bins(...)
          have hscr'_len : scr'.length = 815 := ‹scr'.length = 815›
          set r := bgInsertPure st.hdr st.a1s st.a2s st.ps st.wg1 st.wg2 st.woldg1 st.woldg2
            st.pool st.marr st.wBuf st.arena
          have hr_og1_len : r.2.1.length = M0 := by
            unfold r
            by_cases hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0
            · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte]; exact hwog1_len
            · have hmb := hpre3.2 (by omega)
              dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte]
              exact (bgInstallBucketPure_lengths hM24 hwg1_len hwg2_len hwog1_len hwog2_len hmb).2.1
          have hr_og2_len : r.2.2.1.length = M0 := by
            unfold r
            by_cases hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0
            · dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte]; exact hwog2_len
            · have hmb := hpre3.2 (by omega)
              dsimp only [bgInsertPure]; simp only [hlt, ↓reduceIte]
              exact (bgInstallBucketPure_lengths hM24 hwg1_len hwg2_len hwog1_len hwog2_len hmb).2.2.1
          set st1 : DictBigState := ({ st with
            hdr := r.1, woldg1Buf := r.2.1 ++ st.woldg1Buf.drop M0,
            woldg2Buf := r.2.2.1 ++ st.woldg2Buf.drop M0, scr := scr',
            marr := r.2.2.2.1, arena := r.2.2.2.2 })
          have hpost3 : BgStepPost st st1 := by
            dsimp only [ws0] at hcond_3
            unfold BgStepPost; simp only [hcond_3, Nat.reduceEqDiff, ↓reduceIte]
            exact ⟨scr', hscr'_len, rfl⟩
          have hwf1 : st1.WF k := bgStepPost_wf hsafe hpost3
          sep_apply bgJoin3 hwf_st hM24 buf hr_og1_len hr_og2_len
          sep_run
        · sep_step -- skip nop
          sep_step -- if ws == 4
          · -- ws = 4: CLEAR_G
            have hM24 : M0 ≤ 24 := hhv.2.2.2.2.2.2.1
            have hpre4 := hclr_pre hcond_4
            obtain ⟨hps_len, hmus_len, hwg1_len, hwg2_len, _, _⟩ := bgSlice_lens hwf_st hM24
            sep_apply bgSplit4 hwf_st hM24 buf
            sep_step; sep_step -- bclr(...)
            have hscr'_len : scr'.length = 815 := ‹scr'.length = 815›
            set r := bgClearPure st.hdr st.a1s st.a2s st.ps st.wg1 st.wg2 st.pool st.wBuf st.arena
            set st1 : DictBigState := ({ st with hdr := r.1, scr := scr', arena := r.2 })
            have hpost4 : BgStepPost st st1 := by
              dsimp only [ws0] at hcond_4
              unfold BgStepPost; simp only [hcond_4, Nat.reduceEqDiff, ↓reduceIte]
              exact ⟨scr', hscr'_len, rfl⟩
            have hwf1 : st1.WF k := bgStepPost_wf hsafe hpost4
            sep_apply bgJoin4 hwf_st hM24 buf
            sep_run
          · sep_step -- skip nop
            sep_step -- if ws == 5
            · -- ws = 5: COMMIT
              have hM24 : M0 ≤ 24 := hhv.2.2.2.2.2.2.1
              have hpre5 := hcom_pre hcond_5
              obtain ⟨hps_len, hmus_len, _, _, hwog1_len, hwog2_len⟩ := bgSlice_lens hwf_st hM24
              have hpre5_1 := hpre5.1
              have hpre5_2 := hpre5.2
              have hhqc_len : st.hqCoeffs.length = 20 := listChunks_length _ _ _
              sep_apply bgSplit5 hwf_st hM24 buf
              sep_step -- bcom(...)
              have hscr'_len : scr'.length = 815 := ‹scr'.length = 815›
              set r := bgCommitPure st.hdr st.a1s st.a2s st.ps st.hqCoeffs st.woldg1 st.woldg2
                st.pool st.marr st.queue st.qtab st.wBuf st.arena
              set st1 : DictBigState := ({ st with
                hdr := r.1, scr := scr', marr := r.2.1, queue := r.2.2.1,
                qtab := r.2.2.2.1, arena := r.2.2.2.2 })
              have hpost5 : BgStepPost st st1 := by
                dsimp only [ws0] at hcond_5
                unfold BgStepPost
                simp only [hcond_5, Nat.reduceEqDiff, ↓reduceIte]
                exact ⟨scr', hscr'_len, rfl⟩
              have hwf1 : st1.WF k := bgStepPost_wf hsafe hpost5
              sep_apply bgJoin5 hwf_st hM24 buf
              sep_run
            · -- ws ≥ 6: no-op
              have hbf : Assn.list buf st.hdr * bgFixedRest buf st = st.fixedAssn buf := by
                rw [hfr]; simp only [DictBigState.fixedAssn, mul_assoc]
              have hba : st.fixedAssn buf * st.dynAssn buf k = st.toAssn buf k := rfl
              sep_apply hbf; sep_apply hba
              have hpost6 : BgStepPost st st := by
                dsimp only [ws0] at hcond hcond_1 hcond_2 hcond_3 hcond_4 hcond_5
                unfold BgStepPost
                simp only [hcond, hcond_1, hcond_2, hcond_3, hcond_4, hcond_5, ↓reduceIte]
              sep_run

theorem bgStep_meetsPriv {w : ℕ} {p : Program}
    {f bi bc bp bins bclr bcom Kbi Kbc Kbp Kbins Kbclr Kbcom : ℕ}
    (hp : p.procs[f]? = some (bgStep bi bc bp bins bclr bcom))
    (hbi : MeetsPriv w p bi ((bgStepIdleSpec w).withCost fun _ _ => Kbi))
    (hbc : MeetsPriv w p bc ((bgStepCopySpec w).withCost fun _ _ => Kbc))
    (hbp : MeetsPriv w p bp ((bgStepPickSpec w).withCost fun _ _ => Kbp))
    (hbins : MeetsPriv w p bins ((bgStepInsertSpec w).withCost fun _ _ => Kbins))
    (hbclr : MeetsPriv w p bclr ((bgStepClearSpec w).withCost fun _ _ => Kbclr))
    (hbcom : MeetsPriv w p bcom ((bgStepCommitSpec w).withCost fun _ _ => Kbcom)) :
    MeetsPriv w p f ((bgStepSpec w).withCost fun _ _ =>
      Kbi + Kbc + Kbp + Kbins + Kbclr + Kbcom + 260) :=
  fun isPriv => bgStep_omeets isPriv hp (hbi isPriv) (hbc isPriv) (hbp isPriv)
    (hbins isPriv) (hbclr isPriv) (hbcom isPriv)

theorem bgStep_meetsPrivO {w : ℕ} {p : Program} {f bi bc bp bins bclr bcom : ℕ}
    (hp : p.procs[f]? = some (bgStep bi bc bp bins bclr bcom))
    (hbi : MeetsPrivO w p bi (bgStepIdleSpec w) fun _ _ => 1)
    (hbc : MeetsPrivO w p bc (bgStepCopySpec w) fun _ _ => 1)
    (hbp : MeetsPrivO w p bp (bgStepPickSpec w) fun _ _ => 1)
    (hbins : MeetsPrivO w p bins (bgStepInsertSpec w) fun _ _ => 1)
    (hbclr : MeetsPrivO w p bclr (bgStepClearSpec w) fun _ _ => 1)
    (hbcom : MeetsPrivO w p bcom (bgStepCommitSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgStepSpec w) fun _ _ => 1 := by
  obtain ⟨Kbi, hKbi⟩ := hbi
  obtain ⟨Kbc, hKbc⟩ := hbc
  obtain ⟨Kbp, hKbp⟩ := hbp
  obtain ⟨Kbins, hKbins⟩ := hbins
  obtain ⟨Kbclr, hKbclr⟩ := hbclr
  obtain ⟨Kbcom, hKbcom⟩ := hbcom
  exact MeetsPrivO.of_meetsPriv (bgStep_meetsPriv hp hKbi hKbc hKbp hKbins hKbclr hKbcom)
    ⟨Kbi + Kbc + Kbp + Kbins + Kbclr + Kbcom + 260, fun _ => by dsimp only; omega⟩

theorem bgStep_meets {w : ℕ} {p : Program}
    {f bi bc bp bins bclr bcom Kbi Kbc Kbp Kbins Kbclr Kbcom : ℕ}
    (hp : p.procs[f]? = some (bgStep bi bc bp bins bclr bcom))
    (hbi : Meets w p bi ((bgStepIdleSpec w).withCost fun _ _ => Kbi))
    (hbc : Meets w p bc ((bgStepCopySpec w).withCost fun _ _ => Kbc))
    (hbp : Meets w p bp ((bgStepPickSpec w).withCost fun _ _ => Kbp))
    (hbins : Meets w p bins ((bgStepInsertSpec w).withCost fun _ _ => Kbins))
    (hbclr : Meets w p bclr ((bgStepClearSpec w).withCost fun _ _ => Kbclr))
    (hbcom : Meets w p bcom ((bgStepCommitSpec w).withCost fun _ _ => Kbcom)) :
    Meets w p f ((bgStepSpec w).withCost fun _ _ =>
      Kbi + Kbc + Kbp + Kbins + Kbclr + Kbcom + 260) :=
  meets_iff_omeets_none.mpr <| bgStep_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hbi) (meets_iff_omeets_none.mp hbc)
    (meets_iff_omeets_none.mp hbp) (meets_iff_omeets_none.mp hbins)
    (meets_iff_omeets_none.mp hbclr) (meets_iff_omeets_none.mp hbcom)

theorem bgStep_meetsO {w : ℕ} {p : Program} {f bi bc bp bins bclr bcom : ℕ}
    (hp : p.procs[f]? = some (bgStep bi bc bp bins bclr bcom))
    (hbi : MeetsO w p bi (bgStepIdleSpec w) fun _ _ => 1)
    (hbc : MeetsO w p bc (bgStepCopySpec w) fun _ _ => 1)
    (hbp : MeetsO w p bp (bgStepPickSpec w) fun _ _ => 1)
    (hbins : MeetsO w p bins (bgStepInsertSpec w) fun _ _ => 1)
    (hbclr : MeetsO w p bclr (bgStepClearSpec w) fun _ _ => 1)
    (hbcom : MeetsO w p bcom (bgStepCommitSpec w) fun _ _ => 1) :
    MeetsO w p f (bgStepSpec w) fun _ _ => 1 := by
  obtain ⟨Kbi, hKbi⟩ := hbi
  obtain ⟨Kbc, hKbc⟩ := hbc
  obtain ⟨Kbp, hKbp⟩ := hbp
  obtain ⟨Kbins, hKbins⟩ := hbins
  obtain ⟨Kbclr, hKbclr⟩ := hbclr
  obtain ⟨Kbcom, hKbcom⟩ := hbcom
  exact MeetsO.of_meets (bgStep_meets hp hKbi hKbc hKbp hKbins hKbclr hKbcom)
    ⟨Kbi + Kbc + Kbp + Kbins + Kbclr + Kbcom + 260, fun _ => by dsimp only; omega⟩

/-- Module packaging `evalKeyBuckets` and `bgStep`. -/
def dictBgStepMod : Module String :=
  ⟨[("evalKeyBuckets", fun idx => evalKeyBuckets (idx "evalKeyZ") (idx "evalPolyBucket")),
    ("bgStep", fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy") (idx "bgStepPick")
      (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))]⟩

end Vizing.Dict
