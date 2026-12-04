module

public import Vizing.Dict.ProgBgStep
public import WordRAM.Space
import Vizing.Dict.StdPriv
import Mathlib.Tactic

/-!
# Insertion, enumeration, batch driver, and full linked dictionary program (`ProgDriver`)

Completes the WordRAM dynamic dictionary program:
1. `dictInsertNewFast`: `O(1)` fast-path insertion of a newly appended pool entry `e` into
   `Meta[b].listHead`, `Q_tab[bQ]`, and the rehash queue `Queue`, followed by `dictCbg = 512`
   background worker steps (`bgStep`).
2. `dictInsert`: public insertion (`O(1)` when `isFast`, `O(poolLen + 1)` otherwise).
3. `dictEnum`: deterministic `O(poolLen + 1)` enumeration of all live (`present ≠ 0`) entries,
   used by the restart scheme to rebuild the dictionary.
4. `dictRunOps`: batch driver executing an encoded operation list against the dictionary and
   clearing the `dictMemSize k`-word buffer back to all zeros.
5. `dictMod`, `dictProgram`, `dictProgram_isNonRecursive` (kernel-checked non-recursiveness),
   and `dictProgram_meets` (linking all verified procedures of `dictProgram`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. Multi-step background transition relation and `dictInsertNewFast` -/

/-- One step of the `while step < 512` loop: executes `BgStepPost` if `fallback = 0`, else no-op. -/
def BgStepOrStop (st st' : DictBigState) : Prop :=
  if st.hdr.getD HDR_FALLBACK 0 = 0 then BgStepPost st st' else st' = st

/-- `n` iterations of `BgStepOrStop`. -/
def BgSteps : ℕ → DictBigState → DictBigState → Prop
  | 0, st, st' => st' = st
  | n + 1, st, st' => ∃ stm, BgStepOrStop st stm ∧ BgSteps n stm st'

theorem BgSteps.snoc {n : ℕ} {st0 st1 st2 : DictBigState}
    (h1 : BgSteps n st0 st1) (h2 : BgStepOrStop st1 st2) : BgSteps (n + 1) st0 st2 := by
  induction n generalizing st0 with
  | zero => exact ⟨st2, h1 ▸ h2, rfl⟩
  | succ m ih =>
    obtain ⟨stm, hstep, hrest⟩ := h1
    exact ⟨stm, hstep, ih hrest⟩

/-- Pure intermediate state of `dictInsertNewFast` immediately after updating `PoolNext`, `Meta`,
`Q_tab`, and `Queue`, before the `dictCbg`-step background loop (or after setting `fallback := 1`
when `Q_tab` overflows). -/
def dictInsertNewFastMid (st : DictBigState) (k1 k2 e : ℕ) (scr' : List ℕ) :
    DictBigState × Bool :=
  let b := evalKeyBucketH st k1 k2
  let bQ := evalKeyBucketQ st k1 k2
  let hdr1 := st.hdr.set HDR_TMPBQ bQ
  let mb := META_STRIDE * b
  let oldHead := st.marr.getD (mb + 7) 0
  let pn1 := st.poolNext.set (e - 1) oldHead
  let m1 := st.marr.set (mb + 7) e
  let (qt1, ok) := qTabInsAux st.qtab bQ dictBQ e
  if ok then
    let pend := m1.getD (mb + 5) 0
    let m2 := m1.set (mb + 5) (pend + 1)
    let inQ := m2.getD (mb + 6) 0
    if inQ = 0 then
      let m3 := m2.set (mb + 6) 1
      let qt := hdr1.getD HDR_QTAIL 0
      let q1 := st.queue.set qt b
      let hdr2 := hdr1.set HDR_QTAIL (qt + 1)
      ({ st with hdr := hdr2, scr := scr', poolNext := pn1, marr := m3,
                 queue := q1, qtab := qt1 }, true)
    else
      ({ st with hdr := hdr1, scr := scr', poolNext := pn1, marr := m2, qtab := qt1 }, true)
  else
    ({ st with hdr := hdr1.set HDR_FALLBACK 1, scr := scr', poolNext := pn1,
               marr := m1, qtab := qt1 }, false)

theorem dictInsertNewFastMid_wf {k : ℕ} {st : DictBigState} (hwf : st.WF k)
    {k1 k2 e : ℕ} {scr' : List ℕ} (hscr : scr'.length = 815) :
    (dictInsertNewFastMid st k1 k2 e scr').1.WF k := by
  rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _,
    w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  unfold dictInsertNewFastMid
  dsimp only
  split_ifs
  · refine ⟨by simp [w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr,
      w13, by simp [w14], by simp [w15], by simp [w16], by simp [qTabInsAux_length, w17],
      w18, w19, w20, w21⟩
  · refine ⟨by simp [w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr,
      w13, by simp [w14], by simp [w15], w16, by simp [qTabInsAux_length, w17],
      w18, w19, w20, w21⟩
  · refine ⟨by simp [w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr,
      w13, by simp [w14], by simp [w15], w16, by simp [qTabInsAux_length, w17],
      w18, w19, w20, w21⟩

/-- Relational postcondition of `dictInsertNewFast`: reaches `st'` after `dictCbg` background
worker steps from `dictInsertNewFastMid` (or immediately stops with `fallback = 1` on `Q_tab`
overflow). -/
def DictInsertNewFastPost (k1 k2 e : ℕ) (st st' : DictBigState) : Prop :=
  ∃ scr', scr'.length = 815 ∧
    let r := dictInsertNewFastMid st k1 k2 e scr'
    if r.2 then BgSteps dictCbg r.1 st' else st' = r.1

/-- Fast-path insertion of newly appended pool entry `e` (`1`-based) into `Meta[b].listHead`,
`Q_tab[bQ]`, and `Queue`, followed by `dictCbg = 512` background worker steps. Runs in `O(1)`
worst-case time. -/
wram_def dictInsertNewFast (ekb qins bg : ℕ) (buf, k1, k2, e) {
  k := mem[buf]
  s := mem[buf + 6]
  b := ekb(buf, k1, k2)
  bQ := mem[buf + 31]
  pPoolNext := buf + 3200 + 4 * k
  pMeta := pPoolNext + k
  pQueue := pMeta + 64 * s
  pQTab := pQueue + 2 * k + 1
  mb := 64 * b
  oldHead := mem[pMeta + mb + 7]
  e1 := e - 1
  mem[pPoolNext + e1] := oldHead
  mem[pMeta + mb + 7] := e
  ok := qins(pQTab, bQ, e)
  if ok == 0 {
    mem[buf + 3] := 1
  } else {
    pend := mem[pMeta + mb + 5]
    mem[pMeta + mb + 5] := pend + 1
    inQ := mem[pMeta + mb + 6]
    if inQ == 0 {
      mem[pMeta + mb + 6] := 1
      qt := mem[buf + 14]
      mem[pQueue + qt] := b
      mem[buf + 14] := qt + 1
    }
    step := 0
    while step < 512 {
      fb := mem[buf + 3]
      if fb == 0 {
        u := bg(buf)
      }
      step := step + 1
    }
  }
  return 0
}

/-- Precondition for `dictInsertNewFast`, parameterized by any loop invariant `I` closed under
`BgStepPost` and implying `BgStepSafe` whenever `fallback = 0`. -/
def DictInsertNewFastPre (w k k1 k2 e : ℕ) (st : DictBigState) (I : DictBigState → Prop) : Prop :=
  st.WF k ∧ K0 ≤ k ∧ dictMemSize k < 2 ^ w ∧
  st.hdr.getD HDR_K 0 = k ∧ st.hdr.getD HDR_S 0 = dictS k ∧
  st.hdr.getD HDR_LOGK 0 = dictLogK k ∧
  EvalKeyBucketsPre w st ∧
  1 ≤ e ∧ e ≤ k ∧
  let b := evalKeyBucketH st k1 k2
  let mb := META_STRIDE * b
  st.marr.getD (mb + 5) 0 + 1 < 2 ^ w ∧
  (st.marr.getD (mb + 6) 0 = 0 →
    st.hdr.getD HDR_QTAIL 0 < st.queue.length ∧ st.hdr.getD HDR_QTAIL 0 + 1 < 2 ^ w) ∧
  (∀ scr', scr'.length = 815 → (dictInsertNewFastMid st k1 k2 e scr').2 = true →
    I (dictInsertNewFastMid st k1 k2 e scr').1) ∧
  (∀ s, I s → s.hdr.getD HDR_FALLBACK 0 = 0 → BgStepSafe w k s) ∧
  (∀ s s', I s → s.hdr.getD HDR_FALLBACK 0 = 0 → BgStepPost s s' → I s')

def dictInsertNewFastSpec (w : ℕ) : Spec (ℕ × DictBigState × ℕ × ℕ × ℕ × (DictBigState → Prop)) where
  pre := fun (k, st, k1, k2, e, I) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k1, k2, e] ∧ DictInsertNewFastPre w k k1 k2 e st I⌝ * st.toAssn buf k
  post := fun (k, st, k1, k2, e, I) args v =>
    ⨆ (buf : ℕ) (st' : DictBigState),
      ⌜args = [buf, k1, k2, e] ∧ v = 0 ∧ st'.WF k ∧
        DictInsertNewFastPost k1 k2 e st st' ∧
        ((qTabInsAux st.qtab (evalKeyBucketQ st k1 k2) dictBQ e).2 = true → I st')⌝ *
      st'.toAssn buf k

private def insfFixedRest (buf : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
  Assn.list (buf + OFF_P) st.pBuf * Assn.list (buf + OFF_MU) st.muBuf *
  Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
  Assn.list (buf + OFF_WG1) st.wg1Buf * Assn.list (buf + OFF_WG2) st.wg2Buf *
  Assn.list (buf + OFF_WOLDG1) st.woldg1Buf * Assn.list (buf + OFF_WOLDG2) st.woldg2Buf *
  Assn.list (buf + OFF_SCRATCH) st.scr

private lemma toAssn_split_hdr (buf k : ℕ) (st : DictBigState) :
    st.toAssn buf k = Assn.list buf st.hdr * insfFixedRest buf st * st.dynAssn buf k := by
  unfold DictBigState.toAssn DictBigState.fixedAssn insfFixedRest
  simp only [mul_assoc]

private lemma toAssn_split_insf (buf k : ℕ) (st : DictBigState) :
    st.toAssn buf k =
      st.fixedAssn buf * Assn.list (buf + 3200) st.pool *
      Assn.list (buf + offPoolNext k) st.poolNext * Assn.list (buf + offMeta k) st.marr *
      Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) st.qtab *
      Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offPow2 k) st.pow2 *
      Assn.list (buf + offArena k) st.arena *
      Assn.list (buf + offArena k + dictArenaMax k) st.tailPad := by
  unfold DictBigState.toAssn DictBigState.dynAssn OFF_FIXED
  simp only [mul_assoc]

private def insfDynTail (buf k : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + 3200) st.pool * Assn.list (buf + offWBuf k) st.wBuf *
  Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma dynAssn_split_insf (buf k : ℕ) (st : DictBigState) :
    st.dynAssn buf k =
      Assn.list (buf + offPoolNext k) st.poolNext * Assn.list (buf + offMeta k) st.marr *
      Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) st.qtab *
      insfDynTail buf k st := by
  unfold DictBigState.dynAssn insfDynTail OFF_FIXED
  ac_rfl

private lemma dynAssn_join_insf (buf k : ℕ) (st : DictBigState) (pn m q qt : List ℕ) :
    Assn.list (buf + offPoolNext k) pn * Assn.list (buf + offMeta k) m *
      Assn.list (buf + offQueue k) q * Assn.list (buf + offQTab k) qt *
      insfDynTail buf k st =
    ({ st with poolNext := pn, marr := m, queue := q, qtab := qt } : DictBigState).dynAssn buf k := by
  unfold DictBigState.dynAssn insfDynTail OFF_FIXED
  dsimp only; ac_rfl

private lemma dict_getD_set_ne {xs : List ℕ} {i j v : ℕ} (h : i ≠ j) :
    (xs.set j v).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h.symm]

set_option maxHeartbeats 400000 in
private theorem dictInsertNewFast_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f ekb qins bg Kekb Kqi Kbg : ℕ}
    (hp : p.procs[f]? = some (dictInsertNewFast ekb qins bg))
    (hekb : OMeets (Oracle.priv isPriv) w p ekb
      (((evalKeyBucketsSpec w).withCost fun _ _ => Kekb).toOSpec Unit))
    (hqi : OMeets (Oracle.priv isPriv) w p qins
      (((qTabInsertSpec w).withCost fun _ _ => Kqi).toOSpec Unit))
    (hbg : OMeets (Oracle.priv isPriv) w p bg
      (((bgStepSpec w).withCost fun _ _ => Kbg).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictInsertNewFastSpec w).withCost fun _ _ =>
      Kekb + Kqi + 512 * (Kbg + 60) + 280).toOSpec Unit) := by
  sep_enter ⟨k, st, k1, k2, e, I⟩
  obtain ⟨hwf, hk_ge, hmem_w, hk_hdr, hs_hdr, hlogk_hdr, hekb_pre, he1, hek,
    hpend_lt, hinq_pre, hI_mid, hI_safe, hI_step⟩ := h
  rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
    w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hwf_st : st.WF k :=
    ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
     w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  -- Extract word bounds from `st.toAssn buf k`
  sep_apply toAssn_split_insf buf k st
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
  have h20_w : 20 < 2 ^ w := by have : 700 * (k + 1) < 2 ^ w := hmem_w; unfold K0 at hk_ge; omega
  have h512_w : 512 < 2 ^ w := by have : 700 * (k + 1) < 2 ^ w := hmem_w; unfold K0 at hk_ge; omega
  -- Fold back to `hdr * insfFixedRest * dynAssn` to read k and s
  sep_apply (toAssn_split_insf buf k st).symm
  sep_apply toAssn_split_hdr buf k st
  have hk_get : st.hdr[0]'(by omega) = k := by
    rw [← hk_hdr]; unfold HDR_K; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hs_get : st.hdr[6]'(by omega) = dictS k := by
    rw [← hs_hdr]; unfold HDR_S; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hhdr_w : buf + st.hdr.length ≤ 2 ^ w := by unfold OFF_FIXED at hbuf_fix; omega
  sep_step -- k := mem[buf]
  sep_step -- s := mem[buf + 6]
  subst k_1 s
  rw [hk_get, hs_get]
  -- Fold `hdr * insfFixedRest` back to `st.fixedAssn buf` for `ekb`
  have hfix_fold : Assn.list buf st.hdr * insfFixedRest buf st = st.fixedAssn buf := by
    unfold DictBigState.fixedAssn insfFixedRest; simp only [mul_assoc]
  sep_apply hfix_fold
  sep_step -- b := ekb(buf, k1, k2)
  have hscr'_len : scr'.length = 815 := ‹scr'.length = 815›
  set b0 := evalKeyBucketH st k1 k2
  set bQ0 := evalKeyBucketQ st k1 k2
  set st0 : DictBigState := ({ st with hdr := st.hdr.set HDR_TMPBQ bQ0, scr := scr' })
  have hhdr0_len : st0.hdr.length = 32 := by simp [st0, w1]
  have hb0_lt : b0 < dictS k := by
    unfold b0 evalKeyBucketH dictS
    rw [hlogk_hdr]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbQ0_lt : bQ0 < dictS k := by
    unfold bQ0 evalKeyBucketQ dictS
    rw [hlogk_hdr]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  -- Split `st0.fixedAssn` to read `bQ` and `st.dynAssn` to access `poolNext, marr, queue, qtab`
  have hfix0_unfold : st0.fixedAssn buf = Assn.list buf st0.hdr * insfFixedRest buf st0 := by
    unfold DictBigState.fixedAssn insfFixedRest; simp only [mul_assoc]
  sep_apply hfix0_unfold
  sep_apply dynAssn_split_insf buf k st
  have h31_get : st0.hdr[31]'(by omega) = bQ0 := by
    dsimp only [st0, HDR_TMPBQ]; exact List.getElem_set_self (by simp [w1])
  -- Pointer arithmetic bounds
  have h4k_lt : 4 * k < 2 ^ w := by unfold offArena at hbuf_ar; omega
  have h64s_lt : 64 * dictS k < 2 ^ w := by unfold offArena META_STRIDE at hbuf_ar; omega
  have h2k_lt : 2 * k < 2 ^ w := by omega
  have h2k1_lt : 2 * k + 1 < 2 ^ w := by unfold offArena at hbuf_ar; omega
  have hpPN_eq : buf + 3200 + 4 * k = buf + offPoolNext k := by
    unfold offPoolNext OFF_FIXED; omega
  have hpM_eq : buf + offPoolNext k + k = buf + offMeta k := by
    unfold offMeta offPoolNext; omega
  have hpQ_eq : buf + offMeta k + 64 * dictS k = buf + offQueue k := by
    unfold offQueue offMeta META_STRIDE; omega
  have hpQT_eq : buf + offQueue k + 2 * k + 1 = buf + offQTab k := by
    unfold offQTab offQueue; omega
  have hpPN_lt : buf + offPoolNext k < 2 ^ w := by unfold offArena offPoolNext at *; omega
  have hpM_lt : buf + offMeta k < 2 ^ w := by unfold offArena offMeta at *; omega
  have hpQ_lt : buf + offQueue k < 2 ^ w := by unfold offArena offQueue at *; omega
  have hpQ2k_lt : buf + offQueue k + 2 * k < 2 ^ w := by unfold offArena offQueue at *; omega
  have hpQT_lt : buf + offQTab k < 2 ^ w := by unfold offArena offQTab at *; omega
  have hmb_le : META_STRIDE * (b0 + 1) ≤ st.marr.length := by
    rw [w15]; exact Nat.mul_le_mul_left _ (by omega)
  have h64b_lt : 64 * b0 < 2 ^ w := by unfold META_STRIDE at hmb_le; omega
  have h64b7 : 64 * b0 + 7 < st.marr.length := by unfold META_STRIDE at hmb_le; omega
  have hqtab_bQ : dictBQ * (bQ0 + 1) ≤ st.qtab.length := by
    rw [w17]; exact Nat.mul_le_mul_left _ (by omega)
  have hpM_w : buf + offMeta k + st.marr.length ≤ 2 ^ w := by
    rw [w15]; unfold offArena offMeta META_STRIDE at *; omega
  have hpPN_w : buf + offPoolNext k + st.poolNext.length ≤ 2 ^ w := by
    rw [w14]; unfold offArena offPoolNext at *; omega
  have hpQ_w : buf + offQueue k + st.queue.length ≤ 2 ^ w := by
    rw [w16]; unfold offArena offQueue at *; omega
  sep_step -- bQ := mem[buf + 31]
  subst bQ; rw [h31_get]
  sep_step -- pPoolNext
  subst pPoolNext; rw [hpPN_eq]
  sep_step -- pMeta
  subst pMeta; rw [hpM_eq]
  sep_step -- pQueue
  subst pQueue; rw [hpQ_eq]
  sep_step -- pQTab
  subst pQTab; rw [hpQT_eq]
  sep_step -- mb := 64 * b0
  have hsub7 : buf + offMeta k + 64 * b0 + 7 - (buf + offMeta k) = 64 * b0 + 7 := by omega
  have hsub5 : buf + offMeta k + 64 * b0 + 5 - (buf + offMeta k) = 64 * b0 + 5 := by omega
  have hsub6 : buf + offMeta k + 64 * b0 + 6 - (buf + offMeta k) = 64 * b0 + 6 := by omega
  have hold_get : st.marr[64 * b0 + 7]'(by unfold META_STRIDE at hmb_le; omega) =
      st.marr.getD (META_STRIDE * b0 + 7) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem st.marr 0 (by unfold META_STRIDE at hmb_le; omega)).symm
  sep_step -- oldHead := mem[pMeta + mb + 7]
  subst oldHead; simp only [hsub7]; rw [hold_get]
  sep_step -- e1 := e - 1
  sep_step -- mem[pPoolNext + e1] := oldHead
  sep_step -- mem[pMeta + mb + 7] := e
  simp only [hsub7]
  set pn1 := st.poolNext.set (e - 1) (st.marr.getD (META_STRIDE * b0 + 7) 0)
  set m1 := st.marr.set (64 * b0 + 7) e
  have hm1_len : m1.length = META_STRIDE * dictS k := by simp [m1, w15]
  sep_step -- ok := qins(pQTab, bQ0, e)
  -- Name `(qt1, okBool)` BEFORE branching so `sep_run` never unfolds `qTabInsAux`!
  obtain ⟨qt1, okBool, hq_eq⟩ : ∃ a b, qTabInsAux st.qtab bQ0 dictBQ e = (a, b) := ⟨_, _, rfl⟩
  rw [hq_eq] at hok ⊢
  dsimp only at hok ⊢
  subst ok
  sep_step -- if ok == 0
  · -- ok = 0 => okBool = false => fallback := 1
    have hokF : okBool = false := by cases okBool <;> simp at hcond ⊢
    sep_step -- mem[buf + 3] := 1
    set stF : DictBigState := ({ st with
      hdr := st0.hdr.set HDR_FALLBACK 1, scr := scr', poolNext := pn1, marr := m1, qtab := qt1 })
    have hstF_eq : stF = (dictInsertNewFastMid st k1 k2 e scr').1 := by
      unfold dictInsertNewFastMid
      dsimp only [stF, st0, b0, bQ0, pn1, m1, HDR_FALLBACK, META_STRIDE]
      rw [hq_eq, hokF]; simp
    have hmid_snd : (dictInsertNewFastMid st k1 k2 e scr').2 = false := by
      unfold dictInsertNewFastMid; dsimp only [bQ0]; rw [hq_eq, hokF]; simp
    have hwfF : stF.WF k := by rw [hstF_eq]; exact dictInsertNewFastMid_wf hwf_st hscr'_len
    have hpostF : DictInsertNewFastPost k1 k2 e st stF :=
      ⟨scr', hscr'_len, by dsimp only; rw [hmid_snd, ← hstF_eq]; simp⟩
    have hbf : Assn.list buf stF.hdr * insfFixedRest buf st0 = stF.fixedAssn buf := by
      unfold DictBigState.fixedAssn insfFixedRest; simp only [stF, st0, mul_assoc]
    have hbd : Assn.list (buf + offPoolNext k) pn1 * Assn.list (buf + offMeta k) m1 *
        Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) qt1 *
        insfDynTail buf k st = stF.dynAssn buf k := dynAssn_join_insf buf k st pn1 m1 st.queue qt1
    have hba : stF.fixedAssn buf * stF.dynAssn buf k = stF.toAssn buf k := rfl
    sep_apply hbf; sep_apply hbd; sep_apply hba
    sep_run
    all_goals first
      | omega
      | exact fun h => by rw [hokF] at h; cases h
  · -- ok ≠ 0 => okBool = true
    have hokT : okBool = true := by cases okBool <;> simp at hcond ⊢
    have hpend_get : m1[64 * b0 + 5]'(by unfold META_STRIDE at hmb_le; omega) =
        st.marr.getD (META_STRIDE * b0 + 5) 0 := by
      dsimp only [m1]
      rw [List.getElem_set_ne (by omega)]
      unfold META_STRIDE; exact (List.getD_eq_getElem st.marr 0 (by unfold META_STRIDE at hmb_le; omega)).symm
    sep_step; sep_step -- reassoc; pend := mem[pMeta + mb + 5]
    subst pend; rw [hpend_get]
    sep_step; sep_step -- reassoc; mem[pMeta + mb + 5] := pend + 1
    set m2 := m1.set (64 * b0 + 5) (st.marr.getD (META_STRIDE * b0 + 5) 0 + 1)
    have hm2_len : m2.length = META_STRIDE * dictS k := by simp [m2, hm1_len]
    have hinq_get : m2[64 * b0 + 6]'(by unfold META_STRIDE at hmb_le; omega) =
        st.marr.getD (META_STRIDE * b0 + 6) 0 := by
      dsimp only [m2, m1]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      unfold META_STRIDE; exact (List.getD_eq_getElem st.marr 0 (by unfold META_STRIDE at hmb_le; omega)).symm
    sep_step; sep_step -- reassoc; inQ := mem[pMeta + mb + 6]
    subst inQ; rw [hinq_get]
    -- Helper to run the `while step < 512` loop from any mid state `stMid` with `I stMid`
    have hmid_snd : (dictInsertNewFastMid st k1 k2 e scr').2 = true := by
      unfold dictInsertNewFastMid; dsimp only [bQ0]; rw [hq_eq, hokT]
      simp only [↓reduceIte]; split_ifs <;> rfl
    -- Build `stMid` cleanly across the `if inQ == 0` branch
    have hm1_5 : m1.getD (META_STRIDE * b0 + 5) 0 = st.marr.getD (META_STRIDE * b0 + 5) 0 := by
      dsimp only [m1, META_STRIDE]; exact dict_getD_set_ne (by omega)
    have hm2_6 : m2.getD (META_STRIDE * b0 + 6) 0 = st.marr.getD (META_STRIDE * b0 + 6) 0 := by
      dsimp only [m2, m1, META_STRIDE]; rw [dict_getD_set_ne (by omega), dict_getD_set_ne (by omega)]
    have hhdr0_qt : st0.hdr.getD HDR_QTAIL 0 = st.hdr.getD HDR_QTAIL 0 := by
      dsimp only [st0]; exact dict_getD_set_ne (by decide)
    sep_step; sep_step -- reassoc; if inQ == 0
    · -- inQ = 0: set inQ := 1, enqueue b0, qt := qt + 1
      obtain ⟨hqt_lt, hqt1_lt⟩ := hinq_pre hcond_1
      have hqt_get : st0.hdr[14]'(by omega) = st.hdr.getD HDR_QTAIL 0 := by
        rw [← hhdr0_qt]; unfold HDR_QTAIL; exact (List.getD_eq_getElem st0.hdr 0 (by omega)).symm
      sep_step; sep_step -- mem[pMeta + mb + 6] := 1
      sep_step; sep_step -- qt := mem[buf + 14]
      subst qt; rw [hqt_get]
      sep_step; sep_step -- mem[pQueue + qt] := b0
      sep_step -- mem[buf + 14] := qt + 1
      set stMid : DictBigState := ({ st with
        hdr := st0.hdr.set HDR_QTAIL (st.hdr.getD HDR_QTAIL 0 + 1), scr := scr',
        poolNext := pn1, marr := m2.set (64 * b0 + 6) 1,
        queue := st.queue.set (st.hdr.getD HDR_QTAIL 0) b0, qtab := qt1 })
      have hstMid_eq : stMid = (dictInsertNewFastMid st k1 k2 e scr').1 := by
        unfold dictInsertNewFastMid
        dsimp only [stMid, st0, b0, bQ0, pn1, m1, m2]
        rw [hq_eq, hokT]
        have h1 : (st.marr.set (64 * evalKeyBucketH st k1 k2 + 7) e).getD
            (64 * evalKeyBucketH st k1 k2 + 5) 0 =
            st.marr.getD (64 * evalKeyBucketH st k1 k2 + 5) 0 := dict_getD_set_ne (by omega)
        have h2 : ((st.marr.set (64 * evalKeyBucketH st k1 k2 + 7) e).set
            (64 * evalKeyBucketH st k1 k2 + 5)
            (st.marr.getD (64 * evalKeyBucketH st k1 k2 + 5) 0 + 1)).getD
            (64 * evalKeyBucketH st k1 k2 + 6) 0 =
            st.marr.getD (64 * evalKeyBucketH st k1 k2 + 6) 0 := by
          rw [dict_getD_set_ne (by omega), dict_getD_set_ne (by omega)]
        have h3 : (st.hdr.set HDR_TMPBQ (evalKeyBucketQ st k1 k2)).getD HDR_QTAIL 0 =
            st.hdr.getD HDR_QTAIL 0 := dict_getD_set_ne (by decide)
        have hcond_1' : st.marr.getD (64 * evalKeyBucketH st k1 k2 + 6) 0 = 0 := by
          simpa [META_STRIDE, b0] using hcond_1
        simp only [↓reduceIte, META_STRIDE, h1, h2, h3, hcond_1']
      have hwfMid : stMid.WF k := by rw [hstMid_eq]; exact dictInsertNewFastMid_wf hwf_st hscr'_len
      have hIMid : I stMid := by rw [hstMid_eq]; exact hI_mid scr' hscr'_len hmid_snd
      have hbf : Assn.list buf stMid.hdr * insfFixedRest buf st0 = stMid.fixedAssn buf := by
        unfold DictBigState.fixedAssn insfFixedRest; simp only [stMid, st0, mul_assoc]
      have hbd : Assn.list (buf + offPoolNext k) pn1 * Assn.list (buf + offMeta k) stMid.marr *
          Assn.list (buf + offQueue k) stMid.queue * Assn.list (buf + offQTab k) qt1 *
          insfDynTail buf k st = stMid.dynAssn buf k :=
        dynAssn_join_insf buf k st pn1 stMid.marr stMid.queue qt1
      have hba : stMid.fixedAssn buf * stMid.dynAssn buf k = stMid.toAssn buf k := rfl
      sep_apply hbf; sep_apply hbd; sep_apply hba
      sep_step; sep_step -- reassoc; step := 0
      sep_while (fun q : ℕ × DictBigState × ℕ × ℕ =>
        (⟨[buf, k1, k2, e, k, dictS k, b0, bQ0, buf + offPoolNext k, buf + offMeta k,
           buf + offQueue k, buf + offQTab k, 64 * b0, st.marr.getD (META_STRIDE * b0 + 7) 0,
           e - 1, 1, st.marr.getD (META_STRIDE * b0 + 5) 0, 0, st.hdr.getD HDR_QTAIL 0,
           q.1, q.2.2.1, q.2.2.2], (),
          q.1 ≤ 512 ∧ q.2.1.WF k ∧ I q.2.1 ∧ BgSteps q.1 stMid q.2.1,
          (512 - q.1) * (Kbg + 60) + 20,
          [q.2.1.toAssn buf k]⟩ : OSInv Unit))
        (fun q => 512 - q.1) from (0, stMid, 0, 0) with ⟨stepv, cur, fbv, uv⟩
      · have hwf_c : cur.WF k := hinv_1
        have hhdr_c : cur.hdr.length = 32 := hwf_c.1
        sep_apply toAssn_split_hdr buf k cur
        have hfb_get : cur.hdr[3]'(by omega) = cur.hdr.getD HDR_FALLBACK 0 := by
          unfold HDR_FALLBACK; exact (List.getD_eq_getElem cur.hdr 0 (by omega)).symm
        sep_step -- fb := mem[buf + 3]
        subst fb; rw [hfb_get]
        sep_apply (toAssn_split_hdr buf k cur).symm
        sep_step -- if fb == 0
        · have hsafe_c : BgStepSafe w k cur := hI_safe cur hinv_2 hcond_3
          sep_step -- u := bg(buf)
          have hI_nxt : I st' := hI_step cur st' hinv_2 hcond_3 ‹BgStepPost cur st'›
          have hstep_or : BgStepOrStop cur st' := by
            unfold BgStepOrStop; simp only [hcond_3, ↓reduceIte]; exact ‹BgStepPost cur st'›
          have hsteps_nxt : BgSteps (stepv + 1) stMid st' := BgSteps.snoc hinv_3 hstep_or
          sep_run
        · have hstep_or : BgStepOrStop cur cur := by
            unfold BgStepOrStop; simp only [hcond_3, ↓reduceIte]
          have hsteps_nxt : BgSteps (stepv + 1) stMid cur := BgSteps.snoc hinv_3 hstep_or
          sep_run
      · have hstep_eq : stepv = 512 := by omega
        subst hstep_eq
        have hpostT : DictInsertNewFastPost k1 k2 e st cur :=
          ⟨scr', hscr'_len, by dsimp only; rw [hmid_snd, ← hstMid_eq]; exact hinv_3⟩
        sep_run
    · -- inQ ≠ 0: already in queue
      sep_step -- skip nop
      set stMid : DictBigState := ({ st with
        hdr := st0.hdr, scr := scr', poolNext := pn1, marr := m2, qtab := qt1 })
      have hstMid_eq : stMid = (dictInsertNewFastMid st k1 k2 e scr').1 := by
        unfold dictInsertNewFastMid
        dsimp only [stMid, st0, b0, bQ0, pn1, m1, m2]
        rw [hq_eq, hokT]
        have h1 : (st.marr.set (64 * evalKeyBucketH st k1 k2 + 7) e).getD
            (64 * evalKeyBucketH st k1 k2 + 5) 0 =
            st.marr.getD (64 * evalKeyBucketH st k1 k2 + 5) 0 := dict_getD_set_ne (by omega)
        have h2 : ((st.marr.set (64 * evalKeyBucketH st k1 k2 + 7) e).set
            (64 * evalKeyBucketH st k1 k2 + 5)
            (st.marr.getD (64 * evalKeyBucketH st k1 k2 + 5) 0 + 1)).getD
            (64 * evalKeyBucketH st k1 k2 + 6) 0 =
            st.marr.getD (64 * evalKeyBucketH st k1 k2 + 6) 0 := by
          rw [dict_getD_set_ne (by omega), dict_getD_set_ne (by omega)]
        have hcond_1' : st.marr.getD (64 * evalKeyBucketH st k1 k2 + 6) 0 ≠ 0 := by
          simpa [META_STRIDE, b0] using hcond_1
        simp only [↓reduceIte, META_STRIDE, h1, h2, hcond_1']
      have hwfMid : stMid.WF k := by rw [hstMid_eq]; exact dictInsertNewFastMid_wf hwf_st hscr'_len
      have hIMid : I stMid := by rw [hstMid_eq]; exact hI_mid scr' hscr'_len hmid_snd
      have hbf : Assn.list buf stMid.hdr * insfFixedRest buf st0 = stMid.fixedAssn buf := by
        unfold DictBigState.fixedAssn insfFixedRest; simp only [stMid, st0, mul_assoc]
      have hbd : Assn.list (buf + offPoolNext k) pn1 * Assn.list (buf + offMeta k) m2 *
          Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) qt1 *
          insfDynTail buf k st = stMid.dynAssn buf k :=
        dynAssn_join_insf buf k st pn1 m2 st.queue qt1
      have hba : stMid.fixedAssn buf * stMid.dynAssn buf k = stMid.toAssn buf k := rfl
      sep_apply hbf; sep_apply hbd; sep_apply hba
      sep_step; sep_step -- reassoc; step := 0
      sep_while (fun q : ℕ × DictBigState × ℕ × ℕ =>
        (⟨[buf, k1, k2, e, k, dictS k, b0, bQ0, buf + offPoolNext k, buf + offMeta k,
           buf + offQueue k, buf + offQTab k, 64 * b0, st.marr.getD (META_STRIDE * b0 + 7) 0,
           e - 1, 1, st.marr.getD (META_STRIDE * b0 + 5) 0, st.marr.getD (META_STRIDE * b0 + 6) 0,
           0, q.1, q.2.2.1, q.2.2.2], (),
          q.1 ≤ 512 ∧ q.2.1.WF k ∧ I q.2.1 ∧ BgSteps q.1 stMid q.2.1,
          (512 - q.1) * (Kbg + 60) + 20,
          [q.2.1.toAssn buf k]⟩ : OSInv Unit))
        (fun q => 512 - q.1) from (0, stMid, 0, 0) with ⟨stepv, cur, fbv, uv⟩
      · have hwf_c : cur.WF k := hinv_1
        have hhdr_c : cur.hdr.length = 32 := hwf_c.1
        sep_apply toAssn_split_hdr buf k cur
        have hfb_get : cur.hdr[3]'(by omega) = cur.hdr.getD HDR_FALLBACK 0 := by
          unfold HDR_FALLBACK; exact (List.getD_eq_getElem cur.hdr 0 (by omega)).symm
        sep_step -- fb := mem[buf + 3]
        subst fb; rw [hfb_get]
        sep_apply (toAssn_split_hdr buf k cur).symm
        sep_step -- if fb == 0
        · have hsafe_c : BgStepSafe w k cur := hI_safe cur hinv_2 hcond_3
          sep_step -- u := bg(buf)
          have hI_nxt : I st' := hI_step cur st' hinv_2 hcond_3 ‹BgStepPost cur st'›
          have hstep_or : BgStepOrStop cur st' := by
            unfold BgStepOrStop; simp only [hcond_3, ↓reduceIte]; exact ‹BgStepPost cur st'›
          have hsteps_nxt : BgSteps (stepv + 1) stMid st' := BgSteps.snoc hinv_3 hstep_or
          sep_run
        · have hstep_or : BgStepOrStop cur cur := by
            unfold BgStepOrStop; simp only [hcond_3, ↓reduceIte]
          have hsteps_nxt : BgSteps (stepv + 1) stMid cur := BgSteps.snoc hinv_3 hstep_or
          sep_run
      · have hstep_eq : stepv = 512 := by omega
        subst hstep_eq
        have hpostT : DictInsertNewFastPost k1 k2 e st cur :=
          ⟨scr', hscr'_len, by dsimp only; rw [hmid_snd, ← hstMid_eq]; exact hinv_3⟩
        sep_run

theorem dictInsertNewFast_meetsPriv {w : ℕ} {p : Program} {f ekb qins bg Kekb Kqi Kbg : ℕ}
    (hp : p.procs[f]? = some (dictInsertNewFast ekb qins bg))
    (hekb : MeetsPriv w p ekb ((evalKeyBucketsSpec w).withCost fun _ _ => Kekb))
    (hqi : MeetsPriv w p qins ((qTabInsertSpec w).withCost fun _ _ => Kqi))
    (hbg : MeetsPriv w p bg ((bgStepSpec w).withCost fun _ _ => Kbg)) :
    MeetsPriv w p f ((dictInsertNewFastSpec w).withCost fun _ _ =>
      Kekb + Kqi + 512 * (Kbg + 60) + 280) :=
  fun isPriv => dictInsertNewFast_omeets isPriv hp (hekb isPriv) (hqi isPriv) (hbg isPriv)

theorem dictInsertNewFast_meetsPrivO {w : ℕ} {p : Program} {f ekb qins bg : ℕ}
    (hp : p.procs[f]? = some (dictInsertNewFast ekb qins bg))
    (hekb : MeetsPrivO w p ekb (evalKeyBucketsSpec w) fun _ _ => 1)
    (hqi : MeetsPrivO w p qins (qTabInsertSpec w) fun _ _ => 1)
    (hbg : MeetsPrivO w p bg (bgStepSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (dictInsertNewFastSpec w) fun _ _ => 1 := by
  obtain ⟨Kekb, hKekb⟩ := hekb
  obtain ⟨Kqi, hKqi⟩ := hqi
  obtain ⟨Kbg, hKbg⟩ := hbg
  exact MeetsPrivO.of_meetsPriv (dictInsertNewFast_meetsPriv hp hKekb hKqi hKbg)
    ⟨Kekb + Kqi + 512 * (Kbg + 60) + 280, fun _ => by dsimp only; omega⟩

theorem dictInsertNewFast_meets {w : ℕ} {p : Program} {f ekb qins bg Kekb Kqi Kbg : ℕ}
    (hp : p.procs[f]? = some (dictInsertNewFast ekb qins bg))
    (hekb : Meets w p ekb ((evalKeyBucketsSpec w).withCost fun _ _ => Kekb))
    (hqi : Meets w p qins ((qTabInsertSpec w).withCost fun _ _ => Kqi))
    (hbg : Meets w p bg ((bgStepSpec w).withCost fun _ _ => Kbg)) :
    Meets w p f ((dictInsertNewFastSpec w).withCost fun _ _ =>
      Kekb + Kqi + 512 * (Kbg + 60) + 280) :=
  meets_iff_omeets_none.mpr <| dictInsertNewFast_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hekb) (meets_iff_omeets_none.mp hqi)
    (meets_iff_omeets_none.mp hbg)

theorem dictInsertNewFast_meetsO {w : ℕ} {p : Program} {f ekb qins bg : ℕ}
    (hp : p.procs[f]? = some (dictInsertNewFast ekb qins bg))
    (hekb : MeetsO w p ekb (evalKeyBucketsSpec w) fun _ _ => 1)
    (hqi : MeetsO w p qins (qTabInsertSpec w) fun _ _ => 1)
    (hbg : MeetsO w p bg (bgStepSpec w) fun _ _ => 1) :
    MeetsO w p f (dictInsertNewFastSpec w) fun _ _ => 1 := by
  obtain ⟨Kekb, hKekb⟩ := hekb
  obtain ⟨Kqi, hKqi⟩ := hqi
  obtain ⟨Kbg, hKbg⟩ := hbg
  exact MeetsO.of_meets (dictInsertNewFast_meets hp hKekb hKqi hKbg)
    ⟨Kekb + Kqi + 512 * (Kbg + 60) + 280, fun _ => by dsimp only; omega⟩

/-! ### 2. `dictInsert`: public insertion (`O(1)` when fast, `O(poolLen + 1)` otherwise) -/

/-- Append a new 4-word entry `(k1, k2, val, 1)` at slot `plen` of `pool`. -/
def poolWriteNew (pool : List ℕ) (plen k1 k2 val : ℕ) : List ℕ :=
  (((pool.set (4 * plen) k1).set (4 * plen + 1) k2).set (4 * plen + 2) val).set (4 * plen + 3) 1

/-- Update value and set `present := 1` for existing `1`-based pool entry `e`. -/
def poolUpdateVal (pool : List ℕ) (e val : ℕ) : List ℕ :=
  (pool.set (4 * (e - 1) + 2) val).set (4 * (e - 1) + 3) 1

/-- Public dictionary insertion (`O(1)` when `isFast`, `O(poolLen + 1)` otherwise). -/
wram_def dictInsert (fent insf : ℕ) (buf, k1, k2, val) {
  e := fent(buf, k1, k2)
  mode := mem[buf + 2]
  pPool := buf + 32
  if mode {
    pPool := buf + 3200
  }
  if e {
    e1 := 4 * (e - 1)
    mem[pPool + e1 + 2] := val
    mem[pPool + e1 + 3] := 1
    return 0
  }
  plen := mem[buf + 4]
  e1 := 4 * plen
  mem[pPool + e1] := k1
  mem[pPool + e1 + 1] := k2
  mem[pPool + e1 + 2] := val
  mem[pPool + e1 + 3] := 1
  e := plen + 1
  mem[buf + 4] := e
  if mode {
    fb := mem[buf + 3]
    if fb == 0 {
      u := insf(buf, k1, k2, e)
    }
  }
  return 0
}

/-- Postcondition relation of `dictInsert` on `DictMemState`. -/
def DictInsertPost (k1 k2 val : ℕ) (I : DictBigState → Prop) (ms ms' : DictMemState) : Prop :=
  let e := dictFindEntryVal ms k1 k2
  let plen := ms.hdr.getD HDR_POOLLEN 0
  match ms, ms' with
  | .small st, .small st' =>
    if e ≠ 0 then
      st' = { st with pool := poolUpdateVal st.pool e val }
    else
      st' = { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                      pool := poolWriteNew st.pool plen k1 k2 val }
  | .big st, .big st' =>
    if e ≠ 0 then
      ∃ scr', scr'.length = 815 ∧
        st' = { st with pool := poolUpdateVal st.pool e val, scr := scr' }
    else if st.hdr.getD HDR_FALLBACK 0 ≠ 0 then
      ∃ scr', scr'.length = 815 ∧
        st' = { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                        pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' }
    else
      ∃ scr', scr'.length = 815 ∧
        let stApp : DictBigState :=
          { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                    pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' }
        DictInsertNewFastPost k1 k2 (plen + 1) stApp st' ∧
        ((qTabInsAux stApp.qtab (evalKeyBucketQ stApp k1 k2) dictBQ (plen + 1)).2 = true → I st')
  | _, _ => False

def dictInsertSpec (w : ℕ) : Spec (ℕ × DictMemState × ℕ × ℕ × ℕ × (DictBigState → Prop)) where
  pre := fun (k, ms, k1, k2, val, I) args =>
    ⨆ (buf : ℕ),
      let e := dictFindEntryVal ms k1 k2
      let plen := ms.hdr.getD HDR_POOLLEN 0
      ⌜args = [buf, k1, k2, val] ∧ DictFindReady w k ms ∧
        (e ≠ 0 → 4 * e ≤ ms.pool.length) ∧
        (e = 0 → plen < k) ∧
        (match ms with
         | .big st =>
           e = 0 → st.hdr.getD HDR_FALLBACK 0 = 0 →
             ∀ scr', scr'.length = 815 →
               DictInsertNewFastPre w k k1 k2 (plen + 1)
                 { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                           pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' } I
         | .small _ => True)⌝ *
      ms.toAssn buf k
  post := fun (k, ms, k1, k2, val, I) args v =>
    ⨆ (buf : ℕ) (ms' : DictMemState),
      ⌜args = [buf, k1, k2, val] ∧ v = 0 ∧ ms'.WF k ∧ DictInsertPost k1 k2 val I ms ms'⌝ *
      ms'.toAssn buf k

private lemma big_split_hdr_pool (buf k : ℕ) (st : DictBigState) :
    st.toAssn buf k =
      Assn.list buf st.hdr * insfFixedRest buf st * Assn.list (buf + 3200) st.pool *
      (Assn.list (buf + offPoolNext k) st.poolNext * Assn.list (buf + offMeta k) st.marr *
       Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) st.qtab *
       Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offPow2 k) st.pow2 *
       Assn.list (buf + offArena k) st.arena *
       Assn.list (buf + offArena k + dictArenaMax k) st.tailPad) := by
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn insfFixedRest OFF_FIXED
  ac_rfl

private def bigDynRest (buf k : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + offPoolNext k) st.poolNext * Assn.list (buf + offMeta k) st.marr *
  Assn.list (buf + offQueue k) st.queue * Assn.list (buf + offQTab k) st.qtab *
  Assn.list (buf + offWBuf k) st.wBuf * Assn.list (buf + offPow2 k) st.pow2 *
  Assn.list (buf + offArena k) st.arena *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma big_toAssn_4 (buf k : ℕ) (st : DictBigState) :
    st.toAssn buf k =
      Assn.list buf st.hdr * insfFixedRest buf st * Assn.list (buf + 3200) st.pool *
      bigDynRest buf k st := by
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn insfFixedRest bigDynRest OFF_FIXED
  ac_rfl

private lemma small_toAssn_3 (buf k : ℕ) (st : DictSmallState) :
    (DictMemState.small st).toAssn buf k =
      Assn.list buf st.hdr * Assn.list (buf + 32) st.pool * Assn.list (buf + 32 + 4 * k) st.pad := rfl

set_option maxHeartbeats 400000 in
private theorem dictInsert_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f fent insf Kps Kff Kinf : ℕ}
    (hp : p.procs[f]? = some (dictInsert fent insf))
    (hfe : OMeets (Oracle.priv isPriv) w p fent (((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)).toOSpec Unit))
    (hinf : OMeets (Oracle.priv isPriv) w p insf
      (((dictInsertNewFastSpec w).withCost fun _ _ => Kinf).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictInsertSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff + Kinf else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).toOSpec Unit) := by
  sep_enter ⟨k, ms, k1, k2, val, I⟩
  have h4w : 4 < 2 ^ w := by
    cases ms with
    | small st => exact h.2.2.2.2.2.2
    | big st => have := h.2.2.2.2.2.2.1; unfold dictMemSize at this; omega
  sep_step -- e := fent(buf, k1, k2)
  set e0 := dictFindEntryVal ms k1 k2
  set plen0 := ms.hdr.getD HDR_POOLLEN 0
  cases ms with
  | small st =>
    cases ms' with
    | big _ => exact False.elim ‹False›
    | small st' =>
      subst st'
      obtain ⟨hk1, hk, hwf, _, hmode, hpl_le, _⟩ := h
      have hhdr_len : st.hdr.length = 32 := hwf.1
      have hpool_len : st.pool.length = 4 * k := hwf.2.1
      sep_apply small_toAssn_3 buf k st
      sep_words
      have hpool_w : buf + 32 + st.pool.length ≤ 2 ^ w :=
        ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have hmode_get : st.hdr[2]'(by omega) = 0 := by
        rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
      have hpl_get : st.hdr[4]'(by omega) = plen0 := by
        unfold plen0 DictMemState.hdr HDR_POOLLEN; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
      sep_step -- mode
      subst mode; rw [hmode_get]
      sep_step -- pPool := buf + 32
      sep_step -- if mode (auto else)
      sep_step -- skip nop
      sep_step -- if e
      · have h4e : 4 * e0 ≤ st.pool.length := h_1 hcond_1
        sep_step; sep_step -- e1
        subst e1
        sep_step; sep_step -- pool[e1+2] := val
        sep_step; sep_step -- pool[e1+3] := 1
        set st1 : DictSmallState := ({ st with pool := poolUpdateVal st.pool e0 val })
        have hwf1 : st1.WF k := ⟨hwf.1, by simp [st1, poolUpdateVal, hwf.2.1], hwf.2.2⟩
        have hback : Assn.list buf st.hdr * Assn.list (buf + 32) st1.pool *
            Assn.list (buf + 32 + 4 * k) st.pad = (DictMemState.small st1).toAssn buf k := rfl
        sep_apply hback
        have hpost_s1 : DictInsertPost k1 k2 val I (.small st) (.small st1) := by
          dsimp only [e0] at hcond_1
          unfold DictInsertPost; dsimp only; split_ifs; rfl
        sep_run
        all_goals (dsimp only [DictMemState.isFast, DictMemState.hdr, plen0]; simp)
      · have hpl_lt : plen0 < k := h_2 hcond_1
        have hk_w : k < 2 ^ w := by omega
        sep_step -- skip nop
        sep_step -- plen := mem[buf + 4]
        subst plen; rw [hpl_get]
        sep_step -- e1 := 4 * plen0
        sep_step -- mem[pPool + e1] := k1
        sep_step -- mem[pPool + e1 + 1] := k2
        sep_step -- mem[pPool + e1 + 2] := val
        sep_step -- mem[pPool + e1 + 3] := 1
        sep_step -- e := plen0 + 1
        sep_step -- mem[buf + 4] := e
        sep_step -- if mode (auto else)
        sep_step -- skip nop
        set st1 : DictSmallState := ({ st with
          hdr := st.hdr.set HDR_POOLLEN (plen0 + 1),
          pool := poolWriteNew st.pool plen0 k1 k2 val })
        have hwf1 : st1.WF k := ⟨by simp [st1, hwf.1], by simp [st1, poolWriteNew, hwf.2.1], hwf.2.2⟩
        have hback : Assn.list buf st1.hdr * Assn.list (buf + 32) st1.pool *
            Assn.list (buf + 32 + 4 * k) st.pad = (DictMemState.small st1).toAssn buf k := rfl
        sep_apply hback
        have hpost_s2 : DictInsertPost k1 k2 val I (.small st) (.small st1) := by
          dsimp only [e0] at hcond_1
          unfold DictInsertPost; dsimp only; split_ifs <;> first | contradiction | rfl
        sep_run
        all_goals (dsimp only [DictMemState.isFast, DictMemState.hdr, plen0]; simp)
  | big st =>
    cases ms' with
    | small _ => exact False.elim ‹False›
    | big st' =>
      obtain ⟨scr', hscr'_len, rfl⟩ := ‹∃ scr', _›
      obtain ⟨hk_ge, hwf, _, hmode, _, hpl_le, hmem_w, _⟩ := h
      have hhdr_len : st.hdr.length = 32 := hwf.1
      have hpool_len : st.pool.length = 4 * k := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hk1 : 1 ≤ k := by unfold K0 at hk_ge; omega
      have hk_w : k < 2 ^ w := by unfold dictMemSize at hmem_w; omega
      dsimp only [DictMemState.toAssn]
      sep_apply big_toAssn_4 buf k { st with scr := scr' }
      sep_words
      have hpool_w : buf + 3200 + st.pool.length ≤ 2 ^ w :=
        ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have hmode_get : st.hdr[2]'(by omega) = 1 := by
        rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
      have hpl_get : st.hdr[4]'(by omega) = plen0 := by
        unfold plen0 DictMemState.hdr HDR_POOLLEN; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
      have hfb_get : st.hdr[3]'(by omega) = st.hdr.getD HDR_FALLBACK 0 := by
        unfold HDR_FALLBACK; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
      sep_step -- mode
      subst mode; rw [hmode_get]
      sep_step -- pPool := buf + 32
      sep_step -- if mode (auto then)
      sep_step -- pPool := buf + 3200
      sep_step -- if e
      · have h4e : 4 * e0 ≤ st.pool.length := h_1 hcond_1
        sep_step; sep_step -- e1
        subst e1
        sep_step; sep_step -- pool[e1+2] := val
        sep_step; sep_step -- pool[e1+3] := 1
        set st1 : DictBigState := ({ st with pool := poolUpdateVal st.pool e0 val, scr := scr' })
        have hwf1 : st1.WF k := by
          rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
          exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr'_len,
            by simp [st1, poolUpdateVal, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
        have hback : Assn.list buf st1.hdr * insfFixedRest buf { st with scr := scr' } *
            Assn.list (buf + 3200) st1.pool * bigDynRest buf k { st with scr := scr' } =
            (DictMemState.big st1).toAssn buf k := (big_toAssn_4 buf k st1).symm
        sep_apply hback
        have hpost_b1 : DictInsertPost k1 k2 val I (.big st) (.big st1) := by
          dsimp only [e0] at hcond_1
          unfold DictInsertPost; dsimp only; split_ifs
          exact ⟨scr', hscr'_len, rfl⟩
        sep_run
        split_ifs <;> omega
      · have hpl_lt : plen0 < k := h_2 hcond_1
        sep_step -- skip nop
        sep_step -- plen := mem[buf + 4]
        subst plen; rw [hpl_get]
        sep_step -- e1 := 4 * plen0
        sep_step -- mem[pPool + e1] := k1
        sep_step -- mem[pPool + e1 + 1] := k2
        sep_step -- mem[pPool + e1 + 2] := val
        sep_step -- mem[pPool + e1 + 3] := 1
        sep_step -- e := plen0 + 1
        sep_step -- mem[buf + 4] := e
        sep_step -- if mode (auto then)
        have hfb_get2 : (st.hdr.set 4 (plen0 + 1))[3]'(by simp; omega) = st.hdr.getD HDR_FALLBACK 0 := by
          rw [List.getElem_set_ne (by omega)]; exact hfb_get
        sep_step; sep_step -- reassoc; fb := mem[buf + 3]
        subst fb; rw [hfb_get2]
        set stApp : DictBigState := ({ st with
          hdr := st.hdr.set HDR_POOLLEN (plen0 + 1),
          pool := poolWriteNew st.pool plen0 k1 k2 val, scr := scr' })
        have hwfApp : stApp.WF k := by
          rcases hwf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
          exact ⟨by simp [stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr'_len,
            by simp [stApp, poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
        have hbackApp : Assn.list buf stApp.hdr * insfFixedRest buf { st with scr := scr' } *
            Assn.list (buf + 3200) stApp.pool * bigDynRest buf k { st with scr := scr' } =
            stApp.toAssn buf k := (big_toAssn_4 buf k stApp).symm
        sep_apply hbackApp
        sep_step -- if fb == 0
        · -- fb = 0: fast path! Call `insf(buf, k1, k2, plen0 + 1)`
          have hisFast : (DictMemState.big st).isFast = true := by
            unfold DictMemState.isFast; dsimp only; rw [hcond_3]; decide
          have hpre_inf : DictInsertNewFastPre w k k1 k2 (plen0 + 1) stApp I :=
            h_3 hcond_1 hcond_3 scr' hscr'_len
          sep_step -- u := insf(buf, k1, k2, plen0 + 1)
          have hst'_wrap : st'.toAssn buf k = (DictMemState.big st').toAssn buf k := rfl
          sep_apply hst'_wrap
          have hpost_bf : DictInsertPost k1 k2 val I (.big st) (.big st') := by
            dsimp only [e0] at hcond_1
            unfold DictInsertPost; dsimp only
            split_ifs
            · contradiction
            · contradiction
            · exact ⟨scr', hscr'_len, ‹DictInsertNewFastPost k1 k2 (plen0 + 1) stApp st'›, ‹_ → I st'›⟩
          sep_run
          simp only [hisFast, ↓reduceIte]; omega
        · -- fb ≠ 0: fallback path, done!
          have hisSlow : (DictMemState.big st).isFast = false := by
            unfold DictMemState.isFast; dsimp only; exact decide_eq_false hcond_3
          have hstApp_wrap : stApp.toAssn buf k = (DictMemState.big stApp).toAssn buf k := rfl
          sep_apply hstApp_wrap
          have hpost_bs : DictInsertPost k1 k2 val I (.big st) (.big stApp) := by
            dsimp only [e0] at hcond_1
            unfold DictInsertPost; dsimp only
            split_ifs
            · contradiction
            · exact ⟨scr', hscr'_len, rfl⟩
          sep_run
          simp only [hisSlow, Bool.false_eq_true, ↓reduceIte]; omega

theorem dictInsert_meetsPriv {w : ℕ} {p : Program} {f fent insf Kps Kff Kinf : ℕ}
    (hp : p.procs[f]? = some (dictInsert fent insf))
    (hfe : MeetsPriv w p fent ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (hinf : MeetsPriv w p insf ((dictInsertNewFastSpec w).withCost fun _ _ => Kinf)) :
    MeetsPriv w p f ((dictInsertSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff + Kinf else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160) :=
  fun isPriv => dictInsert_omeets isPriv hp (hfe isPriv) (hinf isPriv)

theorem dictInsert_meets {w : ℕ} {p : Program} {f fent insf Kps Kff Kinf : ℕ}
    (hp : p.procs[f]? = some (dictInsert fent insf))
    (hfe : Meets w p fent ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)))
    (hinf : Meets w p insf ((dictInsertNewFastSpec w).withCost fun _ _ => Kinf)) :
    Meets w p f ((dictInsertSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff + Kinf else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160) :=
  meets_iff_omeets_none.mpr <| dictInsert_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hfe) (meets_iff_omeets_none.mp hinf)

/-! ### 3. `dictEnum`: enumerate all live entries (`O(poolLen + 1)`) -/

/-- Pure list of live `(k1, k2, val)` triples among entries `0 .. n - 1` of `pool`. -/
def poolLiveEntries (pool : List ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    let prev := poolLiveEntries pool n
    if pool.getD (4 * n + 3) 0 ≠ 0 then
      prev ++ [(pool.getD (4 * n) 0, pool.getD (4 * n + 1) 0, pool.getD (4 * n + 2) 0)]
    else prev

theorem poolLiveEntries_length_le (pool : List ℕ) : ∀ n, (poolLiveEntries pool n).length ≤ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := poolLiveEntries_length_le pool n
    dsimp only [poolLiveEntries]
    split_ifs
    · simp only [List.length_append, List.length_singleton]; omega
    · omega

/-- Enumerate all live (`present ≠ 0`) entries of `Pool[0 .. plen - 1]` into `(outK1, outK2, outV)`
and return their count. Runs in `O(poolLen + 1)` deterministic time. -/
wram_def dictEnum (buf, outK1, outK2, outV) {
  mode := mem[buf + 2]
  pPool := buf + 32
  if mode {
    pPool := buf + 3200
  }
  plen := mem[buf + 4]
  cnt := 0
  i := 0
  while i < plen {
    base := 4 * i
    pres := mem[pPool + base + 3]
    if pres {
      mem[outK1 + cnt] := mem[pPool + base]
      mem[outK2 + cnt] := mem[pPool + base + 1]
      mem[outV + cnt] := mem[pPool + base + 2]
      cnt := cnt + 1
    }
    i := i + 1
  }
  return cnt
}

def dictEnumSpec (w : ℕ) : Spec (ℕ × DictMemState × List ℕ × List ℕ × List ℕ) where
  pre := fun (k, ms, o1, o2, ov) args =>
    ⨆ (buf : ℕ) (p1 : ℕ) (p2 : ℕ) (pv : ℕ),
      let plen := ms.hdr.getD HDR_POOLLEN 0
      ⌜args = [buf, p1, p2, pv] ∧ ms.WF k ∧ plen ≤ k ∧
        ms.hdr.getD HDR_MODE 0 = (match ms with | .small _ => 0 | .big _ => 1) ∧
        plen ≤ o1.length ∧ plen ≤ o2.length ∧ plen ≤ ov.length ∧
        4 * k < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      ms.toAssn buf k * Assn.list p1 o1 * Assn.list p2 o2 * Assn.list pv ov
  post := fun (k, ms, o1, o2, ov) args v =>
    ⨆ (buf : ℕ) (p1 : ℕ) (p2 : ℕ) (pv : ℕ) (o1' : List ℕ) (o2' : List ℕ) (ov' : List ℕ),
      let live := poolLiveEntries ms.pool (ms.hdr.getD HDR_POOLLEN 0)
      ⌜args = [buf, p1, p2, pv] ∧ v = live.length ∧
        o1'.length = o1.length ∧ o2'.length = o2.length ∧ ov'.length = ov.length ∧
        o1'.take live.length = live.map (·.1) ∧
        o2'.take live.length = live.map (·.2.1) ∧
        ov'.take live.length = live.map (·.2.2)⌝ *
      ms.toAssn buf k * Assn.list p1 o1' * Assn.list p2 o2' * Assn.list pv ov'

private lemma take_set_append {xs : List ℕ} {c v : ℕ} (hc : c < xs.length) :
    (xs.set c v).take (c + 1) = xs.take c ++ [v] := by
  refine List.ext_getElem (by simp; omega) (fun i hi1 hi2 => ?_)
  simp only [List.getElem_take, List.getElem_append, List.length_take, Nat.min_eq_left (by omega : c ≤ xs.length)]
  by_cases hlt : i < c
  · simp [hlt, List.getElem_set_ne (by omega : c ≠ i)]
  · have hi_eq : i = c := by simp at hi1; omega
    subst hi_eq; simp

theorem dictEnum_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dictEnum) :
    MeetsPriv w p f ((dictEnumSpec w).withCost fun x _ =>
      90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) := by
  intro isPriv
  sep_enter ⟨k, ms, o1, o2, ov⟩
  set plen0 := ms.hdr.getD HDR_POOLLEN 0
  cases ms with
  | small st =>
    have hwf : st.WF k := h.2
    have hhdr_len : st.hdr.length = 32 := hwf.1
    have hpool_len : st.pool.length = 4 * k := hwf.2.1
    dsimp only [DictMemState.hdr] at h_2
    dsimp only [DictMemState.toAssn, DictSmallState.toAssn, HDR_SIZE]
    sep_words
    have hpad_pos : 0 < st.pad.length := by rw [hwf.2.2]; unfold dictMemSize HDR_SIZE; omega
    have hbuf32 : buf + 32 < 2 ^ w := by
      have := ‹st.pad ≠ [] → buf + 32 + 4 * k + st.pad.length ≤ 2 ^ w›
        (List.ne_nil_of_length_pos hpad_pos)
      omega
    have hmode_get : st.hdr[2]'(by omega) = 0 := by
      rw [← h_2]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hpl_get : st.hdr[4]'(by omega) = plen0 := by
      unfold plen0 DictMemState.hdr HDR_POOLLEN; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    sep_step -- mode
    subst mode; rw [hmode_get]
    sep_step -- pPool := buf + 32
    sep_step -- if mode (auto else)
    sep_step -- skip nop
    sep_step -- plen
    subst plen; rw [hpl_get]
    sep_step -- cnt := 0
    sep_step -- i := 0
    sep_while (fun q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
      (⟨[buf, p1, p2, pv, 0, buf + 32, plen0, (poolLiveEntries st.pool q.1).length,
         q.1, q.2.2.2.2.1, q.2.2.2.2.2], (),
        q.1 ≤ plen0 ∧ q.2.1.length = o1.length ∧ q.2.2.1.length = o2.length ∧
          q.2.2.2.1.length = ov.length ∧
          q.2.1.take (poolLiveEntries st.pool q.1).length = (poolLiveEntries st.pool q.1).map (·.1) ∧
          q.2.2.1.take (poolLiveEntries st.pool q.1).length = (poolLiveEntries st.pool q.1).map (·.2.1) ∧
          q.2.2.2.1.take (poolLiveEntries st.pool q.1).length = (poolLiveEntries st.pool q.1).map (·.2.2),
        80 * (plen0 - q.1) + 20,
        [Assn.list buf st.hdr, Assn.list (buf + 32) st.pool, Assn.list (buf + 32 + 4 * k) st.pad,
         Assn.list p1 q.2.1, Assn.list p2 q.2.2.1, Assn.list pv q.2.2.2.1]⟩ : OSInv Unit))
      (fun q => plen0 - q.1) from (0, o1, o2, ov, 0, 0) with ⟨iv, l1, l2, lv, bv, pv0⟩
    · have hlive_le : (poolLiveEntries st.pool iv).length ≤ iv := poolLiveEntries_length_le st.pool iv
      have hpool_w : buf + 32 + st.pool.length ≤ 2 ^ w :=
        ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have ho1_w : p1 + l1.length ≤ 2 ^ w := by
        rw [hinv_1]; exact ‹o1 ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have ho2_w : p2 + l2.length ≤ 2 ^ w := by
        rw [hinv_2]; exact ‹o2 ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have hov_w : pv + lv.length ≤ 2 ^ w := by
        rw [hinv_3]; exact ‹ov ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have hpres_get : st.pool[4 * iv + 3]'(by omega) = st.pool.getD (4 * iv + 3) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      have hk1_get : st.pool[4 * iv]'(by omega) = st.pool.getD (4 * iv) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      have hk2_get : st.pool[4 * iv + 1]'(by omega) = st.pool.getD (4 * iv + 1) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      have hv_get : st.pool[4 * iv + 2]'(by omega) = st.pool.getD (4 * iv + 2) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      sep_step -- base := 4 * iv
      sep_step -- pres := mem[pPool + base + 3]
      subst pres; rw [hpres_get]
      sep_step -- if pres
      · have hlive_step : poolLiveEntries st.pool (iv + 1) =
            poolLiveEntries st.pool iv ++
              [(st.pool.getD (4 * iv) 0, st.pool.getD (4 * iv + 1) 0, st.pool.getD (4 * iv + 2) 0)] := by
          dsimp only [poolLiveEntries]; split_ifs; rfl
        sep_run
        all_goals first
          | omega
          | (rw [hlive_step]; simp; done)
          | (rw [hlive_step, List.length_append, List.length_singleton,
               take_set_append (by omega), hinv_4, List.map_append, List.map_cons, List.map_nil, hk1_get])
          | (rw [hlive_step, List.length_append, List.length_singleton,
               take_set_append (by omega), hinv_5, List.map_append, List.map_cons, List.map_nil, hk2_get])
          | (rw [hlive_step, List.length_append, List.length_singleton,
               take_set_append (by omega), hinv_6, List.map_append, List.map_cons, List.map_nil, hv_get])
      · have hlive_step : poolLiveEntries st.pool (iv + 1) = poolLiveEntries st.pool iv := by
          dsimp only [poolLiveEntries]; rw [hcond_2]; simp
        sep_run
    · have hiv_eq : iv = plen0 := by omega
      subst hiv_eq
      have hback : Assn.list buf st.hdr * Assn.list (buf + 32) st.pool *
          Assn.list (buf + 32 + 4 * k) st.pad = (DictMemState.small st).toAssn buf k := rfl
      sep_apply hback
      sep_run
  | big st =>
    have hwf : st.WF k := h.2
    have hhdr_len : st.hdr.length = 32 := hwf.1
    have hpool_len : st.pool.length = 4 * k := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [DictMemState.hdr] at h_2
    dsimp only [DictMemState.toAssn]
    sep_apply big_toAssn_4 buf k st
    sep_words
    have hpool_pos : 0 < st.pool.length := by
      rw [hpool_len]; have := h.1; unfold K0 at this; omega
    have hbuf3200 : buf + 3200 < 2 ^ w := by
      have := ‹st.pool ≠ [] → buf + 3200 + st.pool.length ≤ 2 ^ w›
        (List.ne_nil_of_length_pos hpool_pos)
      omega
    have hbuf32 : buf + 32 < 2 ^ w := by omega
    have hmode_get : st.hdr[2]'(by omega) = 1 := by
      rw [← h_2]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hpl_get : st.hdr[4]'(by omega) = plen0 := by
      unfold plen0 DictMemState.hdr HDR_POOLLEN; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    sep_step -- mode
    subst mode; rw [hmode_get]
    sep_step -- pPool := buf + 32
    sep_step -- if mode (auto then)
    sep_step -- pPool := buf + 3200
    sep_step -- plen
    subst plen; rw [hpl_get]
    sep_step -- cnt := 0
    sep_step -- i := 0
    sep_while (fun q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
      (⟨[buf, p1, p2, pv, 1, buf + 3200, plen0, (poolLiveEntries st.pool q.1).length,
         q.1, q.2.2.2.2.1, q.2.2.2.2.2], (),
        q.1 ≤ plen0 ∧ q.2.1.length = o1.length ∧ q.2.2.1.length = o2.length ∧
          q.2.2.2.1.length = ov.length ∧
          q.2.1.take (poolLiveEntries st.pool q.1).length = (poolLiveEntries st.pool q.1).map (·.1) ∧
          q.2.2.1.take (poolLiveEntries st.pool q.1).length = (poolLiveEntries st.pool q.1).map (·.2.1) ∧
          q.2.2.2.1.take (poolLiveEntries st.pool q.1).length = (poolLiveEntries st.pool q.1).map (·.2.2),
        80 * (plen0 - q.1) + 20,
        [Assn.list buf st.hdr, insfFixedRest buf st, Assn.list (buf + 3200) st.pool,
         bigDynRest buf k st, Assn.list p1 q.2.1, Assn.list p2 q.2.2.1, Assn.list pv q.2.2.2.1]⟩ : OSInv Unit))
      (fun q => plen0 - q.1) from (0, o1, o2, ov, 0, 0) with ⟨iv, l1, l2, lv, bv, pv0⟩
    · have hlive_le : (poolLiveEntries st.pool iv).length ≤ iv := poolLiveEntries_length_le st.pool iv
      have hpool_w : buf + 3200 + st.pool.length ≤ 2 ^ w :=
        ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have ho1_w : p1 + l1.length ≤ 2 ^ w := by
        rw [hinv_1]; exact ‹o1 ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have ho2_w : p2 + l2.length ≤ 2 ^ w := by
        rw [hinv_2]; exact ‹o2 ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have hov_w : pv + lv.length ≤ 2 ^ w := by
        rw [hinv_3]; exact ‹ov ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
      have hpres_get : st.pool[4 * iv + 3]'(by omega) = st.pool.getD (4 * iv + 3) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      have hk1_get : st.pool[4 * iv]'(by omega) = st.pool.getD (4 * iv) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      have hk2_get : st.pool[4 * iv + 1]'(by omega) = st.pool.getD (4 * iv + 1) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      have hv_get : st.pool[4 * iv + 2]'(by omega) = st.pool.getD (4 * iv + 2) 0 :=
        (List.getD_eq_getElem st.pool 0 (by omega)).symm
      sep_step -- base := 4 * iv
      sep_step -- pres := mem[pPool + base + 3]
      subst pres; rw [hpres_get]
      sep_step -- if pres
      · have hlive_step : poolLiveEntries st.pool (iv + 1) =
            poolLiveEntries st.pool iv ++
              [(st.pool.getD (4 * iv) 0, st.pool.getD (4 * iv + 1) 0, st.pool.getD (4 * iv + 2) 0)] := by
          dsimp only [poolLiveEntries]; split_ifs; rfl
        sep_run
        all_goals first
          | omega
          | (rw [hlive_step]; simp; done)
          | (rw [hlive_step, List.length_append, List.length_singleton,
               take_set_append (by omega), hinv_4, List.map_append, List.map_cons, List.map_nil, hk1_get])
          | (rw [hlive_step, List.length_append, List.length_singleton,
               take_set_append (by omega), hinv_5, List.map_append, List.map_cons, List.map_nil, hk2_get])
          | (rw [hlive_step, List.length_append, List.length_singleton,
               take_set_append (by omega), hinv_6, List.map_append, List.map_cons, List.map_nil, hv_get])
      · have hlive_step : poolLiveEntries st.pool (iv + 1) = poolLiveEntries st.pool iv := by
          dsimp only [poolLiveEntries]; rw [hcond_2]; simp
        sep_run
    · have hiv_eq : iv = plen0 := by omega
      subst hiv_eq
      sep_apply (big_toAssn_4 buf k st).symm
      have hwrap : st.toAssn buf k = (DictMemState.big st).toAssn buf k := rfl
      sep_apply hwrap
      sep_run

theorem dictEnum_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dictEnum) :
    Meets w p f ((dictEnumSpec w).withCost fun x _ =>
      90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) :=
  (dictEnum_meetsPriv hp).meets

/-! ### 4. `dictRunOps`: batch driver and full non-recursive linked `dictProgram` -/

/-- Encode a single `DictOp` as 4 words `[tag, k1, k2, val]`. -/
def encodeDictOp : DictOp → List ℕ
  | .lookup k1 k2 => [0, k1, k2, 0]
  | .insert k1 k2 val => [1, k1, k2, val]
  | .delete k1 k2 => [2, k1, k2, 0]

/-- Encode a list of `DictOp`s into a flat `4 * ops.length`-word array. -/
def encodeDictOps (ops : List DictOp) : List ℕ :=
  (ops.map encodeDictOp).flatten

theorem encodeDictOps_length (ops : List DictOp) :
    (encodeDictOps ops).length = 4 * ops.length := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [encodeDictOps, encodeDictOp] at ih ⊢ <;> omega

/-- Encode an `Option ℕ` lookup answer as 2 words `[found, val]`. -/
def encodeDictAns : Option ℕ → List ℕ
  | none => [0, 0]
  | some v => [1, v]

/-- Encode all per-operation answers as a flat `2 * anss.length`-word array. -/
def encodeDictAnss (anss : List (Option ℕ)) : List ℕ :=
  (anss.map encodeDictAns).flatten

theorem encodeDictAnss_length (anss : List (Option ℕ)) :
    (encodeDictAnss anss).length = 2 * anss.length := by
  induction anss with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp [encodeDictAnss, encodeDictAns] at ih ⊢ <;> omega

/-- Batch driver executing `nOps` encoded operations from `opsBuf` against a dictionary at `buf`
(parameter `k`, half-word width `bWord`), writing 2-word `(found, val)` answers to `ansBuf`, and
clearing `buf` back to all zeros. -/
wram_def dictRunOps (cr lk del ins clr : ℕ) (buf, k, bWord, opsBuf, nOps, ansBuf) {
  u := cr(buf, k, bWord)
  i := 0
  while i < nOps {
    base := 4 * i
    tag := mem[opsBuf + base]
    k1 := mem[opsBuf + base + 1]
    k2 := mem[opsBuf + base + 2]
    val := mem[opsBuf + base + 3]
    abase := 2 * i
    if tag == 0 {
      found := lk(buf, k1, k2, ansBuf + abase + 1)
      mem[ansBuf + abase] := found
    } else {
      mem[ansBuf + abase] := 0
      mem[ansBuf + abase + 1] := 0
      if tag == 1 {
        u := ins(buf, k1, k2, val)
      } else {
        u := del(buf, k1, k2)
      }
    }
    i := i + 1
  }
  u := clr(buf, k)
  return 0
}

/-- Top-level driver module (callers before callees). -/
def dictDriverMod : Module String :=
  ⟨[("dictRunOps", fun idx => dictRunOps (idx "dictCreate") (idx "dictLookup")
      (idx "dictDelete") (idx "dictInsert") (idx "dictClear")),
    ("dictEnum", fun _ => dictEnum),
    ("dictInsert", fun idx => dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast")),
    ("dictInsertNewFast", fun idx => dictInsertNewFast (idx "evalKeyBuckets")
      (idx "qTabInsert") (idx "bgStep"))]⟩

/-- Caller-before-callee version of `limbsDivModMod` so `dictProgram.IsNonRecursive` holds. -/
def dictLimbsDivMod : Module String :=
  ⟨[("limbsDivMod", fun idx => limbsDivMod (idx "limbsIsZero") (idx "limbsShl1")
      (idx "limbsSub") (idx "copy")),
    ("limbsShl1", fun _ => limbsShl1)]⟩

/-- Complete list of modules comprising the dynamic dictionary program (strictly topological:
every procedure calls only strictly larger indices). -/
def dictModules : List (Module String) :=
  [dictDriverMod, dictOps1Mod, dictBgStepMod, dictBg2Mod, dictBg1Mod,
   dictCreateMod, dictRehashMod, dictTableMod, dictMRMod, dictPrimeMod,
   dictHashMod, dictArithMod, dictUtilMod, dictRandMod,
   dictLimbsDivMod, limbsMulMod, limbsBitsMod, limbsMod, arrayMod]

/-- Index map of procedure names in `dictProgram`. -/
def dictIdx : String → ℕ := linkIndex dictModules

/-- Complete linked WordRAM program for the dynamic dictionary of Proposition 5.6. -/
def dictProgram : Program := link dictModules

/-! ### 5. Kernel-checked non-recursiveness (`dictProgram_isNonRecursive`) -/

/-- Decidable check that every procedure call in `s` targets an index strictly greater than `i`. -/
def stmtCallsGt (i : ℕ) : Stmt → Bool
  | .call _ g _ => decide (i < g)
  | .seq s t => stmtCallsGt i s && stmtCallsGt i t
  | .cond _ s t => stmtCallsGt i s && stmtCallsGt i t
  | .loop _ body => stmtCallsGt i body
  | _ => true

theorem stmtCallsGt_sound {i : ℕ} {s : Stmt} (h : stmtCallsGt i s = true) :
    ∀ j, s.Calls j → i < j := by
  induction s with
  | call r g args =>
    intro j hj
    dsimp only [Stmt.Calls] at hj
    subst hj
    simpa [stmtCallsGt] using h
  | seq s t ihs iht =>
    simp only [stmtCallsGt, Bool.and_eq_true] at h
    intro j hj
    rcases hj with hs | ht
    · exact ihs h.1 j hs
    · exact iht h.2 j ht
  | cond e s t ihs iht =>
    simp only [stmtCallsGt, Bool.and_eq_true] at h
    intro j hj
    rcases hj with hs | ht
    · exact ihs h.1 j hs
    · exact iht h.2 j ht
  | loop e body ih =>
    intro j hj
    exact ih h j hj
  | _ => intro j hj; cases hj

/-- Decidable non-recursiveness check for a list of procedure bodies starting at index `i`. -/
def procsNonRecFrom : ℕ → List Stmt → Bool
  | _, [] => true
  | i, s :: rest => stmtCallsGt i s && procsNonRecFrom (i + 1) rest

theorem procsNonRecFrom_sound :
    ∀ (base : ℕ) (ps : List Stmt), procsNonRecFrom base ps = true →
      ∀ (k : ℕ) (s : Stmt), ps[k]? = some s → ∀ j, s.Calls j → base + k < j
  | _, [], _, k, _, hk => by simp at hk
  | base, s :: rest, h, k, s', hk => by
    simp only [procsNonRecFrom, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using stmtCallsGt_sound h.1
    | succ m =>
      simp only [List.getElem?_cons_succ] at hk
      intro j hj
      have := procsNonRecFrom_sound (base + 1) rest h.2 m s' hk j hj
      omega

theorem progIsNonRecursive_of_bool {p : Program} (h : procsNonRecFrom 0 p.procs = true) :
    p.IsNonRecursive := by
  intro i s hi j hj
  simpa using procsNonRecFrom_sound 0 p.procs h i s hi j hj

/-- `dictProgram` has no recursion: every procedure calls only strictly higher indices. -/
theorem dictProgram_isNonRecursive : dictProgram.IsNonRecursive :=
  progIsNonRecursive_of_bool (by decide)

/-! ### 6. Full linked `Meets` / `MeetsO` specifications on `dictProgram` -/

theorem dictModules_nodup : (linkNames dictModules).Nodup := by
  decide

private theorem dictModules_placed {m : Module String} (hm : m ∈ dictModules) :
    m.Placed dictProgram dictIdx :=
  link_placed dictModules_nodup hm

/-- Bundle of `Meets` / `MeetsO` specifications for all public dictionary operations in
`dictProgram`. -/
structure DictProgramSpecs (w : ℕ) where
  K_cr : ℕ
  K_clr : ℕ
  K_ps : ℕ
  K_ff : ℕ
  K_inf : ℕ
  hCreate : Meets w dictProgram (dictIdx "dictCreate")
    ((dictCreateSpec w).withCost fun x _ => K_cr * (x.1 + 1))
  hClear : Meets w dictProgram (dictIdx "dictClear")
    ((dictClearSpec w).withCost fun x _ => K_clr * (x.1 + 1))
  hLookup : Meets w dictProgram (dictIdx "dictLookup")
    ((dictLookupSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100)
  hDelete : Meets w dictProgram (dictIdx "dictDelete")
    ((dictDeleteSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90)
  hInsert : Meets w dictProgram (dictIdx "dictInsert")
    ((dictInsertSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_ff + K_inf else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160)
  hEnum : Meets w dictProgram (dictIdx "dictEnum")
    ((dictEnumSpec w).withCost fun x _ => 90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))

/-- Private-memory-parametric bundle of `MeetsPriv` specifications for all public dictionary
operations in any program `p` that places `dictModules` at `idx`. -/
structure DictProgramSpecsPriv (w : ℕ) (p : Program) (idx : String → ℕ) where
  K_cr : ℕ
  K_clr : ℕ
  K_ps : ℕ
  K_ff : ℕ
  K_inf : ℕ
  hCreate : MeetsPriv w p (idx "dictCreate")
    ((dictCreateSpec w).withCost fun x _ => K_cr * (x.1 + 1))
  hClear : MeetsPriv w p (idx "dictClear")
    ((dictClearSpec w).withCost fun x _ => K_clr * (x.1 + 1))
  hLookup : MeetsPriv w p (idx "dictLookup")
    ((dictLookupSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100)
  hDelete : MeetsPriv w p (idx "dictDelete")
    ((dictDeleteSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90)
  hInsert : MeetsPriv w p (idx "dictInsert")
    ((dictInsertSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_ff + K_inf else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160)
  hEnum : MeetsPriv w p (idx "dictEnum")
    ((dictEnumSpec w).withCost fun x _ => 90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))

set_option maxHeartbeats 400000 in
/-- Link all verified dictionary modules into `DictProgramSpecsPriv w p idx` for any program `p`
that places `dictModules` at `idx` and any word size `w` with `2 < 2 ^ w`. -/
theorem dictModules_specsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    Nonempty (DictProgramSpecsPriv w p idx) := by
  have pArr : arrayMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pLim : limbsMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pBits : limbsBitsMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pMul : limbsMulMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pDiv : dictLimbsDivMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pRand : dictRandMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pUtil : dictUtilMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pArith : dictArithMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pHash : dictHashMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pPrime : dictPrimeMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pMR : dictMRMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pTab : dictTableMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pReh : dictRehashMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pCr : dictCreateMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pBg1 : dictBg1Mod.Placed p idx := hplaced _ (by simp [dictModules])
  have pBg2 : dictBg2Mod.Placed p idx := hplaced _ (by simp [dictModules])
  have pBgS : dictBgStepMod.Placed p idx := hplaced _ (by simp [dictModules])
  have pOps1 : dictOps1Mod.Placed p idx := hplaced _ (by simp [dictModules])
  have pDrv : dictDriverMod.Placed p idx := hplaced _ (by simp [dictModules])
  -- Standard library specs
  have hCopy := copy_meetsPrivO (w := w)
    (pArr.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod]))
  have hFill := fill_meetsPrivO (w := w)
    (pArr.get (n := "fill") (b := fun _ => fill) (by simp [arrayMod]))
  have hAdd := limbsAdd_meetsPrivO (w := w)
    (pLim.get (n := "limbsAdd") (b := fun _ => limbsAdd) (by simp [limbsMod]))
  have hSub := limbsSub_meetsPrivO (w := w)
    (pLim.get (n := "limbsSub") (b := fun _ => limbsSub) (by simp [limbsMod]))
  have hCmp := limbsCmp_meetsPrivO (w := w) hw
    (pLim.get (n := "limbsCmp") (b := fun _ => limbsCmp) (by simp [limbsMod]))
  have hIsZ := limbsIsZero_meetsPrivO (w := w)
    (pBits.get (n := "limbsIsZero") (b := fun _ => limbsIsZero) (by simp [limbsBitsMod]))
  have hEq := limbsEq_meetsPrivO (w := w)
    (pBits.get (n := "limbsEq") (b := fun _ => limbsEq) (by simp [limbsBitsMod]))
  have hShr := limbsShr_meetsPrivO (w := w)
    (pBits.get (n := "limbsShr") (b := fun _ => limbsShr) (by simp [limbsBitsMod]))
  have hMul := limbsMul_meetsPrivO (w := w)
    (pMul.get (n := "limbsMul") (b := fun _ => limbsMul) (by simp [limbsMulMod]))
  have hShl1 := limbsShl1_meetsPrivO (w := w)
    (pDiv.get (n := "limbsShl1") (b := fun _ => limbsShl1) (by simp [dictLimbsDivMod]))
  have hDiv := limbsDivMod_meetsPrivO (w := w)
    (pDiv.get (n := "limbsDivMod") (b := fun idx => limbsDivMod (idx "limbsIsZero")
      (idx "limbsShl1") (idx "limbsSub") (idx "copy")) (by simp [dictLimbsDivMod]))
    hIsZ hShl1 hSub hCopy
  -- Rand
  have hRL := dictRandMod_meetsPriv (w := w) pRand
  have hRB := randBits_meetsPrivO
    (pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])) hRL
  -- Util
  have hIs1 := limbsIsOne_meetsPrivO (w := w)
    (pUtil.get (n := "limbsIsOne") (b := fun _ => limbsIsOne) (by simp [dictUtilMod]))
  have hModW := limbsModWord_meetsPrivO (w := w)
    (pUtil.get (n := "limbsModWord") (b := fun _ => limbsModWord) (by simp [dictUtilMod]))
  have hReb := rebaseLimbs_meetsPrivO (w := w)
    (pUtil.get (n := "rebaseLimbs") (b := fun _ => rebaseLimbs) (by simp [dictUtilMod]))
  have hMu := computeBarrettMu_meetsPrivO
    (pUtil.get (n := "computeBarrettMu") (b := fun idx => computeBarrettMu (idx "fill")
      (idx "copy") (idx "limbsDivMod")) (by simp [dictUtilMod])) hFill hCopy hDiv
  -- Arith
  have hW2L := wordToLimbs_meetsPrivO (w := w)
    (pArith.get (n := "wordToLimbs") (b := fun _ => wordToLimbs) (by simp [dictArithMod]))
  have hL2W := limbsToWord_meetsPrivO (w := w)
    (pArith.get (n := "limbsToWord") (b := fun _ => limbsToWord) (by simp [dictArithMod]))
  have hCSub := limbsCondSub_meetsPrivO
    (pArith.get (n := "limbsCondSub") (b := fun idx => limbsCondSub (idx "limbsCmp")
      (idx "limbsSub") (idx "copy")) (by simp [dictArithMod])) hCmp hSub hCopy
  have hBRem0 := barrettRem0_meetsPrivO
    (pArith.get (n := "barrettRem0") (b := fun idx => barrettRem0 (idx "fill")
      (idx "limbsMul") (idx "limbsSub")) (by simp [dictArithMod])) hFill hMul hSub
  have hBRed := barrettReduce_meetsPrivO
    (pArith.get (n := "barrettReduce") (b := fun idx => barrettReduce (idx "barrettRem0")
      (idx "fill") (idx "copy") (idx "limbsCondSub")) (by simp [dictArithMod]))
    hBRem0 hFill hCopy hCSub
  -- Hash
  have hMulMod := mulModBarrett_meetsPrivO
    (pHash.get (n := "mulModBarrett") (b := fun idx => mulModBarrett (idx "fill")
      (idx "limbsMul") (idx "barrettReduce")) (by simp [dictHashMod])) hFill hMul hBRed
  have hHorn := hornerStepClean_meetsPrivO
    (pHash.get (n := "hornerStepClean") (b := fun idx => hornerStepClean (idx "fill")
      (idx "copy") (idx "limbsMul") (idx "limbsAdd") (idx "barrettReduce")) (by simp [dictHashMod]))
    hFill hCopy hMul hAdd hBRed
  have hEMS := evalMulShift_meetsPrivO
    (pHash.get (n := "evalMulShift") (b := fun idx => evalMulShift (idx "fill")
      (idx "limbsMul") (idx "limbsShr")) (by simp [dictHashMod])) hFill hMul hShr
  have hEMSP := evalMulShiftPair_meetsPrivO
    (pHash.get (n := "evalMulShiftPair") (b := fun idx => evalMulShiftPair (idx "fill")
      (idx "limbsMul") (idx "limbsAdd") (idx "limbsShr")) (by simp [dictHashMod]))
    hFill hMul hAdd hShr
  -- Prime
  have hPoly := polyEvalMod_meetsPrivO
    (pPrime.get (n := "polyEvalMod") (b := fun idx => polyEvalMod (idx "fill")
      (idx "hornerStepClean")) (by simp [dictPrimeMod])) hFill hHorn
  have hModPow := modPowBarrett_meetsPrivO
    (pPrime.get (n := "modPowBarrett") (b := fun idx => modPowBarrett (idx "fill")
      (idx "copy") (idx "mulModBarrett")) (by simp [dictPrimeMod])) hFill hCopy hMulMod
  -- MR
  have hDecomp := limbsDecompMR_meetsPrivO
    (pMR.get (n := "limbsDecompMR") (b := fun idx => limbsDecompMR (idx "copy")
      (idx "limbsShr")) (by simp [dictMRMod])) hCopy hShr
  have hMRCore := mrWitnessCore_meetsPrivO
    (pMR.get (n := "mrWitnessCore") (b := fun idx => mrWitnessCore (idx "copy") (idx "limbsEq")
      (idx "limbsIsOne") (idx "modPowBarrett") (idx "mulModBarrett")) (by simp [dictMRMod]))
    hCopy hEq hIs1 hModPow hMulMod
  have hMRTest := mrWitnessTest_meetsPrivO
    (pMR.get (n := "mrWitnessTest") (b := fun idx => mrWitnessTest (idx "limbsIsZero")
      (idx "limbsCmp") (idx "mrWitnessCore")) (by simp [dictMRMod]))
    hIsZ hCmp hMRCore
  -- Table
  have hClrO := dictClear_meetsPrivO
    (pTab.get (n := "dictClear") (b := fun idx => dictClear (idx "fill")) (by simp [dictTableMod])) hFill
  obtain ⟨K_ps, hPScan⟩ := poolScan_meetsPrivO (w := w)
    (pTab.get (n := "poolScan") (b := fun _ => poolScan) (by simp [dictTableMod]))
  have hQLook := qTabLookup_meetsPrivO (w := w)
    (pTab.get (n := "qTabLookup") (b := fun _ => qTabLookup) (by simp [dictTableMod]))
  have hQIns := qTabInsert_meetsPrivO (w := w)
    (pTab.get (n := "qTabInsert") (b := fun _ => qTabInsert) (by simp [dictTableMod]))
  have hQDel := qTabDelete_meetsPrivO (w := w)
    (pTab.get (n := "qTabDelete") (b := fun _ => qTabDelete) (by simp [dictTableMod]))
  -- Rehash
  have hEKZ := evalKeyZ_meetsPrivO
    (pReh.get (n := "evalKeyZ") (b := fun idx => evalKeyZ (idx "wordToLimbs")
      (idx "evalMulShiftPair") (idx "rebaseLimbs") (idx "copy")) (by simp [dictRehashMod]))
    hW2L hEMSP hReb hCopy
  have hLModS := limbsModS_meetsPrivO (w := w)
    (pReh.get (n := "limbsModS") (b := fun _ => limbsModS) (by simp [dictRehashMod]))
  have hEPB := evalPolyBucket_meetsPrivO
    (pReh.get (n := "evalPolyBucket") (b := fun idx => evalPolyBucket (idx "polyEvalMod")
      (idx "limbsModS")) (by simp [dictRehashMod])) hPoly hLModS
  have hESec := evalSecSlot_meetsPrivO
    (pReh.get (n := "evalSecSlot") (b := fun idx => evalSecSlot (idx "copy")
      (idx "hornerStepClean") (idx "limbsModWord")) (by simp [dictRehashMod]))
    hCopy hHorn hModW
  have hPick := pickSecParams_meetsPrivO
    (pReh.get (n := "pickSecParams") (b := fun idx => pickSecParams (idx "randBits")
      (idx "barrettReduce")) (by simp [dictRehashMod])) hRB hBRed
  -- Create
  have hTPC := testPrimeCand_meetsPrivO
    (pCr.get (n := "testPrimeCand") (b := fun idx => testPrimeCand (idx "computeBarrettMu")
      (idx "limbsDecompMR") (idx "randBits") (idx "mrWitnessTest")) (by simp [dictCreateMod]))
    hMu hDecomp hRB hMRTest
  have hTryP := tryPrimeCand_meetsPrivO
    (pCr.get (n := "tryPrimeCand") (b := fun idx => tryPrimeCand (idx "copy")
      (idx "testPrimeCand")) (by simp [dictCreateMod])) hCopy hTPC
  have hFindP := findPrime_meetsPrivO
    (pCr.get (n := "findPrime") (b := fun idx => findPrime (idx "randBits")
      (idx "tryPrimeCand")) (by simp [dictCreateMod])) hRB hTryP
  have hSPC1 := samplePolyCoeff_meetsPrivO
    (pCr.get (n := "samplePolyCoeff") (b := fun idx => samplePolyCoeff (idx "randBits")
      (idx "limbsCmp") (idx "copy")) (by simp [dictCreateMod])) hRB hCmp hCopy
  have hSPC := samplePolyCoeffs_meetsPrivO
    (pCr.get (n := "samplePolyCoeffs") (b := fun idx => samplePolyCoeffs
      (idx "samplePolyCoeff")) (by simp [dictCreateMod])) hSPC1
  -- Bg1
  have hInitM := initMathParams_meetsPrivO (w := w)
    (pBg1.get (n := "initMathParams") (b := fun _ => initMathParams) (by simp [dictBg1Mod]))
  have hSecL := secLookup_meetsPrivO
    (pBg1.get (n := "secLookup") (b := fun idx => secLookup (idx "evalSecSlot")) (by simp [dictBg1Mod]))
    hESec
  have hBgIdle := bgStepIdle_meetsPrivO (w := w)
    (pBg1.get (n := "bgStepIdle") (b := fun _ => bgStepIdle) (by simp [dictBg1Mod]))
  have hBgAlloc := bgCopyAlloc_meetsPrivO (w := w)
    (pBg1.get (n := "bgCopyAlloc") (b := fun _ => bgCopyAlloc) (by simp [dictBg1Mod]))
  have hBgCopy := bgStepCopy_meetsPrivO
    (pBg1.get (n := "bgStepCopy") (b := fun idx => bgStepCopy (idx "bgCopyAlloc")) (by simp [dictBg1Mod]))
    hBgAlloc
  -- Bg2
  have hEPS := evalPoolEntrySecSlot_meetsPrivO
    (pBg2.get (n := "evalPoolEntrySecSlot") (b := fun idx => evalPoolEntrySecSlot
      (idx "evalKeyZ") (idx "evalSecSlot")) (by simp [dictBg2Mod])) hEKZ hESec
  have hEQB := evalPoolEntryQBucket_meetsPrivO
    (pBg2.get (n := "evalPoolEntryQBucket") (b := fun idx => evalPoolEntryQBucket
      (idx "evalKeyZ") (idx "evalPolyBucket")) (by simp [dictBg2Mod])) hEKZ hEPB
  have hBgPick := bgStepPick_meetsPrivO
    (pBg2.get (n := "bgStepPick") (b := fun idx => bgStepPick (idx "pickSecParams")) (by simp [dictBg2Mod]))
    hPick
  have hBgIE := bgStepInsertElem_meetsPrivO
    (pBg2.get (n := "bgStepInsertElem") (b := fun idx => bgStepInsertElem
      (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgInst := bgInstallBucket_meetsPrivO
    (pBg2.get (n := "bgInstallBucket") (b := fun idx => bgInstallBucket (idx "copy")) (by simp [dictBg2Mod]))
    hCopy
  have hBgIns := bgStepInsert_meetsPrivO
    (pBg2.get (n := "bgStepInsert") (b := fun idx => bgStepInsert
      (idx "bgStepInsertElem") (idx "bgInstallBucket")) (by simp [dictBg2Mod])) hBgIE hBgInst
  have hBgClr := bgStepClear_meetsPrivO
    (pBg2.get (n := "bgStepClear") (b := fun idx => bgStepClear
      (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgQDel := bgCommitQDel_meetsPrivO
    (pBg2.get (n := "bgCommitQDel") (b := fun idx => bgCommitQDel
      (idx "evalPoolEntryQBucket") (idx "qTabDelete")) (by simp [dictBg2Mod])) hEQB hQDel
  have hBgOClr := bgCommitOldClr_meetsPrivO
    (pBg2.get (n := "bgCommitOldClr") (b := fun idx => bgCommitOldClr
      (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgFin := bgCommitFinish_meetsPrivO (w := w)
    (pBg2.get (n := "bgCommitFinish") (b := fun _ => bgCommitFinish) (by simp [dictBg2Mod]))
  have hBgCom := bgStepCommit_meetsPrivO
    (pBg2.get (n := "bgStepCommit") (b := fun idx => bgStepCommit
      (idx "bgCommitQDel") (idx "bgCommitOldClr") (idx "bgCommitFinish")) (by simp [dictBg2Mod]))
    hBgQDel hBgOClr hBgFin
  -- BgStep
  have hEKB := evalKeyBuckets_meetsPrivO
    (pBgS.get (n := "evalKeyBuckets") (b := fun idx => evalKeyBuckets
      (idx "evalKeyZ") (idx "evalPolyBucket")) (by simp [dictBgStepMod])) hEKZ hEPB
  have hBgStep := bgStep_meetsPrivO
    (pBgS.get (n := "bgStep") (b := fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy")
      (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))
      (by simp [dictBgStepMod])) hBgIdle hBgCopy hBgPick hBgIns hBgClr hBgCom
  -- Ops1
  have hDA12 := dictDrawA1A2_meetsPrivO
    (pOps1.get (n := "dictDrawA1A2") (b := fun idx => dictDrawA1A2 (idx "randBits")) (by simp [dictOps1Mod]))
    hRB
  have hCrBig := dictCreateBig_meetsPrivO
    (pOps1.get (n := "dictCreateBig") (b := fun idx => dictCreateBig (idx "initMathParams")
      (idx "dictDrawA1A2") (idx "findPrime") (idx "samplePolyCoeffs")) (by simp [dictOps1Mod]))
    hInitM hDA12 hFindP hSPC
  have hCrO := dictCreate_meetsPrivO
    (pOps1.get (n := "dictCreate") (b := fun idx => dictCreate (idx "dictCreateBig")) (by simp [dictOps1Mod]))
    hCrBig
  have hFFO := dictFindFast_meetsPrivO
    (pOps1.get (n := "dictFindFast") (b := fun idx => dictFindFast (idx "evalKeyZ")
      (idx "evalPolyBucket") (idx "secLookup") (idx "qTabLookup")) (by simp [dictOps1Mod]))
    hEKZ hEPB hSecL hQLook
  -- Driver
  have hInfO := dictInsertNewFast_meetsPrivO
    (pDrv.get (n := "dictInsertNewFast") (b := fun idx => dictInsertNewFast (idx "evalKeyBuckets")
      (idx "qTabInsert") (idx "bgStep")) (by simp [dictDriverMod])) hEKB hQIns hBgStep
  obtain ⟨K_cr, hCr⟩ := hCrO
  obtain ⟨K_clr, hClr⟩ := hClrO
  obtain ⟨K_ff0, hFF⟩ := hFFO
  obtain ⟨K_inf, hInf⟩ := hInfO
  simp only [mul_one] at hFF hInf
  have hFE0 := dictFindEntry_meetsPriv
    (pOps1.get (n := "dictFindEntry") (b := fun idx => dictFindEntry (idx "poolScan")
      (idx "dictFindFast")) (by simp [dictOps1Mod])) hPScan hFF
  have hFE : MeetsPriv w p (idx "dictFindEntry")
      ((dictFindEntrySpec w).withCost fun x _ =>
        if x.2.1.isFast then K_ff0 + 100 else (K_ps + 100) * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) :=
    hFE0.conseq
      (fun x a => by
        dsimp only [Spec.withCost]
        set c1 := if x.2.1.isFast = true then K_ff0 + 100
          else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1) + 100
        set c2 := if x.2.1.isFast = true then K_ff0 + 100
          else (K_ps + 100) * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)
        have hle : c1 ≤ c2 := by
          dsimp only [c1, c2]; split_ifs
          · exact le_rfl
          · nlinarith
        have hcr : ($(c2 : ℤ) : Assn) ≤ $(c1 : ℤ) * Assn.gc := by
          rw [show (c2 : ℤ) = (c1 : ℤ) + ((c2 : ℤ) - c1) by ring, Assn.credits_add]
          exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))
        calc (dictFindEntrySpec w).pre x a * $ (c2 : ℤ)
            ≤ (dictFindEntrySpec w).pre x a * ($ (c1 : ℤ) * Assn.gc) :=
              Assn.mul_le_mul_of_le le_rfl hcr
          _ = ((dictFindEntrySpec w).pre x a * $ (c1 : ℤ)) * Assn.gc := by ac_rfl)
      (fun _ _ _ => Assn.le_mul_gc _)
  have hLk := dictLookup_meetsPriv
    (pOps1.get (n := "dictLookup") (b := fun idx => dictLookup (idx "dictFindEntry")) (by simp [dictOps1Mod]))
    hFE
  have hDel := dictDelete_meetsPriv
    (pOps1.get (n := "dictDelete") (b := fun idx => dictDelete (idx "dictFindEntry")) (by simp [dictOps1Mod]))
    hFE
  have hIns := dictInsert_meetsPriv
    (pDrv.get (n := "dictInsert") (b := fun idx => dictInsert (idx "dictFindEntry")
      (idx "dictInsertNewFast")) (by simp [dictDriverMod])) hFE hInf
  have hEn := dictEnum_meetsPriv (w := w)
    (pDrv.get (n := "dictEnum") (b := fun _ => dictEnum) (by simp [dictDriverMod]))
  exact ⟨⟨K_cr, K_clr, K_ps + 100, K_ff0 + 100, K_inf, hCr, hClr, hLk, hDel, hIns, hEn⟩⟩

/-- Link all verified dictionary modules into `DictProgramSpecsPriv w dictProgram dictIdx` for any
word size `w` with `2 < 2 ^ w` (e.g. `w ≥ 2`). -/
theorem dictProgram_specsPriv {w : ℕ} (hw : 2 < 2 ^ w) :
    Nonempty (DictProgramSpecsPriv w dictProgram dictIdx) :=
  dictModules_specsPriv hw fun _ hm => dictModules_placed hm

/-- Link all verified dictionary modules into `DictProgramSpecs w` for any word size `w` with
`2 < 2 ^ w` (e.g. `w ≥ 2`). -/
theorem dictProgram_specs {w : ℕ} (hw : 2 < 2 ^ w) : Nonempty (DictProgramSpecs w) := by
  obtain ⟨S⟩ := dictProgram_specsPriv (w := w) hw
  exact ⟨⟨S.K_cr, S.K_clr, S.K_ps, S.K_ff, S.K_inf,
    S.hCreate.meets, S.hClear.meets, S.hLookup.meets, S.hDelete.meets,
    S.hInsert.meets, S.hEnum.meets⟩⟩

end Vizing.Dict
