module

public import Vizing.DictWrap.Defs
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts
import Mathlib.Tactic

/-!
# Deterministic one-attempt and clear procedures for `rdict` (`Vizing/DictWrap/AttemptProgs`)

Defines and verifies (under `MeetsPriv`, i.e. `∀ isPriv, OMeets (Oracle.priv isPriv)`) the three
deterministic `O(k)` building blocks of the restarting dictionary wrapper:

1. `rdictTryCreate (fCr fClr) (pBuf, k, bWord)`: executes one attempt of `dictCreate` on a zeroed
   `dictMemSize k`-word buffer; returns `1` if `HDR_FALLBACK = 0`, otherwise clears the buffer via
   `dictClear` and returns `0`.
2. `rdictTryRebuild (fClr fCr fIns) (D, cnt)`: executes one attempt of clearing `pBuf`, calling
   `dictCreate`, and re-inserting the `cnt ≤ k / 2` enumerated live entries from `(pK1, pK2, pV)`
   while `HDR_FALLBACK = 0`; returns `1` if all succeed with `HDR_FALLBACK = 0`, else `0`.
3. `rdictClear (D)`: zeroes all `rdictMemSize k = 703 * k + 716` words of the private block at `D`
   with zero callees, returning `Assn.free D (rdictMemSize k)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### Helper lemmas for splitting `DictMemState.hdr` uniformly -/

/-- Remaining assertion of `ms.toAssn pBuf k` after splitting off the 32-word header `ms.hdr`. -/
def dictMemTailAssn (pBuf k : ℕ) : DictMemState → Assn
  | .small st =>
      Assn.list (pBuf + HDR_SIZE) st.pool * Assn.list (pBuf + HDR_SIZE + 4 * k) st.pad
  | .big st =>
      Assn.list (pBuf + OFF_A1) st.a1s * Assn.list (pBuf + OFF_A2) st.a2s *
      Assn.list (pBuf + OFF_P) st.pBuf * Assn.list (pBuf + OFF_MU) st.muBuf *
      Assn.list (pBuf + OFF_H) st.hBuf * Assn.list (pBuf + OFF_HQ) st.hqBuf *
      Assn.list (pBuf + OFF_WG1) st.wg1Buf * Assn.list (pBuf + OFF_WG2) st.wg2Buf *
      Assn.list (pBuf + OFF_WOLDG1) st.woldg1Buf * Assn.list (pBuf + OFF_WOLDG2) st.woldg2Buf *
      Assn.list (pBuf + OFF_SCRATCH) st.scr * st.dynAssn pBuf k

theorem dictMem_toAssn_split_hdr (pBuf k : ℕ) (ms : DictMemState) :
    ms.toAssn pBuf k = Assn.list pBuf ms.hdr * dictMemTailAssn pBuf k ms := by
  cases ms with
  | small st =>
    simp [DictMemState.toAssn, DictSmallState.toAssn, dictMemTailAssn,
      DictMemState.hdr, mul_assoc]
  | big st =>
    simp [DictMemState.toAssn, DictBigState.toAssn, DictBigState.fixedAssn,
      dictMemTailAssn, DictMemState.hdr, mul_assoc]

theorem dictMem_hdr_length {k : ℕ} {ms : DictMemState} (hwf : ms.WF k) :
    ms.hdr.length = 32 := by
  cases ms with
  | small st => exact hwf.2.1
  | big st => exact hwf.2.1

theorem dictPostCreate_poolLen_eq_zero {w k bWord : ℕ} {ms : DictMemState}
    (h : DictPostCreate w k bWord ms) : ms.hdr.getD HDR_POOLLEN 0 = 0 := by
  cases ms with
  | small st => exact h.2.2.2.2.2.2.1
  | big st => exact h.2.2.2.2.2.2.1

/-! ### 1. `rdictTryCreate`: one creation attempt (`O(k)` deterministic) -/

/-- Execute one attempt of `dictCreate(pBuf, k, bWord)`. Returns `1` if `HDR_FALLBACK = 0`,
otherwise zeroes `pBuf` via `dictClear(pBuf, k)` and returns `0`. -/
wram_def rdictTryCreate (fCr fClr : ℕ) (pBuf, k, bWord) {
  u := fCr(pBuf, k, bWord)
  fb := mem[pBuf + 3]
  if fb == 0 {
    return 1
  }
  u := fClr(pBuf, k)
  return 0
}

/-- Specification of `rdictTryCreate`: on a zeroed `dictMemSize k`-word buffer, returns `1` with
a fast `DictFullInv` empty dictionary, or `0` with the buffer returned zeroed for the next retry. -/
def rdictTryCreateSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, bWord) args =>
    ⨆ (pBuf : ℕ),
      ⌜args = [pBuf, k, bWord] ∧ RDictParamsOk w k bWord⌝ *
      Assn.list pBuf (List.replicate (dictMemSize k) 0)
  post := fun (k, bWord) args v =>
    ⨆ (pBuf : ℕ),
      ⌜args = [pBuf, k, bWord] ∧ (v = 0 ∨ v = 1)⌝ *
      if v = 1 then
        ⨆ (ms : DictMemState),
          ⌜DictFullInv w k ms Vizing.Dict.DictState.empty ∧
            ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
            ms.hdr.getD HDR_POOLLEN 0 = 0⌝ *
          ms.toAssn pBuf k
      else
        Assn.list pBuf (List.replicate (dictMemSize k) 0)

/-- Cost constant per `(k + 1)` words for `rdictTryCreate`. -/
def tryCreateCostK {w : ℕ} {p : Program} {fCr fClr fLk fDel fIns fEn : ℕ}
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) : ℕ :=
  B.K_cr + B.K_clr + 40

theorem rdictTryCreate_meetsPriv {w : ℕ} {p : Program} {f fCr fClr fLk fDel fIns fEn : ℕ}
    (hp : p.procs[f]? = some (rdictTryCreate fCr fClr))
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) :
    MeetsPriv w p f
      ((rdictTryCreateSpec w).withCost fun x _ => tryCreateCostK B * (x.1 + 1)) := by
  intro isPriv
  have hCr := B.hCreate.priv isPriv
  have hClr := B.hClear.priv isPriv
  sep_enter ⟨k, bWord⟩
  have hk1 : 1 ≤ k := by have := h.1; omega
  have h4096 : 4096 < 2 ^ w := h.2.1
  have hmem : dictMemSize k < 2 ^ w := h.dictMemSize_lt
  have hbw := h.2.2.2
  sep_step from (k, bWord) with hcr_post -- u := fCr(pBuf, k, bWord)
  have hFull : DictFullInv w k ms Vizing.Dict.DictState.empty :=
    DictFullInv.of_postCreate hk1 hmem hcr_post
  have hwf : ms.WF k := hFull.1.hwf
  have hhdr_len : ms.hdr.length = 32 := dictMem_hdr_length hwf
  have hplen0 : ms.hdr.getD HDR_POOLLEN 0 = 0 := dictPostCreate_poolLen_eq_zero hcr_post
  sep_apply dictMem_toAssn_split_hdr pBuf k ms
  sep_words
  have hhdr_w : pBuf + ms.hdr.length ≤ 2 ^ w :=
    ‹ms.hdr ≠ [] → pBuf + ms.hdr.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hfb_get : ms.hdr[3]'(by omega) = ms.hdr.getD HDR_FALLBACK 0 :=
    (List.getD_eq_getElem ms.hdr 0 (by omega)).symm
  sep_step -- fb := mem[pBuf + 3]
  subst fb; rw [hfb_get]
  sep_step -- if fb == 0
  · sep_apply (dictMem_toAssn_split_hdr pBuf k ms).symm
    sep_run
    simp only [↓reduceIte]
    sep_entail
    unfold tryCreateCostK; push_cast; nlinarith
  · sep_step -- skip nop
    sep_apply (dictMem_toAssn_split_hdr pBuf k ms).symm
    sep_apply DictMemState.toAssn_eq_list hwf pBuf
    have hlen_l : ms.toList.length = dictMemSize k := DictMemState.toList_length hwf
    sep_step from (k, ms.toList) -- u := fClr(pBuf, k)
    sep_run
    simp only [zero_ne_one, ↓reduceIte]
    sep_entail
    unfold tryCreateCostK; push_cast; nlinarith

/-! ### 2. `rdictTryRebuild`: one rebuild attempt (`O(k)` deterministic) -/

/-- Execute one attempt of rebuilding the dictionary at `D`: clear `pBuf`, call `dictCreate`,
and if `HDR_FALLBACK = 0`, re-insert all `cnt` entries from `(pK1, pK2, pV)` while
`HDR_FALLBACK = 0`. Returns `1` iff the resulting dictionary has `HDR_FALLBACK = 0`. -/
wram_def rdictTryRebuild (fClr fCr fIns : ℕ) (D, cnt) {
  k := mem[D]
  bWord := mem[D + 1]
  pBuf := mem[D + 4]
  pK1 := mem[D + 5]
  pK2 := mem[D + 6]
  pV := mem[D + 7]
  u := fClr(pBuf, k)
  u := fCr(pBuf, k, bWord)
  fb := mem[pBuf + 3]
  if fb == 0 {
    i := 0
    while i < cnt {
      if fb == 0 {
        k1 := mem[pK1 + i]
        k2 := mem[pK2 + i]
        val := mem[pV + i]
        u := fIns(pBuf, k1, k2, val)
        fb := mem[pBuf + 3]
      }
      i := i + 1
    }
  }
  if fb == 0 {
    return 1
  }
  return 0
}

/-- Specification of `rdictTryRebuild`: given an `RDictState` whose enum buffers `(o1, o2, ov)`
hold the `cnt ≤ k / 2` live entries `es` in their first `cnt` slots, runs one rebuild attempt in
`O(k)` deterministic time and returns `1` iff `HDR_FALLBACK = 0` at the end. -/
def rdictTryRebuildSpec (w : ℕ) : Spec (RDictState × List (ℕ × ℕ × ℕ)) where
  pre := fun (rs, es) args =>
    ⨆ (D : ℕ),
      ⌜args = [D, es.length] ∧ RDictParamsOk w rs.k rs.bWord ∧ rs.WF ∧
        es.length ≤ rs.k / 2 ∧
        rs.o1.take es.length = es.map (·.1) ∧
        rs.o2.take es.length = es.map (·.2.1) ∧
        rs.ov.take es.length = es.map (·.2.2)⌝ *
      rs.toAssn D
  post := fun (rs, es) args v =>
    ⨆ (D : ℕ) (ms' : DictMemState),
      ⌜args = [D, es.length] ∧ (v = 0 ∨ v = 1) ∧ ms'.WF rs.k ∧
        (v = 1 →
          DictFullInv w rs.k ms' (insertEntries Vizing.Dict.DictState.empty es) ∧
          ms'.hdr.getD HDR_FALLBACK 0 = 0 ∧
          ms'.hdr.getD HDR_POOLLEN 0 ≤ es.length)⌝ *
      ({ rs with ms := ms' } : RDictState).toAssn D

/-- Cost constant per `(k + 1)` words for `rdictTryRebuild`. -/
def tryRebuildCostK {w : ℕ} {p : Program} {fCr fClr fLk fDel fIns fEn : ℕ}
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) : ℕ :=
  B.K_clr + B.K_cr + B.opConst + 90

private lemma insertEntries_take_succ (es : List (ℕ × ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    insertEntries Vizing.Dict.DictState.empty (es.take (i + 1)) =
      (DictOp.insert es[i].1 es[i].2.1 es[i].2.2 |>.eval
        (insertEntries Vizing.Dict.DictState.empty (es.take i))).1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    insertEntries_append, dictOp_insert_eval_eq]
  rfl

private lemma getElem_of_take_eq_map {xs : List ℕ} {es : List (ℕ × ℕ × ℕ)} {f : ℕ × ℕ × ℕ → ℕ}
    (htake : xs.take es.length = es.map f) {i : ℕ} (hi : i < es.length) (hxi : i < xs.length) :
    xs[i]'hxi = f (es[i]'hi) := by
  have h1 : (xs.take es.length)[i]'(by simp; omega) = (es.map f)[i]'(by simp; omega) := by
    simp only [htake]
  simpa [List.getElem_take, List.getElem_map] using h1

theorem rdictTryRebuild_meetsPriv {w : ℕ} {p : Program} {f fCr fClr fLk fDel fIns fEn : ℕ}
    (hp : p.procs[f]? = some (rdictTryRebuild fClr fCr fIns))
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) :
    MeetsPriv w p f
      ((rdictTryRebuildSpec w).withCost fun x _ => tryRebuildCostK B * (x.1.k + 1)) := by
  intro isPriv
  have hClr := B.hClear.priv isPriv
  have hCr := B.hCreate.priv isPriv
  have hIns := B.hInsert.priv isPriv
  sep_enter ⟨rs, es⟩ with hParams hWF hes_le ho1 ho2 hov
  rcases hWF with ⟨hms_wf, ho1_len, ho2_len, hov_len⟩
  have hk1 : 1 ≤ rs.k := by have := hParams.1; omega
  have h4096 : 4096 < 2 ^ w := hParams.2.1
  have hmem : dictMemSize rs.k < 2 ^ w := hParams.dictMemSize_lt
  have hbw := hParams.2.2.2
  dsimp only [RDictState.toAssn]
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  -- Read header fields
  sep_step -- k := mem[D]
  sep_step -- bWord := mem[D + 1]
  sep_step -- pBuf := mem[D + 4]
  sep_step -- pK1 := mem[D + 5]
  sep_step -- pK2 := mem[D + 6]
  sep_step -- pV := mem[D + 7]
  simp only [RDictState.hdrList, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst k bWord pBuf pK1 pK2 pV
  -- Convert old `rs.ms.toAssn` to flat list and clear it
  sep_apply DictMemState.toAssn_eq_list hms_wf (D + roffBuf)
  have htoList_len : rs.ms.toList.length = dictMemSize rs.k := DictMemState.toList_length hms_wf
  sep_step from (rs.k, rs.ms.toList) -- u := fClr(pBuf, k)
  sep_step from (rs.k, rs.bWord) with hcr_post -- u := fCr(pBuf, k, bWord)
  have hFull0 : DictFullInv w rs.k ms Vizing.Dict.DictState.empty :=
    DictFullInv.of_postCreate hk1 hmem hcr_post
  have hwf0 : ms.WF rs.k := hFull0.1.hwf
  have hhdr0_len : ms.hdr.length = 32 := dictMem_hdr_length hwf0
  have hplen0 : ms.hdr.getD HDR_POOLLEN 0 = 0 := dictPostCreate_poolLen_eq_zero hcr_post
  sep_apply dictMem_toAssn_split_hdr (D + roffBuf) rs.k ms
  sep_words
  have hbuf_hdr_w : D + roffBuf + ms.hdr.length ≤ 2 ^ w :=
    ‹ms.hdr ≠ [] → D + roffBuf + ms.hdr.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hfb0_get : ms.hdr[3]'(by omega) = ms.hdr.getD HDR_FALLBACK 0 :=
    (List.getD_eq_getElem ms.hdr 0 (by omega)).symm
  sep_step -- fb := mem[pBuf + 3]
  subst fb; rw [hfb0_get]
  sep_apply (dictMem_toAssn_split_hdr (D + roffBuf) rs.k ms).symm
  sep_step -- if fb == 0
  · -- fb = 0 after create: run re-insertion loop `i = 0 .. es.length - 1`
    sep_step -- assoc
    sep_step -- i := 0
    sep_while (fun q : ℕ × DictMemState × ℕ × ℕ × ℕ × ℕ =>
      (⟨[D, es.length, rs.k, rs.bWord, D + roffBuf, D + roffK1 rs.k, D + roffK2 rs.k,
         D + roffV rs.k, q.2.2.1, q.2.1.hdr.getD HDR_FALLBACK 0, q.1,
         q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2], (),
        q.1 ≤ es.length ∧ q.2.1.WF rs.k ∧
        (q.2.1.hdr.getD HDR_FALLBACK 0 = 0 →
          DictFullInv w rs.k q.2.1 (insertEntries Vizing.Dict.DictState.empty (es.take q.1)) ∧
          q.2.1.hdr.getD HDR_POOLLEN 0 ≤ q.1),
        (B.opConst + 55) * (es.length - q.1) + 20,
        [Assn.list D (rs.hdrList D), q.2.1.toAssn (D + roffBuf) rs.k,
         Assn.list (D + roffK1 rs.k) rs.o1, Assn.list (D + roffK2 rs.k) rs.o2,
         Assn.list (D + roffV rs.k) rs.ov]⟩ : OSInv Unit))
      (fun q => es.length - q.1)
      from (0, ms, 0, 0, 0, 0) with ⟨iv, msCur, uv, k1v, k2v, valv⟩
    · -- Loop body: `iv < es.length`
      have hiv : iv < es.length := by omega
      have hfb_cur := hinv_2
      sep_step -- if fb == 0
      · -- fb = 0: insert entry `es[iv]`
        obtain ⟨hFull_cur, hplen_cur⟩ := hfb_cur hcond_2
        have hi_o1 : iv < rs.o1.length := by omega
        have hi_o2 : iv < rs.o2.length := by omega
        have hi_ov : iv < rs.ov.length := by omega
        have ho1_w : D + roffK1 rs.k + rs.o1.length ≤ 2 ^ w :=
          ‹rs.o1 ≠ [] → D + roffK1 rs.k + rs.o1.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
        have ho2_w : D + roffK2 rs.k + rs.o2.length ≤ 2 ^ w :=
          ‹rs.o2 ≠ [] → D + roffK2 rs.k + rs.o2.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
        have hov_w : D + roffV rs.k + rs.ov.length ≤ 2 ^ w :=
          ‹rs.ov ≠ [] → D + roffV rs.k + rs.ov.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
        sep_step -- assoc
        sep_step -- k1 := mem[pK1 + i]
        sep_step -- assoc
        sep_step -- k2 := mem[pK2 + i]
        sep_step -- assoc
        sep_step -- val := mem[pV + i]
        have hk1_eq : rs.o1[iv]'hi_o1 = (es[iv]'hiv).1 := getElem_of_take_eq_map ho1 hiv hi_o1
        have hk2_eq : rs.o2[iv]'hi_o2 = (es[iv]'hiv).2.1 := getElem_of_take_eq_map ho2 hiv hi_o2
        have hv_eq : rs.ov[iv]'hi_ov = (es[iv]'hiv).2.2 := getElem_of_take_eq_map hov hiv hi_ov
        subst k1 k2 val; rw [hk1_eq, hk2_eq, hv_eq]
        have hplen_lt : dictFindEntryVal msCur (es[iv]'hiv).1 (es[iv]'hiv).2.1 = 0 →
            msCur.hdr.getD HDR_POOLLEN 0 < rs.k := fun _ => by omega
        obtain ⟨hins_ready, hins_bd, hins_pl, hins_big⟩ :=
          hFull_cur.insert_pre (es[iv]'hiv).1 (es[iv]'hiv).2.1 (es[iv]'hiv).2.2 hplen_lt
        have hcost_le := B.insert_cost_le hFull_cur hcond_2
        sep_step -- assoc
        sep_step from (rs.k, msCur, (es[iv]'hiv).1, (es[iv]'hiv).2.1, (es[iv]'hiv).2.2, BigInv w rs.k)
          with hms'_wf hins_post
          -- u := fIns(pBuf, k1, k2, val)
        obtain ⟨hFull_nxt, hplen_nxt⟩ :=
          hFull_cur.insert_preserves hms'_wf hplen_lt hins_post
        have hhdr'_len : ms'.hdr.length = 32 := dictMem_hdr_length hms'_wf
        sep_apply dictMem_toAssn_split_hdr (D + roffBuf) rs.k ms'
        sep_words
        have hbuf'_w : D + roffBuf + ms'.hdr.length ≤ 2 ^ w :=
          ‹ms'.hdr ≠ [] → D + roffBuf + ms'.hdr.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
        have hfb'_get : ms'.hdr[3]'(by omega) = ms'.hdr.getD HDR_FALLBACK 0 :=
          (List.getD_eq_getElem ms'.hdr 0 (by omega)).symm
        sep_step -- fb := mem[pBuf + 3]
        subst fb; rw [hfb'_get]
        sep_apply (dictMem_toAssn_split_hdr (D + roffBuf) rs.k ms').symm
        sep_run
        all_goals first
          | omega
          | (intro _; rw [insertEntries_take_succ es hiv]; exact ⟨hFull_nxt, by omega⟩)
          | (have hc_z : (((if msCur.isFast = true then B.K_ff + B.K_inf
                else B.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1)) + 160 : ℕ) : ℤ) ≤ B.opConst := by
                exact_mod_cast hcost_le
             have hsub : (es.length : ℤ) - (iv : ℤ) = ((es.length : ℤ) - ((iv + 1 : ℕ) : ℤ)) + 1 := by
                push_cast; ring
             clear * - hc_z hsub; rw [hsub]; nlinarith)
          | (cases msCur <;> exact hins_big)
      · -- fb ≠ 0: skip insert
        sep_run
    · -- After while loop: `iv = es.length`
      have hiv_eq : iv = es.length := by omega
      subst hiv_eq
      rw [List.take_length] at hinv_2
      have hfold_cur : Assn.list D (rs.hdrList D) * msCur.toAssn (D + roffBuf) rs.k *
          Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
          Assn.list (D + roffV rs.k) rs.ov = ({ rs with ms := msCur } : RDictState).toAssn D := rfl
      sep_step -- if fb == 0
      · sep_apply hfold_cur
        sep_run
        intro _
        have hok := hinv_2 ‹msCur.hdr.getD HDR_FALLBACK 0 = 0›
        exact ⟨hok.1, ‹msCur.hdr.getD HDR_FALLBACK 0 = 0›, hok.2⟩
      · sep_step -- skip nop
        sep_apply hfold_cur
        sep_run
    · -- Entry credits
      have hhalf : es.length ≤ rs.k := by omega
      unfold tryRebuildCostK
      have h1 : (B.opConst + 55) * es.length ≤ (B.opConst + 55) * rs.k :=
        Nat.mul_le_mul_left _ hhalf
      clear * - h1; push_cast at h1 ⊢; nlinarith
    · -- Entry invariant
      intro _; simp only [List.take_zero, insertEntries]; exact ⟨hFull0, by omega⟩
  · -- fb ≠ 0 right after dictCreate: skip loop and return 0
    sep_step -- skip nop
    sep_step -- if fb == 0 (auto else)
    sep_step -- skip nop
    have hfold : Assn.list D [rs.k, rs.bWord, rs.opCount, rs.outVal, D + roffBuf,
        D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0] *
        ms.toAssn (D + roffBuf) rs.k *
        Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
        Assn.list (D + roffV rs.k) rs.ov = ({ rs with ms := ms } : RDictState).toAssn D := rfl
    sep_apply hfold
    sep_run
    unfold tryRebuildCostK
    clear * -; push_cast; nlinarith

/-! ### 3. `rdictClear`: deterministic zeroing of the entire private block (`O(k)`) -/

/-- Zero all `rdictMemSize k = 703 * k + 716` words of the restarting dictionary block at `D`,
reading `k := mem[D]` and calling no other procedures. -/
wram_def rdictClear (D) {
  k := mem[D]
  tot := 703 * k + 716
  for i in 0 .. tot {
    mem[D + i] := 0
  }
  return 0
}

/-- Specification of `rdictClear(D)`: zeroes all `rdictMemSize k` words at `D`, returning
`Assn.free D (rdictMemSize k)` in `O(k)` deterministic time. -/
def rdictClearSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (k, xs) args =>
    ⨆ (D : ℕ),
      ⌜args = [D] ∧ xs.length = rdictMemSize k ∧ xs.getD 0 0 = k ∧
        rdictMemSize k < 2 ^ w ∧ 4096 < 2 ^ w⌝ *
      Assn.list D xs
  post := fun (k, _) args v =>
    ⨆ (D : ℕ),
      ⌜args = [D] ∧ v = 0⌝ *
      Assn.list D (List.replicate (rdictMemSize k) 0)

theorem rdictClear_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rdictClear) :
    MeetsPriv w p f ((rdictClearSpec w).withCost fun x _ => 16 * rdictMemSize x.1 + 40) := by
  intro isPriv
  sep_enter ⟨k0, xs⟩ with hlen hk0 hmem h4096
  have htot_eq : rdictMemSize k0 = 703 * k0 + 716 := rdictMemSize_eq k0
  have hxs_pos : 0 < xs.length := by omega
  sep_words
  have hxs_w : D + xs.length ≤ 2 ^ w :=
    ‹xs ≠ [] → D + xs.length ≤ 2 ^ w› (List.ne_nil_of_length_pos hxs_pos)
  have hget0 : xs[0]'hxs_pos = k0 := by
    rw [← hk0]; exact (List.getD_eq_getElem xs 0 hxs_pos).symm
  sep_step -- k := mem[D]
  rw [hget0]
  sep_step -- tot := 703 * k + 716
  subst tot; rw [← htot_eq]
  sep_for fun i => ⟨[D, k0, rdictMemSize k0, i], (), i ≤ rdictMemSize k0,
    6 * (rdictMemSize k0 - i) + 4,
    [Assn.list D ((List.replicate (rdictMemSize k0) 0).take i ++ xs.drop i)]⟩
  · sep_run
    exact set_take_append_drop (by simpa [hlen] using hhi) (by simp [hlen]) (by simp)
  · sep_run

end Vizing.DictWrap
