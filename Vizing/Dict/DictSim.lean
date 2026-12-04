module

public import Vizing.Dict.DictInv
import Mathlib.Tactic

/-!
# Transition preservation and lockstep `IdealWorker` simulation (`DictSim`)

Proves that `BigFastInv` and `DictFullInv` are preserved across all dictionary operations and
background worker phases:

1. **Arena & queue transition helpers**: `ArenaHolds.insert_elem`, `ArenaHolds.clear_head`,
   `queue_drop_take_set_tail`, `queue_drop_take_succ_head`, `bucketEntries_append_new`.
2. **All 6 `bgStep` phases**: `bgStep_idle_preserves`, `bgStep_copy_preserves`,
   `bgStep_pick_preserves`, `bgStep_insert_preserves`, `bgStep_clear_preserves`,
   `bgStep_commit_preserves`, combined into `bgStepPost_preserves_bigFastInv` and
   `bgStepPost_preserves_poolInv`.
3. **New-key arrival (`dictInsertNewFastMid`)**: `insertNewFastMid_preserves_bigFastInv` and
   pigeonhole condition `qTabInsAux_ok_of_card_lt` showing `Q_tab` overflows only when
   `#{e ∈ activeQ | h_Q(e) = bQ} ≥ dictBQ = 20`.
4. **Unified `DictFullInv`**: unconditional preservation under `dictCreate`, `dictLookup`,
   `dictDelete`, and `dictInsert` (for EVERY random tape `ω`), proving exact `DictState`
   semantics and discharging all preconditions of `dictProgram_specs`.
-/

@[expose] public section

namespace Vizing.Dict

open Finset WordRAM.Std

private lemma four_mul_sq_pos {c : ℕ} (hc : 1 ≤ c) : 0 < 4 * c ^ 2 :=
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hc))

/-! ### 1. Reusable transition helpers -/

/-- `DictHashValid` depends only on the hash header fields `{1, 5, 7, 8, 9, 10}` and header length. -/
theorem dictHashValid_congr_hdr {w : ℕ} {hdr hdr' a1s a2s ps mus : List ℕ}
    (h : DictHashValid w hdr a1s a2s ps mus) (hlen : hdr'.length = HDR_SIZE)
    (h1 : hdr'.getD HDR_BWORD 0 = hdr.getD HDR_BWORD 0)
    (h5 : hdr'.getD HDR_LOGK 0 = hdr.getD HDR_LOGK 0)
    (h7 : hdr'.getD HDR_BK 0 = hdr.getD HDR_BK 0)
    (h8 : hdr'.getD HDR_Q 0 = hdr.getD HDR_Q 0)
    (h9 : hdr'.getD HDR_M 0 = hdr.getD HDR_M 0)
    (h10 : hdr'.getD HDR_CASE 0 = hdr.getD HDR_CASE 0) :
    DictHashValid w hdr' a1s a2s ps mus := by
  unfold DictHashValid at h ⊢
  rw [h1, h5, h7, h8, h9, h10]
  exact ⟨hlen, h.2⟩

/-- Inserting entry `e` into an empty slot of `ArenaHolds` appends `e`. -/
theorem ArenaHolds.insert_elem {st : DictBigState} {arena : List ℕ} {ptr cap e : ℕ}
    {g1 g2 es : List ℕ} (h : ArenaHolds st arena ptr cap g1 g2 es)
    (hcap : 1 ≤ cap) (he1 : 1 ≤ e) (he_le : e ≤ st.hdr.getD HDR_POOLLEN 0)
    (hptr : ptr + 4 * cap ^ 2 ≤ arena.length)
    (hempty : arena.getD (ptr + poolEntrySecSlot st g1 g2 cap e) 0 = 0) :
    ArenaHolds st (arena.set (ptr + poolEntrySecSlot st g1 g2 cap e) e) ptr cap g1 g2
      (es ++ [e]) := by
  set s0 := poolEntrySecSlot st g1 g2 cap e
  have hs0_lt : s0 < 4 * cap ^ 2 := by
    unfold s0 poolEntrySecSlot secSlotVal; exact Nat.mod_lt _ (four_mul_sq_pos hcap)
  refine ⟨fun x hx => ?_, fun j hj hnz => ?_⟩
  · rcases List.mem_append.mp hx with hx_es | hx_e
    · obtain ⟨hx1, hx2, hxa⟩ := h.1 x hx_es
      have hne_s : poolEntrySecSlot st g1 g2 cap x ≠ s0 := by
        intro heq; rw [heq, hempty] at hxa; omega
      exact ⟨hx1, hx2, by rw [inv_getD_set_ne (by omega)]; exact hxa⟩
    · simp only [List.mem_singleton] at hx_e; subst hx_e
      exact ⟨he1, he_le, inv_getD_set_self (by omega)⟩
  · by_cases hjs : j = s0
    · subst hjs
      exact ⟨e, List.mem_append_right _ (List.mem_singleton_self _),
        inv_getD_set_self (by omega), rfl⟩
    · rw [inv_getD_set_ne (by omega)] at hnz ⊢
      obtain ⟨x, hx_mem, hx_eq, hx_s⟩ := h.2 j hj hnz
      exact ⟨x, List.mem_append_left _ hx_mem, hx_eq, hx_s⟩

/-- Clearing the head entry `e` of `ArenaHolds` removes `e` when `e ∉ rest`. -/
theorem ArenaHolds.clear_head {st : DictBigState} {arena : List ℕ} {ptr cap e : ℕ}
    {g1 g2 rest : List ℕ} (h : ArenaHolds st arena ptr cap g1 g2 (e :: rest))
    (hnot : e ∉ rest) (_hptr : ptr + 4 * cap ^ 2 ≤ arena.length) :
    ArenaHolds st (arena.set (ptr + poolEntrySecSlot st g1 g2 cap e) 0) ptr cap g1 g2 rest := by
  set s0 := poolEntrySecSlot st g1 g2 cap e
  obtain ⟨he1, _, hea⟩ := h.1 e List.mem_cons_self
  refine ⟨fun x hx => ?_, fun j hj hnz => ?_⟩
  · obtain ⟨hx1, hx2, hxa⟩ := h.1 x (List.mem_cons_of_mem _ hx)
    have hne_x : x ≠ e := fun heq => hnot (heq ▸ hx)
    have hne_s : poolEntrySecSlot st g1 g2 cap x ≠ s0 := by
      intro heq; rw [heq, hea] at hxa; exact hne_x hxa.symm
    exact ⟨hx1, hx2, by rw [inv_getD_set_ne (by omega)]; exact hxa⟩
  · by_cases hjs : j = s0
    · subst hjs
      by_cases hlt : ptr + s0 < arena.length
      · rw [inv_getD_set_self hlt] at hnz; exact absurd rfl hnz
      · rw [List.getD_eq_default _ 0 (by simp; omega)] at hnz; exact absurd rfl hnz
    · rw [inv_getD_set_ne (by omega)] at hnz ⊢
      obtain ⟨x, hx_mem, hx_eq, hx_s⟩ := h.2 j hj hnz
      rcases List.mem_cons.mp hx_mem with rfl | hx_r
      · exact absurd hx_s (Ne.symm hjs)
      · exact ⟨x, hx_r, hx_eq, hx_s⟩

/-- Appending `b` at index `qt` of `queue` appends `[b]` to `(queue.drop qh).take (qt - qh)`. -/
theorem queue_drop_take_set_tail {q L : List ℕ} {qh qt b : ℕ}
    (hle : qh ≤ qt) (hqt : qt < q.length) (h : (q.drop qh).take (qt - qh) = L) :
    ((q.set qt b).drop qh).take (qt + 1 - qh) = L ++ [b] := by
  have h1 : qt + 1 - qh = (qt - qh) + 1 := by omega
  rw [h1, List.take_add_one, List.getElem?_drop, show qh + (qt - qh) = qt by omega,
      List.getElem?_set_self hqt, Option.toList_some]
  have hprev : ((q.set qt b).drop qh).take (qt - qh) = (q.drop qh).take (qt - qh) :=
    drop_take_set_disj (Or.inr (by omega))
  rw [hprev, h]

/-- Popping the head of `queue` when `(q.drop qh).take (qt - qh) = b :: rest`. -/
theorem queue_drop_take_succ_head {q rest : List ℕ} {qh qt b : ℕ}
    (hlt : qh < qt) (hqt : qt ≤ q.length) (h : (q.drop qh).take (qt - qh) = b :: rest) :
    q.getD qh 0 = b ∧ (q.drop (qh + 1)).take (qt - (qh + 1)) = rest := by
  have h1 : qt - qh = (qt - (qh + 1)) + 1 := by omega
  have hdrop : q.drop qh = q[qh]'(by omega) :: q.drop (qh + 1) := List.drop_eq_getElem_cons (by omega)
  rw [h1, hdrop, List.take_succ_cons] at h
  injection h with hb hrest
  exact ⟨by rw [List.getD_eq_getElem _ 0 (by omega)]; exact hb, hrest⟩

/-- `take (pos + 1)` after setting `wBuf[pos] := cur`. -/
theorem wBuf_take_set_succ {wBuf : List ℕ} {pos cur : ℕ} (hpos : pos < wBuf.length) :
    (wBuf.set pos cur).take (pos + 1) = wBuf.take pos ++ [cur] := by
  rw [List.take_add_one, List.getElem?_set_self hpos, Option.toList_some]
  congr 1
  have h := drop_take_set_disj (xs := wBuf) (idx := pos) (v := cur) (a := 0) (len := pos)
    (Or.inr (by omega))
  simpa using h

/-- `take n` equals `xs.take m ++ [xs[m]]` for `m < xs.length`. -/
theorem list_take_succ_of_lt {xs : List ℕ} {m : ℕ} (hm : m < xs.length) :
    xs.take (m + 1) = xs.take m ++ [xs.getD m 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
      List.getD_eq_getElem _ 0 hm]

/-- `drop m` splits off its head `xs.getD m 0` when `m < xs.length`. -/
theorem list_drop_eq_cons_getD {xs : List ℕ} {m : ℕ} (hm : m < xs.length) :
    xs.drop m = xs.getD m 0 :: xs.drop (m + 1) := by
  rw [List.drop_eq_getElem_cons hm, List.getD_eq_getElem _ 0 hm]

/-- Helper: `st.wBuf.take pos` is Nodup when `st.wBuf.take ni = activeSnap st b` and `pos ≤ ni`. -/
theorem wBuf_take_nodup {st : DictBigState} {b ni pos : ℕ}
    (htake : st.wBuf.take ni = activeSnap st b) (hpos : pos ≤ ni) :
    (st.wBuf.take pos).Nodup := by
  have hsub : st.wBuf.take pos = (activeSnap st b).take pos := by
    rw [← htake, List.take_take, Nat.min_eq_left hpos]
  rw [hsub]
  exact ((bucketEntries_nodup st b).drop).take

/-- `BigFastInv` is preserved when modifying only `scr`, or only `pool` value/present slots. -/
theorem BigFastInv.congr_scr_val_pres {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) (hwf' : st'.WF k)
    (hhdr : st'.hdr = st.hdr) (ha1 : st'.a1s = st.a1s) (ha2 : st'.a2s = st.a2s)
    (hp : st'.pBuf = st.pBuf) (hmu : st'.muBuf = st.muBuf)
    (hh : st'.hBuf = st.hBuf) (hhq : st'.hqBuf = st.hqBuf)
    (hwg1 : st'.wg1Buf = st.wg1Buf) (hwg2 : st'.wg2Buf = st.wg2Buf)
    (hog1 : st'.woldg1Buf = st.woldg1Buf) (hog2 : st'.woldg2Buf = st.woldg2Buf)
    (hpn : st'.poolNext = st.poolNext) (hmarr : st'.marr = st.marr)
    (hqueue : st'.queue = st.queue) (hqtab : st'.qtab = st.qtab)
    (hwBuf : st'.wBuf = st.wBuf) (hpow2 : st'.pow2 = st.pow2)
    (harena : st'.arena = st.arena)
    (hkeys : ∀ i, st'.pool.getD (4 * i) 0 = st.pool.getD (4 * i) 0 ∧
                  st'.pool.getD (4 * i + 1) 0 = st.pool.getD (4 * i + 1) 0) :
    BigFastInv w k st' iw := by
  have hps : st'.ps = st.ps := by simp [DictBigState.ps, hp, hhdr]
  have hmus : st'.mus = st.mus := by simp [DictBigState.mus, hmu, hhdr]
  have hhc : st'.hCoeffs = st.hCoeffs := by simp [DictBigState.hCoeffs, hh, hhdr]
  have hhqc : st'.hqCoeffs = st.hqCoeffs := by simp [DictBigState.hqCoeffs, hhq, hhdr]
  have hwg1' : st'.wg1 = st.wg1 := by simp [DictBigState.wg1, hwg1, hhdr]
  have hwg2' : st'.wg2 = st.wg2 := by simp [DictBigState.wg2, hwg2, hhdr]
  have hog1' : st'.woldg1 = st.woldg1 := by simp [DictBigState.woldg1, hog1, hhdr]
  have hog2' : st'.woldg2 = st.woldg2 := by simp [DictBigState.woldg2, hog2, hhdr]
  have hbh : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
    unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
    rw [(hkeys _).1, (hkeys _).2, hhdr, ha1, ha2, hps, hhc]
  have hbq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
    unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
    rw [(hkeys _).1, (hkeys _).2, hhdr, ha1, ha2, hps, hhqc]
  have hslot : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
    fun g1 g2 cap e => by
      unfold poolEntrySecSlot poolEntryZ
      rw [(hkeys _).1, (hkeys _).2, hhdr, ha1, ha2, hps]
  have hbe : ∀ b, bucketEntries st' b = bucketEntries st b := fun b => by
    unfold bucketEntries; simp only [hhdr, hbh]
  have hsnap : ∀ b, activeSnap st' b = activeSnap st b := fun b => by
    unfold activeSnap; rw [hbe, hmarr]
  have hinst : ∀ b, installedEntries st' b = installedEntries st b := fun b => by
    unfold installedEntries; rw [hbe, hmarr]
  have hinq : ∀ e, inActiveQ st' e ↔ inActiveQ st e := fun e => by
    unfold inActiveQ; simp only [hbh, hbe, hhdr, hmarr, hwBuf]
  have hwbSlot : ∀ g1 g2 cap r, wBufSlot st' g1 g2 cap r = wBufSlot st g1 g2 cap r :=
    fun g1 g2 cap r => by unfold wBufSlot; rw [hwBuf, hslot]
  have hah : ∀ arena ptr cap g1 g2 es,
      ArenaHolds st' arena ptr cap g1 g2 es ↔ ArenaHolds st arena ptr cap g1 g2 es := by
    intro arena ptr cap g1 g2 es
    unfold ArenaHolds; simp only [hhdr, hslot]
  refine ⟨hwf', h.hk, h.hmem_w,
    hhdr ▸ h.hfb, hhdr ▸ h.hK, hhdr ▸ h.hMode, hhdr ▸ h.hPlen,
    hhdr ▸ h.hLogK, hhdr ▸ h.hS, hhdr ▸ h.hBk, hhdr ▸ h.hQ,
    hhdr ▸ h.hArenaMax, hhdr ▸ h.hMaxBkt,
    by rw [hhdr, ha1, ha2, hps, hmus]; exact h.hHash,
    by rw [hhdr, hhc, hps]; exact h.hHCoeffs,
    by rw [hhdr, hhqc, hps]; exact h.hHQCoeffs,
    hpow2 ▸ h.hPow2,
    h.hWorker, hhdr ▸ h.hQHead_le, hhdr ▸ h.hQHead_bound,
    by rw [hqueue, hhdr]; exact h.hQueue_eq,
    hmarr ▸ h.hMeta_inst, hmarr ▸ h.hMeta_cap, hmarr ▸ h.hMeta_cap_le,
    h.hMeta_cap_some, h.hMeta_cap_none, hmarr ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
    hmarr ▸ h.hMeta_pend, hmarr ▸ h.hMeta_inQ,
    fun b hb => by rw [hbe]; exact h.hBucket_acct b hb,
    fun b hb => by rw [hpn, hmarr, hbe]; exact h.hChain b hb,
    fun b hb => by rw [hmarr, hhdr, hps]; exact h.hMeta_g b hb,
    ?_,
    hhdr ▸ h.hArena_eq, h.hArena_le, harena ▸ h.hArena_tail_zero,
    hmarr ▸ h.hSlices_in, hmarr ▸ h.hSlices_disj,
    by rw [hhdr, hmarr]; exact h.hWorkSlice,
    by rw [hhdr, hmarr, harena]; exact h.hAltZero,
    fun b hb => by dsimp only; rw [hmarr, hhdr, harena, hinst, hah]; exact h.hCurTable b hb,
    ?_,
    fun bQ hbQ j hj => by
      dsimp only
      rw [hqtab, hhdr]; intro hnz
      have r := h.hQTab_sound bQ hbQ j hj hnz
      rw [hbq]
      exact ⟨r.1, r.2.1, (hinq _).mpr r.2.2.1, r.2.2.2⟩,
    hqtab ▸ h.hQTab_nodup,
    fun e he => by
      rw [hqtab, hbq]; exact h.hQTab_complete e ((hinq e).mp he)⟩
  · have hph := h.hPhase
    dsimp only at hph ⊢
    rw [hhdr, hmarr, hpn, hwBuf, hwg1', hwg2', hog1', hog2', hps]
    have hwbS_fun : ∀ g1 g2 cap, wBufSlot st' g1 g2 cap = wBufSlot st g1 g2 cap := fun g1 g2 cap =>
      funext (hwbSlot g1 g2 cap)
    cases hp' : iw.phase <;> rw [hp'] at hph <;>
      simpa only [hsnap, hwbS_fun] using hph
  · have hwt := h.hWorkTable
    dsimp only at hwt ⊢
    rw [hhdr, harena, hwBuf, hwg1', hwg2', hog1', hog2']
    exact ⟨hwt.1, fun h3 => (hah _ _ _ _ _ _).mpr (hwt.2.1 h3),
      fun h4 => (hah _ _ _ _ _ _).mpr (hwt.2.2.1 h4),
      fun h5 hs => (hah _ _ _ _ _ _).mpr (hwt.2.2.2 h5 hs)⟩

/-! ### 2. `PoolInv` preservation under `BgStepPost` and `BgSteps` -/

theorem bgStepPost_preserves_hdr_core {st st' : DictBigState} (h : BgStepPost st st')
    (h1 : st.hdr.length = 32) :
    st'.pool = st.pool ∧
    st'.hdr.getD HDR_K 0 = st.hdr.getD HDR_K 0 ∧
    st'.hdr.getD HDR_BWORD 0 = st.hdr.getD HDR_BWORD 0 ∧
    st'.hdr.getD HDR_MODE 0 = st.hdr.getD HDR_MODE 0 ∧
    st'.hdr.getD HDR_POOLLEN 0 = st.hdr.getD HDR_POOLLEN 0 ∧
    st'.hdr.getD HDR_LOGK 0 = st.hdr.getD HDR_LOGK 0 ∧
    st'.hdr.getD HDR_S 0 = st.hdr.getD HDR_S 0 ∧
    st'.hdr.getD HDR_BK 0 = st.hdr.getD HDR_BK 0 ∧
    st'.hdr.getD HDR_Q 0 = st.hdr.getD HDR_Q 0 ∧
    st'.hdr.getD HDR_M 0 = st.hdr.getD HDR_M 0 ∧
    st'.hdr.getD HDR_CASE 0 = st.hdr.getD HDR_CASE 0 ∧
    st'.hdr.getD HDR_ARENAMAX 0 = st.hdr.getD HDR_ARENAMAX 0 ∧
    st'.hdr.getD HDR_MAXBKT 0 = st.hdr.getD HDR_MAXBKT 0 := by
  unfold BgStepPost at h
  dsimp only at h
  split_ifs at h with h0 h1' h2 h3 h4 h5
  · subst h; dsimp only [bgIdlePure]
    split_ifs
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        repeat rw [inv_getD_set_ne (by decide)]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · subst h; dsimp only [bgCopyPure]
    split_ifs
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        repeat rw [inv_getD_set_ne (by decide)]
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [inv_getD_set_ne (by decide)]
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [inv_getD_set_ne (by decide)]
    · dsimp only [bgCopyAllocPure]
      split_ifs
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat rw [inv_getD_set_ne (by decide)]
  · obtain ⟨_, _, rfl⟩ := h
    dsimp only [bgInsertPure]
    split_ifs
    · dsimp only [bgInsertElemPure]
      split_ifs
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
    · dsimp only [bgInstallBucketPure]
      split_ifs
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
  · obtain ⟨_, _, rfl⟩ := h
    dsimp only [bgClearPure]
    split_ifs
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [inv_getD_set_ne (by decide)]
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [inv_getD_set_ne (by decide)]
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [inv_getD_set_ne (by decide)]
  · obtain ⟨_, _, rfl⟩ := h
    dsimp only [bgCommitPure]
    split_ifs
    · dsimp only [bgCommitQDelPure]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [inv_getD_set_ne (by decide)]
    · dsimp only [bgCommitOldClrPure]
      split_ifs
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [inv_getD_set_ne (by decide)]
    · dsimp only [bgCommitFinishPure]
      split_ifs
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          repeat rw [inv_getD_set_ne (by decide)]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [inv_getD_set_ne (by decide)]
  · subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PoolInv.bgStep_preserves {w k : ℕ} {st st' : DictBigState} {ds : DictState}
    (hp : PoolInv w k (.big st) ds) (hwf' : st'.WF k) (hstep : BgStepPost st st') :
    PoolInv w k (.big st') ds := by
  obtain ⟨hpool, hK, _, hMode, hPlen, _, hS, _⟩ :=
    bgStepPost_preserves_hdr_core hstep hp.hwf.2.1
  refine ⟨hp.hk1, hp.hmem_w, ⟨hp.hwf.1, hwf'⟩,
    by dsimp only [DictMemState.hdr]; rw [hK]; exact hp.hK,
    by dsimp only [DictMemState.hdr]; rw [hMode]; exact hp.hMode,
    by dsimp only [DictMemState.hdr]; rw [hPlen]; exact hp.hPlen,
    ⟨hp.hShape.1, by rw [hS]; exact hp.hShape.2⟩,
    fun i j hij hj => by
      dsimp only [DictMemState.hdr, DictMemState.pool] at hj ⊢
      rw [hpool]; rw [hPlen] at hj; exact hp.hNodup i j hij hj,
    fun k1 k2 => by
      have hm := hp.hMap k1 k2
      dsimp only [DictMemState.hdr, DictMemState.pool] at hm ⊢
      rw [hm]
      simp only [hpool, hPlen]
      split_ifs <;> simp_all⟩

theorem PoolInv.bgSteps_preserves {w k : ℕ} {ds : DictState} :
    ∀ {n : ℕ} {st st' : DictBigState},
      PoolInv w k (.big st) ds →
      (∀ s s', BgStepOrStop s s' → s.WF k → s'.WF k) →
      BgSteps n st st' →
      PoolInv w k (.big st') ds
  | 0, _, _, hp, _, rfl => hp
  | n + 1, st, st', hp, hwf_step, ⟨stm, hstep, hrest⟩ => by
    have hwf_m : stm.WF k := hwf_step st stm hstep hp.hwf.2
    have hpm : PoolInv w k (.big stm) ds := by
      unfold BgStepOrStop at hstep
      split_ifs at hstep
      · exact hp.bgStep_preserves hwf_m hstep
      · subst hstep; exact hp
    exact PoolInv.bgSteps_preserves hpm hwf_step hrest

/-! ### 3. Lockstep preservation of `BigFastInv` across all 6 `bgStep` phases -/

/-- Oracle outcome extracted from a `PICK_G` trial `(wg1', wg2')` on `st`. -/
def pickOracleRes (st : DictBigState) (wg1' wg2' : List ℕ) : Bool × ℕ :=
  let ncap := st.hdr.getD HDR_WNEWCAP 0
  let ni := st.hdr.getD HDR_WNEWINST 0
  match firstCollIdx (wBufSlot st wg1' wg2' ncap) ni with
  | none => (true, ni)
  | some c => (false, c)

/-- Phase 0 (`IDLE`): `bgStepIdle` matches `IdealWorker.bgStep` in phase `.idle`. -/
theorem bgStep_idle_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 0)
    (hstep : BgStepPost st st') :
    BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | copy _ _ _ _ | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
    rw [hp] at hph; omega
  | idle =>
    have hst' : st' = { st with hdr := (bgIdlePure st.hdr st.marr st.queue).1,
                                marr := (bgIdlePure st.hdr st.marr st.queue).2 } := by
      unfold BgStepPost at hstep; dsimp only at hstep; simp only [hws, ↓reduceIte] at hstep; exact hstep
    have ⟨hdiff, hqt_le⟩ := h.qTail_le_plen
    have hq_len : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hhdr_len : st.hdr.length = 32 := h.wf.1
    have hmarr_len : st.marr.length = META_STRIDE * dictS k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases hq : iw.queue with
    | nil =>
      have hqh_eq : ¬ st.hdr.getD HDR_QHEAD 0 < st.hdr.getD HDR_QTAIL 0 := by
        have : iw.queue.length = 0 := by simp [hq]
        omega
      have hsame : st' = st := by
        rw [hst']; unfold bgIdlePure; dsimp only; simp only [hqh_eq, ↓reduceIte]
      rw [hsame]; simp [IdealWorker.bgStep, hp, hq]; exact h
    | cons b rest =>
      have hqh_lt : st.hdr.getD HDR_QHEAD 0 < st.hdr.getD HDR_QTAIL 0 := by
        have : iw.queue.length = rest.length + 1 := by simp [hq]
        omega
      have ⟨hq_b, hq_rest⟩ := queue_drop_take_succ_head hqh_lt
        (by have := h.hPlen; omega) (hq ▸ h.hQueue_eq)
      have hb_lt : b < dictS k := h.hWorker.queue_lt b (by simp [hq])
      have hbs_pos : 0 < (iw.buckets b).pending := h.hWorker.queue_pos b (by simp [hq])
      have hwf' : st'.WF k := bgStepPost_wf h.toBgStepSafe hstep
      have hcore := bgStepPost_preserves_hdr_core hstep hhdr_len
      have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
          st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
          st'.poolNext = st.poolNext ∧ st'.queue = st.queue ∧ st'.qtab = st.qtab ∧
          st'.wBuf = st.wBuf ∧ st'.pow2 = st.pow2 ∧ st'.arena = st.arena := by
        rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hps' : st'.ps = st.ps := by
        unfold DictBigState.ps; rw [hst'_rest.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
      have hmus' : st'.mus = st.mus := by
        unfold DictBigState.mus; rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
      have hhc' : st'.hCoeffs = st.hCoeffs := by
        unfold DictBigState.hCoeffs; rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
      have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
        unfold DictBigState.hqCoeffs; rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
      have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
        unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
        rw [hcore.1, hst'_rest.1, hst'_rest.2.1, hps', hhc',
            hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
            hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
      have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
        unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
      have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
        unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
        rw [hcore.1, hst'_rest.1, hst'_rest.2.1, hps', hhqc',
            hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
            hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
      have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
        fun g1 g2 cap e => by
          unfold poolEntrySecSlot poolEntryZ
          rw [hcore.1, hst'_rest.1, hst'_rest.2.1, hps',
              hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
              hcore.2.2.2.2.2.2.2.2.2.2.1]
      -- Extract the updated header & marr values cleanly
      have hhdr' : st'.hdr = (((((((st.hdr.set HDR_QHEAD (st.hdr.getD HDR_QHEAD 0 + 1)).set
          HDR_WBKT b).set HDR_WBATCH (iw.buckets b).pending).set
          HDR_WOLDINST (iw.buckets b).installed).set
          HDR_WNEWINST ((iw.buckets b).installed + (iw.buckets b).pending)).set
          HDR_WPOS 0).set HDR_WLISTCUR (st.marr.getD (META_STRIDE * b + 7) 0)).set
          HDR_WSTATE 1 := by
        rw [hst']; unfold bgIdlePure; dsimp only
        simp only [hqh_lt, ↓reduceIte, hq_b, h.hMeta_pend b hb_lt, h.hMeta_inst b hb_lt]
      have hmarr' : st'.marr = st.marr.set (META_STRIDE * b + 5) 0 := by
        rw [hst']; unfold bgIdlePure; dsimp only; simp only [hqh_lt, ↓reduceIte, hq_b]
      have hfb' : st'.hdr.getD HDR_FALLBACK 0 = 0 := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact h.hfb
      have hqh' : st'.hdr.getD HDR_QHEAD 0 = st.hdr.getD HDR_QHEAD 0 + 1 := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_QHEAD])
      have hqt' : st'.hdr.getD HDR_QTAIL 0 = st.hdr.getD HDR_QTAIL 0 := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
      have har' : st'.hdr.getD HDR_ARENA 0 = st.hdr.getD HDR_ARENA 0 := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
      have hws' : st'.hdr.getD HDR_WSTATE 0 = 1 := by
        rw [hhdr']; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
      have hbkt' : st'.hdr.getD HDR_WBKT 0 = b := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_WBKT])
      have hbs' : st'.hdr.getD HDR_WBATCH 0 = (iw.buckets b).pending := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_WBATCH])
      have hoi' : st'.hdr.getD HDR_WOLDINST 0 = (iw.buckets b).installed := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_WOLDINST])
      have hni' : st'.hdr.getD HDR_WNEWINST 0 = (iw.buckets b).installed + (iw.buckets b).pending := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_WNEWINST])
      have hpos' : st'.hdr.getD HDR_WPOS 0 = 0 := by
        rw [hhdr']; repeat rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_WPOS])
      have hcur' : st'.hdr.getD HDR_WLISTCUR 0 = st.marr.getD (META_STRIDE * b + 7) 0 := by
        rw [hhdr']; rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_WLISTCUR])
      have hmg1_24 : ∀ j, metaG1 st'.marr j (st.hdr.getD HDR_M 0) =
          metaG1 st.marr j (st.hdr.getD HDR_M 0) := fun j => by
        have hM24 := h.hHash.2.2.2.2.2.2.1
        unfold metaG1; rw [hmarr']
        refine drop_take_set_disj ?_
        by_cases hjb : j = b
        · subst hjb; left; unfold META_STRIDE; omega
        · rcases lt_or_gt_of_ne hjb with hlt | hgt
          · right; unfold META_STRIDE; omega
          · left; unfold META_STRIDE; omega
      have hmg2_24 : ∀ j, metaG2 st'.marr j (st.hdr.getD HDR_M 0) =
          metaG2 st.marr j (st.hdr.getD HDR_M 0) := fun j => by
        have hM24 := h.hHash.2.2.2.2.2.2.1
        unfold metaG2; rw [hmarr']
        refine drop_take_set_disj ?_
        by_cases hjb : j = b
        · subst hjb; left; unfold META_STRIDE; omega
        · rcases lt_or_gt_of_ne hjb with hlt | hgt
          · right; unfold META_STRIDE; omega
          · left; unfold META_STRIDE; omega
      have hinQ_iff : ∀ e, inActiveQ st' e ↔ inActiveQ st e := fun e => by
        unfold inActiveQ; dsimp only
        rw [hbh_eq, hbe_eq, hws, hws', hbkt', hbs', hmarr']
        by_cases hbe : poolEntryBucketH st e = b
        · rw [hbe, inv_getD_set_self (by rw [hmarr_len]; unfold META_STRIDE; omega),
              h.hMeta_pend b hb_lt]
          simp
        · have hne_idx : META_STRIDE * b + 5 ≠ META_STRIDE * poolEntryBucketH st e + 5 := by
            unfold META_STRIDE; omega
          rw [inv_getD_set_ne hne_idx]
          simp [Ne.symm hbe]
      have hsnap_b : activeSnap st' b = bucketEntries st b := by
        unfold activeSnap
        rw [hbe_eq, hmarr', inv_getD_set_self (by rw [hmarr_len]; unfold META_STRIDE; omega),
            List.drop_zero]
      have hwk' := h.hWorker.bgStep bw oracle
      have hiw_eq : (iw.bgStep bw oracle).1 =
          { iw with
            buckets := Function.update iw.buckets b { iw.buckets b with pending := 0 }
            queue := rest
            phase := .copy b (iw.buckets b).pending (iw.buckets b).installed
              ((iw.buckets b).installed + (iw.buckets b).pending) } := by
        simp [IdealWorker.bgStep, hp, hq]
      rw [hiw_eq] at hwk' ⊢
      refine ⟨hwf', h.hk, h.hmem_w, hfb', hcore.2.1.trans h.hK,
        hcore.2.2.2.1.trans h.hMode, hcore.2.2.2.2.1.symm ▸ h.hPlen,
        hcore.2.2.2.2.2.1.trans h.hLogK, hcore.2.2.2.2.2.2.1.trans h.hS,
        hcore.2.2.2.2.2.2.2.1.trans h.hBk, hcore.2.2.2.2.2.2.2.2.1.trans h.hQ,
        hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
        by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
           exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
        by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
        hst'_rest.2.2.2.2.2.2.2.2.2.2.1.symm ▸ h.hPow2,
        hwk', by omega, ?_, by rw [hst'_rest.2.2.2.2.2.2.2.1, hqh', hqt']; exact hq_rest,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by rw [har']; exact h.hArena_eq, h.hArena_le, hst'_rest.2.2.2.2.2.2.2.2.2.2.2.symm ▸ h.hArena_tail_zero,
        ?_, ?_, by rw [hws']; omega, ?_, ?_,
        ⟨by rw [hws']; omega, by rw [hws']; omega, by rw [hws']; omega, by rw [hws']; omega⟩,
        fun bQ hbQ j hj hnz => by
          rw [hst'_rest.2.2.2.2.2.2.2.2.1] at hnz
          have r := h.hQTab_sound bQ hbQ j hj hnz
          rw [hst'_rest.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
          exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
        hst'_rest.2.2.2.2.2.2.2.2.1.symm ▸ h.hQTab_nodup,
        fun e he => by
          rw [hst'_rest.2.2.2.2.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete e ((hinQ_iff e).mp he)⟩
      · -- hQHead_bound
        have hqh_b := h.hQHead_bound
        simp only [preCommitBatch, hp, add_zero] at hqh_b
        have hsum_eq : ∑ j ∈ Finset.range (dictS k),
            (Function.update iw.buckets b { iw.buckets b with pending := 0 } j).installed =
            ∑ j ∈ Finset.range (dictS k), (iw.buckets j).installed :=
          Finset.sum_congr rfl fun j _ => by by_cases hjb : j = b <;> simp [Function.update, hjb]
        rw [hqh', hsum_eq]; simp only [preCommitBatch]; omega
      · intro j hj
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self]; exact h.hMeta_inst j hj
        · simp only [Function.update_of_ne hjb]; exact h.hMeta_inst j hj
      · intro j hj
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self]; exact h.hMeta_cap j hj
        · simp only [Function.update_of_ne hjb]; exact h.hMeta_cap j hj
      · intro j hj
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]; exact h.hMeta_cap_le j hj
      · intro j hj e he
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self] at he ⊢; exact h.hMeta_cap_some j hj e he
        · simp only [Function.update_of_ne hjb] at he ⊢; exact h.hMeta_cap_some j hj e he
      · intro j hj he
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self] at he ⊢; exact h.hMeta_cap_none j hj he
        · simp only [Function.update_of_ne hjb] at he ⊢; exact h.hMeta_cap_none j hj he
      · intro j hj
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self]; exact h.hMeta_hasAlt j hj
        · simp only [Function.update_of_ne hjb]; exact h.hMeta_hasAlt j hj
      · intro j hj ha
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self] at ha ⊢; exact h.hMeta_hasAlt_cap j hj ha
        · simp only [Function.update_of_ne hjb] at ha ⊢; exact h.hMeta_hasAlt_cap j hj ha
      · intro j hj
        rw [hmarr']
        by_cases hjb : j = b
        · subst hjb; dsimp only; rw [inv_getD_set_self (by rw [hmarr_len]; unfold META_STRIDE; omega), Function.update_self]
        · dsimp only; rw [inv_getD_set_ne (by unfold META_STRIDE; omega), Function.update_of_ne hjb]
          exact h.hMeta_pend j hj
      · intro j hj
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self]; exact h.hMeta_inQ j hj
        · simp only [Function.update_of_ne hjb]; exact h.hMeta_inQ j hj
      · intro j hj
        rw [hbe_eq]
        have hac := h.hBucket_acct j hj
        simp only [bucketAccounted, hp, add_zero] at hac
        simp only [bucketAccounted]
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self, ↓reduceIte]; omega
        · simp only [Function.update_of_ne hjb, show b ≠ j from Ne.symm hjb, ↓reduceIte, add_zero]
          exact hac
      · intro j hj
        rw [hst'_rest.2.2.2.2.2.2.1, hbe_eq, hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
        exact h.hChain j hj
      · intro j hj hne
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)] at hne
        dsimp only
        rw [hcore.2.2.2.2.2.2.2.2.2.1, hmg1_24 j, hmg2_24 j, hps']
        exact h.hMeta_g j hj hne
      · -- hPhase
        dsimp only
        rw [hws', hbkt', hbs', hoi', hni', hpos', hcur', hsnap_b, hst'_rest.2.2.2.2.2.2.1]
        exact ⟨rfl, hb_lt, rfl, rfl, rfl, rfl, by simp, hbs_pos, Nat.zero_le _, by omega,
          by simp, by simpa using h.hChain b hb_lt⟩
      · -- hSlices_in
        intro j hj
        dsimp only
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega),
            inv_getD_set_ne (by unfold META_STRIDE; omega),
            inv_getD_set_ne (by unfold META_STRIDE; omega)]
        by_cases hjb : j = b
        · subst hjb; simp only [Function.update_self]; exact h.hSlices_in j hj
        · simp only [Function.update_of_ne hjb]; exact h.hSlices_in j hj
      · -- hSlices_disj
        intro b1 hb1 b2 hb2 hne
        dsimp only
        rw [hmarr']
        repeat rw [inv_getD_set_ne (by unfold META_STRIDE; omega)]
        have hd := h.hSlices_disj b1 hb1 b2 hb2 hne
        dsimp only at hd
        have ha1 : (Function.update iw.buckets b { iw.buckets b with pending := 0 } b1).hasAlt =
            (iw.buckets b1).hasAlt := by by_cases h1b : b1 = b <;> simp [Function.update, h1b]
        have ha2 : (Function.update iw.buckets b { iw.buckets b with pending := 0 } b2).hasAlt =
            (iw.buckets b2).hasAlt := by by_cases h2b : b2 = b <;> simp [Function.update, h2b]
        rw [ha1, ha2]; exact hd
      · -- hAltZero
        intro j hj ha _
        have ha0 : (iw.buckets j).hasAlt = true := by
          by_cases hjb : j = b
          · subst hjb; simpa only [Function.update_self] using ha
          · simpa only [Function.update_of_ne hjb] using ha
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega),
            inv_getD_set_ne (by unfold META_STRIDE; omega), hst'_rest.2.2.2.2.2.2.2.2.2.2.2]
        exact h.hAltZero j hj ha0 (by omega)
      · -- hCurTable
        intro j hj
        dsimp only
        rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega),
            inv_getD_set_ne (by unfold META_STRIDE; omega), hcore.2.2.2.2.2.2.2.2.2.1,
            ← hmarr', hmg1_24 j, hmg2_24 j, hst'_rest.2.2.2.2.2.2.2.2.2.2.2]
        intro hne
        have hct := h.hCurTable j hj hne
        have hie : installedEntries st' j = installedEntries st j := by
          unfold installedEntries
          rw [hbe_eq, hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
        rw [hie]
        unfold ArenaHolds at hct ⊢
        simp only [hcore.2.2.2.2.1, hslot_eq]
        exact hct

/-- Phase 1 (`COPY`): `bgStepCopy` matches `IdealWorker.bgStep` in phase `.copy`, or sets
`fallback = 1` when `2 * maxb < ni`, `2 * maxb < nextPow2 ni`, or `dictArenaMax k < used + alloc`. -/
theorem bgStep_copy_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 1)
    (hstep : BgStepPost st st') :
    st'.hdr.getD HDR_FALLBACK 0 ≠ 0 ∨ BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | idle | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
    rw [hp] at hph; omega
  | copy b bs oi rem =>
    rw [hp] at hph
    obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hpos_le, hrem, hwb_take, hchain⟩ := hph
    have hst' : st' = { st with
        hdr := (bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2).1,
        wBuf := (bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2).2 } := by
      unfold BgStepPost at hstep; dsimp only at hstep
      simp only [hws, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hstep; exact hstep
    have hwf' : st'.WF k := bgStepPost_wf h.toBgStepSafe hstep
    have hhdr_len : st.hdr.length = 32 := h.wf.1
    have hwb_len : st.wBuf.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcore := bgStepPost_preserves_hdr_core hstep hhdr_len
    have hst'_base : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
        st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf := by
      rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hps' : st'.ps = st.ps := by
      unfold DictBigState.ps; rw [hst'_base.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hmus' : st'.mus = st.mus := by
      unfold DictBigState.mus; rw [hst'_base.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhc' : st'.hCoeffs = st.hCoeffs := by
      unfold DictBigState.hCoeffs; rw [hst'_base.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
      unfold DictBigState.hqCoeffs; rw [hst'_base.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
    have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhqc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
      fun g1 g2 cap e => by
        unfold poolEntrySecSlot poolEntryZ
        rw [hcore.1, hst'_base.1, hst'_base.2.1, hps',
            hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
            hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
      unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
    have hsnap_eq : ∀ j, activeSnap st' j = activeSnap st j := fun j => by
      unfold activeSnap; rw [hbe_eq]; simp [hst']
    have hinst_eq : ∀ j, installedEntries st' j = installedEntries st j := fun j => by
      unfold installedEntries; rw [hbe_eq]; simp [hst']
    have hsnap_len : (activeSnap st b).length = oi + bs := by
      unfold activeSnap
      have hac := h.hBucket_acct b hb
      simp only [bucketAccounted, hp, ↓reduceIte] at hac
      rw [List.length_drop, h.hMeta_pend b hb]; omega
    have hbe_le : (bucketEntries st b).length ≤ k := by
      have hsum := bucketEntries_sum_length h.hLogK
      have hle := Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
      have := h.hPlen; omega
    have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.poolNext = st.poolNext ∧
        st'.marr = st.marr ∧ st'.queue = st.queue ∧ st'.qtab = st.qtab ∧
        st'.pow2 = st.pow2 ∧ st'.arena = st.arena := by simp [hst']
    by_cases hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0
    · -- Still copying (`rem = r + 1`)
      right
      obtain ⟨r, hr⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
      have hhdr' : st'.hdr = (st.hdr.set HDR_WLISTCUR
          (st.poolNext.getD (st.hdr.getD HDR_WLISTCUR 0 - 1) 0)).set HDR_WPOS
          (st.hdr.getD HDR_WPOS 0 + 1) := by
        rw [hst']; unfold bgCopyPure; dsimp only; simp only [hlt, ↓reduceIte]
      have hwb' : st'.wBuf = st.wBuf.set (st.hdr.getD HDR_WPOS 0) (st.hdr.getD HDR_WLISTCUR 0) := by
        rw [hst']; unfold bgCopyPure; dsimp only; simp only [hlt, ↓reduceIte]
      have hdrop_cons : (activeSnap st b).drop (st.hdr.getD HDR_WPOS 0) =
          (activeSnap st b).getD (st.hdr.getD HDR_WPOS 0) 0 ::
          (activeSnap st b).drop (st.hdr.getD HDR_WPOS 0 + 1) :=
        list_drop_eq_cons_getD (by omega)
      rw [hdrop_cons] at hchain
      obtain ⟨hcur_val, _, hchain_next⟩ := hchain.head_of_cons
      have hpos_wb : st.hdr.getD HDR_WPOS 0 < st.wBuf.length := by
        have : oi + bs ≤ (bucketEntries st b).length := by
          have hac := h.hBucket_acct b hb; simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
        omega
      have hwb_take' : st'.wBuf.take (st.hdr.getD HDR_WPOS 0 + 1) =
          (activeSnap st b).take (st.hdr.getD HDR_WPOS 0 + 1) := by
        rw [hwb', wBuf_take_set_succ hpos_wb, hwb_take, hcur_val,
            list_take_succ_of_lt (by omega)]
      have hhdr_unch : ∀ idx, idx ≠ HDR_WLISTCUR → idx ≠ HDR_WPOS →
          st'.hdr.getD idx 0 = st.hdr.getD idx 0 := fun idx h1 h2 => by
        rw [hhdr', inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
      have hwk' := h.hWorker.bgStep bw oracle
      have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .copy b bs oi r } := by
        simp [IdealWorker.bgStep, hp, hr]
      rw [hiw_eq] at hwk' ⊢
      have hinQ_iff : ∀ e, inActiveQ st' e ↔ inActiveQ st e := fun e => by
        unfold inActiveQ; dsimp only
        rw [hbh_eq, hbe_eq, hst'_rest.2.2.2.1,
            hhdr_unch HDR_WSTATE (by decide) (by decide),
            hhdr_unch HDR_WBKT (by decide) (by decide),
            hhdr_unch HDR_WBATCH (by decide) (by decide), hws]
        simp
      refine ⟨hwf', h.hk, h.hmem_w,
        (hhdr_unch HDR_FALLBACK (by decide) (by decide)).trans h.hfb,
        hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
        hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
        hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
        hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
        by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
           exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
        by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
        hst'_rest.2.2.2.2.2.2.1.symm ▸ h.hPow2,
        hwk',
        by rw [hhdr_unch HDR_QHEAD (by decide) (by decide),
               hhdr_unch HDR_QTAIL (by decide) (by decide)]; exact h.hQHead_le,
        by rw [hhdr_unch HDR_QHEAD (by decide) (by decide)]
           have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
        by rw [hst'_rest.2.2.2.2.1, hhdr_unch HDR_QHEAD (by decide) (by decide),
               hhdr_unch HDR_QTAIL (by decide) (by decide)]; exact h.hQueue_eq,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_inst, hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_pend, hst'_rest.2.2.2.1.symm ▸ h.hMeta_inQ,
        fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
        fun j hj => by rw [hst'_rest.2.2.1, hst'_rest.2.2.2.1, hbe_eq]; exact h.hChain j hj,
        fun j hj => by rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
        ?_,
        by rw [hhdr_unch HDR_ARENA (by decide) (by decide)]; exact h.hArena_eq,
        h.hArena_le, hst'_rest.2.2.2.2.2.2.2.symm ▸ h.hArena_tail_zero,
        hst'_rest.2.2.2.1.symm ▸ h.hSlices_in, hst'_rest.2.2.2.1.symm ▸ h.hSlices_disj,
        by rw [hhdr_unch HDR_WSTATE (by decide) (by decide), hws]; omega,
        fun j hj ha _ => by
          rw [hst'_rest.2.2.2.1, hst'_rest.2.2.2.2.2.2.2]
          exact h.hAltZero j hj ha (by omega),
        fun j hj hne => by
          rw [hst'_rest.2.2.2.1] at hne
          rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hst'_rest.2.2.2.2.2.2.2, hinst_eq]
          have hct := h.hCurTable j hj hne
          unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
        ⟨by rw [hhdr_unch HDR_WSTATE (by decide) (by decide), hws]; omega,
         by rw [hhdr_unch HDR_WSTATE (by decide) (by decide), hws]; omega,
         by rw [hhdr_unch HDR_WSTATE (by decide) (by decide), hws]; omega,
         by rw [hhdr_unch HDR_WSTATE (by decide) (by decide), hws]; omega⟩,
        fun bQ hbQ j hj hnz => by
          rw [hst'_rest.2.2.2.2.2.1] at hnz
          have r := h.hQTab_sound bQ hbQ j hj hnz
          rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
          exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
        hst'_rest.2.2.2.2.2.1.symm ▸ h.hQTab_nodup,
        fun e he => by
          rw [hst'_rest.2.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete e ((hinQ_iff e).mp he)⟩
      · dsimp only
        rw [hhdr_unch HDR_WSTATE (by decide) (by decide),
            hhdr_unch HDR_WBKT (by decide) (by decide),
            hhdr_unch HDR_WBATCH (by decide) (by decide),
            hhdr_unch HDR_WOLDINST (by decide) (by decide),
            hhdr_unch HDR_WNEWINST (by decide) (by decide),
            hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
            inv_getD_set_ne (by decide), inv_getD_set_self (by simp [hhdr_len, HDR_WLISTCUR]),
            hsnap_eq, hst'_rest.2.2.1]
        exact ⟨hws, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, by omega, by omega,
          hwb_take', hchain_next⟩
    · -- Finished copying (`pos = ni`, `rem = 0`): run `bgCopyAllocPure`
      have hrem0 : rem = 0 := by omega
      have hpos_eq : st.hdr.getD HDR_WPOS 0 = oi + bs := by omega
      have hwb_full : st.wBuf.take (oi + bs) = activeSnap st b := by
        rw [← hpos_eq, hwb_take, hpos_eq, ← hsnap_len, List.take_length]
      have hwb_eq : st'.wBuf = st.wBuf := by
        rw [hst']; unfold bgCopyPure; dsimp only; simp only [hlt, ↓reduceIte]
        split_ifs <;> rfl
      by_cases hfb1 : st'.hdr.getD HDR_FALLBACK 0 ≠ 0
      · exact Or.inl hfb1
      · right
        have hfb0 : st'.hdr.getD HDR_FALLBACK 0 = 0 := not_not.mp hfb1
        -- Deduce none of the fallback branches in `bgCopyPure` / `bgCopyAllocPure` fired
        have hhdr_copy : st'.hdr = (bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2).1 := by
          rw [hst']
        unfold bgCopyPure at hhdr_copy; dsimp only at hhdr_copy
        have hlt_ni : ¬ st.hdr.getD HDR_WPOS 0 < oi + bs := by rw [← hni]; exact hlt
        simp only [hni, hlt_ni, ↓reduceIte, h.hMaxBkt] at hhdr_copy
        have hni_2m : oi + bs ≤ 2 * dictMaxBucket k := by
          by_contra hgt
          have hgt' : 2 * dictMaxBucket k < oi + bs := by omega
          simp only [hgt', ↓reduceIte] at hhdr_copy
          rw [hhdr_copy, inv_getD_set_self (by simp [hhdr_len, HDR_FALLBACK])] at hfb0
          omega
        have hni_not : ¬ 2 * dictMaxBucket k < oi + bs := by omega
        simp only [hni_not, ↓reduceIte] at hhdr_copy
        have hncap_eq : st.pow2.getD (oi + bs) 0 = nextPow2 (oi + bs) := h.hPow2 (oi + bs) hni_2m
        rw [hncap_eq] at hhdr_copy
        have hncap_2m : nextPow2 (oi + bs) ≤ 2 * dictMaxBucket k := by
          by_contra hgt
          have hgt' : 2 * dictMaxBucket k < nextPow2 (oi + bs) := by omega
          simp only [hgt', ↓reduceIte] at hhdr_copy
          rw [hhdr_copy, inv_getD_set_self (by simp [hhdr_len, HDR_FALLBACK])] at hfb0
          omega
        have hncap_not : ¬ 2 * dictMaxBucket k < nextPow2 (oi + bs) := by omega
        simp only [hncap_not, ↓reduceIte] at hhdr_copy
        -- Now match `bgCopyAllocPure` with `allocArena (iw.buckets b) (oi + bs)`
        set ncap := nextPow2 (oi + bs)
        set newExp := if oi + bs ≤ 1 then 0 else Nat.log 2 (oi + bs - 1) + 1
        have h2newExp : 2 ^ newExp = ncap := by
          unfold ncap nextPow2 newExp; split_ifs <;> rfl
        have hncap1 : 1 ≤ ncap := nextPow2_pos (oi + bs)
        have hnsz_eq : 4 * ncap * ncap = 4 * ncap ^ 2 := by ring
        have hwk' := h.hWorker.bgStep bw oracle
        have hiw_eq : (iw.bgStep bw oracle).1 =
            { iw with
              arenaUsed := iw.arenaUsed + (allocArena (iw.buckets b) (oi + bs)).1
              phase := .pickG b bs oi (oi + bs) 0 } := by
          simp [IdealWorker.bgStep, hp, hrem0]
        rw [hiw_eq] at hwk' ⊢
        -- Extract `(alloc, nptr, issw)` cleanly from `bgCopyAllocPure`
        set ocap := st.marr.getD (META_STRIDE * b + 1) 0
        set halt := st.marr.getD (META_STRIDE * b + 3) 0
        set aptr := st.marr.getD (META_STRIDE * b + 4) 0
        -- Key: `ocap ≤ ncap` ALWAYS because `ocap = nextPow2 oi` (when `capExp = some oe`) and `oi ≤ oi + bs`!
        have hocap_le_ncap : ocap ≤ ncap := by
          have hmc := h.hMeta_cap b hb
          cases hce : (iw.buckets b).capExp with
          | none =>
            have h0 : ocap = 0 := by change st.marr.getD (META_STRIDE * b + 1) 0 = 0; rw [hmc, hce]
            rw [h0]; exact Nat.zero_le _
          | some oe =>
            have ⟨hoe, hoi1⟩ := h.hMeta_cap_some b hb oe hce
            have hoc_eq : ocap = nextPow2 oi := by
              have h2e : ocap = 2 ^ oe := by change st.marr.getD (META_STRIDE * b + 1) 0 = 2 ^ oe; rw [hmc, hce]
              rw [h2e, hoe, ← hoi_eq]
            rw [hoc_eq]
            -- `nextPow2` is monotone
            unfold ncap nextPow2
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact Nat.one_le_two_pow
            · omega
            · exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
        -- Analyze `bgCopyAllocPure` cases:
        -- Case A: `ocap = 0 ∨ ocap < ncap` (fresh alloc, `issw = 0`, `alloc = 4 * ncap^2`, `nptr = iw.arenaUsed`)
        -- Case B: `ocap ≠ 0 ∧ ocap = ncap ∧ halt ≠ 0` (swap to altPtr, `issw = 1`, `alloc = 0`, `nptr = aptr`)
        -- Case C: `ocap ≠ 0 ∧ ocap = ncap ∧ halt = 0` (fresh alloc for alt, `issw = 1`, `alloc = 4 * ncap^2`, `nptr = iw.arenaUsed`)
        have halloc_props :
            st'.hdr.getD HDR_WSTATE 0 = 2 ∧
            st'.hdr.getD HDR_ARENA 0 = iw.arenaUsed + (allocArena (iw.buckets b) (oi + bs)).1 ∧
            iw.arenaUsed + (allocArena (iw.buckets b) (oi + bs)).1 ≤ dictArenaMax k ∧
            st'.hdr.getD HDR_WNEWCAP 0 = ncap ∧
            (st'.hdr.getD HDR_WISSWAP 0 = 0 ∨ st'.hdr.getD HDR_WISSWAP 0 = 1) ∧
            (st'.hdr.getD HDR_WISSWAP 0 = 0 ↔
              (iw.buckets b).capExp = none ∨ ∃ oe, (iw.buckets b).capExp = some oe ∧ 2 ^ oe < ncap) ∧
            (st'.hdr.getD HDR_WISSWAP 0 = 1 → (iw.buckets b).capExp ≠ none ∧ ncap = ocap) ∧
            (st'.hdr.getD HDR_WNEWPTR 0 + 4 * ncap ^ 2 ≤ iw.arenaUsed + (allocArena (iw.buckets b) (oi + bs)).1) ∧
            (∀ j < 4 * ncap ^ 2, st.arena.getD (st'.hdr.getD HDR_WNEWPTR 0 + j) 0 = 0) ∧
            (∀ j < dictS k,
              let cap := st.marr.getD (META_STRIDE * j + 1) 0
              let cptr := st.marr.getD (META_STRIDE * j + 2) 0
              let aptr_j := st.marr.getD (META_STRIDE * j + 4) 0
              (cap ≠ 0 → SliceDisj (st'.hdr.getD HDR_WNEWPTR 0) (4 * ncap ^ 2) cptr (4 * cap ^ 2)) ∧
              ((iw.buckets j).hasAlt = true →
                SliceDisj (st'.hdr.getD HDR_WNEWPTR 0) (4 * ncap ^ 2) aptr_j (4 * cap ^ 2) ∨
                (j = b ∧ st'.hdr.getD HDR_WISSWAP 0 = 1 ∧
                  st'.hdr.getD HDR_WNEWPTR 0 = aptr_j ∧ ncap = cap))) ∧
            (∀ idx, idx ≠ HDR_ARENA → idx ≠ HDR_WNEWCAP → idx ≠ HDR_WNEWPTR →
              idx ≠ HDR_WNEWSIZE → idx ≠ HDR_WISSWAP → idx ≠ HDR_WSTATE →
              st'.hdr.getD idx 0 = st.hdr.getD idx 0) := by
          unfold bgCopyAllocPure at hhdr_copy; dsimp only at hhdr_copy
          rw [hbkt, h.hArena_eq, h.hArenaMax] at hhdr_copy
          have hmc := h.hMeta_cap b hb
          have hmha := h.hMeta_hasAlt b hb
          by_cases hgrow : ocap = 0 ∨ ocap < ncap
          · have hgrow' : st.marr.getD (META_STRIDE * b + 1) 0 = 0 ∨
                st.marr.getD (META_STRIDE * b + 1) 0 < ncap := hgrow
            simp only [hgrow', ↓reduceIte] at hhdr_copy
            have hle_am : iw.arenaUsed + 4 * ncap * ncap ≤ dictArenaMax k := by
              by_contra hgt
              have hgt' : dictArenaMax k < iw.arenaUsed + 4 * ncap * ncap := by omega
              simp only [hgt', ↓reduceIte] at hhdr_copy
              rw [hhdr_copy, inv_getD_set_self (by simp [hhdr_len, HDR_FALLBACK])] at hfb0; omega
            have hnot_ov : ¬ dictArenaMax k < iw.arenaUsed + 4 * ncap * ncap := by omega
            simp only [hnot_ov, ↓reduceIte] at hhdr_copy
            have hal_eq : (allocArena (iw.buckets b) (oi + bs)).1 = 4 * ncap ^ 2 := by
              unfold allocArena; dsimp only
              change (match (iw.buckets b).capExp with
                | none => (4 * (2 ^ newExp) ^ 2, some newExp, false)
                | some oldExp => if oldExp < newExp then (4 * (2 ^ newExp) ^ 2, some newExp, false)
                    else if (iw.buckets b).hasAlt then (0, some oldExp, true)
                    else (4 * (2 ^ newExp) ^ 2, some oldExp, true)).1 = 4 * ncap ^ 2
              rw [h2newExp]
              cases hce : (iw.buckets b).capExp with
              | none => rfl
              | some oe =>
                have hoe_lt : oe < newExp := by
                  have h2oe : 2 ^ oe < 2 ^ newExp := by
                    rw [h2newExp]
                    rcases hgrow with h0 | hlt'
                    · dsimp only [ocap] at h0; rw [hmc, hce] at h0; exact absurd h0 (Nat.two_pow_pos oe).ne'
                    · dsimp only [ocap] at hlt'; rwa [hmc, hce] at hlt'
                  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2oe
                simp [hoe_lt]
            have hcond_grow : (iw.buckets b).capExp = none ∨
                ∃ oe, (iw.buckets b).capExp = some oe ∧ 2 ^ oe < ncap := by
              cases hce : (iw.buckets b).capExp with
              | none => exact Or.inl rfl
              | some oe =>
                right; refine ⟨oe, rfl, ?_⟩
                rcases hgrow with h0 | hlt'
                · dsimp only [ocap] at h0; rw [hmc, hce] at h0; exact absurd h0 (Nat.two_pow_pos oe).ne'
                · dsimp only [ocap] at hlt'; rwa [hmc, hce] at hlt'
            have hws2 : st'.hdr.getD HDR_WSTATE 0 = 2 := by
              rw [hhdr_copy]; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
            have hissw0 : st'.hdr.getD HDR_WISSWAP 0 = 0 := by
              rw [hhdr_copy, inv_getD_set_ne (by decide)]
              exact inv_getD_set_self (by simp [hhdr_len, HDR_WISSWAP])
            have hnptr0 : st'.hdr.getD HDR_WNEWPTR 0 = iw.arenaUsed := by
              rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
              exact inv_getD_set_self (by simp [hhdr_len, HDR_WNEWPTR])
            have hncap0 : st'.hdr.getD HDR_WNEWCAP 0 = ncap := by
              rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
              exact inv_getD_set_self (by simp [hhdr_len, HDR_WNEWCAP])
            have har0 : st'.hdr.getD HDR_ARENA 0 = iw.arenaUsed + 4 * ncap * ncap := by
              rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
              exact inv_getD_set_self (by simp [hhdr_len, HDR_ARENA])
            refine ⟨hws2, by rw [har0, hal_eq, hnsz_eq], by rw [hal_eq, ← hnsz_eq]; exact hle_am,
              hncap0, Or.inl hissw0, ⟨fun _ => hcond_grow, fun _ => hissw0⟩,
              fun h1 => by omega,
              by rw [hnptr0, hal_eq],
              fun j _ => by rw [hnptr0]; exact h.hArena_tail_zero _ (by omega),
              fun j hj => by
                rw [hnptr0]
                exact ⟨fun hc => Or.inr ((h.hSlices_in j hj).1 hc),
                  fun ha => Or.inl (Or.inr ((h.hSlices_in j hj).2 ha).1)⟩,
              fun idx h1 h2 h3 h4 h5 h6 => by
                rw [hhdr_copy]
                rw [inv_getD_set_ne (Ne.symm h6), inv_getD_set_ne (Ne.symm h5),
                    inv_getD_set_ne (Ne.symm h4), inv_getD_set_ne (Ne.symm h3),
                    inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]⟩
          · -- `ocap ≠ 0 ∧ ocap = ncap`
            have hocap_eq : ocap = ncap := by omega
            have hocap_ne : ocap ≠ 0 := by omega
            obtain ⟨oe, hoe⟩ : ∃ oe, (iw.buckets b).capExp = some oe := by
              cases hce : (iw.buckets b).capExp with
              | none =>
                have h0 : ocap = 0 := by change st.marr.getD (META_STRIDE * b + 1) 0 = 0; rw [hmc, hce]
                exact absurd h0 hocap_ne
              | some oe => exact ⟨oe, rfl⟩
            have h2oe : 2 ^ oe = ncap := by
              have h2e : ocap = 2 ^ oe := by change st.marr.getD (META_STRIDE * b + 1) 0 = 2 ^ oe; rw [hmc, hoe]
              omega
            have hoe_eq : oe = newExp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (h2oe.trans h2newExp.symm)
            have hgrow' : ¬ (st.marr.getD (META_STRIDE * b + 1) 0 = 0 ∨
                st.marr.getD (META_STRIDE * b + 1) 0 < ncap) := hgrow
            simp only [hgrow', ↓reduceIte] at hhdr_copy
            by_cases hha : (iw.buckets b).hasAlt = true
            · -- Reuse `altPtr`, `alloc = 0`
              have hhalt_ne : st.marr.getD (META_STRIDE * b + 3) 0 ≠ 0 := by rw [hmha, hha]; simp
              simp only [eq_true hhalt_ne, ↓reduceIte] at hhdr_copy
              have hal_eq : (allocArena (iw.buckets b) (oi + bs)).1 = 0 := by
                unfold allocArena; dsimp only
                change (match (iw.buckets b).capExp with
                  | none => (4 * (2 ^ newExp) ^ 2, some newExp, false)
                  | some oldExp => if oldExp < newExp then (4 * (2 ^ newExp) ^ 2, some newExp, false)
                      else if (iw.buckets b).hasAlt then (0, some oldExp, true)
                      else (4 * (2 ^ newExp) ^ 2, some oldExp, true)).1 = 0
                simp [hoe, hoe_eq, hha]
              have hws2 : st'.hdr.getD HDR_WSTATE 0 = 2 := by
                rw [hhdr_copy]; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
              have hissw1 : st'.hdr.getD HDR_WISSWAP 0 = 1 := by
                rw [hhdr_copy, inv_getD_set_ne (by decide)]
                exact inv_getD_set_self (by simp [hhdr_len, HDR_WISSWAP])
              have hnptr0 : st'.hdr.getD HDR_WNEWPTR 0 = aptr := by
                rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
                exact inv_getD_set_self (by simp [hhdr_len, HDR_WNEWPTR])
              have hncap0 : st'.hdr.getD HDR_WNEWCAP 0 = ncap := by
                rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
                rw [inv_getD_set_self (by simp [hhdr_len, HDR_WNEWCAP])]; exact hocap_eq
              have har0 : st'.hdr.getD HDR_ARENA 0 = iw.arenaUsed := by
                rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
                exact h.hArena_eq
              have hal_in := (h.hSlices_in b hb).2 hha
              refine ⟨hws2, by rw [har0, hal_eq, add_zero], by rw [hal_eq, add_zero]; exact h.hArena_le,
                hncap0, Or.inr hissw1,
                ⟨fun h0 => by omega, fun hbad => by
                  rcases hbad with hnone | ⟨oe', hoe', hlt'⟩
                  · rw [hoe] at hnone; cases hnone
                  · rw [hoe, Option.some.injEq] at hoe'; subst hoe'; omega⟩,
                fun _ => ⟨by simp [hoe], hocap_eq.symm⟩,
                by rw [hnptr0, hal_eq, add_zero, ← hocap_eq]; exact hal_in.1,
                fun j hj => by
                  rw [hnptr0]; rw [← hocap_eq] at hj
                  exact h.hAltZero b hb hha (by omega) j hj,
                fun j hj => by
                  rw [hnptr0, hissw1]
                  by_cases hjb : j = b
                  · subst hjb
                    exact ⟨fun _ => by rw [← hocap_eq]; exact hal_in.2.symm,
                      fun _ => Or.inr ⟨rfl, rfl, rfl, hocap_eq.symm⟩⟩
                  · have hd := h.hSlices_disj j hj b hb hjb
                    dsimp only at hd
                    exact ⟨fun hc => by rw [← hocap_eq]; exact (hd.2.1 hc hha).symm,
                      fun ha => Or.inl (by rw [← hocap_eq]; exact (hd.2.2 ha hha).symm)⟩,
                fun idx h1 h2 h3 h4 h5 h6 => by
                  rw [hhdr_copy]
                  rw [inv_getD_set_ne (Ne.symm h6), inv_getD_set_ne (Ne.symm h5),
                      inv_getD_set_ne (Ne.symm h4), inv_getD_set_ne (Ne.symm h3),
                      inv_getD_set_ne (Ne.symm h2)]⟩
            · -- `hasAlt = false`: fresh bump-alloc for swap
              have hha_f : (iw.buckets b).hasAlt = false := Bool.eq_false_iff.mpr hha
              have hhalt_0 : ¬ st.marr.getD (META_STRIDE * b + 3) 0 ≠ 0 := by rw [hmha, hha_f]; simp
              simp only [hhalt_0, ↓reduceIte] at hhdr_copy
              have hle_am : iw.arenaUsed + 4 * ncap * ncap ≤ dictArenaMax k := by
                by_contra hgt
                have hgt' : dictArenaMax k < iw.arenaUsed + 4 * st.marr.getD (META_STRIDE * b + 1) 0 * st.marr.getD (META_STRIDE * b + 1) 0 := by
                  have : st.marr.getD (META_STRIDE * b + 1) 0 = ncap := hocap_eq
                  rw [this]; omega
                simp only [hgt', ↓reduceIte] at hhdr_copy
                rw [hhdr_copy, inv_getD_set_self (by simp [hhdr_len, HDR_FALLBACK])] at hfb0; omega
              have hnot_ov : ¬ dictArenaMax k < iw.arenaUsed + 4 * st.marr.getD (META_STRIDE * b + 1) 0 * st.marr.getD (META_STRIDE * b + 1) 0 := by
                have : st.marr.getD (META_STRIDE * b + 1) 0 = ncap := hocap_eq
                rw [this]; omega
              simp only [hnot_ov, ↓reduceIte] at hhdr_copy
              have hal_eq : (allocArena (iw.buckets b) (oi + bs)).1 = 4 * ncap ^ 2 := by
                unfold allocArena; dsimp only
                change (match (iw.buckets b).capExp with
                  | none => (4 * (2 ^ newExp) ^ 2, some newExp, false)
                  | some oldExp => if oldExp < newExp then (4 * (2 ^ newExp) ^ 2, some newExp, false)
                      else if (iw.buckets b).hasAlt then (0, some oldExp, true)
                      else (4 * (2 ^ newExp) ^ 2, some oldExp, true)).1 = 4 * ncap ^ 2
                simp [hoe, hoe_eq, hha_f, h2newExp]
              have hws2 : st'.hdr.getD HDR_WSTATE 0 = 2 := by
                rw [hhdr_copy]; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
              have hissw1 : st'.hdr.getD HDR_WISSWAP 0 = 1 := by
                rw [hhdr_copy, inv_getD_set_ne (by decide)]
                exact inv_getD_set_self (by simp [hhdr_len, HDR_WISSWAP])
              have hnptr0 : st'.hdr.getD HDR_WNEWPTR 0 = iw.arenaUsed := by
                rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
                exact inv_getD_set_self (by simp [hhdr_len, HDR_WNEWPTR])
              have hncap0 : st'.hdr.getD HDR_WNEWCAP 0 = ncap := by
                rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
                rw [inv_getD_set_self (by simp [hhdr_len, HDR_WNEWCAP])]; exact hocap_eq
              have har0 : st'.hdr.getD HDR_ARENA 0 = iw.arenaUsed + 4 * ncap * ncap := by
                rw [hhdr_copy]; repeat rw [inv_getD_set_ne (by decide)]
                rw [inv_getD_set_self (by simp [hhdr_len, HDR_ARENA])]
                change iw.arenaUsed + 4 * ocap * ocap = iw.arenaUsed + 4 * ncap * ncap
                rw [hocap_eq]
              refine ⟨hws2, by rw [har0, hal_eq, hnsz_eq], by rw [hal_eq, ← hnsz_eq]; exact hle_am,
                hncap0, Or.inr hissw1, ⟨fun h0 => by omega, fun hbad => by
                  rcases hbad with hnone | ⟨oe', hoe', hlt'⟩
                  · rw [hoe] at hnone; cases hnone
                  · rw [hoe, Option.some.injEq] at hoe'; subst hoe'; omega⟩,
                fun _ => ⟨by simp [hoe], hocap_eq.symm⟩,
                by rw [hnptr0, hal_eq],
                fun j _ => by rw [hnptr0]; exact h.hArena_tail_zero _ (by omega),
                fun j hj => by
                  rw [hnptr0]
                  exact ⟨fun hc => Or.inr ((h.hSlices_in j hj).1 hc),
                    fun ha => Or.inl (Or.inr ((h.hSlices_in j hj).2 ha).1)⟩,
                fun idx h1 h2 h3 h4 h5 h6 => by
                  rw [hhdr_copy]
                  rw [inv_getD_set_ne (Ne.symm h6), inv_getD_set_ne (Ne.symm h5),
                      inv_getD_set_ne (Ne.symm h4), inv_getD_set_ne (Ne.symm h3),
                      inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]⟩
        obtain ⟨hws2, har_eq', har_le', hncap_eq', hissw01, hissw0_iff, hissw1_imp,
          hws_in, hws_zero, hws_disj, hhdr_unch⟩ := halloc_props
        have hinQ_iff : ∀ e, inActiveQ st' e ↔ inActiveQ st e := fun e => by
          unfold inActiveQ; dsimp only
          rw [hbh_eq, hbe_eq, hst'_rest.2.2.2.1, hws, hws2,
              hhdr_unch HDR_WBKT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp
        refine ⟨hwf', h.hk, h.hmem_w, hfb0, hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
          hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
          hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
          hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
          hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
          by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
             exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
          by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
          hst'_rest.2.2.2.2.2.2.1.symm ▸ h.hPow2,
          hwk',
          by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                 hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
             exact h.hQHead_le,
          by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
             have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
          by rw [hst'_rest.2.2.2.2.1,
                 hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                 hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
             exact h.hQueue_eq,
          hst'_rest.2.2.2.1.symm ▸ h.hMeta_inst, hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap,
          hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
          hst'_rest.2.2.2.1.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
          hst'_rest.2.2.2.1.symm ▸ h.hMeta_pend, hst'_rest.2.2.2.1.symm ▸ h.hMeta_inQ,
          fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
          fun j hj => by rw [hst'_rest.2.2.1, hst'_rest.2.2.2.1, hbe_eq]; exact h.hChain j hj,
          fun j hj => by rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
          ?_, har_eq', har_le',
          fun idx hidx => by
            rw [hst'_rest.2.2.2.2.2.2.2]
            exact h.hArena_tail_zero idx (Nat.le_trans (Nat.le_add_right _ _) hidx),
          fun j hj => by
            rw [hst'_rest.2.2.2.1]; have r := h.hSlices_in j hj
            exact ⟨fun hc => Nat.le_trans (r.1 hc) (Nat.le_add_right _ _),
              fun ha => ⟨Nat.le_trans (r.2 ha).1 (Nat.le_add_right _ _), (r.2 ha).2⟩⟩,
          hst'_rest.2.2.2.1.symm ▸ h.hSlices_disj,
          fun _ => by
            dsimp only
            rw [hncap_eq', hst'_rest.2.2.2.1,
                hhdr_unch HDR_WBKT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hbkt]
            exact ⟨hws_in, hws_disj⟩,
          fun j hj ha _ => by
            rw [hst'_rest.2.2.2.1, hst'_rest.2.2.2.2.2.2.2]
            exact h.hAltZero j hj ha (by omega),
          fun j hj hne => by
            rw [hst'_rest.2.2.2.1] at hne
            rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hst'_rest.2.2.2.2.2.2.2, hinst_eq]
            have hct := h.hCurTable j hj hne
            unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
          ⟨fun _ => by rw [hncap_eq', hst'_rest.2.2.2.2.2.2.2]; exact hws_zero,
           by rw [hws2]; omega, by rw [hws2]; omega, by rw [hws2]; omega⟩,
          fun bQ hbQ j hj hnz => by
            rw [hst'_rest.2.2.2.2.2.1] at hnz
            have r := h.hQTab_sound bQ hbQ j hj hnz
            rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
            exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
          hst'_rest.2.2.2.2.2.1.symm ▸ h.hQTab_nodup,
          fun e he => by
            rw [hst'_rest.2.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete e ((hinQ_iff e).mp he)⟩
        · dsimp only
          rw [hws2, hncap_eq', hwb_eq, hsnap_eq, hst'_rest.2.2.2.1,
              hhdr_unch HDR_WBKT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hhdr_unch HDR_WOLDINST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact ⟨rfl, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, rfl, hwb_full,
            hncap1, hncap_2m, rfl, hissw01, hissw0_iff, hissw1_imp⟩

/-- Phase 2 (`PICK_G`): `bgStepPick` matches `IdealWorker.bgStep` in phase `.pickG` using the
oracle outcome `pickOracleRes st wg1' wg2'` of the drawn `(wg1', wg2')`. -/
theorem bgStep_pick_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 2)
    (hstep : BgStepPost st st') :
    ∃ wg1' wg2',
      wg1'.length = st.hdr.getD HDR_M 0 ∧ wg2'.length = st.hdr.getD HDR_M 0 ∧
      st'.wg1 = wg1' ∧ st'.wg2 = wg2' ∧
      BigFastInv w k st' (iw.bgStep bw (fun _ => pickOracleRes st wg1' wg2')).1 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
    rw [hp] at hph; omega
  | pickG b bs oi ni td =>
    rw [hp] at hph
    obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
      hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp⟩ := hph
    have hstep' := hstep
    unfold BgStepPost at hstep'; dsimp only at hstep'
    simp only [hws, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hstep'
    obtain ⟨wg1', wg2', scr', hwg1_len, hwg2_len, hscr_len, hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, hst'⟩ :=
      hstep'
    have hwf' : st'.WF k := bgStepPost_wf h.toBgStepSafe hstep
    have hhdr_len : st.hdr.length = 32 := h.wf.1
    have hcore := bgStepPost_preserves_hdr_core hstep hhdr_len
    have hM24 : st.hdr.getD HDR_M 0 ≤ 24 := h.hHash.2.2.2.2.2.2.1
    have hwg1_eq : st'.wg1 = wg1' := by
      unfold DictBigState.wg1
      rw [hcore.2.2.2.2.2.2.2.2.2.1, hst']; simp only
      rw [List.take_left' hwg1_len]
    have hwg2_eq : st'.wg2 = wg2' := by
      unfold DictBigState.wg2
      rw [hcore.2.2.2.2.2.2.2.2.2.1, hst']; simp only
      rw [List.take_left' hwg2_len]
    refine ⟨wg1', wg2', hwg1_len, hwg2_len, hwg1_eq, hwg2_eq, ?_⟩
    have hhdr_unch : ∀ idx, idx ≠ HDR_WPOS → idx ≠ HDR_WCOLL → idx ≠ HDR_WSTATE →
        st'.hdr.getD idx 0 = st.hdr.getD idx 0 := fun idx h1 h2 h3 => by
      rw [hst']; simp only
      rw [inv_getD_set_ne (Ne.symm h3), inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
    have hws3 : st'.hdr.getD HDR_WSTATE 0 = 3 := by
      rw [hst']; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
    have hpos0 : st'.hdr.getD HDR_WPOS 0 = 0 := by
      rw [hst']; simp only; rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
      exact inv_getD_set_self (by simp [hhdr_len, HDR_WPOS])
    have hst'_base : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
        st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf := by
      rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hps' : st'.ps = st.ps := by
      unfold DictBigState.ps; rw [hst'_base.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hmus' : st'.mus = st.mus := by
      unfold DictBigState.mus; rw [hst'_base.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhc' : st'.hCoeffs = st.hCoeffs := by
      unfold DictBigState.hCoeffs; rw [hst'_base.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
      unfold DictBigState.hqCoeffs; rw [hst'_base.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
    have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhqc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
      fun g1 g2 cap e => by
        unfold poolEntrySecSlot poolEntryZ
        rw [hcore.1, hst'_base.1, hst'_base.2.1, hps',
            hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
            hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
      unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
    have hsnap_eq : ∀ j, activeSnap st' j = activeSnap st j := fun j => by
      unfold activeSnap; rw [hbe_eq]; simp [hst']
    have hinst_eq : ∀ j, installedEntries st' j = installedEntries st j := fun j => by
      unfold installedEntries; rw [hbe_eq]; simp [hst']
    have hwbSlot_eq : ∀ g1 g2 cap r, wBufSlot st' g1 g2 cap r = wBufSlot st g1 g2 cap r :=
      fun g1 g2 cap r => by unfold wBufSlot; rw [hslot_eq]; simp [hst']
    have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.poolNext = st.poolNext ∧
        st'.marr = st.marr ∧ st'.queue = st.queue ∧ st'.qtab = st.qtab ∧
        st'.wBuf = st.wBuf ∧ st'.pow2 = st.pow2 ∧ st'.arena = st.arena := by simp [hst']
    have hinQ_iff : ∀ e, inActiveQ st' e ↔ inActiveQ st e := fun e => by
      unfold inActiveQ; dsimp only
      rw [hbh_eq, hbe_eq, hst'_rest.2.2.2.1, hws, hws3,
          hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
          hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide)]
      simp
    have hwk' := h.hWorker.bgStep bw (fun _ => pickOracleRes st wg1' wg2')
    set res := pickOracleRes st wg1' wg2'
    have hiw_eq : (iw.bgStep bw (fun _ => res)).1 =
        { iw with
          phase := .insertG b bs oi ni (td + 1) (if res.1 then ni else min res.2 ni) (!res.1)
          trialWork := iw.trialWork + bw b
          trialsCount := iw.trialsCount + 1 } := by
      simp [IdealWorker.bgStep, hp]
    rw [hiw_eq] at hwk' ⊢
    refine ⟨hwf', h.hk, h.hmem_w,
      (hhdr_unch HDR_FALLBACK (by decide) (by decide) (by decide)).trans h.hfb,
      hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
      hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
      hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
      hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
      hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
      by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
         exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
           hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
           hcore.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
      by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
      hst'_rest.2.2.2.2.2.2.2.1.symm ▸ h.hPow2,
      hwk',
      by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide),
             hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide)]; exact h.hQHead_le,
      by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide)]
         have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
      by rw [hst'_rest.2.2.2.2.1, hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide),
             hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide)]; exact h.hQueue_eq,
      hst'_rest.2.2.2.1.symm ▸ h.hMeta_inst, hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap,
      hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
      hst'_rest.2.2.2.1.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
      hst'_rest.2.2.2.1.symm ▸ h.hMeta_pend, hst'_rest.2.2.2.1.symm ▸ h.hMeta_inQ,
      fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
      fun j hj => by rw [hst'_rest.2.2.1, hst'_rest.2.2.2.1, hbe_eq]; exact h.hChain j hj,
      fun j hj => by rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
      ?_,
      by rw [hhdr_unch HDR_ARENA (by decide) (by decide) (by decide)]; exact h.hArena_eq,
      h.hArena_le, hst'_rest.2.2.2.2.2.2.2.2.symm ▸ h.hArena_tail_zero,
      hst'_rest.2.2.2.1.symm ▸ h.hSlices_in, hst'_rest.2.2.2.1.symm ▸ h.hSlices_disj,
      fun _ => by
        dsimp only
        rw [hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
            hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
            hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
            hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide), hst'_rest.2.2.2.1]
        exact h.hWorkSlice (Or.inl hws),
      fun j hj ha hnot => by
        rw [hst'_rest.2.2.2.1, hst'_rest.2.2.2.2.2.2.2.2]
        exact h.hAltZero j hj ha (by omega),
      fun j hj hne => by
        rw [hst'_rest.2.2.2.1] at hne
        rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hst'_rest.2.2.2.2.2.2.2.2, hinst_eq]
        have hct := h.hCurTable j hj hne
        unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
      ⟨by rw [hws3]; omega,
       fun _ => by
         rw [hpos0, List.take_zero, hst'_rest.2.2.2.2.2.2.2.2,
             hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
             hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide), arenaHolds_nil_iff]
         exact h.hWorkTable.1 hws,
       by rw [hws3]; omega, by rw [hws3]; omega⟩,
      fun bQ hbQ j hj hnz => by
        rw [hst'_rest.2.2.2.2.2.1] at hnz
        have r := h.hQTab_sound bQ hbQ j hj hnz
        rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
        exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
      hst'_rest.2.2.2.2.2.1.symm ▸ h.hQTab_nodup,
      fun e he => by
        rw [hst'_rest.2.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete e ((hinQ_iff e).mp he)⟩
    · dsimp only
      rw [hws3, hpos0, hwg1_eq, hwg2_eq, hps', hst'_rest.2.2.2.1, hst'_rest.2.2.2.2.2.2.1,
          hsnap_eq,
          hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
          hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide),
          hhdr_unch HDR_WOLDINST (by decide) (by decide) (by decide),
          hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide),
          hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
          hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide)]
      rw [h.hBk] at hwg1_lim hwg2_lim hwg1_P hwg2_P
      have hfc_eq : firstCollIdx (wBufSlot st' wg1' wg2' (st.hdr.getD HDR_WNEWCAP 0)) ni =
          firstCollIdx (wBufSlot st wg1' wg2' (st.hdr.getD HDR_WNEWCAP 0)) ni := by
        congr 1; funext r; exact hwbSlot_eq _ _ _ r
      refine ⟨rfl, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
        hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
        hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, ?_, ?_⟩
      · intro hnotf
        rw [hfc_eq]
        cases hfc : firstCollIdx (wBufSlot st wg1' wg2' (st.hdr.getD HDR_WNEWCAP 0)) ni with
        | none =>
          have hres1 : res = (true, ni) := by dsimp only [res, pickOracleRes]; rw [hni, hfc]
          exact ⟨rfl, Nat.zero_le _, by simp [hres1]⟩
        | some c =>
          have hres1 : res = (false, c) := by dsimp only [res, pickOracleRes]; rw [hni, hfc]
          simp [hres1] at hnotf
      · intro hf
        rw [hfc_eq]
        cases hfc : firstCollIdx (wBufSlot st wg1' wg2' (st.hdr.getD HDR_WNEWCAP 0)) ni with
        | none =>
          have hres1 : res = (true, ni) := by dsimp only [res, pickOracleRes]; rw [hni, hfc]
          simp [hres1] at hf
        | some c =>
          have hres1 : res = (false, c) := by dsimp only [res, pickOracleRes]; rw [hni, hfc]
          have hclt := ((firstCollIdx_spec _ ni).2 c hfc).1
          exact ⟨c, hclt, rfl, Nat.zero_le _, by simp [hres1, Nat.min_eq_left (le_of_lt hclt)]⟩

private theorem bgInstallBucketPure_marr_other {hdr wg1 wg2 woldg1 woldg2 marr : List ℕ}
    {b j off : ℕ} (hbkt : hdr.getD HDR_WBKT 0 = b)
    (hmb_le : META_STRIDE * b + 64 ≤ marr.length)
    (hwg1_le : wg1.length ≤ 24) (hwg2_le : wg2.length ≤ 24)
    (hjb : j ≠ b) (hoff : off < META_STRIDE) :
    (bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr).2.2.2.getD (META_STRIDE * j + off) 0 =
      marr.getD (META_STRIDE * j + off) 0 := by
  set mb := META_STRIDE * b
  have hdisj : ∀ a len, mb ≤ a → a + len ≤ mb + META_STRIDE →
      META_STRIDE * j + off < a ∨ a + len ≤ META_STRIDE * j + off := by
    intro a len ha hbnd
    unfold mb META_STRIDE at *
    rcases Nat.lt_or_gt_of_ne hjb with hlt' | hgt' <;> omega
  dsimp only [bgInstallBucketPure]; rw [hbkt]
  split_ifs
  · set m1 := ((((marr.set (mb + 3) 1).set (mb + 4) (marr.getD (mb + 2) 0)).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1]; omega), hl1]
    have h1 := hdisj (mb + 32) wg2.length (by omega) (by unfold META_STRIDE; omega)
    have h2 := hdisj (mb + 8) wg1.length (by omega) (by unfold META_STRIDE; omega)
    have hstep1 : (listWriteAt (listWriteAt m1 (mb + 8) wg1) (mb + 32) wg2).getD (META_STRIDE * j + off) 0 =
        (listWriteAt m1 (mb + 8) wg1).getD (META_STRIDE * j + off) 0 := by
      rcases h1 with h1l | h1r
      · exact getD_listWriteAt_lt (by rw [hl2]; omega) h1l
      · exact getD_listWriteAt_ge (by rw [hl2]; omega) h1r
    have hstep2 : (listWriteAt m1 (mb + 8) wg1).getD (META_STRIDE * j + off) 0 =
        m1.getD (META_STRIDE * j + off) 0 := by
      rcases h2 with h2l | h2r
      · exact getD_listWriteAt_lt (by rw [hl1]; omega) h2l
      · exact getD_listWriteAt_ge (by rw [hl1]; omega) h2r
    rw [hstep1, hstep2]; dsimp only [m1]
    repeat rw [inv_getD_set_ne (by unfold mb META_STRIDE at *; rcases Nat.lt_or_gt_of_ne hjb with _ | _ <;> omega)]
  · set m1 := ((((marr.set (mb + 3) 0).set (mb + 4) 0).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1]; omega), hl1]
    have h1 := hdisj (mb + 32) wg2.length (by omega) (by unfold META_STRIDE; omega)
    have h2 := hdisj (mb + 8) wg1.length (by omega) (by unfold META_STRIDE; omega)
    have hstep1 : (listWriteAt (listWriteAt m1 (mb + 8) wg1) (mb + 32) wg2).getD (META_STRIDE * j + off) 0 =
        (listWriteAt m1 (mb + 8) wg1).getD (META_STRIDE * j + off) 0 := by
      rcases h1 with h1l | h1r
      · exact getD_listWriteAt_lt (by rw [hl2]; omega) h1l
      · exact getD_listWriteAt_ge (by rw [hl2]; omega) h1r
    have hstep2 : (listWriteAt m1 (mb + 8) wg1).getD (META_STRIDE * j + off) 0 =
        m1.getD (META_STRIDE * j + off) 0 := by
      rcases h2 with h2l | h2r
      · exact getD_listWriteAt_lt (by rw [hl1]; omega) h2l
      · exact getD_listWriteAt_ge (by rw [hl1]; omega) h2r
    rw [hstep1, hstep2]; dsimp only [m1]
    repeat rw [inv_getD_set_ne (by unfold mb META_STRIDE at *; rcases Nat.lt_or_gt_of_ne hjb with _ | _ <;> omega)]

private theorem bgInstallBucketPure_marr_low {hdr wg1 wg2 woldg1 woldg2 marr : List ℕ}
    {b off : ℕ} (hbkt : hdr.getD HDR_WBKT 0 = b)
    (hissw01 : hdr.getD HDR_WISSWAP 0 = 0 ∨ hdr.getD HDR_WISSWAP 0 = 1)
    (hmb_le : META_STRIDE * b + 64 ≤ marr.length)
    (hwg1_le : wg1.length ≤ 24) (hwg2_le : wg2.length ≤ 24)
    (hoff : off < 8) :
    (bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr).2.2.2.getD (META_STRIDE * b + off) 0 =
      if off = 0 then hdr.getD HDR_WNEWINST 0
      else if off = 1 then hdr.getD HDR_WNEWCAP 0
      else if off = 2 then hdr.getD HDR_WNEWPTR 0
      else if off = 3 then hdr.getD HDR_WISSWAP 0
      else if off = 4 then (if hdr.getD HDR_WISSWAP 0 = 1 then marr.getD (META_STRIDE * b + 2) 0 else 0)
      else marr.getD (META_STRIDE * b + off) 0 := by
  set mb := META_STRIDE * b
  dsimp only [bgInstallBucketPure]; rw [hbkt]
  rcases hissw01 with hissw0 | hissw1
  · rw [hissw0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide]
    set m1 := ((((marr.set (mb + 3) 0).set (mb + 4) 0).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1]; omega), hl1]
    rw [getD_listWriteAt_lt (by rw [hl2]; omega) (by omega),
        getD_listWriteAt_lt (by rw [hl1]; omega) (by omega)]
    dsimp only [m1]
    have h0 : mb < marr.length := by omega
    have h1 : mb + 1 < marr.length := by omega
    have h2 : mb + 2 < marr.length := by omega
    have h3 : mb + 3 < marr.length := by omega
    have h4 : mb + 4 < marr.length := by omega
    rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off ≥ 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | h5
    · simp only [↓reduceIte, add_zero]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_self (by simp; omega)]
    · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      rw [inv_getD_set_ne (by omega), inv_getD_set_self (by simp; omega)]
    · simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      exact inv_getD_set_self (by simp; omega)
    · simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega), inv_getD_set_self (by omega)]
    · simp only [↓reduceIte, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_self (by simp; omega)]
    · have hne0 : off ≠ 0 := by omega
      have hne1 : off ≠ 1 := by omega
      have hne2 : off ≠ 2 := by omega
      have hne3 : off ≠ 3 := by omega
      have hne4 : off ≠ 4 := by omega
      simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]
  · rw [hissw1]; simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
    set m1 := ((((marr.set (mb + 3) 1).set (mb + 4) (marr.getD (mb + 2) 0)).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1]; omega), hl1]
    rw [getD_listWriteAt_lt (by rw [hl2]; omega) (by omega),
        getD_listWriteAt_lt (by rw [hl1]; omega) (by omega)]
    dsimp only [m1]
    have h0 : mb < marr.length := by omega
    have h1 : mb + 1 < marr.length := by omega
    have h2 : mb + 2 < marr.length := by omega
    have h3 : mb + 3 < marr.length := by omega
    have h4 : mb + 4 < marr.length := by omega
    rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off ≥ 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | h5
    · simp only [↓reduceIte, add_zero]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_self (by simp; omega)]
    · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      rw [inv_getD_set_ne (by omega), inv_getD_set_self (by simp; omega)]
    · simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      exact inv_getD_set_self (by simp; omega)
    · simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega), inv_getD_set_self (by omega)]
    · simp only [↓reduceIte, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_self (by simp; omega)]
    · have hne0 : off ≠ 0 := by omega
      have hne1 : off ≠ 1 := by omega
      have hne2 : off ≠ 2 := by omega
      have hne3 : off ≠ 3 := by omega
      have hne4 : off ≠ 4 := by omega
      simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte]
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]

private theorem bgInstallBucketPure_metaG1 {hdr wg1 wg2 woldg1 woldg2 marr : List ℕ}
    {b M : ℕ} (hbkt : hdr.getD HDR_WBKT 0 = b)
    (hmb_le : META_STRIDE * b + 64 ≤ marr.length)
    (hM24 : M ≤ 24) (hwg1_len : wg1.length = M) (hwg2_len : wg2.length = M) :
    metaG1 (bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr).2.2.2 b M = wg1 := by
  set mb := META_STRIDE * b
  unfold metaG1; dsimp only [bgInstallBucketPure]; rw [hbkt]
  split_ifs
  · set m1 := ((((marr.set (mb + 3) 1).set (mb + 4) (marr.getD (mb + 2) 0)).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1, hwg1_len]; omega), hl1]
    rw [drop_take_listWriteAt_disj (by rw [hl2, hwg2_len]; omega) (Or.inl (by omega)),
        ← hwg1_len, drop_take_listWriteAt_self (by rw [hl1, hwg1_len]; omega)]
  · set m1 := ((((marr.set (mb + 3) 0).set (mb + 4) 0).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1, hwg1_len]; omega), hl1]
    rw [drop_take_listWriteAt_disj (by rw [hl2, hwg2_len]; omega) (Or.inl (by omega)),
        ← hwg1_len, drop_take_listWriteAt_self (by rw [hl1, hwg1_len]; omega)]

private theorem bgInstallBucketPure_metaG2 {hdr wg1 wg2 woldg1 woldg2 marr : List ℕ}
    {b M : ℕ} (hbkt : hdr.getD HDR_WBKT 0 = b)
    (hmb_le : META_STRIDE * b + 64 ≤ marr.length)
    (hM24 : M ≤ 24) (hwg1_len : wg1.length = M) (hwg2_len : wg2.length = M) :
    metaG2 (bgInstallBucketPure hdr wg1 wg2 woldg1 woldg2 marr).2.2.2 b M = wg2 := by
  set mb := META_STRIDE * b
  unfold metaG2; dsimp only [bgInstallBucketPure]; rw [hbkt]
  split_ifs
  · set m1 := ((((marr.set (mb + 3) 1).set (mb + 4) (marr.getD (mb + 2) 0)).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1, hwg1_len]; omega), hl1]
    rw [← hwg2_len, drop_take_listWriteAt_self (by rw [hl2, hwg2_len]; omega)]
  · set m1 := ((((marr.set (mb + 3) 0).set (mb + 4) 0).set
        mb (hdr.getD HDR_WNEWINST 0)).set (mb + 1) (hdr.getD HDR_WNEWCAP 0)).set
        (mb + 2) (hdr.getD HDR_WNEWPTR 0)
    have hl1 : m1.length = marr.length := by simp [m1]
    have hl2 : (listWriteAt m1 (mb + 8) wg1).length = marr.length := by
      rw [listWriteAt_length (by rw [hl1, hwg1_len]; omega), hl1]
    rw [← hwg2_len, drop_take_listWriteAt_self (by rw [hl2, hwg2_len]; omega)]

private theorem bgStep_insert_install_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    {b bs oi ni td rem : ℕ} {failed : Bool}
    (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 3)
    (hp : iw.phase = .insertG b bs oi ni td rem failed)
    (hstep : BgStepPost st st')
    (hlt : ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0) :
    BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hph := h.hPhase; dsimp only at hph
  rw [hp] at hph
  obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
    hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
    hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, hok_case, hfail_case⟩ := hph
  have hstep' := hstep
  unfold BgStepPost at hstep'; dsimp only at hstep'
  simp only [hws, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hstep'
  obtain ⟨scr', hscr'_len, hst'⟩ := hstep'
  have hwf' : st'.WF k := bgStepPost_wf h.toBgStepSafe hstep
  have hhdr_len : st.hdr.length = 32 := h.wf.1
  have hM24 : st.hdr.getD HDR_M 0 ≤ 24 := h.hHash.2.2.2.2.2.2.1
  have hmarr_len : st.marr.length = META_STRIDE * dictS k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwb_len : st.wBuf.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harena_len : st.arena.length = dictArenaMax k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore := bgStepPost_preserves_hdr_core hstep hhdr_len
  have hst'_base : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
      st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
      st'.wg1Buf = st.wg1Buf ∧ st'.wg2Buf = st.wg2Buf := by
    rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hps' : st'.ps = st.ps := by
    unfold DictBigState.ps; rw [hst'_base.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hmus' : st'.mus = st.mus := by
    unfold DictBigState.mus; rw [hst'_base.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hhc' : st'.hCoeffs = st.hCoeffs := by
    unfold DictBigState.hCoeffs; rw [hst'_base.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
    unfold DictBigState.hqCoeffs; rw [hst'_base.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hwg1' : st'.wg1 = st.wg1 := by
    unfold DictBigState.wg1; rw [hst'_base.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hwg2' : st'.wg2 = st.wg2 := by
    unfold DictBigState.wg2; rw [hst'_base.2.2.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
  have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
    unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
    rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhc',
        hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
    unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
    rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhqc',
        hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
    fun g1 g2 cap e => by
      unfold poolEntrySecSlot poolEntryZ
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps',
          hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
    unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
  have hwbSlot_eq : ∀ g1 g2 cap r, wBufSlot st' g1 g2 cap r = wBufSlot st g1 g2 cap r :=
    fun g1 g2 cap r => by unfold wBufSlot; rw [hslot_eq]; simp [hst']
  have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.poolNext = st.poolNext ∧
      st'.queue = st.queue ∧ st'.qtab = st.qtab ∧ st'.wBuf = st.wBuf ∧
      st'.pow2 = st.pow2 := by simp [hst']
  have hwt3 := h.hWorkTable.2.1 hws
  have hws_slice := h.hWorkSlice (Or.inr (Or.inl hws))
  have hbe_le : (bucketEntries st b).length ≤ k := by
    have hsum := bucketEntries_sum_length h.hLogK
    have hle := Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
    have := h.hPlen; omega
  have hni_be : ni ≤ (bucketEntries st b).length := by
    have hac := h.hBucket_acct b hb; simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
  have hfailed_false : failed = false := by
    cases failed with
    | false => rfl
    | true => obtain ⟨c, hclt, _, hpc, _⟩ := hfail_case rfl; omega
  obtain ⟨_, hpos_le, hrem_eq⟩ := hok_case hfailed_false
  have hpos_eq : st.hdr.getD HDR_WPOS 0 = ni := by omega
  have hrem0 : rem = 0 := by omega
  have hinst_res := hst'
  dsimp only [bgInsertPure] at hinst_res
  simp only [hlt, ↓reduceIte] at hinst_res
  -- Compute `allocArena (iw.buckets b) ni`
  set newExp := if ni ≤ 1 then 0 else Nat.log 2 (ni - 1) + 1
  have h2newExp : 2 ^ newExp = st.hdr.getD HDR_WNEWCAP 0 := by
    rw [hncap_np2]; unfold nextPow2 newExp; split_ifs <;> rfl
  have halloc_res :
      (allocArena (iw.buckets b) ni).2.1 = some newExp ∧
      (allocArena (iw.buckets b) ni).2.2 = decide (st.hdr.getD HDR_WISSWAP 0 = 1) := by
    unfold allocArena; dsimp only
    change (match (iw.buckets b).capExp with
      | none => (4 * (2 ^ newExp) ^ 2, some newExp, false)
      | some oldExp => if oldExp < newExp then (4 * (2 ^ newExp) ^ 2, some newExp, false)
          else if (iw.buckets b).hasAlt then (0, some oldExp, true)
          else (4 * (2 ^ newExp) ^ 2, some oldExp, true)).2.1 = some newExp ∧
      (match (iw.buckets b).capExp with
      | none => (4 * (2 ^ newExp) ^ 2, some newExp, false)
      | some oldExp => if oldExp < newExp then (4 * (2 ^ newExp) ^ 2, some newExp, false)
          else if (iw.buckets b).hasAlt then (0, some oldExp, true)
          else (4 * (2 ^ newExp) ^ 2, some oldExp, true)).2.2 = decide (st.hdr.getD HDR_WISSWAP 0 = 1)
    rcases hissw01 with hissw0 | hissw1
    · have hgrow := hissw0_iff.mp hissw0
      rcases hgrow with hnone | ⟨oe, hoe, hlt'⟩
      · rw [hnone, hissw0]; simp
      · have hoe_lt : oe < newExp :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by rwa [h2newExp])
        rw [hoe, hissw0]; simp [hoe_lt]
    · obtain ⟨hne_none, hncap_ocap⟩ := hissw1_imp hissw1
      obtain ⟨oe, hoe⟩ : ∃ oe, (iw.buckets b).capExp = some oe := by
        cases hc : (iw.buckets b).capExp with
        | none => exact absurd hc hne_none
        | some oe => exact ⟨oe, rfl⟩
      have h2oe : 2 ^ oe = 2 ^ newExp := by
        rw [h2newExp, hncap_ocap, h.hMeta_cap b hb, hoe]
      have hoe_eq : oe = newExp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2oe
      rw [hoe, hoe_eq, hissw1]; cases hha : (iw.buckets b).hasAlt <;> simp
  have hwk' := h.hWorker.bgStep bw oracle
  set newB : IdealBucket :=
    { iw.buckets b with
      installed := ni
      capExp := some newExp
      hasAlt := decide (st.hdr.getD HDR_WISSWAP 0 = 1) }
  have hiw_eq : (iw.bgStep bw oracle).1 =
      { iw with
        buckets := Function.update iw.buckets b newB
        phase := .commit b bs ni } := by
    unfold IdealWorker.bgStep
    simp only [hp, hrem0, hfailed_false, Bool.false_eq_true, ↓reduceIte, halloc_res.1, halloc_res.2, ← hni_eq, newB]
  rw [hiw_eq] at hwk' ⊢
  -- Unpack `bgInstallBucketPure` updates on `hdr`, `woldg1`, `woldg2`, `marr`
  set mb := META_STRIDE * b
  have hmb_le : mb + 64 ≤ st.marr.length := by
    rw [hmarr_len]; unfold mb META_STRIDE; omega
  have hwg1_len : st.wg1.length = st.hdr.getD HDR_M 0 := by
    unfold DictBigState.wg1; rw [List.length_take, h.wf.2.2.2.2.2.2.2.1]; omega
  have hwg2_len : st.wg2.length = st.hdr.getD HDR_M 0 := by
    unfold DictBigState.wg2; rw [List.length_take, h.wf.2.2.2.2.2.2.2.2.1]; omega
  have harena' : st'.arena = st.arena := by rw [hinst_res]
  have hws5 : st'.hdr.getD HDR_WSTATE 0 = 5 := by
    rw [hinst_res]; dsimp only [bgInstallBucketPure]; split_ifs <;>
      exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
  have hpos0 : st'.hdr.getD HDR_WPOS 0 = 0 := by
    rw [hinst_res]; dsimp only [bgInstallBucketPure]; split_ifs <;>
      (rw [inv_getD_set_ne (by decide)]; exact inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]))
  have hhdr_unch : ∀ idx, idx ≠ HDR_WOLDPTR → idx ≠ HDR_WOLDCAP → idx ≠ HDR_WPOS → idx ≠ HDR_WSTATE →
      st'.hdr.getD idx 0 = st.hdr.getD idx 0 := fun idx h1 h2 h3 h4 => by
    rw [hinst_res]; dsimp only [bgInstallBucketPure]; split_ifs
    · rw [inv_getD_set_ne (Ne.symm h4), inv_getD_set_ne (Ne.symm h3),
          inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
    · rw [inv_getD_set_ne (Ne.symm h4), inv_getD_set_ne (Ne.symm h3)]
  -- Marr field getters for `st'.marr` (delegated to pure helpers)
  have hmarr_other : ∀ j, j ≠ b → ∀ off < META_STRIDE,
      st'.marr.getD (META_STRIDE * j + off) 0 = st.marr.getD (META_STRIDE * j + off) 0 := by
    intro j hjb off hoff
    rw [hinst_res]
    exact bgInstallBucketPure_marr_other hbkt hmb_le (by omega) (by omega) hjb hoff
  have hmarr_b_low : ∀ off < 8,
      st'.marr.getD (mb + off) 0 =
        if off = 0 then ni
        else if off = 1 then st.hdr.getD HDR_WNEWCAP 0
        else if off = 2 then st.hdr.getD HDR_WNEWPTR 0
        else if off = 3 then st.hdr.getD HDR_WISSWAP 0
        else if off = 4 then (if st.hdr.getD HDR_WISSWAP 0 = 1 then st.marr.getD (mb + 2) 0 else 0)
        else st.marr.getD (mb + off) 0 := by
    intro off hoff
    rw [hinst_res, ← hni]
    exact bgInstallBucketPure_marr_low hbkt hissw01 hmb_le (by omega) (by omega) hoff
  have hmg1_b : metaG1 st'.marr b (st.hdr.getD HDR_M 0) = st.wg1 := by
    rw [hinst_res]
    exact bgInstallBucketPure_metaG1 hbkt hmb_le hM24 hwg1_len hwg2_len
  have hmg2_b : metaG2 st'.marr b (st.hdr.getD HDR_M 0) = st.wg2 := by
    rw [hinst_res]
    exact bgInstallBucketPure_metaG2 hbkt hmb_le hM24 hwg1_len hwg2_len
  have hmg_other : ∀ j, j ≠ b →
      metaG1 st'.marr j (st.hdr.getD HDR_M 0) = metaG1 st.marr j (st.hdr.getD HDR_M 0) ∧
      metaG2 st'.marr j (st.hdr.getD HDR_M 0) = metaG2 st.marr j (st.hdr.getD HDR_M 0) := by
    intro j hjb
    have hlen_m' : st'.marr.length = st.marr.length := hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hmarr_len.symm
    constructor
    · refine List.ext_getElem (by simp [metaG1, hlen_m']) fun i hi1 hi2 => ?_
      simp only [metaG1, List.getElem_take, List.getElem_drop]
      have hiM : i < st.hdr.getD HDR_M 0 := by
        have h1' := hi1; simp only [metaG1, List.length_take, List.length_drop] at h1'; omega
      have hlt1 : META_STRIDE * j + 8 + i < st'.marr.length := by
        have h1' := hi1; simp only [metaG1, List.length_take, List.length_drop] at h1'; omega
      have hlt2 : META_STRIDE * j + 8 + i < st.marr.length := by omega
      have hget := hmarr_other j hjb (8 + i) (by unfold META_STRIDE; omega)
      rw [show META_STRIDE * j + (8 + i) = META_STRIDE * j + 8 + i by omega] at hget
      rwa [List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2] at hget
    · refine List.ext_getElem (by simp [metaG2, hlen_m']) fun i hi1 hi2 => ?_
      simp only [metaG2, List.getElem_take, List.getElem_drop]
      have hiM : i < st.hdr.getD HDR_M 0 := by
        have h1' := hi1; simp only [metaG2, List.length_take, List.length_drop] at h1'; omega
      have hlt1 : META_STRIDE * j + 32 + i < st'.marr.length := by
        have h1' := hi1; simp only [metaG2, List.length_take, List.length_drop] at h1'; omega
      have hlt2 : META_STRIDE * j + 32 + i < st.marr.length := by omega
      have hget := hmarr_other j hjb (32 + i) (by unfold META_STRIDE; omega)
      rw [show META_STRIDE * j + (32 + i) = META_STRIDE * j + 32 + i by omega] at hget
      rwa [List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2] at hget
  have hpend_eq : ∀ j < dictS k, st'.marr.getD (META_STRIDE * j + 5) 0 = st.marr.getD (META_STRIDE * j + 5) 0 := by
    intro j _
    by_cases hjb : j = b
    · subst hjb; have := hmarr_b_low 5 (by omega); simpa [mb] using this
    · exact hmarr_other j hjb 5 (by unfold META_STRIDE; omega)
  have hsnap_eq : ∀ j < dictS k, activeSnap st' j = activeSnap st j := fun j hj => by
    unfold activeSnap; rw [hbe_eq, hpend_eq j hj]
  have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
    have hx_lt : poolEntryBucketH st x < dictS k := by
      unfold poolEntryBucketH evalKeyBucketH dictS; rw [h.hLogK]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold inActiveQ; dsimp only
    rw [hbh_eq, hbe_eq, hpend_eq _ hx_lt, hws, hws5, hpos0, List.drop_zero,
        hhdr_unch HDR_WBKT (by decide) (by decide) (by decide) (by decide),
        hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide) (by decide),
        hbkt, hbs, hst'_rest.2.2.2.2.2.1]
    have hwb_bs' : st.wBuf.take bs = ((bucketEntries st b).drop (st.marr.getD (META_STRIDE * b + 5) 0)).take bs := by
      have h1 : (st.wBuf.take ni).take bs = st.wBuf.take bs := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [← h1, hwb_full]; rfl
    by_cases hxb : b = poolEntryBucketH st x
    · subst hxb; simp [hwb_bs']
    · simp [hxb]
  refine ⟨hwf', h.hk, h.hmem_w,
    (hhdr_unch HDR_FALLBACK (by decide) (by decide) (by decide) (by decide)).trans h.hfb,
    hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
    hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
    hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
    hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
    by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
       exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
         hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
         hcore.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
    by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
    hst'_rest.2.2.2.2.2.2.symm ▸ h.hPow2,
    hwk',
    by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide) (by decide),
           hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide) (by decide)]; exact h.hQHead_le,
    ?_,
    by rw [hst'_rest.2.2.2.1,
           hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide) (by decide),
           hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide) (by decide)]; exact h.hQueue_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hhdr_unch HDR_ARENA (by decide) (by decide) (by decide) (by decide)]; exact h.hArena_eq,
    h.hArena_le, harena'.symm ▸ h.hArena_tail_zero,
    ?_, ?_, by rw [hws5]; omega, ?_, ?_, ?_,
    fun bQ hbQ j hj hnz => by
      rw [hst'_rest.2.2.2.2.1] at hnz
      have r := h.hQTab_sound bQ hbQ j hj hnz
      rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
      exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
    hst'_rest.2.2.2.2.1.symm ▸ h.hQTab_nodup,
    fun x hx => by
      rw [hst'_rest.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩
  · -- hQHead_bound: `installed[b]` increases by `bs`, `preCommitBatch` drops from `bs` to `0`!
    rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide) (by decide)]
    have hqb := h.hQHead_bound
    simp only [preCommitBatch, hp] at hqb ⊢
    have hmem : b ∈ Finset.range (dictS k) := Finset.mem_range.mpr hb
    have hsum : ∑ j ∈ Finset.range (dictS k), (Function.update iw.buckets b newB j).installed =
        (∑ j ∈ Finset.range (dictS k), (iw.buckets j).installed) + bs := by
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j => (iw.buckets j).installed) hmem]
      have hcongr : ∑ j ∈ (Finset.range (dictS k)).erase b, (Function.update iw.buckets b newB j).installed =
          ∑ j ∈ (Finset.range (dictS k)).erase b, (iw.buckets j).installed :=
        Finset.sum_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]; simp only [Function.update_self, newB]; omega
    rw [hsum]; omega
  · -- hMeta_inst
    intro j hj; dsimp only
    by_cases hjb : j = b
    · subst hjb; have := hmarr_b_low 0 (by omega); simpa [mb, newB] using this
    · rw [Function.update_of_ne hjb]
      simpa using (hmarr_other j hjb 0 (by unfold META_STRIDE; omega)).trans (h.hMeta_inst j hj)
  · -- hMeta_cap
    intro j hj; dsimp only
    by_cases hjb : j = b
    · subst hjb; have := hmarr_b_low 1 (by omega); simpa [mb, newB, h2newExp] using this
    · rw [Function.update_of_ne hjb]
      exact (hmarr_other j hjb 1 (by unfold META_STRIDE; omega)).trans (h.hMeta_cap j hj)
  · -- hMeta_cap_le
    intro j hj
    by_cases hjb : j = b
    · subst hjb; have := hmarr_b_low 1 (by omega)
      simp only [mb, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at this; rw [this]; exact hncap_le
    · rw [hmarr_other j hjb 1 (by unfold META_STRIDE; omega)]; exact h.hMeta_cap_le j hj
  · -- hMeta_cap_some
    intro j hj e he; dsimp only at he ⊢
    by_cases hjb : j = b
    · subst hjb
      simp only [Function.update_self, newB, Option.some.injEq] at he ⊢
      subst he; exact ⟨h2newExp.trans hncap_np2, by omega⟩
    · rw [Function.update_of_ne hjb] at he ⊢; exact h.hMeta_cap_some j hj e he
  · -- hMeta_cap_none
    intro j hj he; dsimp only at he ⊢
    by_cases hjb : j = b
    · subst hjb; simp [newB] at he
    · rw [Function.update_of_ne hjb] at he ⊢; exact h.hMeta_cap_none j hj he
  · -- hMeta_hasAlt
    intro j hj; dsimp only
    by_cases hjb : j = b
    · subst hjb
      have h3 := hmarr_b_low 3 (by omega)
      simp only [mb, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h3
      rw [h3]; simp only [Function.update_self]; dsimp only [newB]
      rcases hissw01 with h0 | h1
      · simp only [h0, show (0 : ℕ) ≠ 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [h1, decide_true, ↓reduceIte]
    · simp only [Function.update_of_ne hjb]
      exact (hmarr_other j hjb 3 (by unfold META_STRIDE; omega)).trans (h.hMeta_hasAlt j hj)
  · -- hMeta_hasAlt_cap
    intro j hj ha; dsimp only at ha ⊢
    by_cases hjb : j = b
    · subst hjb; simp [newB]
    · rw [Function.update_of_ne hjb] at ha ⊢; exact h.hMeta_hasAlt_cap j hj ha
  · -- hMeta_pend
    intro j hj; dsimp only
    rw [hpend_eq j hj]
    by_cases hjb : j = b
    · subst hjb; rw [Function.update_self]; exact h.hMeta_pend j hj
    · rw [Function.update_of_ne hjb]; exact h.hMeta_pend j hj
  · -- hMeta_inQ
    intro j hj; dsimp only
    by_cases hjb : j = b
    · subst hjb; have := hmarr_b_low 6 (by omega); simpa [mb, newB] using this.trans (h.hMeta_inQ j hj)
    · simp only [Function.update_of_ne hjb]
      exact (hmarr_other j hjb 6 (by unfold META_STRIDE; omega)).trans (h.hMeta_inQ j hj)
  · -- hBucket_acct
    intro j hj
    rw [hbe_eq]
    have hac := h.hBucket_acct j hj
    simp only [bucketAccounted, hp] at hac
    simp only [bucketAccounted, add_zero]
    by_cases hjb : j = b
    · subst hjb; simp only [Function.update_self, ↓reduceIte, newB] at hac ⊢; omega
    · simp only [Function.update_of_ne hjb, show b ≠ j from Ne.symm hjb, ↓reduceIte, add_zero] at hac ⊢
      exact hac
  · -- hChain
    intro j hj
    rw [hst'_rest.2.2.1, hbe_eq]
    by_cases hjb : j = b
    · subst hjb; have h7 := hmarr_b_low 7 (by omega)
      simp only [mb, show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
        show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
        show (7 : ℕ) ≠ 4 by decide, ↓reduceIte] at h7
      rw [h7]; exact h.hChain j hj
    · rw [hmarr_other j hjb 7 (by unfold META_STRIDE; omega)]; exact h.hChain j hj
  · -- hMeta_g
    intro j hj hne
    dsimp only at hne ⊢
    rw [hcore.2.2.2.2.2.2.2.2.2.1, hps']
    by_cases hjb : j = b
    · subst hjb; rw [hmg1_b, hmg2_b]; exact ⟨hwg1_lim, hwg2_lim, hwg1_P, hwg2_P⟩
    · rw [hmarr_other j hjb 1 (by unfold META_STRIDE; omega)] at hne
      rw [(hmg_other j hjb).1, (hmg_other j hjb).2]; exact h.hMeta_g j hj hne
  · -- hPhase (`.commit b bs ni`)
    dsimp only
    rw [hws5, hpos0, hsnap_eq b hb, hst'_rest.2.2.2.2.2.1,
        hhdr_unch HDR_WBKT (by decide) (by decide) (by decide) (by decide),
        hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide) (by decide),
        hhdr_unch HDR_WOLDINST (by decide) (by decide) (by decide) (by decide),
        hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide) (by decide),
        hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide) (by decide)]
    refine ⟨rfl, hb, hbkt, hbs, hbs1, by omega, by rw [hni, Function.update_self], Nat.zero_le _, by omega,
      by rw [hni]; exact hwb_full, hissw01, fun hissw1 => ?_⟩
    obtain ⟨hne_none, hncap_ocap⟩ := hissw1_imp hissw1
    have hocap_ne : st.marr.getD (mb + 1) 0 ≠ 0 := by
      unfold mb; rw [← hncap_ocap]; omega
    have hmg_old := h.hMeta_g b hb hocap_ne
    have hwol1 : st'.woldg1 = metaG1 st.marr b (st.hdr.getD HDR_M 0) := by
      unfold DictBigState.woldg1; rw [hcore.2.2.2.2.2.2.2.2.2.1, hinst_res]
      dsimp only [bgInstallBucketPure]; simp only [hissw1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      rw [List.take_left' (metaG1_length (by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega)) hM24)]
    have hwol2 : st'.woldg2 = metaG2 st.marr b (st.hdr.getD HDR_M 0) := by
      unfold DictBigState.woldg2; rw [hcore.2.2.2.2.2.2.2.2.2.1, hinst_res]
      dsimp only [bgInstallBucketPure]; simp only [hissw1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      rw [List.take_left' (metaG2_length (by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega)) hM24)]
    have hoptr_eq : st'.hdr.getD HDR_WOLDPTR 0 = st.marr.getD (mb + 2) 0 := by
      rw [hinst_res]; dsimp only [bgInstallBucketPure]
      simp only [hissw1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      repeat rw [inv_getD_set_ne (by decide)]
      exact inv_getD_set_self (by simp [hhdr_len, HDR_WOLDPTR])
    have hocap_eq' : st'.hdr.getD HDR_WOLDCAP 0 = st.marr.getD (mb + 1) 0 := by
      rw [hinst_res]; dsimp only [bgInstallBucketPure]
      simp only [hissw1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      repeat rw [inv_getD_set_ne (by decide)]
      exact inv_getD_set_self (by simp [hhdr_len, HDR_WOLDCAP])
    have hm1 := hmarr_b_low 1 (by omega)
    have hm4 := hmarr_b_low 4 (by omega)
    simp only [mb, show (1 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 0 by decide,
      show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
      hissw1, ↓reduceIte] at hm1 hm4
    rw [hwol1, hwol2, hps', hocap_eq', hoptr_eq, hm1, hm4]
    exact ⟨hmg_old.1, hmg_old.2.1, hmg_old.2.2.1, hmg_old.2.2.2, by omega,
      h.hMeta_cap_le b hb, hncap_ocap.symm, by rw [Function.update_self]; dsimp only [newB]; rw [hissw1]; rfl, rfl⟩
  · -- hSlices_in
    intro j hj
    dsimp only
    by_cases hjb : j = b
    · subst hjb
      have hm1 := hmarr_b_low 1 (by omega)
      have hm2 := hmarr_b_low 2 (by omega)
      have hm4 := hmarr_b_low 4 (by omega)
      simp only [mb, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hm1 hm2 hm4
      rw [hm1, hm2, hm4]
      refine ⟨fun _ => hws_slice.1, fun ha => ?_⟩
      have hissw1 : st.hdr.getD HDR_WISSWAP 0 = 1 := by
        rw [Function.update_self] at ha; dsimp only [newB] at ha; exact of_decide_eq_true ha
      simp only [hissw1, ↓reduceIte]
      obtain ⟨_, hncap_ocap⟩ := hissw1_imp hissw1
      have hocap_ne : st.marr.getD (META_STRIDE * j + 1) 0 ≠ 0 := by rw [← hncap_ocap]; omega
      have hcur_in := (h.hSlices_in j hj).1 hocap_ne
      have hdisj_cur := (hws_slice.2 j hj).1 hocap_ne
      rw [hncap_ocap] at hdisj_cur ⊢; exact ⟨hcur_in, hdisj_cur⟩
    · rw [hmarr_other j hjb 1 (by unfold META_STRIDE; omega),
          hmarr_other j hjb 2 (by unfold META_STRIDE; omega),
          hmarr_other j hjb 4 (by unfold META_STRIDE; omega),
          Function.update_of_ne hjb]
      exact h.hSlices_in j hj
  · -- hSlices_disj
    intro b1 hb1 b2 hb2 hne
    dsimp only
    have hget : ∀ j < dictS k, j ≠ b →
        st'.marr.getD (META_STRIDE * j + 1) 0 = st.marr.getD (META_STRIDE * j + 1) 0 ∧
        st'.marr.getD (META_STRIDE * j + 2) 0 = st.marr.getD (META_STRIDE * j + 2) 0 ∧
        st'.marr.getD (META_STRIDE * j + 4) 0 = st.marr.getD (META_STRIDE * j + 4) 0 ∧
        (Function.update iw.buckets b newB j).hasAlt = (iw.buckets j).hasAlt := fun j _ hjb =>
      ⟨hmarr_other j hjb 1 (by unfold META_STRIDE; omega),
       hmarr_other j hjb 2 (by unfold META_STRIDE; omega),
       hmarr_other j hjb 4 (by unfold META_STRIDE; omega),
       by rw [Function.update_of_ne hjb]⟩
    have hm1 := hmarr_b_low 1 (by omega)
    have hm2 := hmarr_b_low 2 (by omega)
    have hm4 := hmarr_b_low 4 (by omega)
    simp only [mb, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide,
      show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
      show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hm1 hm2 hm4
    by_cases h1b : b1 = b
    · subst h1b
      have h2ne : b2 ≠ b1 := Ne.symm hne
      obtain ⟨g1, g2, g4, ga⟩ := hget b2 hb2 h2ne
      rw [hm1, hm2, hm4, g1, g2, g4, ga]
      have hd_old := h.hSlices_disj b1 hb1 b2 hb2 hne; dsimp only at hd_old
      refine ⟨fun _ hc2 => (hws_slice.2 b2 hb2).1 hc2,
        fun _ ha2 => ((hws_slice.2 b2 hb2).2 ha2).resolve_right (fun r => h2ne (r.1.trans hbkt)),
        fun ha1 ha2 => ?_⟩
      have hissw1 : st.hdr.getD HDR_WISSWAP 0 = 1 := by
        rw [Function.update_self] at ha1; dsimp only [newB] at ha1; exact of_decide_eq_true ha1
      simp only [hissw1, ↓reduceIte]
      obtain ⟨_, hncap_ocap⟩ := hissw1_imp hissw1
      rw [hncap_ocap]; exact hd_old.2.1 (by rw [← hncap_ocap]; omega) ha2
    · by_cases h2b : b2 = b
      · subst h2b
        obtain ⟨g1, g2, g4, ga⟩ := hget b1 hb1 h1b
        rw [hm1, hm2, hm4, g1, g2, g4, ga]
        have hd_old := h.hSlices_disj b1 hb1 b2 hb2 hne; dsimp only at hd_old
        refine ⟨fun hc1 _ => ((hws_slice.2 b1 hb1).1 hc1).symm,
          fun hc1 ha2 => ?_, fun ha1 ha2 => ?_⟩
        · have hissw1 : st.hdr.getD HDR_WISSWAP 0 = 1 := by
            rw [Function.update_self] at ha2; dsimp only [newB] at ha2; exact of_decide_eq_true ha2
          simp only [hissw1, ↓reduceIte]
          obtain ⟨_, hncap_ocap⟩ := hissw1_imp hissw1
          rw [hncap_ocap]; exact hd_old.1 hc1 (by rw [← hncap_ocap]; omega)
        · have hissw1 : st.hdr.getD HDR_WISSWAP 0 = 1 := by
            rw [Function.update_self] at ha2; dsimp only [newB] at ha2; exact of_decide_eq_true ha2
          simp only [hissw1, ↓reduceIte]
          obtain ⟨_, hncap_ocap⟩ := hissw1_imp hissw1
          have hd_sym := h.hSlices_disj b2 hb2 b1 hb1 hne.symm; dsimp only at hd_sym
          rw [hncap_ocap]; exact (hd_sym.2.1 (by rw [← hncap_ocap]; omega) ha1).symm
      · obtain ⟨g1, g2, g4, ga⟩ := hget b1 hb1 h1b
        obtain ⟨f1, f2, f4, fa⟩ := hget b2 hb2 h2b
        rw [g1, g2, g4, ga, f1, f2, f4, fa]; exact h.hSlices_disj b1 hb1 b2 hb2 hne
  · -- hAltZero
    intro j hj ha hnot; dsimp only at ha
    rw [harena']
    by_cases hjb : j = b
    · subst hjb
      have hissw1 : st.hdr.getD HDR_WISSWAP 0 = 1 := by
        rw [Function.update_self] at ha; dsimp only [newB] at ha; exact of_decide_eq_true ha
      exfalso; apply hnot
      rw [hhdr_unch HDR_WBKT (by decide) (by decide) (by decide) (by decide),
          hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide) (by decide)]
      exact ⟨hbkt.symm, hissw1, Or.inr hws5⟩
    · rw [Function.update_of_ne hjb] at ha
      rw [hmarr_other j hjb 1 (by unfold META_STRIDE; omega),
          hmarr_other j hjb 4 (by unfold META_STRIDE; omega)]
      exact h.hAltZero j hj ha (fun ⟨h1, _, _⟩ => hjb (h1.trans hbkt))
  · -- hCurTable
    intro j hj
    dsimp only
    rw [hcore.2.2.2.2.2.2.2.2.2.1, harena']
    by_cases hjb : j = b
    · subst hjb
      have hm0 := hmarr_b_low 0 (by omega)
      have hm1 := hmarr_b_low 1 (by omega)
      have hm2 := hmarr_b_low 2 (by omega)
      simp only [mb, add_zero, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hm0 hm1 hm2
      rw [hm1, hm2, hmg1_b, hmg2_b]
      intro _
      have hie_b : installedEntries st' j = st.wBuf.take ni := by
        unfold installedEntries
        rw [hbe_eq, hm0, hwb_full]; unfold activeSnap
        have hac := h.hBucket_acct j hj
        simp only [bucketAccounted, hp, ↓reduceIte] at hac
        rw [h.hMeta_pend j hj]; congr 1; omega
      rw [hie_b, ← hpos_eq]
      unfold ArenaHolds at hwt3 ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hwt3
    · rw [hmarr_other j hjb 1 (by unfold META_STRIDE; omega),
          hmarr_other j hjb 2 (by unfold META_STRIDE; omega),
          (hmg_other j hjb).1, (hmg_other j hjb).2]
      intro hne
      have hie_j : installedEntries st' j = installedEntries st j := by
        unfold installedEntries
        rw [hbe_eq, show META_STRIDE * j = META_STRIDE * j + 0 by omega,
            hmarr_other j hjb 0 (by unfold META_STRIDE; omega), add_zero]
      rw [hie_j]
      have hct := h.hCurTable j hj hne
      unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct
  · -- hWorkTable (only `ws = 5` is active!)
    refine ⟨by rw [hws5]; omega, by rw [hws5]; omega, by rw [hws5]; omega, fun _ hissw1' => ?_⟩
    rw [hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide) (by decide)] at hissw1'
    obtain ⟨_, hncap_ocap⟩ := hissw1_imp hissw1'
    have hocap_ne : st.marr.getD (mb + 1) 0 ≠ 0 := by unfold mb; rw [← hncap_ocap]; omega
    have hct_old := h.hCurTable b hb hocap_ne
    have hwol1 : st'.woldg1 = metaG1 st.marr b (st.hdr.getD HDR_M 0) := by
      unfold DictBigState.woldg1; rw [hcore.2.2.2.2.2.2.2.2.2.1, hinst_res]
      dsimp only [bgInstallBucketPure]; simp only [hissw1', ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      rw [List.take_left' (metaG1_length (by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega)) hM24)]
    have hwol2 : st'.woldg2 = metaG2 st.marr b (st.hdr.getD HDR_M 0) := by
      unfold DictBigState.woldg2; rw [hcore.2.2.2.2.2.2.2.2.2.1, hinst_res]
      dsimp only [bgInstallBucketPure]; simp only [hissw1', ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      rw [List.take_left' (metaG2_length (by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega)) hM24)]
    have hoptr_eq : st'.hdr.getD HDR_WOLDPTR 0 = st.marr.getD (mb + 2) 0 := by
      rw [hinst_res]; dsimp only [bgInstallBucketPure]
      simp only [hissw1', ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      repeat rw [inv_getD_set_ne (by decide)]
      exact inv_getD_set_self (by simp [hhdr_len, HDR_WOLDPTR])
    have hocap_eq' : st'.hdr.getD HDR_WOLDCAP 0 = st.marr.getD (mb + 1) 0 := by
      rw [hinst_res]; dsimp only [bgInstallBucketPure]
      simp only [hissw1', ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hbkt]
      repeat rw [inv_getD_set_ne (by decide)]
      exact inv_getD_set_self (by simp [hhdr_len, HDR_WOLDCAP])
    rw [hpos0, Nat.zero_max, harena', hst'_rest.2.2.2.2.2.1, hwol1, hwol2, hoptr_eq, hocap_eq',
        hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide) (by decide),
        hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide) (by decide), hni, hbs]
    have hdrop_eq : (st.wBuf.take ni).drop bs = installedEntries st b := by
      rw [hwb_full]; unfold activeSnap installedEntries
      rw [List.drop_drop]
      have hac := h.hBucket_acct b hb; simp only [bucketAccounted, hp, ↓reduceIte] at hac
      rw [h.hMeta_pend b hb, h.hMeta_inst b hb]; congr 1; omega
    rw [hdrop_eq]
    unfold ArenaHolds at hct_old ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct_old

/-- Phase 3 (`INSERT_G`): `bgStepInsert` matches `IdealWorker.bgStep` in phase `.insertG`. -/
theorem bgStep_insert_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 3)
    (hstep : BgStepPost st st') :
    BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | idle | copy _ _ _ _ | pickG _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
    rw [hp] at hph; omega
  | insertG b bs oi ni td rem failed =>
    rw [hp] at hph
    obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
      hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
      hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, hok_case, hfail_case⟩ := hph
    have hstep' := hstep
    unfold BgStepPost at hstep'; dsimp only at hstep'
    simp only [hws, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hstep'
    obtain ⟨scr', hscr'_len, hst'⟩ := hstep'
    have hwf' : st'.WF k := bgStepPost_wf h.toBgStepSafe hstep
    have hhdr_len : st.hdr.length = 32 := h.wf.1
    have hM24 : st.hdr.getD HDR_M 0 ≤ 24 := h.hHash.2.2.2.2.2.2.1
    have hmarr_len : st.marr.length = META_STRIDE * dictS k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwb_len : st.wBuf.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have harena_len : st.arena.length = dictArenaMax k :=
      h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcore := bgStepPost_preserves_hdr_core hstep hhdr_len
    have hst'_base : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
        st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
        st'.wg1Buf = st.wg1Buf ∧ st'.wg2Buf = st.wg2Buf := by
      rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hps' : st'.ps = st.ps := by
      unfold DictBigState.ps; rw [hst'_base.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hmus' : st'.mus = st.mus := by
      unfold DictBigState.mus; rw [hst'_base.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhc' : st'.hCoeffs = st.hCoeffs := by
      unfold DictBigState.hCoeffs; rw [hst'_base.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
      unfold DictBigState.hqCoeffs; rw [hst'_base.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hwg1' : st'.wg1 = st.wg1 := by
      unfold DictBigState.wg1; rw [hst'_base.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hwg2' : st'.wg2 = st.wg2 := by
      unfold DictBigState.wg2; rw [hst'_base.2.2.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
    have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhqc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
      fun g1 g2 cap e => by
        unfold poolEntrySecSlot poolEntryZ
        rw [hcore.1, hst'_base.1, hst'_base.2.1, hps',
            hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
            hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
      unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
    have hwbSlot_eq : ∀ g1 g2 cap r, wBufSlot st' g1 g2 cap r = wBufSlot st g1 g2 cap r :=
      fun g1 g2 cap r => by unfold wBufSlot; rw [hslot_eq]; simp [hst']
    have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.poolNext = st.poolNext ∧
        st'.queue = st.queue ∧ st'.qtab = st.qtab ∧ st'.wBuf = st.wBuf ∧
        st'.pow2 = st.pow2 := by simp [hst']
    have hwt3 := h.hWorkTable.2.1 hws
    have hws_slice := h.hWorkSlice (Or.inr (Or.inl hws))
    have hbe_le : (bucketEntries st b).length ≤ k := by
      have hsum := bucketEntries_sum_length h.hLogK
      have hle := Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
      have := h.hPlen; omega
    have hni_be : ni ≤ (bucketEntries st b).length := by
      have hac := h.hBucket_acct b hb; simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
    by_cases hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0
    · -- `pos < ni`: `bgInsertElemPure`
      set pos := st.hdr.getD HDR_WPOS 0
      set e := st.wBuf.getD pos 0
      set ncap := st.hdr.getD HDR_WNEWCAP 0
      set nptr := st.hdr.getD HDR_WNEWPTR 0
      set slot := poolEntrySecSlot st st.wg1 st.wg2 ncap e
      have hslot_lt : slot < 4 * ncap ^ 2 := by
        unfold slot poolEntrySecSlot secSlotVal; exact Nat.mod_lt _ (four_mul_sq_pos hncap1)
      have he_mem : e ∈ bucketEntries st b := by
        have h1 : e ∈ st.wBuf.take ni := by
          rw [show e = st.wBuf[pos]'(by omega) from List.getD_eq_getElem _ 0 (by omega)]
          have hlt' : pos < (st.wBuf.take ni).length := by simp [hwb_len]; omega
          have : (st.wBuf.take ni)[pos]'hlt' = st.wBuf[pos]'(by omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem hlt'
        rw [hwb_full] at h1; exact List.mem_of_mem_drop h1
      obtain ⟨he1, he_le, _⟩ := mem_bucketEntries.mp he_mem
      -- Check whether `arena[nptr + slot] = 0` matches `rem ≠ 0` vs `rem = 0` (when `failed = true`)!
      have hslot_empty_iff : st.arena.getD (nptr + slot) 0 = 0 ↔
          ∀ r < pos, wBufSlot st st.wg1 st.wg2 ncap r ≠ wBufSlot st st.wg1 st.wg2 ncap pos := by
        constructor
        · intro h0 r hr heq
          have hr_mem : st.wBuf.getD r 0 ∈ st.wBuf.take pos := by
            rw [List.getD_eq_getElem _ 0 (by omega)]
            have hlt' : r < (st.wBuf.take pos).length := by simp [hwb_len]; omega
            have : (st.wBuf.take pos)[r]'hlt' = st.wBuf[r]'(by omega) := List.getElem_take
            rw [← this]; exact List.getElem_mem hlt'
          obtain ⟨hr1, _, hra⟩ := hwt3.1 _ hr_mem
          change st.arena.getD (nptr + wBufSlot st st.wg1 st.wg2 ncap r) 0 = st.wBuf.getD r 0 at hra
          rw [heq] at hra; change st.arena.getD (nptr + slot) 0 = st.wBuf.getD r 0 at hra
          omega
        · intro hall
          by_contra hnz
          obtain ⟨x, hx_mem, hx_eq, hx_s⟩ := hwt3.2 slot hslot_lt hnz
          obtain ⟨r, hr_lt, hx_r⟩ := List.mem_iff_getElem.mp hx_mem
          rw [List.getElem_take] at hx_r
          have hr_pos : r < pos := by simp [hwb_len] at hr_lt; omega
          have hxr' : st.wBuf.getD r 0 = x := by rw [List.getD_eq_getElem _ 0 (by omega)]; exact hx_r
          exact hall r hr_pos (by unfold wBufSlot; rw [hxr', hx_s])
      have hlt_hdr : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 := hlt
      by_cases hempty : st.arena.getD (nptr + slot) 0 = 0
      · -- No collision at `pos`: `rem = r + 1`, advance `pos → pos + 1` and write `arena[nptr + slot] := e`
        have hrem_pos : 0 < rem := by
          cases failed with
          | false => obtain ⟨_, _, hrem_eq⟩ := hok_case rfl; omega
          | true =>
            obtain ⟨c, hclt, hfc, hpc, hrem_eq⟩ := hfail_case rfl
            have hne_pc : pos ≠ c := by
              intro heq; subst heq
              obtain ⟨_, _, r, hr, hcol⟩ := (firstCollIdx_spec _ ni).2 pos hfc
              exact (hslot_empty_iff.mp hempty) r hr hcol
            omega
        obtain ⟨r, hr⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
        have hhdr' : st'.hdr = st.hdr.set HDR_WPOS (pos + 1) := by
          rw [hst']; dsimp only [bgInsertPure, bgInsertElemPure]
          simp only [hlt_hdr, ↓reduceIte]
          have hempty' : st.arena.getD (st.hdr.getD HDR_WNEWPTR 0 +
              secSlotVal (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg1)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg2)
                (poolEntryZ st.hdr st.a1s st.a2s st.pool (st.wBuf.getD (st.hdr.getD HDR_WPOS 0) 0))
                (st.hdr.getD HDR_WNEWCAP 0)) 0 = 0 := hempty
          simp only [hempty', ↓reduceIte]; rfl
        have harena' : st'.arena = st.arena.set (nptr + slot) e := by
          rw [hst']; dsimp only [bgInsertPure, bgInsertElemPure]
          simp only [hlt_hdr, ↓reduceIte]
          have hempty' : st.arena.getD (st.hdr.getD HDR_WNEWPTR 0 +
              secSlotVal (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg1)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg2)
                (poolEntryZ st.hdr st.a1s st.a2s st.pool (st.wBuf.getD (st.hdr.getD HDR_WPOS 0) 0))
                (st.hdr.getD HDR_WNEWCAP 0)) 0 = 0 := hempty
          simp only [hempty', ↓reduceIte]; rfl
        have hmarr' : st'.marr = st.marr := by
          rw [hst']; dsimp only [bgInsertPure]; simp only [hlt_hdr, ↓reduceIte]
        have hwk' := h.hWorker.bgStep bw oracle
        have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .insertG b bs oi ni td r failed } := by
          simp [IdealWorker.bgStep, hp, hr]
        rw [hiw_eq] at hwk' ⊢
        have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
          unfold inActiveQ; dsimp only
          rw [hbh_eq, hbe_eq, hmarr', hhdr', inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hws]; simp
        have hws3' : st'.hdr.getD HDR_WSTATE 0 = 3 := by
          rw [hhdr', inv_getD_set_ne (by decide)]; exact hws
        refine ⟨hwf', h.hk, h.hmem_w,
          by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hfb,
          hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
          hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
          hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
          hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
          hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
          by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
             exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
          by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
          hst'_rest.2.2.2.2.2.2.symm ▸ h.hPow2,
          hwk',
          by rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hQHead_le,
          by rw [hhdr', inv_getD_set_ne (by decide)]
             have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
          by rw [hst'_rest.2.2.2.1, hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
             exact h.hQueue_eq,
          hmarr'.symm ▸ h.hMeta_inst, hmarr'.symm ▸ h.hMeta_cap,
          hmarr'.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
          hmarr'.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
          hmarr'.symm ▸ h.hMeta_pend, hmarr'.symm ▸ h.hMeta_inQ,
          fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
          fun j hj => by rw [hst'_rest.2.2.1, hmarr', hbe_eq]; exact h.hChain j hj,
          fun j hj => by rw [hmarr', hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
          ?_,
          by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hArena_eq,
          h.hArena_le,
          fun idx hidx => by
            dsimp only at hidx
            have h1 : nptr + 4 * ncap ^ 2 ≤ iw.arenaUsed := hws_slice.1
            rw [harena', inv_getD_set_ne (by omega)]
            exact h.hArena_tail_zero idx hidx,
          hmarr'.symm ▸ h.hSlices_in, hmarr'.symm ▸ h.hSlices_disj,
          fun _ => by
            dsimp only
            rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hmarr']
            exact hws_slice,
          fun j hj ha hnot => by
            rw [hmarr', harena']
            have hne_idx : ∀ j0 < 4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2,
                nptr + slot ≠ st.marr.getD (META_STRIDE * j + 4) 0 + j0 := by
              intro j0 hj0
              rcases (hws_slice.2 j hj).2 ha with hdisj | ⟨rfl, hissw1', hnptr_eq, hncap_eq⟩
              · exact hdisj.ne hslot_lt hj0
              · exfalso; apply hnot
                rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                    inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hmarr']
                exact ⟨rfl, hissw1', Or.inl ⟨Or.inl hws, hnptr_eq⟩⟩
            intro j0 hj0
            rw [inv_getD_set_ne (hne_idx j0 hj0)]
            exact h.hAltZero j hj ha (by
              intro ⟨h1, h2, h3⟩; apply hnot
              rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                  inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hmarr']
              exact ⟨h1, h2, h3⟩) j0 hj0,
          fun j hj hne => by
            rw [hmarr'] at hne ⊢
            have hcap1 : 1 ≤ st.marr.getD (META_STRIDE * j + 1) 0 := by omega
            have hdisj := (hws_slice.2 j hj).1 hne
            have hct := (h.hCurTable j hj hne).set_disj (idx := nptr + slot) (v := e)
              (by rcases hdisj with h1 | h2 <;> [left; right] <;> omega) hcap1
            have hie : installedEntries st' j = installedEntries st j := by
              unfold installedEntries; rw [hbe_eq, hmarr']
            rw [hie, hcore.2.2.2.2.2.2.2.2.2.1, harena']
            unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
          ⟨by rw [hws3']; omega,
           fun _ => by
             rw [hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
                 inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                 hst'_rest.2.2.2.2.2.1, hwg1', hwg2', harena',
                 list_take_succ_of_lt (by omega)]
             have hins := hwt3.insert_elem hncap1 he1 he_le
               (by have := hws_slice.1; have := h.hArena_le; omega) hempty
             unfold ArenaHolds at hins ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hins,
           by rw [hws3']; omega, by rw [hws3']; omega⟩,
          fun bQ hbQ j hj hnz => by
            rw [hst'_rest.2.2.2.2.1] at hnz
            have r := h.hQTab_sound bQ hbQ j hj hnz
            rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
            exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
          hst'_rest.2.2.2.2.1.symm ▸ h.hQTab_nodup,
          fun x hx => by
            rw [hst'_rest.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩
        · dsimp only
          rw [hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), hmarr', hst'_rest.2.2.2.2.2.1, hwg1', hwg2', hps']
          have hsnap_b : activeSnap st' b = activeSnap st b := by
            unfold activeSnap; rw [hbe_eq, hmarr']
          have hfc_eq : firstCollIdx (wBufSlot st' st.wg1 st.wg2 ncap) ni =
              firstCollIdx (wBufSlot st st.wg1 st.wg2 ncap) ni := by
            congr 1; funext i; exact hwbSlot_eq _ _ _ i
          rw [hsnap_b, hfc_eq]
          refine ⟨hws, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
            hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
            hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, ?_, ?_⟩
          · intro hnf; obtain ⟨hfc, hpl, hreq⟩ := hok_case hnf; exact ⟨hfc, by omega, by omega⟩
          · intro hf
            obtain ⟨c, hclt, hfc, hpc, hreq⟩ := hfail_case hf
            exact ⟨c, hclt, hfc, by omega, by omega⟩
      · -- Collision at `pos`! Must have `failed = true`, `pos = c`, `rem = 0` -> enter `CLEAR_G` (`wState = 4`)
        have hcol_ex : ∃ r < pos, wBufSlot st st.wg1 st.wg2 ncap r = wBufSlot st st.wg1 st.wg2 ncap pos := by
          by_contra hnone; push Not at hnone; exact hempty (hslot_empty_iff.mpr hnone)
        have hfailed_true : failed = true := by
          cases failed with
          | true => rfl
          | false =>
            obtain ⟨hfc, _, _⟩ := hok_case rfl
            obtain ⟨r, hr, heq⟩ := hcol_ex
            exact absurd heq ((firstCollIdx_spec _ ni).1 hfc r pos hr (by omega))
        obtain ⟨c, hclt, hfc, hpc, hrem_eq⟩ := hfail_case hfailed_true
        have hpos_c : pos = c := by
          by_contra hne
          have hlt_c : pos < c := by omega
          obtain ⟨r, hr, heq⟩ := hcol_ex
          exact absurd heq (((firstCollIdx_spec _ ni).2 c hfc).2.1 r pos hr hlt_c)
        have hrem0 : rem = 0 := by omega
        have hhdr' : st'.hdr = ((st.hdr.set HDR_WCOLL pos).set HDR_WPOS 0).set HDR_WSTATE 4 := by
          rw [hst']; dsimp only [bgInsertPure, bgInsertElemPure]
          simp only [hlt_hdr, ↓reduceIte]
          have hempty' : ¬ st.arena.getD (st.hdr.getD HDR_WNEWPTR 0 +
              secSlotVal (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg1)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg2)
                (poolEntryZ st.hdr st.a1s st.a2s st.pool (st.wBuf.getD (st.hdr.getD HDR_WPOS 0) 0))
                (st.hdr.getD HDR_WNEWCAP 0)) 0 = 0 := hempty
          simp only [hempty', ↓reduceIte]; rfl
        have harena' : st'.arena = st.arena := by
          rw [hst']; dsimp only [bgInsertPure, bgInsertElemPure]
          simp only [hlt_hdr, ↓reduceIte]
          have hempty' : ¬ st.arena.getD (st.hdr.getD HDR_WNEWPTR 0 +
              secSlotVal (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg1)
                (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg2)
                (poolEntryZ st.hdr st.a1s st.a2s st.pool (st.wBuf.getD (st.hdr.getD HDR_WPOS 0) 0))
                (st.hdr.getD HDR_WNEWCAP 0)) 0 = 0 := hempty
          simp only [hempty', ↓reduceIte]
        have hmarr' : st'.marr = st.marr := by
          rw [hst']; dsimp only [bgInsertPure]; simp only [hlt_hdr, ↓reduceIte]
        have hhdr_unch : ∀ idx, idx ≠ HDR_WCOLL → idx ≠ HDR_WPOS → idx ≠ HDR_WSTATE →
            st'.hdr.getD idx 0 = st.hdr.getD idx 0 := fun idx h1 h2 h3 => by
          rw [hhdr', inv_getD_set_ne (Ne.symm h3), inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
        have hws4 : st'.hdr.getD HDR_WSTATE 0 = 4 := by
          rw [hhdr']; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
        have hpos0 : st'.hdr.getD HDR_WPOS 0 = 0 := by
          rw [hhdr', inv_getD_set_ne (by decide)]
          exact inv_getD_set_self (by simp [hhdr_len, HDR_WPOS])
        have hcoll_eq : st'.hdr.getD HDR_WCOLL 0 = pos := by
          rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
          exact inv_getD_set_self (by simp [hhdr_len, HDR_WCOLL])
        have hwk' := h.hWorker.bgStep bw oracle
        have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .clearG b bs oi ni td ni } := by
          simp [IdealWorker.bgStep, hp, hrem0, hfailed_true]
        rw [hiw_eq] at hwk' ⊢
        have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
          unfold inActiveQ; dsimp only
          rw [hbh_eq, hbe_eq, hmarr', hws, hws4,
              hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
              hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide)]; simp
        refine ⟨hwf', h.hk, h.hmem_w,
          (hhdr_unch HDR_FALLBACK (by decide) (by decide) (by decide)).trans h.hfb,
          hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
          hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
          hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
          hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
          hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
          by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
             exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
          by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
          hst'_rest.2.2.2.2.2.2.symm ▸ h.hPow2,
          hwk',
          by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide),
                 hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide)]; exact h.hQHead_le,
          by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide)]
             have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
          by rw [hst'_rest.2.2.2.1, hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide),
                 hhdr_unch HDR_QTAIL (by decide) (by decide) (by decide)]; exact h.hQueue_eq,
          hmarr'.symm ▸ h.hMeta_inst, hmarr'.symm ▸ h.hMeta_cap,
          hmarr'.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
          hmarr'.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
          hmarr'.symm ▸ h.hMeta_pend, hmarr'.symm ▸ h.hMeta_inQ,
          fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
          fun j hj => by rw [hst'_rest.2.2.1, hmarr', hbe_eq]; exact h.hChain j hj,
          fun j hj => by rw [hmarr', hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
          ?_,
          by rw [hhdr_unch HDR_ARENA (by decide) (by decide) (by decide)]; exact h.hArena_eq,
          h.hArena_le, harena'.symm ▸ h.hArena_tail_zero,
          hmarr'.symm ▸ h.hSlices_in, hmarr'.symm ▸ h.hSlices_disj,
          fun _ => by
            dsimp only
            rw [hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
                hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
                hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
                hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide), hmarr']
            exact hws_slice,
          fun j hj ha hnot => by
            rw [hmarr', harena']
            exact h.hAltZero j hj ha (fun ⟨h1, h2, h3⟩ => hnot ⟨by
              rw [hhdr_unch HDR_WBKT (by decide) (by decide) (by decide)]; exact h1, by
              rw [hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide)]; exact h2,
              by
                rcases h3 with ⟨_, hnptr_eq⟩ | h5
                · left
                  refine ⟨Or.inr hws4, ?_⟩
                  rw [hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide), hmarr']
                  exact hnptr_eq
                · omega⟩),
          fun j hj hne => by
            rw [hmarr'] at hne ⊢
            have hie : installedEntries st' j = installedEntries st j := by
              unfold installedEntries; rw [hbe_eq, hmarr']
            rw [hie, hcore.2.2.2.2.2.2.2.2.2.1, harena']
            have hct := h.hCurTable j hj hne
            unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
          ⟨by rw [hws4]; omega, by rw [hws4]; omega,
           fun _ => by
             rw [hpos0, hcoll_eq, List.drop_zero, harena', hst'_rest.2.2.2.2.2.1, hwg1', hwg2',
                 hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
                 hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide)]
             unfold ArenaHolds at hwt3 ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hwt3,
           by rw [hws4]; omega⟩,
          fun bQ hbQ j hj hnz => by
            rw [hst'_rest.2.2.2.2.1] at hnz
            have r := h.hQTab_sound bQ hbQ j hj hnz
            rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
            exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
          hst'_rest.2.2.2.2.1.symm ▸ h.hQTab_nodup,
          fun x hx => by
            rw [hst'_rest.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩
        · dsimp only
          rw [hws4, hpos0, hcoll_eq, hmarr', hst'_rest.2.2.2.2.2.1, hwg1', hwg2', hps',
              hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
              hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide),
              hhdr_unch HDR_WOLDINST (by decide) (by decide) (by decide),
              hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide),
              hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
              hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide)]
          have hsnap_b : activeSnap st' b = activeSnap st b := by
            unfold activeSnap; rw [hbe_eq, hmarr']
          rw [hsnap_b]
          exact ⟨rfl, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
            hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
            hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, by omega, Nat.zero_le _, by omega⟩
    · exact bgStep_insert_install_preserves bw oracle h hws hp hstep hlt

/-- Phase 4 (`CLEAR_G`): `bgStepClear` matches `IdealWorker.bgStep` in phase `.clearG`. -/
theorem bgStep_clear_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 4)
    (hstep : BgStepPost st st') :
    BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | idle | copy _ _ _ _ | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | commit _ _ _ =>
    rw [hp] at hph; omega
  | clearG b bs oi ni td rem =>
    rw [hp] at hph
    obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
      hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
      hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, hcoll_lt, hpos_le, hrem_eq⟩ := hph
    have hstep' := hstep
    unfold BgStepPost at hstep'; dsimp only at hstep'
    simp only [hws, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hstep'
    obtain ⟨scr', _, hst'⟩ := hstep'
    have hwf' : st'.WF k := bgStepPost_wf h.toBgStepSafe hstep
    have hhdr_len : st.hdr.length = 32 := h.wf.1
    have hwb_len : st.wBuf.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have harena_len : st.arena.length = dictArenaMax k :=
      h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcore := bgStepPost_preserves_hdr_core hstep hhdr_len
    have hst'_base : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
        st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
        st'.wg1Buf = st.wg1Buf ∧ st'.wg2Buf = st.wg2Buf := by
      rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hps' : st'.ps = st.ps := by
      unfold DictBigState.ps; rw [hst'_base.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hmus' : st'.mus = st.mus := by
      unfold DictBigState.mus; rw [hst'_base.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhc' : st'.hCoeffs = st.hCoeffs := by
      unfold DictBigState.hCoeffs; rw [hst'_base.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
      unfold DictBigState.hqCoeffs; rw [hst'_base.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hwg1' : st'.wg1 = st.wg1 := by
      unfold DictBigState.wg1; rw [hst'_base.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hwg2' : st'.wg2 = st.wg2 := by
      unfold DictBigState.wg2; rw [hst'_base.2.2.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
    have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
      rw [hcore.1, hst'_base.1, hst'_base.2.1, hps', hhqc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e = poolEntrySecSlot st g1 g2 cap e :=
      fun g1 g2 cap e => by
        unfold poolEntrySecSlot poolEntryZ
        rw [hcore.1, hst'_base.1, hst'_base.2.1, hps',
            hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
            hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
      unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
    have hsnap_eq : ∀ j, activeSnap st' j = activeSnap st j := fun j => by
      unfold activeSnap; rw [hbe_eq]; simp [hst']
    have hinst_eq : ∀ j, installedEntries st' j = installedEntries st j := fun j => by
      unfold installedEntries; rw [hbe_eq]; simp [hst']
    have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.poolNext = st.poolNext ∧
        st'.marr = st.marr ∧ st'.queue = st.queue ∧ st'.qtab = st.qtab ∧
        st'.wBuf = st.wBuf ∧ st'.pow2 = st.pow2 := by simp [hst']
    have hwt4 := h.hWorkTable.2.2.1 hws
    have hws_slice := h.hWorkSlice (Or.inr (Or.inr hws))
    have hbe_le : (bucketEntries st b).length ≤ k := by
      have hsum := bucketEntries_sum_length h.hLogK
      have hle := Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
      have := h.hPlen; omega
    have hni_be : ni ≤ (bucketEntries st b).length := by
      have hac := h.hBucket_acct b hb; simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
    by_cases hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0
    · -- `pos < ni`: `rem = r + 1`
      obtain ⟨r, hr⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
      set pos := st.hdr.getD HDR_WPOS 0
      set coll := st.hdr.getD HDR_WCOLL 0
      set ncap := st.hdr.getD HDR_WNEWCAP 0
      set nptr := st.hdr.getD HDR_WNEWPTR 0
      have hlt_hdr : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 := hlt
      have hhdr' : st'.hdr = st.hdr.set HDR_WPOS (pos + 1) := by
        rw [hst']; dsimp only [bgClearPure]; simp only [hlt_hdr, ↓reduceIte]; split_ifs <;> rfl
      have hws4' : st'.hdr.getD HDR_WSTATE 0 = 4 := by
        rw [hhdr', inv_getD_set_ne (by decide)]; exact hws
      have hwk' := h.hWorker.bgStep bw oracle
      have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .clearG b bs oi ni td r } := by
        simp [IdealWorker.bgStep, hp, hr]
      rw [hiw_eq] at hwk' ⊢
      have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
        unfold inActiveQ; dsimp only
        rw [hbh_eq, hbe_eq, hst'_rest.2.2.2.1, hws4', hws, hhdr',
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; simp
      -- Unified arena properties whether `pos < coll` or `coll ≤ pos`
      have harena_disj : ∀ idx, (idx < nptr ∨ nptr + 4 * ncap ^ 2 ≤ idx) →
          st'.arena.getD idx 0 = st.arena.getD idx 0 := by
        intro idx hdisj
        rw [hst']; dsimp only [bgClearPure]; simp only [hlt_hdr, ↓reduceIte]
        split_ifs with hpc
        · have hsl : secSlotVal (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps)
              (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg1)
              (Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.wg2)
              (poolEntryZ st.hdr st.a1s st.a2s st.pool (st.wBuf.getD (st.hdr.getD HDR_WPOS 0) 0))
              (st.hdr.getD HDR_WNEWCAP 0) < 4 * ncap ^ 2 := by
            unfold secSlotVal; exact Nat.mod_lt _ (four_mul_sq_pos hncap1)
          exact inv_getD_set_ne (by rcases hdisj with h1 | h2 <;> omega)
        · rfl
      have hwt4' : ArenaHolds st st'.arena nptr ncap st.wg1 st.wg2 ((st.wBuf.take coll).drop (pos + 1)) := by
        rw [hst']; dsimp only [bgClearPure]; simp only [hlt_hdr, ↓reduceIte]
        split_ifs with hpc
        · have hnd : ((st.wBuf.take coll).drop pos).Nodup :=
            (wBuf_take_nodup hwb_full (by omega)).drop
          have hdrop : (st.wBuf.take coll).drop pos =
              st.wBuf.getD pos 0 :: (st.wBuf.take coll).drop (pos + 1) := by
            rw [list_drop_eq_cons_getD (by simp [hwb_len]; omega)]
            congr 1
            rw [List.getD_eq_getElem _ 0 (by simp [hwb_len]; omega), List.getElem_take,
                List.getD_eq_getElem _ 0 (by omega)]
          rw [hdrop] at hwt4 hnd
          exact hwt4.clear_head (List.nodup_cons.mp hnd).1 (by have := hws_slice.1; have := h.hArena_le; omega)
        · have h1 : (st.wBuf.take coll).drop pos = [] :=
            List.drop_eq_nil_of_le (by simp [hwb_len]; omega)
          have h2 : (st.wBuf.take coll).drop (pos + 1) = [] :=
            List.drop_eq_nil_of_le (by simp [hwb_len]; omega)
          rw [h1] at hwt4; rw [h2]; exact hwt4
      refine ⟨hwf', h.hk, h.hmem_w,
        by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hfb,
        hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
        hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
        hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
        hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
        by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
           exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
        by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
        hst'_rest.2.2.2.2.2.2.2.symm ▸ h.hPow2,
        hwk',
        by rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hQHead_le,
        by rw [hhdr', inv_getD_set_ne (by decide)]
           have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
        by rw [hst'_rest.2.2.2.2.1, hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
           exact h.hQueue_eq,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_inst, hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_pend, hst'_rest.2.2.2.1.symm ▸ h.hMeta_inQ,
        fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
        fun j hj => by rw [hst'_rest.2.2.1, hst'_rest.2.2.2.1, hbe_eq]; exact h.hChain j hj,
        fun j hj => by rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
        ?_,
        by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hArena_eq,
        h.hArena_le,
        fun idx hidx => by
          dsimp only at hidx
          have h1 : nptr + 4 * ncap ^ 2 ≤ iw.arenaUsed := hws_slice.1
          have h2 := h.hArena_le
          rw [harena_disj idx (Or.inr (by omega))]
          exact h.hArena_tail_zero idx hidx,
        hst'_rest.2.2.2.1.symm ▸ h.hSlices_in, hst'_rest.2.2.2.1.symm ▸ h.hSlices_disj,
        fun _ => by
          dsimp only
          rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hst'_rest.2.2.2.1]
          exact hws_slice,
        fun j hj ha hnot j0 hj0 => by
          rw [hst'_rest.2.2.2.1] at hj0 ⊢
          rcases (hws_slice.2 j hj).2 ha with hdisj | ⟨rfl, hissw1', hnptr_eq, _⟩
          · rw [harena_disj _ (by rcases hdisj with h1 | h2 <;> [right; left] <;> omega)]
            exact h.hAltZero j hj ha (fun ⟨h1, h2, h3⟩ => hnot ⟨by
              rw [hhdr', inv_getD_set_ne (by decide)]; exact h1, by
              rw [hhdr', inv_getD_set_ne (by decide)]; exact h2, by
              rcases h3 with ⟨_, hnptr_eq⟩ | h5
              · left
                refine ⟨Or.inr hws4', ?_⟩
                rw [hhdr', inv_getD_set_ne (by decide), hst'_rest.2.2.2.1]
                exact hnptr_eq
              · omega⟩) j0 hj0
          · exfalso; apply hnot
            rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hst'_rest.2.2.2.1]
            exact ⟨rfl, hissw1', Or.inl ⟨Or.inr hws, hnptr_eq⟩⟩,
        fun j hj hne => by
          rw [hst'_rest.2.2.2.1] at hne ⊢
          have hdisj := (hws_slice.2 j hj).1 hne
          have hct := h.hCurTable j hj hne
          rw [hcore.2.2.2.2.2.2.2.2.2.1, hinst_eq]
          refine ⟨fun x hx => ?_, fun j0 hj0 hnz => ?_⟩
          · obtain ⟨hx1, hx2, hxa⟩ := hct.1 x hx
            have hsl : poolEntrySecSlot st (metaG1 st.marr j (st.hdr.getD HDR_M 0))
                (metaG2 st.marr j (st.hdr.getD HDR_M 0)) (st.marr.getD (META_STRIDE * j + 1) 0) x <
                4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2 := by
              unfold poolEntrySecSlot secSlotVal
              have hcap1 : 1 ≤ st.marr.getD (META_STRIDE * j + 1) 0 := by omega
              exact Nat.mod_lt _ (four_mul_sq_pos hcap1)
            rw [hcore.2.2.2.2.1, hslot_eq, harena_disj _ (by rcases hdisj with h1 | h2 <;> [right; left] <;> omega)]
            exact ⟨hx1, hx2, hxa⟩
          · rw [harena_disj _ (by rcases hdisj with h1 | h2 <;> [right; left] <;> omega)] at hnz ⊢
            obtain ⟨x, hx, hxeq, hxs⟩ := hct.2 j0 hj0 hnz
            exact ⟨x, hx, hxeq, by rw [hslot_eq]; exact hxs⟩,
        ⟨by rw [hws4']; omega, by rw [hws4']; omega,
         fun _ => by
           rw [hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
               inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
               inv_getD_set_ne (by decide), hst'_rest.2.2.2.2.2.2.1, hwg1', hwg2']
           unfold ArenaHolds at hwt4' ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hwt4',
         by rw [hws4']; omega⟩,
        fun bQ hbQ j hj hnz => by
          rw [hst'_rest.2.2.2.2.2.1] at hnz
          have r := h.hQTab_sound bQ hbQ j hj hnz
          rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
          exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
        hst'_rest.2.2.2.2.2.1.symm ▸ h.hQTab_nodup,
        fun x hx => by
          rw [hst'_rest.2.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩
      · dsimp only
        rw [hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
            hst'_rest.2.2.2.1, hst'_rest.2.2.2.2.2.2.1, hsnap_eq, hwg1', hwg2', hps']
        exact ⟨hws, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
          hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp,
          hwg1_lim, hwg2_lim, hwg1_P, hwg2_P, hcoll_lt, by omega, by omega⟩
    · -- `pos = ni`, `rem = 0`: return to `PICK_G` (`wState = 2`), workSlice is now all-zero!
      have hrem0 : rem = 0 := by omega
      have hpos_eq : st.hdr.getD HDR_WPOS 0 = ni := by omega
      have hhdr' : st'.hdr = st.hdr.set HDR_WSTATE 2 := by
        rw [hst']; dsimp only [bgClearPure]; simp only [hlt, ↓reduceIte]
      have harena' : st'.arena = st.arena := by
        rw [hst']; dsimp only [bgClearPure]; simp only [hlt, ↓reduceIte]
      have hws2 : st'.hdr.getD HDR_WSTATE 0 = 2 := by
        rw [hhdr']; exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
      have hwork_zero : ∀ j < 4 * (st.hdr.getD HDR_WNEWCAP 0) ^ 2,
          st.arena.getD (st.hdr.getD HDR_WNEWPTR 0 + j) 0 = 0 := by
        have hnil : (st.wBuf.take (st.hdr.getD HDR_WCOLL 0)).drop (st.hdr.getD HDR_WPOS 0) = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
        rw [hnil, arenaHolds_nil_iff] at hwt4
        exact hwt4
      have hwk' := h.hWorker.bgStep bw oracle
      have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .pickG b bs oi ni td } := by
        simp [IdealWorker.bgStep, hp, hrem0]
      rw [hiw_eq] at hwk' ⊢
      have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
        unfold inActiveQ; dsimp only
        rw [hbh_eq, hbe_eq, hst'_rest.2.2.2.1, hws2, hws, hhdr',
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; simp
      refine ⟨hwf', h.hk, h.hmem_w,
        by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hfb,
        hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
        hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
        hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
        hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
        by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
           exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
             hcore.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
        by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
        hst'_rest.2.2.2.2.2.2.2.symm ▸ h.hPow2,
        hwk',
        by rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hQHead_le,
        by rw [hhdr', inv_getD_set_ne (by decide)]
           have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
        by rw [hst'_rest.2.2.2.2.1, hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
           exact h.hQueue_eq,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_inst, hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
        hst'_rest.2.2.2.1.symm ▸ h.hMeta_pend, hst'_rest.2.2.2.1.symm ▸ h.hMeta_inQ,
        fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
        fun j hj => by rw [hst'_rest.2.2.1, hst'_rest.2.2.2.1, hbe_eq]; exact h.hChain j hj,
        fun j hj => by rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
        ?_,
        by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hArena_eq,
        h.hArena_le, harena'.symm ▸ h.hArena_tail_zero,
        hst'_rest.2.2.2.1.symm ▸ h.hSlices_in, hst'_rest.2.2.2.1.symm ▸ h.hSlices_disj,
        fun _ => by
          dsimp only
          rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hst'_rest.2.2.2.1]
          exact hws_slice,
        fun j hj ha _ j0 hj0 => by
          rw [hst'_rest.2.2.2.1] at hj0 ⊢
          rw [harena']
          rcases (hws_slice.2 j hj).2 ha with hdisj | ⟨rfl, hissw1', hnptr_eq, hncap_eq⟩
          · have hne_ptr : st.hdr.getD HDR_WNEWPTR 0 ≠ st.marr.getD (META_STRIDE * j + 4) 0 := by
              have hcap_pos : 0 < 4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2 := by omega
              have hncap_pos : 0 < 4 * (st.hdr.getD HDR_WNEWCAP 0) ^ 2 := four_mul_sq_pos hncap1
              rcases hdisj with h1 | h2 <;> omega
            exact h.hAltZero j hj ha (fun ⟨_, _, h3⟩ => by
              rcases h3 with ⟨_, hnptr_eq⟩ | h5
              · exact hne_ptr hnptr_eq
              · omega) j0 hj0
          · rw [← hnptr_eq]; exact hwork_zero j0 (by rw [hncap_eq]; exact hj0),
        fun j hj hne => by
          rw [hst'_rest.2.2.2.1] at hne ⊢
          rw [hcore.2.2.2.2.2.2.2.2.2.1, harena', hinst_eq]
          have hct := h.hCurTable j hj hne
          unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
        ⟨fun _ => by
          rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), harena']
          exact hwork_zero,
         by rw [hws2]; omega, by rw [hws2]; omega, by rw [hws2]; omega⟩,
        fun bQ hbQ j hj hnz => by
          rw [hst'_rest.2.2.2.2.2.1] at hnz
          have r := h.hQTab_sound bQ hbQ j hj hnz
          rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.1, hbq_eq]
          exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
        hst'_rest.2.2.2.2.2.1.symm ▸ h.hQTab_nodup,
        fun x hx => by
          rw [hst'_rest.2.2.2.2.2.1, hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩
      · dsimp only
        rw [hws2, hst'_rest.2.2.2.1, hst'_rest.2.2.2.2.2.2.1, hsnap_eq, hhdr',
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
            inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
        exact ⟨rfl, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_full,
          hncap1, hncap_le, hncap_np2, hissw01, hissw0_iff, hissw1_imp⟩

/-! ### 4f. Phase 5 (`COMMIT`) preservation -/

private theorem bgStep_commit_oldClr_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    {b bs rem : ℕ} (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 5)
    (hp : iw.phase = .commit b bs rem) (hstep : BgStepPost st st')
    (hlt : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0)
    (hlt_bs : ¬ st.hdr.getD HDR_WPOS 0 < bs) :
    st'.hdr.getD HDR_FALLBACK 0 = 0 ∧ BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hwf' := bgStepPost_wf h.toBgStepSafe hstep
  have hcore := bgStepPost_preserves_hdr_core hstep h.wf.1
  have hph := h.hPhase
  dsimp only at hph
  rw [hp] at hph
  obtain ⟨_, hb, hbkt, hbs, hbs1, hni_eq, hni_inst, hpos_le, hrem_eq, hwb_full,
    hissw01, hissw_imp⟩ := hph
  have hhdr_len : st.hdr.length = 32 := h.wf.1
  have hwb_len : st.wBuf.length = k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_len : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmarr_len : st.marr.length = META_STRIDE * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harena_len : st.arena.length = dictArenaMax k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqtab_len : st.qtab.length = dictBQ * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst' : ∃ scr', scr'.length = 815 ∧
      let r := bgCommitPure st.hdr st.a1s st.a2s st.ps st.hqCoeffs
        st.woldg1 st.woldg2 st.pool st.marr st.queue st.qtab st.wBuf st.arena
      st' = { st with hdr := r.1, scr := scr', marr := r.2.1, queue := r.2.2.1,
                      qtab := r.2.2.2.1, arena := r.2.2.2.2 } := by
    unfold BgStepPost at hstep; dsimp only at hstep; simp only [hws, ↓reduceIte] at hstep
    exact hstep
  obtain ⟨scr', hscr', hst'⟩ := hst'
  have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
      st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
      st'.pool = st.pool ∧ st'.poolNext = st.poolNext ∧ st'.wBuf = st.wBuf ∧
      st'.pow2 = st.pow2 ∧ st'.woldg1Buf = st.woldg1Buf ∧ st'.woldg2Buf = st.woldg2Buf := by
    rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwoldg1' : st'.woldg1 = st.woldg1 := by
    unfold DictBigState.woldg1; rw [hst'_rest.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hwoldg2' : st'.woldg2 = st.woldg2 := by
    unfold DictBigState.woldg2; rw [hst'_rest.2.2.2.2.2.2.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
  have hps' : st'.ps = st.ps := by
    unfold DictBigState.ps; rw [hst'_rest.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hmus' : st'.mus = st.mus := by
    unfold DictBigState.mus; rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hhc' : st'.hCoeffs = st.hCoeffs := by
    unfold DictBigState.hCoeffs; rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
    unfold DictBigState.hqCoeffs; rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
    unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
    rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps', hhc',
        hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
    unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
    rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps', hhqc',
        hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e =
      poolEntrySecSlot st g1 g2 cap e := fun g1 g2 cap e => by
    unfold poolEntrySecSlot poolEntryZ
    rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps',
        hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
    unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
  have hwt5_all := h.hWorkTable
  obtain ⟨_, _, _, hwt5_f⟩ := hwt5_all
  have hwt5 := hwt5_f hws
  set pos := st.hdr.getD HDR_WPOS 0
  set ni := st.hdr.getD HDR_WNEWINST 0
  have hsnap_len : (activeSnap st b).length = ni := by
    unfold activeSnap
    have hac := h.hBucket_acct b hb
    simp only [bucketAccounted, hp] at hac
    have hpend := h.hMeta_pend b hb
    rw [List.length_drop, hpend, ← hac, ← hni_inst]; omega
  have hni_le_wb : ni ≤ st.wBuf.length := by
    have hlen := congrArg List.length hwb_full
    rw [List.length_take, hsnap_len] at hlen; omega
  have hwb_nodup : (st.wBuf.take ni).Nodup := by
    rw [hwb_full]; unfold activeSnap; exact (bucketEntries_nodup st b).drop
  obtain ⟨r, hr⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  have hwk' := h.hWorker.bgStep bw oracle
  have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .commit b bs r } := by
    simp [IdealWorker.bgStep, hp, hr]
  rw [hiw_eq] at hwk' ⊢
  have hlt_bs' : ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WBATCH 0 := by rw [hbs]; omega
  have hhdr' : st'.hdr = st.hdr.set HDR_WPOS (pos + 1) := by
    rw [hst']; dsimp only [bgCommitPure, bgCommitOldClrPure]
    simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
      hlt_bs', ↓reduceIte]
    split_ifs <;> rfl
  have hmarr' : st'.marr = st.marr := by
    rw [hst']; dsimp only [bgCommitPure]
    simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
      hlt_bs', ↓reduceIte]
  have hqueue' : st'.queue = st.queue := by
    rw [hst']; dsimp only [bgCommitPure]
    simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
      hlt_bs', ↓reduceIte]
  have hqtab' : st'.qtab = st.qtab := by
    rw [hst']; dsimp only [bgCommitPure]
    simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
      hlt_bs', ↓reduceIte]
  have hws5' : st'.hdr.getD HDR_WSTATE 0 = 5 := by
    rw [hhdr', inv_getD_set_ne (by decide)]; exact hws
  have hfb' : st'.hdr.getD HDR_FALLBACK 0 = 0 := by
    rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hfb
  have hsnap_eq : activeSnap st' b = activeSnap st b := by
    unfold activeSnap; rw [hbe_eq, hmarr']
  have hinst_eq : ∀ j, installedEntries st' j = installedEntries st j := fun j => by
    unfold installedEntries; rw [hbe_eq, hmarr']
  have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
    unfold inActiveQ; dsimp only
    rw [hbh_eq, hbe_eq, hmarr', hst'_rest.2.2.2.2.2.2.2.2.1, hws5', hws,
        hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
        inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hbs]
    have hnil1 : (st.wBuf.take bs).drop pos = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    have hnil2 : (st.wBuf.take bs).drop (pos + 1) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [hnil1, hnil2]
  -- Handle `arena'` uniformly for `issw = 1` vs `issw = 0`
  have harena_props :
      (∀ idx, iw.arenaUsed ≤ idx → st'.arena.getD idx 0 = 0) ∧
      (∀ j < dictS k, (iw.buckets j).hasAlt = true →
        ¬ (j = b ∧ st.hdr.getD HDR_WISSWAP 0 = 1) →
        ∀ j0 < 4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2,
          st'.arena.getD (st.marr.getD (META_STRIDE * j + 4) 0 + j0) 0 = 0) ∧
      (∀ j < dictS k, st.marr.getD (META_STRIDE * j + 1) 0 ≠ 0 →
        ArenaHolds st st'.arena (st.marr.getD (META_STRIDE * j + 2) 0)
          (st.marr.getD (META_STRIDE * j + 1) 0)
          (metaG1 st.marr j (st.hdr.getD HDR_M 0)) (metaG2 st.marr j (st.hdr.getD HDR_M 0))
          (installedEntries st j)) ∧
      (st.hdr.getD HDR_WISSWAP 0 = 1 →
        ArenaHolds st st'.arena (st.hdr.getD HDR_WOLDPTR 0) (st.hdr.getD HDR_WOLDCAP 0)
          st.woldg1 st.woldg2 ((st.wBuf.take ni).drop (max (pos + 1) bs))) := by
    rcases hissw01 with hissw0 | hissw1
    · have harena' : st'.arena = st.arena := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitOldClrPure]
        simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hlt_bs', hissw0, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [harena']
      refine ⟨h.hArena_tail_zero, fun j hj ha _ =>
        h.hAltZero j hj ha (fun ⟨_, h2, _⟩ => by omega),
        h.hCurTable, fun h1 => by omega⟩
    · obtain ⟨_, _, _, _, hocap1, _, hocap_eq, hhasAlt_b, haptr_eq⟩ := hissw_imp hissw1
      set optr := st.hdr.getD HDR_WOLDPTR 0
      set ocap := st.hdr.getD HDR_WOLDCAP 0
      set e := st.wBuf.getD pos 0
      set slot := poolEntrySecSlot st st.woldg1 st.woldg2 ocap e
      have harena' : st'.arena = st.arena.set (optr + slot) 0 := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitOldClrPure]
        simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hlt_bs', hissw1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
        rfl
      have hslot_lt : slot < 4 * ocap ^ 2 := by
        unfold slot poolEntrySecSlot secSlotVal; exact Nat.mod_lt _ (four_mul_sq_pos hocap1)
      have hoptr_in : optr + 4 * ocap ^ 2 ≤ iw.arenaUsed := by
        have hsi := (h.hSlices_in b hb).2 hhasAlt_b
        rw [haptr_eq, ← hocap_eq] at hsi; exact hsi.1
      have hdrop_cons : (st.wBuf.take ni).drop pos = e :: (st.wBuf.take ni).drop (pos + 1) := by
        have h1 := list_drop_eq_cons_getD (xs := st.wBuf.take ni) (m := pos)
          (by rw [List.length_take]; omega)
        have h2 : (st.wBuf.take ni).getD pos 0 = e := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
          exact (List.getD_eq_getElem st.wBuf 0 (by omega)).symm
        rw [h2] at h1; exact h1
      have hwt5_pos := hwt5 hissw1
      rw [hbs, show max pos bs = pos by omega, hdrop_cons] at hwt5_pos
      have hnd_drop : (e :: (st.wBuf.take ni).drop (pos + 1)).Nodup := by
        rw [← hdrop_cons]; exact hwb_nodup.drop
      have hwt5_next := hwt5_pos.clear_head (List.nodup_cons.mp hnd_drop).1
        (by have := h.hArena_le; omega)
      rw [← harena'] at hwt5_next
      refine ⟨fun idx hidx => by
        rw [harena', inv_getD_set_ne (by omega)]; exact h.hArena_tail_zero idx hidx,
        fun j hj ha hnot j0 hj0 => by
          have hjb : j ≠ b := fun heq => hnot ⟨heq, hissw1⟩
          have hdisj := (h.hSlices_disj b hb j hj (Ne.symm hjb)).2.2 hhasAlt_b ha
          rw [haptr_eq, ← hocap_eq] at hdisj
          rw [harena', inv_getD_set_ne (hdisj.ne hslot_lt hj0)]
          exact h.hAltZero j hj ha (fun ⟨h1, _, _⟩ => hjb (h1.trans hbkt)) j0 hj0,
        fun j hj hne => by
          have hcap1 : 1 ≤ st.marr.getD (META_STRIDE * j + 1) 0 := by omega
          have hdisj : SliceDisj optr (4 * ocap ^ 2)
              (st.marr.getD (META_STRIDE * j + 2) 0)
              (4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2) := by
            by_cases hjb : j = b
            · subst hjb
              have hsi := (h.hSlices_in j hj).2 hhasAlt_b
              rw [haptr_eq] at hsi
              have hsi2 := hsi.2.symm
              change SliceDisj optr (4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2)
                (st.marr.getD (META_STRIDE * j + 2) 0)
                (4 * (st.marr.getD (META_STRIDE * j + 1) 0) ^ 2) at hsi2
              rwa [hocap_eq]
            · have hd := (h.hSlices_disj j hj b hb hjb).2.1 hne hhasAlt_b
              rw [haptr_eq, ← hocap_eq] at hd; exact hd.symm
          rw [harena']
          exact (h.hCurTable j hj hne).set_disj
            (by rcases hdisj with h1 | h2 <;> [left; right] <;> omega) hcap1,
        fun _ => by rw [show max (pos + 1) bs = pos + 1 by omega]; exact hwt5_next⟩
  refine ⟨hfb', ⟨hwf', h.hk, h.hmem_w, hfb',
    hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
    hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
    hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
    hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
    by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
       exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
         hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
         hcore.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
    by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
    hst'_rest.2.2.2.2.2.2.2.2.2.1.symm ▸ h.hPow2,
    hwk',
    by rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hQHead_le,
    by rw [hhdr', inv_getD_set_ne (by decide)]
       have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
    by rw [hqueue', hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
       exact h.hQueue_eq,
    hmarr'.symm ▸ h.hMeta_inst, hmarr'.symm ▸ h.hMeta_cap,
    hmarr'.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
    hmarr'.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
    hmarr'.symm ▸ h.hMeta_pend, hmarr'.symm ▸ h.hMeta_inQ,
    fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
    fun j hj => by rw [hst'_rest.2.2.2.2.2.2.2.1, hmarr', hbe_eq]; exact h.hChain j hj,
    fun j hj => by rw [hmarr', hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
    ?_,
    by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hArena_eq,
    h.hArena_le, harena_props.1,
    hmarr'.symm ▸ h.hSlices_in, hmarr'.symm ▸ h.hSlices_disj,
    by rw [hws5']; omega,
    fun j hj ha hnot => by
      rw [hmarr']
      exact harena_props.2.1 j hj ha (fun ⟨h1, h2⟩ => hnot ⟨by
        rw [hhdr', inv_getD_set_ne (by decide), hbkt]; exact h1, by
        rw [hhdr', inv_getD_set_ne (by decide)]; exact h2, Or.inr hws5'⟩),
    fun j hj hne => by
      rw [hmarr'] at hne ⊢
      rw [hcore.2.2.2.2.2.2.2.2.2.1, hinst_eq]
      have hct := harena_props.2.2.1 j hj hne
      unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
    ⟨by rw [hws5']; omega, by rw [hws5']; omega, by rw [hws5']; omega,
     fun _ hissw => by
       rw [hhdr', inv_getD_set_ne (by decide)] at hissw
       rw [hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
           inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
           inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
           hst'_rest.2.2.2.2.2.2.2.2.1, hwoldg1', hwoldg2']
       rw [hbs]
       have h5 := harena_props.2.2.2 hissw
       unfold ArenaHolds at h5 ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact h5⟩,
    fun bQ hbQ j hj hnz => by
      rw [hqtab'] at hnz
      have r := h.hQTab_sound bQ hbQ j hj hnz
      rw [hqtab', hcore.2.2.2.2.1, hbq_eq]
      exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
    hqtab'.symm ▸ h.hQTab_nodup,
    fun x hx => by
      rw [hqtab', hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩⟩
  · dsimp only
    rw [hws5', hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
        inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
        inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
        inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
        inv_getD_set_ne (by decide), hmarr', hst'_rest.2.2.2.2.2.2.2.2.1,
        hwoldg1', hwoldg2',
        hps', hsnap_eq]
    exact ⟨rfl, hb, hbkt, hbs, hbs1, hni_eq, hni_inst, by omega, by omega, hwb_full,
      hissw01, hissw_imp⟩

private theorem bgStep_commit_finish_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    {b bs rem : ℕ} (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 5)
    (hp : iw.phase = .commit b bs rem) (hstep : BgStepPost st st')
    (hlt : ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0) :
    st'.hdr.getD HDR_FALLBACK 0 = 0 ∧ BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hwf' := bgStepPost_wf h.toBgStepSafe hstep
  have hcore := bgStepPost_preserves_hdr_core hstep h.wf.1
  have hph := h.hPhase
  dsimp only at hph
  rw [hp] at hph
  obtain ⟨_, hb, hbkt, hbs, hbs1, hni_eq, hni_inst, hpos_le, hrem_eq, hwb_full,
    hissw01, hissw_imp⟩ := hph
  have hhdr_len : st.hdr.length = 32 := h.wf.1
  have hwb_len : st.wBuf.length = k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_len : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmarr_len : st.marr.length = META_STRIDE * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harena_len : st.arena.length = dictArenaMax k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqtab_len : st.qtab.length = dictBQ * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst' : ∃ scr', scr'.length = 815 ∧
      let r := bgCommitPure st.hdr st.a1s st.a2s st.ps st.hqCoeffs
        st.woldg1 st.woldg2 st.pool st.marr st.queue st.qtab st.wBuf st.arena
      st' = { st with hdr := r.1, scr := scr', marr := r.2.1, queue := r.2.2.1,
                      qtab := r.2.2.2.1, arena := r.2.2.2.2 } := by
    unfold BgStepPost at hstep; dsimp only at hstep; simp only [hws, ↓reduceIte] at hstep
    exact hstep
  obtain ⟨scr', hscr', hst'⟩ := hst'
  have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
      st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
      st'.pool = st.pool ∧ st'.poolNext = st.poolNext ∧ st'.wBuf = st.wBuf ∧
      st'.pow2 = st.pow2 ∧ st'.woldg1Buf = st.woldg1Buf ∧ st'.woldg2Buf = st.woldg2Buf := by
    rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwoldg1' : st'.woldg1 = st.woldg1 := by
    unfold DictBigState.woldg1; rw [hst'_rest.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hwoldg2' : st'.woldg2 = st.woldg2 := by
    unfold DictBigState.woldg2; rw [hst'_rest.2.2.2.2.2.2.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
  have hps' : st'.ps = st.ps := by
    unfold DictBigState.ps; rw [hst'_rest.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hmus' : st'.mus = st.mus := by
    unfold DictBigState.mus; rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hhc' : st'.hCoeffs = st.hCoeffs := by
    unfold DictBigState.hCoeffs; rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
    unfold DictBigState.hqCoeffs; rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
  have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
    unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
    rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps', hhc',
        hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
    unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
    rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps', hhqc',
        hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e =
      poolEntrySecSlot st g1 g2 cap e := fun g1 g2 cap e => by
    unfold poolEntrySecSlot poolEntryZ
    rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps',
        hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.2.2.1]
  have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
    unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
  have hwt5_all := h.hWorkTable
  obtain ⟨_, _, _, hwt5_f⟩ := hwt5_all
  have hwt5 := hwt5_f hws
  set pos := st.hdr.getD HDR_WPOS 0
  set ni := st.hdr.getD HDR_WNEWINST 0
  have hsnap_len : (activeSnap st b).length = ni := by
    unfold activeSnap
    have hac := h.hBucket_acct b hb
    simp only [bucketAccounted, hp] at hac
    have hpend := h.hMeta_pend b hb
    rw [List.length_drop, hpend, ← hac, ← hni_inst]; omega
  have hni_le_wb : ni ≤ st.wBuf.length := by
    have hlen := congrArg List.length hwb_full
    rw [List.length_take, hsnap_len] at hlen; omega
  have hwb_nodup : (st.wBuf.take ni).Nodup := by
    rw [hwb_full]; unfold activeSnap; exact (bucketEntries_nodup st b).drop
  have hrem0 : rem = 0 := by omega
  have hpos_eq : pos = ni := by omega
  have hqtab' : st'.qtab = st.qtab := by
    rw [hst']; dsimp only [bgCommitPure]
    simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt, ↓reduceIte]
  have harena' : st'.arena = st.arena := by
    rw [hst']; dsimp only [bgCommitPure]
    simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt, ↓reduceIte]
  have hwk' := h.hWorker.bgStep bw oracle
  have hpend_b : st.marr.getD (META_STRIDE * b + 5) 0 = (iw.buckets b).pending := h.hMeta_pend b hb
  -- Extract `altSlice b` all-zero when `issw = 1`
  have halt_b_zero : st.hdr.getD HDR_WISSWAP 0 = 1 →
      ∀ j < 4 * (st.marr.getD (META_STRIDE * b + 1) 0) ^ 2,
        st.arena.getD (st.marr.getD (META_STRIDE * b + 4) 0 + j) 0 = 0 := by
    intro hissw1
    obtain ⟨_, _, _, _, _, _, hocap_eq, _, haptr_eq⟩ := hissw_imp hissw1
    have h5 := hwt5 hissw1
    rw [hbs] at h5
    have hnil : (st.wBuf.take ni).drop (max pos bs) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [hnil, arenaHolds_nil_iff] at h5
    rw [haptr_eq, ← hocap_eq]; exact h5
  have hws0 : st'.hdr.getD HDR_WSTATE 0 = 0 := by
    rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
    simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt, ↓reduceIte]
    split_ifs
    · exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
    · exact inv_getD_set_self (by simp [hhdr_len, HDR_WSTATE])
  have hfb' : st'.hdr.getD HDR_FALLBACK 0 = 0 := by
    rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
    simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt, ↓reduceIte]
    split_ifs
    · rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hfb
    · rw [inv_getD_set_ne (by decide)]; exact h.hfb
  have hqhead' : st'.hdr.getD HDR_QHEAD 0 = st.hdr.getD HDR_QHEAD 0 := by
    rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
    simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt, ↓reduceIte]
    split_ifs
    · rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
    · rw [inv_getD_set_ne (by decide)]
  have harena_hdr' : st'.hdr.getD HDR_ARENA 0 = st.hdr.getD HDR_ARENA 0 := by
    rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
    simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt, ↓reduceIte]
    split_ifs
    · rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
    · rw [inv_getD_set_ne (by decide)]
  have hfin_props :
      st'.hdr.getD HDR_QHEAD 0 ≤ st'.hdr.getD HDR_QTAIL 0 ∧
      (st'.queue.drop (st'.hdr.getD HDR_QHEAD 0)).take
        (st'.hdr.getD HDR_QTAIL 0 - st'.hdr.getD HDR_QHEAD 0) = (iw.bgStep bw oracle).1.queue ∧
      (∀ j < dictS k, st'.marr.getD (META_STRIDE * j + 6) 0 =
        if ((iw.bgStep bw oracle).1.buckets j).inQueue then 1 else 0) ∧
      (∀ j < dictS k, ∀ off < META_STRIDE, off ≠ 6 →
        st'.marr.getD (META_STRIDE * j + off) 0 = st.marr.getD (META_STRIDE * j + off) 0) ∧
      (∀ j < dictS k, ((iw.bgStep bw oracle).1.buckets j).installed = (iw.buckets j).installed ∧
        ((iw.bgStep bw oracle).1.buckets j).capExp = (iw.buckets j).capExp ∧
        ((iw.bgStep bw oracle).1.buckets j).hasAlt = (iw.buckets j).hasAlt ∧
        ((iw.bgStep bw oracle).1.buckets j).pending = (iw.buckets j).pending) := by
    have hqt_le_qh := h.hQHead_le
    have hmb_in : ∀ j, j < dictS k → META_STRIDE * j + 6 < st.marr.length := fun j hj => by
      rw [hmarr_len]; unfold META_STRIDE; omega
    by_cases hpend0 : (iw.buckets b).pending = 0
    · have hpend_m0 : st.marr.getD (META_STRIDE * st.hdr.getD HDR_WBKT 0 + 5) 0 = 0 := by
        rw [hbkt, hpend_b, hpend0]
      have hiw_eq : (iw.bgStep bw oracle).1 =
          { iw with buckets := Function.update iw.buckets b { iw.buckets b with inQueue := false },
                    qSize := iw.qSize - bs, phase := .idle } := by
        simp [IdealWorker.bgStep, hp, hrem0, hpend0]
      have hhdr' : st'.hdr = st.hdr.set HDR_WSTATE 0 := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
        simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hpend_m0, ne_eq, not_true_eq_false, ↓reduceIte]
      have hmarr' : st'.marr = st.marr.set (META_STRIDE * b + 6) 0 := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
        simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hpend_m0, ne_eq, not_true_eq_false, ↓reduceIte]; rw [hbkt]
      have hqueue' : st'.queue = st.queue := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
        simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hpend_m0, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hiw_eq]
      refine ⟨by rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact hqt_le_qh,
        by rw [hqueue', hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hQueue_eq,
        fun j hj => by
          dsimp only
          by_cases hjb : j = b
          · subst hjb; rw [hmarr', inv_getD_set_self (hmb_in j hj)]; simp
          · rw [hmarr', inv_getD_set_ne (by unfold META_STRIDE; omega)]
            simp only [Function.update_of_ne hjb]
            exact h.hMeta_inQ j hj,
        fun j hj off hoff hne6 => by
          rw [hmarr', inv_getD_set_ne (by
            intro heq; unfold META_STRIDE at heq hoff
            by_cases hjb : j = b
            · subst hjb; omega
            · rcases Nat.lt_or_gt_of_ne hjb with hlt' | hgt' <;> omega)],
        fun j _ => by by_cases hjb : j = b <;> simp [Function.update, hjb]⟩
    · have hpend_m : st.marr.getD (META_STRIDE * st.hdr.getD HDR_WBKT 0 + 5) 0 ≠ 0 := by
        rw [hbkt, hpend_b]; exact hpend0
      have hiw_eq : (iw.bgStep bw oracle).1 =
          { iw with buckets := Function.update iw.buckets b (iw.buckets b),
                    queue := iw.queue ++ [b], qSize := iw.qSize - bs, phase := .idle } := by
        simp [IdealWorker.bgStep, hp, hrem0, hpend0]
      have hhdr' : st'.hdr = (st.hdr.set HDR_QTAIL (st.hdr.getD HDR_QTAIL 0 + 1)).set HDR_WSTATE 0 := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
        simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hpend_m, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmarr' : st'.marr = st.marr := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
        simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hpend_m, ne_eq, not_false_eq_true, ↓reduceIte]
      have hqueue' : st'.queue = st.queue.set (st.hdr.getD HDR_QTAIL 0) b := by
        rw [hst']; dsimp only [bgCommitPure, bgCommitFinishPure]
        simp only [show ¬ st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
          hpend_m, ne_eq, not_false_eq_true, ↓reduceIte]; rw [hbkt]
      have hnot_in_q : b ∉ iw.queue :=
        (h.hWorker.active_wf b (by simp [IdealPhase.activeBucket, hp])).2.2.1
      have hqt_lt_plen := h.qTail_lt_plen_of_not_in_queue hb hnot_in_q (by omega)
      have hqt_lt_q : st.hdr.getD HDR_QTAIL 0 < st.queue.length := by
        have := h.hPlen; omega
      have hqt' : st'.hdr.getD HDR_QTAIL 0 = st.hdr.getD HDR_QTAIL 0 + 1 := by
        rw [hhdr', inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_QTAIL])
      rw [hiw_eq]
      refine ⟨by rw [hqhead', hqt']; omega,
        by
          rw [hqueue', hqhead', hqt',
              queue_drop_take_set_tail hqt_le_qh hqt_lt_q h.hQueue_eq],
        fun j hj => by rw [hmarr', Function.update_eq_self]; exact h.hMeta_inQ j hj,
        fun _ _ _ _ _ => by rw [hmarr'],
        fun j _ => by rw [Function.update_eq_self]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hqh_le', hq_eq', hminQ', hm_other, hbi_eq⟩ := hfin_props
  have hphase0 : (iw.bgStep bw oracle).1.phase = .idle := by
    simp [IdealWorker.bgStep, hp, hrem0]
  have harena_iw : (iw.bgStep bw oracle).1.arenaUsed = iw.arenaUsed := by
    simp [IdealWorker.bgStep, hp, hrem0]
  have hmg_eq : ∀ j < dictS k,
      metaG1 st'.marr j (st.hdr.getD HDR_M 0) = metaG1 st.marr j (st.hdr.getD HDR_M 0) ∧
      metaG2 st'.marr j (st.hdr.getD HDR_M 0) = metaG2 st.marr j (st.hdr.getD HDR_M 0) := by
    intro j hj
    have hM24 : st.hdr.getD HDR_M 0 ≤ 24 := h.hHash.2.2.2.2.2.2.1
    have hmlen' : st'.marr.length = META_STRIDE * dictS k := hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    constructor <;> apply List.ext_getElem
    · simp [metaG1, hmlen', hmarr_len]
    · intro i h1 _
      have hiM : i < st.hdr.getD HDR_M 0 := by
        simp [metaG1] at h1; exact h1.1
      simp only [metaG1, List.getElem_take, List.getElem_drop]
      rw [← List.getD_eq_getElem st'.marr 0 (by rw [hmlen']; unfold META_STRIDE; omega),
          ← List.getD_eq_getElem st.marr 0 (by rw [hmarr_len]; unfold META_STRIDE; omega),
          show META_STRIDE * j + 8 + i = META_STRIDE * j + (8 + i) by omega]
      exact hm_other j hj (8 + i) (by unfold META_STRIDE; omega) (by omega)
    · simp [metaG2, hmlen', hmarr_len]
    · intro i h1 _
      have hiM : i < st.hdr.getD HDR_M 0 := by
        simp [metaG2] at h1; exact h1.1
      simp only [metaG2, List.getElem_take, List.getElem_drop]
      rw [← List.getD_eq_getElem st'.marr 0 (by rw [hmlen']; unfold META_STRIDE; omega),
          ← List.getD_eq_getElem st.marr 0 (by rw [hmarr_len]; unfold META_STRIDE; omega),
          show META_STRIDE * j + 32 + i = META_STRIDE * j + (32 + i) by omega]
      exact hm_other j hj (32 + i) (by unfold META_STRIDE; omega) (by omega)
  have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x := fun x => by
    unfold inActiveQ; dsimp only
    have hbh_lt : poolEntryBucketH st x < dictS k := by
      unfold poolEntryBucketH dictS; rw [← h.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [hbh_eq, hbe_eq, hm_other _ hbh_lt 5 (by unfold META_STRIDE; omega) (by omega), hws0, hws]
    have hnil : (st.wBuf.take (st.hdr.getD HDR_WBATCH 0)).drop (st.hdr.getD HDR_WPOS 0) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take, hbs]; omega)
    rw [hnil]; simp
  refine ⟨hfb', ⟨hwf', h.hk, h.hmem_w, hfb',
    hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
    hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
    hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
    hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
    by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
       exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
         hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
         hcore.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
    by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
    hst'_rest.2.2.2.2.2.2.2.2.2.1.symm ▸ h.hPow2,
    hwk', hqh_le',
    by
      rw [hqhead']
      have hsum_eq : ∑ j ∈ Finset.range (dictS k), ((iw.bgStep bw oracle).1.buckets j).installed =
          ∑ j ∈ Finset.range (dictS k), (iw.buckets j).installed :=
        Finset.sum_congr rfl fun j hj => (hbi_eq j (Finset.mem_range.mp hj)).1
      rw [hsum_eq, preCommitBatch, hphase0]
      have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
    hq_eq',
    fun j hj => by rw [show META_STRIDE * j = META_STRIDE * j + 0 by omega,
      hm_other j hj 0 (by unfold META_STRIDE; omega) (by omega), (hbi_eq j hj).1]; exact h.hMeta_inst j hj,
    fun j hj => by rw [hm_other j hj 1 (by unfold META_STRIDE; omega) (by omega), (hbi_eq j hj).2.1]; exact h.hMeta_cap j hj,
    fun j hj => by rw [hm_other j hj 1 (by unfold META_STRIDE; omega) (by omega)]; exact h.hMeta_cap_le j hj,
    fun j hj e he => by rw [(hbi_eq j hj).1]; exact h.hMeta_cap_some j hj e ((hbi_eq j hj).2.1 ▸ he),
    fun j hj he => by rw [(hbi_eq j hj).1]; exact h.hMeta_cap_none j hj ((hbi_eq j hj).2.1 ▸ he),
    fun j hj => by rw [hm_other j hj 3 (by unfold META_STRIDE; omega) (by omega), (hbi_eq j hj).2.2.1]; exact h.hMeta_hasAlt j hj,
    fun j hj ha => by rw [(hbi_eq j hj).2.1]; exact h.hMeta_hasAlt_cap j hj ((hbi_eq j hj).2.2.1 ▸ ha),
    fun j hj => by rw [hm_other j hj 5 (by unfold META_STRIDE; omega) (by omega), (hbi_eq j hj).2.2.2]; exact h.hMeta_pend j hj,
    hminQ',
    fun j hj => by
      rw [hbe_eq]; unfold bucketAccounted
      rw [hphase0, (hbi_eq j hj).1, (hbi_eq j hj).2.2.2]
      simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
    fun j hj => by
      rw [hst'_rest.2.2.2.2.2.2.2.1, hm_other j hj 7 (by unfold META_STRIDE; omega) (by omega), hbe_eq]
      exact h.hChain j hj,
    fun j hj hne => by
      rw [hm_other j hj 1 (by unfold META_STRIDE; omega) (by omega)] at hne
      dsimp only
      rw [hcore.2.2.2.2.2.2.2.2.2.1, (hmg_eq j hj).1, (hmg_eq j hj).2, hps']
      exact h.hMeta_g j hj hne,
    by dsimp only; rw [hphase0]; exact hws0,
    by rw [harena_hdr', harena_iw]; exact h.hArena_eq,
    by rw [harena_iw]; exact h.hArena_le,
    by rw [harena_iw, harena']; exact h.hArena_tail_zero,
    fun j hj => by
      dsimp only
      rw [hm_other j hj 1 (by unfold META_STRIDE; omega) (by omega),
          hm_other j hj 2 (by unfold META_STRIDE; omega) (by omega),
          hm_other j hj 4 (by unfold META_STRIDE; omega) (by omega),
          (hbi_eq j hj).2.2.1, harena_iw]
      exact h.hSlices_in j hj,
    fun b1 hb1 b2 hb2 hne => by
      dsimp only
      rw [hm_other b1 hb1 1 (by unfold META_STRIDE; omega) (by omega),
          hm_other b1 hb1 2 (by unfold META_STRIDE; omega) (by omega),
          hm_other b1 hb1 4 (by unfold META_STRIDE; omega) (by omega),
          hm_other b2 hb2 1 (by unfold META_STRIDE; omega) (by omega),
          hm_other b2 hb2 2 (by unfold META_STRIDE; omega) (by omega),
          hm_other b2 hb2 4 (by unfold META_STRIDE; omega) (by omega),
          (hbi_eq b1 hb1).2.2.1, (hbi_eq b2 hb2).2.2.1]
      exact h.hSlices_disj b1 hb1 b2 hb2 hne,
    by rw [hws0]; omega,
    fun j hj ha _ j0 hj0 => by
      rw [hm_other j hj 1 (by unfold META_STRIDE; omega) (by omega)] at hj0
      rw [hm_other j hj 4 (by unfold META_STRIDE; omega) (by omega), harena']
      rw [(hbi_eq j hj).2.2.1] at ha
      by_cases hcond : j = b ∧ st.hdr.getD HDR_WISSWAP 0 = 1
      · obtain ⟨rfl, hissw1⟩ := hcond
        exact halt_b_zero hissw1 j0 hj0
      · exact h.hAltZero j hj ha (fun ⟨h1, h2, _⟩ => hcond ⟨h1.trans hbkt, h2⟩) j0 hj0,
    fun j hj hne => by
      rw [hm_other j hj 1 (by unfold META_STRIDE; omega) (by omega)] at hne ⊢
      rw [hm_other j hj 2 (by unfold META_STRIDE; omega) (by omega),
          hcore.2.2.2.2.2.2.2.2.2.1, (hmg_eq j hj).1, (hmg_eq j hj).2, harena']
      have hie : installedEntries st' j = installedEntries st j := by
        unfold installedEntries
        rw [hbe_eq, show META_STRIDE * j = META_STRIDE * j + 0 by omega,
            hm_other j hj 0 (by unfold META_STRIDE; omega) (by omega)]
      rw [hie]
      have hct := h.hCurTable j hj hne
      unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
    ⟨by rw [hws0]; omega, by rw [hws0]; omega, by rw [hws0]; omega, by rw [hws0]; omega⟩,
    fun bQ hbQ j hj hnz => by
      rw [hqtab'] at hnz
      have r := h.hQTab_sound bQ hbQ j hj hnz
      rw [hqtab', hcore.2.2.2.2.1, hbq_eq]
      exact ⟨r.1, r.2.1, (hinQ_iff _).mpr r.2.2.1, r.2.2.2⟩,
    hqtab'.symm ▸ h.hQTab_nodup,
    fun x hx => by
      rw [hqtab', hbq_eq]; exact h.hQTab_complete x ((hinQ_iff x).mp hx)⟩⟩

theorem bgStep_commit_preserves {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (h : BigFastInv w k st iw) (hws : st.hdr.getD HDR_WSTATE 0 = 5)
    (hstep : BgStepPost st st') :
    st'.hdr.getD HDR_FALLBACK 0 = 0 ∧ BigFastInv w k st' (iw.bgStep bw oracle).1 := by
  have hwf' := bgStepPost_wf h.toBgStepSafe hstep
  have hcore := bgStepPost_preserves_hdr_core hstep h.wf.1
  have hph := h.hPhase
  dsimp only at hph
  cases hp : iw.phase with
  | idle | copy _ _ _ _ | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ =>
    rw [hp] at hph; omega
  | commit b bs rem =>
    rw [hp] at hph
    obtain ⟨_, hb, hbkt, hbs, hbs1, hni_eq, hni_inst, hpos_le, hrem_eq, hwb_full,
      hissw01, hissw_imp⟩ := hph
    have hhdr_len : st.hdr.length = 32 := h.wf.1
    have hwb_len : st.wBuf.length = k :=
      h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hq_len : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmarr_len : st.marr.length = META_STRIDE * dictS k :=
      h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have harena_len : st.arena.length = dictArenaMax k :=
      h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hqtab_len : st.qtab.length = dictBQ * dictS k :=
      h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hst' : ∃ scr', scr'.length = 815 ∧
        let r := bgCommitPure st.hdr st.a1s st.a2s st.ps st.hqCoeffs
          st.woldg1 st.woldg2 st.pool st.marr st.queue st.qtab st.wBuf st.arena
        st' = { st with hdr := r.1, scr := scr', marr := r.2.1, queue := r.2.2.1,
                        qtab := r.2.2.2.1, arena := r.2.2.2.2 } := by
      unfold BgStepPost at hstep; dsimp only at hstep; simp only [hws, ↓reduceIte] at hstep
      exact hstep
    obtain ⟨scr', hscr', hst'⟩ := hst'
    have hst'_rest : st'.a1s = st.a1s ∧ st'.a2s = st.a2s ∧ st'.pBuf = st.pBuf ∧
        st'.muBuf = st.muBuf ∧ st'.hBuf = st.hBuf ∧ st'.hqBuf = st.hqBuf ∧
        st'.pool = st.pool ∧ st'.poolNext = st.poolNext ∧ st'.wBuf = st.wBuf ∧
        st'.pow2 = st.pow2 ∧ st'.woldg1Buf = st.woldg1Buf ∧ st'.woldg2Buf = st.woldg2Buf := by
      rw [hst']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hwoldg1' : st'.woldg1 = st.woldg1 := by
      unfold DictBigState.woldg1; rw [hst'_rest.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hwoldg2' : st'.woldg2 = st.woldg2 := by
      unfold DictBigState.woldg2; rw [hst'_rest.2.2.2.2.2.2.2.2.2.2.2, hcore.2.2.2.2.2.2.2.2.2.1]
    have hps' : st'.ps = st.ps := by
      unfold DictBigState.ps; rw [hst'_rest.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hmus' : st'.mus = st.mus := by
      unfold DictBigState.mus; rw [hst'_rest.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhc' : st'.hCoeffs = st.hCoeffs := by
      unfold DictBigState.hCoeffs; rw [hst'_rest.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hhqc' : st'.hqCoeffs = st.hqCoeffs := by
      unfold DictBigState.hqCoeffs; rw [hst'_rest.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1]
    have hbh_eq : ∀ e, poolEntryBucketH st' e = poolEntryBucketH st e := fun e => by
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
      rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps', hhc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbq_eq : ∀ e, poolEntryBucketQ st' e = poolEntryBucketQ st e := fun e => by
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
      rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps', hhqc',
          hcore.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hslot_eq : ∀ g1 g2 cap e, poolEntrySecSlot st' g1 g2 cap e =
        poolEntrySecSlot st g1 g2 cap e := fun g1 g2 cap e => by
      unfold poolEntrySecSlot poolEntryZ
      rw [hst'_rest.1, hst'_rest.2.1, hst'_rest.2.2.2.2.2.2.1, hps',
          hcore.2.2.1, hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.1,
          hcore.2.2.2.2.2.2.2.2.2.2.1]
    have hbe_eq : ∀ j, bucketEntries st' j = bucketEntries st j := fun j => by
      unfold bucketEntries; simp only [hcore.2.2.2.2.1, hbh_eq]
    have hwt5_all := h.hWorkTable
    obtain ⟨_, _, _, hwt5_f⟩ := hwt5_all
    have hwt5 := hwt5_f hws
    set pos := st.hdr.getD HDR_WPOS 0
    set ni := st.hdr.getD HDR_WNEWINST 0
    have hsnap_len : (activeSnap st b).length = ni := by
      unfold activeSnap
      have hac := h.hBucket_acct b hb
      simp only [bucketAccounted, hp] at hac
      have hpend := h.hMeta_pend b hb
      rw [List.length_drop, hpend, ← hac, ← hni_inst]; omega
    have hni_le_wb : ni ≤ st.wBuf.length := by
      have hlen := congrArg List.length hwb_full
      rw [List.length_take, hsnap_len] at hlen; omega
    have hwb_nodup : (st.wBuf.take ni).Nodup := by
      rw [hwb_full]; unfold activeSnap; exact (bucketEntries_nodup st b).drop
    by_cases hlt : pos < ni
    · -- `pos < ni`: either `pos < bs` (`bgCommitQDel`) or `bs ≤ pos` (`bgCommitOldClr`)
      obtain ⟨r, hr⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
      have hwk' := h.hWorker.bgStep bw oracle
      have hiw_eq : (iw.bgStep bw oracle).1 = { iw with phase := .commit b bs r } := by
        simp [IdealWorker.bgStep, hp, hr]
      rw [hiw_eq] at hwk' ⊢
      by_cases hlt_bs : pos < bs
      · -- Subcase 5a: `pos < bs` -> `bgCommitQDel`
        have hlt_bs' : st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WBATCH 0 := by rw [hbs]; exact hlt_bs
        set e := st.wBuf.getD pos 0
        set bQ := poolEntryBucketQ st e
        have hhdr' : st'.hdr = st.hdr.set HDR_WPOS (pos + 1) := by
          rw [hst']; dsimp only [bgCommitPure, bgCommitQDelPure]
          simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
            hlt_bs', ↓reduceIte]; rfl
        have hmarr' : st'.marr = st.marr := by
          rw [hst']; dsimp only [bgCommitPure]
          simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
            hlt_bs', ↓reduceIte]
        have hqueue' : st'.queue = st.queue := by
          rw [hst']; dsimp only [bgCommitPure]
          simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
            hlt_bs', ↓reduceIte]
        have harena' : st'.arena = st.arena := by
          rw [hst']; dsimp only [bgCommitPure]
          simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
            hlt_bs', ↓reduceIte]
        have hqtab' : st'.qtab = qTabDelAux st.qtab bQ dictBQ e := by
          rw [hst']; dsimp only [bgCommitPure, bgCommitQDelPure]
          simp only [show st.hdr.getD HDR_WPOS 0 < st.hdr.getD HDR_WNEWINST 0 from hlt,
            hlt_bs', ↓reduceIte]
          unfold bQ poolEntryBucketQ evalKeyBucketQ poolEntryK1 poolEntryK2
          simp only [DictBigState.ps, DictBigState.hqCoeffs]
          rfl
        have hws5' : st'.hdr.getD HDR_WSTATE 0 = 5 := by
          rw [hhdr', inv_getD_set_ne (by decide)]; exact hws
        have hfb' : st'.hdr.getD HDR_FALLBACK 0 = 0 := by
          rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hfb
        have hsnap_eq : activeSnap st' b = activeSnap st b := by
          unfold activeSnap; rw [hbe_eq, hmarr']
        have hinst_eq : ∀ j, installedEntries st' j = installedEntries st j := fun j => by
          unfold installedEntries; rw [hbe_eq, hmarr']
        -- Characterize `inActiveQ st' x ↔ inActiveQ st x ∧ x ≠ e`
        have he_drop : (st.wBuf.take bs).drop pos = e :: (st.wBuf.take bs).drop (pos + 1) := by
          have h1 := list_drop_eq_cons_getD (xs := st.wBuf.take bs) (m := pos)
            (by rw [List.length_take]; omega)
          have h2 : (st.wBuf.take bs).getD pos 0 = e := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
            exact (List.getD_eq_getElem st.wBuf 0 (by omega)).symm
          rw [h2] at h1; exact h1
        have he_mem_take_ni : e ∈ st.wBuf.take ni := by
          have h1 : (st.wBuf.take ni).getD pos 0 = e := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
            exact (List.getD_eq_getElem st.wBuf 0 (by omega)).symm
          rw [← h1, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega)]
          exact List.getElem_mem _
        have he_mem_snap : e ∈ activeSnap st b := by rwa [← hwb_full]
        have he_mem_be : e ∈ bucketEntries st b := List.mem_of_mem_drop he_mem_snap
        have he_bh : poolEntryBucketH st e = b := (mem_bucketEntries.mp he_mem_be).2.2
        have he_not_pend : e ∉ (bucketEntries st b).take (st.marr.getD (META_STRIDE * b + 5) 0) := by
          have hnd := bucketEntries_nodup st b
          rw [← List.take_append_drop (st.marr.getD (META_STRIDE * b + 5) 0) (bucketEntries st b)] at hnd
          exact fun hmem => (List.nodup_append.mp hnd).2.2 e hmem e he_mem_snap rfl
        have he_not_drop_next : e ∉ (st.wBuf.take bs).drop (pos + 1) := by
          have hnd_bs : (st.wBuf.take bs).Nodup := by
            have hsub : st.wBuf.take bs = (st.wBuf.take ni).take bs := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [hsub]; exact hwb_nodup.take
          have hnd_drop : ((st.wBuf.take bs).drop pos).Nodup := hnd_bs.drop
          rw [he_drop] at hnd_drop
          exact (List.nodup_cons.mp hnd_drop).1
        have hinQ_iff : ∀ x, inActiveQ st' x ↔ inActiveQ st x ∧ x ≠ e := fun x => by
          unfold inActiveQ; dsimp only
          rw [hbh_eq, hbe_eq, hmarr', hst'_rest.2.2.2.2.2.2.2.2.1, hws5', hws,
              hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hbkt, hbs]
          simp only [Nat.reduceEqDiff, or_self, false_and, false_or, true_and]
          rw [he_drop, List.mem_cons]
          constructor
          · rintro (hpend | ⟨hb_eq, hmem⟩)
            · refine ⟨Or.inl hpend, fun hxe => ?_⟩
              subst hxe; rw [he_bh] at hpend; exact he_not_pend hpend
            · refine ⟨Or.inr ⟨hb_eq, Or.inr hmem⟩, fun hxe => ?_⟩
              subst hxe; exact he_not_drop_next hmem
          · rintro ⟨hpend | ⟨hb_eq, rfl | hmem⟩, hne⟩
            · exact Or.inl hpend
            · exact absurd rfl hne
            · exact Or.inr ⟨hb_eq, hmem⟩
        have hbQ_lt : bQ < dictS k := by
          unfold bQ poolEntryBucketQ dictS
          rw [← h.hLogK]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hmax_eq : max (pos + 1) bs = max pos bs := by omega
        refine ⟨hfb', ⟨hwf', h.hk, h.hmem_w, hfb',
          hcore.2.1.trans h.hK, hcore.2.2.2.1.trans h.hMode,
          hcore.2.2.2.2.1.symm ▸ h.hPlen, hcore.2.2.2.2.2.1.trans h.hLogK,
          hcore.2.2.2.2.2.2.1.trans h.hS, hcore.2.2.2.2.2.2.2.1.trans h.hBk,
          hcore.2.2.2.2.2.2.2.2.1.trans h.hQ, hcore.2.2.2.2.2.2.2.2.2.2.2.1.trans h.hArenaMax,
          hcore.2.2.2.2.2.2.2.2.2.2.2.2.trans h.hMaxBkt,
          by rw [hst'_rest.1, hst'_rest.2.1, hps', hmus']
             exact dictHashValid_congr_hdr h.hHash hwf'.1 hcore.2.2.1 hcore.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2.2.1
               hcore.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hhc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHCoeffs,
          by rw [hhqc', hps', hcore.2.2.2.2.2.2.2.2.2.1]; exact h.hHQCoeffs,
          hst'_rest.2.2.2.2.2.2.2.2.2.1.symm ▸ h.hPow2,
          hwk',
          by rw [hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hQHead_le,
          by rw [hhdr', inv_getD_set_ne (by decide)]
             have hqb := h.hQHead_bound; simpa [preCommitBatch, hp] using hqb,
          by rw [hqueue', hhdr', inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
             exact h.hQueue_eq,
          hmarr'.symm ▸ h.hMeta_inst, hmarr'.symm ▸ h.hMeta_cap,
          hmarr'.symm ▸ h.hMeta_cap_le, h.hMeta_cap_some, h.hMeta_cap_none,
          hmarr'.symm ▸ h.hMeta_hasAlt, h.hMeta_hasAlt_cap,
          hmarr'.symm ▸ h.hMeta_pend, hmarr'.symm ▸ h.hMeta_inQ,
          fun j hj => by rw [hbe_eq]; simpa [bucketAccounted, hp] using h.hBucket_acct j hj,
          fun j hj => by rw [hst'_rest.2.2.2.2.2.2.2.1, hmarr', hbe_eq]; exact h.hChain j hj,
          fun j hj => by rw [hmarr', hcore.2.2.2.2.2.2.2.2.2.1, hps']; exact h.hMeta_g j hj,
          ?_,
          by rw [hhdr', inv_getD_set_ne (by decide)]; exact h.hArena_eq,
          h.hArena_le, harena'.symm ▸ h.hArena_tail_zero,
          hmarr'.symm ▸ h.hSlices_in, hmarr'.symm ▸ h.hSlices_disj,
          by rw [hws5']; omega,
          fun j hj ha hnot => by
            rw [hmarr', harena']
            exact h.hAltZero j hj ha (fun ⟨h1, h2, h3⟩ => hnot ⟨by
              rw [hhdr', inv_getD_set_ne (by decide)]; exact h1, by
              rw [hhdr', inv_getD_set_ne (by decide)]; exact h2, Or.inr hws5'⟩),
          fun j hj hne => by
            rw [hmarr'] at hne ⊢
            rw [hcore.2.2.2.2.2.2.2.2.2.1, harena', hinst_eq]
            have hct := h.hCurTable j hj hne
            unfold ArenaHolds at hct ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact hct,
          ⟨by rw [hws5']; omega, by rw [hws5']; omega, by rw [hws5']; omega,
           fun _ hissw => by
             rw [hhdr', inv_getD_set_ne (by decide)] at hissw
             rw [hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
                 inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                 inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
                 hst'_rest.2.2.2.2.2.2.2.2.1, hwoldg1', hwoldg2', harena']
             rw [hbs]
             have h5 := hwt5 hissw
             rw [hbs] at h5
             rw [hmax_eq]
             unfold ArenaHolds at h5 ⊢; simp only [hcore.2.2.2.2.1, hslot_eq]; exact h5⟩,
          fun bQ' hbQ' j hj hnz => by
            rw [hqtab', qTabDelAux_getD st.qtab bQ dictBQ e (dictBQ * bQ' + j)] at hnz ⊢
            split_ifs at hnz ⊢ with hcond
            · exact absurd rfl hnz
            · have r := h.hQTab_sound bQ' hbQ' j hj hnz
              have hne_e : st.qtab.getD (dictBQ * bQ' + j) 0 ≠ e := by
                intro heq
                have hsame : bQ' = bQ := by rw [← r.2.2.2, heq]
                exact hcond ⟨⟨j, hj, by rw [hsame]⟩, heq⟩
              rw [hcore.2.2.2.2.1, hbq_eq]
              exact ⟨r.1, r.2.1, (hinQ_iff _).mpr ⟨r.2.2.1, hne_e⟩, r.2.2.2⟩,
          fun bQ' hbQ' j1 j2 h12 hj2 hnz => by
            rw [hqtab', qTabDelAux_getD st.qtab bQ dictBQ e (dictBQ * bQ' + j1)] at hnz ⊢
            rw [qTabDelAux_getD st.qtab bQ dictBQ e (dictBQ * bQ' + j2)]
            split_ifs at hnz ⊢ with h1 h2 h2
            · exact absurd rfl hnz
            · exact absurd rfl hnz
            · exact hnz
            · exact h.hQTab_nodup bQ' hbQ' j1 j2 h12 hj2 hnz,
          fun x hx => by
            obtain ⟨hx_in, hx_ne⟩ := (hinQ_iff x).mp hx
            obtain ⟨j, hj, hxj⟩ := h.hQTab_complete x hx_in
            refine ⟨j, hj, ?_⟩
            rw [hqtab', hbq_eq, qTabDelAux_getD st.qtab bQ dictBQ e (dictBQ * poolEntryBucketQ st x + j)]
            split_ifs with hcond
            · rw [hxj] at hcond; exact absurd hcond.2 hx_ne
            · exact hxj⟩⟩
        · dsimp only
          rw [hws5', hhdr', inv_getD_set_self (by simp [hhdr_len, HDR_WPOS]),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide),
              inv_getD_set_ne (by decide), hmarr', hst'_rest.2.2.2.2.2.2.2.2.1,
              hwoldg1', hwoldg2',
              hps', hsnap_eq]
          exact ⟨rfl, hb, hbkt, hbs, hbs1, hni_eq, hni_inst, by omega, by omega, hwb_full,
            hissw01, hissw_imp⟩
      · exact hiw_eq ▸ bgStep_commit_oldClr_preserves bw oracle h hws hp hstep hlt hlt_bs
    · exact bgStep_commit_finish_preserves bw oracle h hws hp hstep hlt

/-! ### 5. Unified `BgStepPost` preservation -/

/-- Unified single-step simulation theorem: every `BgStepPost` transition either sets `fallback ≠ 0`
(only possible at the end of `COPY`) or preserves `BigFastInv` in exact lockstep with
`IdealWorker.bgStep`, using `pickOracleRes st st'.wg1 st'.wg2` on `PICK_G`. -/
theorem bgStepPost_preserves_bigFastInv {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (bw : ℕ → ℕ) (h : BigFastInv w k st iw) (hstep : BgStepPost st st') :
    st'.hdr.getD HDR_FALLBACK 0 ≠ 0 ∨
      BigFastInv w k st'
        (iw.bgStep bw (fun _ => pickOracleRes st st'.wg1 st'.wg2)).1 := by
  have hph := h.hPhase
  dsimp only at hph
  cases hp : iw.phase with
  | idle =>
    rw [hp] at hph
    exact Or.inr (bgStep_idle_preserves bw _ h hph hstep)
  | copy _ _ _ _ =>
    rw [hp] at hph
    exact bgStep_copy_preserves bw _ h hph.1 hstep
  | pickG _ _ _ _ _ =>
    rw [hp] at hph
    obtain ⟨wg1', wg2', _, _, hwg1, hwg2, hinv⟩ := bgStep_pick_preserves bw h hph.1 hstep
    rw [← hwg1, ← hwg2] at hinv
    exact Or.inr hinv
  | insertG _ _ _ _ _ _ _ =>
    rw [hp] at hph
    exact Or.inr (bgStep_insert_preserves bw _ h hph.1 hstep)
  | clearG _ _ _ _ _ _ =>
    rw [hp] at hph
    exact Or.inr (bgStep_clear_preserves bw _ h hph.1 hstep)
  | commit _ _ _ =>
    rw [hp] at hph
    exact Or.inr (bgStep_commit_preserves bw _ h hph.1 hstep).2

/-! ### 6. New-key insertion (`dictInsertNewFastMid`) preserves `BigFastInv` -/

private theorem BigFastInv.wBuf_commit_bounds {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) (hws5 : st.hdr.getD HDR_WSTATE 0 = 5)
    {x : ℕ} (hm : x ∈ (st.wBuf.take (st.hdr.getD HDR_WBATCH 0)).drop (st.hdr.getD HDR_WPOS 0)) :
    1 ≤ x ∧ x ≤ st.hdr.getD HDR_POOLLEN 0 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | idle | copy _ _ _ _ | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ =>
    rw [hp] at hph; omega
  | commit b0 bs0 rem0 =>
    rw [hp] at hph
    obtain ⟨_, _, _, hbs0, _, hni0, _, _, _, hwb0, _, _⟩ := hph
    have hx_take : x ∈ st.wBuf.take (st.hdr.getD HDR_WNEWINST 0) := by
      have hsub : st.wBuf.take (st.hdr.getD HDR_WBATCH 0) =
          (st.wBuf.take (st.hdr.getD HDR_WNEWINST 0)).take (st.hdr.getD HDR_WBATCH 0) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      exact List.mem_of_mem_take (hsub ▸ List.mem_of_mem_drop hm)
    rw [hwb0] at hx_take
    have hm' := mem_bucketEntries.mp (List.mem_of_mem_drop hx_take)
    exact ⟨hm'.1, hm'.2.1⟩

private theorem BigFastInv.inActiveQ_bounds {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) {x : ℕ} (hx : inActiveQ st x) :
    1 ≤ x ∧ x ≤ st.hdr.getD HDR_POOLLEN 0 := by
  unfold inActiveQ at hx; dsimp only at hx
  rcases hx with hm | ⟨_, ⟨_, hm⟩ | ⟨hws5, hm⟩⟩
  · have hm' := mem_bucketEntries.mp (List.mem_of_mem_take hm); exact ⟨hm'.1, hm'.2.1⟩
  · have hm' := mem_bucketEntries.mp (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    exact ⟨hm'.1, hm'.2.1⟩
  · exact h.wBuf_commit_bounds hws5 hm

private theorem firstCollIdx_wBufSlot_congr {st st1 : DictBigState} {g1 g2 : List ℕ} {ncap ni : ℕ}
    (hwBuf : st1.wBuf = st.wBuf)
    (hslot_old : ∀ x, 1 ≤ x → x ≤ st.hdr.getD HDR_POOLLEN 0 →
      poolEntrySecSlot st1 g1 g2 ncap x = poolEntrySecSlot st g1 g2 ncap x)
    (hle_ni : ni ≤ st.wBuf.length)
    (hwb_f : st.wBuf.take ni = activeSnap st (st.hdr.getD HDR_WBKT 0)) :
    firstCollIdx (wBufSlot st1 g1 g2 ncap) ni = firstCollIdx (wBufSlot st g1 g2 ncap) ni := by
  have hcongr : ∀ m ≤ ni,
      firstCollIdx (wBufSlot st1 g1 g2 ncap) m = firstCollIdx (wBufSlot st g1 g2 ncap) m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [firstCollIdx, ih (by omega)]
      cases firstCollIdx (wBufSlot st g1 g2 ncap) m with
      | some c => rfl
      | none =>
        have hslot_i : ∀ i ≤ m, wBufSlot st1 g1 g2 ncap i = wBufSlot st g1 g2 ncap i := by
          intro i hi
          unfold wBufSlot; rw [hwBuf]
          have hmem : st.wBuf.getD i 0 ∈ activeSnap st (st.hdr.getD HDR_WBKT 0) := by
            rw [← hwb_f]
            have hlt_t : i < (st.wBuf.take ni).length := by rw [List.length_take]; omega
            have heq_g : (st.wBuf.take ni).getD i 0 = st.wBuf.getD i 0 := by
              rw [List.getD_eq_getElem _ _ hlt_t, List.getElem_take,
                  List.getD_eq_getElem _ _ (by omega)]
            rw [← heq_g, List.getD_eq_getElem _ _ hlt_t]
            exact List.getElem_mem hlt_t
          have hbe := mem_bucketEntries.mp (List.mem_of_mem_drop hmem)
          exact hslot_old _ hbe.1 hbe.2.1
        have hiff : (∃ r < m, wBufSlot st1 g1 g2 ncap r = wBufSlot st1 g1 g2 ncap m) ↔
            (∃ r < m, wBufSlot st g1 g2 ncap r = wBufSlot st g1 g2 ncap m) := by
          constructor <;> rintro ⟨r, hr, heq⟩ <;> refine ⟨r, hr, ?_⟩
          · rwa [← hslot_i r (by omega), ← hslot_i m le_rfl]
          · rwa [hslot_i r (by omega), hslot_i m le_rfl]
        simp only [hiff]
  exact hcongr ni le_rfl

private theorem insertNewFastMid_qtab_pres {w k bQ jIns : ℕ} {st st1 : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw)
    (hplen' : st1.hdr.getD HDR_POOLLEN 0 = st.hdr.getD HDR_POOLLEN 0 + 1)
    (hqtab1 : st1.qtab = st.qtab.set (dictBQ * bQ + jIns) (st.hdr.getD HDR_POOLLEN 0 + 1))
    (hbQ_lt : bQ < dictS k) (hjIns_lt : jIns < dictBQ)
    (hjIns_zero : st.qtab.getD (dictBQ * bQ + jIns) 0 = 0)
    (hbq_old : ∀ x, 1 ≤ x → x ≤ st.hdr.getD HDR_POOLLEN 0 →
      poolEntryBucketQ st1 x = poolEntryBucketQ st x)
    (hbq_new : poolEntryBucketQ st1 (st.hdr.getD HDR_POOLLEN 0 + 1) = bQ)
    (hinQ_iff : ∀ x, inActiveQ st1 x ↔ x = st.hdr.getD HDR_POOLLEN 0 + 1 ∨ inActiveQ st x) :
    (∀ bQ' < dictS k, ∀ j < dictBQ, st1.qtab.getD (dictBQ * bQ' + j) 0 ≠ 0 →
      let x := st1.qtab.getD (dictBQ * bQ' + j) 0
      1 ≤ x ∧ x ≤ st1.hdr.getD HDR_POOLLEN 0 ∧ inActiveQ st1 x ∧ poolEntryBucketQ st1 x = bQ') ∧
    (∀ bQ' < dictS k, ∀ j1 j2, j1 < j2 → j2 < dictBQ →
      st1.qtab.getD (dictBQ * bQ' + j1) 0 ≠ 0 →
      st1.qtab.getD (dictBQ * bQ' + j1) 0 ≠ st1.qtab.getD (dictBQ * bQ' + j2) 0) ∧
    (∀ x, inActiveQ st1 x → ∃ j < dictBQ,
      st1.qtab.getD (dictBQ * poolEntryBucketQ st1 x + j) 0 = x) := by
  have hqtab_len : st.qtab.length = dictBQ * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hidx_lt : dictBQ * bQ + jIns < st.qtab.length := by
    rw [hqtab_len]; unfold dictBQ at hjIns_lt ⊢; omega
  refine ⟨fun bQ' hbQ' j hj hnz => ?_, fun bQ' hbQ' j1 j2 h12 hj2 hnz => ?_, fun x hx => ?_⟩
  · rw [hqtab1] at hnz ⊢
    by_cases heq_idx : dictBQ * bQ' + j = dictBQ * bQ + jIns
    · have hbQ_eq : bQ' = bQ := by unfold dictBQ at heq_idx hj hjIns_lt; omega
      dsimp only
      rw [heq_idx, inv_getD_set_self hidx_lt, hplen', hbq_new, hbQ_eq]
      exact ⟨by omega, le_rfl, (hinQ_iff _).mpr (Or.inl rfl), rfl⟩
    · rw [inv_getD_set_ne (Ne.symm heq_idx)] at hnz ⊢
      have r := h.hQTab_sound bQ' hbQ' j hj hnz
      dsimp only
      rw [hplen', hbq_old _ r.1 r.2.1]
      exact ⟨r.1, by omega, (hinQ_iff _).mpr (Or.inr r.2.2.1), r.2.2.2⟩
  · rw [hqtab1] at hnz ⊢
    by_cases h1 : dictBQ * bQ' + j1 = dictBQ * bQ + jIns
    · have h2 : dictBQ * bQ' + j2 ≠ dictBQ * bQ + jIns := by omega
      rw [h1, inv_getD_set_self hidx_lt, inv_getD_set_ne (Ne.symm h2)]
      intro heq
      have hnz2 : st.qtab.getD (dictBQ * bQ' + j2) 0 ≠ 0 := by omega
      have r2 := h.hQTab_sound bQ' hbQ' j2 hj2 hnz2
      omega
    · by_cases h2 : dictBQ * bQ' + j2 = dictBQ * bQ + jIns
      · rw [inv_getD_set_ne (Ne.symm h1)] at hnz ⊢
        rw [h2, inv_getD_set_self hidx_lt]
        have r1 := h.hQTab_sound bQ' hbQ' j1 (by omega) hnz
        omega
      · rw [inv_getD_set_ne (Ne.symm h1)] at hnz ⊢
        rw [inv_getD_set_ne (Ne.symm h2)]
        exact h.hQTab_nodup bQ' hbQ' j1 j2 h12 hj2 hnz
  · rcases (hinQ_iff x).mp hx with rfl | hx_old
    · refine ⟨jIns, hjIns_lt, ?_⟩
      rw [hqtab1, hbq_new]; exact inv_getD_set_self hidx_lt
    · obtain ⟨j, hj, hxj⟩ := h.hQTab_complete x hx_old
      have hx_bds := h.inActiveQ_bounds hx_old
      have hx_nz : x ≠ 0 := by omega
      have hidx_ne : dictBQ * poolEntryBucketQ st x + j ≠ dictBQ * bQ + jIns := fun heq => by
        rw [heq, hjIns_zero] at hxj; exact hx_nz hxj.symm
      refine ⟨j, hj, ?_⟩
      rw [hqtab1, hbq_old x hx_bds.1 hx_bds.2, inv_getD_set_ne (Ne.symm hidx_ne), hxj]

private theorem metaG_eq_of_off {marr marr' : List ℕ} {k M j : ℕ}
    (hlen : marr.length = META_STRIDE * dictS k) (hlen' : marr'.length = META_STRIDE * dictS k)
    (hM24 : M ≤ 24) (hj : j < dictS k)
    (hoff : ∀ off < META_STRIDE, 8 ≤ off → marr'.getD (META_STRIDE * j + off) 0 = marr.getD (META_STRIDE * j + off) 0) :
    metaG1 marr' j M = metaG1 marr j M ∧ metaG2 marr' j M = metaG2 marr j M := by
  constructor <;> apply List.ext_getElem
  · simp [metaG1, hlen', hlen]
  · intro i h1 _
    have hiM : i < M := by simp [metaG1] at h1; exact h1.1
    simp only [metaG1, List.getElem_take, List.getElem_drop]
    rw [← List.getD_eq_getElem marr' 0 (by rw [hlen']; unfold META_STRIDE; omega),
        ← List.getD_eq_getElem marr 0 (by rw [hlen]; unfold META_STRIDE; omega),
        show META_STRIDE * j + 8 + i = META_STRIDE * j + (8 + i) by omega]
    exact hoff (8 + i) (by unfold META_STRIDE; omega) (by omega)
  · simp [metaG2, hlen', hlen]
  · intro i h1 _
    have hiM : i < M := by simp [metaG2] at h1; exact h1.1
    simp only [metaG2, List.getElem_take, List.getElem_drop]
    rw [← List.getD_eq_getElem marr' 0 (by rw [hlen']; unfold META_STRIDE; omega),
        ← List.getD_eq_getElem marr 0 (by rw [hlen]; unfold META_STRIDE; omega),
        show META_STRIDE * j + 32 + i = META_STRIDE * j + (32 + i) by omega]
    exact hoff (32 + i) (by unfold META_STRIDE; omega) (by omega)

private theorem isChain_set_outside {pn : List ℕ} {plen v : ℕ} :
    ∀ cur xs, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ plen) →
      IsChain pn cur xs → IsChain (pn.set plen v) cur xs := by
  intro cur xs
  induction xs generalizing cur with
  | nil =>
    cases cur with
    | zero => intro _ _; trivial
    | succ _ => intro _ hc; exact hc
  | cons x rest ih =>
    intro hbd hc
    obtain ⟨rfl, hx1, htail⟩ := hc.head_of_cons
    have hx_le := (hbd cur List.mem_cons_self).2
    cases cur with
    | zero => omega
    | succ m =>
      refine ⟨rfl, Nat.succ_ne_zero m, ?_⟩
      rw [inv_getD_set_ne (by omega)]
      exact ih _ (fun y hy => hbd y (List.mem_cons_of_mem _ hy)) htail

private theorem insertNewFastMid_inActiveQ_iff {w k b : ℕ} {st st1 : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw)
    (hplen' : st1.hdr.getD HDR_POOLLEN 0 = st.hdr.getD HDR_POOLLEN 0 + 1)
    (hhdr_unch : ∀ idx, idx ≠ HDR_POOLLEN → idx ≠ HDR_TMPBQ → idx ≠ HDR_QTAIL →
      st1.hdr.getD idx 0 = st.hdr.getD idx 0)
    (hwBuf : st1.wBuf = st.wBuf)
    (hbh_old : ∀ x, 1 ≤ x → x ≤ st.hdr.getD HDR_POOLLEN 0 →
      poolEntryBucketH st1 x = poolEntryBucketH st x)
    (hbh_new : poolEntryBucketH st1 (st.hdr.getD HDR_POOLLEN 0 + 1) = b)
    (hbe_b : bucketEntries st1 b = (st.hdr.getD HDR_POOLLEN 0 + 1) :: bucketEntries st b)
    (hbe_ne : ∀ j, j ≠ b → bucketEntries st1 j = bucketEntries st j)
    (hm_pend : st1.marr.getD (META_STRIDE * b + 5) 0 = st.marr.getD (META_STRIDE * b + 5) 0 + 1)
    (hm_off5 : ∀ j < dictS k, j ≠ b →
      st1.marr.getD (META_STRIDE * j + 5) 0 = st.marr.getD (META_STRIDE * j + 5) 0)
    (hsnap_eq : ∀ j < dictS k, activeSnap st1 j = activeSnap st j) :
    ∀ x, inActiveQ st1 x ↔ x = st.hdr.getD HDR_POOLLEN 0 + 1 ∨ inActiveQ st x := by
  set plen := st.hdr.getD HDR_POOLLEN 0
  intro x
  by_cases hxe : x = plen + 1
  · subst hxe
    constructor
    · intro _; exact Or.inl rfl
    · intro _
      unfold inActiveQ; dsimp only
      rw [hbh_new, hbe_b, hm_pend, List.take_succ_cons]
      exact Or.inl List.mem_cons_self
  · by_cases hxr : 1 ≤ x ∧ x ≤ plen
    · unfold inActiveQ; dsimp only
      rw [hbh_old x hxr.1 hxr.2, hwBuf,
          hhdr_unch HDR_WSTATE (by decide) (by decide) (by decide),
          hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
          hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide),
          hhdr_unch HDR_WPOS (by decide) (by decide) (by decide)]
      set bx := poolEntryBucketH st x
      have hbx_lt : bx < dictS k := by
        unfold bx poolEntryBucketH dictS; rw [← h.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hdrop_eq : (bucketEntries st1 bx).drop (st1.marr.getD (META_STRIDE * bx + 5) 0) =
          (bucketEntries st bx).drop (st.marr.getD (META_STRIDE * bx + 5) 0) :=
        hsnap_eq bx hbx_lt
      rw [hdrop_eq]
      by_cases hbx_b : bx = b
      · rw [hbx_b, hbe_b, hm_pend, List.take_succ_cons, List.mem_cons]; simp [hxe]
      · rw [hbe_ne bx hbx_b, hm_off5 bx hbx_lt hbx_b]; simp [hxe]
    · have hnot1 : ¬ inActiveQ st1 x := by
        unfold inActiveQ; dsimp only
        rintro (hm | ⟨_, ⟨_, hm⟩ | ⟨hws5, hm⟩⟩)
        · have hm' := mem_bucketEntries.mp (List.mem_of_mem_take hm)
          rw [hplen'] at hm'; omega
        · have hm' := mem_bucketEntries.mp (List.mem_of_mem_drop (List.mem_of_mem_take hm))
          rw [hplen'] at hm'; omega
        · rw [hhdr_unch HDR_WSTATE (by decide) (by decide) (by decide)] at hws5
          rw [hwBuf, hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide),
              hhdr_unch HDR_WPOS (by decide) (by decide) (by decide)] at hm
          have hbds := h.wBuf_commit_bounds hws5 hm
          omega
      have hnot0 : ¬ inActiveQ st x := fun hx0 => by
        have hbds := h.inActiveQ_bounds hx0; omega
      simp [hxe, hnot1, hnot0]

/-- Appending a new pool entry `(k1, k2, val)` at index `e = plen + 1` and running
`dictInsertNewFastMid` either overflows `Q_tab[bQ]` (setting `fallback = 1`) or preserves
`BigFastInv` advancing `iw` to `iw.arrive b`. -/
theorem insertNewFastMid_preserves_bigFastInv {w k k1 k2 val : ℕ}
    {st : DictBigState} {iw : IdealWorker} {scr' scr'' : List ℕ}
    (h : BigFastInv w k st iw)
    (hplen_lt : st.hdr.getD HDR_POOLLEN 0 < k)
    (hscr' : scr'.length = 815) (hscr'' : scr''.length = 815) :
    let plen := st.hdr.getD HDR_POOLLEN 0
    let stApp : DictBigState :=
      { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' }
    let r := dictInsertNewFastMid stApp k1 k2 (plen + 1) scr''
    let b := evalKeyBucketH st k1 k2
    (r.2 = false → r.1.hdr.getD HDR_FALLBACK 0 = 1 ∧
      ∀ j < dictBQ, st.qtab.getD (dictBQ * evalKeyBucketQ st k1 k2 + j) 0 ≠ 0) ∧
    (r.2 = true → BigFastInv w k r.1 (iw.arrive b)) := by
  intro plen stApp r b
  set bQ := evalKeyBucketQ st k1 k2
  have hhdr_len : st.hdr.length = 32 := h.wf.1
  have hpool_len : st.pool.length = 4 * k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpn_len : st.poolNext.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmarr_len : st.marr.length = META_STRIDE * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_len : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqtab_len : st.qtab.length = dictBQ * dictS k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwfApp : stApp.WF k := by
    rcases h.wf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
    exact ⟨by simp [stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr',
      by simp [stApp, poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
  have hwfMid : r.1.WF k := dictInsertNewFastMid_wf hwfApp hscr''
  have hApp_b : evalKeyBucketH stApp k1 k2 = b := by
    unfold evalKeyBucketH evalKeyZVal DictBigState.ps DictBigState.hCoeffs stApp
    simp only [inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_BWORD),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_BK),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_Q),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_CASE),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_M),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_LOGK)]
    rfl
  have hApp_bQ : evalKeyBucketQ stApp k1 k2 = bQ := by
    unfold evalKeyBucketQ evalKeyZVal DictBigState.ps DictBigState.hqCoeffs stApp
    simp only [inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_BWORD),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_BK),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_Q),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_CASE),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_M),
      inv_getD_set_ne (by decide : HDR_POOLLEN ≠ HDR_LOGK)]
    rfl
  have hb_lt : b < dictS k := by
    unfold b evalKeyBucketH dictS; rw [← h.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbQ_lt : bQ < dictS k := by
    unfold bQ evalKeyBucketQ dictS; rw [← h.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  -- First conjunct: failure case (`r.2 = false`)
  constructor
  · intro hrf
    have hq_fail : (qTabInsAux st.qtab bQ dictBQ (plen + 1)).2 = false := by
      unfold r dictInsertNewFastMid at hrf; dsimp only [stApp] at hrf
      rw [hApp_bQ] at hrf
      cases hq : (qTabInsAux st.qtab bQ dictBQ (plen + 1)).2 with
      | false => rfl
      | true =>
        simp only [hq, ↓reduceIte] at hrf
        split_ifs at hrf
    have hfb1 : r.1.hdr.getD HDR_FALLBACK 0 = 1 := by
      unfold r dictInsertNewFastMid; dsimp only [stApp]
      rw [hApp_bQ, hq_fail]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact inv_getD_set_self (by simp [hhdr_len, HDR_FALLBACK])
    exact ⟨hfb1, ((qTabInsAux_spec st.qtab bQ dictBQ (plen + 1)).2 hq_fail).2⟩
  · -- Second conjunct: success case (`r.2 = true`)
    intro hrt
    have hq_ok : (qTabInsAux st.qtab bQ dictBQ (plen + 1)).2 = true := by
      unfold r dictInsertNewFastMid at hrt; dsimp only [stApp] at hrt
      rw [hApp_bQ] at hrt
      cases hq : (qTabInsAux st.qtab bQ dictBQ (plen + 1)).2 with
      | true => rfl
      | false => simp only [hq, Bool.false_eq_true, ↓reduceIte] at hrt
    obtain ⟨jIns, hjIns_lt, hjIns_zero, hjIns_eq⟩ :=
      (qTabInsAux_spec st.qtab bQ dictBQ (plen + 1)).1 hq_ok
    set st1 := r.1
    set mb := META_STRIDE * b
    have hst1_fields :
        st1.a1s = st.a1s ∧ st1.a2s = st.a2s ∧ st1.pBuf = st.pBuf ∧ st1.muBuf = st.muBuf ∧
        st1.hBuf = st.hBuf ∧ st1.hqBuf = st.hqBuf ∧ st1.wg1Buf = st.wg1Buf ∧ st1.wg2Buf = st.wg2Buf ∧
        st1.woldg1Buf = st.woldg1Buf ∧ st1.woldg2Buf = st.woldg2Buf ∧
        st1.pool = poolWriteNew st.pool plen k1 k2 val ∧
        st1.poolNext = st.poolNext.set plen (st.marr.getD (mb + 7) 0) ∧
        st1.qtab = st.qtab.set (dictBQ * bQ + jIns) (plen + 1) ∧
        st1.wBuf = st.wBuf ∧ st1.pow2 = st.pow2 ∧ st1.arena = st.arena := by
      unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
      rw [hApp_b, hApp_bQ]
      have hqt_eq : (qTabInsAux st.qtab bQ dictBQ (plen + 1)).1 =
          st.qtab.set (dictBQ * bQ + jIns) (plen + 1) := hjIns_eq
      simp only [hq_ok, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hqt_eq, rfl, rfl, rfl⟩
    have hhdr_unch : ∀ idx, idx ≠ HDR_POOLLEN → idx ≠ HDR_TMPBQ → idx ≠ HDR_QTAIL →
        st1.hdr.getD idx 0 = st.hdr.getD idx 0 := by
      intro idx h1 h2 h3
      unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
      rw [hApp_b, hApp_bQ, hq_ok]; simp only [↓reduceIte]
      split_ifs
      · rw [inv_getD_set_ne (Ne.symm h3), inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
      · rw [inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
    have hplen' : st1.hdr.getD HDR_POOLLEN 0 = plen + 1 := by
      unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
      rw [hApp_b, hApp_bQ, hq_ok]; simp only [↓reduceIte]
      split_ifs
      · rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_POOLLEN])
      · rw [inv_getD_set_ne (by decide)]
        exact inv_getD_set_self (by simp [hhdr_len, HDR_POOLLEN])
    have hps' : st1.ps = st.ps := by
      unfold DictBigState.ps; rw [hst1_fields.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hmus' : st1.mus = st.mus := by
      unfold DictBigState.mus; rw [hst1_fields.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hhc' : st1.hCoeffs = st.hCoeffs := by
      unfold DictBigState.hCoeffs; rw [hst1_fields.2.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hhqc' : st1.hqCoeffs = st.hqCoeffs := by
      unfold DictBigState.hqCoeffs; rw [hst1_fields.2.2.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hwg1' : st1.wg1 = st.wg1 := by
      unfold DictBigState.wg1; rw [hst1_fields.2.2.2.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hwg2' : st1.wg2 = st.wg2 := by
      unfold DictBigState.wg2; rw [hst1_fields.2.2.2.2.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hwoldg1' : st1.woldg1 = st.woldg1 := by
      unfold DictBigState.woldg1; rw [hst1_fields.2.2.2.2.2.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    have hwoldg2' : st1.woldg2 = st.woldg2 := by
      unfold DictBigState.woldg2; rw [hst1_fields.2.2.2.2.2.2.2.2.2.1, hhdr_unch HDR_M (by decide) (by decide) (by decide)]
    -- Pool entry functions for old entries `1 ≤ x ≤ plen` vs new entry `plen + 1`
    have hpool_old : ∀ x, 1 ≤ x → x ≤ plen →
        st1.pool.getD (4 * (x - 1)) 0 = st.pool.getD (4 * (x - 1)) 0 ∧
        st1.pool.getD (4 * (x - 1) + 1) 0 = st.pool.getD (4 * (x - 1) + 1) 0 := by
      intro x hx1 hxp
      rw [hst1_fields.2.2.2.2.2.2.2.2.2.2.1]
      have hp := poolWriteNew_getD (pool := st.pool) (plen := plen) (k1 := k1) (k2 := k2) (val := val)
        (i := x - 1) (by omega)
      have hne : x - 1 ≠ plen := by omega
      exact ⟨by rw [hp.1]; simp [hne], by rw [hp.2.1]; simp [hne]⟩
    have hpool_new :
        st1.pool.getD (4 * plen) 0 = k1 ∧ st1.pool.getD (4 * plen + 1) 0 = k2 := by
      rw [hst1_fields.2.2.2.2.2.2.2.2.2.2.1]
      have hp := poolWriteNew_getD (pool := st.pool) (plen := plen) (k1 := k1) (k2 := k2) (val := val)
        (i := plen) (by omega)
      exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩
    have hbh_old : ∀ x, 1 ≤ x → x ≤ plen → poolEntryBucketH st1 x = poolEntryBucketH st x := by
      intro x hx1 hxp
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
      rw [(hpool_old x hx1 hxp).1, (hpool_old x hx1 hxp).2,
          hst1_fields.1, hst1_fields.2.1, hps', hhc',
          hhdr_unch HDR_BWORD (by decide) (by decide) (by decide),
          hhdr_unch HDR_LOGK (by decide) (by decide) (by decide),
          hhdr_unch HDR_BK (by decide) (by decide) (by decide),
          hhdr_unch HDR_Q (by decide) (by decide) (by decide),
          hhdr_unch HDR_CASE (by decide) (by decide) (by decide)]
    have hbq_old : ∀ x, 1 ≤ x → x ≤ plen → poolEntryBucketQ st1 x = poolEntryBucketQ st x := by
      intro x hx1 hxp
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
      rw [(hpool_old x hx1 hxp).1, (hpool_old x hx1 hxp).2,
          hst1_fields.1, hst1_fields.2.1, hps', hhqc',
          hhdr_unch HDR_BWORD (by decide) (by decide) (by decide),
          hhdr_unch HDR_LOGK (by decide) (by decide) (by decide),
          hhdr_unch HDR_BK (by decide) (by decide) (by decide),
          hhdr_unch HDR_Q (by decide) (by decide) (by decide),
          hhdr_unch HDR_CASE (by decide) (by decide) (by decide)]
    have hslot_old : ∀ g1 g2 cap x, 1 ≤ x → x ≤ plen →
        poolEntrySecSlot st1 g1 g2 cap x = poolEntrySecSlot st g1 g2 cap x := by
      intro g1 g2 cap x hx1 hxp
      unfold poolEntrySecSlot poolEntryZ
      rw [(hpool_old x hx1 hxp).1, (hpool_old x hx1 hxp).2,
          hst1_fields.1, hst1_fields.2.1, hps',
          hhdr_unch HDR_BWORD (by decide) (by decide) (by decide),
          hhdr_unch HDR_BK (by decide) (by decide) (by decide),
          hhdr_unch HDR_Q (by decide) (by decide) (by decide),
          hhdr_unch HDR_CASE (by decide) (by decide) (by decide)]
    have hbh_new : poolEntryBucketH st1 (plen + 1) = b := by
      unfold poolEntryBucketH poolEntryK1 poolEntryK2 b evalKeyBucketH
      simp only [Nat.add_sub_cancel, hpool_new.1, hpool_new.2,
        hst1_fields.1, hst1_fields.2.1, hps', hhc',
        hhdr_unch HDR_BWORD (by decide) (by decide) (by decide),
        hhdr_unch HDR_LOGK (by decide) (by decide) (by decide),
        hhdr_unch HDR_BK (by decide) (by decide) (by decide),
        hhdr_unch HDR_Q (by decide) (by decide) (by decide),
        hhdr_unch HDR_CASE (by decide) (by decide) (by decide)]
    have hbq_new : poolEntryBucketQ st1 (plen + 1) = bQ := by
      unfold poolEntryBucketQ poolEntryK1 poolEntryK2 bQ evalKeyBucketQ
      simp only [Nat.add_sub_cancel, hpool_new.1, hpool_new.2,
        hst1_fields.1, hst1_fields.2.1, hps', hhqc',
        hhdr_unch HDR_BWORD (by decide) (by decide) (by decide),
        hhdr_unch HDR_LOGK (by decide) (by decide) (by decide),
        hhdr_unch HDR_BK (by decide) (by decide) (by decide),
        hhdr_unch HDR_Q (by decide) (by decide) (by decide),
        hhdr_unch HDR_CASE (by decide) (by decide) (by decide)]
    -- `bucketEntries st1 j`
    have hbe_b : bucketEntries st1 b = (plen + 1) :: bucketEntries st b := by
      unfold bucketEntries
      rw [hplen', List.range_succ, List.reverse_append, List.map_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.filter_cons, hbh_new, decide_true, ↓reduceIte]
      apply congrArg (List.cons (plen + 1))
      refine List.filter_congr fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_reverse, List.mem_range] at hi
      rw [hbh_old (i + 1) (by omega) (by omega)]
    have hbe_ne : ∀ j, j ≠ b → bucketEntries st1 j = bucketEntries st j := by
      intro j hjb
      unfold bucketEntries
      rw [hplen', List.range_succ, List.reverse_append, List.map_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.filter_cons, hbh_new,
        decide_eq_false (Ne.symm hjb), Bool.false_eq_true, ↓reduceIte]
      refine List.filter_congr fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_reverse, List.mem_range] at hi
      rw [hbh_old (i + 1) (by omega) (by omega)]
    -- `marr` and `queue` properties
    have hmarr_props :
        st1.marr.getD (mb + 7) 0 = plen + 1 ∧
        st1.marr.getD (mb + 5) 0 = st.marr.getD (mb + 5) 0 + 1 ∧
        st1.marr.getD (mb + 6) 0 = 1 ∧
        (∀ idx, idx ≠ mb + 5 → idx ≠ mb + 6 → idx ≠ mb + 7 →
          st1.marr.getD idx 0 = st.marr.getD idx 0) ∧
        st1.hdr.getD HDR_QHEAD 0 ≤ st1.hdr.getD HDR_QTAIL 0 ∧
        (st1.queue.drop (st1.hdr.getD HDR_QHEAD 0)).take
          (st1.hdr.getD HDR_QTAIL 0 - st1.hdr.getD HDR_QHEAD 0) = (iw.arrive b).queue := by
      have hmb_lt : mb + 7 < st.marr.length := by rw [hmarr_len]; unfold mb META_STRIDE; omega
      have hm1_5 : (st.marr.set (META_STRIDE * b + 7) (plen + 1)).getD (META_STRIDE * b + 5) 0 =
          st.marr.getD (META_STRIDE * b + 5) 0 := inv_getD_set_ne (by omega)
      have hm2_6 : ((st.marr.set (META_STRIDE * b + 7) (plen + 1)).set (META_STRIDE * b + 5)
          (st.marr.getD (META_STRIDE * b + 5) 0 + 1)).getD (META_STRIDE * b + 6) 0 =
          st.marr.getD (META_STRIDE * b + 6) 0 := by
        rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]
      have hminQ_b := h.hMeta_inQ b hb_lt
      by_cases hinQ : (iw.buckets b).inQueue = true
      · have hinQ1 : st.marr.getD (META_STRIDE * b + 6) 0 = 1 := by rw [hminQ_b, hinQ]; rfl
        have hst1_m : st1.marr = (st.marr.set (mb + 7) (plen + 1)).set (mb + 5) (st.marr.getD (mb + 5) 0 + 1) := by
          unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
          rw [hApp_b, hApp_bQ, hq_ok, hm1_5, hm2_6, hinQ1]; simp only [one_ne_zero, ↓reduceIte]; rfl
        have hst1_q : st1.queue = st.queue := by
          unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
          rw [hApp_b, hApp_bQ, hq_ok, hm1_5, hm2_6, hinQ1]; simp only [one_ne_zero, ↓reduceIte]
        have hst1_qt : st1.hdr.getD HDR_QTAIL 0 = st.hdr.getD HDR_QTAIL 0 := by
          unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
          rw [hApp_b, hApp_bQ, hq_ok, hm1_5, hm2_6, hinQ1]; simp only [one_ne_zero, ↓reduceIte]
          rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
        refine ⟨by rw [hst1_m, inv_getD_set_ne (by omega), inv_getD_set_self hmb_lt],
          by rw [hst1_m, inv_getD_set_self (by simp; omega)],
          by rw [hst1_m, inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]; exact hinQ1,
          fun idx h5 _ h7 => by rw [hst1_m, inv_getD_set_ne (Ne.symm h5), inv_getD_set_ne (Ne.symm h7)],
          by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide), hst1_qt]; exact h.hQHead_le,
          by rw [hst1_q, hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide), hst1_qt]
             unfold IdealWorker.arrive; simp only [hinQ, ↓reduceIte]; exact h.hQueue_eq⟩
      · have hinQ0 : (iw.buckets b).inQueue = false := Bool.eq_false_iff.mpr hinQ
        have hinQ_m0 : st.marr.getD (META_STRIDE * b + 6) 0 = 0 := by rw [hminQ_b, hinQ0]; rfl
        have hst1_m : st1.marr = ((st.marr.set (mb + 7) (plen + 1)).set (mb + 5) (st.marr.getD (mb + 5) 0 + 1)).set (mb + 6) 1 := by
          unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
          rw [hApp_b, hApp_bQ, hq_ok, hm1_5, hm2_6, hinQ_m0]; simp only [↓reduceIte]; rfl
        have hst1_q : st1.queue = st.queue.set (st.hdr.getD HDR_QTAIL 0) b := by
          unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
          rw [hApp_b, hApp_bQ, hq_ok, hm1_5, hm2_6, hinQ_m0]; simp only [↓reduceIte]
          rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
        have hst1_qt : st1.hdr.getD HDR_QTAIL 0 = st.hdr.getD HDR_QTAIL 0 + 1 := by
          unfold st1 r dictInsertNewFastMid; dsimp only [stApp]
          rw [hApp_b, hApp_bQ, hq_ok, hm1_5, hm2_6, hinQ_m0]; simp only [↓reduceIte]
          rw [inv_getD_set_self (by simp [hhdr_len, HDR_QTAIL]),
              inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]
        have hqt_lt_q : st.hdr.getD HDR_QTAIL 0 < st.queue.length := by
          have := h.qTail_le_plen.2; omega
        refine ⟨by rw [hst1_m, inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_self hmb_lt],
          by rw [hst1_m, inv_getD_set_ne (by omega), inv_getD_set_self (by simp; omega)],
          by rw [hst1_m, inv_getD_set_self (by simp; omega)],
          fun idx h5 h6 h7 => by
            rw [hst1_m, inv_getD_set_ne (Ne.symm h6), inv_getD_set_ne (Ne.symm h5), inv_getD_set_ne (Ne.symm h7)],
          by rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide), hst1_qt]
             have := h.hQHead_le; omega,
          by
            rw [hst1_q, hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide), hst1_qt,
                queue_drop_take_set_tail h.hQHead_le hqt_lt_q h.hQueue_eq]
            unfold IdealWorker.arrive; simp only [hinQ0, Bool.false_eq_true, ↓reduceIte]⟩
    obtain ⟨hm_head, hm_pend, hm_inQ, hm_other, hqh_le', hq_eq'⟩ := hmarr_props
    have hm_off : ∀ j < dictS k, ∀ off < META_STRIDE,
        (j = b → off ≠ 5 ∧ off ≠ 6 ∧ off ≠ 7) →
        st1.marr.getD (META_STRIDE * j + off) 0 = st.marr.getD (META_STRIDE * j + off) 0 := by
      intro j _ off hoff hcond
      apply hm_other <;>
      · intro heq; unfold mb META_STRIDE at heq hoff
        by_cases hjb : j = b
        · subst hjb; have := hcond rfl; omega
        · rcases Nat.lt_or_gt_of_ne hjb with hlt | hgt <;> omega
    have hsnap_eq : ∀ j < dictS k, activeSnap st1 j = activeSnap st j := by
      intro j hj
      unfold activeSnap
      by_cases hjb : j = b
      · subst hjb; rw [hbe_b, show st1.marr.getD (META_STRIDE * b + 5) 0 =
          st.marr.getD (META_STRIDE * b + 5) 0 + 1 from hm_pend, List.drop_succ_cons]
      · rw [hbe_ne j hjb, hm_off j hj 5 (by unfold META_STRIDE; omega) (fun h => absurd h hjb)]
    have hinst_eq : ∀ j < dictS k, installedEntries st1 j = installedEntries st j := by
      intro j hj
      unfold installedEntries
      have h0 := hm_off j hj 0 (by unfold META_STRIDE; omega) (by omega)
      rw [show META_STRIDE * j = META_STRIDE * j + 0 by omega, h0]
      by_cases hjb : j = b
      · subst hjb
        rw [hbe_b]
        have hac := h.hBucket_acct b hb_lt
        have hmi := h.hMeta_inst b hb_lt
        have hinst_le : st.marr.getD (META_STRIDE * b) 0 ≤ (bucketEntries st b).length := by
          unfold bucketAccounted at hac; omega
        rw [List.length_cons, show (bucketEntries st b).length + 1 - st.marr.getD (META_STRIDE * b + 0) 0 =
          ((bucketEntries st b).length - st.marr.getD (META_STRIDE * b + 0) 0) + 1 by simp only [add_zero]; omega]
        simp only [List.drop_succ_cons, add_zero]
      · rw [hbe_ne j hjb]
    have hmg_eq : ∀ j < dictS k,
        metaG1 st1.marr j (st.hdr.getD HDR_M 0) = metaG1 st.marr j (st.hdr.getD HDR_M 0) ∧
        metaG2 st1.marr j (st.hdr.getD HDR_M 0) = metaG2 st.marr j (st.hdr.getD HDR_M 0) := fun j hj =>
      metaG_eq_of_off hmarr_len hwfMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.hHash.2.2.2.2.2.2.1 hj
        (fun off hoff hge8 => hm_off j hj off hoff (by omega))
    -- `IsChain` for `st1.poolNext`
    have hchain_pres : ∀ cur xs, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ plen) →
        IsChain st.poolNext cur xs → IsChain st1.poolNext cur xs := fun cur xs hbd hc => by
      rw [hst1_fields.2.2.2.2.2.2.2.2.2.2.2.1]
      exact isChain_set_outside cur xs hbd hc
    -- `ArenaHolds` transfer from `st` to `st1` (for entries in `[1, plen]`)
    have harena_transfer : ∀ ptr cap g1 g2 es,
        ArenaHolds st st.arena ptr cap g1 g2 es →
        ArenaHolds st1 st1.arena ptr cap g1 g2 es := by
      intro ptr cap g1 g2 es ha
      rw [hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      refine ⟨fun x hx => ?_, fun j hj hnz => ?_⟩
      · obtain ⟨hx1, hx_le, hget⟩ := ha.1 x hx
        rw [hplen', hslot_old g1 g2 cap x hx1 hx_le]
        exact ⟨hx1, by omega, hget⟩
      · obtain ⟨x, hx, hxeq, hxs⟩ := ha.2 j hj hnz
        obtain ⟨hx1, hx_le, _⟩ := ha.1 x hx
        exact ⟨x, hx, hxeq, by rw [hslot_old g1 g2 cap x hx1 hx_le]; exact hxs⟩
    -- `inActiveQ st1 x ↔ x = plen + 1 ∨ inActiveQ st x`
    have hinQ_iff : ∀ x, inActiveQ st1 x ↔ x = plen + 1 ∨ inActiveQ st x :=
      insertNewFastMid_inActiveQ_iff h hplen' hhdr_unch hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hbh_old hbh_new hbe_b hbe_ne hm_pend
        (fun j hj hjb => hm_off j hj 5 (by unfold META_STRIDE; omega) (fun h => absurd h hjb))
        hsnap_eq
    have hwk' : WorkerInv (dictS k) (iw.arrive b) := h.hWorker.arrive hb_lt
    have harr_bkt : ∀ j,
        ((iw.arrive b).buckets j).installed = (iw.buckets j).installed ∧
        ((iw.arrive b).buckets j).capExp = (iw.buckets j).capExp ∧
        ((iw.arrive b).buckets j).hasAlt = (iw.buckets j).hasAlt ∧
        ((iw.arrive b).buckets j).pending = (iw.buckets j).pending + (if j = b then 1 else 0) ∧
        ((iw.arrive b).buckets j).inQueue = (if j = b then true else (iw.buckets j).inQueue) := by
      intro j
      unfold IdealWorker.arrive; dsimp only
      by_cases hjb : j = b
      · subst hjb; rw [Function.update_self]; simp
      · rw [Function.update_of_ne hjb]; simp [hjb]
    have hqtab_pres := insertNewFastMid_qtab_pres h hplen' hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.1
      hbQ_lt hjIns_lt hjIns_zero hbq_old hbq_new hinQ_iff
    refine ⟨hwfMid, h.hk, h.hmem_w,
      (hhdr_unch HDR_FALLBACK (by decide) (by decide) (by decide)).trans h.hfb,
      (hhdr_unch HDR_K (by decide) (by decide) (by decide)).trans h.hK,
      (hhdr_unch HDR_MODE (by decide) (by decide) (by decide)).trans h.hMode,
      by rw [hplen']; omega,
      (hhdr_unch HDR_LOGK (by decide) (by decide) (by decide)).trans h.hLogK,
      (hhdr_unch HDR_S (by decide) (by decide) (by decide)).trans h.hS,
      (hhdr_unch HDR_BK (by decide) (by decide) (by decide)).trans h.hBk,
      (hhdr_unch HDR_Q (by decide) (by decide) (by decide)).trans h.hQ,
      (hhdr_unch HDR_ARENAMAX (by decide) (by decide) (by decide)).trans h.hArenaMax,
      (hhdr_unch HDR_MAXBKT (by decide) (by decide) (by decide)).trans h.hMaxBkt,
      by rw [hst1_fields.1, hst1_fields.2.1, hps', hmus']
         exact dictHashValid_congr_hdr h.hHash hwfMid.1
           (hhdr_unch HDR_BWORD (by decide) (by decide) (by decide))
           (hhdr_unch HDR_LOGK (by decide) (by decide) (by decide))
           (hhdr_unch HDR_BK (by decide) (by decide) (by decide))
           (hhdr_unch HDR_Q (by decide) (by decide) (by decide))
           (hhdr_unch HDR_M (by decide) (by decide) (by decide))
           (hhdr_unch HDR_CASE (by decide) (by decide) (by decide)),
      by rw [hhc', hps', hhdr_unch HDR_M (by decide) (by decide) (by decide)]; exact h.hHCoeffs,
      by rw [hhqc', hps', hhdr_unch HDR_M (by decide) (by decide) (by decide)]; exact h.hHQCoeffs,
      hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ h.hPow2,
      hwk', hqh_le',
      by
        rw [hhdr_unch HDR_QHEAD (by decide) (by decide) (by decide)]
        have hsum_eq : ∑ j ∈ Finset.range (dictS k), ((iw.arrive b).buckets j).installed =
            ∑ j ∈ Finset.range (dictS k), (iw.buckets j).installed :=
          Finset.sum_congr rfl fun j _ => (harr_bkt j).1
        rw [hsum_eq]; exact h.hQHead_bound,
      hq_eq',
      fun j hj => by
        rw [show META_STRIDE * j = META_STRIDE * j + 0 by omega,
            hm_off j hj 0 (by unfold META_STRIDE; omega) (by omega), (harr_bkt j).1]
        exact h.hMeta_inst j hj,
      fun j hj => by
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega), (harr_bkt j).2.1]
        exact h.hMeta_cap j hj,
      fun j hj => by
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega)]; exact h.hMeta_cap_le j hj,
      fun j hj e he => by
        rw [(harr_bkt j).2.1] at he; rw [(harr_bkt j).1]; exact h.hMeta_cap_some j hj e he,
      fun j hj he => by
        rw [(harr_bkt j).2.1] at he; rw [(harr_bkt j).1]; exact h.hMeta_cap_none j hj he,
      fun j hj => by
        rw [hm_off j hj 3 (by unfold META_STRIDE; omega) (by omega), (harr_bkt j).2.2.1]
        exact h.hMeta_hasAlt j hj,
      fun j hj ha => by
        rw [(harr_bkt j).2.2.1] at ha; rw [(harr_bkt j).2.1]; exact h.hMeta_hasAlt_cap j hj ha,
      fun j hj => by
        rw [(harr_bkt j).2.2.2.1]
        by_cases hjb : j = b
        · subst hjb; rw [hm_pend, h.hMeta_pend b hb_lt]; simp
        · rw [hm_off j hj 5 (by unfold META_STRIDE; omega) (fun h => absurd h hjb), h.hMeta_pend j hj]; simp [hjb],
      fun j hj => by
        rw [(harr_bkt j).2.2.2.2]
        by_cases hjb : j = b
        · subst hjb; rw [hm_inQ]; simp
        · rw [hm_off j hj 6 (by unfold META_STRIDE; omega) (fun h => absurd h hjb), h.hMeta_inQ j hj]; simp [hjb],
      fun j hj => by
        have hba := h.hBucket_acct j hj
        unfold bucketAccounted at hba ⊢
        have hph_eq : (iw.arrive b).phase = iw.phase := rfl
        rw [(harr_bkt j).1, (harr_bkt j).2.2.2.1, hph_eq]
        by_cases hjb : j = b
        · subst hjb; rw [hbe_b, List.length_cons]; simp only [↓reduceIte]; omega
        · rw [hbe_ne j hjb]; simp only [hjb, ↓reduceIte, add_zero]; exact hba,
      fun j hj => by
        by_cases hjb : j = b
        · subst hjb; rw [hbe_b, hm_head, hst1_fields.2.2.2.2.2.2.2.2.2.2.2.1]
          have hnot : plen + 1 ∉ bucketEntries st b := fun hm => by
            have := (mem_bucketEntries.mp hm).2.1; omega
          have := IsChain.cons_set (h.hChain b hb_lt) (e := plen + 1) (by omega) (by rw [hpn_len]; omega) hnot
          simpa [mb] using this
        · rw [hbe_ne j hjb, hm_off j hj 7 (by unfold META_STRIDE; omega) (fun h => absurd h hjb)]
          exact hchain_pres _ _ (fun x hx => by
            have m := mem_bucketEntries.mp hx; exact ⟨m.1, m.2.1⟩) (h.hChain j hj),
      fun j hj hne => by
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega)] at hne
        dsimp only
        rw [hhdr_unch HDR_M (by decide) (by decide) (by decide),
            (hmg_eq j hj).1, (hmg_eq j hj).2, hps']
        exact h.hMeta_g j hj hne,
      ?_,
      (hhdr_unch HDR_ARENA (by decide) (by decide) (by decide)).trans h.hArena_eq,
      h.hArena_le, hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm ▸ h.hArena_tail_zero,
      fun j hj => by
        dsimp only
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega),
            hm_off j hj 2 (by unfold META_STRIDE; omega) (by omega),
            hm_off j hj 4 (by unfold META_STRIDE; omega) (by omega), (harr_bkt j).2.2.1]
        exact h.hSlices_in j hj,
      fun b1 hb1 b2 hb2 hne => by
        dsimp only
        rw [hm_off b1 hb1 1 (by unfold META_STRIDE; omega) (by omega),
            hm_off b1 hb1 2 (by unfold META_STRIDE; omega) (by omega),
            hm_off b1 hb1 4 (by unfold META_STRIDE; omega) (by omega),
            hm_off b2 hb2 1 (by unfold META_STRIDE; omega) (by omega),
            hm_off b2 hb2 2 (by unfold META_STRIDE; omega) (by omega),
            hm_off b2 hb2 4 (by unfold META_STRIDE; omega) (by omega),
            (harr_bkt b1).2.2.1, (harr_bkt b2).2.2.1]
        exact h.hSlices_disj b1 hb1 b2 hb2 hne,
      fun hws_in => by
        dsimp only at hws_in ⊢
        rw [hhdr_unch HDR_WSTATE (by decide) (by decide) (by decide)] at hws_in
        rw [hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
            hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
            hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
            hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide)]
        have hws := h.hWorkSlice hws_in
        refine ⟨hws.1, fun j hj => ?_⟩
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega),
            hm_off j hj 2 (by unfold META_STRIDE; omega) (by omega),
            hm_off j hj 4 (by unfold META_STRIDE; omega) (by omega), (harr_bkt j).2.2.1]
        exact hws.2 j hj,
      fun j hj ha hnot j0 hj0 => by
        rw [(harr_bkt j).2.2.1] at ha
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega)] at hj0
        rw [hm_off j hj 4 (by unfold META_STRIDE; omega) (by omega),
            hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        exact h.hAltZero j hj ha (fun hbad => hnot (by
          rw [hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
              hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide),
              hhdr_unch HDR_WSTATE (by decide) (by decide) (by decide),
              hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
              hm_off j hj 4 (by unfold META_STRIDE; omega) (by omega)]
          exact hbad)) j0 hj0,
      fun j hj hne => by
        rw [hm_off j hj 1 (by unfold META_STRIDE; omega) (by omega)] at hne ⊢
        rw [hm_off j hj 2 (by unfold META_STRIDE; omega) (by omega),
            hhdr_unch HDR_M (by decide) (by decide) (by decide),
            (hmg_eq j hj).1, (hmg_eq j hj).2, hinst_eq j hj]
        exact harena_transfer _ _ _ _ _ (h.hCurTable j hj hne),
      by
        dsimp only
        rw [hhdr_unch HDR_WSTATE (by decide) (by decide) (by decide),
            hhdr_unch HDR_WNEWPTR (by decide) (by decide) (by decide),
            hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
            hhdr_unch HDR_WPOS (by decide) (by decide) (by decide),
            hhdr_unch HDR_WCOLL (by decide) (by decide) (by decide),
            hhdr_unch HDR_WOLDPTR (by decide) (by decide) (by decide),
            hhdr_unch HDR_WOLDCAP (by decide) (by decide) (by decide),
            hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide),
            hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide),
            hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide),
            hwg1', hwg2', hwoldg1', hwoldg2',
            hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hwt := h.hWorkTable; dsimp only at hwt
        exact ⟨fun h2 => by rw [hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hwt.1 h2,
          fun h3 => harena_transfer _ _ _ _ _ (hwt.2.1 h3),
          fun h4 => harena_transfer _ _ _ _ _ (hwt.2.2.1 h4),
          fun h5 hissw => harena_transfer _ _ _ _ _ (hwt.2.2.2 h5 hissw)⟩,
      hqtab_pres.1, hqtab_pres.2.1, hqtab_pres.2.2⟩
    -- Prove `hPhase` (unchanged phase!)
    · dsimp only
      rw [hhdr_unch HDR_WSTATE (by decide) (by decide) (by decide),
          hhdr_unch HDR_WBKT (by decide) (by decide) (by decide),
          hhdr_unch HDR_WBATCH (by decide) (by decide) (by decide),
          hhdr_unch HDR_WOLDINST (by decide) (by decide) (by decide),
          hhdr_unch HDR_WNEWINST (by decide) (by decide) (by decide),
          hhdr_unch HDR_WPOS (by decide) (by decide) (by decide),
          hhdr_unch HDR_WLISTCUR (by decide) (by decide) (by decide),
          hhdr_unch HDR_WNEWCAP (by decide) (by decide) (by decide),
          hhdr_unch HDR_WISSWAP (by decide) (by decide) (by decide),
          hhdr_unch HDR_WCOLL (by decide) (by decide) (by decide),
          hhdr_unch HDR_WOLDPTR (by decide) (by decide) (by decide),
          hhdr_unch HDR_WOLDCAP (by decide) (by decide) (by decide),
          hwg1', hwg2', hwoldg1', hwoldg2',
          hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps']
      have hph := h.hPhase; dsimp only at hph
      have hwbSlot_eq : ∀ ncap ni,
          ni ≤ st.wBuf.length →
          st.wBuf.take ni = activeSnap st (st.hdr.getD HDR_WBKT 0) →
          st.hdr.getD HDR_WBKT 0 < dictS k →
          firstCollIdx (wBufSlot st1 st.wg1 st.wg2 ncap) ni =
            firstCollIdx (wBufSlot st st.wg1 st.wg2 ncap) ni := fun ncap ni hle_ni hwb_f _ =>
        firstCollIdx_wBufSlot_congr hst1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (hslot_old st.wg1 st.wg2 ncap) hle_ni hwb_f
      have hphase_eq : (iw.arrive b).phase = iw.phase := rfl
      rw [hphase_eq]
      cases hp : iw.phase with
      | idle => rw [hp] at hph; exact hph
      | copy b0 bs0 oi0 rem0 =>
        rw [hp] at hph; dsimp only
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hph
        rw [hsnap_eq b0 h2, (harr_bkt b0).1]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
          hchain_pres _ _ (fun x hx => by
            have m := mem_bucketEntries.mp (List.mem_of_mem_drop (List.mem_of_mem_drop hx))
            exact ⟨m.1, m.2.1⟩) h12⟩
      | pickG b0 bs0 oi0 ni0 td0 =>
        rw [hp] at hph; dsimp only
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hph
        rw [hsnap_eq b0 h2, (harr_bkt b0).1, (harr_bkt b0).2.1,
            hm_off b0 h2 1 (by unfold META_STRIDE; omega) (by omega)]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      | insertG b0 bs0 oi0 ni0 td0 rem0 fl0 =>
        rw [hp] at hph; dsimp only
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
          h17, h18, h19, h20, h21, h22⟩ := hph
        have hni0_le : ni0 ≤ st.wBuf.length := by
          have hba := h.hBucket_acct b0 h2; unfold bucketAccounted at hba; rw [hp] at hba
          simp only [↓reduceIte] at hba
          have hsum := bucketEntries_sum_length h.hLogK
          have hble : (bucketEntries st b0).length ≤ st.hdr.getD HDR_POOLLEN 0 := by
            have hmem : b0 ∈ Finset.range (dictS k) := Finset.mem_range.mpr h2
            calc (bucketEntries st b0).length
                ≤ ∑ j ∈ Finset.range (dictS k), (bucketEntries st j).length :=
                  Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
                    (fun _ _ => Nat.zero_le _) hmem
              _ = st.hdr.getD HDR_POOLLEN 0 := hsum
          have hwbl : st.wBuf.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          omega
        have hfc := hwbSlot_eq (st.hdr.getD HDR_WNEWCAP 0) ni0 hni0_le (h3.symm ▸ h10) (h3.symm ▸ h2)
        rw [hsnap_eq b0 h2, (harr_bkt b0).1, (harr_bkt b0).2.1,
            hm_off b0 h2 1 (by unfold META_STRIDE; omega) (by omega), hfc]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
          h17, h18, h19, h20, h21, h22⟩
      | clearG b0 bs0 oi0 ni0 td0 rem0 =>
        rw [hp] at hph; dsimp only
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
          h17, h18, h19, h20, h21, h22, h23⟩ := hph
        rw [hsnap_eq b0 h2, (harr_bkt b0).1, (harr_bkt b0).2.1,
            hm_off b0 h2 1 (by unfold META_STRIDE; omega) (by omega)]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
          h17, h18, h19, h20, h21, h22, h23⟩
      | commit b0 bs0 rem0 =>
        rw [hp] at hph; dsimp only
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hph
        rw [hsnap_eq b0 h2, (harr_bkt b0).1, (harr_bkt b0).2.2.1,
            hm_off b0 h2 1 (by unfold META_STRIDE; omega) (by omega),
            hm_off b0 h2 4 (by unfold META_STRIDE; omega) (by omega)]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ### 7. Unified `DictFullInv` and unconditional preservation across all operations -/

/-- Big-mode invariant passed as `I` to `dictInsert` / `dictInsertNewFast`: whenever `fallback = 0`,
`BigFastInv` holds for some `iw : IdealWorker`. -/
def BigInv (w k : ℕ) (st : DictBigState) : Prop :=
  st.hdr.getD HDR_FALLBACK 0 = 0 → ∃ iw, BigFastInv w k st iw

/-- Full dictionary invariant across both small (`k < K0`) and big (`k ≥ K0`) modes, combining
unconditional `PoolInv` (exact semantic correctness for every random tape) with `BigInv`
(fast-path invariant whenever `fallback = 0`). -/
def DictFullInv (w k : ℕ) (ms : DictMemState) (ds : DictState) : Prop :=
  PoolInv w k ms ds ∧
  match ms with
  | .small _ => True
  | .big st => BigInv w k st

theorem DictFullInv.of_postCreate {w k bWord : ℕ} {ms : DictMemState}
    (hk1 : 1 ≤ k) (hmem : dictMemSize k < 2 ^ w) (h : DictPostCreate w k bWord ms) :
    DictFullInv w k ms DictState.empty := by
  refine ⟨PoolInv.of_postCreate hk1 hmem h, ?_⟩
  cases ms with
  | small st => trivial
  | big st =>
    intro hfb
    exact ⟨IdealWorker.empty, BigFastInv.of_postCreate h.1 hmem h.2 hfb⟩

theorem DictFullInv.toFindReady {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : DictFullInv w k ms ds) : DictFindReady w k ms := by
  cases ms with
  | small st =>
    have hlt : k < K0 := h.1.hShape
    have hmode : st.hdr.getD HDR_MODE 0 = 0 := by
      have hm := h.1.hMode; dsimp only [DictMemState.hdr] at hm; simp [hlt] at hm; exact hm
    have h4w : 4 < 2 ^ w := by
      have hm := h.1.hmem_w; unfold dictMemSize at hm; omega
    exact ⟨h.1.hk1, hlt, h.1.hwf.2, h.1.hK, hmode, h.1.hPlen, h4w⟩
  | big st =>
    have hge : K0 ≤ k := h.1.hShape.1
    have hnot : ¬ k < K0 := by omega
    have hmode : st.hdr.getD HDR_MODE 0 = 1 := by
      have hm := h.1.hMode; dsimp only [DictMemState.hdr] at hm; simp [hnot] at hm; exact hm
    refine ⟨hge, h.1.hwf.2, h.1.hK, hmode, h.1.hShape.2, h.1.hPlen, h.1.hmem_w, fun hfb => ?_⟩
    obtain ⟨iw, hbf⟩ := h.2 hfb
    exact hbf.toFindSafe

theorem DictFullInv.findEntryVal_eq {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : DictFullInv w k ms ds) (k1 k2 : ℕ) :
    dictFindEntryVal ms k1 k2 = poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2 := by
  cases ms with
  | small st => rfl
  | big st =>
    unfold dictFindEntryVal
    dsimp only
    split_ifs with hfb
    · rfl
    · push Not at hfb
      obtain ⟨iw, hbf⟩ := h.2 hfb
      exact hbf.findFast_eq_poolFindIdx h.1 k1 k2

theorem DictFullInv.findEntryVal_bound {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : DictFullInv w k ms ds) (k1 k2 : ℕ) :
    dictFindEntryVal ms k1 k2 ≠ 0 → 4 * dictFindEntryVal ms k1 k2 ≤ ms.pool.length := by
  intro hne
  rw [h.findEntryVal_eq] at hne ⊢
  have hle := poolFindIdx_le ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2
  have hpl := h.1.hPlen
  have hpool_len := h.1.pool_length
  omega

theorem DictFullInv.lookup_preserves {w k : ℕ} {ms ms' : DictMemState} {ds : DictState}
    (h : DictFullInv w k ms ds)
    (hpost : match ms, ms' with
      | .small st, .small st' => st' = st
      | .big st, .big st' => ∃ scr', scr'.length = 815 ∧ st' = { st with scr := scr' }
      | _, _ => False) :
    DictFullInv w k ms' ds ∧ ms'.hdr.getD HDR_POOLLEN 0 = ms.hdr.getD HDR_POOLLEN 0 := by
  cases ms with
  | small st =>
    cases ms' with
    | small st' =>
      dsimp only at hpost; rw [hpost]; exact ⟨h, rfl⟩
    | big _ => exact False.elim hpost
  | big st =>
    cases ms' with
    | small _ => exact False.elim hpost
    | big st' =>
      dsimp only at hpost
      obtain ⟨scr', hscr', rfl⟩ := hpost
      refine ⟨⟨h.1.with_scr hscr', fun hfb => ?_⟩, rfl⟩
      obtain ⟨iw, hbf⟩ := h.2 hfb
      exact ⟨iw, hbf.congr_scr_val_pres
        (by rcases hbf.wf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
            exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr', w13, w14, w15, w16, w17, w18, w19, w20, w21⟩)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ => ⟨rfl, rfl⟩)⟩

theorem DictFullInv.lookup_ans {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : DictFullInv w k ms ds) (k1 k2 out0 : ℕ) :
    dictLookupRes ms k1 k2 out0 =
      match ds (k1, k2) with | none => (0, out0) | some v => (1, v) :=
  h.1.lookup_correct k1 k2 out0 (h.findEntryVal_eq k1 k2)

theorem DictFullInv.delete_preserves {w k : ℕ} {ms ms' : DictMemState} {ds : DictState}
    {k1 k2 : ℕ} (h : DictFullInv w k ms ds) (hwf' : ms'.WF k)
    (hpost : match ms, ms' with
      | .small st, .small st' => st' = { st with pool := dictDeletePool (.small st) k1 k2 }
      | .big st, .big st' => ∃ scr', scr'.length = 815 ∧
          st' = { st with pool := dictDeletePool (.big st) k1 k2, scr := scr' }
      | _, _ => False) :
    DictFullInv w k ms' (DictOp.delete k1 k2 |>.eval ds).1 ∧
    ms'.hdr.getD HDR_POOLLEN 0 = ms.hdr.getD HDR_POOLLEN 0 := by
  have he_eq := h.findEntryVal_eq k1 k2
  cases ms with
  | small st =>
    cases ms' with
    | small st' =>
      dsimp only at hpost
      have hpool' := h.1.delete_preserves k1 k2 he_eq hwf' hpost
      refine ⟨⟨hpool', trivial⟩, by rw [hpost]; rfl⟩
    | big _ => exact False.elim hpost
  | big st =>
    cases ms' with
    | small _ => exact False.elim hpost
    | big st' =>
      dsimp only at hpost
      have hpool' := h.1.delete_preserves k1 k2 he_eq hwf' hpost
      obtain ⟨scr', hscr', hst'⟩ := hpost
      refine ⟨⟨hpool', fun hfb => ?_⟩, by rw [hst']; rfl⟩
      have hfb0 : st.hdr.getD HDR_FALLBACK 0 = 0 := by rw [hst'] at hfb; exact hfb
      obtain ⟨iw, hbf⟩ := h.2 hfb0
      refine ⟨iw, hbf.congr_scr_val_pres hwf'.2
        (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
        (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
        (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
        (by rw [hst']) (by rw [hst']) (by rw [hst']) ?_⟩
      intro x
      rw [hst']; unfold dictDeletePool; dsimp only
      split_ifs with he0
      · exact ⟨rfl, rfl⟩
      · have he1 : 1 ≤ dictFindEntryVal (.big st) k1 k2 := by omega
        exact ⟨inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)⟩

theorem DictFullInv.insert_pre {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : DictFullInv w k ms ds) (k1 k2 val : ℕ)
    (hplen_lt : dictFindEntryVal ms k1 k2 = 0 → ms.hdr.getD HDR_POOLLEN 0 < k) :
    let e := dictFindEntryVal ms k1 k2
    let plen := ms.hdr.getD HDR_POOLLEN 0
    DictFindReady w k ms ∧
    (e ≠ 0 → 4 * e ≤ ms.pool.length) ∧
    (e = 0 → plen < k) ∧
    (match ms with
     | .big st =>
       e = 0 → st.hdr.getD HDR_FALLBACK 0 = 0 →
         ∀ scr', scr'.length = 815 →
           DictInsertNewFastPre w k k1 k2 (plen + 1)
             { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                       pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' } (BigInv w k)
     | .small _ => True) := by
  refine ⟨h.toFindReady, h.findEntryVal_bound k1 k2, hplen_lt, ?_⟩
  cases ms with
  | small st => trivial
  | big st =>
    intro he0 hfb scr' hscr'
    have hpl_lt := hplen_lt he0
    obtain ⟨iw, hbf⟩ := h.2 hfb
    set plen := st.hdr.getD HDR_POOLLEN 0
    set stApp : DictBigState :=
      { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' }
    have hwfApp : stApp.WF k := by
      rcases hbf.wf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
      exact ⟨by simp [stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr',
        by simp [stApp, poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
    have hhdr_len : st.hdr.length = 32 := hbf.wf.1
    have hq_len : st.queue.length = 2 * k + 1 := hbf.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hekb0 := hbf.toEvalKeyBucketsPre
    have hekbApp : EvalKeyBucketsPre w stApp := by
      have hps_app : stApp.ps = st.ps := by
        unfold DictBigState.ps; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      have hmus_app : stApp.mus = st.mus := by
        unfold DictBigState.mus; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      have hhc_app : stApp.hCoeffs = st.hCoeffs := by
        unfold DictBigState.hCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      have hhqc_app : stApp.hqCoeffs = st.hqCoeffs := by
        unfold DictBigState.hqCoeffs; dsimp only [stApp]; rw [inv_getD_set_ne (by decide)]
      refine ⟨hwfApp.1, hwfApp.2.1, hwfApp.2.2.1, hwfApp.2.2.2.1, hwfApp.2.2.2.2.1,
        hwfApp.2.2.2.2.2.1, hwfApp.2.2.2.2.2.2.1, hwfApp.2.2.2.2.2.2.2.1, hwfApp.2.2.2.2.2.2.2.2.1,
        hwfApp.2.2.2.2.2.2.2.2.2.1, hwfApp.2.2.2.2.2.2.2.2.2.2.1, hscr', ?_, ?_, ?_⟩
      · rw [hps_app, hmus_app]
        exact dictHashValid_congr_hdr hbf.hHash hwfApp.1
          (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide))
          (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide))
          (inv_getD_set_ne (by decide)) (inv_getD_set_ne (by decide))
      · rw [hhc_app, hps_app, inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hbf.hBk]
        exact hbf.hHCoeffs
      · rw [hhqc_app, hps_app, inv_getD_set_ne (by decide), inv_getD_set_ne (by decide), hbf.hBk]
        exact hbf.hHQCoeffs
    have hb_lt : evalKeyBucketH stApp k1 k2 < dictS k := by
      unfold evalKeyBucketH dictS
      rw [show stApp.hdr.getD HDR_LOGK 0 = dictLogK k by rw [inv_getD_set_ne (by decide)]; exact hbf.hLogK]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpl_lt' : plen < k := hpl_lt
    have hpend_le : st.marr.getD (META_STRIDE * evalKeyBucketH stApp k1 k2 + 5) 0 ≤ k := by
      have h1 := hbf.hMeta_pend _ hb_lt
      have h2 := hbf.hBucket_acct _ hb_lt
      have h3 := bucketEntries_sum_length hbf.hLogK
      have h4 : (bucketEntries st (evalKeyBucketH stApp k1 k2)).length ≤ plen := by
        change (bucketEntries st (evalKeyBucketH stApp k1 k2)).length ≤ st.hdr.getD HDR_POOLLEN 0
        rw [← h3]
        exact Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb_lt)
      unfold bucketAccounted at h2; omega
    have h2k_w : 2 * k + 1 < 2 ^ w := by
      have := hbf.hmem_w; unfold dictMemSize at this; omega
    refine ⟨hwfApp, hbf.hk, hbf.hmem_w,
      (inv_getD_set_ne (by decide)).trans hbf.hK,
      (inv_getD_set_ne (by decide)).trans hbf.hS,
      (inv_getD_set_ne (by decide)).trans hbf.hLogK,
      hekbApp, by omega, by omega,
      by dsimp only [stApp, plen, DictMemState.hdr] at hpend_le ⊢; omega,
      fun _ => by
        have hqt := hbf.qTail_le_plen.2
        dsimp only [stApp]
        rw [inv_getD_set_ne (by decide)]
        exact ⟨by omega, by omega⟩,
      fun scr'' hscr'' hok => by
        intro _
        exact ⟨iw.arrive (evalKeyBucketH st k1 k2),
          (insertNewFastMid_preserves_bigFastInv hbf hpl_lt hscr' hscr'').2 hok⟩,
      fun s hs hfb_s => by
        obtain ⟨iw_s, hbf_s⟩ := hs hfb_s
        exact hbf_s.toBgStepSafe,
      fun s s' hs hfb_s hstep => by
        intro hfb_s'
        obtain ⟨iw_s, hbf_s⟩ := hs hfb_s
        rcases bgStepPost_preserves_bigFastInv (fun _ => 0) hbf_s hstep with hne | hinv'
        · exact absurd hfb_s' hne
        · exact ⟨_, hinv'⟩⟩

theorem DictFullInv.insert_preserves {w k : ℕ} {ms ms' : DictMemState} {ds : DictState}
    {k1 k2 val : ℕ} (h : DictFullInv w k ms ds) (hwf' : ms'.WF k)
    (hplen_lt : dictFindEntryVal ms k1 k2 = 0 → ms.hdr.getD HDR_POOLLEN 0 < k)
    (hpost : DictInsertPost k1 k2 val (BigInv w k) ms ms') :
    DictFullInv w k ms' (DictOp.insert k1 k2 val |>.eval ds).1 ∧
    ms'.hdr.getD HDR_POOLLEN 0 ≤ ms.hdr.getD HDR_POOLLEN 0 + 1 := by
  have he_eq := h.findEntryVal_eq k1 k2
  unfold DictInsertPost at hpost
  rw [he_eq] at hpost
  cases ms with
  | small st =>
    cases ms' with
    | small st' =>
      dsimp only at hpost
      split_ifs at hpost with he0
      · have hpool' := h.1.insert_update_preserves k1 k2 val he0 hwf'
          (by rw [hpost]; rfl) (by rw [hpost]; rfl) h.1.hShape
        exact ⟨⟨hpool', trivial⟩, by rw [hpost]; dsimp only [DictMemState.hdr]; omega⟩
      · have he0' : poolFindIdx (DictMemState.small st).pool ((DictMemState.small st).hdr.getD HDR_POOLLEN 0) k1 k2 = 0 :=
          not_not.mp he0
        have hpl_lt := hplen_lt (by rw [he_eq]; exact he0')
        have hhdr_len : st.hdr.length = 32 := h.1.hwf.2.1
        have hPlen' : (DictMemState.small st').hdr.getD HDR_POOLLEN 0 =
            (DictMemState.small st).hdr.getD HDR_POOLLEN 0 + 1 := by
          rw [hpost]; exact inv_getD_set_self (by simp [hhdr_len, HDR_POOLLEN])
        have hpool' := h.1.insert_new_preserves k1 k2 val he0' hpl_lt hwf'
          (by rw [hpost]; exact (inv_getD_set_ne (by decide)).trans h.1.hK)
          (by rw [hpost]; exact (inv_getD_set_ne (by decide)).trans h.1.hMode)
          hPlen' (by rw [hpost]; rfl) h.1.hShape
        exact ⟨⟨hpool', trivial⟩, by omega⟩
    | big _ => exact False.elim hpost
  | big st =>
    cases ms' with
    | small _ => exact False.elim hpost
    | big st' =>
      dsimp only at hpost
      split_ifs at hpost with he0 hfb0
      · -- Existing key update (`e ≠ 0`)
        obtain ⟨scr', hscr', hst'⟩ := hpost
        have hpool' := h.1.insert_update_preserves k1 k2 val he0 hwf'
          (by rw [hst']; rfl) (by rw [hst']; rfl)
          ⟨h.1.hShape.1, by rw [hst']; exact h.1.hShape.2⟩
        refine ⟨⟨hpool', fun hfb => ?_⟩, by rw [hst']; dsimp only [DictMemState.hdr]; omega⟩
        have hfb_st : st.hdr.getD HDR_FALLBACK 0 = 0 := by rw [hst'] at hfb; exact hfb
        obtain ⟨iw, hbf⟩ := h.2 hfb_st
        refine ⟨iw, hbf.congr_scr_val_pres hwf'.2
          (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
          (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
          (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
          (by rw [hst']) (by rw [hst']) (by rw [hst']) ?_⟩
        intro x; rw [hst']
        exact poolUpdateVal_key_getD
      · -- New key, already in fallback (`fallback ≠ 0`)
        obtain ⟨scr', hscr', hst'⟩ := hpost
        have he0' : poolFindIdx (DictMemState.big st).pool ((DictMemState.big st).hdr.getD HDR_POOLLEN 0) k1 k2 = 0 :=
          not_not.mp he0
        have hpl_lt := hplen_lt (by rw [he_eq]; exact he0')
        have hhdr_len : st.hdr.length = 32 := h.1.hwf.2.1
        have hPlen' : (DictMemState.big st').hdr.getD HDR_POOLLEN 0 =
            (DictMemState.big st).hdr.getD HDR_POOLLEN 0 + 1 := by
          rw [hst']; exact inv_getD_set_self (by simp [hhdr_len, HDR_POOLLEN])
        have hpool' := h.1.insert_new_preserves k1 k2 val he0' hpl_lt hwf'
          (by rw [hst']; exact (inv_getD_set_ne (by decide)).trans h.1.hK)
          (by rw [hst']; exact (inv_getD_set_ne (by decide)).trans h.1.hMode)
          hPlen' (by rw [hst']; rfl)
          ⟨h.1.hShape.1, by rw [hst']; exact (inv_getD_set_ne (by decide)).trans h.1.hShape.2⟩
        refine ⟨⟨hpool', fun hfb => ?_⟩, by omega⟩
        rw [hst'] at hfb
        rw [inv_getD_set_ne (by decide)] at hfb
        exact absurd hfb hfb0
      · -- New key, fast path (`fallback = 0`)
        obtain ⟨scr', hscr', hinf, hI_ok⟩ := hpost
        have he0' : poolFindIdx (DictMemState.big st).pool ((DictMemState.big st).hdr.getD HDR_POOLLEN 0) k1 k2 = 0 :=
          not_not.mp he0
        have hpl_lt := hplen_lt (by rw [he_eq]; exact he0')
        have hhdr_len : st.hdr.length = 32 := h.1.hwf.2.1
        set stApp : DictBigState :=
          { st with hdr := st.hdr.set HDR_POOLLEN (st.hdr.getD HDR_POOLLEN 0 + 1),
                    pool := poolWriteNew st.pool (st.hdr.getD HDR_POOLLEN 0) k1 k2 val, scr := scr' }
        have hwfApp : stApp.WF k := by
          rcases h.1.hwf.2 with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _, w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
          exact ⟨by simp [stApp, w1], w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr',
            by simp [stApp, poolWriteNew, w13], w14, w15, w16, w17, w18, w19, w20, w21⟩
        have hPlenApp : stApp.hdr.getD HDR_POOLLEN 0 = st.hdr.getD HDR_POOLLEN 0 + 1 :=
          inv_getD_set_self (by simp [hhdr_len, HDR_POOLLEN])
        have hpoolApp : PoolInv w k (.big stApp) (DictOp.insert k1 k2 val |>.eval ds).1 :=
          h.1.insert_new_preserves k1 k2 val he0' hpl_lt ⟨h.1.hwf.1, hwfApp⟩
            ((inv_getD_set_ne (by decide)).trans h.1.hK)
            ((inv_getD_set_ne (by decide)).trans h.1.hMode)
            hPlenApp rfl
            ⟨h.1.hShape.1, (inv_getD_set_ne (by decide)).trans h.1.hShape.2⟩
        obtain ⟨scr'', hscr'', hmid_steps⟩ := hinf
        set r := dictInsertNewFastMid stApp k1 k2 (st.hdr.getD HDR_POOLLEN 0 + 1) scr''
        have hwfMid : r.1.WF k := dictInsertNewFastMid_wf hwfApp hscr''
        have hhdr_m : ∀ idx, idx ≠ HDR_TMPBQ → idx ≠ HDR_QTAIL → idx ≠ HDR_FALLBACK →
            r.1.hdr.getD idx 0 = stApp.hdr.getD idx 0 := by
          intro idx h1 h2 h3
          unfold r dictInsertNewFastMid; dsimp only
          split_ifs
          · rw [inv_getD_set_ne (Ne.symm h2), inv_getD_set_ne (Ne.symm h1)]
          · rw [inv_getD_set_ne (Ne.symm h1)]
          · rw [inv_getD_set_ne (Ne.symm h3), inv_getD_set_ne (Ne.symm h1)]
        have hpool_m : r.1.pool = stApp.pool := by
          unfold r dictInsertNewFastMid; dsimp only; split_ifs <;> rfl
        have hPlenMid : r.1.hdr.getD HDR_POOLLEN 0 = stApp.hdr.getD HDR_POOLLEN 0 :=
          hhdr_m HDR_POOLLEN (by decide) (by decide) (by decide)
        have hpoolMid : PoolInv w k (.big r.1) (DictOp.insert k1 k2 val |>.eval ds).1 :=
          ⟨hpoolApp.hk1, hpoolApp.hmem_w, ⟨hpoolApp.hwf.1, hwfMid⟩,
            (hhdr_m HDR_K (by decide) (by decide) (by decide)).trans hpoolApp.hK,
            (hhdr_m HDR_MODE (by decide) (by decide) (by decide)).trans hpoolApp.hMode,
            by dsimp only [DictMemState.hdr]; rw [hPlenMid]; exact hpoolApp.hPlen,
            ⟨hpoolApp.hShape.1, (hhdr_m HDR_S (by decide) (by decide) (by decide)).trans hpoolApp.hShape.2⟩,
            fun i j hij hj => by
              dsimp only [DictMemState.hdr, DictMemState.pool] at hj ⊢
              rw [hPlenMid] at hj; rw [hpool_m]; exact hpoolApp.hNodup i j hij hj,
            fun a b => by
              have hm := hpoolApp.hMap a b
              dsimp only [DictMemState.hdr, DictMemState.pool] at hm ⊢
              simp only [hPlenMid, hpool_m]; exact hm⟩
        -- Track `BigInv` + `PoolInv` + `HDR_POOLLEN` across `BgSteps`
        have hmid_steps' : if r.2 = true then BgSteps dictCbg r.1 st' else st' = r.1 := hmid_steps
        have hpool_and_plen :
            PoolInv w k (.big st') (DictOp.insert k1 k2 val |>.eval ds).1 ∧
            st'.hdr.getD HDR_POOLLEN 0 = r.1.hdr.getD HDR_POOLLEN 0 := by
          split_ifs at hmid_steps' with hok
          · have hinvMid : BigInv w k r.1 := fun _ => by
              obtain ⟨iw, hbf⟩ := h.2 (not_not.mp hfb0)
              exact ⟨iw.arrive (evalKeyBucketH st k1 k2),
                (insertNewFastMid_preserves_bigFastInv hbf hpl_lt hscr' hscr'').2 hok⟩
            have hstep_ind : ∀ n (s1 s2 : DictBigState),
                PoolInv w k (.big s1) (DictOp.insert k1 k2 val |>.eval ds).1 →
                BigInv w k s1 → BgSteps n s1 s2 →
                PoolInv w k (.big s2) (DictOp.insert k1 k2 val |>.eval ds).1 ∧
                s2.hdr.getD HDR_POOLLEN 0 = s1.hdr.getD HDR_POOLLEN 0 := by
              intro n
              induction n with
              | zero => intro s1 s2 hp1 _ h0; cases h0; exact ⟨hp1, rfl⟩
              | succ m ih =>
                intro s1 s2 hp1 hbi1 ⟨sm, hst1, hrest⟩
                unfold BgStepOrStop at hst1
                split_ifs at hst1 with hfb1
                · obtain ⟨iw1, hbf1⟩ := hbi1 hfb1
                  have hwf_m := bgStepPost_wf hbf1.toBgStepSafe hst1
                  have hpm := hp1.bgStep_preserves hwf_m hst1
                  have hcore_m := bgStepPost_preserves_hdr_core hst1 hbf1.wf.1
                  have hbim : BigInv w k sm := fun hfbm => by
                    rcases bgStepPost_preserves_bigFastInv (fun _ => 0) hbf1 hst1 with hne | hinvm
                    · exact absurd hfbm hne
                    · exact ⟨_, hinvm⟩
                  have ⟨hp2, hpl2⟩ := ih sm s2 hpm hbim hrest
                  exact ⟨hp2, hpl2.trans hcore_m.2.2.2.2.1⟩
                · subst hst1; exact ih sm s2 hp1 hbi1 hrest
            exact hstep_ind dictCbg r.1 st' hpoolMid hinvMid hmid_steps'
          · subst hmid_steps'; exact ⟨hpoolMid, rfl⟩
        refine ⟨⟨hpool_and_plen.1, ?_⟩, by dsimp only [DictMemState.hdr]; omega⟩
        have hr2_iff : r.2 = true ↔
            (qTabInsAux stApp.qtab (evalKeyBucketQ stApp k1 k2) dictBQ
              (st.hdr.getD HDR_POOLLEN 0 + 1)).2 = true := by
          unfold r dictInsertNewFastMid; dsimp only
          cases hq : (qTabInsAux stApp.qtab (evalKeyBucketQ stApp k1 k2) dictBQ
              (st.hdr.getD HDR_POOLLEN 0 + 1)).2
          · simp
          · simp only [↓reduceIte]; split_ifs <;> simp
        by_cases hok : r.2 = true
        · exact hI_ok (hr2_iff.mp hok)
        · have hr2 : r.2 = false := Bool.eq_false_iff.mpr hok
          simp only [hr2, Bool.false_eq_true, ↓reduceIte] at hmid_steps'
          intro hfb_st'
          obtain ⟨iw, hbf⟩ := h.2 (not_not.mp hfb0)
          have hfb1 : r.1.hdr.getD HDR_FALLBACK 0 = 1 :=
            ((insertNewFastMid_preserves_bigFastInv hbf hpl_lt hscr' hscr'').1 hr2).1
          rw [hmid_steps'] at hfb_st'
          omega

/-! ### 8. Deterministic no-fallback criteria (connecting `BigFastInv` to `SizeArenaInv`) -/

/-- The finite set of pool indices `e ∈ [1, plen]` currently satisfying `inActiveQ st e`. -/
noncomputable def activeQEntries (st : DictBigState) : Finset ℕ :=
  by classical exact (Finset.Icc 1 (st.hdr.getD HDR_POOLLEN 0)).filter (fun e => inActiveQ st e)

/-- Under `BigFastInv`, the number of entries in `activeQEntries st` is at most `iw.qSize`. -/
theorem BigFastInv.activeQEntries_card_le {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) :
    (activeQEntries st).card ≤ iw.qSize := by
  classical
  -- Partition `activeQEntries st` by bucket `j < dictS k`
  have hsub : activeQEntries st ⊆
      (Finset.range (dictS k)).biUnion fun j =>
        (activeQEntries st).filter fun e => poolEntryBucketH st e = j := by
    intro e he
    refine Finset.mem_biUnion.mpr ⟨poolEntryBucketH st e, ?_, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    rw [Finset.mem_range]
    unfold poolEntryBucketH dictS; rw [← h.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hper_bkt : ∀ j < dictS k,
      ((activeQEntries st).filter fun e => poolEntryBucketH st e = j).card ≤
        (iw.buckets j).pending +
          if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0 := by
    intro j hj
    set pend := st.marr.getD (META_STRIDE * j + 5) 0
    have hpend_eq : pend = (iw.buckets j).pending := h.hMeta_pend j hj
    set extra : Finset ℕ :=
      if iw.phase.activeBucket = some j then
        match iw.phase with
        | .copy _ bs _ _ | .pickG _ bs _ _ _ | .insertG _ bs _ _ _ _ _ | .clearG _ bs _ _ _ _ =>
          (((bucketEntries st j).drop pend).take bs).toFinset
        | .commit _ bs _ =>
          ((st.wBuf.take bs).drop (st.hdr.getD HDR_WPOS 0)).toFinset
        | .idle => ∅
      else ∅
    have hsub_j : ((activeQEntries st).filter fun e => poolEntryBucketH st e = j) ⊆
        ((bucketEntries st j).take pend).toFinset ∪ extra := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨he_aq, hbh⟩ := he
      have hinQ : inActiveQ st e := by
        unfold activeQEntries at he_aq; exact (Finset.mem_filter.mp he_aq).2
      unfold inActiveQ at hinQ; dsimp only at hinQ
      rw [hbh] at hinQ
      rw [Finset.mem_union]
      rcases hinQ with h1 | ⟨hbkt, h2⟩
      · exact Or.inl (List.mem_toFinset.mpr h1)
      · right
        unfold extra
        have hph := h.hPhase; dsimp only at hph
        cases hp : iw.phase with
        | idle => rw [hp] at hph; rcases h2 with ⟨hws, _⟩ | ⟨hws, _⟩ <;> omega
        | copy b0 bs0 oi0 rem0 =>
          rw [hp] at hph
          have hb_eq : b0 = j := by rw [← hph.2.2.1, hbkt]
          simp only [IdealPhase.activeBucket, hb_eq, ↓reduceIte, List.mem_toFinset]
          rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
          · rw [← hph.2.2.2.1]; exact hm
          · omega
        | pickG b0 bs0 oi0 ni0 td0 =>
          rw [hp] at hph
          have hb_eq : b0 = j := by rw [← hph.2.2.1, hbkt]
          simp only [IdealPhase.activeBucket, hb_eq, ↓reduceIte, List.mem_toFinset]
          rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
          · rw [← hph.2.2.2.1]; exact hm
          · omega
        | insertG b0 bs0 oi0 ni0 td0 rem0 fl0 =>
          rw [hp] at hph
          have hb_eq : b0 = j := by rw [← hph.2.2.1, hbkt]
          simp only [IdealPhase.activeBucket, hb_eq, ↓reduceIte, List.mem_toFinset]
          rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
          · rw [← hph.2.2.2.1]; exact hm
          · omega
        | clearG b0 bs0 oi0 ni0 td0 rem0 =>
          rw [hp] at hph
          have hb_eq : b0 = j := by rw [← hph.2.2.1, hbkt]
          simp only [IdealPhase.activeBucket, hb_eq, ↓reduceIte, List.mem_toFinset]
          rcases h2 with ⟨_, hm⟩ | ⟨hws, _⟩
          · rw [← hph.2.2.2.1]; exact hm
          · omega
        | commit b0 bs0 rem0 =>
          rw [hp] at hph
          have hb_eq : b0 = j := by rw [← hph.2.2.1, hbkt]
          simp only [IdealPhase.activeBucket, hb_eq, ↓reduceIte, List.mem_toFinset]
          rcases h2 with ⟨hws, _⟩ | ⟨_, hm⟩
          · omega
          · rw [← hph.2.2.2.1]; exact hm
    calc ((activeQEntries st).filter fun e => poolEntryBucketH st e = j).card
        ≤ (((bucketEntries st j).take pend).toFinset ∪ extra).card := Finset.card_le_card hsub_j
      _ ≤ ((bucketEntries st j).take pend).toFinset.card + extra.card := Finset.card_union_le _ _
      _ ≤ (iw.buckets j).pending +
          if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0 := by
          apply Nat.add_le_add
          · calc ((bucketEntries st j).take pend).toFinset.card
                ≤ ((bucketEntries st j).take pend).length := List.toFinset_card_le _
              _ ≤ pend := List.length_take_le _ _
              _ = (iw.buckets j).pending := hpend_eq
          · unfold extra
            split_ifs with hact
            · cases hp : iw.phase with
              | idle => simp [IdealPhase.activeBucket, hp] at hact
              | copy _ bs _ _ | pickG _ bs _ _ _ | insertG _ bs _ _ _ _ _ | clearG _ bs _ _ _ _ =>
                calc (((bucketEntries st j).drop pend).take bs).toFinset.card
                    ≤ (((bucketEntries st j).drop pend).take bs).length := List.toFinset_card_le _
                  _ ≤ bs := List.length_take_le _ _
              | commit _ bs _ =>
                calc ((st.wBuf.take bs).drop (st.hdr.getD HDR_WPOS 0)).toFinset.card
                    ≤ ((st.wBuf.take bs).drop (st.hdr.getD HDR_WPOS 0)).length := List.toFinset_card_le _
                  _ ≤ (st.wBuf.take bs).length := by simp only [List.length_drop]; omega
                  _ ≤ bs := List.length_take_le _ _
            · exact le_rfl
  calc (activeQEntries st).card
      ≤ ((Finset.range (dictS k)).biUnion fun j =>
          (activeQEntries st).filter fun e => poolEntryBucketH st e = j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (dictS k),
          ((activeQEntries st).filter fun e => poolEntryBucketH st e = j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (dictS k),
          ((iw.buckets j).pending +
            if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0) :=
        Finset.sum_le_sum fun j hj => hper_bkt j (Finset.mem_range.mp hj)
    _ = (∑ j ∈ Finset.range (dictS k), (iw.buckets j).pending) +
        ∑ j ∈ Finset.range (dictS k),
          (if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0) :=
        Finset.sum_add_distrib
    _ ≤ (∑ j ∈ Finset.range (dictS k), (iw.buckets j).pending) + iw.phase.activeBatch := by
        apply Nat.add_le_add_left
        cases hact : iw.phase.activeBucket with
        | none => simp
        | some b0 =>
          have hrew : ∀ j, (if some b0 = some j then iw.phase.activeBatch else 0) =
              if b0 = j then iw.phase.activeBatch else 0 := fun j => by simp
          simp_rw [hrew, Finset.sum_ite_eq]
          split_ifs <;> omega
    _ = iw.qSize := by rw [Nat.add_comm]; exact h.hWorker.qSize_eq.symm

/-- Deterministic no-fallback criterion for `BgStepPost`: if `SizeArenaInv (dictS k) B iw` holds,
all buckets satisfy `B i ≤ dictMaxBucket k`, and `44 * ∑ i < dictS k, (B i)^2 ≤ dictArenaMax k`,
then `BgStepPost` NEVER sets `fallback ≠ 0`. -/
theorem bgStepPost_no_fallback {w k : ℕ} {st st' : DictBigState} {iw : IdealWorker}
    (B : ℕ → ℕ) (bw : ℕ → ℕ)
    (h : BigFastInv w k st iw) (hsa : SizeArenaInv (dictS k) B iw)
    (hmax : ∀ i < dictS k, B i ≤ dictMaxBucket k)
    (hspace : 44 * ∑ i ∈ Finset.range (dictS k), (B i) ^ 2 ≤ dictArenaMax k)
    (hstep : BgStepPost st st') :
    st'.hdr.getD HDR_FALLBACK 0 = 0 ∧
      BigFastInv w k st'
        (iw.bgStep bw (fun _ => pickOracleRes st st'.wg1 st'.wg2)).1 := by
  have hph := h.hPhase; dsimp only at hph
  cases hp : iw.phase with
  | idle =>
    rw [hp] at hph
    have hinv := bgStep_idle_preserves bw (fun _ => pickOracleRes st st'.wg1 st'.wg2) h hph hstep
    exact ⟨hinv.hfb, hinv⟩
  | pickG _ _ _ _ _ =>
    rw [hp] at hph
    obtain ⟨wg1', wg2', _, _, hwg1, hwg2, hinv⟩ := bgStep_pick_preserves bw h hph.1 hstep
    rw [← hwg1, ← hwg2] at hinv
    exact ⟨hinv.hfb, hinv⟩
  | insertG _ _ _ _ _ _ _ =>
    rw [hp] at hph
    have hinv := bgStep_insert_preserves bw (fun _ => pickOracleRes st st'.wg1 st'.wg2) h hph.1 hstep
    exact ⟨hinv.hfb, hinv⟩
  | clearG _ _ _ _ _ _ =>
    rw [hp] at hph
    have hinv := bgStep_clear_preserves bw (fun _ => pickOracleRes st st'.wg1 st'.wg2) h hph.1 hstep
    exact ⟨hinv.hfb, hinv⟩
  | commit _ _ _ =>
    rw [hp] at hph; exact bgStep_commit_preserves bw _ h hph.1 hstep
  | copy b bs oi rem =>
    rw [hp] at hph
    obtain ⟨hws, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hpos_le, hrem_eq, _, _⟩ := hph
    have hfb_zero : st'.hdr.getD HDR_FALLBACK 0 = 0 := by
      have hst' : st' = { st with hdr := (bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2).1,
                                  wBuf := (bgCopyPure st.hdr st.poolNext st.marr st.wBuf st.pow2).2 } := by
        unfold BgStepPost at hstep; dsimp only at hstep; simp only [hws, ↓reduceIte] at hstep; exact hstep
      have hhdr_len : st.hdr.length = 32 := h.wf.1
      rw [hst']; dsimp only [bgCopyPure]
      split_ifs with hlt h2m hncap2m
      · rw [inv_getD_set_ne (by decide), inv_getD_set_ne (by decide)]; exact h.hfb
      · -- Impossible: `oi + bs ≤ B b ≤ dictMaxBucket k ≤ 2 * dictMaxBucket k`
        have hac := hsa.acct_le b hb
        simp only [bucketAccounted, hp, ↓reduceIte] at hac
        have hBb := hmax b hb
        rw [h.hMaxBkt, hni] at h2m; omega
      · -- Impossible: `nextPow2 (oi + bs) < 2 * (oi + bs) ≤ 2 * dictMaxBucket k`
        have hac := hsa.acct_le b hb
        simp only [bucketAccounted, hp, ↓reduceIte] at hac
        have hBb := hmax b hb
        rw [h.hMaxBkt, hni] at h2m hncap2m
        have hpow := h.hPow2 (oi + bs) (by omega)
        have hlt2 := nextPow2_lt_two_mul (n := oi + bs) (by omega)
        rw [hpow] at hncap2m; omega
      · -- `bgCopyAllocPure`: show `arenaUsed + alloc ≤ dictArenaMax k` using `SizeArenaInv.bgStep`!
        have hsa' := hsa.bgStep bw (fun _ => pickOracleRes st st'.wg1 st'.wg2) h.hWorker
        have harena_le := hsa'.arenaUsed_le
        have hrem0 : rem = 0 := by omega
        have hiw_arena : (iw.bgStep bw (fun _ => pickOracleRes st st'.wg1 st'.wg2)).1.arenaUsed =
            iw.arenaUsed + (allocArena (iw.buckets b) (oi + bs)).1 := by
          simp [IdealWorker.bgStep, hp, hrem0]
        rw [hiw_arena] at harena_le
        have hac := hsa.acct_le b hb
        simp only [bucketAccounted, hp, ↓reduceIte] at hac
        have hBb := hmax b hb
        rw [h.hMaxBkt, hni] at h2m hncap2m
        have hpow := h.hPow2 (oi + bs) (by omega)
        -- Match `bgCopyAllocPure`'s `alloc` with `(allocArena (iw.buckets b) (oi + bs)).1`
        dsimp only [bgCopyAllocPure]
        rw [hni, hbkt, h.hArena_eq, h.hArenaMax, hpow]
        set ncap := nextPow2 (oi + bs)
        set newExp := if oi + bs ≤ 1 then 0 else Nat.log 2 (oi + bs - 1) + 1
        have h2ne : 2 ^ newExp = ncap := by unfold ncap nextPow2 newExp; split_ifs <;> rfl
        have hocap_le : st.marr.getD (META_STRIDE * b + 1) 0 ≤ ncap := by
          have hmc := h.hMeta_cap b hb
          cases hce : (iw.buckets b).capExp with
          | none => rw [hmc, hce]; exact Nat.zero_le _
          | some oe =>
            have ⟨hoe, _⟩ := h.hMeta_cap_some b hb oe hce
            rw [hmc, hce]; dsimp only; rw [hoe, ← hoi_eq]
            unfold ncap nextPow2; split_ifs with h1 h2 h2
            · exact le_rfl
            · exact Nat.one_le_two_pow
            · omega
            · exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
        have halloc_eq :
            (if st.marr.getD (META_STRIDE * b + 1) 0 = 0 ∨ st.marr.getD (META_STRIDE * b + 1) 0 < ncap then
              4 * ncap * ncap
            else if st.marr.getD (META_STRIDE * b + 3) 0 ≠ 0 then 0 else 4 * ncap * ncap) =
            (allocArena (iw.buckets b) (oi + bs)).1 := by
          unfold allocArena; dsimp only
          change _ = (match (iw.buckets b).capExp with
            | none => (4 * (2 ^ newExp) ^ 2, some newExp, false)
            | some oldExp => if oldExp < newExp then (4 * (2 ^ newExp) ^ 2, some newExp, false)
                else if (iw.buckets b).hasAlt then (0, some oldExp, true)
                else (4 * (2 ^ newExp) ^ 2, some oldExp, true)).1
          have hmc := h.hMeta_cap b hb
          have hmha := h.hMeta_hasAlt b hb
          cases hce : (iw.buckets b).capExp with
          | none =>
            have h0 : st.marr.getD (META_STRIDE * b + 1) 0 = 0 := by rw [hmc, hce]
            simp only [h0, true_or, ↓reduceIte, h2ne]; ring
          | some oe =>
            have hoe : st.marr.getD (META_STRIDE * b + 1) 0 = 2 ^ oe := by rw [hmc, hce]
            have hoe_pos : 2 ^ oe ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos oe)
            rw [hoe]
            by_cases hlt_e : oe < newExp
            · have hlt_p : 2 ^ oe < ncap := by
                rw [← h2ne]; exact Nat.pow_lt_pow_right (by norm_num) hlt_e
              simp only [hlt_p, or_true, hlt_e, ↓reduceIte, h2ne]; ring
            · have hge_p : ¬ (2 ^ oe = 0 ∨ 2 ^ oe < ncap) := by
                have : ncap ≤ 2 ^ oe := by rw [← h2ne]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
                omega
              simp only [hge_p, hlt_e, ↓reduceIte]
              cases hha : (iw.buckets b).hasAlt with
              | true =>
                have hha1 : st.marr.getD (META_STRIDE * b + 3) 0 = 1 := by rw [hmha, hha]; rfl
                rw [hha1]; simp
              | false =>
                have hha0 : st.marr.getD (META_STRIDE * b + 3) 0 = 0 := by rw [hmha, hha]; rfl
                rw [hha0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, h2ne]; ring
        have hno_ov : ¬ dictArenaMax k < iw.arenaUsed +
            (if st.marr.getD (META_STRIDE * b + 1) 0 = 0 ∨ st.marr.getD (META_STRIDE * b + 1) 0 < ncap then
              4 * ncap * ncap
            else if st.marr.getD (META_STRIDE * b + 3) 0 ≠ 0 then 0 else 4 * ncap * ncap) := by
          rw [halloc_eq]; omega
        split_ifs with h1 h2 h3 h4
        · exfalso; apply hno_ov; simp only [h1, ↓reduceIte]; exact h2
        · repeat rw [inv_getD_set_ne (by decide)]
          exact h.hfb
        · repeat rw [inv_getD_set_ne (by decide)]
          exact h.hfb
        · exfalso; apply hno_ov
          simp only [h1, h3, ↓reduceIte]
          have hocap_eq : st.marr.getD (META_STRIDE * b + 1) 0 = ncap := by omega
          rwa [hocap_eq] at h4
        · repeat rw [inv_getD_set_ne (by decide)]
          exact h.hfb
    rcases bgStep_copy_preserves bw (fun _ => pickOracleRes st st'.wg1 st'.wg2) h hws hstep with hfb1 | hinv'
    · exact absurd hfb_zero hfb1
    · exact ⟨hfb_zero, hinv'⟩

/-- Deterministic no-overflow criterion for `dictInsertNewFastMid`: if the number of entries in
`activeQEntries st` mapping to `bQ = evalKeyBucketQ st k1 k2` is `< dictBQ`, then `qTabInsAux`
succeeds (`r.2 = true`) and `BigFastInv` is preserved with `iw.arrive b`. -/
theorem insertNewFastMid_ok_of_load_lt {w k k1 k2 val : ℕ}
    {st : DictBigState} {iw : IdealWorker} {scr' scr'' : List ℕ}
    (h : BigFastInv w k st iw)
    (hplen_lt : st.hdr.getD HDR_POOLLEN 0 < k)
    (hscr' : scr'.length = 815) (hscr'' : scr''.length = 815)
    (hload : ((activeQEntries st).filter
      (fun e => poolEntryBucketQ st e = evalKeyBucketQ st k1 k2)).card < dictBQ) :
    let plen := st.hdr.getD HDR_POOLLEN 0
    let stApp : DictBigState :=
      { st with hdr := st.hdr.set HDR_POOLLEN (plen + 1),
                pool := poolWriteNew st.pool plen k1 k2 val, scr := scr' }
    let r := dictInsertNewFastMid stApp k1 k2 (plen + 1) scr''
    r.2 = true ∧ BigFastInv w k r.1 (iw.arrive (evalKeyBucketH st k1 k2)) := by
  intro plen stApp r
  classical
  obtain ⟨hfail, hok⟩ := insertNewFastMid_preserves_bigFastInv (val := val) h hplen_lt hscr' hscr''
  cases hr2 : r.2 with
  | true => exact ⟨rfl, hok hr2⟩
  | false =>
    exfalso
    have hall_nz := (hfail hr2).2
    set bQ := evalKeyBucketQ st k1 k2
    have hbQ_lt : bQ < dictS k := by
      unfold bQ evalKeyBucketQ dictS; rw [← h.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    -- Map `Finset.range dictBQ` injectively into `(activeQEntries st).filter (fun e => poolEntryBucketQ st e = bQ)`
    set f : ℕ → ℕ := fun j => st.qtab.getD (dictBQ * bQ + j) 0
    have hinj : Set.InjOn f (Finset.range dictBQ) := by
      intro j1 hj1 j2 hj2 heq
      rw [Finset.coe_range, Set.mem_Iio] at hj1 hj2
      rcases lt_trichotomy j1 j2 with hlt | hEq | hgt
      · exact absurd heq (h.hQTab_nodup bQ hbQ_lt j1 j2 hlt hj2 (hall_nz j1 hj1))
      · exact hEq
      · exact absurd heq.symm (h.hQTab_nodup bQ hbQ_lt j2 j1 hgt hj1 (hall_nz j2 hj2))
    have hsub : (Finset.range dictBQ).image f ⊆
        (activeQEntries st).filter (fun e => poolEntryBucketQ st e = bQ) := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_range] at hj
      have hsnd := h.hQTab_sound bQ hbQ_lt j hj (hall_nz j hj)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsnd.1, hsnd.2.1⟩, hsnd.2.2.1⟩, hsnd.2.2.2⟩
    have hcard_ge : dictBQ ≤ ((activeQEntries st).filter (fun e => poolEntryBucketQ st e = bQ)).card := by
      calc dictBQ = (Finset.range dictBQ).card := (Finset.card_range dictBQ).symm
        _ = ((Finset.range dictBQ).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((activeQEntries st).filter (fun e => poolEntryBucketQ st e = bQ)).card :=
          Finset.card_le_card hsub
    omega

end Vizing.Dict
