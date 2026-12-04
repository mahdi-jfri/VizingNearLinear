module

public import Vizing.Sec3Prog.Lemma32FootView
public import Vizing.Sec3Prog.Alg1WhileStep

/-!
# Read/Write Footprint Locality for `alg1WhileStep` (`Lemma32FootStep`)

Proves `FootRuns` locality for `alg1ZeroPrefix`, `bipViewTraversePath`, `bipViewFlipBuf`,
all 7 sub-procedures of `Alg1WhileStep`, and `footRuns_alg1WhileStep`:

Every execution of `alg1WhileStep(bh, vh, cb, e, α, β)` on copy `(cb, vh)` reads ONLY from
`copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap` (`dom(h_base) ∪ [cb, cb + copyBlockStride) ∪
[vh, vh + bipViewSpace)`) and writes ONLY to `copyRW cb vh cfg.n cfg.m cfg.Δ cap`
(`[cb, cb + copyBlockStride) ∪ [vh, vh + bipViewSpace)`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep

namespace Sec3

/-! ### 1. Bundled procedure-table witnesses and loop helpers -/

/-- Procedure-table witnesses for `alg1WhileStep` and all of its transitive callees. -/
structure Alg1StepProcs (p : Program) where
  fBaseGet : ℕ
  fBaseEOC : ℕ
  fGetEnds : ℕ
  fMissLen : ℕ
  fMissAt : ℕ
  fWriteSlot : ℕ
  fViewGet : ℕ
  fViewEOC : ℕ
  fPushFreed : ℕ
  fViewUncolor : ℕ
  fViewColor : ℕ
  fViewSet : ℕ
  fPeekF : ℕ
  fPopF : ℕ
  fScanFreed : ℕ
  fPeekC : ℕ
  fAdvC : ℕ
  fScanCur : ℕ
  fMiss : ℕ
  fTraverse : ℕ
  fFlip : ℕ
  fZero : ℕ
  fZeroBoth : ℕ
  fDirect : ℕ
  fCommitFlip : ℕ
  fCheckHit : ℕ
  fFinish : ℕ
  fPathV : ℕ
  fPaths : ℕ
  fWhileStep : ℕ
  hp_baseGet : p.procs[fBaseGet]? = some bipBaseGetColor
  hp_baseEOC : p.procs[fBaseEOC]? = some bipBaseEdgeOfColor
  hp_getEnds : p.procs[fGetEnds]? = some bipBaseGetEnds
  hp_missLen : p.procs[fMissLen]? = some bipBaseFrozenMissLen
  hp_missAt : p.procs[fMissAt]? = some bipBaseFrozenMissAt
  hp_writeSlot : p.procs[fWriteSlot]? = some bipViewWriteSlot
  hp_viewGet : p.procs[fViewGet]? = some (bipViewGetColor fBaseGet)
  hp_viewEOC : p.procs[fViewEOC]? = some (bipViewEdgeOfColor fBaseEOC)
  hp_pushFreed : p.procs[fPushFreed]? = some bipViewPushFreed
  hp_viewUncolor : p.procs[fViewUncolor]? = some (bipViewUncolor fWriteSlot fPushFreed)
  hp_viewColor : p.procs[fViewColor]? = some (bipViewColor fWriteSlot)
  hp_viewSet : p.procs[fViewSet]? = some (bipViewSetColor fGetEnds fViewGet fViewUncolor fViewColor)
  hp_peekF : p.procs[fPeekF]? = some bipViewPeekFreed
  hp_popF : p.procs[fPopF]? = some bipViewPopFreed
  hp_scanFreed : p.procs[fScanFreed]? = some (bipViewScanFreed fPeekF fPopF fViewEOC)
  hp_peekC : p.procs[fPeekC]? = some bipViewPeekCur
  hp_advC : p.procs[fAdvC]? = some (bipViewAdvCur fWriteSlot)
  hp_scanCur : p.procs[fScanCur]? = some (bipViewScanCur fPeekC fAdvC fMissLen fMissAt fViewEOC)
  hp_miss : p.procs[fMiss]? = some (bipViewMissingColor fScanFreed fScanCur)
  hp_traverse : p.procs[fTraverse]? = some (bipViewTraversePath fViewEOC fGetEnds)
  hp_flip : p.procs[fFlip]? = some (bipViewFlipBuf fViewSet)
  hp_zero : p.procs[fZero]? = some alg1ZeroPrefix
  hp_zeroBoth : p.procs[fZeroBoth]? = some (alg1ZeroBothBufs fZero)
  hp_direct : p.procs[fDirect]? = some (alg1WhileCaseDirect fViewSet)
  hp_commitFlip : p.procs[fCommitFlip]? = some (alg1CommitFlip fFlip)
  hp_checkHit : p.procs[fCheckHit]? = some (alg1WhileCheckHit fCommitFlip)
  hp_finish : p.procs[fFinish]? = some (alg1WhileFinishPaths fCheckHit fZeroBoth)
  hp_pathV : p.procs[fPathV]? = some (alg1WhileCasePathV fTraverse fFinish fZeroBoth)
  hp_paths : p.procs[fPaths]? = some (alg1WhileCasePaths fTraverse fPathV fZero)
  hp_whileStep : p.procs[fWhileStep]? = some (alg1WhileStep fGetEnds fMiss fDirect fPaths)

/-- Loop-followed-by-tail rule when the loop body never returns early. -/
theorem footRuns_loop_seq {w : ℕ} {p : Program} {ω : ℕ → Bool} {R W : ℕ → Prop}
    {e : Expr} {body tail : Stmt} {Inv : State → Prop}
    (htest : ∀ st, Inv st → e.ReadsIn w st R)
    (hbody : ∀ st v o st' c, Inv st → e.eval w st = some v → v ≠ 0 →
      Runs w p ω body st o st' c →
      ∃ (_ : o = .normal), FootRuns w p ω R W body st .normal st' c ∧ Inv st')
    {st st' : State} {o : Outcome} {k : ℕ}
    (hI : Inv st) (hrun : Runs w p ω (.seq (.loop e body) tail) st o st' k) :
    ∃ st1 c1 c2, FootRuns w p ω R W (.loop e body) st .normal st1 c1 ∧
      Inv st1 ∧ Runs w p ω tail st1 o st' c2 ∧ k = c1 + c2 + 1 := by
  have hlp : ∀ {c s oo ss}, Inv s → Runs w p ω (.loop e body) s oo ss c →
      FootRuns w p ω R W (.loop e body) s oo ss c ∧ (oo = .normal ∧ Inv ss) :=
    fun hIs hr => footRuns_loop (R := R) (W := W) (e := e) (body := body)
      (Inv := Inv) (Post := fun oo ss => oo = .normal ∧ Inv ss)
      htest (fun s hs _ => ⟨rfl, hs⟩)
      (fun s v oo ss cc hs hev hvnz hbd => by
        obtain ⟨rfl, hfb, hIs'⟩ := hbody s v oo ss cc hs hev hvnz hbd
        exact ⟨hfb, (fun _ h => nomatch h), fun _ => hIs'⟩)
      hIs hr
  rcases runs_seq_iff.mp hrun with ⟨vr, c1, h1a, _, _⟩ | ⟨st1, c1, c2, h1a, h1b, rfl⟩
  · exfalso; exact absurd (hlp hI h1a).2.1 (by simp)
  · obtain ⟨hfl, _, hI1⟩ := hlp hI h1a
    exact ⟨st1, c1, c2, hfl, hI1, h1b, rfl⟩

/-- `forRange r (.const 0) (.reg rHi) body ;; tail` rule when `body` never returns early and
preserves `rHi`. -/
theorem footRuns_forRange_seq {w : ℕ} {p : Program} {ω : ℕ → Bool} {R W : ℕ → Prop}
    {r rHi : ℕ} {body tail : Stmt} {Inv : ℕ → State → Prop}
    (hne_r : r ≠ rHi)
    (hbody : ∀ i st o st' c, Inv i st → i < st.regs rHi → st.regs r = i →
      Runs w p ω body st o st' c →
      ∃ (_ : o = .normal), FootRuns w p ω R W body st .normal st' c ∧
        st'.regs r = i ∧ st'.regs rHi = st.regs rHi ∧ Inv (i + 1) { st' with regs := Function.update st'.regs r (i + 1) })
    {st st' : State} {o : Outcome} {k : ℕ}
    (hI0 : Inv 0 { st with regs := Function.update st.regs r 0 })
    (hrun : Runs w p ω (.seq (forRange r (.const 0) (.reg rHi) body) tail) st o st' k) :
    ∃ st1 c1 c2, FootRuns w p ω R W (forRange r (.const 0) (.reg rHi) body) st .normal st1 c1 ∧
      Inv (st.regs rHi) st1 ∧ Runs w p ω tail st1 o st' c2 ∧ k = c1 + c2 + 1 := by
  unfold forRange forUp at hrun ⊢
  set hiVal := st.regs rHi
  have hfor : ∀ {c oo ss}, Runs w p ω (.seq (.assign r (.const 0)) (.loop (.bin .lt (.reg r) (.reg rHi))
      (.seq body (.assign r (.bin .add (.reg r) (.const 1)))))) st oo ss c →
      FootRuns w p ω R W (.seq (.assign r (.const 0)) (.loop (.bin .lt (.reg r) (.reg rHi))
        (.seq body (.assign r (.bin .add (.reg r) (.const 1)))))) st oo ss c ∧
      (oo = .normal ∧ Inv hiVal ss) := by
    intro c oo ss hfr
    obtain ⟨v0, _, hev0, hloop, rfl⟩ := runs_seq_assign hfr
    have hv0 : v0 = 0 := eval_const_eq hev0
    subst v0
    have hres := footRuns_loop (R := R) (W := W)
      (e := .bin .lt (.reg r) (.reg rHi))
      (body := .seq body (.assign r (.bin .add (.reg r) (.const 1))))
      (Inv := fun s => s.regs r ≤ hiVal ∧ s.regs rHi = hiVal ∧ Inv (s.regs r) s)
      (Post := fun oo ss => oo = .normal ∧ Inv hiVal ss)
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun s hs he0 => by
        obtain ⟨hle, hhi, hIs⟩ := hs
        have hnotlt : ¬(s.regs r < hiVal) := fun hlt => by
          have := (eval_lt_reg_reg_iff he0).mpr (by omega); exact this rfl
        have heq : s.regs r = hiVal := by omega
        exact ⟨rfl, heq ▸ hIs⟩)
      (fun s v oo' ss' cc hs hev hvnz hbd => by
        obtain ⟨hle, hhi, hIs⟩ := hs
        have hlt : s.regs r < hiVal := by have := (eval_lt_reg_reg_iff hev).mp hvnz; omega
        rcases runs_seq_iff.mp hbd with ⟨vr, _, hbd1, _, _⟩ | ⟨s1, _, _, hbd1, hbd2, rfl⟩
        · obtain ⟨hno, _, _, _, _⟩ := hbody (s.regs r) s (.returned vr) ss' _ hIs (by omega) rfl hbd1
          cases hno
        · obtain ⟨_, hf1, hr_eq, hhi_eq, hI_next⟩ := hbody (s.regs r) s .normal s1 _ hIs (by omega) rfl hbd1
          obtain ⟨vi, hevi, rfl, rfl, rfl⟩ := runs_assign_iff.mp hbd2
          have hvi : vi = s.regs r + 1 := by have := eval_add_reg_const hevi; omega
          subst vi
          refine ⟨.seq_norm _ _ _ _ _ _ _ _ hf1 (.assign _ _ _ _ ⟨trivial, trivial⟩ hevi),
            (fun _ h => nomatch h), fun _ => ⟨by simp; omega, by simp [Function.update_of_ne hne_r.symm, hhi_eq, hhi], ?_⟩⟩
          simpa using hI_next)
      ⟨by simp, by simp [Function.update_of_ne hne_r.symm, hiVal], by simpa using hI0⟩ hloop
    exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev0) hres.1, hres.2⟩
  rcases runs_seq_iff.mp hrun with ⟨vr, c1, h1a, _, _⟩ | ⟨st1, c1, c2, h1a, h1b, rfl⟩
  · exfalso; exact absurd (hfor h1a).2.1 (by simp)
  · obtain ⟨hf1, _, hI1⟩ := hfor h1a
    exact ⟨st1, c1, c2, hf1, hI1, h1b, rfl⟩

/-! ### 2. `copyRW` address membership and `CopyRawOk` helpers -/

theorem copyHdr_in_copyRW {cb vh n m Δ cap i : ℕ} (hi : i < 12) :
    copyRW cb vh n m Δ cap (cb + i) :=
  Or.inl ⟨by omega, by dsimp only [copyBlockStride]; omega⟩

theorem vInPhi_in_copyRW {cb vh n m Δ cap u : ℕ} (hu : u < n) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).vInPhi + u) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride]; omega⟩

theorem inPhiC_in_copyRW {cb vh n m Δ cap e : ℕ} (he : e < m) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).inPhiC + e) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride]; omega⟩

theorem phiArr_in_copyRW {cb vh n m Δ cap i : ℕ} (hi : i < (copyBlockCfg cb n m Δ).capPC) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).phiArr + i) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride] at hi ⊢; omega⟩

theorem cArr_in_copyRW {cb vh n m Δ cap i : ℕ} (hi : i < (copyBlockCfg cb n m Δ).capPC) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).cArr + i) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride] at hi ⊢; omega⟩

theorem bufU_in_copyRW {cb vh n m Δ cap i : ℕ} (hi : i < (copyBlockCfg cb n m Δ).bufCap) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).bufU + i) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride] at hi ⊢; omega⟩

theorem bufV_in_copyRW {cb vh n m Δ cap i : ℕ} (hi : i < (copyBlockCfg cb n m Δ).bufCap) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).bufV + i) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride] at hi ⊢; omega⟩

theorem tmp4_in_copyRW {cb vh n m Δ cap i : ℕ} (hi : i < 4) :
    copyRW cb vh n m Δ cap ((copyBlockCfg cb n m Δ).tmp4 + i) :=
  Or.inl ⟨by dsimp only [copyBlockCfg]; omega,
    by dsimp only [copyBlockCfg, copyBlockStride]; omega⟩

theorem eval_eq_one_iff {w : ℕ} {st : State} {r v : ℕ}
    (h : Expr.eval w st (.bin .eq (.reg r) (.const 1)) = some v) :
    (v ≠ 0 ↔ st.regs r = 1) := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx
  have hy' := eval_const_eq hy
  rw [hv, ← hx, hy']; simp only [BinOp.eval]; split_ifs <;> omega

theorem CopyRawOk.of_agree_hdr {cb n m Δ : ℕ} {mem mem' : ℕ → ℕ}
    (hc : CopyRawOk cb n m Δ mem)
    (hag : ∀ i < 10, mem' (cb + i) = mem (cb + i)) :
    CopyRawOk cb n m Δ mem' := by
  have h0 := hag 0 (by omega); simp only [Nat.add_zero] at h0
  have hH := hc.hdr
  refine ⟨⟨h0.trans hH.1, (hag 1 (by omega)).trans hH.2.1,
    (hag 2 (by omega)).trans hH.2.2.1, (hag 3 (by omega)).trans hH.2.2.2.1,
    (hag 4 (by omega)).trans hH.2.2.2.2.1, (hag 5 (by omega)).trans hH.2.2.2.2.2.1,
    (hag 6 (by omega)).trans hH.2.2.2.2.2.2.1, ?_, ?_⟩⟩
  · rw [hag 7 (by omega), hag 8 (by omega), hag 9 (by omega)]; exact hH.2.2.2.2.2.2.2.1
  · rw [hag 9 (by omega)]; exact hH.2.2.2.2.2.2.2.2

theorem CopyRawOk.of_rem_le {cb n m Δ : ℕ} {mem mem' : ℕ → ℕ}
    (hc : CopyRawOk cb n m Δ mem)
    (hag : ∀ i < 9, mem' (cb + i) = mem (cb + i))
    (hrem : mem' (cb + 9) ≤ mem (cb + 9)) :
    CopyRawOk cb n m Δ mem' := by
  have h0 := hag 0 (by omega); simp only [Nat.add_zero] at h0
  have hH := hc.hdr
  refine ⟨⟨h0.trans hH.1, (hag 1 (by omega)).trans hH.2.1,
    (hag 2 (by omega)).trans hH.2.2.1, (hag 3 (by omega)).trans hH.2.2.2.1,
    (hag 4 (by omega)).trans hH.2.2.2.2.1, (hag 5 (by omega)).trans hH.2.2.2.2.2.1,
    (hag 6 (by omega)).trans hH.2.2.2.2.2.2.1, ?_, ?_⟩⟩
  · rw [hag 7 (by omega), hag 8 (by omega)]; have := hH.2.2.2.2.2.2.2.1; omega
  · have := hH.2.2.2.2.2.2.2.2; omega

/-! ### 3. `FootRuns` for `alg1ZeroPrefix`, `alg1ZeroBothBufs`, `bipViewTraversePath`, `bipViewFlipBuf` -/

theorem footRuns_alg1ZeroPrefix {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {R W : ℕ → Prop} {arr len : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hw : ∀ i < len, W (arr + i))
    (hrun : Runs w p ω alg1ZeroPrefix (startState [arr, len] mem pos) o st' k) :
    FootRuns w p ω R W alg1ZeroPrefix (startState [arr, len] mem pos) o st' k := by
  unfold alg1ZeroPrefix at hrun ⊢
  set st0 := startState [arr, len] mem pos
  obtain ⟨st1, _, _, hff, _, hret, rfl⟩ := footRuns_forRange_seq (R := R) (W := W)
    (r := 2) (rHi := 1) (Inv := fun _ s => s.regs 0 = arr ∧ s.regs 1 = len) (by omega)
    (fun i s oo ss _ hs hlt hri hbd => by
      obtain ⟨hr0, hr1⟩ := hs
      obtain ⟨x, v, ha, he, rfl, rfl, rfl⟩ := runs_store_iff.mp hbd
      have hx : x = arr + i := by have := eval_add_reg_reg ha; omega
      subst x
      exact ⟨rfl, .store _ _ _ _ _ ⟨trivial, trivial⟩ trivial ha he (hw i (by omega)),
        hri, rfl, ⟨by simp [hr0], by simp [hr1]⟩⟩)
    ⟨by simp [st0, startState], by simp [st0, startState]⟩ hrun
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  exact .seq_norm _ _ _ _ _ _ _ _ hff (.ret _ _ _ trivial hevr)

theorem footRuns_alg1ZeroBothBufs {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fZero : ℕ} {R W : ℕ → Prop} {bufU lU bufV lV : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hp_zero : p.procs[fZero]? = some alg1ZeroPrefix)
    (hwU : ∀ i < lU, W (bufU + i)) (hwV : ∀ i < lV, W (bufV + i))
    (hrun : Runs w p ω (alg1ZeroBothBufs fZero) (startState [bufU, lU, bufV, lV] mem pos) o st' k) :
    FootRuns w p ω R W (alg1ZeroBothBufs fZero) (startState [bufU, lU, bufV, lV] mem pos) o st' k := by
  unfold alg1ZeroBothBufs at hrun ⊢
  set st0 := startState [bufU, lU, bufV, lV] mem pos
  obtain ⟨vs1, _, o1, sc1, _, _, ha1, hp1, hb1, h2, rfl⟩ := runs_seq_call hrun
  rw [hp_zero] at hp1; cases hp1
  have hvs1 : vs1 = [bufU, lU] := by simp [evalArgs, Expr.eval, st0, startState] at ha1; exact ha1.symm
  subst vs1
  have hf1 := footRuns_alg1ZeroPrefix (R := R) (W := W) hwU hb1
  obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h3, rfl⟩ := runs_seq_call h2
  rw [hp_zero] at hp2; cases hp2
  have hvs2 : vs2 = [bufV, lV] := by simp [evalArgs, Expr.eval, st0, startState] at ha2; exact ha2.symm
  subst vs2
  have hf2 := footRuns_alg1ZeroPrefix (R := R) (W := W) hwV hb2
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h3
  exact .seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 hp_zero hf1)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 hp_zero hf2)
    (.ret _ _ _ trivial hevr))

theorem footRuns_bipViewTraversePath {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cap nE nI nC nF x0 c1 c2 remCap pathBuf out2 tmp2 : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hx0 : x0 < cfg.n) (hΔ : 1 ≤ cfg.Δ) (hc1 : c1 ≤ cfg.Δ) (hc2 : c2 ≤ cfg.Δ)
    (hW_disj_base : ∀ a, ((pathBuf ≤ a ∧ a < pathBuf + remCap) ∨
      a = out2 ∨ a = out2 + 1 ∨ a = tmp2 ∨ a = tmp2 + 1) → h_base a = none)
    (hW_disj_view : ∀ a, ((pathBuf ≤ a ∧ a < pathBuf + remCap) ∨
      a = out2 ∨ a = out2 + 1 ∨ a = tmp2 ∨ a = tmp2 + 1) → ¬viewRW vh cfg.n cfg.m cfg.Δ cap a)
    (hbuf_disj_tmp : ∀ i < remCap, pathBuf + i ≠ tmp2 ∧ pathBuf + i ≠ tmp2 + 1 ∧
      pathBuf + i ≠ out2 ∧ pathBuf + i ≠ out2 + 1)
    (hrun : Runs w p ω (bipViewTraversePath P.fViewEOC P.fGetEnds)
      (startState [bh, vh, x0, c1, c2, remCap, pathBuf, out2, tmp2] mem pos) o st' k) :
    let W := fun a => (pathBuf ≤ a ∧ a < pathBuf + remCap) ∨
      a = out2 ∨ a = out2 + 1 ∨ a = tmp2 ∨ a = tmp2 + 1
    FootRuns w p ω (fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ W a) W
      (bipViewTraversePath P.fViewEOC P.fGetEnds)
      (startState [bh, vh, x0, c1, c2, remCap, pathBuf, out2, tmp2] mem pos) o st' k ∧
    o.value ≤ remCap ∧ st'.mem out2 < cfg.n ∧
    (∀ i < o.value, st'.mem (pathBuf + i) < cfg.m) := by
  unfold bipViewTraversePath at hrun ⊢
  set W : ℕ → Prop := fun a => (pathBuf ≤ a ∧ a < pathBuf + remCap) ∨
    a = out2 ∨ a = out2 + 1 ∨ a = tmp2 ∨ a = tmp2 + 1
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ W a
  set st0 := startState [bh, vh, x0, c1, c2, remCap, pathBuf, out2, tmp2] mem pos
  obtain ⟨v9, _, hev9, h2, rfl⟩ := runs_seq_assign hrun
  obtain ⟨v10, _, hev10, h3, rfl⟩ := runs_seq_assign h2
  obtain ⟨v11, _, hev11, h4, rfl⟩ := runs_seq_assign h3
  obtain ⟨v12, _, hev12, h5, rfl⟩ := runs_seq_assign h4
  obtain ⟨v13, _, hev13, h6, rfl⟩ := runs_seq_assign h5
  obtain ⟨v14, _, hev14, h7, rfl⟩ := runs_seq_assign h6
  have hv9 : v9 = x0 := by simp [Expr.eval, st0, startState] at hev9; exact hev9.symm
  have hv10 : v10 = c2 := by simp [Expr.eval, st0, startState] at hev10; exact hev10.symm
  have hv11 : v11 = c1 := by simp [Expr.eval, st0, startState] at hev11; exact hev11.symm
  have hv12 : v12 = 0 := eval_const_eq hev12
  have hv13 : v13 = 0 := eval_const_eq hev13
  have hv14 : v14 = 1 := eval_const_eq hev14
  subst v9 v10 v11 v12 v13 v14
  set st6 : State := State.mk st0.mem
    (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update st0.regs 9 x0) 10 c2) 11 c1) 12 0) 13 0) 14 1)
    st0.pos
  rcases runs_seq_iff.mp h7 with ⟨_, _, h7a, _, _⟩ | ⟨st7, c_cond, _, h7a, h7b, rfl⟩
  · obtain ⟨vc, _, _, hbr, _⟩ := runs_cond_iff.mp h7a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_assign_iff.mp hbr; cases hno
  · obtain ⟨vc, c_cond', hevc, hbr, rfl⟩ := runs_cond_iff.mp h7a
    have hcond : FootRuns w p ω R W
        (Stmt.cond (.bin .eq (.reg 3) (.reg 4)) (.assign 14 (.const 0)) .nop)
        st6 .normal st7 ((Expr.bin .eq (.reg 3) (.reg 4)).size + c_cond' + 1) ∧
        st7.mem = mem ∧ st7.regs 0 = bh ∧ st7.regs 1 = vh ∧ st7.regs 5 = remCap ∧
        st7.regs 6 = pathBuf ∧ st7.regs 7 = out2 ∧ st7.regs 8 = tmp2 ∧
        st7.regs 9 = x0 ∧ st7.regs 10 = c2 ∧ st7.regs 11 = c1 ∧ st7.regs 12 = 0 := by
      by_cases hvc : vc = 0
      · simp [hvc] at hbr; obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
        exact ⟨.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _),
          rfl, by simp [st6, st0, startState], by simp [st6, st0, startState], by simp [st6, st0, startState],
          by simp [st6, st0, startState], by simp [st6, st0, startState], by simp [st6, st0, startState],
          by simp [st6], by simp [st6], by simp [st6], by simp [st6]⟩
      · simp [hvc] at hbr; obtain ⟨vg, hevg, _, rfl, rfl⟩ := runs_assign_iff.mp hbr
        exact ⟨.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc (.assign _ _ _ _ trivial hevg),
          rfl, by simp [st6, st0, startState], by simp [st6, st0, startState], by simp [st6, st0, startState],
          by simp [st6, st0, startState], by simp [st6, st0, startState], by simp [st6, st0, startState],
          by simp [st6], by simp [st6], by simp [st6], by simp [st6]⟩
    obtain ⟨hf_cond, hst7_m, hr0, hr1, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12⟩ := hcond
    -- Main while loop via `footRuns_loop_seq`
    obtain ⟨st8, _, _, hf_loop, hI8, h8b, rfl⟩ := footRuns_loop_seq (R := R) (W := W)
      (e := .bin .eq (.reg 14) (.const 1))
      (Inv := fun s => s.regs 0 = bh ∧ s.regs 1 = vh ∧ s.regs 5 = remCap ∧ s.regs 6 = pathBuf ∧
        s.regs 7 = out2 ∧ s.regs 8 = tmp2 ∧
        s.regs 9 < cfg.n ∧ s.regs 10 ≤ cfg.Δ ∧ s.regs 11 ≤ cfg.Δ ∧ s.regs 12 ≤ remCap ∧
        BaseRawOk h_base bh cfg s.mem ∧ ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF s.mem ∧
        ∀ i < s.regs 12, s.mem (pathBuf + i) < cfg.m)
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun s v oo ss cc hs hev hvnz hbd => by
        obtain ⟨sr0, sr1, sr5, sr6, sr7, sr8, scur, sc1, sc2, slen, hb_s, hv_s, hbuf⟩ := hs
        obtain ⟨vse, be, oe, sce, _, _, hae, hpe, hbe, hbd2, rfl⟩ := runs_seq_call hbd
        rw [P.hp_viewEOC] at hpe; cases hpe
        have hvse : vse = [bh, vh, s.regs 9, s.regs 10] := by
          simp [evalArgs, Expr.eval, sr0, sr1] at hae; exact hae.symm
        subst vse
        obtain ⟨hfe, hoe_le, hsce_mem⟩ := footRuns_bipViewEdgeOfColor P.hp_baseEOC hb_s hv_s scur hΔ sc1 hbe
        set s1 := { sce with regs := Function.update s.regs 15 oe.value }
        obtain ⟨vc1, _, hevc1, hbr1, rfl⟩ := runs_cond_iff.mp hbd2
        by_cases hvc1 : vc1 = 0
        · simp [hvc1] at hbr1
          have hoe_nz : oe.value ≠ 0 :=
            fun h0 => ((eval_eq_zero_iff hevc1).mpr (by simpa [s1] using h0)) hvc1
          obtain ⟨vc2, _, hevc2, hbr2, rfl⟩ := runs_cond_iff.mp hbr1
          by_cases hvc2 : vc2 = 0
          · simp [hvc2] at hbr2
            have hlen_lt : s.regs 12 < remCap := by
              have hne : s.regs 12 ≠ remCap := fun heq =>
                ((eval_eq_reg_reg_iff hevc2).mpr (by simp [s1, sr5, heq])) hvc2
              omega
            obtain ⟨ve, _, heve, hb1, rfl⟩ := runs_seq_assign hbr2
            have hve : ve = oe.value - 1 := by have := eval_sub_reg_const heve; simpa [s1] using this
            subst ve; set s2 := { s1 with regs := Function.update s1.regs 16 (oe.value - 1) }
            obtain ⟨xp, vp, _, hap, hep, hb2, rfl⟩ := runs_seq_store hb1
            have hxp : xp = pathBuf + s.regs 12 := by have := eval_add_reg_reg hap; simpa [s2, s1, sr6] using this
            subst xp
            have hvp : vp = oe.value - 1 := by simp [Expr.eval, s2] at hep; exact hep.symm
            subst vp
            set s3 := { s2 with mem := Function.update sce.mem (pathBuf + s.regs 12) (oe.value - 1) }
            obtain ⟨vl, _, hevl, hb3, rfl⟩ := runs_seq_assign hb2
            have hvl : vl = s.regs 12 + 1 := by have := eval_add_reg_const hevl; simpa [s3, s2, s1] using this
            subst vl; set s4 := { s3 with regs := Function.update s3.regs 12 (s.regs 12 + 1) }
            obtain ⟨vsg, bg, og, scg, _, _, hag, hpg, hbg, hb4, rfl⟩ := runs_seq_call hb3
            rw [P.hp_getEnds] at hpg; cases hpg
            have hvsg : vsg = [bh, oe.value - 1, tmp2] := by
              simp [evalArgs, Expr.eval, s4, s3, s2, s1, sr0, sr8] at hag; exact hag.symm
            subst vsg
            have hbase_s4 : BaseRawOk h_base bh cfg s4.mem := hb_s.of_in fun a val hav => by
              have hne : a ≠ pathBuf + s.regs 12 := fun h => by
                have := hW_disj_base a (Or.inl ⟨by omega, by omega⟩); rw [this] at hav; cases hav
              simp [s4, s3, Function.update_of_ne hne, hsce_mem]; exact hb_s.h_in a val hav
            obtain ⟨hfg, hu_lt, hv_lt⟩ := footRuns_bipBaseGetEnds (W := fun a => a = tmp2 ∨ a = tmp2 + 1)
              hbase_s4 (by omega) (Or.inl rfl) (Or.inr rfl)
              (fun a ha => hW_disj_base a (by rcases ha with rfl | rfl <;> simp)) hbg
            set s5 := { scg with regs := Function.update s4.regs 17 og.value }
            obtain ⟨veu, _, heveu, hb5, rfl⟩ := runs_seq_assign hb4
            have hveu : veu = scg.mem tmp2 := by have := eval_load_reg_eq heveu; simpa [s5, s4, s3, s2, s1, sr8] using this
            subst veu; set s6 := { s5 with regs := Function.update s5.regs 18 (scg.mem tmp2) }
            obtain ⟨vev, _, hevev, hb6, rfl⟩ := runs_seq_assign hb5
            have hvev : vev = scg.mem (tmp2 + 1) := by have := eval_load_reg_const hevev; simpa [s6, s5, s4, s3, s2, s1, sr8] using this
            subst vev; set s7 := { s6 with regs := Function.update s6.regs 19 (scg.mem (tmp2 + 1)) }
            obtain ⟨xz1, vz1, _, haz1, hez1, hb7, rfl⟩ := runs_seq_store hb6
            have hxz1 : xz1 = tmp2 := by simp [Expr.eval, s7, s6, s5, s4, s3, s2, s1, sr8] at haz1; exact haz1.symm
            subst xz1
            obtain ⟨xz2, vz2, _, haz2, hez2, hb8, rfl⟩ := runs_seq_store hb7
            have hxz2 : xz2 = tmp2 + 1 := by have := eval_add_reg_const haz2; simpa [s7, s6, s5, s4, s3, s2, s1, sr8] using this
            subst xz2
            set s8 := { s7 with mem := Function.update (Function.update scg.mem tmp2 vz1) (tmp2 + 1) vz2 }
            -- if eu == cur { cur := ev } else { cur := eu }
            rcases runs_seq_iff.mp hb8 with ⟨_, _, hca, _, _⟩ | ⟨s9, c_ca, _, hca, hcb, rfl⟩
            · obtain ⟨vc3, _, _, hbr3, _⟩ := runs_cond_iff.mp hca
              by_cases hvc3 : vc3 = 0 <;> (simp [hvc3] at hbr3; obtain ⟨_, _, hno, _, _⟩ := runs_assign_iff.mp hbr3; cases hno)
            · obtain ⟨vc3, c_ca', hevc3, hbr3, rfl⟩ := runs_cond_iff.mp hca
              have hcur_step : FootRuns w p ω R W
                  (Stmt.cond (.bin .eq (.reg 18) (.reg 9)) (.assign 9 (.reg 19)) (.assign 9 (.reg 18)))
                  s8 .normal s9 ((Expr.bin .eq (.reg 18) (.reg 9)).size + c_ca' + 1) ∧
                  s9.mem = s8.mem ∧ s9.regs 9 < cfg.n ∧
                  (∀ r, r ≠ 9 → s9.regs r = s8.regs r) := by
                by_cases hvc3 : vc3 = 0
                · simp [hvc3] at hbr3; obtain ⟨vn, hevn, _, rfl, rfl⟩ := runs_assign_iff.mp hbr3
                  have hvn : vn = scg.mem tmp2 := by simp [Expr.eval, s8, s7, s6] at hevn; exact hevn.symm
                  exact ⟨.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc3 ▸ hevc3) (.assign _ _ _ _ trivial hevn),
                    rfl, by simp [hvn, hu_lt], fun r hr => Function.update_of_ne hr _ _⟩
                · simp [hvc3] at hbr3; obtain ⟨vn, hevn, _, rfl, rfl⟩ := runs_assign_iff.mp hbr3
                  have hvn : vn = scg.mem (tmp2 + 1) := by simp [Expr.eval, s8, s7] at hevn; exact hevn.symm
                  exact ⟨.cond_true _ _ _ _ _ vc3 _ _ ⟨trivial, trivial⟩ hevc3 hvc3 (.assign _ _ _ _ trivial hevn),
                    rfl, by simp [hvn, hv_lt], fun r hr => Function.update_of_ne hr _ _⟩
              obtain ⟨hf_cur, hs9_m, hcur', hs9_r⟩ := hcur_step
              obtain ⟨vsw, _, hevsw, hb9, rfl⟩ := runs_seq_assign hcb
              obtain ⟨vc_new, _, hevc_new, hb10, rfl⟩ := runs_seq_assign hb9
              obtain ⟨vo_new, hevo_new, rfl, rfl, rfl⟩ := runs_assign_iff.mp hb10
              have hvsw : vsw = s.regs 10 := by
                simp [Expr.eval, hs9_r 10 (by omega), s8, s7, s6, s5, s4, s3, s2, s1] at hevsw; exact hevsw.symm
              have hvc_new : vc_new = s.regs 11 := by
                simp [Expr.eval, hs9_r 11 (by omega), s8, s7, s6, s5, s4, s3, s2, s1] at hevc_new; exact hevc_new.symm
              have hvo_new : vo_new = vsw := by simp [Expr.eval] at hevo_new; exact hevo_new.symm
              have hmem_outW : ∀ a, ¬W a → s9.mem a = s.mem a := fun a hnotW => by
                have hne1 : a ≠ tmp2 := fun h => hnotW (Or.inr (Or.inr (Or.inr (Or.inl h))))
                have hne2 : a ≠ tmp2 + 1 := fun h => hnotW (Or.inr (Or.inr (Or.inr (Or.inr h))))
                have hne3 : a ≠ pathBuf + s.regs 12 := fun h => hnotW (Or.inl ⟨by omega, by omega⟩)
                have hmp := hfg.mem_preserves a (fun hw => by rcases hw with rfl | rfl; exact hne1 rfl; exact hne2 rfl)
                dsimp only [startState, s4, s3] at hmp
                rw [hs9_m]; simp only [s8, Function.update_of_ne hne2, Function.update_of_ne hne1]
                rw [hmp, Function.update_of_ne hne3, hsce_mem]
              have hbase' : BaseRawOk h_base bh cfg s9.mem := hb_s.of_in fun a val hav => by
                rw [hmem_outW a (fun hwa => by rw [hW_disj_base a hwa] at hav; cases hav)]
                exact hb_s.h_in a val hav
              have hview' : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF s9.mem :=
                hv_s.of_agree fun a hlo hhi => hmem_outW a (fun hwa => hW_disj_view a hwa ⟨hlo, hhi⟩)
              have hbuf' : ∀ i < s.regs 12 + 1, s9.mem (pathBuf + i) < cfg.m := fun i hi => by
                have hdisj_i := hbuf_disj_tmp i (by omega)
                have hmp := hfg.mem_preserves (pathBuf + i) (fun hw => by rcases hw with h | h; exact hdisj_i.1 h; exact hdisj_i.2.1 h)
                dsimp only [startState, s4, s3] at hmp
                rw [hs9_m]; simp only [s8, Function.update_of_ne hdisj_i.2.1, Function.update_of_ne hdisj_i.1]
                rw [hmp]
                by_cases hi_eq : i = s.regs 12
                · subst hi_eq; rw [Function.update_self]; omega
                · rw [Function.update_of_ne (by omega), hsce_mem]; exact hbuf i (by omega)
              refine ⟨rfl,
                .seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae P.hp_viewEOC
                  (hfe.mono (fun _ ha => ha.imp id Or.inl) (fun _ h => h.elim)))
                (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc1 ▸ hevc1)
                (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc2 ▸ hevc2)
                (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ heve)
                (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial hap hep (Or.inl ⟨by omega, by omega⟩))
                (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hevl)
                (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hag P.hp_getEnds
                  (hfg.mono (fun _ ha => Or.inl ha) (fun _ ha => Or.inr (Or.inr (Or.inr ha)))))
                (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [sr8])))))))) heveu)
                (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [sr8])))))))) hevev)
                (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ trivial trivial haz1 hez1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial haz2 hez2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                (.seq_norm _ _ _ _ _ _ _ _ hf_cur
                (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hevsw)
                (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hevc_new)
                (.assign _ _ _ _ trivial hevo_new)))))))))))))),
                by simp [hs9_r 0 (by omega), s8, s7, s6, s5, s4, s3, s2, s1, sr0],
                by simp [hs9_r 1 (by omega), s8, s7, s6, s5, s4, s3, s2, s1, sr1],
                by simp [hs9_r 5 (by omega), s8, s7, s6, s5, s4, s3, s2, s1, sr5],
                by simp [hs9_r 6 (by omega), s8, s7, s6, s5, s4, s3, s2, s1, sr6],
                by simp [hs9_r 7 (by omega), s8, s7, s6, s5, s4, s3, s2, s1, sr7],
                by simp [hs9_r 8 (by omega), s8, s7, s6, s5, s4, s3, s2, s1, sr8],
                by simpa using hcur', by simpa [hvc_new] using sc2, by simpa [hvo_new, hvsw] using sc1,
                by simp [hs9_r 12 (by omega), s8, s7, s6, s5, s4]; omega,
                hbase', hview', by simpa [hs9_r 12 (by omega), s8, s7, s6, s5, s4] using hbuf'⟩
          · simp [hvc2] at hbr2
            obtain ⟨vt, _, hevt, hb2, rfl⟩ := runs_seq_assign hbr2
            obtain ⟨vg, hevg, rfl, rfl, rfl⟩ := runs_assign_iff.mp hb2
            exact ⟨rfl,
              .seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae P.hp_viewEOC
                (hfe.mono (fun _ ha => ha.imp id Or.inl) (fun _ h => h.elim)))
              (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc1 ▸ hevc1)
              (.cond_true _ _ _ _ _ vc2 _ _ ⟨trivial, trivial⟩ hevc2 hvc2
              (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hevt) (.assign _ _ _ _ trivial hevg)))),
              by simp [s1, sr0], by simp [s1, sr1], by simp [s1, sr5], by simp [s1, sr6],
              by simp [s1, sr7], by simp [s1, sr8], by simpa [s1] using scur, by simpa [s1] using sc1,
              by simpa [s1] using sc2, by simpa [s1] using slen,
              by change BaseRawOk _ _ _ sce.mem; rw [hsce_mem]; exact hb_s,
              by change ViewRawOk _ _ _ _ _ _ _ _ _ sce.mem; rw [hsce_mem]; exact hv_s,
              by simpa [s1, hsce_mem] using hbuf⟩
        · simp [hvc1] at hbr1
          obtain ⟨vg, hevg, rfl, rfl, rfl⟩ := runs_assign_iff.mp hbr1
          exact ⟨rfl,
            .seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hae P.hp_viewEOC
              (hfe.mono (fun _ ha => ha.imp id Or.inl) (fun _ h => h.elim)))
            (.cond_true _ _ _ _ _ vc1 _ _ ⟨trivial, trivial⟩ hevc1 hvc1 (.assign _ _ _ _ trivial hevg)),
            by simp [s1, sr0], by simp [s1, sr1], by simp [s1, sr5], by simp [s1, sr6],
            by simp [s1, sr7], by simp [s1, sr8], by simpa [s1] using scur, by simpa [s1] using sc1,
            by simpa [s1] using sc2, by simpa [s1] using slen,
            by change BaseRawOk _ _ _ sce.mem; rw [hsce_mem]; exact hb_s,
            by change ViewRawOk _ _ _ _ _ _ _ _ _ sce.mem; rw [hsce_mem]; exact hv_s,
            by simpa [s1, hsce_mem] using hbuf⟩)
      ⟨hr0, hr1, hr5, hr6, hr7, hr8, hr9 ▸ hx0, hr10 ▸ hc2, hr11 ▸ hc1, by omega,
        hst7_m ▸ hb, hst7_m ▸ hv, fun i hi => by omega⟩ h7b
    obtain ⟨_, _, _, _, hr7_8, _, hcur8, _, _, hlen8, _, _, hbuf8⟩ := hI8
    -- mem[out2] := cur; mem[out2 + 1] := trunc; return len
    obtain ⟨xo1, vo1, _, hao1, heo1, h9, rfl⟩ := runs_seq_store h8b
    have hxo1 : xo1 = out2 := by simp [Expr.eval, hr7_8] at hao1; exact hao1.symm
    subst xo1
    have hvo1 : vo1 = st8.regs 9 := by simp [Expr.eval] at heo1; exact heo1.symm
    subst vo1
    obtain ⟨xo2, vo2, _, hao2, heo2, h10, rfl⟩ := runs_seq_store h9
    have hxo2 : xo2 = out2 + 1 := by have := eval_add_reg_const hao2; simpa [hr7_8] using this
    subst xo2
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h10
    have hvr : vr = st8.regs 12 := by simp [Expr.eval] at hevr; exact hevr.symm
    refine ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev9)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev10)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev11)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev12)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev13)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ trivial hev14)
      (.seq_norm _ _ _ _ _ _ _ _ hf_cond
      (.seq_norm _ _ _ _ _ _ _ _ hf_loop
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ trivial trivial hao1 heo1 (Or.inr (Or.inl rfl)))
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial hao2 heo2 (Or.inr (Or.inr (Or.inl rfl))))
      (.ret _ _ _ trivial hevr)))))))))),
      by simp only [Outcome.value]; rw [hvr]; exact hlen8,
      by simp [hcur8],
      fun i hi => by
        simp only [Outcome.value] at hi; rw [hvr] at hi
        have hd := hbuf_disj_tmp i (by omega)
        simp [Function.update_of_ne hd.2.2.2, Function.update_of_ne hd.2.2.1, hbuf8 i hi]⟩

theorem footRuns_bipViewFlipBuf {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cap nE nI nC nF pathBuf len c1 c2 tmp2 : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc1 : c1 ≤ cfg.Δ) (hc2 : c2 ≤ cfg.Δ)
    (hbuf : ∀ i < len, mem (pathBuf + i) < cfg.m)
    (hnE : nE + 4 * len ≤ cap) (hnI : nI + 8 * len ≤ 4 * cap) (hnF : nF + 4 * len ≤ 2 * cap)
    (hW_disj_base : ∀ a, (viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = tmp2 ∨ a = tmp2 + 1) → h_base a = none)
    (htmp_disj_view : ¬viewRW vh cfg.n cfg.m cfg.Δ cap tmp2 ∧ ¬viewRW vh cfg.n cfg.m cfg.Δ cap (tmp2 + 1))
    (hbuf_disj_W : ∀ i < len, ¬viewRW vh cfg.n cfg.m cfg.Δ cap (pathBuf + i) ∧
      pathBuf + i ≠ tmp2 ∧ pathBuf + i ≠ tmp2 + 1)
    (hrun : Runs w p ω (bipViewFlipBuf P.fViewSet)
      (startState [bh, vh, pathBuf, len, c1, c2, tmp2] mem pos) o st' k) :
    let W := fun a => viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = tmp2 ∨ a = tmp2 + 1
    let R := fun a => h_base a ≠ none ∨ W a ∨ (pathBuf ≤ a ∧ a < pathBuf + len)
    FootRuns w p ω R W (bipViewFlipBuf P.fViewSet)
      (startState [bh, vh, pathBuf, len, c1, c2, tmp2] mem pos) o st' k ∧
    ∃ nE' nI' nF', nE' ≤ nE + 4 * len ∧ nI' ≤ nI + 8 * len ∧ nF' ≤ nF + 4 * len ∧
      ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE' nI' nC nF' st'.mem := by
  unfold bipViewFlipBuf at hrun ⊢
  set W : ℕ → Prop := fun a => viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = tmp2 ∨ a = tmp2 + 1
  set R : ℕ → Prop := fun a => h_base a ≠ none ∨ W a ∨ (pathBuf ≤ a ∧ a < pathBuf + len)
  set st0 := startState [bh, vh, pathBuf, len, c1, c2, tmp2] mem pos
  -- Loop 1: uncolor all `len` edges in `pathBuf`
  obtain ⟨st1, _, _, hf_lp1, hI1, h2, rfl⟩ := footRuns_forRange_seq (R := R) (W := W)
    (r := 7) (rHi := 3)
    (Inv := fun i s => s.regs 0 = bh ∧ s.regs 1 = vh ∧ s.regs 2 = pathBuf ∧ s.regs 3 = len ∧
      s.regs 4 = c1 ∧ s.regs 5 = c2 ∧ s.regs 6 = tmp2 ∧
      BaseRawOk h_base bh cfg s.mem ∧ (∀ j < len, s.mem (pathBuf + j) = mem (pathBuf + j)) ∧
      ∃ nE1 nI1 nF1, nE1 ≤ nE + 2 * i ∧ nI1 ≤ nI + 4 * i ∧ nF1 ≤ nF + 2 * i ∧
        ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE1 nI1 nC nF1 s.mem)
    (by omega)
    (fun i s oo ss _ hs hlt hri hbd => by
      obtain ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, hb_s, hbuf_eq, nE1, nI1, nF1, hnE1, hnI1, hnF1, hv_s⟩ := hs
      obtain ⟨ve, _, heve, hbd2, rfl⟩ := runs_seq_assign hbd
      have hve : ve = mem (pathBuf + i) := by
        have := eval_load_reg_reg heve; rw [sr2, hri, hbuf_eq i (by omega)] at this; exact this
      subst ve
      set s1 := { s with regs := Function.update s.regs 8 (mem (pathBuf + i)) }
      obtain ⟨vs, b, ov, sc, _, ha, hp, hbc, rfl, rfl, rfl⟩ := runs_call_iff.mp hbd2
      rw [P.hp_viewSet] at hp; cases hp
      have hvs : vs = [bh, vh, mem (pathBuf + i), 0, tmp2] := by
        obtain ⟨a1, _, ha1, hr1, rfl⟩ := evalArgs_cons ha
        obtain ⟨a2, _, ha2, hr2, rfl⟩ := evalArgs_cons hr1
        obtain ⟨a3, _, ha3, hr3, rfl⟩ := evalArgs_cons hr2
        obtain ⟨a4, _, ha4, hr4, rfl⟩ := evalArgs_cons hr3
        obtain ⟨a5, _, ha5, hr5, rfl⟩ := evalArgs_cons hr4
        have ha4' := eval_const_eq ha4
        simp [evalArgs, Expr.eval, s1, sr0, sr1, sr6] at ha1 ha2 ha3 ha5 hr5
        rw [← ha1, ← ha2, ← ha3, ha4', ← ha5, ← hr5]
      subst vs
      obtain ⟨hfv, nE2, nI2, nF2, hnE2, hnI2, hnF2, hv2⟩ := footRuns_bipViewSetColor
        P.hp_getEnds P.hp_viewGet P.hp_baseGet P.hp_viewUncolor P.hp_viewColor P.hp_writeSlot P.hp_pushFreed
        hb_s hv_s (hbuf i (by omega)) (Nat.zero_le _) (by omega) (by omega) (by omega)
        ⟨hW_disj_base tmp2 (Or.inr (Or.inl rfl)), hW_disj_base (tmp2 + 1) (Or.inr (Or.inr rfl))⟩
        htmp_disj_view hbc
      have hb2 : BaseRawOk h_base bh cfg sc.mem := hb_s.of_in fun a val hav => by
        have hmp := hfv.mem_preserves a (fun hwa => by rw [hW_disj_base a hwa] at hav; cases hav)
        dsimp only [startState, s1] at hmp; rw [hmp]; exact hb_s.h_in a val hav
      have hbuf2 : ∀ j < len, sc.mem (pathBuf + j) = mem (pathBuf + j) := fun j hj => by
        have hdj := hbuf_disj_W j hj
        have hmp := hfv.mem_preserves (pathBuf + j) (fun hwa => by
          rcases hwa with h | h | h; exact hdj.1 h; exact hdj.2.1 h; exact hdj.2.2 h)
        dsimp only [startState, s1] at hmp; rw [hmp]; exact hbuf_eq j hj
      refine ⟨rfl,
        .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_reg (Or.inr (Or.inr ⟨by omega, by omega⟩))) heve)
        (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha P.hp_viewSet
          (hfv.mono (fun _ ha => ha.imp id Or.inl) (fun _ ha => ha))),
        by simp [s1, hri], by simp [s1, sr3],
        ⟨by simp [s1, sr0], by simp [s1, sr1], by simp [s1, sr2], by simp [s1, sr3],
          by simp [s1, sr4], by simp [s1, sr5], by simp [s1, sr6],
          hb2, hbuf2, nE2, nI2, nF2, by omega, by omega, by omega, hv2⟩⟩)
    ⟨by simp [st0, startState], by simp [st0, startState], by simp [st0, startState], by simp [st0, startState],
      by simp [st0, startState], by simp [st0, startState], by simp [st0, startState],
      hb, fun _ _ => rfl, nE, nI, nF, by omega, by omega, by omega, hv⟩ hrun
  -- Loop 2: recolor all `len` edges alternating `c1` / `c2`
  have hst0_r3 : st0.regs 3 = len := by simp [st0, startState]
  rw [hst0_r3] at hI1
  obtain ⟨sr0_1, sr1_1, sr2_1, sr3_1, sr4_1, sr5_1, sr6_1, hb1, hbuf1, nE_mid, nI_mid, nF_mid,
    hnEm, hnIm, hnFm, hv1⟩ := hI1
  obtain ⟨st2, _, _, hf_lp2, hI2, hret, rfl⟩ := footRuns_forRange_seq (R := R) (W := W)
    (r := 7) (rHi := 3)
    (Inv := fun i s => s.regs 0 = bh ∧ s.regs 1 = vh ∧ s.regs 2 = pathBuf ∧ s.regs 3 = len ∧
      s.regs 4 = c1 ∧ s.regs 5 = c2 ∧ s.regs 6 = tmp2 ∧
      BaseRawOk h_base bh cfg s.mem ∧ (∀ j < len, s.mem (pathBuf + j) = mem (pathBuf + j)) ∧
      ∃ nE2 nI2 nF2, nE2 ≤ nE_mid + 2 * i ∧ nI2 ≤ nI_mid + 4 * i ∧ nF2 ≤ nF_mid + 2 * i ∧
        ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE2 nI2 nC nF2 s.mem)
    (by omega)
    (fun i s oo ss _ hs hlt hri hbd => by
      obtain ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, hb_s, hbuf_eq, nE2, nI2, nF2, hnE2, hnI2, hnF2, hv_s⟩ := hs
      obtain ⟨ve, _, heve, hbd2, rfl⟩ := runs_seq_assign hbd
      have hve : ve = mem (pathBuf + i) := by
        have := eval_load_reg_reg heve; rw [sr2, hri, hbuf_eq i (by omega)] at this; exact this
      subst ve
      set s1 := { s with regs := Function.update s.regs 8 (mem (pathBuf + i)) }
      obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp hbd2
      by_cases hvc : vc = 0
      · simp [hvc] at hbr
        obtain ⟨vs, b, ov, sc, _, ha, hp, hbc, rfl, rfl, rfl⟩ := runs_call_iff.mp hbr
        rw [P.hp_viewSet] at hp; cases hp
        have hvs : vs = [bh, vh, mem (pathBuf + i), c2, tmp2] := by
          simp [evalArgs, Expr.eval, s1, sr0, sr1, sr5, sr6] at ha; exact ha.symm
        subst vs
        obtain ⟨hfv, nE3, nI3, nF3, hnE3, hnI3, hnF3, hv3⟩ := footRuns_bipViewSetColor
          P.hp_getEnds P.hp_viewGet P.hp_baseGet P.hp_viewUncolor P.hp_viewColor P.hp_writeSlot P.hp_pushFreed
          hb_s hv_s (hbuf i (by omega)) hc2 (by omega) (by omega) (by omega)
          ⟨hW_disj_base tmp2 (Or.inr (Or.inl rfl)), hW_disj_base (tmp2 + 1) (Or.inr (Or.inr rfl))⟩
          htmp_disj_view hbc
        have hb3 : BaseRawOk h_base bh cfg sc.mem := hb_s.of_in fun a val hav => by
          have hmp := hfv.mem_preserves a (fun hwa => by rw [hW_disj_base a hwa] at hav; cases hav)
          dsimp only [startState, s1] at hmp; rw [hmp]; exact hb_s.h_in a val hav
        have hbuf3 : ∀ j < len, sc.mem (pathBuf + j) = mem (pathBuf + j) := fun j hj => by
          have hdj := hbuf_disj_W j hj
          have hmp := hfv.mem_preserves (pathBuf + j) (fun hwa => by
            rcases hwa with h | h | h; exact hdj.1 h; exact hdj.2.1 h; exact hdj.2.2 h)
          dsimp only [startState, s1] at hmp; rw [hmp]; exact hbuf_eq j hj
        refine ⟨rfl,
          .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_reg (Or.inr (Or.inr ⟨by omega, by omega⟩))) heve)
          (.cond_false _ _ _ _ _ _ _ ⟨⟨trivial, trivial⟩, trivial⟩ (hvc ▸ hevc)
          (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha P.hp_viewSet
            (hfv.mono (fun _ ha => ha.imp id Or.inl) (fun _ ha => ha)))),
          by simp [s1, hri], by simp [s1, sr3],
          ⟨by simp [s1, sr0], by simp [s1, sr1], by simp [s1, sr2], by simp [s1, sr3],
            by simp [s1, sr4], by simp [s1, sr5], by simp [s1, sr6],
            hb3, hbuf3, nE3, nI3, nF3, by omega, by omega, by omega, hv3⟩⟩
      · simp [hvc] at hbr
        obtain ⟨vs, b, ov, sc, _, ha, hp, hbc, rfl, rfl, rfl⟩ := runs_call_iff.mp hbr
        rw [P.hp_viewSet] at hp; cases hp
        have hvs : vs = [bh, vh, mem (pathBuf + i), c1, tmp2] := by
          simp [evalArgs, Expr.eval, s1, sr0, sr1, sr4, sr6] at ha; exact ha.symm
        subst vs
        obtain ⟨hfv, nE3, nI3, nF3, hnE3, hnI3, hnF3, hv3⟩ := footRuns_bipViewSetColor
          P.hp_getEnds P.hp_viewGet P.hp_baseGet P.hp_viewUncolor P.hp_viewColor P.hp_writeSlot P.hp_pushFreed
          hb_s hv_s (hbuf i (by omega)) hc1 (by omega) (by omega) (by omega)
          ⟨hW_disj_base tmp2 (Or.inr (Or.inl rfl)), hW_disj_base (tmp2 + 1) (Or.inr (Or.inr rfl))⟩
          htmp_disj_view hbc
        have hb3 : BaseRawOk h_base bh cfg sc.mem := hb_s.of_in fun a val hav => by
          have hmp := hfv.mem_preserves a (fun hwa => by rw [hW_disj_base a hwa] at hav; cases hav)
          dsimp only [startState, s1] at hmp; rw [hmp]; exact hb_s.h_in a val hav
        have hbuf3 : ∀ j < len, sc.mem (pathBuf + j) = mem (pathBuf + j) := fun j hj => by
          have hdj := hbuf_disj_W j hj
          have hmp := hfv.mem_preserves (pathBuf + j) (fun hwa => by
            rcases hwa with h | h | h; exact hdj.1 h; exact hdj.2.1 h; exact hdj.2.2 h)
          dsimp only [startState, s1] at hmp; rw [hmp]; exact hbuf_eq j hj
        refine ⟨rfl,
          .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_reg (Or.inr (Or.inr ⟨by omega, by omega⟩))) heve)
          (.cond_true _ _ _ _ _ vc _ _ ⟨⟨trivial, trivial⟩, trivial⟩ hevc hvc
          (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha P.hp_viewSet
            (hfv.mono (fun _ ha => ha.imp id Or.inl) (fun _ ha => ha)))),
          by simp [s1, hri], by simp [s1, sr3],
          ⟨by simp [s1, sr0], by simp [s1, sr1], by simp [s1, sr2], by simp [s1, sr3],
            by simp [s1, sr4], by simp [s1, sr5], by simp [s1, sr6],
            hb3, hbuf3, nE3, nI3, nF3, by omega, by omega, by omega, hv3⟩⟩)
    ⟨by simp [sr0_1], by simp [sr1_1], by simp [sr2_1], by simp [sr3_1],
      by simp [sr4_1], by simp [sr5_1], by simp [sr6_1],
      hb1, hbuf1, nE_mid, nI_mid, nF_mid, by omega, by omega, by omega, hv1⟩ h2
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  rw [sr3_1] at hI2
  obtain ⟨_, _, _, _, _, _, _, _, _, nEf, nIf, nFf, hnEf, hnIf, hnFf, hvf⟩ := hI2
  exact ⟨.seq_norm _ _ _ _ _ _ _ _ hf_lp1 (.seq_norm _ _ _ _ _ _ _ _ hf_lp2 (.ret _ _ _ trivial hevr)),
    nEf, nIf, nFf, by omega, by omega, by omega, hvf⟩

/-! ### 4. `FootRuns` for all 8 `Alg1WhileStep` procedures -/

theorem footRuns_alg1WhileCaseDirect {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e c : ℕ} {cfg : BipBaseCfg}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hc_le : c ≤ cfg.Δ) (hrem_pos : 1 ≤ mem (cb + 9))
    (hnE : nE + 2 ≤ cap) (hnI : nI + 4 ≤ 4 * cap) (hnF : nF + 2 ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1WhileCaseDirect P.fViewSet) (startState [bh, vh, cb, e, c] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1WhileCaseDirect P.fViewSet) (startState [bh, vh, cb, e, c] mem pos) o st' k := by
  unfold alg1WhileCaseDirect at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set W := copyRW cb vh cfg.n cfg.m cfg.Δ cap
  set R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, cb, e, c] mem pos
  obtain ⟨v5, _, hev5, h2, rfl⟩ := runs_seq_assign hrun
  have hv5 : v5 = ccfg.inPhiC := by have := eval_load_reg_const hev5; simpa [st0, startState, hc.hdr.2.1] using this
  subst v5; set st1 := { st0 with regs := Function.update st0.regs 5 ccfg.inPhiC }
  obtain ⟨v6, _, hev6, h3, rfl⟩ := runs_seq_assign h2
  have hv6 : v6 = ccfg.cArr := by have := eval_load_reg_const hev6; simpa [st1, st0, startState, hc.hdr.2.2.2.1] using this
  subst v6; set st2 := { st1 with regs := Function.update st1.regs 6 ccfg.cArr }
  obtain ⟨v7, _, hev7, h4, rfl⟩ := runs_seq_assign h3
  have hv7 : v7 = ccfg.tmp4 := by have := eval_load_reg_const hev7; simpa [st2, st1, st0, startState, hc.hdr.2.2.2.2.2.2.1] using this
  subst v7; set st3 := { st2 with regs := Function.update st2.regs 7 ccfg.tmp4 }
  obtain ⟨lenC, _, hev8, h5, rfl⟩ := runs_seq_assign h4
  have hv8 : lenC = mem (cb + 8) := by have := eval_load_reg_const hev8; simpa [st3, st2, st1, st0, startState] using this
  subst lenC; set st4 := { st3 with regs := Function.update st3.regs 8 (mem (cb + 8)) }
  obtain ⟨remCap, _, hev9, h6, rfl⟩ := runs_seq_assign h5
  have hv9 : remCap = mem (cb + 9) := by have := eval_load_reg_const hev9; simpa [st4, st3, st2, st1, st0, startState] using this
  subst remCap; set st5 := { st4 with regs := Function.update st4.regs 9 (mem (cb + 9)) }
  obtain ⟨tmp2, _, hev10, h7, rfl⟩ := runs_seq_assign h6
  have hv10 : tmp2 = ccfg.tmp4 + 2 := by have := eval_add_reg_const hev10; simpa [st5, st4, st3, st2, st1, st0, startState] using this
  subst tmp2; set st6 := { st5 with regs := Function.update st5.regs 10 (ccfg.tmp4 + 2) }
  obtain ⟨vs, _, o1, sc1, _, _, ha1, hp1, hb1, h8, rfl⟩ := runs_seq_call h7
  rw [P.hp_viewSet] at hp1; cases hp1
  have hvs : vs = [bh, vh, e, c, ccfg.tmp4 + 2] := by
    simp [evalArgs, Expr.eval, st6, st5, st4, st3, st2, st1, st0, startState] at ha1; exact ha1.symm
  subst vs
  have ht2_in : cb ≤ ccfg.tmp4 + 2 ∧ ccfg.tmp4 + 2 < cb + copyBlockStride cfg.n cfg.m cfg.Δ :=
    ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
  have ht3_in : cb ≤ ccfg.tmp4 + 2 + 1 ∧ ccfg.tmp4 + 2 + 1 < cb + copyBlockStride cfg.n cfg.m cfg.Δ :=
    ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
  obtain ⟨hf_vs, _⟩ := footRuns_bipViewSetColor
    P.hp_getEnds P.hp_viewGet P.hp_baseGet P.hp_viewUncolor P.hp_viewColor P.hp_writeSlot P.hp_pushFreed
    hb hv he hc_le hnE hnI hnF
    ⟨hdisj_base _ (Or.inl ht2_in), hdisj_base _ (Or.inl ht3_in)⟩
    ⟨fun h => hdisj_vc _ h ht2_in, fun h => hdisj_vc _ h ht3_in⟩ hb1
  obtain ⟨x1, _, _, has1, hes1, h9, rfl⟩ := runs_seq_store h8
  have hx1 : x1 = ccfg.cArr + mem (cb + 8) := by have := eval_add_reg_reg has1; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x1
  obtain ⟨x2, _, _, has2, hes2, h10, rfl⟩ := runs_seq_store h9
  have hx2 : x2 = ccfg.inPhiC + e := by have := eval_add_reg_reg has2; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x2
  obtain ⟨x3, _, _, has3, hes3, h11, rfl⟩ := runs_seq_store h10
  have hx3 : x3 = cb + 8 := by have := eval_add_reg_const has3; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x3
  obtain ⟨x4, _, _, has4, hes4, h12, rfl⟩ := runs_seq_store h11
  have hx4 : x4 = cb + 9 := by have := eval_add_reg_const has4; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x4
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h12
  have hlenC_lt : mem (cb + 8) < ccfg.capPC := by
    have hsum : mem (cb + 7) + mem (cb + 8) + mem (cb + 9) ≤ ccfg.capPC := hc.hdr.2.2.2.2.2.2.2.1; omega
  exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (by omega)))) hev5)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev6)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev7)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev8)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st4, st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev9)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev10)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 P.hp_viewSet
      (hf_vs.mono (fun a ha => by rcases ha with h | h | rfl | rfl; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl ht2_in); exact Or.inr (Or.inl ht3_in))
        (fun a ha => by rcases ha with h | rfl | rfl; exact Or.inr h; exact Or.inl ht2_in; exact Or.inl ht3_in)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has1 hes1 (cArr_in_copyRW hlenC_lt))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has2 hes2 (inPhiC_in_copyRW he))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ has3 hes3 (copyHdr_in_copyRW (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ has4 hes4 (copyHdr_in_copyRW (by omega)))
    (.ret _ _ _ trivial hevr)))))))))))

theorem footRuns_alg1CommitFlip {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e u v cu cv α β lU lV : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hu : u < cfg.n) (hv_lt : v < cfg.n)
    (hcu : cu ≤ cfg.Δ) (hcv : cv ≤ cfg.Δ) (hα : α ≤ cfg.Δ) (hβ : β ≤ cfg.Δ)
    (hlU_le : lU ≤ (copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufCap)
    (hlV_le : lV ≤ (copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufCap)
    (hphi_lt : mem (cb + 7) < (copyBlockCfg cb cfg.n cfg.m cfg.Δ).capPC)
    (hbufU : ∀ i < lU, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufU + i) < cfg.m)
    (hbufV : ∀ i < lV, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufV + i) < cfg.m)
    (hnE : nE + 4 * (lU + lV) ≤ cap) (hnI : nI + 8 * (lU + lV) ≤ 4 * cap) (hnF : nF + 4 * (lU + lV) ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1CommitFlip P.fFlip)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1CommitFlip P.fFlip)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV] mem pos) o st' k := by
  unfold alg1CommitFlip at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set W := copyRW cb vh cfg.n cfg.m cfg.Δ cap
  set R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV] mem pos
  obtain ⟨v12, _, hev12, h2, rfl⟩ := runs_seq_assign hrun
  have hv12 : v12 = ccfg.vInPhi := by have := eval_load_reg_eq hev12; simpa [st0, startState, hc.hdr.1] using this
  subst v12; set st1 := { st0 with regs := Function.update st0.regs 12 ccfg.vInPhi }
  obtain ⟨v13, _, hev13, h3, rfl⟩ := runs_seq_assign h2
  have hv13 : v13 = ccfg.inPhiC := by have := eval_load_reg_const hev13; simpa [st1, st0, startState, hc.hdr.2.1] using this
  subst v13; set st2 := { st1 with regs := Function.update st1.regs 13 ccfg.inPhiC }
  obtain ⟨v14, _, hev14, h4, rfl⟩ := runs_seq_assign h3
  have hv14 : v14 = ccfg.phiArr := by have := eval_load_reg_const hev14; simpa [st2, st1, st0, startState, hc.hdr.2.2.1] using this
  subst v14; set st3 := { st2 with regs := Function.update st2.regs 14 ccfg.phiArr }
  obtain ⟨v15, _, hev15, h5, rfl⟩ := runs_seq_assign h4
  have hv15 : v15 = ccfg.bufU := by have := eval_load_reg_const hev15; simpa [st3, st2, st1, st0, startState, hc.hdr.2.2.2.2.1] using this
  subst v15; set st4 := { st3 with regs := Function.update st3.regs 15 ccfg.bufU }
  obtain ⟨v16, _, hev16, h6, rfl⟩ := runs_seq_assign h5
  have hv16 : v16 = ccfg.bufV := by have := eval_load_reg_const hev16; simpa [st4, st3, st2, st1, st0, startState, hc.hdr.2.2.2.2.2.1] using this
  subst v16; set st5 := { st4 with regs := Function.update st4.regs 16 ccfg.bufV }
  obtain ⟨v17, _, hev17, h7, rfl⟩ := runs_seq_assign h6
  have hv17 : v17 = ccfg.tmp4 := by have := eval_load_reg_const hev17; simpa [st5, st4, st3, st2, st1, st0, startState, hc.hdr.2.2.2.2.2.2.1] using this
  subst v17; set st6 := { st5 with regs := Function.update st5.regs 17 ccfg.tmp4 }
  obtain ⟨lenPhi, _, hev18, h8, rfl⟩ := runs_seq_assign h7
  have hv18 : lenPhi = mem (cb + 7) := by have := eval_load_reg_const hev18; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst lenPhi; set st7 := { st6 with regs := Function.update st6.regs 18 (mem (cb + 7)) }
  obtain ⟨tmp2, _, hev19, h9, rfl⟩ := runs_seq_assign h8
  have hv19 : tmp2 = ccfg.tmp4 + 2 := by have := eval_add_reg_const hev19; simpa [st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst tmp2; set st8 := { st7 with regs := Function.update st7.regs 19 (ccfg.tmp4 + 2) }
  have ht2_in : cb ≤ ccfg.tmp4 + 2 ∧ ccfg.tmp4 + 2 < cb + copyBlockStride cfg.n cfg.m cfg.Δ :=
    ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
  have ht3_in : cb ≤ ccfg.tmp4 + 2 + 1 ∧ ccfg.tmp4 + 2 + 1 < cb + copyBlockStride cfg.n cfg.m cfg.Δ :=
    ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
  have hflipW_disj_base : ∀ a, (viewRW vh cfg.n cfg.m cfg.Δ cap a ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) → h_base a = none :=
    fun a ha => hdisj_base a (by rcases ha with h | rfl | rfl; exact Or.inr h; exact Or.inl ht2_in; exact Or.inl ht3_in)
  -- Call 1: fFlip(bh, vh, bufU, lU, cu, α, tmp2)
  obtain ⟨vs1, _, o1, sc1, _, _, ha1, hp1, hb1, h10, rfl⟩ := runs_seq_call h9
  rw [P.hp_flip] at hp1; cases hp1
  have hvs1 : vs1 = [bh, vh, ccfg.bufU, lU, cu, α, ccfg.tmp4 + 2] := by
    simp [evalArgs, Expr.eval, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha1; exact ha1.symm
  subst vs1
  obtain ⟨hf1, nE1, nI1, nF1, hnE1, hnI1, hnF1, hv1⟩ := footRuns_bipViewFlipBuf (P := P)
    hb hv hcu hα hbufU (by omega) (by omega) (by omega) hflipW_disj_base
    ⟨fun h => hdisj_vc _ h ht2_in, fun h => hdisj_vc _ h ht3_in⟩
    (fun i hi => ⟨fun h => hdisj_vc _ h ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hlU_le ⊢; omega⟩,
      by dsimp only [ccfg, copyBlockCfg] at hlU_le ⊢; omega, by dsimp only [ccfg, copyBlockCfg] at hlU_le ⊢; omega⟩) hb1
  have hb_sc1 : BaseRawOk h_base bh cfg sc1.mem := hb.of_in fun a val hav => by
    have hmp := hf1.mem_preserves a (fun hwa => by rw [hflipW_disj_base a hwa] at hav; cases hav)
    dsimp only [startState, st8, st7, st6, st5, st4, st3, st2, st1, st0] at hmp
    rw [hmp]; exact hb.h_in a val hav
  have hbufV_sc1 : ∀ i < lV, sc1.mem (ccfg.bufV + i) < cfg.m := fun i hi => by
    have hmp := hf1.mem_preserves (ccfg.bufV + i) (fun hwa => by
      rcases hwa with h | h | h
      · exact hdisj_vc _ h ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hlV_le ⊢; omega⟩
      · dsimp only [ccfg, copyBlockCfg] at hlV_le h ⊢; omega
      · dsimp only [ccfg, copyBlockCfg] at hlV_le h ⊢; omega)
    dsimp only [startState, st8, st7, st6, st5, st4, st3, st2, st1, st0] at hmp
    rw [hmp]; exact hbufV i hi
  -- Call 2: fFlip(bh, vh, bufV, lV, cv, β, tmp2)
  obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h11, rfl⟩ := runs_seq_call h10
  rw [P.hp_flip] at hp2; cases hp2
  have hvs2 : vs2 = [bh, vh, ccfg.bufV, lV, cv, β, ccfg.tmp4 + 2] := by
    simp [evalArgs, Expr.eval, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha2; exact ha2.symm
  subst vs2
  obtain ⟨hf2, _⟩ := footRuns_bipViewFlipBuf (P := P)
    hb_sc1 hv1 hcv hβ hbufV_sc1 (by omega) (by omega) (by omega) hflipW_disj_base
    ⟨fun h => hdisj_vc _ h ht2_in, fun h => hdisj_vc _ h ht3_in⟩
    (fun i hi => ⟨fun h => hdisj_vc _ h ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hlV_le ⊢; omega⟩,
      by dsimp only [ccfg, copyBlockCfg] at hlV_le ⊢; omega, by dsimp only [ccfg, copyBlockCfg] at hlV_le ⊢; omega⟩) hb2
  -- 5 stores: phiArr[lenPhi] := e; mem[cb+7] := lenPhi+1; inPhiC[e] := 1; vInPhi[u] := 1; vInPhi[v] := 1
  obtain ⟨x1, _, _, has1, hes1, h12, rfl⟩ := runs_seq_store h11
  have hx1 : x1 = ccfg.phiArr + mem (cb + 7) := by have := eval_add_reg_reg has1; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x1
  obtain ⟨x2, _, _, has2, hes2, h13, rfl⟩ := runs_seq_store h12
  have hx2 : x2 = cb + 7 := by have := eval_add_reg_const has2; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x2
  obtain ⟨x3, _, _, has3, hes3, h14, rfl⟩ := runs_seq_store h13
  have hx3 : x3 = ccfg.inPhiC + e := by have := eval_add_reg_reg has3; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x3
  obtain ⟨x4, _, _, has4, hes4, h15, rfl⟩ := runs_seq_store h14
  have hx4 : x4 = ccfg.vInPhi + u := by have := eval_add_reg_reg has4; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x4
  obtain ⟨x5, _, _, has5, hes5, h16, rfl⟩ := runs_seq_store h15
  have hx5 : x5 = ccfg.vInPhi + v := by have := eval_add_reg_reg has5; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst x5
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h16
  exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (i := 0) (by omega)))) hev12)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev13)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev14)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev15)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st4, st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev16)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st5, st4, st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev17)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st6, st5, st4, st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev18)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev19)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 P.hp_flip
      (hf1.mono (fun a ha => by
          rcases ha with h | (h | rfl | rfl) | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl ht2_in)
          · exact Or.inr (Or.inl ht3_in)
          · exact Or.inr (Or.inl ⟨by dsimp only [ccfg, copyBlockCfg] at h1 ⊢; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hlU_le h2 ⊢; omega⟩))
        (fun a ha => by rcases ha with h | rfl | rfl; exact Or.inr h; exact Or.inl ht2_in; exact Or.inl ht3_in)))
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_flip
      (hf2.mono (fun a ha => by
          rcases ha with h | (h | rfl | rfl) | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl ht2_in)
          · exact Or.inr (Or.inl ht3_in)
          · exact Or.inr (Or.inl ⟨by dsimp only [ccfg, copyBlockCfg] at h1 ⊢; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hlV_le h2 ⊢; omega⟩))
        (fun a ha => by rcases ha with h | rfl | rfl; exact Or.inr h; exact Or.inl ht2_in; exact Or.inl ht3_in)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has1 hes1 (phiArr_in_copyRW hphi_lt))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ has2 hes2 (copyHdr_in_copyRW (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has3 hes3 (inPhiC_in_copyRW he))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has4 hes4 (vInPhi_in_copyRW hu))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has5 hes5 (vInPhi_in_copyRW hv_lt))
    (.ret _ _ _ trivial hevr)))))))))))))))

theorem footRuns_alg1WhileCheckHit {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e u v cu cv α β lU lV endU endV : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hu : u < cfg.n) (hv_lt : v < cfg.n) (hendU : endU < cfg.n) (hendV : endV < cfg.n)
    (hcu : cu ≤ cfg.Δ) (hcv : cv ≤ cfg.Δ) (hα : α ≤ cfg.Δ) (hβ : β ≤ cfg.Δ)
    (hlU_le : lU ≤ (copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufCap)
    (hlV_le : lV ≤ (copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufCap)
    (hphi_lt : mem (cb + 7) < (copyBlockCfg cb cfg.n cfg.m cfg.Δ).capPC)
    (hbufU : ∀ i < lU, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufU + i) < cfg.m)
    (hbufV : ∀ i < lV, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufV + i) < cfg.m)
    (hnE : nE + 4 * (lU + lV) ≤ cap) (hnI : nI + 8 * (lU + lV) ≤ 4 * cap) (hnF : nF + 4 * (lU + lV) ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1WhileCheckHit P.fCommitFlip)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1WhileCheckHit P.fCommitFlip)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV] mem pos) o st' k := by
  unfold alg1WhileCheckHit at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set st0 := startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV] mem pos
  obtain ⟨v14, _, hev14, h2, rfl⟩ := runs_seq_assign hrun
  have hv14 : v14 = ccfg.vInPhi := by have := eval_load_reg_eq hev14; simpa [st0, startState, hc.hdr.1] using this
  subst v14; set st1 := { st0 with regs := Function.update st0.regs 14 ccfg.vInPhi }
  obtain ⟨v15, _, hev15, h3, rfl⟩ := runs_seq_assign h2
  set st2 := { st1 with regs := Function.update st1.regs 15 v15 }
  obtain ⟨v16, _, hev16, h4, rfl⟩ := runs_seq_assign h3
  set st3 := { st2 with regs := Function.update st2.regs 16 v16 }
  obtain ⟨vc1, _, hevc1, hbr1, rfl⟩ := runs_cond_iff.mp h4
  have hr14 := readsIn_load_reg (w := w) (st := st0) (r := 2) (R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap)
    (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (i := 0) (by omega)))
  have hr15 := readsIn_load_reg_reg (w := w) (st := st1) (r1 := 14) (r2 := 12) (R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap)
    (Or.inr (by simpa [st1, st0, startState] using vInPhi_in_copyRW hendU))
  have hr16 := readsIn_load_reg_reg (w := w) (st := st2) (r1 := 14) (r2 := 13) (R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap)
    (Or.inr (by simpa [st2, st1, st0, startState] using vInPhi_in_copyRW hendV))
  by_cases hvc1 : vc1 = 0
  · simp [hvc1] at hbr1
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hbr1
    exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr14 hev14)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr15 hev15)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr16 hev16)
      (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc1 ▸ hevc1) (.ret _ _ _ trivial hevr))))
  · simp [hvc1] at hbr1
    obtain ⟨vc2, _, hevc2, hbr2, rfl⟩ := runs_cond_iff.mp hbr1
    by_cases hvc2 : vc2 = 0
    · simp [hvc2] at hbr2
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hbr2
      exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr14 hev14)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr15 hev15)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr16 hev16)
        (.cond_true _ _ _ _ _ vc1 _ _ ⟨trivial, trivial⟩ hevc1 hvc1
        (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc2 ▸ hevc2) (.ret _ _ _ trivial hevr)))))
    · simp [hvc2] at hbr2
      obtain ⟨vs, _, oc, scc, _, _, hac, hpc, hbc, hret, rfl⟩ := runs_seq_call hbr2
      rw [P.hp_commitFlip] at hpc; cases hpc
      have hvs : vs = [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV] := by
        simp [evalArgs, Expr.eval, st3, st2, st1, st0, startState] at hac; exact hac.symm
      subst vs
      have hfc := footRuns_alg1CommitFlip (P := P) hb hv hc he hu hv_lt hcu hcv hα hβ
        hlU_le hlV_le hphi_lt hbufU hbufV hnE hnI hnF hdisj_base hdisj_vc hbc
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
      exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr14 hev14)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr15 hev15)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr16 hev16)
        (.cond_true _ _ _ _ _ vc1 _ _ ⟨trivial, trivial⟩ hevc1 hvc1
        (.cond_true _ _ _ _ _ vc2 _ _ ⟨trivial, trivial⟩ hevc2 hvc2
        (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) hac P.hp_commitFlip hfc)
        (.ret _ _ _ trivial hevr))))))

theorem footRuns_alg1WhileFinishPaths {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e u v cu cv α β lU lV endU endV rem3 : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hu : u < cfg.n) (hv_lt : v < cfg.n) (hendU : endU < cfg.n) (hendV : endV < cfg.n)
    (hcu : cu ≤ cfg.Δ) (hcv : cv ≤ cfg.Δ) (hα : α ≤ cfg.Δ) (hβ : β ≤ cfg.Δ)
    (hlU_le : lU ≤ (copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufCap)
    (hlV_le : lV ≤ (copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufCap)
    (hrem3_le : rem3 ≤ mem (cb + 9))
    (hphi_lt : mem (cb + 7) < (copyBlockCfg cb cfg.n cfg.m cfg.Δ).capPC)
    (hbufU : ∀ i < lU, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufU + i) < cfg.m)
    (hbufV : ∀ i < lV, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufV + i) < cfg.m)
    (hnE : nE + 4 * (lU + lV) ≤ cap) (hnI : nI + 8 * (lU + lV) ≤ 4 * cap) (hnF : nF + 4 * (lU + lV) ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1WhileFinishPaths P.fCheckHit P.fZeroBoth)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV, rem3] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1WhileFinishPaths P.fCheckHit P.fZeroBoth)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV, rem3] mem pos) o st' k := by
  unfold alg1WhileFinishPaths at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set st0 := startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV, rem3] mem pos
  obtain ⟨v15, _, hev15, h2, rfl⟩ := runs_seq_assign hrun
  have hv15 : v15 = ccfg.bufU := by have := eval_load_reg_const hev15; simpa [st0, startState, hc.hdr.2.2.2.2.1] using this
  subst v15; set st1 := { st0 with regs := Function.update st0.regs 15 ccfg.bufU }
  obtain ⟨v16, _, hev16, h3, rfl⟩ := runs_seq_assign h2
  have hv16 : v16 = ccfg.bufV := by have := eval_load_reg_const hev16; simpa [st1, st0, startState, hc.hdr.2.2.2.2.2.1] using this
  subst v16; set st2 := { st1 with regs := Function.update st1.regs 16 ccfg.bufV }
  obtain ⟨xr, vr1, _, har, her, h4, rfl⟩ := runs_seq_store h3
  have hxr : xr = cb + 9 := by have := eval_add_reg_const har; simpa [st2, st1, st0, startState] using this
  subst xr
  have hvr1 : vr1 = rem3 := by simp [Expr.eval, st2, st1, st0, startState] at her; exact her.symm
  subst vr1
  set st3 := { st2 with mem := Function.update mem (cb + 9) rem3 }
  have hb3 : BaseRawOk h_base bh cfg st3.mem := hb.of_in fun a val hav => by
    have hne : a ≠ cb + 9 := fun h => by
      have := hdisj_base a (h ▸ copyHdr_in_copyRW (by omega)); rw [this] at hav; cases hav
    simp [st3, Function.update_of_ne hne]; exact hb.h_in a val hav
  have hv3 : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF st3.mem :=
    hv.of_agree fun a hlo hhi => by
      have hne : a ≠ cb + 9 := fun h => hdisj_vc a ⟨hlo, hhi⟩ (h ▸ ⟨by omega, by dsimp only [copyBlockStride]; omega⟩)
      simp [st3, Function.update_of_ne hne]
  have hc3 : CopyRawOk cb cfg.n cfg.m cfg.Δ st3.mem :=
    hc.of_rem_le (fun i hi => by simp [st3, Function.update_of_ne (by omega : cb + i ≠ cb + 9)]) (by simp [st3, hrem3_le])
  obtain ⟨vs1, _, o1, sc1, _, _, ha1, hp1, hb1, h5, rfl⟩ := runs_seq_call h4
  rw [P.hp_checkHit] at hp1; cases hp1
  have hvs1 : vs1 = [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, endV] := by
    simp [evalArgs, Expr.eval, st2, st1, st0, startState] at ha1; exact ha1.symm
  subst vs1
  have hst3m : st3.mem = Function.update mem (cb + 9) rem3 := rfl
  have hf1 := footRuns_alg1WhileCheckHit (P := P) hb3 hv3 hc3 he hu hv_lt hendU hendV hcu hcv hα hβ
    hlU_le hlV_le
    (by rw [hst3m, Function.update_of_ne (by omega)]; exact hphi_lt)
    (fun i hi => by rw [hst3m, Function.update_of_ne (by dsimp only [copyBlockCfg]; omega)]; exact hbufU i hi)
    (fun i hi => by rw [hst3m, Function.update_of_ne (by dsimp only [copyBlockCfg]; omega)]; exact hbufV i hi)
    hnE hnI hnF hdisj_base hdisj_vc hb1
  obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h6, rfl⟩ := runs_seq_call h5
  rw [P.hp_zeroBoth] at hp2; cases hp2
  have hvs2 : vs2 = [ccfg.bufU, lU, ccfg.bufV, lV] := by
    simp [evalArgs, Expr.eval, st2, st1, st0, startState] at ha2; exact ha2.symm
  subst vs2
  have hf2 := footRuns_alg1ZeroBothBufs (R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap)
    (W := copyRW cb vh cfg.n cfg.m cfg.Δ cap) P.hp_zero
    (fun i hi => bufU_in_copyRW (by dsimp only [ccfg] at hlU_le ⊢; omega))
    (fun i hi => bufV_in_copyRW (by dsimp only [ccfg] at hlV_le ⊢; omega)) hb2
  obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h6
  exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (by omega)))) hev15)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev16)
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial har her (copyHdr_in_copyRW (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 P.hp_checkHit hf1)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_zeroBoth hf2)
    (.ret _ _ _ trivial hevr)))))

theorem footRuns_alg1WhileCasePathV {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e u v cu cv α β lU endU : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hu : u < cfg.n) (hv_lt : v < cfg.n) (hendU : endU < cfg.n)
    (hΔ : 1 ≤ cfg.Δ) (hcu : cu ≤ cfg.Δ) (hcv : cv ≤ cfg.Δ) (hα : α ≤ cfg.Δ) (hβ : β ≤ cfg.Δ)
    (hrem_pos : 1 ≤ mem (cb + 9)) (hlU_le : lU ≤ mem (cb + 9) - 1)
    (hbufU : ∀ i < lU, mem ((copyBlockCfg cb cfg.n cfg.m cfg.Δ).bufU + i) < cfg.m)
    (hnE : nE + 4 * mem (cb + 9) ≤ cap) (hnI : nI + 8 * mem (cb + 9) ≤ 4 * cap) (hnF : nF + 4 * mem (cb + 9) ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1WhileCasePathV P.fTraverse P.fFinish P.fZeroBoth)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, endU] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1WhileCasePathV P.fTraverse P.fFinish P.fZeroBoth)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, endU] mem pos) o st' k := by
  unfold alg1WhileCasePathV at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set W := copyRW cb vh cfg.n cfg.m cfg.Δ cap
  set R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, cb, e, u, v, cu, cv, α, β, lU, endU] mem pos
  obtain ⟨v12, _, hev12, h2, rfl⟩ := runs_seq_assign hrun
  have hv12 : v12 = ccfg.bufU := by have := eval_load_reg_const hev12; simpa [st0, startState, hc.hdr.2.2.2.2.1] using this
  subst v12; set st1 := { st0 with regs := Function.update st0.regs 12 ccfg.bufU }
  obtain ⟨v13, _, hev13, h3, rfl⟩ := runs_seq_assign h2
  have hv13 : v13 = ccfg.bufV := by have := eval_load_reg_const hev13; simpa [st1, st0, startState, hc.hdr.2.2.2.2.2.1] using this
  subst v13; set st2 := { st1 with regs := Function.update st1.regs 13 ccfg.bufV }
  obtain ⟨v14, _, hev14, h4, rfl⟩ := runs_seq_assign h3
  have hv14 : v14 = ccfg.tmp4 := by have := eval_load_reg_const hev14; simpa [st2, st1, st0, startState, hc.hdr.2.2.2.2.2.2.1] using this
  subst v14; set st3 := { st2 with regs := Function.update st2.regs 14 ccfg.tmp4 }
  obtain ⟨remCap, _, hev15, h5, rfl⟩ := runs_seq_assign h4
  have hv15 : remCap = mem (cb + 9) := by have := eval_load_reg_const hev15; simpa [st3, st2, st1, st0, startState] using this
  subst remCap; set st4 := { st3 with regs := Function.update st3.regs 15 (mem (cb + 9)) }
  obtain ⟨rem2, _, hev16, h6, rfl⟩ := runs_seq_assign h5
  have hv16 : rem2 = mem (cb + 9) - 1 - lU := by
    obtain ⟨a, b, ha, hb', hv⟩ := eval_bin_eq hev16
    have ha' := eval_sub_reg_const ha
    simp [Expr.eval, st4, st3, st2, st1, st0, startState] at ha' hb'
    rw [hv, ha', ← hb']; rfl
  subst rem2; set st5 := { st4 with regs := Function.update st4.regs 16 (mem (cb + 9) - 1 - lU) }
  obtain ⟨tmp2, _, hev17, h7, rfl⟩ := runs_seq_assign h6
  have hv17 : tmp2 = ccfg.tmp4 + 2 := by have := eval_add_reg_const hev17; simpa [st5, st4, st3, st2, st1, st0, startState] using this
  subst tmp2; set st6 := { st5 with regs := Function.update st5.regs 17 (ccfg.tmp4 + 2) }
  obtain ⟨vs1, _, o1, sc1, _, _, ha1, hp1, hb1, h8, rfl⟩ := runs_seq_call h7
  rw [P.hp_traverse] at hp1; cases hp1
  have hvs1 : vs1 = [bh, vh, v, cv, β, mem (cb + 9) - 1 - lU, ccfg.bufV, ccfg.tmp4, ccfg.tmp4 + 2] := by
    simp [evalArgs, Expr.eval, st6, st5, st4, st3, st2, st1, st0, startState] at ha1; exact ha1.symm
  subst vs1
  have hrem_bc : mem (cb + 9) ≤ ccfg.bufCap := hc.hdr.2.2.2.2.2.2.2.2
  have hW_tr_in : ∀ a, ((ccfg.bufV ≤ a ∧ a < ccfg.bufV + (mem (cb + 9) - 1 - lU)) ∨
      a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) →
      cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ := fun a ha => by
    rcases ha with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only [ccfg, copyBlockCfg] at h1 ⊢; omega,
        by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hrem_bc h2 ⊢; omega⟩
    all_goals exact ⟨by dsimp only [ccfg, copyBlockCfg]; omega,
      by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
  obtain ⟨hf_tr, hlV_le, hendV_lt, hbufV_lt⟩ := footRuns_bipViewTraversePath (P := P)
    hb hv hv_lt hΔ hcv hβ
    (fun a ha => hdisj_base a (Or.inl (hW_tr_in a ha)))
    (fun a ha => fun hvw => hdisj_vc a hvw (hW_tr_in a ha))
    (fun i hi => by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega) hb1
  set lV := o1.value
  set st7 := { sc1 with regs := Function.update st6.regs 18 lV }
  obtain ⟨endV, _, hev19, h9, rfl⟩ := runs_seq_assign h8
  have hv19 : endV = sc1.mem ccfg.tmp4 := by have := eval_load_reg_eq hev19; simpa [st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst endV; set st8 := { st7 with regs := Function.update st7.regs 19 (sc1.mem ccfg.tmp4) }
  obtain ⟨truncV, _, hev20, h10, rfl⟩ := runs_seq_assign h9
  set st9 := { st8 with regs := Function.update st8.regs 20 truncV }
  obtain ⟨xz1, vz1, _, haz1, hez1, h11, rfl⟩ := runs_seq_store h10
  have hxz1 : xz1 = ccfg.tmp4 := by simp [Expr.eval, st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at haz1; exact haz1.symm
  subst xz1
  obtain ⟨xz2, vz2, _, haz2, hez2, h12, rfl⟩ := runs_seq_store h11
  have hxz2 : xz2 = ccfg.tmp4 + 1 := by have := eval_add_reg_const haz2; simpa [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst xz2
  set mem_z := Function.update (Function.update sc1.mem ccfg.tmp4 vz1) (ccfg.tmp4 + 1) vz2
  obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h12
  refine .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (by omega)))) hev12)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev13)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev14)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st3, st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev15)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨⟨trivial, trivial⟩, trivial⟩ hev16)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev17)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 P.hp_traverse
      (hf_tr.mono (fun a ha => by rcases ha with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl (hW_tr_in a h)))
        (fun a ha => Or.inl (hW_tr_in a ha))))
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg (Or.inr (by simpa [st7, st6, st5, st4, st3, st2, st1, st0, startState] using tmp4_in_copyRW (i := 0) (by omega)))) hev19)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using tmp4_in_copyRW (i := 1) (by omega)))) hev20)
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ trivial trivial haz1 hez1 (tmp4_in_copyRW (i := 0) (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial haz2 hez2 (tmp4_in_copyRW (i := 1) (by omega)))
    ?_))))))))))
  by_cases hvc : vc = 0
  · simp [hvc] at hbr
    obtain ⟨rem3, _, hev21, h13, rfl⟩ := runs_seq_assign hbr
    have hv21 : rem3 = (mem (cb + 9) - 1 - lU) - lV := by
      obtain ⟨a, b, ha, hb', hv⟩ := eval_bin_eq hev21
      simp [Expr.eval, st9, st8, st7, st6, st5] at ha hb'
      rw [hv, ← ha, ← hb']; rfl
    subst rem3
    obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h14, rfl⟩ := runs_seq_call h13
    rw [P.hp_finish] at hp2; cases hp2
    have hvs2 : vs2 = [bh, vh, cb, e, u, v, cu, cv, α, β, lU, lV, endU, sc1.mem ccfg.tmp4,
        (mem (cb + 9) - 1 - lU) - lV] := by
      simp [evalArgs, Expr.eval, st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha2; exact ha2.symm
    subst vs2
    have hmem_ag : ∀ a, a < ccfg.bufV ∨ ccfg.tmp4 + 4 ≤ a → mem_z a = mem a := fun a ha => by
      have hnotW : ¬((ccfg.bufV ≤ a ∧ a < ccfg.bufV + (mem (cb + 9) - 1 - lU)) ∨
          a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) := by
        dsimp only [ccfg, copyBlockCfg] at ha hrem_bc ⊢; omega
      have hmp := hf_tr.mem_preserves a hnotW
      dsimp only [startState, st6, st5, st4, st3, st2, st1, st0] at hmp
      have hne1 : a ≠ ccfg.tmp4 := fun h => hnotW (Or.inr (Or.inl h))
      have hne2 : a ≠ ccfg.tmp4 + 1 := fun h => hnotW (Or.inr (Or.inr (Or.inl h)))
      simp only [mem_z, Function.update_of_ne hne2, Function.update_of_ne hne1, hmp]
    have hb_f : BaseRawOk h_base bh cfg mem_z := hb.of_in fun a val hav => by
      have hnot : ¬((ccfg.bufV ≤ a ∧ a < ccfg.bufV + (mem (cb + 9) - 1 - lU)) ∨
          a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) :=
        fun hwa => by rw [hdisj_base a (Or.inl (hW_tr_in a hwa))] at hav; cases hav
      have hne1 : a ≠ ccfg.tmp4 := fun h => hnot (Or.inr (Or.inl h))
      have hne2 : a ≠ ccfg.tmp4 + 1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hmp := hf_tr.mem_preserves a hnot
      dsimp only [startState, st6, st5, st4, st3, st2, st1, st0] at hmp
      simp only [mem_z, Function.update_of_ne hne2, Function.update_of_ne hne1, hmp]; exact hb.h_in a val hav
    have hv_f : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem_z := hv.of_agree fun a hlo hhi => by
      have hnot : ¬((ccfg.bufV ≤ a ∧ a < ccfg.bufV + (mem (cb + 9) - 1 - lU)) ∨
          a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) :=
        fun hwa => hdisj_vc a ⟨hlo, hhi⟩ (hW_tr_in a hwa)
      have hne1 : a ≠ ccfg.tmp4 := fun h => hnot (Or.inr (Or.inl h))
      have hne2 : a ≠ ccfg.tmp4 + 1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hmp := hf_tr.mem_preserves a hnot
      dsimp only [startState, st6, st5, st4, st3, st2, st1, st0] at hmp
      simp only [mem_z, Function.update_of_ne hne2, Function.update_of_ne hne1, hmp]
    have hc_f : CopyRawOk cb cfg.n cfg.m cfg.Δ mem_z := hc.of_agree_hdr fun i hi =>
      hmem_ag (cb + i) (Or.inl (by dsimp only [ccfg, copyBlockCfg]; omega))
    have hphi_lt : mem_z (cb + 7) < ccfg.capPC := by
      rw [hmem_ag (cb + 7) (Or.inl (by dsimp only [ccfg, copyBlockCfg]; omega))]
      have hsum : mem (cb + 7) + mem (cb + 8) + mem (cb + 9) ≤ ccfg.capPC := hc.hdr.2.2.2.2.2.2.2.1; omega
    have hrem_eq : mem_z (cb + 9) = mem (cb + 9) :=
      hmem_ag (cb + 9) (Or.inl (by dsimp only [ccfg, copyBlockCfg]; omega))
    have hf_fin := footRuns_alg1WhileFinishPaths (P := P) hb_f hv_f hc_f he hu hv_lt hendU hendV_lt
      hcu hcv hα hβ (by dsimp only [ccfg] at hrem_bc; omega) (by dsimp only [ccfg] at hrem_bc; omega)
      (by rw [hrem_eq]; omega) hphi_lt
      (fun i hi => by rw [hmem_ag (ccfg.bufU + i) (Or.inl (by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega))]; exact hbufU i hi)
      (fun i hi => by
        dsimp only [mem_z, ccfg]
        rw [Function.update_of_ne (by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega),
            Function.update_of_ne (by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega)]
        exact hbufV_lt i hi)
      (by omega) (by omega) (by omega) hdisj_base hdisj_vc hb2
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h14
    exact .cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev21)
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_finish hf_fin)
      (.ret _ _ _ trivial hevr)))
  · simp [hvc] at hbr
    obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h13, rfl⟩ := runs_seq_call hbr
    rw [P.hp_zeroBoth] at hp2; cases hp2
    have hvs2 : vs2 = [ccfg.bufU, lU, ccfg.bufV, lV] := by
      simp [evalArgs, Expr.eval, st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha2; exact ha2.symm
    subst vs2
    have hf2 := footRuns_alg1ZeroBothBufs (R := R) (W := W) P.hp_zero
      (fun i hi => bufU_in_copyRW (by dsimp only [ccfg] at hrem_bc; omega))
      (fun i hi => bufV_in_copyRW (by dsimp only [ccfg] at hrem_bc; omega)) hb2
    obtain ⟨xs1, _, _, has1, hes1, h14, rfl⟩ := runs_seq_store h13
    have hxs1 : xs1 = cb + 9 := by have := eval_add_reg_const has1; simpa [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
    subst xs1
    obtain ⟨xs2, _, _, has2, hes2, h15, rfl⟩ := runs_seq_store h14
    have hxs2 : xs2 = cb + 10 := by have := eval_add_reg_const has2; simpa [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
    subst xs2
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h15
    exact .cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_zeroBoth hf2)
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has1 hes1 (copyHdr_in_copyRW (by omega)))
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has2 hes2 (copyHdr_in_copyRW (by omega)))
      (.ret _ _ _ trivial hevr))))

theorem footRuns_alg1WhileCasePaths {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e u v cu cv α β : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hu : u < cfg.n) (hv_lt : v < cfg.n)
    (hΔ : 1 ≤ cfg.Δ) (hcu : cu ≤ cfg.Δ) (hcv : cv ≤ cfg.Δ) (hα : α ≤ cfg.Δ) (hβ : β ≤ cfg.Δ)
    (hrem_pos : 1 ≤ mem (cb + 9))
    (hnE : nE + 4 * mem (cb + 9) ≤ cap) (hnI : nI + 8 * mem (cb + 9) ≤ 4 * cap) (hnF : nF + 4 * mem (cb + 9) ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1WhileCasePaths P.fTraverse P.fPathV P.fZero)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1WhileCasePaths P.fTraverse P.fPathV P.fZero)
      (startState [bh, vh, cb, e, u, v, cu, cv, α, β] mem pos) o st' k := by
  unfold alg1WhileCasePaths at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set W := copyRW cb vh cfg.n cfg.m cfg.Δ cap
  set R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, cb, e, u, v, cu, cv, α, β] mem pos
  obtain ⟨v10, _, hev10, h2, rfl⟩ := runs_seq_assign hrun
  have hv10 : v10 = ccfg.bufU := by have := eval_load_reg_const hev10; simpa [st0, startState, hc.hdr.2.2.2.2.1] using this
  subst v10; set st1 := { st0 with regs := Function.update st0.regs 10 ccfg.bufU }
  obtain ⟨v11, _, hev11, h3, rfl⟩ := runs_seq_assign h2
  have hv11 : v11 = ccfg.tmp4 := by have := eval_load_reg_const hev11; simpa [st1, st0, startState, hc.hdr.2.2.2.2.2.2.1] using this
  subst v11; set st2 := { st1 with regs := Function.update st1.regs 11 ccfg.tmp4 }
  obtain ⟨remCap, _, hev12, h4, rfl⟩ := runs_seq_assign h3
  have hv12 : remCap = mem (cb + 9) := by have := eval_load_reg_const hev12; simpa [st2, st1, st0, startState] using this
  subst remCap; set st3 := { st2 with regs := Function.update st2.regs 12 (mem (cb + 9)) }
  obtain ⟨rem1, _, hev13, h5, rfl⟩ := runs_seq_assign h4
  have hv13 : rem1 = mem (cb + 9) - 1 := by have := eval_sub_reg_const hev13; simpa [st3, st2, st1, st0, startState] using this
  subst rem1; set st4 := { st3 with regs := Function.update st3.regs 13 (mem (cb + 9) - 1) }
  obtain ⟨tmp2, _, hev14, h6, rfl⟩ := runs_seq_assign h5
  have hv14 : tmp2 = ccfg.tmp4 + 2 := by have := eval_add_reg_const hev14; simpa [st4, st3, st2, st1, st0, startState] using this
  subst tmp2; set st5 := { st4 with regs := Function.update st4.regs 14 (ccfg.tmp4 + 2) }
  obtain ⟨vs1, _, o1, sc1, _, _, ha1, hp1, hb1, h7, rfl⟩ := runs_seq_call h6
  rw [P.hp_traverse] at hp1; cases hp1
  have hvs1 : vs1 = [bh, vh, u, cu, α, mem (cb + 9) - 1, ccfg.bufU, ccfg.tmp4, ccfg.tmp4 + 2] := by
    simp [evalArgs, Expr.eval, st5, st4, st3, st2, st1, st0, startState] at ha1; exact ha1.symm
  subst vs1
  have hrem_bc : mem (cb + 9) ≤ ccfg.bufCap := hc.hdr.2.2.2.2.2.2.2.2
  have hW_tr_in : ∀ a, ((ccfg.bufU ≤ a ∧ a < ccfg.bufU + (mem (cb + 9) - 1)) ∨
      a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) →
      cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ := fun a ha => by
    rcases ha with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only [ccfg, copyBlockCfg] at h1 ⊢; omega,
        by dsimp only [ccfg, copyBlockCfg, copyBlockStride] at hrem_bc h2 ⊢; omega⟩
    all_goals exact ⟨by dsimp only [ccfg, copyBlockCfg]; omega,
      by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
  obtain ⟨hf_tr, hlU_le, hendU_lt, hbufU_lt⟩ := footRuns_bipViewTraversePath (P := P)
    hb hv hu hΔ hcu hα
    (fun a ha => hdisj_base a (Or.inl (hW_tr_in a ha)))
    (fun a ha => fun hvw => hdisj_vc a hvw (hW_tr_in a ha))
    (fun i hi => by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega) hb1
  set lU := o1.value
  set st6 := { sc1 with regs := Function.update st5.regs 15 lU }
  obtain ⟨endU, _, hev16, h8, rfl⟩ := runs_seq_assign h7
  have hv16 : endU = sc1.mem ccfg.tmp4 := by have := eval_load_reg_eq hev16; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst endU; set st7 := { st6 with regs := Function.update st6.regs 16 (sc1.mem ccfg.tmp4) }
  obtain ⟨truncU, _, hev17, h9, rfl⟩ := runs_seq_assign h8
  set st8 := { st7 with regs := Function.update st7.regs 17 truncU }
  obtain ⟨xz1, vz1, _, haz1, hez1, h10, rfl⟩ := runs_seq_store h9
  have hxz1 : xz1 = ccfg.tmp4 := by simp [Expr.eval, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at haz1; exact haz1.symm
  subst xz1
  obtain ⟨xz2, vz2, _, haz2, hez2, h11, rfl⟩ := runs_seq_store h10
  have hxz2 : xz2 = ccfg.tmp4 + 1 := by have := eval_add_reg_const haz2; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
  subst xz2
  set mem_z := Function.update (Function.update sc1.mem ccfg.tmp4 vz1) (ccfg.tmp4 + 1) vz2
  obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h11
  refine .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (by omega)))) hev10)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev11)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev12)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev13)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev14)
    (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 P.hp_traverse
      (hf_tr.mono (fun a ha => by rcases ha with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl (hW_tr_in a h)))
        (fun a ha => Or.inl (hW_tr_in a ha))))
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg (Or.inr (by simpa [st6, st5, st4, st3, st2, st1, st0, startState] using tmp4_in_copyRW (i := 0) (by omega)))) hev16)
    (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st7, st6, st5, st4, st3, st2, st1, st0, startState] using tmp4_in_copyRW (i := 1) (by omega)))) hev17)
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ trivial trivial haz1 hez1 (tmp4_in_copyRW (i := 0) (by omega)))
    (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial haz2 hez2 (tmp4_in_copyRW (i := 1) (by omega)))
    ?_)))))))))
  by_cases hvc : vc = 0
  · simp [hvc] at hbr
    obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h12, rfl⟩ := runs_seq_call hbr
    rw [P.hp_pathV] at hp2; cases hp2
    have hvs2 : vs2 = [bh, vh, cb, e, u, v, cu, cv, α, β, lU, sc1.mem ccfg.tmp4] := by
      simp [evalArgs, Expr.eval, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha2; exact ha2.symm
    subst vs2
    have hmem_ag : ∀ a, a < ccfg.bufU → mem_z a = mem a := fun a ha => by
      have hnotW : ¬((ccfg.bufU ≤ a ∧ a < ccfg.bufU + (mem (cb + 9) - 1)) ∨
          a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) := by
        dsimp only [ccfg, copyBlockCfg] at ha ⊢; omega
      have hmp := hf_tr.mem_preserves a hnotW
      dsimp only [startState, st5, st4, st3, st2, st1, st0] at hmp
      simp only [mem_z, Function.update_of_ne (fun h => hnotW (Or.inr (Or.inr (Or.inl h)))),
          Function.update_of_ne (fun h => hnotW (Or.inr (Or.inl h))), hmp]
    have hb_f : BaseRawOk h_base bh cfg mem_z := hb.of_in fun a val hav => by
      have hnot : ¬((ccfg.bufU ≤ a ∧ a < ccfg.bufU + (mem (cb + 9) - 1)) ∨
          a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) :=
        fun hwa => by rw [hdisj_base a (Or.inl (hW_tr_in a hwa))] at hav; cases hav
      have hmp := hf_tr.mem_preserves a hnot
      dsimp only [startState, st5, st4, st3, st2, st1, st0] at hmp
      simp only [mem_z, Function.update_of_ne (fun h => hnot (Or.inr (Or.inr (Or.inl h)))),
          Function.update_of_ne (fun h => hnot (Or.inr (Or.inl h))), hmp]
      exact hb.h_in a val hav
    have hv_f : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem_z := hv.of_agree fun a hlo hhi => by
      have hnot : ¬((ccfg.bufU ≤ a ∧ a < ccfg.bufU + (mem (cb + 9) - 1)) ∨
          a = ccfg.tmp4 ∨ a = ccfg.tmp4 + 1 ∨ a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1) :=
        fun hwa => hdisj_vc a ⟨hlo, hhi⟩ (hW_tr_in a hwa)
      have hmp := hf_tr.mem_preserves a hnot
      dsimp only [startState, st5, st4, st3, st2, st1, st0] at hmp
      simp only [mem_z, Function.update_of_ne (fun h => hnot (Or.inr (Or.inr (Or.inl h)))),
          Function.update_of_ne (fun h => hnot (Or.inr (Or.inl h))), hmp]
    have hc_f : CopyRawOk cb cfg.n cfg.m cfg.Δ mem_z := hc.of_agree_hdr fun i hi =>
      hmem_ag (cb + i) (by dsimp only [ccfg, copyBlockCfg]; omega)
    have hrem_eq : mem_z (cb + 9) = mem (cb + 9) :=
      hmem_ag (cb + 9) (by dsimp only [ccfg, copyBlockCfg]; omega)
    have hf2 := footRuns_alg1WhileCasePathV (P := P) hb_f hv_f hc_f he hu hv_lt hendU_lt
      hΔ hcu hcv hα hβ (by rw [hrem_eq]; exact hrem_pos) (by rw [hrem_eq]; exact hlU_le)
      (fun i hi => by
        dsimp only [mem_z, ccfg]
        rw [Function.update_of_ne (by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega),
            Function.update_of_ne (by dsimp only [ccfg, copyBlockCfg] at hrem_bc ⊢; omega)]
        exact hbufU_lt i hi)
      (by rw [hrem_eq]; exact hnE) (by rw [hrem_eq]; exact hnI) (by rw [hrem_eq]; exact hnF)
      hdisj_base hdisj_vc hb2
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h12
    exact .cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc)
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_pathV hf2)
      (.ret _ _ _ trivial hevr))
  · simp [hvc] at hbr
    obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h12, rfl⟩ := runs_seq_call hbr
    rw [P.hp_zero] at hp2; cases hp2
    have hvs2 : vs2 = [ccfg.bufU, lU] := by
      simp [evalArgs, Expr.eval, st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha2; exact ha2.symm
    subst vs2
    have hf2 := footRuns_alg1ZeroPrefix (R := R) (W := W)
      (fun i hi => bufU_in_copyRW (by dsimp only [ccfg] at hrem_bc; omega)) hb2
    obtain ⟨xs1, _, _, has1, hes1, h13, rfl⟩ := runs_seq_store h12
    have hxs1 : xs1 = cb + 9 := by have := eval_add_reg_const has1; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
    subst xs1
    obtain ⟨xs2, _, _, has2, hes2, h14, rfl⟩ := runs_seq_store h13
    have hxs2 : xs2 = cb + 10 := by have := eval_add_reg_const has2; simpa [st8, st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
    subst xs2
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h14
    exact .cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_zero hf2)
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has1 hes1 (copyHdr_in_copyRW (by omega)))
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial has2 hes2 (copyHdr_in_copyRW (by omega)))
      (.ret _ _ _ trivial hevr))))

/-- Top-level read/write locality of `alg1WhileStep`: every run reads ONLY from
`copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap` and writes ONLY to `copyRW cb vh cfg.n cfg.m cfg.Δ cap`. -/
theorem footRuns_alg1WhileStep {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Alg1StepProcs p} {h_base : Heap} {bh vh cb cap nE nI nC nF e α β : ℕ}
    {cfg : BipBaseCfg} {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem)
    (hv : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem)
    (hc : CopyRawOk cb cfg.n cfg.m cfg.Δ mem)
    (he : e < cfg.m) (hΔ : 1 ≤ cfg.Δ) (hα : α ≤ cfg.Δ) (hβ : β ≤ cfg.Δ)
    (hrem_pos : 1 ≤ mem (cb + 9))
    (hnE : nE + 4 * mem (cb + 9) ≤ cap) (hnI : nI + 8 * mem (cb + 9) ≤ 4 * cap)
    (hnC : nC + 2 ≤ 2 * cap) (hnF : nF + 4 * mem (cb + 9) ≤ 2 * cap)
    (hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ cap a → h_base a = none)
    (hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ cap a → ¬(cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ))
    (hrun : Runs w p ω (alg1WhileStep P.fGetEnds P.fMiss P.fDirect P.fPaths)
      (startState [bh, vh, cb, e, α, β] mem pos) o st' k) :
    FootRuns w p ω (copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap) (copyRW cb vh cfg.n cfg.m cfg.Δ cap)
      (alg1WhileStep P.fGetEnds P.fMiss P.fDirect P.fPaths)
      (startState [bh, vh, cb, e, α, β] mem pos) o st' k := by
  unfold alg1WhileStep at hrun ⊢
  set ccfg := copyBlockCfg cb cfg.n cfg.m cfg.Δ
  set W := copyRW cb vh cfg.n cfg.m cfg.Δ cap
  set R := copyRO h_base cb vh cfg.n cfg.m cfg.Δ cap
  set st0 := startState [bh, vh, cb, e, α, β] mem pos
  obtain ⟨v6, _, hev6, h2, rfl⟩ := runs_seq_assign hrun
  have hv6 : v6 = ccfg.inPhiC := by have := eval_load_reg_const hev6; simpa [st0, startState, hc.hdr.2.1] using this
  subst v6; set st1 := { st0 with regs := Function.update st0.regs 6 ccfg.inPhiC }
  obtain ⟨mark, _, hev7, h3, rfl⟩ := runs_seq_assign h2
  set st2 := { st1 with regs := Function.update st1.regs 7 mark }
  obtain ⟨vc1, _, hevc1, hbr1, rfl⟩ := runs_cond_iff.mp h3
  have hr6 := readsIn_load_reg_const (w := w) (st := st0) (r := 2) (k := 1) (R := R)
    (Or.inr (by simpa [st0, startState] using copyHdr_in_copyRW (i := 1) (by omega)))
  have hr7 := readsIn_load_reg_reg (w := w) (st := st1) (r1 := 6) (r2 := 3) (R := R)
    (Or.inr (by simpa [st1, st0, startState] using inPhiC_in_copyRW he))
  by_cases hvc1 : vc1 = 0
  · simp [hvc1] at hbr1
    obtain ⟨v9, _, hev8, h4, rfl⟩ := runs_seq_assign hbr1
    have hv8 : v9 = ccfg.tmp4 := by have := eval_load_reg_const hev8; simpa [st2, st1, st0, startState, hc.hdr.2.2.2.2.2.2.1] using this
    subst v9; set st3 := { st2 with regs := Function.update st2.regs 9 ccfg.tmp4 }
    obtain ⟨v10, _, hev9, h5, rfl⟩ := runs_seq_assign h4
    have hv9 : v10 = ccfg.tmp4 + 2 := by have := eval_add_reg_const hev9; simpa [st3, st2, st1, st0, startState] using this
    subst v10; set st4 := { st3 with regs := Function.update st3.regs 10 (ccfg.tmp4 + 2) }
    obtain ⟨vs1, _, o1, sc1, _, _, ha1, hp1, hb1, h6, rfl⟩ := runs_seq_call h5
    rw [P.hp_getEnds] at hp1; cases hp1
    have hvs1 : vs1 = [bh, e, ccfg.tmp4 + 2] := by
      simp [evalArgs, Expr.eval, st4, st3, st2, st1, st0, startState] at ha1; exact ha1.symm
    subst vs1
    have ht2_in : cb ≤ ccfg.tmp4 + 2 ∧ ccfg.tmp4 + 2 < cb + copyBlockStride cfg.n cfg.m cfg.Δ :=
      ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
    have ht3_in : cb ≤ ccfg.tmp4 + 2 + 1 ∧ ccfg.tmp4 + 2 + 1 < cb + copyBlockStride cfg.n cfg.m cfg.Δ :=
      ⟨by dsimp only [ccfg, copyBlockCfg]; omega, by dsimp only [ccfg, copyBlockCfg, copyBlockStride]; omega⟩
    obtain ⟨hf_ge, hu_lt, hv_lt⟩ := footRuns_bipBaseGetEnds (W := fun a => a = ccfg.tmp4 + 2 ∨ a = ccfg.tmp4 + 2 + 1)
      hb he (Or.inl rfl) (Or.inr rfl)
      (fun a ha => hdisj_base a (by rcases ha with rfl | rfl; exact Or.inl ht2_in; exact Or.inl ht3_in)) hb1
    set st5 := { sc1 with regs := Function.update st4.regs 11 o1.value }
    obtain ⟨vu, _, hevu, h7, rfl⟩ := runs_seq_assign h6
    have hvu : vu = sc1.mem (ccfg.tmp4 + 2) := by have := eval_load_reg_eq hevu; simpa [st5, st4, st3, st2, st1, st0, startState] using this
    subst vu; set st6 := { st5 with regs := Function.update st5.regs 12 (sc1.mem (ccfg.tmp4 + 2)) }
    obtain ⟨vv, _, hevv, h8, rfl⟩ := runs_seq_assign h7
    have hvv : vv = sc1.mem (ccfg.tmp4 + 2 + 1) := by have := eval_load_reg_const hevv; simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
    subst vv; set st7 := { st6 with regs := Function.update st6.regs 13 (sc1.mem (ccfg.tmp4 + 2 + 1)) }
    obtain ⟨xz1, _, _, haz1, hez1, h9, rfl⟩ := runs_seq_store h8
    have hxz1 : xz1 = ccfg.tmp4 + 2 := by simp [Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at haz1; exact haz1.symm
    subst xz1
    obtain ⟨xz2, _, _, haz2, hez2, h10, rfl⟩ := runs_seq_store h9
    have hxz2 : xz2 = ccfg.tmp4 + 2 + 1 := by have := eval_add_reg_const haz2; simpa [st7, st6, st5, st4, st3, st2, st1, st0, startState] using this
    subst xz2
    set mem_z := Function.update (Function.update sc1.mem (ccfg.tmp4 + 2) _) (ccfg.tmp4 + 2 + 1) _
    have hmem_z_ag : ∀ a, a ≠ ccfg.tmp4 + 2 → a ≠ ccfg.tmp4 + 2 + 1 → mem_z a = mem a := fun a h1 h2 => by
      have hmp := hf_ge.mem_preserves a (fun hw => by rcases hw with rfl | rfl; exact h1 rfl; exact h2 rfl)
      dsimp only [startState, st4, st3, st2, st1, st0] at hmp
      simp only [mem_z, Function.update_of_ne h2, Function.update_of_ne h1, hmp]
    have hb_z : BaseRawOk h_base bh cfg mem_z := hb.of_in fun a val hav => by
      have h1 : a ≠ ccfg.tmp4 + 2 := fun h => by rw [hdisj_base a (h ▸ Or.inl ht2_in)] at hav; cases hav
      have h2 : a ≠ ccfg.tmp4 + 2 + 1 := fun h => by rw [hdisj_base a (h ▸ Or.inl ht3_in)] at hav; cases hav
      rw [hmem_z_ag a h1 h2]; exact hb.h_in a val hav
    have hv_z : ViewRawOk vh cfg.n cfg.m cfg.Δ cap nE nI nC nF mem_z := hv.of_agree fun a hlo hhi =>
      hmem_z_ag a (fun h => hdisj_vc a ⟨hlo, hhi⟩ (h ▸ ht2_in)) (fun h => hdisj_vc a ⟨hlo, hhi⟩ (h ▸ ht3_in))
    -- cu := fMiss(bh, vh, u)
    obtain ⟨vs2, _, o2, sc2, _, _, ha2, hp2, hb2, h11, rfl⟩ := runs_seq_call h10
    rw [P.hp_miss] at hp2; cases hp2
    have hvs2 : vs2 = [bh, vh, sc1.mem (ccfg.tmp4 + 2)] := by
      simp [evalArgs, Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha2; exact ha2.symm
    subst vs2
    obtain ⟨hf_mu, nC1, hnC1, hv_mu, hcu_le⟩ := footRuns_bipViewMissingColor
      P.hp_scanFreed P.hp_scanCur P.hp_peekF P.hp_popF P.hp_peekC P.hp_advC P.hp_writeSlot
      P.hp_missLen P.hp_missAt P.hp_viewEOC P.hp_baseEOC
      hb_z hv_z (fun a ha => hdisj_base a (Or.inr ha)) hu_lt (by omega) hb2
    have hb_mu : BaseRawOk h_base bh cfg sc2.mem := hb_z.of_in fun a val hav => by
      have hmp := hf_mu.mem_preserves a (fun hwa => by rw [hdisj_base a (Or.inr hwa)] at hav; cases hav)
      dsimp only [startState] at hmp; rw [hmp]; exact hb_z.h_in a val hav
    -- cv := fMiss(bh, vh, v)
    obtain ⟨vs3, _, o3, sc3, _, _, ha3, hp3, hb3, h12, rfl⟩ := runs_seq_call h11
    rw [P.hp_miss] at hp3; cases hp3
    have hvs3 : vs3 = [bh, vh, sc1.mem (ccfg.tmp4 + 2 + 1)] := by
      simp [evalArgs, Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha3; exact ha3.symm
    subst vs3
    obtain ⟨hf_mv, nC2, hnC2, hv_mv, hcv_le⟩ := footRuns_bipViewMissingColor
      P.hp_scanFreed P.hp_scanCur P.hp_peekF P.hp_popF P.hp_peekC P.hp_advC P.hp_writeSlot
      P.hp_missLen P.hp_missAt P.hp_viewEOC P.hp_baseEOC
      hb_mu hv_mu (fun a ha => hdisj_base a (Or.inr ha)) hv_lt (by omega) hb3
    have hb_mv : BaseRawOk h_base bh cfg sc3.mem := hb_mu.of_in fun a val hav => by
      have hmp := hf_mv.mem_preserves a (fun hwa => by rw [hdisj_base a (Or.inr hwa)] at hav; cases hav)
      dsimp only [startState] at hmp; rw [hmp]; exact hb_mu.h_in a val hav
    have hhdr_mv : ∀ i < 10, sc3.mem (cb + i) = mem (cb + i) := fun i hi => by
      have hnotV : ¬viewRW vh cfg.n cfg.m cfg.Δ cap (cb + i) :=
        fun h => hdisj_vc _ h ⟨by omega, by dsimp only [copyBlockStride]; omega⟩
      have hmp2 := hf_mv.mem_preserves (cb + i) hnotV
      have hmp1 := hf_mu.mem_preserves (cb + i) hnotV
      dsimp only [startState] at hmp1 hmp2
      rw [hmp2, hmp1]
      exact hmem_z_ag (cb + i) (by dsimp only [ccfg, copyBlockCfg]; omega) (by dsimp only [ccfg, copyBlockCfg]; omega)
    have hc_mv : CopyRawOk cb cfg.n cfg.m cfg.Δ sc3.mem := hc.of_agree_hdr hhdr_mv
    have hrem_mv : sc3.mem (cb + 9) = mem (cb + 9) := hhdr_mv 9 (by omega)
    -- Dispatch: cu == cv / cu == β / cv == α / else
    obtain ⟨vc2, _, hevc2, hbr2, rfl⟩ := runs_cond_iff.mp h12
    refine .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr6 hev6)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr7 hev7)
      (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc1 ▸ hevc1)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev8)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ ⟨trivial, trivial⟩ hev9)
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha1 P.hp_getEnds
        (hf_ge.mono (fun _ ha => Or.inl ha) (fun a ha => by rcases ha with rfl | rfl; exact Or.inl ht2_in; exact Or.inl ht3_in)))
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg (Or.inr (Or.inl (by simpa [st5, st4, st3, st2, st1, st0, startState] using ht2_in)))) hevu)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (Or.inl (by simpa [st6, st5, st4, st3, st2, st1, st0, startState] using ht3_in)))) hevv)
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ trivial trivial haz1 hez1 (Or.inl ht2_in))
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ trivial haz2 hez2 (Or.inl ht3_in))
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha2 P.hp_miss
        (hf_mu.mono (fun _ ha => ha.imp id Or.inr) (fun _ ha => Or.inr ha)))
      (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha3 P.hp_miss
        (hf_mv.mono (fun _ ha => ha.imp id Or.inr) (fun _ ha => Or.inr ha)))
      ?_)))))))))))
    by_cases hvc2 : vc2 = 0
    · simp [hvc2] at hbr2
      obtain ⟨vc3, _, hevc3, hbr3, rfl⟩ := runs_cond_iff.mp hbr2
      by_cases hvc3 : vc3 = 0
      · simp [hvc3] at hbr3
        obtain ⟨vc4, _, hevc4, hbr4, rfl⟩ := runs_cond_iff.mp hbr3
        by_cases hvc4 : vc4 = 0
        · simp [hvc4] at hbr4
          obtain ⟨vs4, _, o4, sc4, _, _, ha4, hp4, hb4, hret, rfl⟩ := runs_seq_call hbr4
          rw [P.hp_paths] at hp4; cases hp4
          have hvs4 : vs4 = [bh, vh, cb, e, sc1.mem (ccfg.tmp4 + 2), sc1.mem (ccfg.tmp4 + 2 + 1),
              o2.value, o3.value, α, β] := by
            simp [evalArgs, Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha4; exact ha4.symm
          subst vs4
          have hfp := footRuns_alg1WhileCasePaths (P := P) hb_mv hv_mv hc_mv he hu_lt hv_lt
            hΔ hcu_le hcv_le hα hβ (hrem_mv ▸ hrem_pos) (hrem_mv ▸ hnE) (hrem_mv ▸ hnI) (hrem_mv ▸ hnF)
            hdisj_base hdisj_vc hb4
          obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
          exact .cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc2 ▸ hevc2)
            (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc3 ▸ hevc3)
            (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc4 ▸ hevc4)
            (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha4 P.hp_paths hfp)
            (.ret _ _ _ trivial hevr))))
        · simp [hvc4] at hbr4
          obtain ⟨vs4, _, o4, sc4, _, _, ha4, hp4, hb4, hret, rfl⟩ := runs_seq_call hbr4
          rw [P.hp_paths] at hp4; cases hp4
          have hvs4 : vs4 = [bh, vh, cb, e, sc1.mem (ccfg.tmp4 + 2 + 1), sc1.mem (ccfg.tmp4 + 2),
              o3.value, o2.value, α, β] := by
            simp [evalArgs, Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha4; exact ha4.symm
          subst vs4
          have hfp := footRuns_alg1WhileCasePaths (P := P) hb_mv hv_mv hc_mv he hv_lt hu_lt
            hΔ hcv_le hcu_le hα hβ (hrem_mv ▸ hrem_pos) (hrem_mv ▸ hnE) (hrem_mv ▸ hnI) (hrem_mv ▸ hnF)
            hdisj_base hdisj_vc hb4
          obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
          exact .cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc2 ▸ hevc2)
            (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc3 ▸ hevc3)
            (.cond_true _ _ _ _ _ vc4 _ _ ⟨trivial, trivial⟩ hevc4 hvc4
            (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha4 P.hp_paths hfp)
            (.ret _ _ _ trivial hevr))))
      · simp [hvc3] at hbr3
        obtain ⟨vs4, _, o4, sc4, _, _, ha4, hp4, hb4, hret, rfl⟩ := runs_seq_call hbr3
        rw [P.hp_paths] at hp4; cases hp4
        have hvs4 : vs4 = [bh, vh, cb, e, sc1.mem (ccfg.tmp4 + 2 + 1), sc1.mem (ccfg.tmp4 + 2),
            o3.value, o2.value, α, β] := by
          simp [evalArgs, Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha4; exact ha4.symm
        subst vs4
        have hfp := footRuns_alg1WhileCasePaths (P := P) hb_mv hv_mv hc_mv he hv_lt hu_lt
          hΔ hcv_le hcu_le hα hβ (hrem_mv ▸ hrem_pos) (hrem_mv ▸ hnE) (hrem_mv ▸ hnI) (hrem_mv ▸ hnF)
          hdisj_base hdisj_vc hb4
        obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
        exact .cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc2 ▸ hevc2)
          (.cond_true _ _ _ _ _ vc3 _ _ ⟨trivial, trivial⟩ hevc3 hvc3
          (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha4 P.hp_paths hfp)
          (.ret _ _ _ trivial hevr)))
    · simp [hvc2] at hbr2
      obtain ⟨vs4, _, o4, sc4, _, _, ha4, hp4, hb4, hret, rfl⟩ := runs_seq_call hbr2
      rw [P.hp_direct] at hp4; cases hp4
      have hvs4 : vs4 = [bh, vh, cb, e, o2.value] := by
        simp [evalArgs, Expr.eval, st7, st6, st5, st4, st3, st2, st1, st0, startState] at ha4; exact ha4.symm
      subst vs4
      have hfd := footRuns_alg1WhileCaseDirect (P := P) hb_mv hv_mv hc_mv he hcu_le
        (hrem_mv ▸ hrem_pos) (by omega) (by omega) (by omega) hdisj_base hdisj_vc hb4
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
      exact .cond_true _ _ _ _ _ vc2 _ _ ⟨trivial, trivial⟩ hevc2 hvc2
        (.seq_norm _ _ _ _ _ _ _ _ (.call _ _ _ _ _ _ _ _ _ (by simp [Expr.ReadsIn]) ha4 P.hp_direct hfd)
        (.ret _ _ _ trivial hevr))
  · simp [hvc1] at hbr1
    obtain ⟨v8, _, hev8, h4, rfl⟩ := runs_seq_assign hbr1
    obtain ⟨xr, _, _, har, her, h5, rfl⟩ := runs_seq_store h4
    have hxr : xr = cb + 9 := by have := eval_add_reg_const har; simpa [st2, st1, st0, startState] using this
    subst xr
    obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h5
    exact .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr6 hev6)
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr7 hev7)
      (.cond_true _ _ _ _ _ vc1 _ _ ⟨trivial, trivial⟩ hevc1 hvc1
      (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ (readsIn_load_reg_const (Or.inr (by simpa [st2, st1, st0, startState] using copyHdr_in_copyRW (by omega)))) hev8)
      (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ har her (copyHdr_in_copyRW (by omega)))
      (.ret _ _ _ trivial hevr)))))

end Sec3

end Vizing
