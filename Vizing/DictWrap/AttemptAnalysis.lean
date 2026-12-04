module

public import Vizing.DictWrap.OpBridge
public import Vizing.Dict.Restart
import Mathlib.Tactic

/-!
# Single-attempt analysis for the restarting dictionary wrapper (`rdict`)

Formalizes the operational phase/attempt decomposition of a single restarting dictionary session
`RDictSession` and its single-attempt cost and failure-probability bound (`rdict_one_attempt`),
consuming `DictProp56Hyp` (Proposition 5.6, [DietzfelbingerH90]) as a hypothesis.

## Main definitions and results

* `RDictSession`, `RDictSession.encodeOps`, `RDictSession.Valid`, `RDictSession.phases`:
  a single dictionary session (`rdictInit`, operations `ops : List DictOp`, optional `rdictClear`).
* `SessMode`, `SessState`, `SessInv`, `remPhases`: session state machine (`initWait`,
  `rebuildWait idx cnt`, `done`) with pure memory/mode states so every transition is uniquely
  determined by `RunsO.det`.
* `FastPhaseRun`, `PhaseTailRun`, `AttemptRun`: deterministic, prefix-determined, shift-invariant
  operational relations describing one attempt of a session.
* `rdictAdaptiveAttempts`: `Vizing.Dict.AdaptiveAttempts SessState` for a session.
* `rdict_one_attempt` and `rdict_one_attempt_min_bound`: each attempt costs at most
  `rdictAttemptCostK R.B * (s.k + 1)` steps, reduces `remPhases` by at least `1` on success
  (and never increases it on failure), is `PrefixDetermined` (hence independent of past bits on
  `WordRAM.coins`), and fails with probability `0` when `s.k < K0`, at most `C_fail / s.k ^ 7`
  always, and at most `min (1 / 8) (C_fail / s.k ^ 7)` whenever `s.k < K0 ∨ 8 * C_fail ≤ s.k ^ 7`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9 MeasureTheory
open scoped ENNReal

namespace Vizing.DictWrap

/-! ### 1. Session specification and validity -/

/-- A single sequential restarting-dictionary session operating on private region
`[D, D + rdictMemSize k)`: `rdictInit(D, k, bWord)`, followed by `ops`, and optionally
`rdictClear(D)`. -/
structure RDictSession where
  D : ℕ
  k : ℕ
  bWord : ℕ
  ops : List DictOp
  hasClear : Bool

/-- Encoded oracle call sequence for a session `s`. -/
def RDictSession.encodeOps (dp : RDictProcs) (s : RDictSession) : List (ℕ × List ℕ) :=
  (dp.fInit, [s.D, s.k, s.bWord]) ::
    (s.ops.map (encodeDictOp dp s.D) ++
      if s.hasClear then [(dp.fClear, [s.D])] else [])

/-- Abstract dictionary state reached after applying `ops` sequentially starting from `ds`. -/
def dictEvalPrefix : Vizing.Dict.DictState → List DictOp → Vizing.Dict.DictState
  | ds, [] => ds
  | ds, op :: rest => dictEvalPrefix (dictOpReturnVal ds op).2 rest

theorem dictEvalPrefix_append (ds : Vizing.Dict.DictState) (xs ys : List DictOp) :
    dictEvalPrefix ds (xs ++ ys) = dictEvalPrefix (dictEvalPrefix ds xs) ys := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem dictEvalPrefix_take_succ (ds : Vizing.Dict.DictState) (ops : List DictOp) {i : ℕ}
    (hi : i < ops.length) :
    dictEvalPrefix ds (ops.take (i + 1)) =
      (dictOpReturnVal (dictEvalPrefix ds (ops.take i)) ops[i]).2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, dictEvalPrefix_append]
  rfl

/-- Every operation in `s.ops` is valid at the dictionary state reached just before it. -/
def RDictSession.OpsValid (w : ℕ) (s : RDictSession) : Prop :=
  ∀ i (hi : i < s.ops.length),
    DictOpValid w s.k (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take i)) s.ops[i]

/-- Full structural validity of a session `s` inside private region `isPriv` at word size `w`. -/
structure RDictSession.Valid (w : ℕ) (isPriv : ℕ → Bool) (s : RDictSession) : Prop where
  hParams : RDictParamsOk w s.k s.bWord
  hb_lt : s.bWord < 2 ^ w
  hBound : s.D + rdictMemSize s.k ≤ 2 ^ w
  hPriv : ∀ a, s.D ≤ a → a < s.D + rdictMemSize s.k → isPriv a = true
  hOps : s.OpsValid w

/-- Number of phases required to complete session `s` (`max 1 ⌈ops.length / (k / 2)⌉`). -/
def RDictSession.phases (s : RDictSession) : ℕ :=
  if s.ops.length = 0 then 1
  else (s.ops.length + s.k / 2 - 1) / (s.k / 2)

theorem RDictSession.phases_pos (s : RDictSession) (hk : 2 ≤ s.k) : 1 ≤ s.phases := by
  unfold RDictSession.phases
  split_ifs with h0
  · exact le_rfl
  · have hh : 1 ≤ s.k / 2 := by omega
    have hge : s.k / 2 ≤ s.ops.length + s.k / 2 - 1 := by omega
    exact Nat.div_pos hge (by omega)

theorem RDictSession.phases_mul_le (s : RDictSession) (hk : 2 ≤ s.k) :
    s.phases * (s.k / 2) ≤ s.ops.length + s.k / 2 := by
  unfold RDictSession.phases
  split_ifs with h0
  · simp [h0]
  · have hh : 0 < s.k / 2 := by omega
    calc (s.ops.length + s.k / 2 - 1) / (s.k / 2) * (s.k / 2)
        ≤ s.ops.length + s.k / 2 - 1 := Nat.div_mul_le_self _ _
      _ ≤ s.ops.length + s.k / 2 := by omega

theorem liveCardLe_empty (M : ℕ) : LiveCardLe Vizing.Dict.DictState.empty M :=
  ⟨[], List.nodup_nil, Nat.zero_le M, fun _ h => by simp [Vizing.Dict.DictState.empty] at h⟩

theorem liveCardLe_delete {ds : Vizing.Dict.DictState} {M k1 k2 : ℕ}
    (h : LiveCardLe ds M) : LiveCardLe (Function.update ds (k1, k2) none) M := by
  obtain ⟨S, hnd, hcard, hsup⟩ := h
  refine ⟨S, hnd, hcard, fun p hp => hsup p ?_⟩
  by_cases heq : p = (k1, k2)
  · subst heq; simp at hp
  · rwa [Function.update_of_ne heq] at hp

private theorem listAt_append_helper {m : ℕ → ℕ} {b : ℕ} {xs ys : List ℕ}
    (hx : ListAt m b xs) (hy : ListAt m (b + xs.length) ys) : ListAt m b (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · rw [List.getElem_append_right (by omega)]
    have h2 := hy (i - xs.length) (by omega)
    rw [show b + xs.length + (i - xs.length) = b + i by omega] at h2
    exact h2

private theorem rdict_listAt_of_sections {mem : ℕ → ℕ} {D k : ℕ} {rs : RDictState}
    (hk : rs.k = k) (hWF : rs.WF)
    (hhdr : ListAt mem D (rs.hdrList D))
    (hms : ListAt mem (D + roffBuf) rs.ms.toList)
    (ho1 : ListAt mem (D + roffK1 k) rs.o1)
    (ho2 : ListAt mem (D + roffK2 k) rs.o2)
    (hov : ListAt mem (D + roffV k) rs.ov) :
    ListAt mem D (rs.toList D) := by
  have hlen_ms : rs.ms.toList.length = dictMemSize k := by
    rw [DictMemState.toList_length hWF.1, hk]
  have hlen_o1 : rs.o1.length = k := by rw [hWF.2.1, hk]
  have hlen_o2 : rs.o2.length = k := by rw [hWF.2.2.1, hk]
  have h1 : ListAt mem D (rs.hdrList D ++ rs.ms.toList) :=
    listAt_append_helper hhdr (by
      rw [RDictState.hdrList_length]; exact hms)
  have h2 : ListAt mem D (rs.hdrList D ++ rs.ms.toList ++ rs.o1) :=
    listAt_append_helper h1 (by
      rw [List.length_append, RDictState.hdrList_length, hlen_ms]
      simpa [roffK1, Nat.add_assoc] using ho1)
  have h3 : ListAt mem D (rs.hdrList D ++ rs.ms.toList ++ rs.o1 ++ rs.o2) :=
    listAt_append_helper h2 (by
      rw [List.length_append, List.length_append, RDictState.hdrList_length, hlen_ms, hlen_o1]
      simpa [roffK2, Nat.add_assoc] using ho2)
  exact listAt_append_helper h3 (by
    rw [List.length_append, List.length_append, List.length_append,
      RDictState.hdrList_length, hlen_ms, hlen_o1, hlen_o2]
    simpa [roffV, Nat.two_mul, Nat.add_assoc] using hov)

theorem liveCardLe_dictEvalPrefix {w : ℕ} {s : RDictSession} (hOps : s.OpsValid w) :
    ∀ i ≤ s.ops.length,
      LiveCardLe (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take i)) (s.k / 2) := by
  intro i
  induction i with
  | zero => intro _; simpa [dictEvalPrefix] using liveCardLe_empty (s.k / 2)
  | succ i ih =>
    intro hi
    have hi_lt : i < s.ops.length := by omega
    rw [dictEvalPrefix_take_succ _ _ hi_lt]
    have hval := hOps i hi_lt
    have hprev := ih (by omega)
    cases hop : s.ops[i] with
    | lookup k1 k2 => simpa [dictOpReturnVal, hop] using hprev
    | delete k1 k2 => simpa [dictOpReturnVal, hop] using liveCardLe_delete hprev
    | insert k1 k2 val =>
      rw [hop] at hval
      simpa [dictOpReturnVal, hop] using hval.2.2.2

theorem dictOpWordsOk_of_mem_drop_take {w : ℕ} {s : RDictSession} (hOps : s.OpsValid w)
    {idx n : ℕ} {op : DictOp} (hmem : op ∈ (s.ops.drop idx).take n) :
    DictOpWordsOk w op := by
  have hmem' : op ∈ s.ops := List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem'
  exact (hOps i hi).wordsOk

/-! ### 2. Session state machine, invariants, and per-attempt cost constant -/

/-- Control point of a restarting dictionary session between attempts. -/
inductive SessMode where
  | initWait
  | rebuildWait (idx cnt : ℕ)
  | done
  deriving DecidableEq

/-- Concrete state tracked between attempts: control mode and current memory. -/
abbrev SessState := SessMode × (ℕ → ℕ)

/-- Remaining phases from mode `m` of session `s`. -/
def remPhases (s : RDictSession) : SessMode → ℕ
  | .initWait => s.phases
  | .rebuildWait idx _ => (s.ops.length - idx + s.k / 2 - 1) / (s.k / 2)
  | .done => 0

/-- Memory invariant at `initWait`: header written by `rdictInitSetup`, backend buffer zeroed,
enum buffers zeroed, all words `< 2 ^ w`. -/
def InitWaitInv (w : ℕ) (s : RDictSession) (mem : ℕ → ℕ) : Prop :=
  ListAt mem s.D [s.k, s.bWord, 0, 0, s.D + roffBuf, s.D + roffK1 s.k,
    s.D + roffK2 s.k, s.D + roffV s.k, 0, 0, 0, 0, 0, 0, 0, 0] ∧
  ListAt mem (s.D + roffBuf) (List.replicate (dictMemSize s.k) 0) ∧
  ListAt mem (s.D + roffK1 s.k) (List.replicate s.k 0) ∧
  ListAt mem (s.D + roffK2 s.k) (List.replicate s.k 0) ∧
  ListAt mem (s.D + roffV s.k) (List.replicate s.k 0) ∧
  (∀ a, mem a < 2 ^ w)

/-- Memory invariant at `rebuildWait idx cnt`: live entries `es` of length `cnt ≤ k / 2` have been
enumerated into `(o1, o2, ov)` for the state `dictEvalPrefix empty (s.ops.take idx)`. -/
def RebuildWaitInv (w : ℕ) (s : RDictSession) (idx cnt : ℕ) (mem : ℕ → ℕ) : Prop :=
  idx < s.ops.length ∧ cnt ≤ s.k / 2 ∧
  ∃ (rs : RDictState) (es : List (ℕ × ℕ × ℕ)),
    es.length = cnt ∧ rs.k = s.k ∧ rs.bWord = s.bWord ∧ rs.WF ∧
    insertEntries Vizing.Dict.DictState.empty es =
      dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx) ∧
    rs.o1.take es.length = es.map (·.1) ∧
    rs.o2.take es.length = es.map (·.2.1) ∧
    rs.ov.take es.length = es.map (·.2.2) ∧
    ListAt mem s.D (rs.toList s.D) ∧
    (∀ a, mem a < 2 ^ w)

/-- Memory invariant at `done`. -/
def DoneInv (w : ℕ) (isPriv : ℕ → Bool) (s : RDictSession) (mem : ℕ → ℕ) : Prop :=
  (s.hasClear = true → RDictZeroIn w s.D s.k isPriv mem) ∧
  (∀ a, mem a < 2 ^ w)

/-- Unified session state invariant across all three modes. -/
def SessInv (w : ℕ) (isPriv : ℕ → Bool) (s : RDictSession) : SessState → Prop
  | (.initWait, mem) => InitWaitInv w s mem
  | (.rebuildWait idx cnt, mem) => RebuildWaitInv w s idx cnt mem
  | (.done, mem) => DoneInv w isPriv s mem

/-- Per-attempt cost multiplier: every single attempt of a session with capacity `k` charges at
most `rdictAttemptCostK B * (k + 1)` WordRAM steps. -/
def rdictAttemptCostK {w : ℕ} {p : Program} {fCr fClr fLk fDel fIns fEn : ℕ}
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) : ℕ :=
  tryCreateCostK B + tryRebuildCostK B + B.opConst + 15000

theorem rdictMemSize_le_mul (k : ℕ) : rdictMemSize k ≤ 719 * (k + 1) := by
  unfold rdictMemSize dictMemSize RDICT_HDR_SIZE; omega

/-! ### 3. Fast-phase operational relation `FastPhaseRun` -/

/-- Greedily executes fast operations `s.ops[idx], s.ops[idx+1], ...` while `idx < s.ops.length`,
`opCount < s.k / 2`, and `mem (s.D + roffBuf + 3) = 0`. -/
inductive FastPhaseRun (w : ℕ) (p : Program) (dp : RDictProcs) (isPriv : ℕ → Bool)
    (s : RDictSession) (ω : ℕ → Bool) :
    ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop
  | stop {idx opCount : ℕ} {mem : ℕ → ℕ} {pos : ℕ} :
      (idx = s.ops.length ∨ opCount = s.k / 2 ∨ mem (s.D + roffBuf + 3) ≠ 0) →
      FastPhaseRun w p dp isPriv s ω idx opCount mem pos idx opCount mem pos 0
  | step {idx opCount : ℕ} (hi : idx < s.ops.length) {mem : ℕ → ℕ} {pos : ℕ}
      {body : Stmt} {u : ℕ} {st₁ : State} {c₁ : ℕ}
      {idx' opCount' : ℕ} {mem' : ℕ → ℕ} {pos' c₂ : ℕ} :
      opCount < s.k / 2 →
      mem (s.D + roffBuf + 3) = 0 →
      p.procs[(encodeDictOp dp s.D s.ops[idx]).1]? = some body →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω body
        (startState (encodeDictOp dp s.D s.ops[idx]).2 mem pos) () (.returned u) st₁ () c₁ →
      FastPhaseRun w p dp isPriv s ω (idx + 1) (opCount + 1) st₁.mem st₁.pos
        idx' opCount' mem' pos' c₂ →
      FastPhaseRun w p dp isPriv s ω idx opCount mem pos idx' opCount' mem' pos' (c₁ + c₂)

theorem FastPhaseRun.pos_le {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω : ℕ → Bool} {idx opCount pos idx' opCount' pos' c : ℕ}
    {mem mem' : ℕ → ℕ}
    (h : FastPhaseRun w p dp isPriv s ω idx opCount mem pos idx' opCount' mem' pos' c) :
    pos ≤ pos' := by
  induction h with
  | stop _ => exact le_rfl
  | step _ _ _ _ hrun _ ih => exact le_trans hrun.pos_le ih

theorem FastPhaseRun.det {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω : ℕ → Bool} {idx opCount pos : ℕ} {mem : ℕ → ℕ}
    {idx₁ op₁ pos₁ c₁ idx₂ op₂ pos₂ c₂ : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h₁ : FastPhaseRun w p dp isPriv s ω idx opCount mem pos idx₁ op₁ mem₁ pos₁ c₁)
    (h₂ : FastPhaseRun w p dp isPriv s ω idx opCount mem pos idx₂ op₂ mem₂ pos₂ c₂) :
    idx₁ = idx₂ ∧ op₁ = op₂ ∧ mem₁ = mem₂ ∧ pos₁ = pos₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing idx₂ op₂ mem₂ pos₂ c₂ with
  | stop hstop =>
    cases h₂ with
    | stop _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | step hi hop hfb _ _ _ =>
      rcases hstop with rfl | rfl | hne
      · omega
      · omega
      · exact absurd hfb hne
  | step hi hop hfb hproc hrun _ ih =>
    cases h₂ with
    | stop hstop =>
      rcases hstop with h1 | h2 | h3
      · omega
      · omega
      · exact absurd hfb h3
    | step _ _ _ hproc₂ hrun₂ hrest₂ =>
      rw [hproc] at hproc₂; injection hproc₂ with hb; subst hb
      obtain ⟨_, rfl, _, rfl⟩ := hrun.det hrun₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih hrest₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem FastPhaseRun.congr_bits {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω ω' : ℕ → Bool} {idx opCount pos idx' opCount' pos' c : ℕ}
    {mem mem' : ℕ → ℕ}
    (h : FastPhaseRun w p dp isPriv s ω idx opCount mem pos idx' opCount' mem' pos' c)
    (heq : ∀ i, pos ≤ i → i < pos' → ω' i = ω i) :
    FastPhaseRun w p dp isPriv s ω' idx opCount mem pos idx' opCount' mem' pos' c := by
  induction h with
  | stop hstop => exact .stop hstop
  | step hi hop hfb hproc hrun hrest ih =>
    have hpos1 : _ ≤ _ := hrun.pos_le
    have hpos2 : _ ≤ _ := hrest.pos_le
    exact .step hi hop hfb hproc
      (hrun.congr_bits fun i h1 h2 => heq i h1 (lt_of_lt_of_le h2 hpos2))
      (ih fun i h1 h2 => heq i (le_trans hpos1 h1) h2)

theorem FastPhaseRun.shift_pos {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω : ℕ → Bool} {shift : ℕ}
    {idx opCount pos idx' opCount' pos' c : ℕ} {mem mem' : ℕ → ℕ}
    (h : FastPhaseRun w p dp isPriv s (fun i => ω (shift + i))
      idx opCount mem pos idx' opCount' mem' pos' c) :
    FastPhaseRun w p dp isPriv s ω
      idx opCount mem (shift + pos) idx' opCount' mem' (shift + pos') c := by
  induction h with
  | stop hstop => exact .stop hstop
  | step hi hop hfb hproc hrun _ ih =>
    exact .step hi hop hfb hproc (runsO_shift_pos shift hrun) ih

/-- Existence, cost, invariant preservation, small-mode / `DictOpsStayFast` completion, and
`ExecDictSeq` emission for `FastPhaseRun`. -/
theorem fastPhaseRun_exists {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv) :
    ∀ (rem idx : ℕ) (rs : RDictState) (mem : ℕ → ℕ) (pos : ℕ) (ω : ℕ → Bool),
      idx ≤ s.ops.length →
      rs.opCount ≤ s.k / 2 →
      s.k / 2 - rs.opCount = rem →
      RDictHoldsIn w s.D s.k s.bWord isPriv rs
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) mem →
      ∃ idx' opCount' mem' pos' c rs',
        FastPhaseRun w p dp isPriv s ω idx rs.opCount mem pos idx' opCount' mem' pos' c ∧
        idx ≤ idx' ∧ idx' ≤ s.ops.length ∧
        opCount' = rs.opCount + (idx' - idx) ∧ opCount' ≤ s.k / 2 ∧
        c ≤ (idx' - idx) * (R.B.opConst + 200) ∧
        RDictHoldsIn w s.D s.k s.bWord isPriv rs'
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx')) mem' ∧
        rs'.opCount = opCount' ∧
        (idx' < s.ops.length → opCount' = s.k / 2 ∨ rs'.ms.hdr.getD HDR_FALLBACK 0 ≠ 0) ∧
        (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → mem' a = mem a) ∧
        (s.k < K0 → rs.ms.hdr.getD HDR_FALLBACK 0 = 0 →
          idx' = s.ops.length ∨ opCount' = s.k / 2) ∧
        (DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω s.k (s.D + roffBuf) (s.D + 3)
            ((s.ops.drop idx).take (s.k / 2 - rs.opCount)) mem pos →
          rs.ms.hdr.getD HDR_FALLBACK 0 = 0 →
          idx' = s.ops.length ∨ opCount' = s.k / 2) ∧
        (∀ restOps mem₂ pos₂ c₂,
          ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
            (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx'))
            restOps mem' pos' mem₂ pos₂ c₂ →
          ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
            (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
            (((s.ops.drop idx).take (idx' - idx)).map (encodeDictOp dp s.D) ++ restOps)
            mem pos mem₂ pos₂ (c + c₂)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx rs mem pos ω hidx hop hrem hH
    have hop_eq : rs.opCount = s.k / 2 := by omega
    refine ⟨idx, rs.opCount, mem, pos, 0, rs,
      .stop (Or.inr (Or.inl hop_eq)), le_rfl, hidx, by omega, hop, by simp,
      hH, rfl, fun _ => Or.inl hop_eq, fun _ _ => rfl,
      fun _ _ => Or.inr hop_eq, fun _ _ => Or.inr hop_eq, ?_⟩
    intro restOps mem₂ pos₂ c₂ hrest
    simpa using hrest
  | succ rem ih =>
    intro idx rs mem pos ω hidx hop hrem hH
    have hfb_mem : mem (s.D + roffBuf + 3) = rs.ms.hdr.getD HDR_FALLBACK 0 := by
      have hwf := hH.hInv.hWF
      have hk := hH.hInv.hk_eq
      have hms := (rdict_toList_sections hk hwf hH.hList).2.1
      exact dictMem_hdr_fb_eq_mem (hk ▸ hwf.1) hms
    by_cases hdone : idx = s.ops.length
    · refine ⟨idx, rs.opCount, mem, pos, 0, rs,
        .stop (Or.inl hdone), le_rfl, hidx, by omega, hop, by simp,
        hH, rfl, fun hlt => absurd hdone (by omega), fun _ _ => rfl,
        fun _ _ => Or.inl hdone, fun _ _ => Or.inl hdone, ?_⟩
      intro restOps mem₂ pos₂ c₂ hrest
      simpa using hrest
    · by_cases hfb : rs.ms.hdr.getD HDR_FALLBACK 0 = 0
      · have hi : idx < s.ops.length := by omega
        have hop_lt : rs.opCount < s.k / 2 := by omega
        have hfb_m0 : mem (s.D + roffBuf + 3) = 0 := hfb_mem.trans hfb
        have hval := hV.hOps idx hi
        obtain ⟨body, st₁, c₁, rs₁, hproc, hrun, hc₁, hH₁, hop₁, hpres₁, hsmall₁, hstay₁, hcons₁⟩ :=
          rdictFastOp_runsO R hH hop_lt hfb hval pos ω
        have hds_eq : (dictOpReturnVal (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
            s.ops[idx]).2 = dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1)) :=
          (dictEvalPrefix_take_succ _ _ hi).symm
        dsimp only [dictOpReturnVal] at hds_eq
        rw [hds_eq] at hH₁ hcons₁
        obtain ⟨idx', opCount', mem', pos', c₂, rs', hfpr, hle', hidx', hop_eq', hop_le',
          hc₂, hH', hop_rs', hstop', hpres', hsmall', hstay', hseq'⟩ :=
          ih (idx + 1) rs₁ st₁.mem st₁.pos ω (by omega) (by omega) (by omega) hH₁
        have hstep_run : FastPhaseRun w p dp isPriv s ω idx rs.opCount mem pos
            idx' opCount' mem' pos' (c₁ + c₂) :=
          .step hi hop_lt hfb_m0 hproc hrun (by rw [← hop₁]; exact hfpr)
        refine ⟨idx', opCount', mem', pos', c₁ + c₂, rs', hstep_run,
          by omega, hidx', by omega, hop_le', ?_, hH', hop_rs', hstop',
          fun a ha => (hpres' a ha).trans (hpres₁ a ha),
          fun hsm _ => hsmall' hsm (hsmall₁ hsm),
          fun hst _ => ?_, ?_⟩
        · have hsub : idx' - idx = (idx' - (idx + 1)) + 1 := by omega
          rw [hsub, Nat.add_mul, one_mul]; omega
        · have htake_eq : (s.ops.drop idx).take (s.k / 2 - rs.opCount) =
              s.ops[idx] :: (s.ops.drop (idx + 1)).take (s.k / 2 - rs₁.opCount) := by
            rw [hrem, List.drop_eq_getElem_cons hi, List.take_succ_cons]
            congr 2; omega
          rw [htake_eq] at hst
          obtain ⟨hfb₁, hst₁⟩ := hstay₁ _ hst
          exact hstay' hst₁ hfb₁
        · intro restOps mem₂ pos₂ c₂' hrest
          have htake_step : (s.ops.drop idx).take (idx' - idx) =
              s.ops[idx] :: (s.ops.drop (idx + 1)).take (idx' - (idx + 1)) := by
            have hsub : idx' - idx = (idx' - (idx + 1)) + 1 := by omega
            rw [hsub, List.drop_eq_getElem_cons hi, List.take_succ_cons]
          rw [htake_step, List.map_cons, List.cons_append, Nat.add_assoc]
          exact hcons₁ _ _ _ _ (hseq' _ _ _ _ hrest)
      · have hfb_ne : mem (s.D + roffBuf + 3) ≠ 0 := by rw [hfb_mem]; exact hfb
        refine ⟨idx, rs.opCount, mem, pos, 0, rs,
          .stop (Or.inr (Or.inr hfb_ne)), le_rfl, hidx, by omega, hop, by simp,
          hH, rfl, fun _ => Or.inr hfb, fun _ _ => rfl,
          fun _ h0 => absurd h0 hfb, fun _ h0 => absurd h0 hfb, ?_⟩
        intro restOps mem₂ pos₂ c₂ hrest
        simpa using hrest

/-! ### 4. End-of-phase tail relation `PhaseTailRun` -/

/-- Transition after `FastPhaseRun` finishes: either finish the session (running `rdictClear` if
`s.hasClear = true`), or enter `rebuildWait idx cnt` via `rdictNeedRebuild` (= 1) + `rdictEnumStep`. -/
inductive PhaseTailRun (w : ℕ) (p : Program) (fEnum : ℕ) (isPriv : ℕ → Bool)
    (s : RDictSession) (ω : ℕ → Bool) :
    ℕ → (ℕ → ℕ) → ℕ → SessMode → (ℕ → ℕ) → ℕ → ℕ → Prop
  | finishNoClear {mem : ℕ → ℕ} {pos : ℕ} :
      s.hasClear = false →
      PhaseTailRun w p fEnum isPriv s ω s.ops.length mem pos .done mem pos 0
  | finishClear {mem : ℕ → ℕ} {pos cClr : ℕ} {stClr : State} :
      s.hasClear = true →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictClear
        (startState [s.D] mem pos) () (.returned 0) stClr () cClr →
      PhaseTailRun w p fEnum isPriv s ω s.ops.length mem pos .done stClr.mem stClr.pos cClr
  | toRebuild {idx : ℕ} {mem : ℕ → ℕ} {pos cN cE : ℕ} {oN oE : Outcome} {stN stE : State} :
      idx < s.ops.length →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictNeedRebuild
        (startState [s.D] mem pos) () oN stN () cN →
      oN.value = 1 →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictEnumStep fEnum)
        (startState [s.D] stN.mem stN.pos) () oE stE () cE →
      PhaseTailRun w p fEnum isPriv s ω idx mem pos (.rebuildWait idx oE.value) stE.mem stE.pos (cN + cE)

theorem PhaseTailRun.pos_le {w : ℕ} {p : Program} {fEnum : ℕ} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω : ℕ → Bool} {idx pos pos' c : ℕ} {mode' : SessMode} {mem mem' : ℕ → ℕ}
    (h : PhaseTailRun w p fEnum isPriv s ω idx mem pos mode' mem' pos' c) :
    pos ≤ pos' := by
  cases h with
  | finishNoClear _ => exact le_rfl
  | finishClear _ hrun => exact hrun.pos_le
  | toRebuild _ hN _ hE => exact le_trans hN.pos_le hE.pos_le

theorem PhaseTailRun.det {w : ℕ} {p : Program} {fEnum : ℕ} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω : ℕ → Bool} {idx pos : ℕ} {mem : ℕ → ℕ}
    {mode₁ mode₂ : SessMode} {mem₁ mem₂ : ℕ → ℕ} {pos₁ pos₂ c₁ c₂ : ℕ}
    (h₁ : PhaseTailRun w p fEnum isPriv s ω idx mem pos mode₁ mem₁ pos₁ c₁)
    (h₂ : PhaseTailRun w p fEnum isPriv s ω idx mem pos mode₂ mem₂ pos₂ c₂) :
    mode₁ = mode₂ ∧ mem₁ = mem₂ ∧ pos₁ = pos₂ ∧ c₁ = c₂ := by
  cases h₁ with
  | finishNoClear hfc =>
    cases h₂ with
    | finishNoClear _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | finishClear htc _ => rw [hfc] at htc; cases htc
    | toRebuild hlt _ _ _ => omega
  | finishClear htc hrun₁ =>
    cases h₂ with
    | finishNoClear hfc => rw [htc] at hfc; cases hfc
    | finishClear _ hrun₂ =>
      obtain ⟨_, rfl, _, rfl⟩ := hrun₁.det hrun₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | toRebuild hlt _ _ _ => omega
  | toRebuild hlt hN₁ _ hE₁ =>
    cases h₂ with
    | finishNoClear _ => omega
    | finishClear _ _ => omega
    | toRebuild _ hN₂ _ hE₂ =>
      obtain ⟨_, rfl, _, rfl⟩ := hN₁.det hN₂
      obtain ⟨rfl, rfl, _, rfl⟩ := hE₁.det hE₂
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem PhaseTailRun.congr_bits {w : ℕ} {p : Program} {fEnum : ℕ} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω ω' : ℕ → Bool} {idx pos pos' c : ℕ} {mode' : SessMode} {mem mem' : ℕ → ℕ}
    (h : PhaseTailRun w p fEnum isPriv s ω idx mem pos mode' mem' pos' c)
    (heq : ∀ i, pos ≤ i → i < pos' → ω' i = ω i) :
    PhaseTailRun w p fEnum isPriv s ω' idx mem pos mode' mem' pos' c := by
  cases h with
  | finishNoClear hfc => exact .finishNoClear hfc
  | finishClear htc hrun => exact .finishClear htc (hrun.congr_bits heq)
  | toRebuild hlt hN hN1 hE =>
    exact .toRebuild hlt
      (hN.congr_bits fun i h1 h2 => heq i h1 (lt_of_lt_of_le h2 hE.pos_le))
      hN1
      (hE.congr_bits fun i h1 h2 => heq i (le_trans hN.pos_le h1) h2)

theorem PhaseTailRun.shift_pos {w : ℕ} {p : Program} {fEnum : ℕ} {isPriv : ℕ → Bool}
    {s : RDictSession} {ω : ℕ → Bool} {shift idx pos pos' c : ℕ} {mode' : SessMode}
    {mem mem' : ℕ → ℕ}
    (h : PhaseTailRun w p fEnum isPriv s (fun i => ω (shift + i)) idx mem pos mode' mem' pos' c) :
    PhaseTailRun w p fEnum isPriv s ω idx mem (shift + pos) mode' mem' (shift + pos') c := by
  cases h with
  | finishNoClear hfc => exact .finishNoClear hfc
  | finishClear htc hrun => exact .finishClear htc (runsO_shift_pos shift hrun)
  | toRebuild hlt hN hN1 hE =>
    exact .toRebuild hlt (runsO_shift_pos shift hN) hN1 (runsO_shift_pos shift hE)

theorem phaseTailRun_exists {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (_hV : s.Valid w isPriv)
    {idx : ℕ} {rs : RDictState} {mem : ℕ → ℕ}
    (hidx : idx ≤ s.ops.length)
    (hH : RDictHoldsIn w s.D s.k s.bWord isPriv rs
      (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) mem)
    (hstop : idx < s.ops.length → rs.opCount = s.k / 2 ∨ rs.ms.hdr.getD HDR_FALLBACK 0 ≠ 0)
    (pos : ℕ) (ω : ℕ → Bool) :
    ∃ mode' mem' pos' c,
      PhaseTailRun w p R.fEnum isPriv s ω idx mem pos mode' mem' pos' c ∧
      SessInv w isPriv s (mode', mem') ∧
      c ≤ 11600 * (s.k + 1) ∧
      (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → mem' a = mem a) ∧
      (idx = s.ops.length → mode' = .done) ∧
      (idx < s.ops.length → ∃ cnt, mode' = .rebuildWait idx cnt) := by
  by_cases hdone : idx = s.ops.length
  · subst hdone
    cases hclr : s.hasClear with
    | false =>
      exact ⟨.done, mem, pos, 0, .finishNoClear hclr, ⟨(fun h => by rw [hclr] at h; cases h), hH.hMem⟩,
        Nat.zero_le _, fun _ _ => rfl, fun _ => rfl, fun hlt => absurd rfl (Nat.ne_of_lt hlt)⟩
    | true =>
      obtain ⟨stClr, cClr, hrun, hc, hZ, hpres⟩ := rdictClear_runsO R hH pos ω
      have hsz := rdictMemSize_le_mul s.k
      exact ⟨.done, stClr.mem, stClr.pos, cClr, .finishClear hclr hrun, ⟨fun _ => hZ, hZ.hMem⟩,
        by omega, hpres, fun _ => rfl, fun hlt => absurd rfl (Nat.ne_of_lt hlt)⟩
  · have hlt : idx < s.ops.length := by omega
    obtain ⟨oN, stN, cN, hrunN, hvalN, hposN, hmemN, hcN⟩ := rdictNeedRebuild_runsO R hH pos ω
    have hneed1 : oN.value = 1 := by
      rw [hvalN]; split_ifs with h
      · rcases hstop hlt with h1 | h2
        · omega
        · exact absurd h.2 h2
      · rfl
    have hH_N : RDictHoldsIn w s.D s.k s.bWord isPriv rs
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) stN.mem := by
      rw [hmemN]; exact hH
    obtain ⟨oE, stE, cE, o1', o2', ov', hrunE, hoE, hcE, hes_le, hins_eq,
      ho1_l, ho2_l, hov_l, ho1_t, ho2_t, hov_t, hlistE, hpresE, hmemE⟩ :=
      rdictEnumStep_runsO R hH_N stN.pos ω
    let rsE : RDictState := { rs with o1 := o1', o2 := o2', ov := ov' }
    have hinv_reb : RebuildWaitInv w s idx oE.value stE.mem := by
      refine ⟨hlt, hoE ▸ hes_le, rsE,
        poolLiveEntries rs.ms.pool (rs.ms.hdr.getD HDR_POOLLEN 0),
        hoE.symm, hH.hInv.hk_eq, hH.hInv.hbWord_eq,
        ⟨hH.hInv.hWF.1, by simp [rsE, hH.hInv.hk_eq, ho1_l],
         by simp [rsE, hH.hInv.hk_eq, ho2_l], by simp [rsE, hH.hInv.hk_eq, hov_l]⟩,
        hins_eq, ho1_t, ho2_t, hov_t, hlistE, hmemE⟩
    refine ⟨.rebuildWait idx oE.value, stE.mem, stE.pos, cN + cE,
      .toRebuild hlt hrunN hneed1 hrunE, hinv_reb, by omega,
      fun a ha => (hpresE a ha).trans (by rw [hmemN]),
      fun heq => absurd heq (Nat.ne_of_lt hlt), fun _ => ⟨oE.value, rfl⟩⟩

/-! ### 5. Single-attempt operational relation `AttemptRun` -/

/-- Operational relation describing one restarting-dictionary attempt from `(mode, mem, pos)` on
tape `ω`, producing `(ok, mode', mem', pos', cost)`. -/
inductive AttemptRun (w : ℕ) (p : Program) (dp : RDictProcs)
    (fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns : ℕ)
    (isPriv : ℕ → Bool) (s : RDictSession) (ω : ℕ → Bool) :
    SessMode → (ℕ → ℕ) → ℕ → Bool → SessMode → (ℕ → ℕ) → ℕ → ℕ → Prop
  | initFail {mem : ℕ → ℕ} {pos c1 : ℕ} {o1 : Outcome} {st1 : State} :
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryCreate fCr fClr)
        (startState [s.D + roffBuf, s.k, s.bWord] mem pos) () o1 st1 () c1 →
      o1.value = 0 →
      AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns isPriv s ω
        .initWait mem pos false .initWait st1.mem st1.pos (c1 + 20)
  | initSucc {mem : ℕ → ℕ} {pos c1 idx' opCount' posF cF posT cT : ℕ}
      {o1 : Outcome} {st1 : State} {memF memT : ℕ → ℕ} {mode' : SessMode} :
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryCreate fCr fClr)
        (startState [s.D + roffBuf, s.k, s.bWord] mem pos) () o1 st1 () c1 →
      o1.value = 1 →
      FastPhaseRun w p dp isPriv s ω 0 0 st1.mem st1.pos idx' opCount' memF posF cF →
      PhaseTailRun w p fEnum isPriv s ω idx' memF posF mode' memT posT cT →
      AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns isPriv s ω
        .initWait mem pos (decide (idx' = s.ops.length ∨ opCount' = s.k / 2))
        mode' memT posT (c1 + 200 + cF + cT)
  | rebuildFail {idx cnt : ℕ} {mem : ℕ → ℕ} {pos c1 : ℕ} {o1 : Outcome} {st1 : State} :
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryRebuild fClr fCr fIns)
        (startState [s.D, cnt] mem pos) () o1 st1 () c1 →
      o1.value = 0 →
      AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns isPriv s ω
        (.rebuildWait idx cnt) mem pos false (.rebuildWait idx cnt) st1.mem st1.pos (c1 + 20)
  | rebuildSucc {idx cnt : ℕ} (hi : idx < s.ops.length) {mem : ℕ → ℕ}
      {pos c1 cR cC idx' opCount' posF cF posT cT : ℕ}
      {o1 oR oC : Outcome} {st1 stR stC : State} {bodyC : Stmt}
      {memF memT : ℕ → ℕ} {mode' : SessMode} :
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryRebuild fClr fCr fIns)
        (startState [s.D, cnt] mem pos) () o1 st1 () c1 →
      o1.value = 1 →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictResetOpCount
        (startState [s.D] st1.mem st1.pos) () oR stR () cR →
      p.procs[match s.ops[idx] with
        | .lookup _ _ => fLkC
        | .delete _ _ => fDelC
        | .insert _ _ _ => fInsC]? = some bodyC →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyC
        (startState (encodeDictOp dp s.D s.ops[idx]).2 stR.mem stR.pos) () oC stC () cC →
      FastPhaseRun w p dp isPriv s ω (idx + 1) 1 stC.mem stC.pos idx' opCount' memF posF cF →
      PhaseTailRun w p fEnum isPriv s ω idx' memF posF mode' memT posT cT →
      AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns isPriv s ω
        (.rebuildWait idx cnt) mem pos (decide (idx' = s.ops.length ∨ opCount' = s.k / 2))
        mode' memT posT (c1 + cR + cC + 100 + cF + cT)
  | done {mem : ℕ → ℕ} {pos : ℕ} :
      AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns isPriv s ω
        .done mem pos true .done mem pos 0

/-- Shorthand for `AttemptRun` specialized to a placed wrapper `R`. -/
abbrev RAttemptRun {w : ℕ} {p : Program} {dp : RDictProcs} (R : RDictPlaced w p dp)
    (isPriv : ℕ → Bool) (s : RDictSession) (ω : ℕ → Bool) :=
  AttemptRun w p dp R.fTryCreate R.fTryRebuild R.fResetOp R.fLookupCore R.fDeleteCore R.fInsertCore
    R.fEnum R.fCreate R.fClear R.fInsert isPriv s ω

theorem AttemptRun.pos_le {w : ℕ} {p : Program} {dp : RDictProcs}
    {fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns : ℕ}
    {isPriv : ℕ → Bool} {s : RDictSession} {ω : ℕ → Bool}
    {mode mode' : SessMode} {mem mem' : ℕ → ℕ} {pos pos' c : ℕ} {ok : Bool}
    (h : AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s ω mode mem pos ok mode' mem' pos' c) :
    pos ≤ pos' := by
  cases h with
  | initFail hrun _ => exact hrun.pos_le
  | initSucc hrun _ hfpr htail => exact le_trans hrun.pos_le (le_trans hfpr.pos_le htail.pos_le)
  | rebuildFail hrun _ => exact hrun.pos_le
  | rebuildSucc _ hrun _ hR _ hC hfpr htail =>
    exact le_trans hrun.pos_le (le_trans hR.pos_le
      (le_trans hC.pos_le (le_trans hfpr.pos_le htail.pos_le)))
  | done => exact le_rfl

theorem AttemptRun.det {w : ℕ} {p : Program} {dp : RDictProcs}
    {fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns : ℕ}
    {isPriv : ℕ → Bool} {s : RDictSession} {ω : ℕ → Bool}
    {mode : SessMode} {mem : ℕ → ℕ} {pos : ℕ}
    {ok₁ ok₂ : Bool} {mode₁ mode₂ : SessMode} {mem₁ mem₂ : ℕ → ℕ} {pos₁ pos₂ c₁ c₂ : ℕ}
    (h₁ : AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s ω mode mem pos ok₁ mode₁ mem₁ pos₁ c₁)
    (h₂ : AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s ω mode mem pos ok₂ mode₂ mem₂ pos₂ c₂) :
    ok₁ = ok₂ ∧ mode₁ = mode₂ ∧ mem₁ = mem₂ ∧ pos₁ = pos₂ ∧ c₁ = c₂ := by
  cases h₁ with
  | initFail hrun₁ h0₁ =>
    cases h₂ with
    | initFail hrun₂ _ =>
      obtain ⟨_, rfl, _, rfl⟩ := hrun₁.det hrun₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | initSucc hrun₂ h1₂ _ _ =>
      obtain ⟨rfl, _, _, _⟩ := hrun₁.det hrun₂
      rw [h0₁] at h1₂; cases h1₂
  | initSucc hrun₁ h1₁ hfpr₁ htail₁ =>
    cases h₂ with
    | initFail hrun₂ h0₂ =>
      obtain ⟨rfl, _, _, _⟩ := hrun₁.det hrun₂
      rw [h1₁] at h0₂; cases h0₂
    | initSucc hrun₂ _ hfpr₂ htail₂ =>
      obtain ⟨_, rfl, _, rfl⟩ := hrun₁.det hrun₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfpr₁.det hfpr₂
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htail₁.det htail₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | rebuildFail hrun₁ h0₁ =>
    cases h₂ with
    | rebuildFail hrun₂ _ =>
      obtain ⟨_, rfl, _, rfl⟩ := hrun₁.det hrun₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | rebuildSucc _ hrun₂ h1₂ _ _ _ _ _ =>
      obtain ⟨rfl, _, _, _⟩ := hrun₁.det hrun₂
      rw [h0₁] at h1₂; cases h1₂
  | rebuildSucc hi hrun₁ h1₁ hR₁ hproc₁ hC₁ hfpr₁ htail₁ =>
    cases h₂ with
    | rebuildFail hrun₂ h0₂ =>
      obtain ⟨rfl, _, _, _⟩ := hrun₁.det hrun₂
      rw [h1₁] at h0₂; cases h0₂
    | rebuildSucc _ hrun₂ _ hR₂ hproc₂ hC₂ hfpr₂ htail₂ =>
      obtain ⟨_, rfl, _, rfl⟩ := hrun₁.det hrun₂
      obtain ⟨_, rfl, _, rfl⟩ := hR₁.det hR₂
      rw [hproc₁] at hproc₂; injection hproc₂ with hb; subst hb
      obtain ⟨_, rfl, _, rfl⟩ := hC₁.det hC₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfpr₁.det hfpr₂
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htail₁.det htail₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | done =>
    cases h₂ with
    | done => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem AttemptRun.congr_bits {w : ℕ} {p : Program} {dp : RDictProcs}
    {fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns : ℕ}
    {isPriv : ℕ → Bool} {s : RDictSession} {ω ω' : ℕ → Bool}
    {mode mode' : SessMode} {mem mem' : ℕ → ℕ} {pos pos' c : ℕ} {ok : Bool}
    (h : AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s ω mode mem pos ok mode' mem' pos' c)
    (heq : ∀ i, pos ≤ i → i < pos' → ω' i = ω i) :
    AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s ω' mode mem pos ok mode' mem' pos' c := by
  cases h with
  | initFail hrun h0 => exact .initFail (hrun.congr_bits heq) h0
  | initSucc hrun h1 hfpr htail =>
    have hp1 := hrun.pos_le
    have hp2 := hfpr.pos_le
    have hp3 := htail.pos_le
    exact .initSucc
      (hrun.congr_bits fun i h1' h2' => heq i h1' (lt_of_lt_of_le h2' (le_trans hp2 hp3))) h1
      (hfpr.congr_bits fun i h1' h2' => heq i (le_trans hp1 h1') (lt_of_lt_of_le h2' hp3))
      (htail.congr_bits fun i h1' h2' => heq i (le_trans (le_trans hp1 hp2) h1') h2')
  | rebuildFail hrun h0 => exact .rebuildFail (hrun.congr_bits heq) h0
  | rebuildSucc hi hrun h1 hR hproc hC hfpr htail =>
    have hp1 := hrun.pos_le
    have hp2 := hR.pos_le
    have hp3 := hC.pos_le
    have hp4 := hfpr.pos_le
    have hp5 := htail.pos_le
    exact .rebuildSucc hi
      (hrun.congr_bits fun i a b => heq i a (lt_of_lt_of_le b (le_trans hp2 (le_trans hp3 (le_trans hp4 hp5))))) h1
      (hR.congr_bits fun i a b => heq i (le_trans hp1 a) (lt_of_lt_of_le b (le_trans hp3 (le_trans hp4 hp5))))
      hproc
      (hC.congr_bits fun i a b => heq i (le_trans (le_trans hp1 hp2) a) (lt_of_lt_of_le b (le_trans hp4 hp5)))
      (hfpr.congr_bits fun i a b => heq i (le_trans (le_trans (le_trans hp1 hp2) hp3) a) (lt_of_lt_of_le b hp5))
      (htail.congr_bits fun i a b => heq i (le_trans (le_trans (le_trans (le_trans hp1 hp2) hp3) hp4) a) b)
  | done => exact .done

theorem AttemptRun.shift_pos {w : ℕ} {p : Program} {dp : RDictProcs}
    {fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns : ℕ}
    {isPriv : ℕ → Bool} {s : RDictSession} {ω : ℕ → Bool} {shift : ℕ}
    {mode mode' : SessMode} {mem mem' : ℕ → ℕ} {pos pos' c : ℕ} {ok : Bool}
    (h : AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s (fun i => ω (shift + i)) mode mem pos ok mode' mem' pos' c) :
    AttemptRun w p dp fTryCr fTryReb fReset fLkC fDelC fInsC fEnum fCr fClr fIns
      isPriv s ω mode mem (shift + pos) ok mode' mem' (shift + pos') c := by
  cases h with
  | initFail hrun h0 => exact .initFail (runsO_shift_pos shift hrun) h0
  | initSucc hrun h1 hfpr htail =>
    exact .initSucc (runsO_shift_pos shift hrun) h1 hfpr.shift_pos htail.shift_pos
  | rebuildFail hrun h0 => exact .rebuildFail (runsO_shift_pos shift hrun) h0
  | rebuildSucc hi hrun h1 hR hproc hC hfpr htail =>
    exact .rebuildSucc hi (runsO_shift_pos shift hrun) h1 (runsO_shift_pos shift hR)
      hproc (runsO_shift_pos shift hC) hfpr.shift_pos htail.shift_pos
  | done => exact .done

/-! ### 6. Existence, cost bound, phase progress, and failure probability of one attempt -/

/-- Helper: arithmetic for phase countdown when `k / 2` operations succeed from `idx`. -/
private lemma remPhases_sub_step {L idx h : ℕ} (hh : 1 ≤ h) (hidx : idx + h < L) :
    (L - (idx + h) + h - 1) / h + 1 = (L - idx + h - 1) / h := by
  have h1 : L - idx + h - 1 = (L - (idx + h) + h - 1) + h := by omega
  rw [h1, Nat.add_div_right _ (by omega)]

/-- Helper: arithmetic for phase monotonicity when `idx ≤ idx' < L`. -/
private lemma remPhases_mono {L idx idx' h : ℕ} (hle : idx ≤ idx') :
    (L - idx' + h - 1) / h ≤ (L - idx + h - 1) / h :=
  Nat.div_le_div_right (by omega)

private theorem attemptRun_exists_initWait {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv)
    {mem : ℕ → ℕ} (hInv : InitWaitInv w s mem) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ ok mode' mem' pos' c,
      RAttemptRun R isPriv s ω .initWait mem pos ok mode' mem' pos' c ∧
      SessInv w isPriv s (mode', mem') ∧
      c ≤ rdictAttemptCostK R.B * (s.k + 1) ∧
      (ok = true → SessMode.initWait ≠ .done → remPhases s mode' + 1 ≤ remPhases s .initWait) ∧
      remPhases s mode' ≤ remPhases s .initWait ∧
      (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → mem' a = mem a) := by
  have hk2 : 2 ≤ s.k := hV.hParams.1
  have hh_pos : 1 ≤ s.k / 2 := by omega
  obtain ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩ := hInv
  obtain ⟨o1, st1, c1, hrun1, hv01, hc1, hpres1, hmem1, hzero1, hsucc1⟩ :=
    rdictTryCreate_runsO R hV.hParams hV.hb_lt hV.hBound hV.hPriv hbuf0 hmem_w pos ω
  have hpres_out : ∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → st1.mem a = mem a :=
    fun a ha => hpres1 a (by unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at ha; omega)
  rcases hv01 with hv0 | hv1
  · refine ⟨false, .initWait, st1.mem, st1.pos, c1 + 20, .initFail hrun1 hv0, ?_,
      ?_, (fun hf _ => by cases hf), le_rfl, hpres_out⟩
    · refine ⟨?_, hzero1 hv0, ?_, ?_, ?_, hmem1⟩
      · intro i hi
        have hi16 : i < 16 := by simpa using hi
        rw [hpres1 (s.D + i) (Or.inl (by unfold roffBuf RDICT_HDR_SIZE; omega))]
        exact hhdr i hi
      · intro i hi
        rw [hpres1 (s.D + roffK1 s.k + i) (Or.inr (by unfold roffBuf roffK1; omega))]
        exact ho10 i hi
      · intro i hi
        rw [hpres1 (s.D + roffK2 s.k + i) (Or.inr (by unfold roffBuf roffK2; omega))]
        exact ho20 i hi
      · intro i hi
        rw [hpres1 (s.D + roffV s.k + i) (Or.inr (by unfold roffBuf roffV; omega))]
        exact hov0 i hi
    · unfold rdictAttemptCostK; wr_nlinarith
  · obtain ⟨ms, hFull, hfb0, hpl0, hms_at⟩ := hsucc1 hv1
    let rs0 : RDictState :=
      ⟨s.k, s.bWord, 0, 0, ms, List.replicate s.k 0, List.replicate s.k 0, List.replicate s.k 0⟩
    have hWF0 : rs0.WF := ⟨hFull.1.hwf, by simp [rs0], by simp [rs0], by simp [rs0]⟩
    have hInv0 : RDictInv w s.k s.bWord rs0 Vizing.Dict.DictState.empty :=
      ⟨rfl, rfl, hV.hb_lt, hV.hParams, hWF0, hFull, Nat.zero_le _, by dsimp [rs0]; omega,
        liveCardLe_empty _⟩
    have hList0 : ListAt st1.mem s.D (rs0.toList s.D) := by
      refine rdict_listAt_of_sections rfl hWF0 ?_ hms_at ?_ ?_ ?_
      · intro i hi
        have hi16 : i < 16 := by simpa [RDictState.hdrList_length, RDICT_HDR_SIZE] using hi
        rw [hpres1 (s.D + i) (Or.inl (by unfold roffBuf RDICT_HDR_SIZE; omega))]
        exact hhdr i hi
      · intro i hi
        rw [hpres1 (s.D + roffK1 s.k + i) (Or.inr (by unfold roffBuf roffK1; omega))]
        exact ho10 i hi
      · intro i hi
        rw [hpres1 (s.D + roffK2 s.k + i) (Or.inr (by unfold roffBuf roffK2; omega))]
        exact ho20 i hi
      · intro i hi
        rw [hpres1 (s.D + roffV s.k + i) (Or.inr (by unfold roffBuf roffV; omega))]
        exact hov0 i hi
    have hH0 : RDictHoldsIn w s.D s.k s.bWord isPriv rs0
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take 0)) st1.mem :=
      ⟨hInv0, hV.hBound, hV.hPriv, hList0, hmem1⟩
    obtain ⟨idx', opCount', memF, posF, cF, rsF, hfpr, _, hidx', hop_eq', hop_le',
      hcF, hHF, hop_rsF, hstopF, hpresF, _, _, _⟩ :=
      fastPhaseRun_exists R hV (s.k / 2) 0 rs0 st1.mem st1.pos ω (Nat.zero_le _) (Nat.zero_le _)
        (by simp [rs0]) hH0
    obtain ⟨mode', memT, posT, cT, htail, hInvT, hcT, hpresT, hdone_m, hreb_m⟩ :=
      phaseTailRun_exists R hV hidx' hHF (fun hlt => by rw [hop_rsF]; exact hstopF hlt) posF ω
    refine ⟨decide (idx' = s.ops.length ∨ opCount' = s.k / 2), mode', memT, posT,
      c1 + 200 + cF + cT, .initSucc hrun1 hv1 hfpr htail, hInvT, ?_, ?_, ?_,
      fun a ha => (hpresT a ha).trans ((hpresF a ha).trans (hpres_out a ha))⟩
    · have hidx_le : idx' - 0 ≤ s.k / 2 := by
        have : rs0.opCount = 0 := rfl; omega
      have hcF' : cF ≤ (s.k / 2) * (R.B.opConst + 200) :=
        le_trans hcF (Nat.mul_le_mul_right _ hidx_le)
      have hdiv : s.k / 2 ≤ s.k := Nat.div_le_self s.k 2
      have hhalf_mul : (s.k / 2) * (R.B.opConst + 200) ≤ (R.B.opConst + 200) * (s.k + 1) := by
        nlinarith
      unfold rdictAttemptCostK; nlinarith
    · intro hok _
      have hd : idx' = s.ops.length ∨ opCount' = s.k / 2 := decide_eq_true_eq.mp hok
      rcases hd with hlen | hfull
      · rw [hdone_m hlen]; simp only [remPhases]
        exact s.phases_pos hk2
      · by_cases hlen : idx' = s.ops.length
        · rw [hdone_m hlen]; simp only [remPhases]; exact s.phases_pos hk2
        · have hlt : idx' < s.ops.length := by omega
          obtain ⟨cnt', hmeq⟩ := hreb_m hlt
          rw [hmeq]; simp only [remPhases]
          have hidx_eq : idx' = s.k / 2 := by have : rs0.opCount = 0 := rfl; omega
          have hne0 : s.ops.length ≠ 0 := by omega
          simp only [RDictSession.phases, hne0, ↓reduceIte]
          have hsub := remPhases_sub_step (L := s.ops.length) (idx := 0) hh_pos (by omega)
          rw [hidx_eq]; simpa using hsub.le
    · by_cases hlen : idx' = s.ops.length
      · rw [hdone_m hlen]; simp [remPhases]
      · have hlt : idx' < s.ops.length := by omega
        obtain ⟨cnt', hmeq⟩ := hreb_m hlt
        rw [hmeq]; simp only [remPhases]
        have hne0 : s.ops.length ≠ 0 := by omega
        simp only [RDictSession.phases, hne0, ↓reduceIte]
        simpa using remPhases_mono (L := s.ops.length) (idx := 0) (idx' := idx') (h := s.k / 2)
          (Nat.zero_le _)

private theorem attemptRun_exists_rebuildWait {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv)
    {idx cnt : ℕ} {mem : ℕ → ℕ} (hInv : RebuildWaitInv w s idx cnt mem) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ ok mode' mem' pos' c,
      RAttemptRun R isPriv s ω (.rebuildWait idx cnt) mem pos ok mode' mem' pos' c ∧
      SessInv w isPriv s (mode', mem') ∧
      c ≤ rdictAttemptCostK R.B * (s.k + 1) ∧
      (ok = true → SessMode.rebuildWait idx cnt ≠ .done →
        remPhases s mode' + 1 ≤ remPhases s (.rebuildWait idx cnt)) ∧
      remPhases s mode' ≤ remPhases s (.rebuildWait idx cnt) ∧
      (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → mem' a = mem a) := by
  have hk2 : 2 ≤ s.k := hV.hParams.1
  have hh_pos : 1 ≤ s.k / 2 := by omega
  obtain ⟨hi, hcnt_le, rs, es, hlen_es, hk_eq, hbw_eq, hWF, hins_eq,
    ho1, ho2, hov, hList, hmem_w⟩ := hInv
  obtain ⟨o1, st1, c1, ms', hrun1, hv01, hc1, hwf', hlist1, hpres1, hmem1, hsucc1⟩ :=
    rdictTryRebuild_runsO R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
      (by omega) ho1 ho2 hov hList hmem_w pos ω
  rw [hlen_es] at hrun1
  rcases hv01 with hv0 | hv1
  · refine ⟨false, .rebuildWait idx cnt, st1.mem, st1.pos, c1 + 20, .rebuildFail hrun1 hv0,
      ?_, ?_, (fun hf _ => by cases hf), le_rfl, hpres1⟩
    · refine ⟨hi, hcnt_le, { rs with ms := ms' }, es, hlen_es, hk_eq, hbw_eq,
        ⟨hk_eq ▸ hwf', hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩, hins_eq, ho1, ho2, hov, hlist1, hmem1⟩
    · unfold rdictAttemptCostK; wr_nlinarith
  · obtain ⟨hFull', hfb0', hpl'⟩ := hsucc1 hv1
    let rs1 : RDictState := { rs with ms := ms' }
    have hWF1 : rs1.WF := ⟨hk_eq ▸ hwf', hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩
    obtain ⟨oR, stR, cR, hrunR, hposR, hcR, hlistR, hpresR, hmemR⟩ :=
      rdictResetOpCount_runsO R (rs := rs1) hk_eq (by have := hV.hParams.2.1; omega)
        hWF1 hV.hBound hV.hPriv hlist1 hmem1 st1.pos ω
    let rsR : RDictState := { rs1 with opCount := 0 }
    have hWF_R : rsR.WF := hWF1
    have hInvR : RDictInv w s.k s.bWord rsR
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) :=
      ⟨hk_eq, hbw_eq, hV.hb_lt, hV.hParams, hWF_R, hins_eq ▸ hFull',
        Nat.zero_le _, by dsimp [rsR, rs1]; omega, liveCardLe_dictEvalPrefix hV.hOps idx (by omega)⟩
    have hHR : RDictHoldsIn w s.D s.k s.bWord isPriv rsR
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) stR.mem :=
      ⟨hInvR, hV.hBound, hV.hPriv, hlistR, hmemR⟩
    obtain ⟨bodyC, oC, stC, cC, rsC, hprocC, hrunC, _, hcC, hHC, hopC, hpresC, _, _⟩ :=
      rdictCoreOp_runsO R hHR (by change 0 < s.k / 2; omega) hfb0' (hV.hOps idx hi) stR.pos ω
    have hds_eq : (dictOpReturnVal (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
        s.ops[idx]).2 = dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1)) :=
      (dictEvalPrefix_take_succ _ _ hi).symm
    dsimp only [dictOpReturnVal] at hds_eq
    rw [hds_eq] at hHC
    have hopC1 : rsC.opCount = 1 := by simpa [rsR] using hopC
    obtain ⟨idx', opCount', memF, posF, cF, rsF, hfpr, hle', hidx', hop_eq', hop_le',
      hcF, hHF, hop_rsF, hstopF, hpresF, _, _, _⟩ :=
      fastPhaseRun_exists R hV (s.k / 2 - 1) (idx + 1) rsC stC.mem stC.pos ω
        (by omega) (by omega) (by omega) hHC
    rw [hopC1] at hfpr
    obtain ⟨mode', memT, posT, cT, htail, hInvT, hcT, hpresT, hdone_m, hreb_m⟩ :=
      phaseTailRun_exists R hV hidx' hHF (fun hlt => by rw [hop_rsF]; exact hstopF hlt) posF ω
    refine ⟨decide (idx' = s.ops.length ∨ opCount' = s.k / 2), mode', memT, posT,
      c1 + cR + cC + 100 + cF + cT,
      .rebuildSucc hi hrun1 hv1 hrunR hprocC hrunC hfpr htail, hInvT, ?_, ?_, ?_,
      fun a ha => (hpresT a ha).trans ((hpresF a ha).trans
        ((hpresC a ha).trans ((hpresR a (by unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at ha; omega)).trans
          (hpres1 a ha))))⟩
    · have hidx_le : idx' - (idx + 1) ≤ s.k / 2 := by omega
      have hcF' : cF ≤ (s.k / 2) * (R.B.opConst + 200) :=
        le_trans hcF (Nat.mul_le_mul_right _ hidx_le)
      have hdiv : s.k / 2 ≤ s.k := Nat.div_le_self s.k 2
      have hhalf_mul : (s.k / 2) * (R.B.opConst + 200) ≤ (R.B.opConst + 200) * s.k := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hdiv
      have hmul_sum :
          tryRebuildCostK R.B * (s.k + 1) + (R.B.opConst + 200) * s.k + (R.B.opConst + 200) +
            11600 * (s.k + 1) =
          (tryRebuildCostK R.B + R.B.opConst + 11800) * (s.k + 1) := by ring
      have hcoef : tryRebuildCostK R.B + R.B.opConst + 11800 ≤ rdictAttemptCostK R.B := by
        unfold rdictAttemptCostK; wr_omega
      have hle_sum : c1 + cR + cC + 100 + cF + cT ≤
          (tryRebuildCostK R.B + R.B.opConst + 11800) * (s.k + 1) := by wr_omega
      exact hle_sum.trans (Nat.mul_le_mul_right _ hcoef)
    · intro hok _
      have hd : idx' = s.ops.length ∨ opCount' = s.k / 2 := decide_eq_true_eq.mp hok
      rcases hd with hlen | hfull
      · rw [hdone_m hlen]; simp only [remPhases]
        have hge : s.k / 2 ≤ s.ops.length - idx + s.k / 2 - 1 := by omega
        exact Nat.div_pos hge (by omega)
      · by_cases hlen : idx' = s.ops.length
        · rw [hdone_m hlen]; simp only [remPhases]
          have hge : s.k / 2 ≤ s.ops.length - idx + s.k / 2 - 1 := by omega
          exact Nat.div_pos hge (by omega)
        · have hlt : idx' < s.ops.length := by omega
          obtain ⟨cnt', hmeq⟩ := hreb_m hlt
          rw [hmeq]; simp only [remPhases]
          have hidx_eq : idx' = idx + s.k / 2 := by omega
          rw [hidx_eq]
          exact (remPhases_sub_step (L := s.ops.length) (idx := idx) hh_pos (by omega)).le
    · by_cases hlen : idx' = s.ops.length
      · rw [hdone_m hlen]; simp [remPhases]
      · have hlt : idx' < s.ops.length := by omega
        obtain ⟨cnt', hmeq⟩ := hreb_m hlt
        rw [hmeq]; simp only [remPhases]
        exact remPhases_mono (by omega)

/-- Every valid session state admits a terminating `RAttemptRun` with cost
`≤ rdictAttemptCostK R.B * (s.k + 1)`, invariant preservation, phase progress, and memory
preservation outside `[s.D, s.D + rdictMemSize s.k)`. -/
theorem attemptRun_exists {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv)
    {st : SessState} (hInv : SessInv w isPriv s st) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ ok mode' mem' pos' c,
      RAttemptRun R isPriv s ω st.1 st.2 pos ok mode' mem' pos' c ∧
      SessInv w isPriv s (mode', mem') ∧
      c ≤ rdictAttemptCostK R.B * (s.k + 1) ∧
      (ok = true → st.1 ≠ .done → remPhases s mode' + 1 ≤ remPhases s st.1) ∧
      remPhases s mode' ≤ remPhases s st.1 ∧
      (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → mem' a = st.2 a) := by
  rcases st with ⟨mode, mem⟩
  cases mode with
  | done =>
    exact ⟨true, .done, mem, pos, 0, .done, hInv, Nat.zero_le _,
      fun _ hne => absurd rfl hne, le_rfl, fun _ _ => rfl⟩
  | initWait => exact attemptRun_exists_initWait R hV hInv pos ω
  | rebuildWait idx cnt => exact attemptRun_exists_rebuildWait R hV hInv pos ω

/-- Valid session state carrying `SessInv`, so every tape `ω` has a unique terminating attempt. -/
abbrev ValidSessState (w : ℕ) (isPriv : ℕ → Bool) (s : RDictSession) :=
  {st : SessState // SessInv w isPriv s st}

/-- Deterministic next-state function for one attempt on a valid session state and fresh tape `ω`
(starting at `pos = 0`). -/
noncomputable def rdictAttemptStep {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {s : RDictSession} (hV : s.Valid w isPriv)
    (st : ValidSessState w isPriv s) (ω : ℕ → Bool) :
    ℕ × Bool × ValidSessState w isPriv s :=
  let h := attemptRun_exists R hV st.2 0 ω
  let ok := Classical.choose h
  let h1 := Classical.choose_spec h
  let mode' := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let mem' := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let pos' := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let hspec := Classical.choose_spec h4
  (pos', ok, ⟨(mode', mem'), hspec.2.1⟩)

theorem rdictAttemptStep_spec {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {s : RDictSession} (hV : s.Valid w isPriv)
    (st : ValidSessState w isPriv s) (ω : ℕ → Bool) :
    let (pos', ok, st') := rdictAttemptStep R hV st ω
    ∃ c,
      RAttemptRun R isPriv s ω st.1.1 st.1.2 0 ok st'.1.1 st'.1.2 pos' c ∧
      c ≤ rdictAttemptCostK R.B * (s.k + 1) ∧
      (ok = true → st.1.1 ≠ .done → remPhases s st'.1.1 + 1 ≤ remPhases s st.1.1) ∧
      remPhases s st'.1.1 ≤ remPhases s st.1.1 ∧
      (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → st'.1.2 a = st.1.2 a) := by
  dsimp only [rdictAttemptStep]
  let h := attemptRun_exists R hV st.2 0 ω
  let h4 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec h)))
  let c := Classical.choose h4
  have hspec := Classical.choose_spec h4
  exact ⟨c, hspec.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

theorem rdictAttemptStep_eq_of_run {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {s : RDictSession} (hV : s.Valid w isPriv)
    {st : ValidSessState w isPriv s} {ω : ℕ → Bool}
    {ok : Bool} {mode' : SessMode} {mem' : ℕ → ℕ} {pos' c : ℕ}
    (hrun : RAttemptRun R isPriv s ω st.1.1 st.1.2 0 ok mode' mem' pos' c) :
    (rdictAttemptStep R hV st ω).1 = pos' ∧
    (rdictAttemptStep R hV st ω).2.1 = ok ∧
    (rdictAttemptStep R hV st ω).2.2.1 = (mode', mem') := by
  obtain ⟨c0, hrun0, _⟩ := rdictAttemptStep_spec R hV st ω
  obtain ⟨hok, hmode, hmem, hpos, _⟩ := hrun0.det hrun
  exact ⟨hpos, hok, Prod.ext hmode hmem⟩

/-- `AdaptiveAttempts` machine (`Vizing/Dict/Restart.lean`) for a single restarting-dictionary
session `s`. -/
noncomputable def rdictAdaptiveAttempts {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {s : RDictSession} (hV : s.Valid w isPriv) :
    AdaptiveAttempts (ValidSessState w isPriv s) where
  step := rdictAttemptStep R hV
  prefix_det := by
    intro st ω ω' q res hω heq
    injection hω with hstep
    obtain ⟨c0, hrun0, _⟩ := rdictAttemptStep_spec R hV st ω
    have hq : (rdictAttemptStep R hV st ω).1 = q := congrArg Prod.fst hstep
    have hres : (rdictAttemptStep R hV st ω).2 = res := congrArg Prod.snd hstep
    have hrun' : RAttemptRun R isPriv s ω' st.1.1 st.1.2 0
        (rdictAttemptStep R hV st ω).2.1
        (rdictAttemptStep R hV st ω).2.2.1.1
        (rdictAttemptStep R hV st ω).2.2.1.2
        (rdictAttemptStep R hV st ω).1 c0 :=
      hrun0.congr_bits fun i _ hi => heq i (hq ▸ hi)
    obtain ⟨h1, h2, h3⟩ := rdictAttemptStep_eq_of_run R hV hrun'
    apply congrArg some
    refine Prod.ext (h1.trans hq) (Prod.ext (h2.trans (congrArg Prod.fst hres)) ?_)
    exact Subtype.ext (h3.trans (congrArg (fun x => x.2.1) hres))

/-- **Single-attempt failure bound (`rdict_one_attempt`)**: From any valid session state, one
attempt of the restarting dictionary wrapper fails (`ok = false`) with probability `0` in small
mode (`s.k < K0`) and at most `H56.C_fail / s.k ^ 7` in general, consuming `DictProp56Hyp`
(Proposition 5.6) as a hypothesis. -/
theorem rdict_one_attempt {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {s : RDictSession} (hV : s.Valid w isPriv)
    (st : ValidSessState w isPriv s) :
    coins {ω | ((rdictAdaptiveAttempts R hV).step st ω).2.1 = false} ≤
      if s.k < K0 then 0 else (H56.C_fail : ENNReal) / (s.k : ENNReal) ^ 7 := by
  rcases st with ⟨⟨mode, mem⟩, hInv⟩
  have hk1 : 1 ≤ s.k := by have := hV.hParams.1; omega
  have hk2 : 2 ≤ s.k := hV.hParams.1
  have hbuf_bd : s.D + roffBuf + dictMemSize s.k ≤ 2 ^ w := by
    have := hV.hBound; unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at this; omega
  have hout_lt : s.D + 3 < 2 ^ w := by
    have := hV.hBound; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at this; omega
  have hout_disj : s.D + 3 < s.D + roffBuf ∨ s.D + roffBuf + dictMemSize s.k ≤ s.D + 3 :=
    Or.inl (by unfold roffBuf RDICT_HDR_SIZE; omega)
  cases mode with
  | done =>
    have hemp : {ω | ((rdictAdaptiveAttempts R hV).step ⟨(.done, mem), hInv⟩ ω).2.1 = false} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h := (rdictAttemptStep_eq_of_run R hV (st := ⟨(.done, mem), hInv⟩) (ω := ω) .done).2.1
      change (rdictAttemptStep R hV ⟨(.done, mem), hInv⟩ ω).2.1 ≠ false
      rw [h]; decide
    rw [hemp, measure_empty]; exact bot_le
  | initWait =>
    obtain ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩ := hInv
    let phaseOps : List DictOp := s.ops.take (s.k / 2)
    have hphase_len : phaseOps.length ≤ s.k := by
      have : phaseOps.length ≤ s.k / 2 := List.length_take_le _ _; omega
    have hphase_ok : ∀ op ∈ phaseOps, DictOpWordsOk w op := fun op hop =>
      dictOpWordsOk_of_mem_drop_take hV.hOps (idx := 0) (n := s.k / 2) (by simpa [phaseOps] using hop)
    have hbuf0_fn : ∀ a, s.D + roffBuf ≤ a → a < s.D + roffBuf + dictMemSize s.k → mem a = 0 := by
      intro a ha1 ha2
      have hi : a - (s.D + roffBuf) < (List.replicate (dictMemSize s.k) 0).length := by
        simp; omega
      have h1 := hbuf0 (a - (s.D + roffBuf)) hi
      rw [show s.D + roffBuf + (a - (s.D + roffBuf)) = a by omega, List.getElem_replicate] at h1
      exact h1
    -- Helper: if `rdictTryCreate` returns 1 and `FastPhaseRun` completes, `step` returns `true`.
    have hok_of_stay_or_small : ∀ (ω : ℕ → Bool),
        (s.k < K0 ∨ DictAttemptStaysFast w p R.fCreate R.fLookup R.fDelete R.fInsert
          s.k s.bWord (s.D + roffBuf) (s.D + 3) phaseOps mem 0 ω) →
        ((rdictAdaptiveAttempts R hV).step ⟨(.initWait, mem), ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩⟩ ω).2.1 = true := by
      intro ω hor
      obtain ⟨c0, hrun0, _⟩ := rdictAttemptStep_spec R hV
        ⟨(.initWait, mem), ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩⟩ ω
      obtain ⟨o1, st1, c1, hrun1, hv01, _, hpres1, hmem1, _, hsucc1⟩ :=
        rdictTryCreate_runsO R hV.hParams hV.hb_lt hV.hBound hV.hPriv hbuf0 hmem_w 0 ω
      have hv1 : o1.value = 1 := by
        rcases hor with hsm | hst
        · exact rdictTryCreate_small_eq_one R hsm hV.hParams hV.hb_lt hV.hBound hV.hPriv hbuf0 hmem_w hrun1
        · exact (rdictTryCreate_stayFast R hV.hBound hrun1 hst).1
      obtain ⟨ms, hFull, hfb0, hpl0, hms_at⟩ := hsucc1 hv1
      let rs0 : RDictState :=
        ⟨s.k, s.bWord, 0, 0, ms, List.replicate s.k 0, List.replicate s.k 0, List.replicate s.k 0⟩
      have hWF0 : rs0.WF := ⟨hFull.1.hwf, by simp [rs0], by simp [rs0], by simp [rs0]⟩
      have hInv0 : RDictInv w s.k s.bWord rs0 Vizing.Dict.DictState.empty :=
        ⟨rfl, rfl, hV.hb_lt, hV.hParams, hWF0, hFull, Nat.zero_le _, by dsimp [rs0]; omega,
          liveCardLe_empty _⟩
      have hList0 : ListAt st1.mem s.D (rs0.toList s.D) := by
        refine rdict_listAt_of_sections rfl hWF0 ?_ hms_at ?_ ?_ ?_
        · intro i hi
          have hi16 : i < 16 := by simpa [RDictState.hdrList_length, RDICT_HDR_SIZE] using hi
          rw [hpres1 (s.D + i) (Or.inl (by unfold roffBuf RDICT_HDR_SIZE; omega))]
          exact hhdr i hi
        · intro i hi
          rw [hpres1 (s.D + roffK1 s.k + i) (Or.inr (by unfold roffBuf roffK1; omega))]
          exact ho10 i hi
        · intro i hi
          rw [hpres1 (s.D + roffK2 s.k + i) (Or.inr (by unfold roffBuf roffK2; omega))]
          exact ho20 i hi
        · intro i hi
          rw [hpres1 (s.D + roffV s.k + i) (Or.inr (by unfold roffBuf roffV; omega))]
          exact hov0 i hi
      have hH0 : RDictHoldsIn w s.D s.k s.bWord isPriv rs0
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take 0)) st1.mem :=
        ⟨hInv0, hV.hBound, hV.hPriv, hList0, hmem1⟩
      obtain ⟨idx', opCount', memF, posF, cF, rsF, hfpr, _, hidx', _, _, _, _, _, _, _,
        hsmallF, hstayF, _⟩ :=
        fastPhaseRun_exists R hV (s.k / 2) 0 rs0 st1.mem st1.pos ω (Nat.zero_le _) (Nat.zero_le _)
          (by simp [rs0]) hH0
      have hcomp : idx' = s.ops.length ∨ opCount' = s.k / 2 := by
        rcases hor with hsm | hst
        · exact hsmallF hsm hfb0
        · have hstay_ops := (rdictTryCreate_stayFast R hV.hBound hrun1 hst).2
          exact hstayF (by simpa [phaseOps, rs0] using hstay_ops) hfb0
      have hok_gen : ∀ {ok0 m0 mem0 pos0 c0},
          RAttemptRun R isPriv s ω .initWait mem 0 ok0 m0 mem0 pos0 c0 → ok0 = true := by
        intro ok0 m0 mem0 pos0 c0 hrun0'
        cases hrun0' with
        | initFail hrun0_1 hv0 =>
          obtain ⟨rfl, _, _, _⟩ := hrun0_1.det hrun1
          rw [hv0] at hv1; cases hv1
        | initSucc hrun0_1 _ hfpr0 _ =>
          obtain ⟨_, rfl, _, _⟩ := hrun0_1.det hrun1
          obtain ⟨rfl, rfl, _, _, _⟩ := hfpr0.det hfpr
          exact decide_eq_true hcomp
      exact hok_gen hrun0
    by_cases hsm : s.k < K0
    · simp only [hsm, ↓reduceIte]
      have hemp : {ω | ((rdictAdaptiveAttempts R hV).step
          ⟨(.initWait, mem), ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩⟩ ω).2.1 = false} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hok_of_stay_or_small ω (Or.inl hsm)]; decide
      rw [hemp, measure_empty]
    · simp only [hsm, ↓reduceIte]
      have hsub : {ω | ((rdictAdaptiveAttempts R hV).step
          ⟨(.initWait, mem), ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩⟩ ω).2.1 = false} ⊆
          {ω | ¬ H56.DictGood s.k s.bWord phaseOps ω} := by
        intro ω hω hgood
        simp only [Set.mem_ofPred_eq] at hω
        have hstay := H56.dictGood_staysFast s.k s.bWord (s.D + roffBuf) (s.D + 3) phaseOps
          mem 0 ω hk1 hV.hParams.2.1 hV.hParams.dictMemSize_lt hbuf_bd hout_lt hout_disj
          hV.hParams.2.2.2 hV.hb_lt hphase_len hphase_ok hbuf0_fn hmem_w (by simpa using hgood)
        rw [hok_of_stay_or_small ω (Or.inr hstay)] at hω; cases hω
      exact (measure_mono hsub).trans
        (H56.dictGood_prob s.k s.bWord phaseOps hk1 hV.hParams.2.1 hV.hParams.dictMemSize_lt
          hV.hParams.2.2.2 hphase_len hphase_ok)
  | rebuildWait idx cnt =>
    obtain ⟨hi, hcnt_le, rs, es, hlen_es, hk_eq, hbw_eq, hWF, hins_eq,
      ho1, ho2, hov, hList, hmem_w⟩ := hInv
    have hInv_orig : RebuildWaitInv w s idx cnt mem :=
      ⟨hi, hcnt_le, rs, es, hlen_es, hk_eq, hbw_eq, hWF, hins_eq, ho1, ho2, hov, hList, hmem_w⟩
    let phaseOps : List DictOp := (s.ops.drop idx).take (s.k / 2)
    let allOps : List DictOp := es.map (fun e => DictOp.insert e.1 e.2.1 e.2.2) ++ phaseOps
    have hall_len : allOps.length ≤ s.k := by
      simp only [allOps, List.length_append, List.length_map]
      have hp : phaseOps.length ≤ s.k / 2 := List.length_take_le _ _
      omega
    have hall_ok : ∀ op ∈ allOps, DictOpWordsOk w op := by
      intro op hop
      rcases List.mem_append.mp hop with hm_es | hm_ph
      · obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hm_es
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he_mem
        have hsec := rdict_toList_sections hk_eq hWF hList
        have hj_k : j < s.k := by omega
        have h1 : es[j].1 = mem (s.D + roffK1 s.k + j) := by
          have := hsec.2.2.1 j (by rw [hWF.2.1, hk_eq]; exact hj_k)
          have ht : (rs.o1.take es.length)[j]'(by simp; rw [hWF.2.1, hk_eq]; omega) =
              (es.map (·.1))[j]'(by simp; exact hj) := by simp only [ho1]
          simp only [List.getElem_take, List.getElem_map] at ht
          rw [← ht, this]
        have h2 : es[j].2.1 = mem (s.D + roffK2 s.k + j) := by
          have := hsec.2.2.2.1 j (by rw [hWF.2.2.1, hk_eq]; exact hj_k)
          have ht : (rs.o2.take es.length)[j]'(by simp; rw [hWF.2.2.1, hk_eq]; omega) =
              (es.map (·.2.1))[j]'(by simp; exact hj) := by simp only [ho2]
          simp only [List.getElem_take, List.getElem_map] at ht
          rw [← ht, this]
        have h3 : es[j].2.2 = mem (s.D + roffV s.k + j) := by
          have := hsec.2.2.2.2 j (by rw [hWF.2.2.2, hk_eq]; exact hj_k)
          have ht : (rs.ov.take es.length)[j]'(by simp; rw [hWF.2.2.2, hk_eq]; omega) =
              (es.map (·.2.2))[j]'(by simp; exact hj) := by simp only [hov]
          simp only [List.getElem_take, List.getElem_map] at ht
          rw [← ht, this]
        exact ⟨h1 ▸ hmem_w _, h2 ▸ hmem_w _, h3 ▸ hmem_w _⟩
      · exact dictOpWordsOk_of_mem_drop_take hV.hOps hm_ph
    have hphase_cons : phaseOps = s.ops[idx] :: (s.ops.drop (idx + 1)).take (s.k / 2 - 1) := by
      have hsucc : s.k / 2 = (s.k / 2 - 1) + 1 := by omega
      dsimp only [phaseOps]
      conv_lhs => rw [hsucc, List.drop_eq_getElem_cons hi, List.take_succ_cons]
    -- Helper: from `s.k < K0` or `DictAttemptStaysFast` after Stage 1 (`fClear`), `step` returns `true`.
    have hok_of_stage2 : ∀ (ω : ℕ → Bool),
        (∀ bodyClr oClr stClr cClr,
          p.procs[R.fClear]? = some bodyClr →
          RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyClr
            (startState [s.D + roffBuf, s.k] mem 0) () oClr stClr () cClr →
          s.k < K0 ∨ DictAttemptStaysFast w p R.fCreate R.fLookup R.fDelete R.fInsert
            s.k s.bWord (s.D + roffBuf) (s.D + 3) allOps stClr.mem stClr.pos ω) →
        ((rdictAdaptiveAttempts R hV).step ⟨(.rebuildWait idx cnt, mem), hInv_orig⟩ ω).2.1 = true := by
      intro ω hcond
      obtain ⟨c0, hrun0, _⟩ := rdictAttemptStep_spec R hV ⟨(.rebuildWait idx cnt, mem), hInv_orig⟩ ω
      obtain ⟨o1, st1, c1, ms', hrun1, hv01, _, hwf', hlist1, _, hmem1, hsucc1⟩ :=
        rdictTryRebuild_runsO R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
          (by omega) ho1 ho2 hov hList hmem_w 0 ω
      obtain ⟨bodyClr, oClr, stClr, cClr, hprocClr, hrunClr, _, _, hsm_v1, hstay_v1⟩ :=
        rdictTryRebuild_stage1_stage2 R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
          (by omega) ho1 ho2 hov hList hmem_w hrun1
      have hor := hcond bodyClr oClr stClr cClr hprocClr hrunClr
      have hv1 : o1.value = 1 := by
        rcases hor with hsm | hst
        · exact hsm_v1 hsm
        · exact (hstay_v1 phaseOps hst).1
      obtain ⟨hFull', hfb0', hpl'⟩ := hsucc1 hv1
      let rs1 : RDictState := { rs with ms := ms' }
      have hWF1 : rs1.WF := ⟨hk_eq ▸ hwf', hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩
      obtain ⟨oR, stR, cR, hrunR, hposR, _, hlistR, hpresR, hmemR⟩ :=
        rdictResetOpCount_runsO R (rs := rs1) hk_eq (by have := hV.hParams.2.1; omega)
          hWF1 hV.hBound hV.hPriv hlist1 hmem1 st1.pos ω
      let rsR : RDictState := { rs1 with opCount := 0 }
      have hInvR : RDictInv w s.k s.bWord rsR
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) :=
        ⟨hk_eq, hbw_eq, hV.hb_lt, hV.hParams, hWF1, hins_eq ▸ hFull',
          Nat.zero_le _, by dsimp [rsR, rs1]; omega, liveCardLe_dictEvalPrefix hV.hOps idx (by omega)⟩
      have hHR : RDictHoldsIn w s.D s.k s.bWord isPriv rsR
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) stR.mem :=
        ⟨hInvR, hV.hBound, hV.hPriv, hlistR, hmemR⟩
      obtain ⟨bodyC, oC, stC, cC, rsC, hprocC, hrunC, _, _, hHC, hopC, _, hsmallC, hstayC⟩ :=
        rdictCoreOp_runsO R hHR (by change 0 < s.k / 2; omega) hfb0' (hV.hOps idx hi) stR.pos ω
      have hds_eq : (dictOpReturnVal (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
          s.ops[idx]).2 = dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1)) :=
        (dictEvalPrefix_take_succ _ _ hi).symm
      dsimp only [dictOpReturnVal] at hds_eq
      rw [hds_eq] at hHC
      have hopC1 : rsC.opCount = 1 := by simpa [rsR] using hopC
      obtain ⟨idx', opCount', memF, posF, cF, rsF, hfpr, _, _, _, _, _, _, _, _, _,
        hsmallF, hstayF, _⟩ :=
        fastPhaseRun_exists R hV (s.k / 2 - 1) (idx + 1) rsC stC.mem stC.pos ω
          (by omega) (by omega) (by omega) hHC
      rw [hopC1] at hfpr
      have hcomp : idx' = s.ops.length ∨ opCount' = s.k / 2 := by
        rcases hor with hsm | hst
        · exact hsmallF hsm (hsmallC hsm)
        · have hstay_ph := (hstay_v1 phaseOps hst).2
          have hstay_R : DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω s.k
              (s.D + roffBuf) (s.D + 3) phaseOps stR.mem stR.pos := by
            rw [hposR]
            refine dictOpsStayFast_congr_mem (fun a ha => hpresR a ?_) hstay_ph
            intro heq; subst heq
            simp only [dictBufPriv, Bool.or_eq_true, decide_eq_true_eq] at ha
            unfold roffBuf RDICT_HDR_SIZE at ha; omega
          rw [hphase_cons] at hstay_R
          obtain ⟨hfbC, hstay_rest⟩ := hstayC _ hstay_R
          exact hstayF (by rw [hopC1]; exact hstay_rest) hfbC
      rw [hlen_es] at hrun1
      have hok_gen : ∀ {ok0 m0 mem0 pos0 c0},
          RAttemptRun R isPriv s ω (.rebuildWait idx cnt) mem 0 ok0 m0 mem0 pos0 c0 → ok0 = true := by
        intro ok0 m0 mem0 pos0 c0 hrun0'
        cases hrun0' with
        | rebuildFail hrun0_1 hv0 =>
          obtain ⟨rfl, _, _, _⟩ := hrun0_1.det hrun1
          rw [hv0] at hv1; cases hv1
        | rebuildSucc _ hrun0_1 _ hR0 hproc0 hC0 hfpr0 _ =>
          obtain ⟨_, rfl, _, _⟩ := hrun0_1.det hrun1
          obtain ⟨_, rfl, _, _⟩ := hR0.det hrunR
          have hb := Option.some.inj (hproc0.symm.trans hprocC)
          subst hb
          obtain ⟨_, rfl, _, _⟩ := hC0.det hrunC
          obtain ⟨rfl, rfl, _, _, _⟩ := hfpr0.det hfpr
          exact decide_eq_true hcomp
      exact hok_gen hrun0
    by_cases hsm : s.k < K0
    · simp only [hsm, ↓reduceIte]
      have hemp : {ω | ((rdictAdaptiveAttempts R hV).step
          ⟨(.rebuildWait idx cnt, mem), hInv_orig⟩ ω).2.1 = false} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hok_of_stage2 ω (fun _ _ _ _ _ _ => Or.inl hsm)]; decide
      rw [hemp, measure_empty]
    · simp only [hsm, ↓reduceIte]
      obtain ⟨bodyClr₀, hpClr₀⟩ : ∃ b, p.procs[R.fClear]? = some b := by
        obtain ⟨o1, st1, c1, ms', hrun1, _⟩ :=
          rdictTryRebuild_runsO R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
            (by omega) ho1 ho2 hov hList hmem_w 0 (fun _ => false)
        obtain ⟨b, _, _, _, hpC, _⟩ :=
          rdictTryRebuild_stage1_stage2 R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
            (by omega) ho1 ho2 hov hList hmem_w hrun1
        exact ⟨b, hpC⟩
      have hclr_ex : ∀ ω : ℕ → Bool, ∃ oClr stClr cClr,
          RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyClr₀
            (startState [s.D + roffBuf, s.k] mem 0) () oClr stClr () cClr ∧
          (∀ a, s.D + roffBuf ≤ a → a < s.D + roffBuf + dictMemSize s.k → stClr.mem a = 0) ∧
          (∀ a, stClr.mem a < 2 ^ w) := by
        intro ω
        obtain ⟨o1, st1, c1, ms', hrun1, _⟩ :=
          rdictTryRebuild_runsO R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
            (by omega) ho1 ho2 hov hList hmem_w 0 ω
        obtain ⟨b, oClr, stClr, cClr, hpC, hrC, hzC, hmC, _⟩ :=
          rdictTryRebuild_stage1_stage2 R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
            (by omega) ho1 ho2 hov hList hmem_w hrun1
        rw [hpClr₀] at hpC; injection hpC with hbeq; subst hbeq
        exact ⟨oClr, stClr, cClr, hrC, hzC, hmC⟩
      let τ_clr : (ℕ → Bool) → Option (ℕ × Unit) := fun ω =>
        let h := hclr_ex ω
        let h1 := Classical.choose_spec h
        let stClr := Classical.choose h1
        some (stClr.pos, ())
      have hτ_det : PrefixDetermined τ_clr := by
        intro ω ω' q u hω heq
        simp only [τ_clr, Option.some.injEq, Prod.mk.injEq] at hω ⊢
        obtain ⟨hq, _⟩ := hω
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hclr_ex ω)))
        have hspec' := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hclr_ex ω')))
        have hrun_ω' := hspec.1.congr_bits (ω' := ω') fun i _ hi => heq i (hq ▸ hi)
        obtain ⟨_, hst_eq, _, _⟩ := hspec'.1.det hrun_ω'
        exact ⟨by rw [hst_eq, hq], trivial⟩
      have hsub : {ω | ((rdictAdaptiveAttempts R hV).step
          ⟨(.rebuildWait idx cnt, mem), hInv_orig⟩ ω).2.1 = false} ⊆
          {ω | ∃ q u, τ_clr ω = some (q, u) ∧
            (fun i => ω (q + i)) ∈ {ω' | ¬ H56.DictGood s.k s.bWord allOps ω'}} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        let h := hclr_ex ω
        let h1 := Classical.choose_spec h
        let stClr := Classical.choose h1
        let h2 := Classical.choose_spec h1
        have hspec := Classical.choose_spec h2
        refine ⟨stClr.pos, (), rfl, fun hgood => ?_⟩
        have hstay_fn : ∀ bodyClr₂ oClr₂ stClr₂ cClr₂,
            p.procs[R.fClear]? = some bodyClr₂ →
            RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyClr₂
              (startState [s.D + roffBuf, s.k] mem 0) () oClr₂ stClr₂ () cClr₂ →
            s.k < K0 ∨ DictAttemptStaysFast w p R.fCreate R.fLookup R.fDelete R.fInsert
              s.k s.bWord (s.D + roffBuf) (s.D + 3) allOps stClr₂.mem stClr₂.pos ω := by
          intro bodyClr₂ oClr₂ stClr₂ cClr₂ hp₂ hr₂
          rw [hpClr₀] at hp₂; injection hp₂ with hbeq; subst hbeq
          obtain ⟨_, hst_eq, _, _⟩ := hr₂.det hspec.1
          rw [hst_eq]
          exact Or.inr (H56.dictGood_staysFast s.k s.bWord (s.D + roffBuf) (s.D + 3) allOps
            stClr.mem stClr.pos ω hk1 hV.hParams.2.1 hV.hParams.dictMemSize_lt hbuf_bd hout_lt
            hout_disj hV.hParams.2.2.2 hV.hb_lt hall_len hall_ok hspec.2.1 hspec.2.2 hgood)
        rw [hok_of_stage2 ω hstay_fn] at hω; cases hω
      exact (measure_mono hsub).trans
        (coins_fresh_bits_shift τ_clr hτ_det _ fun _ _ _ _ =>
          H56.dictGood_prob s.k s.bWord allOps hk1 hV.hParams.2.1 hV.hParams.dictMemSize_lt
            hV.hParams.2.2.2 hall_len hall_ok)

/-- Corollary in the `min (1 / 8) (C_fail / k ^ 7)` form expected by `Vizing/Dict/Restart.lean`,
whenever `s.k < K0` (small mode, failure probability `0`) or `8 * H56.C_fail ≤ s.k ^ 7`
(`k ≥ k_min`). -/
theorem rdict_one_attempt_min_bound {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {s : RDictSession} (hV : s.Valid w isPriv)
    (hk_min : s.k < K0 ∨ 8 * H56.C_fail ≤ s.k ^ 7)
    (st : ValidSessState w isPriv s) :
    coins {ω | ((rdictAdaptiveAttempts R hV).step st ω).2.1 = false} ≤
      min ((8 : ENNReal)⁻¹) ((H56.C_fail : ENNReal) / (s.k : ENNReal) ^ 7) := by
  have h1 := rdict_one_attempt R H56 hV st
  by_cases hsm : s.k < K0
  · simp only [hsm, ↓reduceIte] at h1
    exact h1.trans bot_le
  · simp only [hsm, ↓reduceIte] at h1
    have h8 : 8 * H56.C_fail ≤ s.k ^ 7 := hk_min.resolve_left hsm
    have hk_pos : 0 < s.k := by have := hV.hParams.1; omega
    have hle8 : (H56.C_fail : ENNReal) / (s.k : ENNReal) ^ 7 ≤ (8 : ENNReal)⁻¹ := by
      have hk7_ne0 : (s.k : ENNReal) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr (by omega))
      have hk7_netop : (s.k : ENNReal) ^ 7 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top s.k)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hk7_ne0) (Or.inl hk7_netop),
        mul_comm (8 : ENNReal)⁻¹, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [mul_comm]
      exact_mod_cast h8
    exact le_min (h1.trans hle8) h1

end Vizing.DictWrap
