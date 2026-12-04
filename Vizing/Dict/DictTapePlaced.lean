module

public import Vizing.Dict.DictTransfer

/-!
# Program-independent exact-tape theorems for `dictModules` operations and worker (`DictTapePlaced`)

Transfers the `DictTape.lean` operation, worker, and `Meets` theorems from the standalone linked
program `dictProgram` to any enclosing program `p` and index map `idx` placing `dictModules`
(`∀ m ∈ dictModules, m.Placed p idx`), in both plain `Runs` (`*_of_placed`) and private-memory
`RunsO (Oracle.priv forbid)` (`*_of_runsO_priv`) forms:

1. Per-procedure `Runs` and `RunsO (Oracle.priv forbid)` transfer for `dictCreate`, `dictLookup`,
   `dictDelete`, `dictInsert`, `dictInsertNewFast`, `dictClear`, and `dictEnum`.
2. `Meets` transfer (`dictModules_meets_iff`, `dictRunOps_meets_of_placed`).
3. Deterministic tape-position preservation for `dictLookup`, `dictDelete`, `dictClear`, and
   `dictEnum`.
4. Exact-tape theorems for `randBits`, `dictDrawA1A2`, `pickSecParams`, `bgStepPick`, and `bgStep`.

See `Vizing/Dict/DictCreateTapePlaced.lean` for `samplePolyCoeff`, `samplePolyCoeffs`,
`testPrimeCand`, `tryPrimeCand`, `findPrime`, `dictCreateBig`, and `dictCreate`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing

namespace Vizing.Dict

/-! ### 1. Per-procedure run transfer for top-level dictionary operations -/

theorem dictCreate_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (dictCreate (idx "dictCreateBig")) st o st' c ↔
      Runs w dictProgram ω (dictCreate (dictIdx "dictCreateBig")) st o st' c :=
  dictModules_runs_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictCreate") (b := fun i => dictCreate (i "dictCreateBig")) (by simp [dictOps1Mod])

theorem dictCreate_runsO_priv_iff_of_placed {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    RunsO (Oracle.priv forbid) w p ω (dictCreate (idx "dictCreateBig")) st () o st' () c ↔
      RunsO (Oracle.priv forbid) w dictProgram ω (dictCreate (dictIdx "dictCreateBig")) st () o st' () c :=
  dictModules_runsO_priv_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictCreate") (b := fun i => dictCreate (i "dictCreateBig")) (by simp [dictOps1Mod])

theorem dictCreate_runsO_priv_to_dictProgram_runs {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictCreate (idx "dictCreateBig")) st () o st' () c) :
    Runs w dictProgram ω (dictCreate (dictIdx "dictCreateBig")) st o st' c :=
  (dictCreate_runs_iff_of_placed hplaced).mp (runsO_priv_to_runs hrun)

theorem dictLookup_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (dictLookup (idx "dictFindEntry")) st o st' c ↔
      Runs w dictProgram ω (dictLookup (dictIdx "dictFindEntry")) st o st' c :=
  dictModules_runs_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictLookup") (b := fun i => dictLookup (i "dictFindEntry")) (by simp [dictOps1Mod])

theorem dictLookup_runsO_priv_iff_of_placed {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    RunsO (Oracle.priv forbid) w p ω (dictLookup (idx "dictFindEntry")) st () o st' () c ↔
      RunsO (Oracle.priv forbid) w dictProgram ω (dictLookup (dictIdx "dictFindEntry")) st () o st' () c :=
  dictModules_runsO_priv_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictLookup") (b := fun i => dictLookup (i "dictFindEntry")) (by simp [dictOps1Mod])

theorem dictLookup_runsO_priv_to_dictProgram_runs {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictLookup (idx "dictFindEntry")) st () o st' () c) :
    Runs w dictProgram ω (dictLookup (dictIdx "dictFindEntry")) st o st' c :=
  (dictLookup_runs_iff_of_placed hplaced).mp (runsO_priv_to_runs hrun)

theorem dictDelete_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (dictDelete (idx "dictFindEntry")) st o st' c ↔
      Runs w dictProgram ω (dictDelete (dictIdx "dictFindEntry")) st o st' c :=
  dictModules_runs_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictDelete") (b := fun i => dictDelete (i "dictFindEntry")) (by simp [dictOps1Mod])

theorem dictDelete_runsO_priv_iff_of_placed {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    RunsO (Oracle.priv forbid) w p ω (dictDelete (idx "dictFindEntry")) st () o st' () c ↔
      RunsO (Oracle.priv forbid) w dictProgram ω (dictDelete (dictIdx "dictFindEntry")) st () o st' () c :=
  dictModules_runsO_priv_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictDelete") (b := fun i => dictDelete (i "dictFindEntry")) (by simp [dictOps1Mod])

theorem dictDelete_runsO_priv_to_dictProgram_runs {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictDelete (idx "dictFindEntry")) st () o st' () c) :
    Runs w dictProgram ω (dictDelete (dictIdx "dictFindEntry")) st o st' c :=
  (dictDelete_runs_iff_of_placed hplaced).mp (runsO_priv_to_runs hrun)

theorem dictInsert_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast")) st o st' c ↔
      Runs w dictProgram ω (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) st o st' c :=
  dictModules_runs_iff hplaced (m := dictDriverMod) (by simp [dictModules])
    (name := "dictInsert")
    (b := fun i => dictInsert (i "dictFindEntry") (i "dictInsertNewFast")) (by simp [dictDriverMod])

theorem dictInsert_runsO_priv_iff_of_placed {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    RunsO (Oracle.priv forbid) w p ω (dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast"))
        st () o st' () c ↔
      RunsO (Oracle.priv forbid) w dictProgram ω
        (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) st () o st' () c :=
  dictModules_runsO_priv_iff hplaced (m := dictDriverMod) (by simp [dictModules])
    (name := "dictInsert")
    (b := fun i => dictInsert (i "dictFindEntry") (i "dictInsertNewFast")) (by simp [dictDriverMod])

theorem dictInsert_runsO_priv_to_dictProgram_runs {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω
      (dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast")) st () o st' () c) :
    Runs w dictProgram ω (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) st o st' c :=
  (dictInsert_runs_iff_of_placed hplaced).mp (runsO_priv_to_runs hrun)

theorem dictInsertNewFast_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (dictInsertNewFast (idx "evalKeyBuckets") (idx "qTabInsert") (idx "bgStep")) st o st' c ↔
      Runs w dictProgram ω
        (dictInsertNewFast (dictIdx "evalKeyBuckets") (dictIdx "qTabInsert") (dictIdx "bgStep")) st o st' c :=
  dictModules_runs_iff hplaced (m := dictDriverMod) (by simp [dictModules])
    (name := "dictInsertNewFast")
    (b := fun i => dictInsertNewFast (i "evalKeyBuckets") (i "qTabInsert") (i "bgStep"))
    (by simp [dictDriverMod])

theorem dictInsertNewFast_runsO_priv_to_dictProgram_runs {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω
      (dictInsertNewFast (idx "evalKeyBuckets") (idx "qTabInsert") (idx "bgStep")) st () o st' () c) :
    Runs w dictProgram ω
      (dictInsertNewFast (dictIdx "evalKeyBuckets") (dictIdx "qTabInsert") (dictIdx "bgStep")) st o st' c :=
  (dictInsertNewFast_runs_iff_of_placed hplaced).mp (runsO_priv_to_runs hrun)

theorem dictClear_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (dictClear (idx "fill")) st o st' c ↔
      Runs w dictProgram ω (dictClear (dictIdx "fill")) st o st' c :=
  dictModules_runs_iff hplaced (m := dictTableMod) (by simp [dictModules])
    (name := "dictClear") (b := fun i => dictClear (i "fill")) (by simp [dictTableMod])

theorem dictEnum_runs_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω dictEnum st o st' c ↔ Runs w dictProgram ω dictEnum st o st' c :=
  dictModules_runs_iff hplaced (m := dictDriverMod) (by simp [dictModules])
    (name := "dictEnum") (b := fun _ => dictEnum) (by simp [dictDriverMod])

/-! ### 2. `Meets` transfer for any procedure of `dictModules` -/

/-- `Meets` equivalence between `idx name` in any placing program `p` and `dictIdx name` in
`dictProgram`, for every procedure `(name, b)` of every module `m ∈ dictModules`. -/
theorem dictModules_meets_iff {α : Type*} {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    {S : Spec α} :
    Meets w p (idx name) S ↔ Meets w dictProgram (dictIdx name) S := by
  have hp : p.procs[idx name]? = some (b idx) := (hplaced m hm).get hb
  have hd : dictProgram.procs[dictIdx name]? = some (b dictIdx) :=
    (link_placed dictModules_nodup hm).get hb
  constructor
  · rintro ⟨body, hproc, htri⟩
    rw [hp, Option.some.injEq] at hproc; subst hproc
    refine ⟨b dictIdx, hd, fun x args st ω h hf c hP hdisj hin hok hw => ?_⟩
    obtain ⟨o, st', k, h', c', hrun, hrest⟩ := htri x args st ω h hf c hP hdisj hin hok hw
    exact ⟨o, st', k, h', c', (dictModules_runs_iff hplaced hm hb).mp hrun, hrest⟩
  · rintro ⟨body, hproc, htri⟩
    rw [hd, Option.some.injEq] at hproc; subst hproc
    refine ⟨b idx, hp, fun x args st ω h hf c hP hdisj hin hok hw => ?_⟩
    obtain ⟨o, st', k, h', c', hrun, hrest⟩ := htri x args st ω h hf c hP hdisj hin hok hw
    exact ⟨o, st', k, h', c', (dictModules_runs_iff hplaced hm hb).mpr hrun, hrest⟩

/-- Unconditional batch driver specification (`dictRunOps_meets`) in any program placing
`dictModules`. -/
theorem dictRunOps_meets_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) (S : DictProgramSpecs w) :
    Meets w p (idx "dictRunOps")
      ((dictRunOpsSpec w).withCost fun x _ =>
        (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (x.1 + 1) ^ 2) :=
  (dictModules_meets_iff hplaced (m := dictDriverMod) (by simp [dictModules])
    (name := "dictRunOps")
    (b := fun i => dictRunOps (i "dictCreate") (i "dictLookup")
      (i "dictDelete") (i "dictInsert") (i "dictClear"))
    (by simp [dictDriverMod])).mpr (dictRunOps_meets S)

/-! ### 3. Deterministic tape-position preservation for top-level operations -/

theorem isDictDet_dictLookup : isDictDet (dictIdx "dictLookup") = true := by decide
theorem isDictDet_dictDelete : isDictDet (dictIdx "dictDelete") = true := by decide
theorem isDictDet_dictClear : isDictDet (dictIdx "dictClear") = true := by decide
theorem isDictDet_dictEnum : isDictDet (dictIdx "dictEnum") = true := by decide
theorem isDictDet_dictFindEntry : isDictDet (dictIdx "dictFindEntry") = true := by decide
theorem isDictDet_dictFindFast : isDictDet (dictIdx "dictFindFast") = true := by decide

theorem dictLookup_pos_eq_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : Runs w p ω (dictLookup (idx "dictFindEntry")) st o st' c) :
    st'.pos = st.pos :=
  dictModules_det_pos_eq hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictLookup") (b := fun i => dictLookup (i "dictFindEntry")) (by simp [dictOps1Mod])
    isDictDet_dictLookup hrun

theorem dictLookup_pos_eq_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictLookup (idx "dictFindEntry")) st () o st' () c) :
    st'.pos = st.pos :=
  dictLookup_pos_eq_of_placed hplaced (runsO_priv_to_runs hrun)

theorem dictDelete_pos_eq_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : Runs w p ω (dictDelete (idx "dictFindEntry")) st o st' c) :
    st'.pos = st.pos :=
  dictModules_det_pos_eq hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictDelete") (b := fun i => dictDelete (i "dictFindEntry")) (by simp [dictOps1Mod])
    isDictDet_dictDelete hrun

theorem dictDelete_pos_eq_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictDelete (idx "dictFindEntry")) st () o st' () c) :
    st'.pos = st.pos :=
  dictDelete_pos_eq_of_placed hplaced (runsO_priv_to_runs hrun)

theorem dictClear_pos_eq_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : Runs w p ω (dictClear (idx "fill")) st o st' c) :
    st'.pos = st.pos :=
  dictModules_det_pos_eq hplaced (m := dictTableMod) (by simp [dictModules])
    (name := "dictClear") (b := fun i => dictClear (i "fill")) (by simp [dictTableMod])
    isDictDet_dictClear hrun

theorem dictEnum_pos_eq_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : Runs w p ω dictEnum st o st' c) :
    st'.pos = st.pos :=
  dictModules_det_pos_eq hplaced (m := dictDriverMod) (by simp [dictModules])
    (name := "dictEnum") (b := fun _ => dictEnum) (by simp [dictDriverMod])
    isDictDet_dictEnum hrun

/-! ### 4. Transferred exact-tape theorems for `randBits`, `dictDrawA1A2`, and background worker -/

/-- Exact-tape characterization of `randBits` in any program placing `dictModules`. -/
theorem randBits_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost dst n b totalBits : ℕ}
    (hregs : st.regs = argRegs [dst, n, b, totalBits])
    (hb1 : 1 ≤ b) (hbw : b < w) (htot : totalBits ≤ b * n)
    (hrun : Runs w p ω (randBits (idx "randLimbs")) st o st' cost) :
    o = .returned 0 ∧ st'.pos = st.pos + n * w ∧
    memSlice st'.mem dst n = randBitsList ω st.pos w b n totalBits ∧
    (∀ a, a < dst ∨ dst + n ≤ a → st'.mem a = st.mem a) := by
  have hrun' : Runs w dictProgram ω (randBits (dictIdx "randLimbs")) st o st' cost :=
    (dictModules_runs_iff hplaced (m := dictRandMod) (by simp [dictModules])
      (name := "randBits") (b := fun i => randBits (i "randLimbs")) (by simp [dictRandMod])).mp hrun
  exact randBits_tape hregs hb1 hbw htot hrun'

theorem randBits_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost dst n b totalBits : ℕ}
    (hregs : st.regs = argRegs [dst, n, b, totalBits])
    (hb1 : 1 ≤ b) (hbw : b < w) (htot : totalBits ≤ b * n)
    (hrun : RunsO (Oracle.priv forbid) w p ω (randBits (idx "randLimbs")) st () o st' () cost) :
    o = .returned 0 ∧ st'.pos = st.pos + n * w ∧
    memSlice st'.mem dst n = randBitsList ω st.pos w b n totalBits ∧
    (∀ a, a < dst ∨ dst + n ≤ a → st'.mem a = st.mem a) :=
  randBits_tape_of_placed hplaced hregs hb1 hbw htot (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `dictDrawA1A2` in any program placing `dictModules`. -/
theorem dictDrawA1A2_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf bWord bk q : ℕ}
    (hregs : st.regs = argRegs [buf, bWord, bk, q])
    (hbk1 : 1 ≤ bk) (hbkw : bk < w) (hbw1 : 1 ≤ bWord) (hbww : bWord < w)
    (h48bk : 48 * bk < 2 ^ w) (h6bw : 6 * bWord < 2 ^ w) (hbuf : buf + OFF_FIXED ≤ 2 ^ w)
    (hrun : Runs w p ω (dictDrawA1A2 (idx "randBits")) st o st' cost) :
    let r := drawA1A2Pure ω st.pos w bWord bk q (memSlice st.mem (buf + 32) 48) (memSlice st.mem (buf + 80) 48)
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    st'.mem (buf + 10) = (if 3 * bWord < q then 1 else 0) ∧
    memSlice st'.mem (buf + 32) 48 = r.1 ∧
    memSlice st'.mem (buf + 80) 48 = r.2.1 ∧
    (∀ a, a ≠ buf + 10 → (a < buf + 32 ∨ buf + 128 ≤ a) → st'.mem a = st.mem a) := by
  have hrun' : Runs w dictProgram ω (dictDrawA1A2 (dictIdx "randBits")) st o st' cost :=
    (dictModules_runs_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
      (name := "dictDrawA1A2") (b := fun i => dictDrawA1A2 (i "randBits")) (by simp [dictOps1Mod])).mp hrun
  exact dictDrawA1A2_tape hregs hbk1 hbkw hbw1 hbww h48bk h6bw hbuf hrun'

theorem dictDrawA1A2_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf bWord bk q : ℕ}
    (hregs : st.regs = argRegs [buf, bWord, bk, q])
    (hbk1 : 1 ≤ bk) (hbkw : bk < w) (hbw1 : 1 ≤ bWord) (hbww : bWord < w)
    (h48bk : 48 * bk < 2 ^ w) (h6bw : 6 * bWord < 2 ^ w) (hbuf : buf + OFF_FIXED ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictDrawA1A2 (idx "randBits")) st () o st' () cost) :
    let r := drawA1A2Pure ω st.pos w bWord bk q (memSlice st.mem (buf + 32) 48) (memSlice st.mem (buf + 80) 48)
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    st'.mem (buf + 10) = (if 3 * bWord < q then 1 else 0) ∧
    memSlice st'.mem (buf + 32) 48 = r.1 ∧
    memSlice st'.mem (buf + 80) 48 = r.2.1 ∧
    (∀ a, a ≠ buf + 10 → (a < buf + 32 ∨ buf + 128 ≤ a) → st'.mem a = st.mem a) :=
  dictDrawA1A2_tape_of_placed hplaced hregs hbk1 hbkw hbw1 hbww h48bk h6bw hbuf
    (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `pickSecParams` in any program placing `dictModules`. -/
theorem pickSecParams_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pg1 pg2 pp pmu ptmp M bk q : ℕ}
    (hregs : st.regs = argRegs [pg1, pg2, pp, pmu, ptmp, M, bk, q])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hbk1 : 1 ≤ bk) (h2bk : 2 * bk ≤ w)
    (hq6 : q + 6 ≤ bk * (2 * M)) (h2M : bk * (2 * M) < 2 ^ w)
    (hps_lim : Limbs bk (memSlice st.mem pp M))
    (hmus_lim : Limbs bk (memSlice st.mem pmu (M + 1)))
    (hP_lo : (2 ^ bk) ^ (M - 1) < Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M))
    (hmu_val : Nat.ofDigits (2 ^ bk) (memSlice st.mem pmu (M + 1)) =
      (2 ^ bk) ^ (2 * M) / Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M))
    (hdisj :
      (pg1 + M ≤ pg2 ∨ pg2 + M ≤ pg1) ∧
      (pg1 + M ≤ pp ∨ pp + M ≤ pg1) ∧
      (pg1 + M ≤ pmu ∨ pmu + (M + 1) ≤ pg1) ∧
      (pg1 + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg1) ∧
      (pg2 + M ≤ pp ∨ pp + M ≤ pg2) ∧
      (pg2 + M ≤ pmu ∨ pmu + (M + 1) ≤ pg2) ∧
      (pg2 + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg2) ∧
      (pp + M ≤ pmu ∨ pmu + (M + 1) ≤ pp) ∧
      (pp + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pp) ∧
      (pmu + (M + 1) ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pmu))
    (haddr : pg1 + M ≤ 2 ^ w ∧ pg2 + M ≤ 2 ^ w ∧ pp + M ≤ 2 ^ w ∧
      pmu + (M + 1) ≤ 2 ^ w ∧ ptmp + (8 * M + 4) ≤ 2 ^ w)
    (hrun : Runs w p ω (pickSecParams (idx "randBits") (idx "barrettReduce")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M)
    let r := pickSecParamsPure ω st.pos w bk q M P
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    Limbs bk (memSlice st'.mem pg1 M) ∧ Limbs bk (memSlice st'.mem pg2 M) ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem pg1 M) = r.1 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem pg2 M) = r.2.1 ∧
    (∀ a, (a < pg1 ∨ pg1 + M ≤ a) → (a < pg2 ∨ pg2 + M ≤ a) →
      (a < ptmp ∨ ptmp + (8 * M + 4) ≤ a) → st'.mem a = st.mem a) := by
  have h2w : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨D⟩ := dictDetSpecs h2w
  have hrun' := (dictModules_runs_iff hplaced (m := dictRehashMod) (by simp [dictModules])
    (name := "pickSecParams") (b := fun i => pickSecParams (i "randBits") (i "barrettReduce"))
    (by simp [dictRehashMod])).mp hrun
  exact pickSecParams_tape D hregs hw hM1 hbk1 h2bk hq6 h2M hps_lim hmus_lim hP_lo hmu_val
    hdisj haddr hrun'

theorem pickSecParams_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pg1 pg2 pp pmu ptmp M bk q : ℕ}
    (hregs : st.regs = argRegs [pg1, pg2, pp, pmu, ptmp, M, bk, q])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hbk1 : 1 ≤ bk) (h2bk : 2 * bk ≤ w)
    (hq6 : q + 6 ≤ bk * (2 * M)) (h2M : bk * (2 * M) < 2 ^ w)
    (hps_lim : Limbs bk (memSlice st.mem pp M))
    (hmus_lim : Limbs bk (memSlice st.mem pmu (M + 1)))
    (hP_lo : (2 ^ bk) ^ (M - 1) < Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M))
    (hmu_val : Nat.ofDigits (2 ^ bk) (memSlice st.mem pmu (M + 1)) =
      (2 ^ bk) ^ (2 * M) / Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M))
    (hdisj :
      (pg1 + M ≤ pg2 ∨ pg2 + M ≤ pg1) ∧
      (pg1 + M ≤ pp ∨ pp + M ≤ pg1) ∧
      (pg1 + M ≤ pmu ∨ pmu + (M + 1) ≤ pg1) ∧
      (pg1 + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg1) ∧
      (pg2 + M ≤ pp ∨ pp + M ≤ pg2) ∧
      (pg2 + M ≤ pmu ∨ pmu + (M + 1) ≤ pg2) ∧
      (pg2 + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg2) ∧
      (pp + M ≤ pmu ∨ pmu + (M + 1) ≤ pp) ∧
      (pp + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pp) ∧
      (pmu + (M + 1) ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pmu))
    (haddr : pg1 + M ≤ 2 ^ w ∧ pg2 + M ≤ 2 ^ w ∧ pp + M ≤ 2 ^ w ∧
      pmu + (M + 1) ≤ 2 ^ w ∧ ptmp + (8 * M + 4) ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv forbid) w p ω (pickSecParams (idx "randBits") (idx "barrettReduce"))
      st () o st' () cost) :
    let P := Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M)
    let r := pickSecParamsPure ω st.pos w bk q M P
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    Limbs bk (memSlice st'.mem pg1 M) ∧ Limbs bk (memSlice st'.mem pg2 M) ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem pg1 M) = r.1 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem pg2 M) = r.2.1 ∧
    (∀ a, (a < pg1 ∨ pg1 + M ≤ a) → (a < pg2 ∨ pg2 + M ≤ a) →
      (a < ptmp ∨ ptmp + (8 * M + 4) ≤ a) → st'.mem a = st.mem a) :=
  pickSecParams_tape_of_placed hplaced hregs hw hM1 hbk1 h2bk hq6 h2M hps_lim hmus_lim hP_lo
    hmu_val hdisj haddr (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `bgStepPick` in any program placing `dictModules`. -/
theorem bgStepPick_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf : ℕ} {dbs : DictBigState}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk w st)
    (hhdr : memSlice st.mem buf 32 = dbs.hdr)
    (hps : memSlice st.mem (buf + OFF_P) 24 = dbs.pBuf)
    (hmus : memSlice st.mem (buf + OFF_MU) 25 = dbs.muBuf)
    (hWF : dbs.hdr.length = 32 ∧ dbs.pBuf.length = 24 ∧ dbs.muBuf.length = 25)
    (hM1 : 1 ≤ dbs.hdr.getD HDR_M 0) (hM24 : dbs.hdr.getD HDR_M 0 ≤ 24)
    (hbk1 : 1 ≤ dbs.hdr.getD HDR_BK 0) (h2bk : 2 * dbs.hdr.getD HDR_BK 0 ≤ w)
    (hq6 : dbs.hdr.getD HDR_Q 0 + 6 ≤ dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0))
    (h2M : dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0) < 2 ^ w)
    (hps_lim : Limbs (dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hmus_lim : Limbs (dbs.hdr.getD HDR_BK 0) dbs.mus)
    (hP_lo : (2 ^ dbs.hdr.getD HDR_BK 0) ^ (dbs.hdr.getD HDR_M 0 - 1) <
      Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hmu_val : Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.mus =
      (2 ^ dbs.hdr.getD HDR_BK 0) ^ (2 * dbs.hdr.getD HDR_M 0) /
        Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hbuf : buf + OFF_FIXED ≤ 2 ^ w)
    (hrun : Runs w p ω (bgStepPick (idx "pickSecParams")) st o st' cost) :
    let M := dbs.hdr.getD HDR_M 0
    let bk := dbs.hdr.getD HDR_BK 0
    let q := dbs.hdr.getD HDR_Q 0
    let P := Nat.ofDigits (2 ^ bk) dbs.ps
    let r := pickSecParamsPure ω st.pos w bk q M P
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG1) M) = r.1 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG2) M) = r.2.1 := by
  obtain ⟨D⟩ := dictDetSpecs (w := w) (by unfold OFF_FIXED at hbuf; omega)
  have hrun' := (dictModules_runs_iff hplaced (m := dictBg2Mod) (by simp [dictModules])
    (name := "bgStepPick") (b := fun i => bgStepPick (i "pickSecParams"))
    (by simp [dictBg2Mod])).mp hrun
  exact bgStepPick_tape D hregs hw hhdr hps hmus hWF hM1 hM24 hbk1 h2bk hq6 h2M hps_lim hmus_lim
    hP_lo hmu_val hbuf hrun'

theorem bgStepPick_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf : ℕ} {dbs : DictBigState}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk w st)
    (hhdr : memSlice st.mem buf 32 = dbs.hdr)
    (hps : memSlice st.mem (buf + OFF_P) 24 = dbs.pBuf)
    (hmus : memSlice st.mem (buf + OFF_MU) 25 = dbs.muBuf)
    (hWF : dbs.hdr.length = 32 ∧ dbs.pBuf.length = 24 ∧ dbs.muBuf.length = 25)
    (hM1 : 1 ≤ dbs.hdr.getD HDR_M 0) (hM24 : dbs.hdr.getD HDR_M 0 ≤ 24)
    (hbk1 : 1 ≤ dbs.hdr.getD HDR_BK 0) (h2bk : 2 * dbs.hdr.getD HDR_BK 0 ≤ w)
    (hq6 : dbs.hdr.getD HDR_Q 0 + 6 ≤ dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0))
    (h2M : dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0) < 2 ^ w)
    (hps_lim : Limbs (dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hmus_lim : Limbs (dbs.hdr.getD HDR_BK 0) dbs.mus)
    (hP_lo : (2 ^ dbs.hdr.getD HDR_BK 0) ^ (dbs.hdr.getD HDR_M 0 - 1) <
      Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hmu_val : Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.mus =
      (2 ^ dbs.hdr.getD HDR_BK 0) ^ (2 * dbs.hdr.getD HDR_M 0) /
        Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hbuf : buf + OFF_FIXED ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv forbid) w p ω (bgStepPick (idx "pickSecParams")) st () o st' () cost) :
    let M := dbs.hdr.getD HDR_M 0
    let bk := dbs.hdr.getD HDR_BK 0
    let q := dbs.hdr.getD HDR_Q 0
    let P := Nat.ofDigits (2 ^ bk) dbs.ps
    let r := pickSecParamsPure ω st.pos w bk q M P
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG1) M) = r.1 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG2) M) = r.2.1 :=
  bgStepPick_tape_of_placed hplaced hregs hw hhdr hps hmus hWF hM1 hM24 hbk1 h2bk hq6 h2M
    hps_lim hmus_lim hP_lo hmu_val hbuf (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `bgStep` in any program placing `dictModules`. -/
theorem bgStep_tape_of_placed {w k : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf : ℕ} {dbs : DictBigState}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk w st)
    (hsafe : BgStepSafe w k dbs) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hmem : memSlice st.mem buf (dictMemSize k) = dbs.toList)
    (hrun : Runs w p ω (bgStep (idx "bgStepIdle") (idx "bgStepCopy")
      (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear")
      (idx "bgStepCommit")) st o st' cost) :
    let ws := dbs.hdr.getD HDR_WSTATE 0
    let M := dbs.hdr.getD HDR_M 0
    let bk := dbs.hdr.getD HDR_BK 0
    let q := dbs.hdr.getD HDR_Q 0
    let P := Nat.ofDigits (2 ^ bk) dbs.ps
    o = .returned 0 ∧
    (if ws = 2 then
      let r := pickSecParamsPure ω st.pos w bk q M P
      st'.pos = r.2.2 ∧
      Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG1) M) = r.1 ∧
      Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG2) M) = r.2.1
    else
      st'.pos = st.pos) := by
  obtain ⟨D⟩ := dictDetSpecs (w := w) (by unfold dictMemSize at hbuf; omega)
  have hrun' := (dictModules_runs_iff hplaced (m := dictBgStepMod) (by simp [dictModules])
    (name := "bgStep") (b := fun i => bgStep (i "bgStepIdle") (i "bgStepCopy")
      (i "bgStepPick") (i "bgStepInsert") (i "bgStepClear") (i "bgStepCommit"))
    (by simp [dictBgStepMod])).mp hrun
  exact bgStep_tape D hregs hw hsafe hbuf hmem hrun'

theorem bgStep_tape_of_runsO_priv {forbid : ℕ → Bool} {w k : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf : ℕ} {dbs : DictBigState}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk w st)
    (hsafe : BgStepSafe w k dbs) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hmem : memSlice st.mem buf (dictMemSize k) = dbs.toList)
    (hrun : RunsO (Oracle.priv forbid) w p ω (bgStep (idx "bgStepIdle") (idx "bgStepCopy")
      (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear")
      (idx "bgStepCommit")) st () o st' () cost) :
    let ws := dbs.hdr.getD HDR_WSTATE 0
    let M := dbs.hdr.getD HDR_M 0
    let bk := dbs.hdr.getD HDR_BK 0
    let q := dbs.hdr.getD HDR_Q 0
    let P := Nat.ofDigits (2 ^ bk) dbs.ps
    o = .returned 0 ∧
    (if ws = 2 then
      let r := pickSecParamsPure ω st.pos w bk q M P
      st'.pos = r.2.2 ∧
      Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG1) M) = r.1 ∧
      Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG2) M) = r.2.1
    else
      st'.pos = st.pos) :=
  bgStep_tape_of_placed hplaced hregs hw hsafe hbuf hmem (runsO_priv_to_runs hrun)

end Vizing.Dict
