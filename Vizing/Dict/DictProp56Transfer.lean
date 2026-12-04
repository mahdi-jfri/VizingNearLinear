module

public import Vizing.Dict.DictTapePlaced
public import Vizing.DictWrap.Defs

/-!
# Program-independent transfer of `DictAttemptStaysFast` and `DictProp56Hyp` (`DictProp56Transfer`)

Transfers `DictOpsStayFast`, `DictAttemptStaysFast`, and `DictProp56Hyp` (`Vizing/DictWrap/Defs.lean`)
from the standalone linked program `dictProgram := link dictModules` at `dictIdx` to any enclosing
program `p` and index map `idx` placing `dictModules` (`∀ m ∈ dictModules, m.Placed p idx`),
preserving `C_fail` and `DictGood` definitionally (`rfl`).

This reduces discharging `DictProp56Hyp` for any enclosing linked program `p` placing `dictModules`
to proving it once for the standalone `dictProgram`.
-/

@[expose] public section

open WordRAM Vizing.DictWrap

namespace Vizing.Dict

/-- `DictOpsStayFast` in any program `p` placing `dictModules` at `idx` is equivalent to
`DictOpsStayFast` in the standalone `dictProgram` at `dictIdx`. -/
theorem dictOpsStayFast_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {k pBuf outPtr : ℕ} :
    ∀ {ops : List DictOp} {mem : ℕ → ℕ} {pos : ℕ},
      DictOpsStayFast w p (idx "dictLookup") (idx "dictDelete") (idx "dictInsert")
        ω k pBuf outPtr ops mem pos ↔
      DictOpsStayFast w dictProgram (dictIdx "dictLookup") (dictIdx "dictDelete")
        (dictIdx "dictInsert") ω k pBuf outPtr ops mem pos := by
  have pOps : dictOps1Mod.Placed p idx := hplaced dictOps1Mod (by simp [dictModules])
  have pDrv : dictDriverMod.Placed p idx := hplaced dictDriverMod (by simp [dictModules])
  have dOps : dictOps1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have dDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hpLk : p.procs[idx "dictLookup"]? = some (dictLookup (idx "dictFindEntry")) :=
    pOps.get (n := "dictLookup") (b := fun i => dictLookup (i "dictFindEntry")) (by simp [dictOps1Mod])
  have hpDel : p.procs[idx "dictDelete"]? = some (dictDelete (idx "dictFindEntry")) :=
    pOps.get (n := "dictDelete") (b := fun i => dictDelete (i "dictFindEntry")) (by simp [dictOps1Mod])
  have hpIns : p.procs[idx "dictInsert"]? =
      some (dictInsert (idx "dictFindEntry") (idx "dictInsertNewFast")) :=
    pDrv.get (n := "dictInsert") (b := fun i => dictInsert (i "dictFindEntry") (i "dictInsertNewFast"))
      (by simp [dictDriverMod])
  have hdLk : dictProgram.procs[dictIdx "dictLookup"]? =
      some (dictLookup (dictIdx "dictFindEntry")) :=
    dOps.get (n := "dictLookup") (b := fun i => dictLookup (i "dictFindEntry")) (by simp [dictOps1Mod])
  have hdDel : dictProgram.procs[dictIdx "dictDelete"]? =
      some (dictDelete (dictIdx "dictFindEntry")) :=
    dOps.get (n := "dictDelete") (b := fun i => dictDelete (i "dictFindEntry")) (by simp [dictOps1Mod])
  have hdIns : dictProgram.procs[dictIdx "dictInsert"]? =
      some (dictInsert (dictIdx "dictFindEntry") (dictIdx "dictInsertNewFast")) :=
    dDrv.get (n := "dictInsert") (b := fun i => dictInsert (i "dictFindEntry") (i "dictInsertNewFast"))
      (by simp [dictDriverMod])
  intro ops
  induction ops with
  | nil =>
    intro mem pos
    constructor <;> (intro h; cases h with | nil _ _ hfb => exact .nil _ _ hfb)
  | cons op rest ih =>
    intro mem pos
    cases op with
    | lookup k1 k2 =>
      constructor
      · intro h
        cases h with
        | cons_lookup hfb hproc hrun hrest =>
          rw [hpLk, Option.some.injEq] at hproc; subst hproc
          exact .cons_lookup hfb hdLk
            ((dictLookup_runsO_priv_iff_of_placed hplaced).mp hrun) (ih.mp hrest)
      · intro h
        cases h with
        | cons_lookup hfb hproc hrun hrest =>
          rw [hdLk, Option.some.injEq] at hproc; subst hproc
          exact .cons_lookup hfb hpLk
            ((dictLookup_runsO_priv_iff_of_placed hplaced).mpr hrun) (ih.mpr hrest)
    | delete k1 k2 =>
      constructor
      · intro h
        cases h with
        | cons_delete hfb hproc hrun hrest =>
          rw [hpDel, Option.some.injEq] at hproc; subst hproc
          exact .cons_delete hfb hdDel
            ((dictDelete_runsO_priv_iff_of_placed hplaced).mp hrun) (ih.mp hrest)
      · intro h
        cases h with
        | cons_delete hfb hproc hrun hrest =>
          rw [hdDel, Option.some.injEq] at hproc; subst hproc
          exact .cons_delete hfb hpDel
            ((dictDelete_runsO_priv_iff_of_placed hplaced).mpr hrun) (ih.mpr hrest)
    | insert k1 k2 val =>
      constructor
      · intro h
        cases h with
        | cons_insert hfb hproc hrun hrest =>
          rw [hpIns, Option.some.injEq] at hproc; subst hproc
          exact .cons_insert hfb hdIns
            ((dictInsert_runsO_priv_iff_of_placed hplaced).mp hrun) (ih.mp hrest)
      · intro h
        cases h with
        | cons_insert hfb hproc hrun hrest =>
          rw [hdIns, Option.some.injEq] at hproc; subst hproc
          exact .cons_insert hfb hpIns
            ((dictInsert_runsO_priv_iff_of_placed hplaced).mpr hrun) (ih.mpr hrest)

/-- `DictAttemptStaysFast` in any program `p` placing `dictModules` at `idx` is equivalent to
`DictAttemptStaysFast` in the standalone `dictProgram` at `dictIdx`. -/
theorem dictAttemptStaysFast_iff_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {k bWord pBuf outPtr : ℕ} {ops : List DictOp} {mem : ℕ → ℕ} {pos : ℕ} {ω : ℕ → Bool} :
    DictAttemptStaysFast w p (idx "dictCreate") (idx "dictLookup") (idx "dictDelete")
      (idx "dictInsert") k bWord pBuf outPtr ops mem pos ω ↔
    DictAttemptStaysFast w dictProgram (dictIdx "dictCreate") (dictIdx "dictLookup")
      (dictIdx "dictDelete") (dictIdx "dictInsert") k bWord pBuf outPtr ops mem pos ω := by
  have hpCr : p.procs[idx "dictCreate"]? = some (dictCreate (idx "dictCreateBig")) :=
    (hplaced dictOps1Mod (by simp [dictModules])).get (n := "dictCreate")
      (b := fun i => dictCreate (i "dictCreateBig")) (by simp [dictOps1Mod])
  have hdCr : dictProgram.procs[dictIdx "dictCreate"]? =
      some (dictCreate (dictIdx "dictCreateBig")) :=
    (link_placed dictModules_nodup (by simp [dictModules]) :
      dictOps1Mod.Placed dictProgram dictIdx).get (n := "dictCreate")
      (b := fun i => dictCreate (i "dictCreateBig")) (by simp [dictOps1Mod])
  constructor
  · rintro ⟨body, o, st₀, c₀, hproc, hrun, hops⟩
    rw [hpCr, Option.some.injEq] at hproc; subst hproc
    exact ⟨_, o, st₀, c₀, hdCr,
      (dictCreate_runsO_priv_iff_of_placed hplaced).mp hrun,
      (dictOpsStayFast_iff_of_placed hplaced).mp hops⟩
  · rintro ⟨body, o, st₀, c₀, hproc, hrun, hops⟩
    rw [hdCr, Option.some.injEq] at hproc; subst hproc
    exact ⟨_, o, st₀, c₀, hpCr,
      (dictCreate_runsO_priv_iff_of_placed hplaced).mpr hrun,
      (dictOpsStayFast_iff_of_placed hplaced).mpr hops⟩

/-- Transfer a `DictProp56Hyp` proved for `dictProgram` at `dictIdx` to any enclosing program `p`
and index map `idx` placing `dictModules`, keeping `C_fail` and `DictGood` definitionally
unchanged (`rfl`). -/
def dictProp56Hyp_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (H : DictProp56Hyp w dictProgram (dictIdx "dictCreate") (dictIdx "dictLookup")
      (dictIdx "dictDelete") (dictIdx "dictInsert"))
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    DictProp56Hyp w p (idx "dictCreate") (idx "dictLookup") (idx "dictDelete") (idx "dictInsert") where
  C_fail := H.C_fail
  DictGood := H.DictGood
  dictGood_prob := H.dictGood_prob
  dictGood_staysFast := fun k bWord pBuf outPtr ops mem pos ω hk h4096 hmem hpBuf hout hdisj
    hbig hbw hops hwords hzero hmem_w hgood =>
    (dictAttemptStaysFast_iff_of_placed hplaced).mpr
      (H.dictGood_staysFast k bWord pBuf outPtr ops mem pos ω hk h4096 hmem hpBuf hout hdisj
        hbig hbw hops hwords hzero hmem_w hgood)

@[simp] theorem dictProp56Hyp_of_placed_C_fail {w : ℕ} {p : Program} {idx : String → ℕ}
    (H : DictProp56Hyp w dictProgram (dictIdx "dictCreate") (dictIdx "dictLookup")
      (dictIdx "dictDelete") (dictIdx "dictInsert"))
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictProp56Hyp_of_placed H hplaced).C_fail = H.C_fail := rfl

@[simp] theorem dictProp56Hyp_of_placed_DictGood {w : ℕ} {p : Program} {idx : String → ℕ}
    (H : DictProp56Hyp w dictProgram (dictIdx "dictCreate") (dictIdx "dictLookup")
      (dictIdx "dictDelete") (dictIdx "dictInsert"))
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictProp56Hyp_of_placed H hplaced).DictGood = H.DictGood := rfl

end Vizing.Dict
