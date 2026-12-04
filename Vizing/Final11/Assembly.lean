module

public import Vizing.Final11.Guarded
public import Vizing.Sec10Prog.Theorem11
public import Vizing.ExtendProg.Bundle
public import Vizing.Sec7Prog.ExtendBridge
public import Vizing.Sec8Prog.ExtendBridge
public import Vizing.DictWrap.BackendPriv
import Vizing.Dict.Prop56Hyp

/-!
# Final assembly of Theorem 1.1 (`Vizing.theorem_1_1 : EdgeColoringStatement`)

Connects the 369-procedure `vizingProgram` (`Vizing/Final11/Program.lean`) and its static
certificates (`Vizing/Final11/Guarded.lean`) to `theorem_1_1_of_callees`
(`Vizing/Sec10Prog/Theorem11.lean`, under the single shared dynamic dictionary with private memory)
to prove **Theorem 1.1** (`Vizing.theorem_1_1 : EdgeColoringStatement`) unconditionally.

## Discharged callees
- **`layout`, `guarded`**: `vizing_layout` and `vizing_guarded` (`Vizing/Final11/Guarded.lean`).
- **`hRDict`, `hRDict_cost`, `K_att`**: `DictWrap.rdictModules_placed_uniform` and
  `DictWrap.K_rdictAttempt` (`Vizing/DictWrap/BackendPriv.lean`).
- **`hVizingRem`** (batch Lemma 4.2): `batchSimple_placed_vizingColorRemainingMeets`
  (`Vizing/Final11/BatchBridge.lean`, wrapping `Vizing.BatchProg.vizingBatchMod_meets_wrapUp` in
  `Vizing/BatchProg/CallerBridges.lean` and `vizingBatchMod_omeets` in
  `Vizing/BatchProg/SimpleBundle.lean`).
- **`ConstructUFansProgMeets`** (Section 7, Lemma 6.2):
  `Sec7Prog.sec7_placed_constructUFansProgMeets` (`Vizing/Sec7Prog/ExtendBridge.lean`).
- **`ColorUFansProgMeetsTail`** (Section 8, Lemma 10.1):
  `Sec8Prog.sec8_placed_colorUFansProgMeetsTail` (`Vizing/Sec8Prog/ExtendBridge.lean`).
- **`hExtendTo`** (Lemma 10.2): completely discharged from `ExtendProg.extendToMod_lemma_10_2`
  (`Vizing/ExtendProg/Bundle.lean`), `sec7_placed_constructUFansProgMeets`, and
  `sec8_placed_colorUFansProgMeetsTail`, instantiated directly at `rdictMemSize` and
  `rdictKMin = 2 ^ 69`.
- **`hProp56`** (Proposition 5.6): discharged for the standalone dictionary program
  `Vizing.Dict.dictProgram` at `Vizing.Dict.dictIdx` by `Vizing.Dict.dictProgram_prop56Hyp`
  (`Vizing/Dict/Prop56Hyp.lean`) and transferred to `vizingProgram` at `vizingIdx` via
  `Vizing.Dict.dictProp56Hyp_of_placed` (`Vizing/Dict/DictProp56Transfer.lean`) and
  `vizing_dictModules_placed` (`Vizing/Final11/Program.lean`).
- **`hProp56_kMin`**: discharged from `DictWrap.eight_mul_C_dictFail_le_rdictKMin_pow` and
  `Vizing.Dict.dictProp56Hyp_of_placed_C_fail`.

Main exports:
* `Vizing.Final11.vizing_prop56`: Proposition 5.6 (`DictProp56Hyp`) for `vizingProgram` at
  `vizingIdx` with `C_fail = Vizing.Dict.C_dictFail`.
* `Vizing.Final11.vizing_callees`: complete `Theorem11Callees` bundle for `vizingProgram`.
* `Vizing.theorem_1_1 : EdgeColoringStatement`: unconditional proof of Theorem 1.1.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std
open Vizing Vizing.DS9 Vizing.ExtendProg Vizing.Sec7Prog Vizing.Sec8Prog Vizing.DictWrap

namespace Vizing.Final11

/-! ### 1. Word-size and `RDictProcs` alignment helpers -/

private theorem wordBound_gt_4096 {mCfg : MainCfg} {cProg : ℕ}
    (hc : mCfg.mainLinearWordC ≤ cProg) (x : SimpleGraphInput) :
    4096 < 2 ^ linearWordSize cProg x.enc := by
  have hwb := mCfg.mainLinearWordC_bounds hc x.n x.es
  have h4096 : 4096 ≤ mCfg.wordBound x.n x.es.length := by
    unfold MainCfg.wordBound
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  exact lt_of_le_of_lt h4096 hwb

private theorem rdictProcsOfIdx_mem_kMin_eq (idx : String → ℕ) :
    rdictProcsOfIdx idx rdictMemSize rdictKMin = rdictProcsOf idx := rfl

/-! ### 2. Proposition 5.6 transfer to `vizingProgram` -/

/-- Proposition 5.6 (`DictProp56Hyp`, `Vizing/DictWrap/Defs.lean`) for `vizingProgram` at
`vizingIdx` with `H.C_fail = Vizing.Dict.C_dictFail`, obtained by transferring
`Vizing.Dict.dictProgram_prop56Hyp` (`Vizing/Dict/Prop56Hyp.lean`) via
`Vizing.Dict.dictProp56Hyp_of_placed` (`Vizing/Dict/DictProp56Transfer.lean`) and
`vizing_dictModules_placed` (`Vizing/Final11/Program.lean`). -/
def vizing_prop56 (x : SimpleGraphInput) :
    { H : DictProp56Hyp (linearWordSize vizingCProg x.enc) vizingProgram
        (vizingIdx "dictCreate") (vizingIdx "dictLookup")
        (vizingIdx "dictDelete") (vizingIdx "dictInsert") //
      H.C_fail = Vizing.Dict.C_dictFail } :=
  let H₀ := Vizing.Dict.dictProgram_prop56Hyp (linearWordSize vizingCProg x.enc)
  ⟨Vizing.Dict.dictProp56Hyp_of_placed H₀.1 vizing_dictModules_placed,
    (Vizing.Dict.dictProp56Hyp_of_placed_C_fail H₀.1 vizing_dictModules_placed).trans H₀.2⟩

/-! ### 3. Polymorphic `Theorem11Callees` assembly -/

private theorem cast_rdict_cost {w : ℕ} {p : Program} {dp₁ dp₂ : RDictProcs} (h : dp₁ = dp₂)
    (R : RDictPlaced w p dp₁) :
    rdictAttemptCostK (h ▸ R).B = rdictAttemptCostK R.B := by cases h; rfl

private def cast_prop56 {w : ℕ} {p : Program} {dp₁ dp₂ : RDictProcs} (h : dp₁ = dp₂)
    (R : RDictPlaced w p dp₁)
    (H : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert) :
    DictProp56Hyp w p (h ▸ R).fCreate (h ▸ R).fLookup (h ▸ R).fDelete (h ▸ R).fInsert := by
  cases h; exact H

private theorem cast_prop56_C_fail {w : ℕ} {p : Program} {dp₁ dp₂ : RDictProcs} (h : dp₁ = dp₂)
    (R : RDictPlaced w p dp₁)
    (H : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert) :
    (cast_prop56 h R H).C_fail = H.C_fail := by cases h; rfl

/-- Polymorphic assembly of `Theorem11Callees` over an abstract `L : Theorem11Layout`, keeping
`vizingProgram` and `vizingIdx` unexpanded during elaboration and kernel checking. -/
def mkVizingCallees (L : Theorem11Layout) (G : Theorem11Guarded L)
    (hmCfg : L.mCfg = vizingMainCfg)
    (hdp : rdictProcsOf L.idx = L.dp)
    (hextName : L.extName = "extendTo")
    (hvremName : L.vizingRemName = "vizingBatch")
    (hExtP : ExtendToPlaced vizingExtProgCfg "constructUFansExtend" "colorUFansExtend" L.p L.idx)
    (hSec7P : Sec7Placed L.p L.idx)
    (hSec8P : Sec8Placed L.p L.idx)
    (hBatchP : BatchSimplePlaced L.p L.idx)
    (hRDictP : ∀ m ∈ rdictModules, m.Placed L.p L.idx)
    (hProp56 : ∀ (x : SimpleGraphInput),
      { H : DictProp56Hyp (linearWordSize L.cProg x.enc) L.p
          (L.idx "dictCreate") (L.idx "dictLookup")
          (L.idx "dictDelete") (L.idx "dictInsert") //
        H.C_fail = Vizing.Dict.C_dictFail }) :
    Theorem11Callees where
  layout := L
  guarded := G
  K_att := K_rdictAttempt
  hExtendTo := fun x K => by
    rw [hmCfg, ← hdp, hextName, ← rdictProcsOfIdx_mem_kMin_eq L.idx]
    exact extendToMod_lemma_10_2 hExtP
      (vizingMainCfg.mainIsPriv x.n x.es.length) rdictMemSize rdictKMin
      (sec7_placed_constructUFansProgMeets hSec7P _ rdictMemSize rdictKMin)
      (sec8_placed_colorUFansProgMeetsTail hSec8P _ rdictMemSize rdictKMin)
  hVizingRem := fun x K => by
    rw [hmCfg, ← hdp, hvremName, ← rdictProcsOfIdx_mem_kMin_eq L.idx]
    exact batchSimple_placed_vizingColorRemainingMeets hBatchP
      (vizingMainCfg.mainIsPriv x.n x.es.length) rdictMemSize rdictKMin
  hRDict := fun x =>
    hdp ▸ rdictModules_placed_uniform
      (by have := wordBound_gt_4096 L.hcProg_lin x; omega) hRDictP
  hRDict_cost := fun x => by
    rw [cast_rdict_cost hdp]
    exact le_of_eq (rdictAttemptCostK_rdictModules_placed_uniform
      (by have := wordBound_gt_4096 L.hcProg_lin x; omega) hRDictP)
  hProp56 := fun x =>
    cast_prop56 hdp
      (rdictModules_placed_uniform (by have := wordBound_gt_4096 L.hcProg_lin x; omega) hRDictP)
      (hProp56 x).1
  hProp56_kMin := fun x => by
    have hcf := cast_prop56_C_fail hdp
      (rdictModules_placed_uniform (by have := wordBound_gt_4096 L.hcProg_lin x; omega) hRDictP)
      (hProp56 x).1
    exact (hcf.trans (hProp56 x).2).symm ▸ (hdp ▸ eight_mul_C_dictFail_le_rdictKMin_pow)

/-- Complete `Theorem11Callees` bundle for `vizingProgram`, discharging `layout`, `guarded`,
`K_att`, `hExtendTo` (including Section 7 `Construct-U-Fans` and Section 8 `Color-U-Fans`),
`hVizingRem` (batch Lemma 4.2), `hRDict`, `hRDict_cost`, `hProp56` (Proposition 5.6 via
`vizing_prop56`), and `hProp56_kMin`. -/
def vizing_callees : Theorem11Callees :=
  mkVizingCallees vizing_layout vizing_guarded rfl
    (by dsimp only [vizing_layout, vizingDP]) rfl rfl
    vizing_extendToPlaced vizing_sec7Placed vizing_sec8Placed vizing_batchSimplePlaced
    (fun m hm => vizing_placed_of_mem (vizing_rdictModules_mem m hm))
    (by dsimp only [vizing_layout]; exact vizing_prop56)

end Vizing.Final11

namespace Vizing

/-- **Theorem 1.1** (*Vizing's Theorem in Near-Linear Time*, Assadi, Behnezhad, Bhattacharya,
Costa, Solomon, and Zhang, arXiv:2410.05240v3, Section 1): there is a single non-recursive
WordRAM program operating on words of `linearWordSize c input` bits that, for every constant
`d`, finds a `(Δ + 1)`-edge coloring of any simple undirected graph on `n` vertices and `m`
edges in `O(m log n)` steps with probability at least `1 - n^{-d}`. -/
theorem theorem_1_1 : EdgeColoringStatement :=
  theorem_1_1_of_callees Final11.vizing_callees

end Vizing
