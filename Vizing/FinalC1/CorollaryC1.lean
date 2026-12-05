module

public import Vizing.FinalC1.SimpleProgram
public import Vizing.FinalC1.MultiProgram
public import Vizing.Dict.DictProp56Transfer
import Vizing.Dict.Prop56Hyp

/-!
# Final Assembly of Corollary C.1, Parts 1 and 2 (`Vizing/FinalC1/CorollaryC1.lean`)

Connects the linked WordRAM programs `corC1SimpleProg` (427 procedures,
`Vizing/FinalC1/SimpleProgram.lean`) and `corC1MultiProg` (459 procedures,
`Vizing/FinalC1/MultiProgram.lean`) to `AppCProg.corollary_C_1_1_of_callees` and
`AppCProg.corollary_C_1_2_of_callees` (`Vizing/AppCProg/CorollaryC1.lean`), proving both parts of
Corollary C.1 unconditionally:

- **`Vizing.corollary_C_1_1 : SmallDegreeEdgeColoringStatement`** (simple graphs without isolated
  vertices, `Δ + 1` colors, `O(m log Δ)` time with high probability, `O(m)` space, recursion-free).
- **`Vizing.corollary_C_1_2 : SmallDegreeMultigraphEdgeColoringStatement`** (loopless multigraphs
  without isolated vertices, `Δ + μ` colors, `O(m log Δ)` time with high probability, `O(m)` space,
  recursion-free).

## Discharged callees
- **Layouts, guardedness, non-circular `cProg`, `hNoClear_*`:**
  `corC1SimpleLayout`, `corC1SimpleGuarded`, `corC1Simple_noClear_*` (`SimpleProgram.lean`) and
  `corC1MultiLayout`, `corC1MultiGuarded`, `corC1Multi_noClear_*` (`MultiProgram.lean`).
- **Dictionary backend placement & uniform attempt cost (`RDictPlaced`, `K_rdictAttempt`):**
  discharged for both programs via `DictWrap.rdictModules_placed_uniform` and
  `DictWrap.eight_mul_C_dictFail_le_rdictKMin_pow` (`Vizing/DictWrap/BackendPriv.lean`).
- **Proposition 5.6 (`Vizing.Dict.dictProgram_prop56Hyp`, `corC1_prop56_of_placed`):**
  discharged unconditionally for the standalone dictionary program `Vizing.Dict.dictProgram` at
  `Vizing.Dict.dictIdx` with `C_fail = Vizing.Dict.C_dictFail` (`Vizing/Dict/Prop56Hyp.lean`),
  and transferred to both enclosing programs placing `Vizing.Dict.dictModules` via
  `Vizing.Dict.dictProp56Hyp_of_placed` (`Vizing/Dict/DictProp56Transfer.lean`).
- **Simple-graph `Extend-To` (Lemma 10.2):**
  `extendToMod_meets_appC` (`Vizing/FinalC1/ExtendBridges.lean`), wiring `sec7ProgMod`
  (`sec7_placed_constructUFansProgMeets`, Lemma 6.2), `sec8Mod`
  (`sec8_placed_colorUFansProgMeetsTail`, Lemma 10.1), and `extendToMod_lemma_10_2`.
- **Multigraph `Extend-To` (Lemma A.9):**
  `multiExtendToMod_meets_appC` (`Vizing/FinalC1/ExtendBridges.lean`), wiring
  `multiConstructAllMods` (`multiConstruct_placed_multiConstructUFansProgMeets`, Lemma A.7),
  `sec8Mod` (`sec8_placed_multiColorUFansProgMeetsTail`, Lemma A.8), and
  `multiExtendToMod_lemma_A_9`.
- **Simple-graph and multigraph batch Vizing extension (Lemma 4.2; Lemma A.3 and Vizing chains in multigraphs, `vizing-for-multi.tex:41-50`):**
  `vizingBatchMod_meets_appC` and `multiVizingBatchMod_meets_appC`
  (`Vizing/FinalC1/BatchBridges.lean`, bridging `Vizing/BatchProg/CallerBridges.lean`).

Main exports:
* `Vizing.FinalC1.CorC1SimpleHyp`: Proposition 5.6 hypothesis bundle for Part 1 (discharged by
  `Vizing.Dict.dictProgram_prop56Hyp`).
* `Vizing.FinalC1.corC1_prop56_of_placed`: transfers `CorC1SimpleHyp.hProp56` to any program
  placing `Vizing.Dict.dictModules`.
* `Vizing.corollary_C_1_1_of_hyp : FinalC1.CorC1SimpleHyp → SmallDegreeEdgeColoringStatement`.
* `Vizing.corollary_C_1_1 : SmallDegreeEdgeColoringStatement`.
* `Vizing.corollary_C_1_2 : SmallDegreeMultigraphEdgeColoringStatement`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Vizing Vizing.DS9 Vizing.BatchProg Vizing.Sec7Prog Vizing.Sec8Prog Vizing.MultiConstructProg
open Vizing.ExtendProg Vizing.DictWrap Vizing.AppCProg Vizing.Final11

namespace Vizing.FinalC1

/-! ### 1. Proposition 5.6 interface (`CorC1SimpleHyp`) and placed transfer -/

/-- Proposition 5.6 (`DictProp56Hyp`, `Vizing/DictWrap/Defs.lean`) for the standalone linked
dictionary program `Vizing.Dict.dictProgram` at `Vizing.Dict.dictIdx`, with failure constant
`H.C_fail = Vizing.Dict.C_dictFail` uniformly in the word size `w`. -/
structure CorC1SimpleHyp where
  /-- Proposition 5.6 (`DictProp56Hyp`, `Vizing/Dict/Prop56.lean`) for the standalone dictionary
  program `Vizing.Dict.dictProgram` at `Vizing.Dict.dictIdx`, with
  `H.C_fail = Vizing.Dict.C_dictFail` uniformly in the word size `w`. -/
  hProp56 : ∀ (w : ℕ),
    { H : DictProp56Hyp w Vizing.Dict.dictProgram
        (Vizing.Dict.dictIdx "dictCreate") (Vizing.Dict.dictIdx "dictLookup")
        (Vizing.Dict.dictIdx "dictDelete") (Vizing.Dict.dictIdx "dictInsert") //
      H.C_fail = Vizing.Dict.C_dictFail }

/-- Transfer Proposition 5.6 (`CorC1SimpleHyp.hProp56`) from the standalone dictionary program
`Vizing.Dict.dictProgram` at `Vizing.Dict.dictIdx` to any enclosing program `p` placing
`Vizing.Dict.dictModules` at `idx`, preserving `C_fail = Vizing.Dict.C_dictFail`. -/
def corC1_prop56_of_placed (P : CorC1SimpleHyp) {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ Vizing.Dict.dictModules, m.Placed p idx) :
    { H : DictProp56Hyp w p (idx "dictCreate") (idx "dictLookup")
        (idx "dictDelete") (idx "dictInsert") //
      H.C_fail = Vizing.Dict.C_dictFail } :=
  let H₀ := P.hProp56 w
  ⟨Vizing.Dict.dictProp56Hyp_of_placed H₀.1 hplaced,
    (Vizing.Dict.dictProp56Hyp_of_placed_C_fail H₀.1 hplaced).trans H₀.2⟩

/-! ### 2. Shared dictionary hypothesis builder (`mkCorC1DictHyp`) -/

private theorem rdictProcsOfIdx_rdictProcsOf_eq (idx : String → ℕ) :
    rdictProcsOfIdx idx rdictMemSize rdictKMin = rdictProcsOf idx := rfl

/-- Polymorphic builder for `CorC1DictHyp p dp` from `rdictModules` placement and standalone
Proposition 5.6 (`Vizing.Dict.dictProgram`), shared by both Corollary C.1 parts without unfolding
concrete program definitions. -/
def mkCorC1DictHyp {p : Program} {idx : String → ℕ} {dp : RDictProcs}
    (hdp : rdictProcsOf idx = dp)
    (hRDictP : ∀ m ∈ rdictModules, m.Placed p idx)
    (hNoClear_init : ∀ g, p.Reaches dp.fInit g → g ≠ dp.fClear)
    (hProp56 : ∀ (w : ℕ),
      { H : DictProp56Hyp w Vizing.Dict.dictProgram
          (Vizing.Dict.dictIdx "dictCreate") (Vizing.Dict.dictIdx "dictLookup")
          (Vizing.Dict.dictIdx "dictDelete") (Vizing.Dict.dictIdx "dictInsert") //
        H.C_fail = Vizing.Dict.C_dictFail }) :
    CorC1DictHyp p dp where
  K_att := K_rdictAttempt
  C_fail := Vizing.Dict.C_dictFail
  hmem := hdp ▸ rfl
  hcb := hdp ▸ rfl
  hkb := hdp ▸ rfl
  hdpKMin := hdp ▸ rdictKMin_ge_two
  hKmin := hdp ▸ eight_mul_C_dictFail_le_rdictKMin_pow
  R := fun w hw => hdp ▸ rdictModules_placed_uniform (by omega) hRDictP
  hK_att := fun w hw => by
    cases hdp
    exact le_of_eq (rdictAttemptCostK_rdictModules_placed_uniform (by omega) hRDictP)
  H56 := fun w hw => by
    cases hdp
    exact Vizing.Dict.dictProp56Hyp_of_placed (hProp56 w).1
      (fun m hm => hRDictP m (List.mem_cons_of_mem _ hm))
  hC_fail := fun w hw => by
    cases hdp
    exact (Vizing.Dict.dictProp56Hyp_of_placed_C_fail (hProp56 w).1
      (fun m hm => hRDictP m (List.mem_cons_of_mem _ hm))).trans (hProp56 w).2
  hNoClear_init := hNoClear_init

/-! ### 3. Polymorphic callee-bundle assembly (`mkCorC1SimpleCallees`, `mkCorC1MultiCallees`) -/

/-- Polymorphic assembly of `CorC1SimpleCallees` over an abstract `L : CorC1SimpleLayout`,
keeping `corC1SimpleProg` and `corC1SimpleIdx` unexpanded during elaboration and kernel checking. -/
def mkCorC1SimpleCallees (L : CorC1SimpleLayout) (G : CorC1SimpleGuarded L)
    (hcfg : L.cfg = corC1SimpleExtCfg)
    (hvCfg : L.vCfg = simpleBatchAppCCfg)
    (hdp : rdictProcsOf L.idx = L.dp)
    (hextName : L.extName = "extendTo")
    (hvbName : L.vizingBatchName = "vizingBatch")
    (hExtP : ExtendToPlaced corC1SimpleExtProgCfg "constructUFansExtend" "colorUFansExtend" L.p L.idx)
    (hSec7P : Sec7Placed L.p L.idx)
    (hSec8P : Sec8Placed L.p L.idx)
    (hBatchP : VizingBatchPlaced L.p L.idx)
    (hRDictP : ∀ m ∈ rdictModules, m.Placed L.p L.idx)
    (hNoClear_init : ∀ g, L.p.Reaches L.dp.fInit g → g ≠ L.dp.fClear)
    (hNoClear_ext : ∀ g, L.p.Reaches (L.idx "extendTo") g → g ≠ L.dp.fClear)
    (hNoClear_vbatch : ∀ g, L.p.Reaches (L.idx "vizingBatch") g → g ≠ L.dp.fClear)
    (hProp56 : ∀ (w : ℕ),
      { H : DictProp56Hyp w Vizing.Dict.dictProgram
          (Vizing.Dict.dictIdx "dictCreate") (Vizing.Dict.dictIdx "dictLookup")
          (Vizing.Dict.dictIdx "dictDelete") (Vizing.Dict.dictIdx "dictInsert") //
        H.C_fail = Vizing.Dict.C_dictFail }) :
    CorC1SimpleCallees where
  layout := L
  guarded := G
  dict := mkCorC1DictHyp hdp hRDictP hNoClear_init hProp56
  hExtendTo := fun w K isPriv _ => by
    rw [hcfg, ← hdp, hextName, ← rdictProcsOfIdx_rdictProcsOf_eq L.idx]
    exact extendToMod_meets_appC (K := K) hExtP hSec7P hSec8P isPriv rdictMemSize rdictKMin
  hVizingBatch := fun w K isPriv _ => by
    rw [hvCfg, ← hdp, hvbName, ← rdictProcsOfIdx_rdictProcsOf_eq L.idx]
    exact vizingBatchMod_meets_appC (K := K) (w := w) hBatchP isPriv rdictMemSize rdictKMin
  hNoClear_ext := by rw [hextName]; exact hNoClear_ext
  hNoClear_vbatch := by rw [hvbName]; exact hNoClear_vbatch

/-- Polymorphic assembly of `CorC1MultiCallees` over an abstract `L : CorC1MultiLayout`,
keeping `corC1MultiProg` and `corC1MultiIdx` unexpanded during elaboration and kernel checking. -/
def mkCorC1MultiCallees (L : CorC1MultiLayout) (G : CorC1MultiGuarded L)
    (hcfg : L.cfg = corC1MultiExtCfg)
    (hvCfg : L.vCfg = multiBatchAppCCfg)
    (hdp : rdictProcsOf L.idx = L.dp)
    (hextName : L.multiExtName = "multiExtendTo")
    (hvbName : L.multiVizingBatchName = "multiVizingBatch")
    (hExtP : MultiExtendToPlaced corC1MultiExtProgCfg "multiConstructUFans" "colorUFansExtend"
      L.p L.idx)
    (hMCP : MultiConstructPlaced L.p L.idx)
    (hSec8P : Sec8Placed L.p L.idx)
    (hBatchP : MultiVizingBatchPlaced L.p L.idx)
    (hRDictP : ∀ m ∈ rdictModules, m.Placed L.p L.idx)
    (hNoClear_init : ∀ g, L.p.Reaches L.dp.fInit g → g ≠ L.dp.fClear)
    (hNoClear_ext : ∀ g, L.p.Reaches (L.idx "multiExtendTo") g → g ≠ L.dp.fClear)
    (hNoClear_vbatch : ∀ g, L.p.Reaches (L.idx "multiVizingBatch") g → g ≠ L.dp.fClear)
    (hProp56 : ∀ (w : ℕ),
      { H : DictProp56Hyp w Vizing.Dict.dictProgram
          (Vizing.Dict.dictIdx "dictCreate") (Vizing.Dict.dictIdx "dictLookup")
          (Vizing.Dict.dictIdx "dictDelete") (Vizing.Dict.dictIdx "dictInsert") //
        H.C_fail = Vizing.Dict.C_dictFail }) :
    CorC1MultiCallees where
  layout := L
  guarded := G
  dict := mkCorC1DictHyp hdp hRDictP hNoClear_init hProp56
  hMultiExtendTo := fun w K isPriv _ => by
    rw [hcfg, ← hdp, hextName, ← rdictProcsOfIdx_rdictProcsOf_eq L.idx]
    exact multiExtendToMod_meets_appC (K := K) hExtP hMCP hSec8P isPriv rdictMemSize rdictKMin
  hMultiVizingBatch := fun w K isPriv _ => by
    rw [hvCfg, ← hdp, hvbName, ← rdictProcsOfIdx_rdictProcsOf_eq L.idx]
    exact multiVizingBatchMod_meets_appC (K := K) (w := w) hBatchP isPriv rdictMemSize rdictKMin
  hNoClear_ext := by rw [hextName]; exact hNoClear_ext
  hNoClear_vbatch := by rw [hvbName]; exact hNoClear_vbatch

/-- Complete `CorC1SimpleCallees` bundle for `corC1SimpleProg` from `CorC1SimpleHyp`. -/
def corC1SimpleCallees (P : CorC1SimpleHyp) : CorC1SimpleCallees :=
  mkCorC1SimpleCallees corC1SimpleLayout corC1SimpleGuarded rfl rfl
    (by dsimp only [corC1SimpleLayout, corC1SimpleDP]) rfl rfl
    corC1Simple_extendToPlaced corC1Simple_sec7Placed corC1Simple_sec8Placed
    corC1Simple_vizingBatchPlaced corC1Simple_rdictModules_placed
    (by dsimp only [corC1SimpleLayout]; exact corC1Simple_noClear_init)
    (by dsimp only [corC1SimpleLayout]; exact corC1Simple_noClear_ext)
    (by dsimp only [corC1SimpleLayout]; exact corC1Simple_noClear_vbatch)
    P.hProp56

end Vizing.FinalC1

end

public section

open Vizing.AppCProg

namespace Vizing.FinalC1

/-- Complete unconditional `CorC1MultiCallees` bundle for `corC1MultiProg`, wiring
`corC1Multi_multiConstructPlaced` (Lemma A.7), `corC1Multi_sec8Placed` (Lemma A.8),
`corC1Multi_vizingBatchPlaced` (Lemma A.3 and Vizing chains in multigraphs,
`vizing-for-multi.tex:41-50`), and `Vizing.Dict.dictProgram_prop56Hyp`
(Proposition 5.6). -/
def corC1MultiCallees : CorC1MultiCallees :=
  mkCorC1MultiCallees corC1MultiLayout corC1MultiGuarded rfl rfl
    (by dsimp only [corC1MultiLayout, corC1MultiDP]) rfl rfl
    corC1Multi_extendToPlaced corC1Multi_multiConstructPlaced corC1Multi_sec8Placed
    corC1Multi_vizingBatchPlaced corC1Multi_rdictModules_placed
    (by dsimp only [corC1MultiLayout]; exact corC1Multi_noClear_init)
    (by dsimp only [corC1MultiLayout]; exact corC1Multi_noClear_ext)
    (by dsimp only [corC1MultiLayout]; exact corC1Multi_noClear_vbatch)
    Vizing.Dict.dictProgram_prop56Hyp

end Vizing.FinalC1

namespace Vizing

/-- **Corollary C.1, part 1 (`SmallDegreeEdgeColoringStatement`, `Vizing/Statement/Main.lean`)**:
assembled for the 427-procedure program `FinalC1.corC1SimpleProg` from
`FinalC1.CorC1SimpleHyp` (Proposition 5.6 for the standalone dictionary program).

Departure from the paper: `SmallDegreeEdgeColoringStatement` assumes every vertex is incident to
at least one edge (`n ≤ 2 m`), because the `O(m log Δ)` time bound with failure probability
`n ^ (-d)` of Corollary C.1 is not proved when `n` is much larger than `m`. See
`corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem corollary_C_1_1_of_hyp (P : FinalC1.CorC1SimpleHyp) :
    SmallDegreeEdgeColoringStatement :=
  AppCProg.corollary_C_1_1_of_callees (FinalC1.corC1SimpleCallees P)

/-- **Corollary C.1, part 1 (`SmallDegreeEdgeColoringStatement`, `Vizing/Statement/Main.lean`)**:
unconditional proof for simple graphs without isolated vertices (`Δ + 1` colors, `O(m log Δ)`
time with high probability, `O(m)` space, recursion-free), discharging Proposition 5.6 via
`Vizing.Dict.dictProgram_prop56Hyp` (`Vizing/Dict/Prop56Hyp.lean`).

Departure from the paper: `SmallDegreeEdgeColoringStatement` assumes every vertex is incident to
at least one edge (`n ≤ 2 m`), because the `O(m log Δ)` time bound with failure probability
`n ^ (-d)` of Corollary C.1 is not proved when `n` is much larger than `m`. See
`corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem corollary_C_1_1 : SmallDegreeEdgeColoringStatement :=
  corollary_C_1_1_of_hyp ⟨Vizing.Dict.dictProgram_prop56Hyp⟩

/-- **Corollary C.1, part 2 (`SmallDegreeMultigraphEdgeColoringStatement`,
`Vizing/Statement/Main.lean`)**: unconditional proof for loopless multigraphs without isolated
vertices (`Δ + μ` colors, `O(m log Δ)` time with high probability, `O(m)` space, recursion-free),
assembled for the 459-procedure program `FinalC1.corC1MultiProg`.

Departure from the paper: `SmallDegreeMultigraphEdgeColoringStatement` assumes every vertex is
incident to at least one edge (`n ≤ 2 m`), and when `n ≤ Δ` the entry procedure
`corC1MultiMainProg` bypasses Stage 2 and colors the at most `⌈m / Δ⌉` edges left by Lemma A.10
directly via `multiVizingBatch` in `O(m)` steps (since the multigraph cost `O(λ₀ (Δ + n))` in
Case 1 of Lemma C.4 exceeds `O(m log Δ)` when `Δ ≫ n`). See `corrections/paper.md`, "Corollary
C.1, isolated vertices" and "Lemma C.4, Case 1 in multigraphs". -/
theorem corollary_C_1_2 : SmallDegreeMultigraphEdgeColoringStatement :=
  AppCProg.corollary_C_1_2_of_callees FinalC1.corC1MultiCallees

end Vizing

end
