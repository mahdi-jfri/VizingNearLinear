module

public import Vizing.Sec3Top.MainProg
public import Vizing.Sec3Prog.Lemma32Prog
import Vizing.Final11.LinkTools

/-!
# Final assembly of Theorem 3.1 (`Vizing.theorem_3_1 : BipartiteEdgeColoringStatement`)

Links the top-level bipartite edge-coloring recursion (`bipTopMod "lemma32Prog"` from
`Vizing/Sec3Top/MainProg.lean`), its nine deterministic dependency modules, and the verified
interleaved-copies Lemma 3.2 implementation (`lemma32Mod`, `pathUFForMod`, `pathUFCoreMod` from
`Vizing/Sec3Prog/`), with each shared data-structure module (`bipColorMod`, `vsetsMod`, `idxSetMod`,
`colorCountMod`) included once and `"bipMain"` at procedure index `0`.

Discharges `Vizing.Sec3Top.Theorem31Callees` via `Vizing.Sec3.lemma32Prog_Lemma32MeetsP` and proves
**Theorem 3.1** (`Vizing.theorem_3_1 : BipartiteEdgeColoringStatement`) unconditionally.

Main exports:
* `Vizing.Final31.theorem31Mods`: the 13 modules linked into the Theorem 3.1 program.
* `Vizing.Final31.theorem31Program` and `Vizing.Final31.theorem31Idx`: the linked program and its
  linker index map (`theorem31Idx "bipMain" = 0`).
* `Vizing.Final31.theorem31Mods_nodup`: all procedure names across the 13 modules are distinct.
* `Vizing.Final31.theorem31_callees`: complete `Vizing.Sec3Top.Theorem31Callees` bundle.
* `Vizing.theorem_3_1 : BipartiteEdgeColoringStatement`: unconditional proof of Theorem 3.1.
-/

public section

open WordRAM WordRAM.Std
open Vizing Vizing.Sec3 Vizing.Sec3Top

namespace Vizing.Final31

/-! ### 1. Linked module list and program -/

/-- The 13 modules comprising the complete Theorem 3.1 WordRAM program:
`bipTopMod "lemma32Prog"` (with `"bipMain"` at index `0`), its nine deterministic dependency
modules (matching `bipTop_deps_nodup`), and the three additional Lemma 3.2 modules
(`lemma32Mod`, `pathUFForMod`, `pathUFCoreMod`), with shared modules (`bipColorMod`, `vsetsMod`,
`idxSetMod`, `colorCountMod`) included once. -/
@[expose] def theorem31Mods : List (Module String) :=
  [ bipTopMod "lemma32Prog", initRangeMod, writeOutputMod, sec10BaseMod, graphMod
  , bipColorMod, vsetsMod, idxSetMod, colorCountMod, arrayMod
  , lemma32Mod, pathUFForMod, pathUFCoreMod ]

/-- Complete linked WordRAM program for Theorem 3.1. -/
@[expose] def theorem31Program : Program := link theorem31Mods

/-- Linker index map for `theorem31Mods`. -/
@[expose] def theorem31Idx : String → ℕ := linkIndex theorem31Mods

/-! ### 2. Distinct procedure names and module placement -/

/-- All procedure names across `theorem31Mods` are distinct. -/
theorem theorem31Mods_nodup : (linkNames theorem31Mods).Nodup := by
  have hsplit : linkNames theorem31Mods =
      linkNames [bipTopMod "lemma32Prog", initRangeMod, writeOutputMod, sec10BaseMod, graphMod,
        bipColorMod, vsetsMod, idxSetMod, colorCountMod, arrayMod] ++
      linkNames [lemma32Mod, pathUFForMod, pathUFCoreMod] := rfl
  rw [hsplit, List.nodup_append]
  refine ⟨bipTop_deps_nodup "lemma32Prog",
    Vizing.Final11.nodup_of_check16 (by decide),
    Vizing.Final11.disjoint_of_check16 (by decide)⟩

/-- Every module in `theorem31Mods` is `Placed` in `theorem31Program` at `theorem31Idx`. -/
theorem theorem31_placed_of_mem {m : Module String} (hm : m ∈ theorem31Mods) :
    m.Placed theorem31Program theorem31Idx :=
  link_placed theorem31Mods_nodup hm

/-- `"bipMain"` is placed at procedure index `0`. -/
theorem theorem31Idx_bipMain : theorem31Idx "bipMain" = 0 := rfl

/-! ### 3. `Theorem31Callees` bundle -/

/-- Complete `Theorem31Callees` bundle for `theorem31Program`, discharging every module placement
and `hL32` via `Vizing.Sec3.lemma32Prog_Lemma32MeetsP`. -/
def theorem31_callees : Theorem31Callees where
  l32Cfg := lemma32Cfg
  l32Name := "lemma32Prog"
  P := theorem31Program
  idx := theorem31Idx
  hmain0 := theorem31Idx_bipMain
  htop := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hinit := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hwrite := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hsec10 := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hgraph := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hbip := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hvsets := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hidx := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hcc := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  harr := theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem)
  hL32 := lemma32Prog_Lemma32MeetsP
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))
    (theorem31_placed_of_mem (by unfold theorem31Mods; wram_module_mem))

end Vizing.Final31

namespace Vizing

/-- **Theorem 3.1** (*Vizing's Theorem in Near-Linear Time*, Assadi, Behnezhad, Bhattacharya,
Costa, Solomon, and Zhang, arXiv:2410.05240v3, Section 3): there is a single randomized WordRAM
program operating on words of `wordSize c input` bits and an exponent `k` (`k = 4`) such that, for
every constant `d`, it finds a `Δ`-edge coloring of any simple bipartite graph on `n` vertices and
`m` edges in `O(m · (log₂ n)^k + 1)` steps with probability at least `1 - n^{-d}`. -/
theorem theorem_3_1 : BipartiteEdgeColoringStatement :=
  Sec3Top.theorem_3_1_of_lemma32 Final31.theorem31_callees

end Vizing
