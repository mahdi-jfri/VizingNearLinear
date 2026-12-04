module

public import Vizing.DS.IdxSet
public import Vizing.DS.VertexSets
public import Vizing.DS.ColorCount
public import WordRAM.Space

/-!
# Deterministic linear-space data structures: combined module list

Bundles the three deterministic data-structure modules (`vsetsMod`, `idxSetMod`, `colorCountMod`)
in non-recursive order (callers before callees), certifies that all procedure names are distinct,
that none uses randomness, and that linking them satisfies all three `Placed` hypotheses
simultaneously.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-- The three deterministic data-structure modules, ordered so every call goes to a strictly
higher procedure index (`vsetsMod` calls `idxSetMod`, and `colorCountInit` precedes its helpers). -/
def dsMods : List (Module String) := [vsetsMod, idxSetMod, colorCountMod]

theorem dsMods_nodup : (linkNames dsMods).Nodup :=
  nodup_of_check (by decide)

theorem dsMods_isDeterministic : (link dsMods).IsDeterministic := by
  unfold dsMods vsetsMod idxSetMod colorCountMod
  wram_no_rand

theorem dsMods_placed_vsets : vsetsMod.Placed (link dsMods) (linkIndex dsMods) :=
  link_placed dsMods_nodup (by unfold dsMods; wram_module_mem)

theorem dsMods_placed_idxSet : idxSetMod.Placed (link dsMods) (linkIndex dsMods) :=
  link_placed dsMods_nodup (by unfold dsMods; wram_module_mem)

theorem dsMods_placed_colorCount : colorCountMod.Placed (link dsMods) (linkIndex dsMods) :=
  link_placed dsMods_nodup (by unfold dsMods; wram_module_mem)

end Vizing
