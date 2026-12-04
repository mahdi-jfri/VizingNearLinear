module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
public import Vizing.Prob.OracleGlue

/-!
# Output procedure for edge colorings

This file defines the WordRAM procedure `writeOutput (colArr, m)`, which copies the `m` edge
colors in input order from `colArr` to memory addresses `0, …, m - 1` and returns `m` — the
output convention read by `WordRAM.run` (`(List.range (st.regs 0)).map st.mem`). It runs in
`O(m)` time (`writeOutput_meets`, `writeOutput_meetsO`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-- Copy the `m` colors stored at `colArr` to the first `m` cells of memory (`0, …, m - 1`) and
return `m`. -/
wram_def writeOutput (colArr, m) {
  for i in 0 .. m {
    mem[i] := mem[colArr + i]
  }
  return m
}

/-- Specification of `writeOutput`: owns the color array `colors` at `colArr` and an output
buffer `buf` of the same length at address `0`; writes `colors` to address `0`, keeps the array
at `colArr` intact, and returns `colors.length`. -/
def writeOutputSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (colors, buf) args => ⨆ colArr : ℕ,
    ⌜args = [colArr, colors.length] ∧ buf.length = colors.length ∧ 1 < 2 ^ w⌝ *
    Assn.list colArr colors * Assn.list 0 buf
  post := fun (colors, _) args v => ⨆ colArr : ℕ,
    ⌜args = [colArr, colors.length] ∧ v = colors.length⌝ *
    Assn.list colArr colors * Assn.list 0 colors

/-- `writeOutput` runs in at most `17 * m + 12` steps, respecting every private memory region. -/
theorem writeOutput_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeOutput) :
    MeetsPriv w p f ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12) := by
  intro isPriv
  sep_enter ⟨colors, buf⟩ with hbuf hw1
  sep_for fun i =>
    ⟨[colArr, colors.length, i], (), i ≤ colors.length, 8 * (colors.length - i) + 4,
      [Assn.list colArr colors, Assn.list 0 (colors.take i ++ buf.drop i)]⟩
  · sep_run
    exact set_take_append_drop hhi hbuf.ge rfl
  · sep_run

/-- `writeOutput` runs in at most `17 * m + 12` steps. -/
theorem writeOutput_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeOutput) :
    Meets w p f ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12) :=
  (writeOutput_meetsPriv hp).meets

/-- `writeOutput` runs in `O(m)` time, respecting every private memory region. -/
theorem writeOutput_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeOutput) :
    MeetsPrivO w p f (writeOutputSpec w) fun x _ => x.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (writeOutput_meetsPriv hp) (by wram_dominated)

/-- `writeOutput` runs in `O(m)` time. -/
theorem writeOutput_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeOutput) :
    MeetsO w p f (writeOutputSpec w) fun x _ => x.1.length + 1 :=
  (writeOutput_meetsPrivO hp).meetsO

/-- The module providing `writeOutput`. -/
def writeOutputMod : Module String := ⟨[("writeOutput", fun _ => writeOutput)]⟩

theorem writeOutputMod_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : writeOutputMod.Placed p idx) :
    MeetsPrivO w p (idx "writeOutput") (writeOutputSpec w) fun x _ => x.1.length + 1 :=
  writeOutput_meetsPrivO (hm.get (List.mem_cons_self ..))

theorem writeOutputMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : writeOutputMod.Placed p idx) :
    MeetsO w p (idx "writeOutput") (writeOutputSpec w) fun x _ => x.1.length + 1 :=
  (writeOutputMod_meetsPrivO hm).meetsO

end Vizing
