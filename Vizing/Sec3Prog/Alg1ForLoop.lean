module

public import Vizing.Sec3Prog.Alg1ForHelpers
public import Vizing.Sec3Prog.PathUFForLoop

/-!
# End-to-end Algorithm 1 `for` loop on `bipBase` + `PathUF`

Wires the helpers of `Alg1ForHelpers.lean` and the `PathUF` `for`-loop engine of
`PathUFForLoop.lean` into a single WordRAM procedure `alg1ForLoop`:

* `alg1ForScratchSize m = 27 * m + 4`: total zeroed scratch words needed beyond `vNodeBase[0..n-1]`.
* `alg1ForPrep`: runs `alg1ForPrepAB`, `alg1ForFillEnds`, and `pathUFMapVerts` (3 calls).
* `alg1ForFinish`: runs `alg1ForWriteBack`, `pathUFUnmapVerts`, and `alg1ForClearAux` (3 calls).
* `alg1ForLoop`: runs `alg1ForPrep`, `pathUFRunForLoop`, and `alg1ForFinish` (3 calls), updating
  `bipBase bh cfg G stMid.χ` in-place to `bipBase bh cfg G fRes.χ` where
  `fRes = forLoopRun G cfg.Δ ch α β (initForLoopState stMid)` for a valid `ch`, writing the newly
  colored edges `fRes.colored` into `outSBase`, and returning `vNodeBase` and `forScr` completely
  zeroed (`Assn.free`), in time
  `O((colorCount stMid.χ α + colorCount stMid.χ β + stMid.Φ.card + 1) * (Nat.log 2 (max n 2) + 1))`.
  Here `PathUF` realizes the `Õ(m/Δ)` `for` loop of Lemma 3.8 (`bipartite.tex:219`), where naive
  path traversal can take `Θ((m/Δ)²)` steps because coloring an edge with `β` merges
  `{α, β}`-paths. See `corrections/paper.md`, "Lemma 3.8, the for loop".
* `alg1ForMod`: non-recursive module bundling all `alg1For*` procedures, with `alg1ForMod_noRand`
  and `alg1ForMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Scratch layout and split helpers -/

/-- Scratch words needed by `alg1ForLoop` (in addition to `vNodeBase[0..n-1]`):
* `[0 .. 0]`: 1 word for `V`
* `[1 .. m + 1]`: `eIds` (`m + 1` words)
* `[m + 2 .. 2m + 1]`: `bitBase` (`m` words)
* `[2m + 2 .. 3m + 1]`: `euBase` (`m` words)
* `[3m + 2 .. 4m + 1]`: `evBase` (`m` words)
* `[4m + 2 .. 6m + 1]`: `actVertBase` (`2m` words)
* `[6m + 2 .. 7m + 1]`: `luBase` (`m` words)
* `[7m + 2 .. 8m + 1]`: `lvBase` (`m` words)
* `[8m + 2 .. 22m + 1]`: `ufA` (`14m` words)
* `[22m + 2 .. 23m + 1]`: `ebBase` (`m` words)
* `[23m + 2 .. 24m + 1]`: `actBase` (`m` words)
* `[24m + 2 .. 26m + 1]`: `incBase` (`2m` words)
* `[26m + 2 .. 27m + 1]`: `outBase` (`m` words)
* `[27m + 2 .. 27m + 3]`: 2 guard words so all base pointers are strictly `< 2 ^ w` even for `m = 0`. -/
def alg1ForScratchSize (m : ℕ) : ℕ := 27 * m + 4

private theorem free_forScr_prep_split (base m : ℕ) :
    Assn.free base (8 * m + 3) =
      (base ↦ 0) *
      Assn.free (base + 1) (m + 1) *
      Assn.free (base + (m + 2)) m *
      Assn.free (base + (2 * m + 2)) m *
      Assn.free (base + (3 * m + 2)) m *
      Assn.free (base + (4 * m + 2)) (2 * m) *
      Assn.free (base + (6 * m + 2)) m *
      Assn.free (base + (7 * m + 2)) m *
      Assn.free (base + (8 * m + 2)) 1 := by
  have h0 : Assn.free base (8 * m + 3) = Assn.free base (8 * m + 2) * Assn.free (base + (8 * m + 2)) 1 := by
    simpa [show 8 * m + 3 - (8 * m + 2) = 1 by omega] using
      free_split (a := base) (k := 8 * m + 2) (n := 8 * m + 3) (by omega)
  have h1 : Assn.free base (8 * m + 2) = Assn.free base 1 * Assn.free (base + 1) (8 * m + 1) := by
    simpa [show 8 * m + 2 - 1 = 8 * m + 1 by omega] using
      free_split (a := base) (k := 1) (n := 8 * m + 2) (by omega)
  have h1' : Assn.free base 1 = (base ↦ 0) := by simp [Assn.free, Assn.list]
  have h2 : Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (m + 1) * Assn.free (base + (m + 2)) (7 * m) := by
    simpa [show base + 1 + (m + 1) = base + (m + 2) by omega,
      show 8 * m + 1 - (m + 1) = 7 * m by omega] using
      free_split (a := base + 1) (k := m + 1) (n := 8 * m + 1) (by omega)
  have h3 : Assn.free (base + (m + 2)) (7 * m) =
      Assn.free (base + (m + 2)) m * Assn.free (base + (2 * m + 2)) (6 * m) := by
    simpa [show base + (m + 2) + m = base + (2 * m + 2) by omega,
      show 7 * m - m = 6 * m by omega] using
      free_split (a := base + (m + 2)) (k := m) (n := 7 * m) (by omega)
  have h4 : Assn.free (base + (2 * m + 2)) (6 * m) =
      Assn.free (base + (2 * m + 2)) m * Assn.free (base + (3 * m + 2)) (5 * m) := by
    simpa [show base + (2 * m + 2) + m = base + (3 * m + 2) by omega,
      show 6 * m - m = 5 * m by omega] using
      free_split (a := base + (2 * m + 2)) (k := m) (n := 6 * m) (by omega)
  have h5 : Assn.free (base + (3 * m + 2)) (5 * m) =
      Assn.free (base + (3 * m + 2)) m * Assn.free (base + (4 * m + 2)) (4 * m) := by
    simpa [show base + (3 * m + 2) + m = base + (4 * m + 2) by omega,
      show 5 * m - m = 4 * m by omega] using
      free_split (a := base + (3 * m + 2)) (k := m) (n := 5 * m) (by omega)
  have h6 : Assn.free (base + (4 * m + 2)) (4 * m) =
      Assn.free (base + (4 * m + 2)) (2 * m) * Assn.free (base + (6 * m + 2)) (2 * m) := by
    simpa [show base + (4 * m + 2) + 2 * m = base + (6 * m + 2) by omega,
      show 4 * m - 2 * m = 2 * m by omega] using
      free_split (a := base + (4 * m + 2)) (k := 2 * m) (n := 4 * m) (by omega)
  have h7 : Assn.free (base + (6 * m + 2)) (2 * m) =
      Assn.free (base + (6 * m + 2)) m * Assn.free (base + (7 * m + 2)) m := by
    simpa [show base + (6 * m + 2) + m = base + (7 * m + 2) by omega,
      show 2 * m - m = m by omega] using
      free_split (a := base + (6 * m + 2)) (k := m) (n := 2 * m) (by omega)
  rw [h0, h1, h1', h2, h3, h4, h5, h6, h7]
  simp only [mul_assoc]

private theorem free_forScr_tail_split (base m : ℕ) :
    Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (m + 1) *
      Assn.free (base + (m + 2)) m *
      Assn.free (base + (2 * m + 2)) m *
      Assn.free (base + (3 * m + 2)) m *
      Assn.free (base + (4 * m + 2)) (2 * m) *
      Assn.free (base + (6 * m + 2)) m *
      Assn.free (base + (7 * m + 2)) m := by
  have h2 : Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (m + 1) * Assn.free (base + (m + 2)) (7 * m) := by
    simpa [show base + 1 + (m + 1) = base + (m + 2) by omega,
      show 8 * m + 1 - (m + 1) = 7 * m by omega] using
      free_split (a := base + 1) (k := m + 1) (n := 8 * m + 1) (by omega)
  have h3 : Assn.free (base + (m + 2)) (7 * m) =
      Assn.free (base + (m + 2)) m * Assn.free (base + (2 * m + 2)) (6 * m) := by
    simpa [show base + (m + 2) + m = base + (2 * m + 2) by omega,
      show 7 * m - m = 6 * m by omega] using
      free_split (a := base + (m + 2)) (k := m) (n := 7 * m) (by omega)
  have h4 : Assn.free (base + (2 * m + 2)) (6 * m) =
      Assn.free (base + (2 * m + 2)) m * Assn.free (base + (3 * m + 2)) (5 * m) := by
    simpa [show base + (2 * m + 2) + m = base + (3 * m + 2) by omega,
      show 6 * m - m = 5 * m by omega] using
      free_split (a := base + (2 * m + 2)) (k := m) (n := 6 * m) (by omega)
  have h5 : Assn.free (base + (3 * m + 2)) (5 * m) =
      Assn.free (base + (3 * m + 2)) m * Assn.free (base + (4 * m + 2)) (4 * m) := by
    simpa [show base + (3 * m + 2) + m = base + (4 * m + 2) by omega,
      show 5 * m - m = 4 * m by omega] using
      free_split (a := base + (3 * m + 2)) (k := m) (n := 5 * m) (by omega)
  have h6 : Assn.free (base + (4 * m + 2)) (4 * m) =
      Assn.free (base + (4 * m + 2)) (2 * m) * Assn.free (base + (6 * m + 2)) (2 * m) := by
    simpa [show base + (4 * m + 2) + 2 * m = base + (6 * m + 2) by omega,
      show 4 * m - 2 * m = 2 * m by omega] using
      free_split (a := base + (4 * m + 2)) (k := 2 * m) (n := 4 * m) (by omega)
  have h7 : Assn.free (base + (6 * m + 2)) (2 * m) =
      Assn.free (base + (6 * m + 2)) m * Assn.free (base + (7 * m + 2)) m := by
    simpa [show base + (6 * m + 2) + m = base + (7 * m + 2) by omega,
      show 2 * m - m = m by omega] using
      free_split (a := base + (6 * m + 2)) (k := m) (n := 2 * m) (by omega)
  rw [h2, h3, h4, h5, h6, h7]
  simp only [mul_assoc]

private theorem free_forScr_run_split (base m : ℕ) :
    Assn.free (base + (8 * m + 2)) (19 * m + 2) =
      Assn.free (base + (8 * m + 2)) (14 * m) *
      Assn.free (base + (22 * m + 2)) m *
      Assn.free (base + (23 * m + 2)) m *
      Assn.free (base + (24 * m + 2)) (2 * m) *
      Assn.free (base + (26 * m + 2)) m *
      Assn.free (base + (27 * m + 2)) 2 := by
  have h1 : Assn.free (base + (8 * m + 2)) (19 * m + 2) =
      Assn.free (base + (8 * m + 2)) (14 * m) * Assn.free (base + (22 * m + 2)) (5 * m + 2) := by
    simpa [show base + (8 * m + 2) + 14 * m = base + (22 * m + 2) by omega,
      show 19 * m + 2 - 14 * m = 5 * m + 2 by omega] using
      free_split (a := base + (8 * m + 2)) (k := 14 * m) (n := 19 * m + 2) (by omega)
  have h2 : Assn.free (base + (22 * m + 2)) (5 * m + 2) =
      Assn.free (base + (22 * m + 2)) m * Assn.free (base + (23 * m + 2)) (4 * m + 2) := by
    simpa [show base + (22 * m + 2) + m = base + (23 * m + 2) by omega,
      show 5 * m + 2 - m = 4 * m + 2 by omega] using
      free_split (a := base + (22 * m + 2)) (k := m) (n := 5 * m + 2) (by omega)
  have h3 : Assn.free (base + (23 * m + 2)) (4 * m + 2) =
      Assn.free (base + (23 * m + 2)) m * Assn.free (base + (24 * m + 2)) (3 * m + 2) := by
    simpa [show base + (23 * m + 2) + m = base + (24 * m + 2) by omega,
      show 4 * m + 2 - m = 3 * m + 2 by omega] using
      free_split (a := base + (23 * m + 2)) (k := m) (n := 4 * m + 2) (by omega)
  have h4 : Assn.free (base + (24 * m + 2)) (3 * m + 2) =
      Assn.free (base + (24 * m + 2)) (2 * m) * Assn.free (base + (26 * m + 2)) (m + 2) := by
    simpa [show base + (24 * m + 2) + 2 * m = base + (26 * m + 2) by omega,
      show 3 * m + 2 - 2 * m = m + 2 by omega] using
      free_split (a := base + (24 * m + 2)) (k := 2 * m) (n := 3 * m + 2) (by omega)
  have h5 : Assn.free (base + (26 * m + 2)) (m + 2) =
      Assn.free (base + (26 * m + 2)) m * Assn.free (base + (27 * m + 2)) 2 := by
    simpa [show base + (26 * m + 2) + m = base + (27 * m + 2) by omega,
      show m + 2 - m = 2 by omega] using
      free_split (a := base + (26 * m + 2)) (k := m) (n := m + 2) (by omega)
  rw [h1, h2, h3, h4, h5]
  simp only [mul_assoc]

/-! ### 1. `alg1ForPrep`: copy `{α, β}` + `Φ`, gather endpoints, map active vertices -/

/-- Block 1 of `forScr` prep memory: `eIds` (`m + 1`) and `abBits` (`m`). -/
def alg1PrepABMem (forScr m kAB : ℕ) (eList abBits : List ℕ) : Assn :=
  Assn.list (forScr + 1) eList *
  Assn.free (forScr + 1 + eList.length) (m + 1 - eList.length) *
  Assn.list (forScr + (m + 2)) abBits *
  Assn.free (forScr + (m + 2) + kAB) (m - kAB)

/-- Block 2 of `forScr` prep memory: `eu` (`m`) and `ev` (`m`). -/
def alg1PrepEndsMem (forScr m : ℕ) (eu ev : List ℕ) : Assn :=
  Assn.list (forScr + (2 * m + 2)) eu *
  Assn.free (forScr + (2 * m + 2) + eu.length) (m - eu.length) *
  Assn.list (forScr + (3 * m + 2)) ev *
  Assn.free (forScr + (3 * m + 2) + ev.length) (m - ev.length)

/-- Block 3 of `forScr` prep memory: `actBuf` (`2m`), `lu` (`m`), `lv` (`m`). -/
def alg1PrepMapMem (forScr m : ℕ) (actBuf lu lv : List ℕ) : Assn :=
  Assn.list (forScr + (4 * m + 2)) actBuf *
  Assn.free (forScr + (4 * m + 2) + actBuf.length) (2 * m - actBuf.length) *
  Assn.list (forScr + (6 * m + 2)) lu *
  Assn.free (forScr + (6 * m + 2) + lu.length) (m - lu.length) *
  Assn.list (forScr + (7 * m + 2)) lv *
  Assn.free (forScr + (7 * m + 2) + lv.length) (m - lv.length)

/-- Bundled spatial ownership of all 3 `forScr` prep blocks covering `[forScr + 1 .. forScr + 8m + 1]`. -/
def alg1ForPrepMem (forScr m kAB : ℕ) (eList abBits eu ev actBuf lu lv : List ℕ) : Assn :=
  alg1PrepABMem forScr m kAB eList abBits *
  alg1PrepEndsMem forScr m eu ev *
  alg1PrepMapMem forScr m actBuf lu lv

private theorem alg1PrepABMem_split_bits (forScr m kAB : ℕ) (eList abBits : List ℕ) :
    alg1PrepABMem forScr m kAB eList abBits =
      (Assn.list (forScr + 1) eList *
       Assn.free (forScr + 1 + eList.length) (m + 1 - eList.length) *
       Assn.free (forScr + (m + 2) + kAB) (m - kAB)) *
      Assn.list (forScr + (m + 2)) abBits := by
  unfold alg1PrepABMem
  ac_rfl

private theorem alg1PrepMapMem_split_lulv (forScr m : ℕ) (actBuf lu lv : List ℕ) :
    alg1PrepMapMem forScr m actBuf lu lv =
      (Assn.list (forScr + (4 * m + 2)) actBuf *
       Assn.free (forScr + (4 * m + 2) + actBuf.length) (2 * m - actBuf.length) *
       Assn.free (forScr + (6 * m + 2) + lu.length) (m - lu.length) *
       Assn.free (forScr + (7 * m + 2) + lv.length) (m - lv.length)) *
      Assn.list (forScr + (6 * m + 2)) lu *
      Assn.list (forScr + (7 * m + 2)) lv := by
  unfold alg1PrepMapMem
  ac_rfl

private theorem free_forScr_prep_blocks (base m : ℕ) :
    Assn.free base (8 * m + 3) =
      (base ↦ 0) *
      Assn.free (base + 1) (2 * m + 1) *
      Assn.free (base + (2 * m + 2)) (2 * m) *
      Assn.free (base + (4 * m + 2)) (4 * m) *
      Assn.free (base + (8 * m + 2)) 1 := by
  have h0 : Assn.free base (8 * m + 3) = Assn.free base (8 * m + 2) * Assn.free (base + (8 * m + 2)) 1 := by
    simpa [show 8 * m + 3 - (8 * m + 2) = 1 by omega] using
      free_split (a := base) (k := 8 * m + 2) (n := 8 * m + 3) (by omega)
  have h1 : Assn.free base (8 * m + 2) = (base ↦ 0) * Assn.free (base + 1) (8 * m + 1) := by
    have hs := free_split (a := base) (k := 1) (n := 8 * m + 2) (by omega)
    have h1' : Assn.free base 1 = (base ↦ 0) := by simp [Assn.free, Assn.list]
    rw [h1'] at hs
    simpa [show 8 * m + 2 - 1 = 8 * m + 1 by omega] using hs
  have h2 : Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (2 * m + 1) * Assn.free (base + (2 * m + 2)) (6 * m) := by
    simpa [show base + 1 + (2 * m + 1) = base + (2 * m + 2) by omega,
      show 8 * m + 1 - (2 * m + 1) = 6 * m by omega] using
      free_split (a := base + 1) (k := 2 * m + 1) (n := 8 * m + 1) (by omega)
  have h3 : Assn.free (base + (2 * m + 2)) (6 * m) =
      Assn.free (base + (2 * m + 2)) (2 * m) * Assn.free (base + (4 * m + 2)) (4 * m) := by
    simpa [show base + (2 * m + 2) + 2 * m = base + (4 * m + 2) by omega,
      show 6 * m - 2 * m = 4 * m by omega] using
      free_split (a := base + (2 * m + 2)) (k := 2 * m) (n := 6 * m) (by omega)
  rw [h0, h1, h2, h3]
  simp only [mul_assoc]

private theorem free_forScr_tail_blocks (base m : ℕ) :
    Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (2 * m + 1) *
      Assn.free (base + (2 * m + 2)) (2 * m) *
      Assn.free (base + (4 * m + 2)) (4 * m) := by
  have h2 : Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (2 * m + 1) * Assn.free (base + (2 * m + 2)) (6 * m) := by
    simpa [show base + 1 + (2 * m + 1) = base + (2 * m + 2) by omega,
      show 8 * m + 1 - (2 * m + 1) = 6 * m by omega] using
      free_split (a := base + 1) (k := 2 * m + 1) (n := 8 * m + 1) (by omega)
  have h3 : Assn.free (base + (2 * m + 2)) (6 * m) =
      Assn.free (base + (2 * m + 2)) (2 * m) * Assn.free (base + (4 * m + 2)) (4 * m) := by
    simpa [show base + (2 * m + 2) + 2 * m = base + (4 * m + 2) by omega,
      show 6 * m - 2 * m = 4 * m by omega] using
      free_split (a := base + (2 * m + 2)) (k := 2 * m) (n := 6 * m) (by omega)
  rw [h2, h3]
  simp only [mul_assoc]

/-- Pure postcondition bundle of `alg1ForPrep`. -/
structure Alg1ForPrepPost (D : Alg1ForPrepABData) (kAB V : ℕ)
    (eList abBits eu ev vNode actBuf lu lv : List ℕ) : Prop where
  kAB_eq : kAB = D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β
  K_le : kAB + D.phiL.length ≤ D.cfg.m
  eList_len : eList.length = kAB + D.phiL.length
  eList_nd : eList.Nodup
  eList_lt : ∀ e ∈ eList, e < D.cfg.m
  abBits_len : abBits.length = kAB
  abBits_spec : ∀ i, i < kAB → abBits.getD i 0 < 2 ∧
    ∃ he : eList.getD i 0 < D.cfg.m,
      D.χ ⟨eList.getD i 0, he⟩ = some (colorOfBit D.α D.β (abBits.getD i 0))
  ab_surj : ∀ e : Fin D.cfg.m, D.χ e = some D.α ∨ D.χ e = some D.β →
    ∃ i < kAB, eList.getD i 0 = e.1
  phi_mem : ∀ j, j < D.phiL.length → ∃ he : eList.getD (kAB + j) 0 < D.cfg.m,
    ⟨eList.getD (kAB + j) 0, he⟩ ∈ D.Φ
  phi_surj : ∀ e ∈ D.Φ, ∃ j < D.phiL.length, eList.getD (kAB + j) 0 = e.1
  eu_len : eu.length = eList.length
  ev_len : ev.length = eList.length
  ends_spec : ∀ i, i < eList.length → ∃ hu : eu.getD i 0 < D.cfg.n, ∃ hv : ev.getD i 0 < D.cfg.n,
    ∃ he : eList.getD i 0 < D.cfg.m,
      D.G.ends ⟨eList.getD i 0, he⟩ = s(⟨eu.getD i 0, hu⟩, ⟨ev.getD i 0, hv⟩)
  vNodeInv : VNodeInv D.cfg.n (2 * eList.length) V vNode actBuf
  lu_len : lu.length = eList.length
  lv_len : lv.length = eList.length
  map_spec : ∀ i < eList.length, lu.getD i 0 < V ∧ lv.getD i 0 < V ∧
    actBuf.getD (lu.getD i 0) 0 = eu.getD i 0 ∧
    actBuf.getD (lv.getD i 0) 0 = ev.getD i 0

wram_def alg1ForPrep (fPrepAB fFillEnds fMapVerts : ℕ)
    (bh, m, α, β, phiBase, kPhi, vNodeBase, forScr) {
  eIds := forScr + 1
  bitBase := forScr + (m + 2)
  euBase := forScr + (2 * m + 2)
  evBase := forScr + (3 * m + 2)
  actVertBase := forScr + (4 * m + 2)
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  kAB := fPrepAB(bh, α, β, phiBase, kPhi, eIds, bitBase)
  K := kAB + kPhi
  r := fFillEnds(bh, eIds, K, euBase, evBase)
  V := fMapVerts(euBase, evBase, K, vNodeBase, actVertBase, luBase, lvBase)
  mem[forScr] := V
  return kAB
}

def alg1ForPrepSpec : Spec Alg1ForPrepABData where
  pre D args := ⨆ (bh : ℕ) (phiBase : ℕ) (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [bh, D.cfg.m, D.α, D.β, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      D.phiL.Nodup ∧ (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.Φ ∧ D.χ ⟨e, he⟩ = none) ∧
      (∀ e ∈ D.Φ, e.1 ∈ D.phiL)⌝ *
    bipBase bh D.cfg D.G D.χ *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (8 * D.cfg.m + 3)
  post D args kAB := ⨆ (bh : ℕ) (phiBase : ℕ) (vNodeBase : ℕ) (forScr : ℕ)
      (V : ℕ) (eList : List ℕ) (abBits : List ℕ) (eu : List ℕ) (ev : List ℕ)
      (vNode : List ℕ) (actBuf : List ℕ) (lu : List ℕ) (lv : List ℕ),
    ⌜args = [bh, D.cfg.m, D.α, D.β, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      Alg1ForPrepPost D kAB V eList abBits eu ev vNode actBuf lu lv⌝ *
    bipBase bh D.cfg D.G D.χ *
    Assn.list phiBase D.phiL *
    (forScr ↦ V) *
    Assn.list vNodeBase vNode *
    alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv *
    Assn.free (forScr + (8 * D.cfg.m + 2)) 1

theorem alg1ForPrep_meets {w : ℕ} {p : Program} {f fPrepAB fFillEnds fMapVerts : ℕ}
    {K1 K2 K3 : ℕ}
    (hp : p.procs[f]? = some (alg1ForPrep fPrepAB fFillEnds fMapVerts))
    (h1 : Meets w p fPrepAB (alg1ForPrepABSpec.withCost fun D _ =>
      K1 * (D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1)))
    (h2 : Meets w p fFillEnds (alg1ForFillEndsSpec.withCost fun x _ => K2 * (x.2.2.2.length + 1)))
    (h3 : Meets w p fMapVerts (pathUFMapVertsSpec.withCost fun x _ => K3 * (x.2.1 + 1))) :
    Meets w p f (alg1ForPrepSpec.withCost fun D _ =>
      (K1 + K2 + K3 + 20) * (D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1) + 120) := by
  sep_enter D with hα hβ hαβ hphiNd hphiMem hphiSurj
  have hfs_list : Assn.free forScr (8 * D.cfg.m + 3) =
      Assn.list forScr (List.replicate (8 * D.cfg.m + 3) 0) := rfl
  sep_apply hfs_list.le
  sep_words
  have hfs_bound : forScr + (8 * D.cfg.m + 3) ≤ 2 ^ w := by
    have hne : List.replicate (8 * D.cfg.m + 3) 0 ≠ [] := by simp
    have := hwords_10 hne
    simpa only [List.length_replicate] using this
  have hfs_back : Assn.list forScr (List.replicate (8 * D.cfg.m + 3) 0) =
      Assn.free forScr (8 * D.cfg.m + 3) := rfl
  sep_apply hfs_back.le
  sep_apply (free_forScr_prep_blocks forScr D.cfg.m).le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Block 1: split `[forScr + 1 .. 2m + 1]` into `eIds (m + 1)` and `bitBase (m)`, call `alg1ForPrepAB`
  have hb1 : Assn.free (forScr + 1) (2 * D.cfg.m + 1) =
      Assn.free (forScr + 1) (D.cfg.m + 1) * Assn.free (forScr + (D.cfg.m + 2)) D.cfg.m := by
    simpa [show forScr + 1 + (D.cfg.m + 1) = forScr + (D.cfg.m + 2) by omega,
      show 2 * D.cfg.m + 1 - (D.cfg.m + 1) = D.cfg.m by omega] using
      free_split (a := forScr + 1) (k := D.cfg.m + 1) (n := 2 * D.cfg.m + 1) (by omega)
  sep_apply hb1.le
  sep_step from D with heListNd heListLt hKle heListL habL habSpec habSurj hphiMem2 hphiSurj2
  sep_step; subst hK
  -- Fold `abBits` + tail immediately into `alg1PrepABMem`? Keep `eIds` out for Call 2!
  have hK_le : eList.length ≤ D.cfg.m := by omega
  -- Block 2: split `[2m + 2 .. 4m + 1]` into `eu, ev`, call `alg1ForFillEnds`
  have hb2 : Assn.free (forScr + (2 * D.cfg.m + 2)) (2 * D.cfg.m) =
      Assn.free (forScr + (2 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (2 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.free (forScr + (3 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (3 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) := by
    have h1 := free_split (a := forScr + (2 * D.cfg.m + 2)) (k := D.cfg.m) (n := 2 * D.cfg.m) (by omega)
    rw [show forScr + (2 * D.cfg.m + 2) + D.cfg.m = forScr + (3 * D.cfg.m + 2) by omega,
      show 2 * D.cfg.m - D.cfg.m = D.cfg.m by omega] at h1
    rw [h1, free_split (a := forScr + (2 * D.cfg.m + 2)) hK_le,
      free_split (a := forScr + (3 * D.cfg.m + 2)) hK_le]
    simp only [mul_assoc]
  sep_apply hb2.le
  sep_step from (⟨D.cfg, D.G, D.χ, eList⟩ :
    Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × List ℕ)
    with _ heuL hevL hendsSpec
  -- Fold Block 1 (`alg1PrepABMem`) now that `eIds` is no longer needed!
  have hfold1 :
      Assn.list (forScr + 1) eList *
      Assn.free (forScr + 1 + eList.length) (D.cfg.m + 1 - eList.length) *
      Assn.list (forScr + (D.cfg.m + 2)) abBits *
      Assn.free (forScr + (D.cfg.m + 2) + kAB) (D.cfg.m - kAB) =
      alg1PrepABMem forScr D.cfg.m kAB eList abBits := rfl
  sep_apply hfold1.le
  -- Block 3: split `[4m + 2 .. 8m + 1]` into `actBuf, lu, lv`, call `pathUFMapVerts`
  have hb3 : Assn.free (forScr + (4 * D.cfg.m + 2)) (4 * D.cfg.m) =
      Assn.free (forScr + (4 * D.cfg.m + 2)) (2 * eList.length) *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * eList.length) (2 * D.cfg.m - 2 * eList.length) *
      Assn.free (forScr + (6 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (6 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.free (forScr + (7 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (7 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) := by
    have h1 := free_split (a := forScr + (4 * D.cfg.m + 2)) (k := 2 * D.cfg.m) (n := 4 * D.cfg.m) (by omega)
    rw [show forScr + (4 * D.cfg.m + 2) + 2 * D.cfg.m = forScr + (6 * D.cfg.m + 2) by omega,
      show 4 * D.cfg.m - 2 * D.cfg.m = 2 * D.cfg.m by omega] at h1
    have h2 := free_split (a := forScr + (6 * D.cfg.m + 2)) (k := D.cfg.m) (n := 2 * D.cfg.m) (by omega)
    rw [show forScr + (6 * D.cfg.m + 2) + D.cfg.m = forScr + (7 * D.cfg.m + 2) by omega,
      show 2 * D.cfg.m - D.cfg.m = D.cfg.m by omega] at h2
    rw [h1, h2, free_split (a := forScr + (4 * D.cfg.m + 2)) (by omega : 2 * eList.length ≤ 2 * D.cfg.m),
      free_split (a := forScr + (6 * D.cfg.m + 2)) hK_le,
      free_split (a := forScr + (7 * D.cfg.m + 2)) hK_le]
    simp only [mul_assoc]
  sep_apply hb3.le
  have huv_lt : ∀ i < eList.length, eu.getD i 0 < D.cfg.n ∧ ev.getD i 0 < D.cfg.n := fun i hi => by
    obtain ⟨hu, hv, _, _⟩ := hendsSpec i hi
    exact ⟨hu, hv⟩
  sep_step from (D.cfg.n, eList.length, eu, ev) with _ hVN hluL hlvL hmapSpec
  -- Fold Block 2 (`alg1PrepEndsMem`) and Block 3 (`alg1PrepMapMem`), then combine into `alg1ForPrepMem`
  have hactL : actBuf.length = 2 * eList.length := hVN.actBuf_len
  have hfold2 :
      Assn.list (forScr + (2 * D.cfg.m + 2)) eu *
      Assn.free (forScr + (2 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (3 * D.cfg.m + 2)) ev *
      Assn.free (forScr + (3 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) =
      alg1PrepEndsMem forScr D.cfg.m eu ev := by
    unfold alg1PrepEndsMem; rw [heuL, hevL]
  have hfold3 :
      Assn.list (forScr + (4 * D.cfg.m + 2)) actBuf *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * eList.length) (2 * D.cfg.m - 2 * eList.length) *
      Assn.list (forScr + (6 * D.cfg.m + 2)) lu *
      Assn.free (forScr + (6 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (7 * D.cfg.m + 2)) lv *
      Assn.free (forScr + (7 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) =
      alg1PrepMapMem forScr D.cfg.m actBuf lu lv := by
    unfold alg1PrepMapMem; rw [hactL, hluL, hlvL]
  have hfoldAll :
      alg1PrepABMem forScr D.cfg.m kAB eList abBits *
      alg1PrepEndsMem forScr D.cfg.m eu ev *
      alg1PrepMapMem forScr D.cfg.m actBuf lu lv =
      alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv := rfl
  sep_apply hfold2.le
  sep_apply hfold3.le
  sep_apply hfoldAll.le
  have hV_le_n : V ≤ D.cfg.n := hVN.v_le_n
  sep_step
  have hpost : Alg1ForPrepPost D kAB V eList abBits eu ev vNode actBuf lu lv :=
    ⟨hkAB, by omega, by omega, heListNd, heListLt, by omega,
      fun i hi => habSpec i (by omega), fun e hc => by
        obtain ⟨i, hi, heq⟩ := habSurj e hc; exact ⟨i, by omega, heq⟩,
      fun j hj => by simpa [hkAB] using hphiMem2 j hj,
      fun e heΦ => by
        obtain ⟨j, hj, heq⟩ := hphiSurj2 e heΦ; exact ⟨j, hj, by simpa [hkAB] using heq⟩,
      heuL, hevL, hendsSpec, hVN, hluL, hlvL, hmapSpec⟩
  sep_run
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8 hwords_9 hwords_10
    hwords_11 hwords_12 hwords_13 hwords_14 hwords_15 hwords_16 hwords_17 hwords_18
  push_cast [heListL, hkAB]
  nlinarith only []

theorem alg1ForPrep_meetsO {w : ℕ} {p : Program} {f fPrepAB fFillEnds fMapVerts : ℕ}
    (hp : p.procs[f]? = some (alg1ForPrep fPrepAB fFillEnds fMapVerts))
    (h1 : MeetsO w p fPrepAB alg1ForPrepABSpec fun D _ =>
      D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1)
    (h2 : MeetsO w p fFillEnds alg1ForFillEndsSpec fun x _ => x.2.2.2.length + 1)
    (h3 : MeetsO w p fMapVerts pathUFMapVertsSpec fun x _ => x.2.1 + 1) :
    MeetsO w p f alg1ForPrepSpec fun D _ =>
      D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1 := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨K3, hK3⟩ := h3
  exact MeetsO.of_meets (alg1ForPrep_meets hp hK1 hK2 hK3)
    ⟨K1 + K2 + K3 + 140, fun _ => by dsimp only; nlinarith⟩

/-! ### 2. `alg1ForFinish`: write-back, unmap vertices, clear aux buffers -/

wram_def alg1ForFinish (fWriteBack fUnmapVerts fClearAux : ℕ)
    (bh, m, kAB, K, V, vNodeBase, forScr, outSBase) {
  eIds := forScr + 1
  bitBase := forScr + (m + 2)
  euBase := forScr + (2 * m + 2)
  evBase := forScr + (3 * m + 2)
  actVertBase := forScr + (4 * m + 2)
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  outBase := forScr + (26 * m + 2)
  nCol := fWriteBack(bh, eIds, outBase, kAB, K, outSBase)
  r := fUnmapVerts(vNodeBase, actVertBase, luBase, lvBase, V, K)
  r := fClearAux(eIds, euBase, evBase, outBase, bitBase, K, kAB)
  return nCol
}

structure Alg1ForFinishData where
  wb : Alg1WriteBackData
  abBits : List ℕ
  eu : List ℕ
  ev : List ℕ
  vNode : List ℕ
  actBuf : List ℕ

def alg1ForFinishSpec : Spec Alg1ForFinishData where
  pre D args := ⨆ (bh : ℕ) (vNodeBase : ℕ) (forScr : ℕ) (outSBase : ℕ),
    ⌜args = [bh, D.wb.cfg.m, D.wb.kAB, D.wb.M.K, D.wb.M.V, vNodeBase, forScr, outSBase] ∧
      D.wb.G.edges = Finset.univ ∧
      D.wb.kAB + D.wb.kPhi = D.wb.M.K ∧
      D.wb.M.K ≤ D.wb.cfg.m ∧
      D.wb.kPhi ≤ D.wb.outSOld.length ∧
      D.wb.G.IsPartialColoring D.wb.cfg.Δ D.wb.χ_final ∧
      (∀ e : Fin D.wb.cfg.m, (¬ ∃ j, ∃ hj : j < D.wb.M.K, D.wb.M.globE j hj = e) →
        D.wb.χ_mid e = D.wb.χ_final e) ∧
      D.wb.out.length = D.wb.M.K ∧
      (∀ i (hi : i < D.wb.M.K), D.wb.out.getD i 0 = optColorWord (D.wb.χ_final (D.wb.M.globE i hi))) ∧
      D.abBits.length = D.wb.kAB ∧
      D.eu.length = D.wb.M.K ∧ D.ev.length = D.wb.M.K ∧
      VNodeInv D.wb.cfg.n (2 * D.wb.M.K) D.wb.M.V D.vNode D.actBuf⌝ *
    bipBase bh D.wb.cfg D.wb.G D.wb.χ_mid *
    Assn.list vNodeBase D.vNode *
    alg1ForPrepMem forScr D.wb.cfg.m D.wb.kAB D.wb.M.edgeId D.abBits D.eu D.ev D.actBuf
      D.wb.M.edgeLU D.wb.M.edgeLV *
    Assn.list (forScr + (26 * D.wb.cfg.m + 2)) D.wb.out *
    Assn.free (forScr + (26 * D.wb.cfg.m + 2) + D.wb.M.K) (D.wb.cfg.m - D.wb.M.K) *
    Assn.free (forScr + (27 * D.wb.cfg.m + 2)) 1 *
    Assn.list outSBase D.wb.outSOld
  post D args nCol := ⨆ (bh : ℕ) (vNodeBase : ℕ) (forScr : ℕ) (outSBase : ℕ) (colPhi : List ℕ),
    ⌜args = [bh, D.wb.cfg.m, D.wb.kAB, D.wb.M.K, D.wb.M.V, vNodeBase, forScr, outSBase] ∧
      nCol = colPhi.length ∧ nCol ≤ D.wb.kPhi ∧ colPhi.Nodup ∧
      (∀ e ∈ colPhi, ∃ j < D.wb.kPhi, ∃ hK : D.wb.kAB + j < D.wb.M.K,
        e = (D.wb.M.globE (D.wb.kAB + j) hK).1 ∧
        D.wb.χ_final (D.wb.M.globE (D.wb.kAB + j) hK) ≠ none) ∧
      (∀ j < D.wb.kPhi, ∀ hK : D.wb.kAB + j < D.wb.M.K,
        D.wb.χ_final (D.wb.M.globE (D.wb.kAB + j) hK) ≠ none →
        (D.wb.M.globE (D.wb.kAB + j) hK).1 ∈ colPhi)⌝ *
    bipBase bh D.wb.cfg D.wb.G D.wb.χ_final *
    Assn.free vNodeBase D.wb.cfg.n *
    Assn.free (forScr + 1) (8 * D.wb.cfg.m + 1) *
    Assn.free (forScr + (26 * D.wb.cfg.m + 2)) D.wb.cfg.m *
    Assn.free (forScr + (27 * D.wb.cfg.m + 2)) 1 *
    Assn.list outSBase (colPhi ++ D.wb.outSOld.drop nCol)

theorem alg1ForFinish_meets {w : ℕ} {p : Program} {f fWriteBack fUnmapVerts fClearAux : ℕ}
    {K1 K2 K3 : ℕ} (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForFinish fWriteBack fUnmapVerts fClearAux))
    (h1 : Meets w p fWriteBack (alg1ForWriteBackSpec.withCost fun D _ => K1 * (D.M.K + 1)))
    (h2 : Meets w p fUnmapVerts (pathUFUnmapVertsSpec.withCost fun x _ => K2 * (x.2.1 + x.2.2.1 + 1)))
    (h3 : Meets w p fClearAux (alg1ForClearAuxSpec.withCost fun x _ => K3 * (x.1.length + x.2.2.2.2.length + 1))) :
    Meets w p f (alg1ForFinishSpec.withCost fun D _ =>
      (K1 + 3 * K2 + 2 * K3 + 20) * (D.wb.M.K + 1) + 120) := by
  sep_enter D with huniv hsum hKle hkPhi_out hfinal hagree houtL houtSpec habL heuL hevL hVN
  have hguard : Assn.free (forScr + (27 * D.wb.cfg.m + 2)) 1 =
      (forScr + (27 * D.wb.cfg.m + 2) ↦ 0) := by simp [Assn.free, Assn.list]
  sep_apply hguard.le
  sep_words
  have hguard_w : forScr + (27 * D.wb.cfg.m + 2) < 2 ^ w := by wr_omega
  have hguard_back : (forScr + (27 * D.wb.cfg.m + 2) ↦ 0) =
      Assn.free (forScr + (27 * D.wb.cfg.m + 2)) 1 := hguard.symm
  sep_apply hguard_back.le
  have hV_le_2K : D.wb.M.V ≤ 2 * D.wb.M.K := hVN.v_le_cap
  have heIdL : D.wb.M.edgeId.length = D.wb.M.K := D.wb.M.edgeId_len
  have hluL : D.wb.M.edgeLU.length = D.wb.M.K := D.wb.M.edgeLU_len
  have hlvL : D.wb.M.edgeLV.length = D.wb.M.K := D.wb.M.edgeLV_len
  have hactL : D.actBuf.length = 2 * D.wb.M.K := hVN.actBuf_len
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Unfold `alg1ForPrepMem` into its 3 compact blocks
  have htop : alg1ForPrepMem forScr D.wb.cfg.m D.wb.kAB D.wb.M.edgeId D.abBits D.eu D.ev D.actBuf
      D.wb.M.edgeLU D.wb.M.edgeLV =
      alg1PrepABMem forScr D.wb.cfg.m D.wb.kAB D.wb.M.edgeId D.abBits *
      alg1PrepEndsMem forScr D.wb.cfg.m D.eu D.ev *
      alg1PrepMapMem forScr D.wb.cfg.m D.actBuf D.wb.M.edgeLU D.wb.M.edgeLV := rfl
  sep_apply htop.le
  -- Call 1: unfold `alg1PrepABMem` to expose `eIds` for `alg1ForWriteBack`
  have hab_unf : alg1PrepABMem forScr D.wb.cfg.m D.wb.kAB D.wb.M.edgeId D.abBits =
      Assn.list (forScr + 1) D.wb.M.edgeId *
      Assn.free (forScr + 1 + D.wb.M.K) (D.wb.cfg.m + 1 - D.wb.M.K) *
      Assn.list (forScr + (D.wb.cfg.m + 2)) D.abBits *
      Assn.free (forScr + (D.wb.cfg.m + 2) + D.wb.kAB) (D.wb.cfg.m - D.wb.kAB) := by
    unfold alg1PrepABMem; rw [heIdL]
  sep_apply hab_unf.le
  sep_step from D.wb with hcolLe hcolNd hcolMem hcolSurj
  -- Call 2: unfold `alg1PrepMapMem` to expose `actBuf, lu, lv` for `pathUFUnmapVerts`, then rejoin Block 3!
  have hmap_unf : alg1PrepMapMem forScr D.wb.cfg.m D.actBuf D.wb.M.edgeLU D.wb.M.edgeLV =
      Assn.list (forScr + (4 * D.wb.cfg.m + 2)) D.actBuf *
      Assn.free (forScr + (4 * D.wb.cfg.m + 2) + 2 * D.wb.M.K) (2 * D.wb.cfg.m - 2 * D.wb.M.K) *
      Assn.list (forScr + (6 * D.wb.cfg.m + 2)) D.wb.M.edgeLU *
      Assn.free (forScr + (6 * D.wb.cfg.m + 2) + D.wb.M.K) (D.wb.cfg.m - D.wb.M.K) *
      Assn.list (forScr + (7 * D.wb.cfg.m + 2)) D.wb.M.edgeLV *
      Assn.free (forScr + (7 * D.wb.cfg.m + 2) + D.wb.M.K) (D.wb.cfg.m - D.wb.M.K) := by
    unfold alg1PrepMapMem; rw [hactL, hluL, hlvL]
  sep_apply hmap_unf.le
  sep_step from (D.wb.cfg.n, D.wb.M.V, D.wb.M.K, D.vNode, D.actBuf, D.wb.M.edgeLU, D.wb.M.edgeLV)
  sep_apply (free_split (a := forScr + (4 * D.wb.cfg.m + 2)) (by omega : 2 * D.wb.M.K ≤ 2 * D.wb.cfg.m)).symm.le
  sep_apply (free_split (a := forScr + (6 * D.wb.cfg.m + 2)) hKle).symm.le
  sep_apply (free_split (a := forScr + (7 * D.wb.cfg.m + 2)) hKle).symm.le
  have hblk3 :
      Assn.free (forScr + (4 * D.wb.cfg.m + 2)) (2 * D.wb.cfg.m) *
      Assn.free (forScr + (6 * D.wb.cfg.m + 2)) D.wb.cfg.m *
      Assn.free (forScr + (7 * D.wb.cfg.m + 2)) D.wb.cfg.m =
      Assn.free (forScr + (4 * D.wb.cfg.m + 2)) (4 * D.wb.cfg.m) := by
    have h1 := free_split (a := forScr + (4 * D.wb.cfg.m + 2)) (k := 2 * D.wb.cfg.m) (n := 4 * D.wb.cfg.m) (by omega)
    rw [show forScr + (4 * D.wb.cfg.m + 2) + 2 * D.wb.cfg.m = forScr + (6 * D.wb.cfg.m + 2) by omega,
      show 4 * D.wb.cfg.m - 2 * D.wb.cfg.m = 2 * D.wb.cfg.m by omega] at h1
    have h2 := free_split (a := forScr + (6 * D.wb.cfg.m + 2)) (k := D.wb.cfg.m) (n := 2 * D.wb.cfg.m) (by omega)
    rw [show forScr + (6 * D.wb.cfg.m + 2) + D.wb.cfg.m = forScr + (7 * D.wb.cfg.m + 2) by omega,
      show 2 * D.wb.cfg.m - D.wb.cfg.m = D.wb.cfg.m by omega] at h2
    rw [h1, h2]; simp only [mul_assoc]
  sep_apply hblk3.le
  -- Call 3: unfold `alg1PrepEndsMem` for `alg1ForClearAux`, then rejoin Blocks 1, 2, and `outBase`!
  have hends_unf : alg1PrepEndsMem forScr D.wb.cfg.m D.eu D.ev =
      Assn.list (forScr + (2 * D.wb.cfg.m + 2)) D.eu *
      Assn.free (forScr + (2 * D.wb.cfg.m + 2) + D.wb.M.K) (D.wb.cfg.m - D.wb.M.K) *
      Assn.list (forScr + (3 * D.wb.cfg.m + 2)) D.ev *
      Assn.free (forScr + (3 * D.wb.cfg.m + 2) + D.wb.M.K) (D.wb.cfg.m - D.wb.M.K) := by
    unfold alg1PrepEndsMem; rw [heuL, hevL]
  sep_apply hends_unf.le
  sep_step from (D.wb.M.edgeId, D.eu, D.ev, D.wb.out, D.abBits)
  have hf_eIds : Assn.free (forScr + 1) D.wb.M.edgeId.length = Assn.free (forScr + 1) D.wb.M.K := by rw [heIdL]
  have hf_eu : Assn.free (forScr + (2 * D.wb.cfg.m + 2)) D.wb.M.edgeId.length =
      Assn.free (forScr + (2 * D.wb.cfg.m + 2)) D.wb.M.K := by rw [heIdL]
  have hf_ev : Assn.free (forScr + (3 * D.wb.cfg.m + 2)) D.wb.M.edgeId.length =
      Assn.free (forScr + (3 * D.wb.cfg.m + 2)) D.wb.M.K := by rw [heIdL]
  have hf_out : Assn.free (forScr + (26 * D.wb.cfg.m + 2)) D.wb.M.edgeId.length =
      Assn.free (forScr + (26 * D.wb.cfg.m + 2)) D.wb.M.K := by rw [heIdL]
  have hf_bit : Assn.free (forScr + (D.wb.cfg.m + 2)) D.abBits.length =
      Assn.free (forScr + (D.wb.cfg.m + 2)) D.wb.kAB := by rw [habL]
  sep_apply hf_eIds.le; sep_apply hf_eu.le; sep_apply hf_ev.le
  sep_apply hf_out.le; sep_apply hf_bit.le
  sep_apply (free_split (a := forScr + 1) (by omega : D.wb.M.K ≤ D.wb.cfg.m + 1)).symm.le
  sep_apply (free_split (a := forScr + (D.wb.cfg.m + 2)) (by omega : D.wb.kAB ≤ D.wb.cfg.m)).symm.le
  sep_apply (free_split (a := forScr + (2 * D.wb.cfg.m + 2)) hKle).symm.le
  sep_apply (free_split (a := forScr + (3 * D.wb.cfg.m + 2)) hKle).symm.le
  sep_apply (free_split (a := forScr + (26 * D.wb.cfg.m + 2)) hKle).symm.le
  have hblk1 :
      Assn.free (forScr + 1) (D.wb.cfg.m + 1) * Assn.free (forScr + (D.wb.cfg.m + 2)) D.wb.cfg.m =
      Assn.free (forScr + 1) (2 * D.wb.cfg.m + 1) := by
    simpa [show forScr + 1 + (D.wb.cfg.m + 1) = forScr + (D.wb.cfg.m + 2) by omega,
      show 2 * D.wb.cfg.m + 1 - (D.wb.cfg.m + 1) = D.wb.cfg.m by omega] using
      (free_split (a := forScr + 1) (k := D.wb.cfg.m + 1) (n := 2 * D.wb.cfg.m + 1) (by omega)).symm
  have hblk2 :
      Assn.free (forScr + (2 * D.wb.cfg.m + 2)) D.wb.cfg.m *
      Assn.free (forScr + (3 * D.wb.cfg.m + 2)) D.wb.cfg.m =
      Assn.free (forScr + (2 * D.wb.cfg.m + 2)) (2 * D.wb.cfg.m) := by
    simpa [show forScr + (2 * D.wb.cfg.m + 2) + D.wb.cfg.m = forScr + (3 * D.wb.cfg.m + 2) by omega,
      show 2 * D.wb.cfg.m - D.wb.cfg.m = D.wb.cfg.m by omega] using
      (free_split (a := forScr + (2 * D.wb.cfg.m + 2)) (k := D.wb.cfg.m) (n := 2 * D.wb.cfg.m) (by omega)).symm
  sep_apply hblk1.le
  sep_apply hblk2.le
  sep_apply (free_forScr_tail_blocks forScr D.wb.cfg.m).symm.le
  sep_run
  push_cast [heIdL, habL]
  nlinarith only [hV_le_2K, hsum]

theorem alg1ForFinish_meetsO {w : ℕ} {p : Program} {f fWriteBack fUnmapVerts fClearAux : ℕ}
    (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForFinish fWriteBack fUnmapVerts fClearAux))
    (h1 : MeetsO w p fWriteBack alg1ForWriteBackSpec fun D _ => D.M.K + 1)
    (h2 : MeetsO w p fUnmapVerts pathUFUnmapVertsSpec fun x _ => x.2.1 + x.2.2.1 + 1)
    (h3 : MeetsO w p fClearAux alg1ForClearAuxSpec fun x _ => x.1.length + x.2.2.2.2.length + 1) :
    MeetsO w p f alg1ForFinishSpec fun D _ => D.wb.M.K + 1 := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨K3, hK3⟩ := h3
  exact MeetsO.of_meets (alg1ForFinish_meets hw hp hK1 hK2 hK3)
    ⟨K1 + 3 * K2 + 2 * K3 + 140, fun _ => by dsimp only; nlinarith⟩

/-! ### 3. `alg1ForLoop`: full Algorithm 1 `for` loop on `bipBase` -/

wram_def alg1ForLoop (fPrep fRunFor fFinish : ℕ)
    (bh, m, α, β, phiBase, kPhi, vNodeBase, forScr, outSBase) {
  kAB := fPrep(bh, m, α, β, phiBase, kPhi, vNodeBase, forScr)
  V := mem[forScr]
  mem[forScr] := 0
  K := kAB + kPhi
  bitBase := forScr + (m + 2)
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  ufA := forScr + (8 * m + 2)
  ebBase := forScr + (22 * m + 2)
  actBase := forScr + (23 * m + 2)
  incBase := forScr + (24 * m + 2)
  outBase := forScr + (26 * m + 2)
  r := fRunFor(ufA, V, ebBase, luBase, lvBase, bitBase, actBase, incBase, outBase, kAB, kPhi, K, α, β)
  nCol := fFinish(bh, m, kAB, K, V, vNodeBase, forScr, outSBase)
  return nCol
}

/-- Input data for `alg1ForLoop`. -/
structure Alg1ForLoopData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  U : Finset (Fin cfg.m)
  χ₀ : Fin cfg.m → Option ℕ
  α : ℕ
  β : ℕ
  stMid : BipExtState (Fin cfg.m)
  ch₀ : BipExtChoices G cfg.Δ
  phiL : List ℕ
  outSOld : List ℕ

/-- Specification of `alg1ForLoop`: runs Algorithm 1's `for` loop on `bipBase`, updating `stMid.χ`
to `fRes.χ` (for some valid `ch : BipExtChoices G cfg.Δ`, `fRes = forLoopRun G cfg.Δ ch α β (initForLoopState stMid)`),
writing `fRes.colored` into `outSBase`, and returning `vNodeBase` and `forScr` completely zeroed. -/
def alg1ForLoopSpec : Spec Alg1ForLoopData where
  pre D args := ⨆ (bh : ℕ) (phiBase : ℕ) (vNodeBase : ℕ) (forScr : ℕ) (outSBase : ℕ),
    ⌜args = [bh, D.cfg.m, D.α, D.β, phiBase, D.phiL.length, vNodeBase, forScr, outSBase] ∧
      D.G.toSimpleGraph.IsBipartite ∧ D.G.IsMatching D.U ∧
      WhileInv D.G D.cfg.Δ D.U D.χ₀ D.α D.β D.stMid ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      D.phiL.Nodup ∧ (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.stMid.Φ) ∧
      (∀ e ∈ D.stMid.Φ, e.1 ∈ D.phiL) ∧
      D.phiL.length ≤ D.outSOld.length⌝ *
    bipBase bh D.cfg D.G D.stMid.χ *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (alg1ForScratchSize D.cfg.m) *
    Assn.list outSBase D.outSOld
  post D args nCol := ⨆ (bh : ℕ) (phiBase : ℕ) (vNodeBase : ℕ) (forScr : ℕ) (outSBase : ℕ)
      (ch : BipExtChoices D.G D.cfg.Δ) (colPhi : List ℕ),
    let fRes := forLoopRun D.G D.cfg.Δ ch D.α D.β (initForLoopState D.stMid)
    ⌜args = [bh, D.cfg.m, D.α, D.β, phiBase, D.phiL.length, vNodeBase, forScr, outSBase] ∧
      nCol = colPhi.length ∧ nCol ≤ D.phiL.length ∧ colPhi.Nodup ∧
      (∀ e ∈ colPhi, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ fRes.colored) ∧
      (∀ e ∈ fRes.colored, e.1 ∈ colPhi)⌝ *
    bipBase bh D.cfg D.G fRes.χ *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (alg1ForScratchSize D.cfg.m) *
    Assn.list outSBase (colPhi ++ D.outSOld.drop nCol)

private theorem forLoopRun_colored_iff_ne_none {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} {U : Finset (Fin m)} {χ₀ : Fin m → Option ℕ} {stMid : BipExtState (Fin m)}
    {ch : BipExtChoices G Δ}
    (hbip : G.toSimpleGraph.IsBipartite) (hU : G.IsMatching U)
    (hinv : WhileInv G Δ U χ₀ α β stMid)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) :
    let fRes := forLoopRun G Δ ch α β (initForLoopState stMid)
    fRes.colored ⊆ stMid.Φ ∧
    (∀ e ∈ stMid.Φ, fRes.χ e ≠ none ↔ e ∈ fRes.colored) := by
  intro fRes
  have hF := forLoopRun_steps_eq_card (ch := ch) hbip (hU.subset hinv.Phi_sub) hα hβ
    (initForLoopState stMid) (forInv_init hinv) (by simp [initForLoopState])
  have hsub : fRes.colored ⊆ stMid.Φ := hF.2.1.colored_sub
  refine ⟨hsub, fun e heΦ => ?_⟩
  constructor
  · intro hne
    by_contra hnotF
    have hmid0 : stMid.χ e = none := (forInv_init hinv).Phi'_uncolored e heΦ
    have haux : ∀ (st : ForLoopState (Fin m)), e ∉ st.colored → st.χ e = none →
        e ∉ (forLoopRun G Δ ch α β st).colored → (forLoopRun G Δ ch α β st).χ e = none := by
      intro st
      induction hk : st.Φ'.card using Nat.strong_induction_on generalizing st with
      | ind k ih =>
        intro hnc hst0 hnf
        by_cases hne' : st.Φ'.Nonempty
        · rw [forLoopRun_nonempty G Δ ch α β hne'] at hnf ⊢
          set e' := ch.pickPhi st.Φ' hne'
          have he' := ch.pickPhi_mem st.Φ' hne'
          have hlt : (forLoopStep G Δ α β st e').Φ'.card < k := by
            rw [← hk]; exact forLoopStep_card_lt G Δ α β st he'
          have hmono : ∀ s : ForLoopState (Fin m), s.colored ⊆ (forLoopRun G Δ ch α β s).colored := by
            intro s
            induction hm : s.Φ'.card using Nat.strong_induction_on generalizing s with
            | ind m' ihm =>
              by_cases hms : s.Φ'.Nonempty
              · rw [forLoopRun_nonempty G Δ ch α β hms]
                have hlt' : (forLoopStep G Δ α β s (ch.pickPhi s.Φ' hms)).Φ'.card < m' := by
                  rw [← hm]; exact forLoopStep_card_lt G Δ α β s (ch.pickPhi_mem s.Φ' hms)
                have h1 : s.colored ⊆ (forLoopStep G Δ α β s (ch.pickPhi s.Φ' hms)).colored := by
                  classical
                  unfold forLoopStep; dsimp only; split_ifs <;> simp [Finset.subset_insert]
                exact h1.trans (ihm _ hlt' _ rfl)
              · rw [Finset.not_nonempty_iff_eq_empty] at hms
                rw [forLoopRun_empty G Δ ch α β hms]
          have hnc' : e ∉ (forLoopStep G Δ α β st e').colored := fun h => hnf (hmono _ h)
          have hst0' : (forLoopStep G Δ α β st e').χ e = none := by
            classical
            unfold forLoopStep at hnc' ⊢; dsimp only at hnc' ⊢
            split_ifs at hnc' ⊢ <;> dsimp only at hnc' ⊢
            · have hee' : e ≠ e' := fun h => hnc' (by simp [h])
              rw [Function.update_of_ne hee']; exact hst0
            · have hee' : e ≠ e' := fun h => hnc' (by simp [h])
              rw [Function.update_of_ne hee']; exact hst0
            · have hee' : e ≠ e' := fun h => hnc' (by simp [h])
              rw [Function.update_of_ne hee', flipPath_eq_none_iff]; exact hst0
            · exact hst0
          exact ih _ hlt _ rfl hnc' hst0' hnf
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'
          rw [forLoopRun_empty G Δ ch α β hne']; exact hst0
    exact hne (haux (initForLoopState stMid) (by simp [initForLoopState]) hmid0 hnotF)
  · intro hFmem
    exact hF.2.1.extends_mid.2.1 e hFmem

theorem alg1ForLoop_meets {w : ℕ} {p : Program} {f fPrep fRunFor fFinish : ℕ}
    {K1 K2 K3 : ℕ} (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForLoop fPrep fRunFor fFinish))
    (h1 : Meets w p fPrep (alg1ForPrepSpec.withCost fun D _ =>
      K1 * (D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1)))
    (h2 : ∀ {n m : ℕ}, Meets w p fRunFor (pathUFRunForLoopSpec (n := n) (m := m) |>.withCost fun D _ =>
      K2 * ((D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1))))
    (h3 : Meets w p fFinish (alg1ForFinishSpec.withCost fun D _ => K3 * (D.wb.M.K + 1))) :
    Meets w p f (alg1ForLoopSpec.withCost fun D _ =>
      (K1 + K2 + K3 + 20) *
        ((D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1) *
          (Nat.log 2 (max D.cfg.n 2) + 1)) + 160) := by
  sep_enter D with hbip hU hWInv hα hβ hαβ hphiNd hphiMem hphiSurj hkPhi_out
  have hfs_list : Assn.free forScr (alg1ForScratchSize D.cfg.m) =
      Assn.list forScr (List.replicate (alg1ForScratchSize D.cfg.m) 0) := rfl
  sep_apply hfs_list.le
  sep_words
  have hfs_bound : forScr + (27 * D.cfg.m + 4) ≤ 2 ^ w := by
    have hne : List.replicate (alg1ForScratchSize D.cfg.m) 0 ≠ [] := by
      simp [alg1ForScratchSize]
    have := hwords_10 hne
    simpa only [List.length_replicate, alg1ForScratchSize] using this
  have hfs_back : Assn.list forScr (List.replicate (alg1ForScratchSize D.cfg.m) 0) =
      Assn.free forScr (alg1ForScratchSize D.cfg.m) := rfl
  sep_apply hfs_back.le
  have hphiL_card : D.phiL.length = D.stMid.Φ.card := by
    have hset : D.stMid.Φ = D.phiL.attach.toFinset.image fun x =>
        (⟨x.1, (hphiMem x.1 x.2).choose⟩ : Fin D.cfg.m) := by
      ext e
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and, Subtype.exists]
      constructor
      · intro he; exact ⟨e.1, hphiSurj e he, Fin.eta e _⟩
      · rintro ⟨a, ha, rfl⟩; exact (hphiMem a ha).choose_spec
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
      List.toFinset_card_of_nodup (List.nodup_attach.mpr hphiNd), List.length_attach]
  have hphiMem' : ∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.stMid.Φ ∧ D.stMid.χ ⟨e, he⟩ = none := by
    intro e he
    obtain ⟨he_lt, hmem⟩ := hphiMem e he
    exact ⟨he_lt, hmem, (forInv_init hWInv).Phi'_uncolored _ hmem⟩
  -- Split `forScr` into prep (`8m + 3`) and rest (`19m + 1`), then re-combine the guard word into `19m + 2`
  have hsplit_prep : Assn.free forScr (alg1ForScratchSize D.cfg.m) =
      Assn.free forScr (8 * D.cfg.m + 3) *
      Assn.free (forScr + (8 * D.cfg.m + 3)) (19 * D.cfg.m + 1) := by
    simpa only [alg1ForScratchSize, show 27 * D.cfg.m + 4 - (8 * D.cfg.m + 3) = 19 * D.cfg.m + 1 by omega] using
      free_split (a := forScr) (k := 8 * D.cfg.m + 3) (n := 27 * D.cfg.m + 4) (by omega)
  have hsplit_top : Assn.free forScr (alg1ForScratchSize D.cfg.m) =
      Assn.free forScr (8 * D.cfg.m + 2) *
      Assn.free (forScr + (8 * D.cfg.m + 2)) (19 * D.cfg.m + 2) := by
    simpa only [alg1ForScratchSize, show 27 * D.cfg.m + 4 - (8 * D.cfg.m + 2) = 19 * D.cfg.m + 2 by omega] using
      free_split (a := forScr) (k := 8 * D.cfg.m + 2) (n := 27 * D.cfg.m + 4) (by omega)
  sep_apply hsplit_prep.le
  -- Call 1: `alg1ForPrep`
  let prepD : Alg1ForPrepABData :=
    { cfg := D.cfg, G := D.G, χ := D.stMid.χ, α := D.α, β := D.β, Φ := D.stMid.Φ, phiL := D.phiL }
  sep_step from prepD with hP
  obtain ⟨hkAB_eq, hKle, heListL, heListNd, heListLt, habL, habSpec, habSurj,
    hphiMem2, hphiSurj2, heuL, hevL, hendsSpec, hVN, hluL, hlvL, hmapSpec⟩ := hP
  dsimp only [prepD] at hkAB_eq hKle heListL heListNd heListLt habL habSpec habSurj hphiMem2 hphiSurj2 heuL hevL hendsSpec hVN hluL hlvL hmapSpec
  -- Recombine `Assn.free (forScr + (8m + 2)) 1 * Assn.free (forScr + (8m + 3)) (19m + 1)`
  have hmerge_run : Assn.free (forScr + (8 * D.cfg.m + 2)) 1 *
      Assn.free (forScr + (8 * D.cfg.m + 3)) (19 * D.cfg.m + 1) =
      Assn.free (forScr + (8 * D.cfg.m + 2)) (19 * D.cfg.m + 2) := by
    simpa [show forScr + (8 * D.cfg.m + 2) + 1 = forScr + (8 * D.cfg.m + 3) by omega,
      show 19 * D.cfg.m + 2 - 1 = 19 * D.cfg.m + 1 by omega] using
      (free_split (a := forScr + (8 * D.cfg.m + 2)) (k := 1) (n := 19 * D.cfg.m + 2) (by omega)).symm
  sep_apply hmerge_run.le
  -- Load `V := mem[forScr]; mem[forScr] := 0`, compute offsets (11 non-call statements)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hK hbitBase hluBase hlvBase hufA hebBase hactBase hincBase houtBase
  -- Build `PathUFMap` and `PathUFEndToEndData`
  let M : PathUFMap D.cfg.n D.cfg.m :=
    pathUFMapOfMapped eList actBuf lu lv hVN rfl heListLt heListNd hluL hlvL
      (fun i hi => (hmapSpec i hi).1) (fun i hi => (hmapSpec i hi).2.1)
  have hM_V : M.V = V := rfl
  have hM_K : M.K = eList.length := rfl
  have hsum : kAB + D.phiL.length = M.K := heListL.symm
  let ch : BipExtChoices D.G D.cfg.Δ := withFirstActivePickPhi D.ch₀ M kAB D.phiL.length hsum
  have hMG : M.MatchesGraph D.G := by
    intro i hi
    have hi' : i < eList.length := hi
    refine ⟨by rw [hwords_2]; exact Finset.mem_univ _, ?_⟩
    obtain ⟨hu, hv, he', hends⟩ := hendsSpec i hi'
    obtain ⟨hlu_lt, hlv_lt, hactU, hactV⟩ := hmapSpec i hi'
    have he_eq : M.globE i hi = ⟨eList.getD i 0, he'⟩ := by
      apply Fin.ext
      simp only [M, pathUFMapOfMapped, PathUFMap.globE]
      exact (List.getD_eq_getElem _ _ hi').symm
    have hu_eq : M.globV (M.edgeLU.getD i 0) (M.edgeLU_lt i hi) = ⟨eu.getD i 0, hu⟩ := by
      apply Fin.ext
      simp only [M, pathUFMapOfMapped, PathUFMap.globV, List.getElem_take]
      rw [← List.getD_eq_getElem _ _ (by have := hVN.actBuf_len; have := hVN.v_le_cap; omega)]
      exact hactU
    have hv_eq : M.globV (M.edgeLV.getD i 0) (M.edgeLV_lt i hi) = ⟨ev.getD i 0, hv⟩ := by
      apply Fin.ext
      simp only [M, pathUFMapOfMapped, PathUFMap.globV, List.getElem_take]
      rw [← List.getD_eq_getElem _ _ (by have := hVN.actBuf_len; have := hVN.v_le_cap; omega)]
      exact hactV
    rw [he_eq, hu_eq, hv_eq]; exact hends
  let e2eD : PathUFEndToEndData D.cfg.n D.cfg.m :=
    { M := M, G := D.G, Δ := D.cfg.Δ, U := D.U, χ₀ := D.χ₀, α := D.α, β := D.β,
      stMid := D.stMid, ch := ch, kAB := kAB, kPhi := D.phiL.length, abBits := abBits,
      outOld := List.replicate eList.length 0 }
  have hE2EVal : e2eD.Valid := by
    refine ⟨hbip, hU.subset hWInv.Phi_sub, hWInv, hMG, hα, hβ, hαβ, hsum, hVN.v_le_cap,
      habL, show (List.replicate eList.length 0).length = M.K from List.length_replicate,
      ?_, ?_, ?_, ?_, fun _ => withFirstActivePickPhi_isFirstActive D.ch₀ M kAB D.phiL.length hsum⟩
    · intro i hi
      have hi' : i < kAB := hi
      obtain ⟨hb2, he_lt, hχe⟩ := habSpec i hi'
      have hiK : i < eList.length := by omega
      have he_eq : M.globE i hiK = ⟨eList.getD i 0, he_lt⟩ := by
        apply Fin.ext
        simp only [M, pathUFMapOfMapped, PathUFMap.globE]
        exact (List.getD_eq_getElem _ _ hiK).symm
      exact ⟨hb2, by rwa [he_eq]⟩
    · intro e _ hcol
      obtain ⟨i, hi, heq⟩ := habSurj e hcol
      refine ⟨i, hi, Fin.ext ?_⟩
      change eList[i]'(by omega) = e.1
      rw [← List.getD_eq_getElem _ _ (by omega : i < eList.length)]
      exact heq
    · intro j hj
      have hj' : j < D.phiL.length := hj
      obtain ⟨he_lt, hmem⟩ := hphiMem2 j hj'
      have hjK : kAB + j < eList.length := by omega
      have he_eq : M.globE (kAB + j) hjK = ⟨eList.getD (kAB + j) 0, he_lt⟩ := by
        apply Fin.ext
        simp only [M, pathUFMapOfMapped, PathUFMap.globE]
        exact (List.getD_eq_getElem _ _ hjK).symm
      rwa [he_eq]
    · intro e heΦ
      obtain ⟨j, hj, heq⟩ := hphiSurj2 e heΦ
      refine ⟨j, hj, Fin.ext ?_⟩
      change eList[kAB + j]'(by omega) = e.1
      rw [← List.getD_eq_getElem _ _ (by omega : kAB + j < eList.length)]
      exact heq
  -- Split `alg1ForPrepMem` to expose `bitBase, luBase, lvBase`, and split `forScr + (8m + 2)`
  have htop_unf : alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv =
      alg1PrepABMem forScr D.cfg.m kAB eList abBits *
      alg1PrepEndsMem forScr D.cfg.m eu ev *
      alg1PrepMapMem forScr D.cfg.m actBuf lu lv := rfl
  sep_apply htop_unf.le
  sep_apply (alg1PrepABMem_split_bits forScr D.cfg.m kAB eList abBits).le
  sep_apply (alg1PrepMapMem_split_lulv forScr D.cfg.m actBuf lu lv).le
  have hV_le_2m : e2eD.M.V ≤ 2 * D.cfg.m := by dsimp only [e2eD, M, pathUFMapOfMapped]; have := hVN.v_le_cap; omega
  have hK_le_m : e2eD.M.K ≤ D.cfg.m := by dsimp only [e2eD, M, pathUFMapOfMapped]; omega
  sep_apply (free_forScr_run_split forScr D.cfg.m).le
  sep_apply (free_split (a := forScr + (8 * D.cfg.m + 2)) (by omega : 7 * e2eD.M.V ≤ 14 * D.cfg.m)).le
  sep_apply (free_split (a := forScr + (22 * D.cfg.m + 2)) hK_le_m).le
  sep_apply (free_split (a := forScr + (23 * D.cfg.m + 2)) (by omega : D.phiL.length ≤ D.cfg.m)).le
  sep_apply (free_split (a := forScr + (24 * D.cfg.m + 2)) hV_le_2m).le
  sep_apply (free_split (a := forScr + (26 * D.cfg.m + 2)) hK_le_m).le
  have hout0 : Assn.free (forScr + (26 * D.cfg.m + 2)) e2eD.M.K =
      Assn.list (forScr + (26 * D.cfg.m + 2)) (List.replicate eList.length 0) := rfl
  sep_apply hout0.le
  -- Call 2: `pathUFRunForLoop`
  have h2_inst := h2 (n := D.cfg.n) (m := D.cfg.m)
  sep_step from e2eD with houtL houtSpec
  -- Re-fold `alg1ForPrepMem` for `alg1ForFinish`
  sep_apply (alg1PrepABMem_split_bits forScr D.cfg.m kAB eList abBits).symm.le
  sep_apply (alg1PrepMapMem_split_lulv forScr D.cfg.m actBuf lu lv).symm.le
  sep_apply htop_unf.symm.le
  -- Call 3: `alg1ForFinish`
  have hForRes := forLoopRun_steps_eq_card (ch := ch) hbip (hU.subset hWInv.Phi_sub) hα hβ
    (initForLoopState D.stMid) (forInv_init hWInv) (by simp [initForLoopState])
  have hagree : ∀ e : Fin D.cfg.m, (¬ ∃ j, ∃ hj : j < M.K, M.globE j hj = e) →
      D.stMid.χ e = e2eD.fRes.χ e := by
    intro e hnot
    have hnotPhi : e ∉ D.stMid.Φ := fun heΦ => by
      obtain ⟨j, hj, heq⟩ := hE2EVal.phiSurj e heΦ
      have hj' : j < D.phiL.length := hj
      exact hnot ⟨kAB + j, by omega, heq⟩
    have hnotAB : D.stMid.χ e ≠ some D.α ∧ D.stMid.χ e ≠ some D.β := by
      constructor <;> intro hcol
      · obtain ⟨i, hi, heq⟩ := hE2EVal.ab_track e (by rw [hwords_2]; exact Finset.mem_univ _) (Or.inl hcol)
        have hi' : i < kAB := hi
        exact hnot ⟨i, by omega, heq⟩
      · obtain ⟨i, hi, heq⟩ := hE2EVal.ab_track e (by rw [hwords_2]; exact Finset.mem_univ _) (Or.inr hcol)
        have hi' : i < kAB := hi
        exact hnot ⟨i, by omega, heq⟩
    exact (forLoopRun_untracked_eq (ch := ch) (α := D.α) (β := D.β)
      (st := initForLoopState D.stMid) hnotPhi hnotAB).symm
  let finD : Alg1ForFinishData :=
    { wb := { cfg := D.cfg, G := D.G, M := M, χ_mid := D.stMid.χ, χ_final := e2eD.fRes.χ,
              kAB := kAB, kPhi := D.phiL.length, out := out, outSOld := D.outSOld },
      abBits := abBits, eu := eu, ev := ev, vNode := vNode, actBuf := actBuf }
  -- Split the 2 guard words into 1 (for `alg1ForFinish`) + 1 (framed)
  have hguard_split : Assn.free (forScr + (27 * D.cfg.m + 2)) 2 =
      Assn.free (forScr + (27 * D.cfg.m + 2)) 1 * Assn.free (forScr + (27 * D.cfg.m + 3)) 1 := by
    simpa [show forScr + (27 * D.cfg.m + 2) + 1 = forScr + (27 * D.cfg.m + 3) by omega] using
      free_split (a := forScr + (27 * D.cfg.m + 2)) (k := 1) (n := 2) (by omega)
  sep_apply hguard_split.le
  have hfin_ab : finD.abBits.length = finD.wb.kAB := habL
  have hfin_eu : finD.eu.length = finD.wb.M.K := heuL
  have hfin_ev : finD.ev.length = finD.wb.M.K := hevL
  have hfin_out : finD.wb.out.length = finD.wb.M.K := h_2
  have hfin_K : finD.wb.M.K ≤ finD.wb.cfg.m := hK_le_m
  have hfin_part : finD.wb.G.IsPartialColoring finD.wb.cfg.Δ finD.wb.χ_final := hForRes.2.1.isPartial
  have hfin_VN : VNodeInv finD.wb.cfg.n (2 * finD.wb.M.K) finD.wb.M.V finD.vNode finD.actBuf := hVN
  sep_step from finD with _ _ hcolNd hcolMem hcolSurj hnCol_le
  dsimp only [finD] at hcolMem hcolSurj hnCol_le
  -- Rejoin `forScr` completely back to `Assn.free forScr (alg1ForScratchSize D.cfg.m)`
  sep_apply hguard_split.symm.le
  sep_apply (free_split (a := forScr + (8 * D.cfg.m + 2)) (by omega : 7 * e2eD.M.V ≤ 14 * D.cfg.m)).symm.le
  sep_apply (free_split (a := forScr + (22 * D.cfg.m + 2)) hK_le_m).symm.le
  sep_apply (free_split (a := forScr + (23 * D.cfg.m + 2)) (by omega : D.phiL.length ≤ D.cfg.m)).symm.le
  sep_apply (free_split (a := forScr + (24 * D.cfg.m + 2)) hV_le_2m).symm.le
  sep_apply (free_forScr_run_split forScr D.cfg.m).symm.le
  have hprep_rejoin : (forScr ↦ 0) * Assn.free (forScr + 1) (8 * D.cfg.m + 1) =
      Assn.free forScr (8 * D.cfg.m + 2) := by
    have h0 : (forScr ↦ 0) = Assn.free forScr 1 := by simp [Assn.free, Assn.list]
    rw [h0]
    simpa [show 8 * D.cfg.m + 2 - 1 = 8 * D.cfg.m + 1 by omega] using
      (free_split (a := forScr) (k := 1) (n := 8 * D.cfg.m + 2) (by omega)).symm
  sep_apply hprep_rejoin.le
  sep_apply hsplit_top.symm.le
  -- Connect `colPhi` membership to `e2eD.fRes.colored`
  have hiff := forLoopRun_colored_iff_ne_none (ch := ch) hbip hU hWInv hα hβ
  have hsteps_le : e2eD.fRes.steps ≤ D.stMid.Φ.card := by
    dsimp only [PathUFEndToEndData.fRes, e2eD]
    rw [hForRes.2.2]
    exact Finset.card_le_card hiff.1
  have hmem_col : ∀ e ∈ colPhi, ∃ he : e < D.cfg.m,
      ⟨e, he⟩ ∈ (forLoopRun D.G D.cfg.Δ ch D.α D.β (initForLoopState D.stMid)).colored := by
    intro e he
    obtain ⟨j, hj, hK, rfl, hne⟩ := hcolMem e he
    have heΦ : M.globE (kAB + j) hK ∈ D.stMid.Φ := hE2EVal.phiMem j hj
    exact ⟨(M.globE (kAB + j) hK).2, (hiff.2 _ heΦ).mp hne⟩
  have hsurj_col : ∀ e ∈ (forLoopRun D.G D.cfg.Δ ch D.α D.β (initForLoopState D.stMid)).colored,
      e.1 ∈ colPhi := by
    intro e heF
    have heΦ : e ∈ D.stMid.Φ := hiff.1 heF
    obtain ⟨j, hj, heq⟩ := hE2EVal.phiSurj e heΦ
    have hj' : j < D.phiL.length := hj
    have hne : e2eD.fRes.χ (M.globE (kAB + j) (by omega)) ≠ none := by
      rw [heq]; exact (hiff.2 e heΦ).mpr heF
    have := hcolSurj j hj' (by omega) hne
    rwa [heq] at this
  have hlog1 : 1 ≤ Nat.log 2 (max D.cfg.n 2) + 1 := by omega
  have hB1 : D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1 ≤
      (D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1) *
        (Nat.log 2 (max D.cfg.n 2) + 1) := Nat.le_mul_of_pos_right _ hlog1
  have hB2 : (e2eD.abSetup + e2eD.fRes.steps + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) ≤
      (D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1) *
        (Nat.log 2 (max D.cfg.n 2) + 1) := by
    apply Nat.mul_le_mul_right
    have hab_eq : e2eD.abSetup = D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β := rfl
    omega
  have hK_eq : M.K = D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card := by
    dsimp only [M, pathUFMapOfMapped]; omega
  sep_run
  set B := (D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1) *
    (Nat.log 2 (max D.cfg.n 2) + 1)
  have hcost1 : K1 * (prepD.G.colorCount prepD.χ prepD.α + prepD.G.colorCount prepD.χ prepD.β +
      prepD.phiL.length + 1) ≤ K1 * B := by
    dsimp only [prepD]; rw [hphiL_card]; exact Nat.mul_le_mul_left K1 hB1
  have hcost2 : K2 * ((e2eD.abSetup + e2eD.fRes.steps + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) ≤
      K2 * B := Nat.mul_le_mul_left K2 hB2
  have hcost3 : K3 * (finD.wb.M.K + 1) ≤ K3 * B := by
    dsimp only [finD]; rw [hK_eq]; exact Nat.mul_le_mul_left K3 hB1
  have hadd : (K1 + K2 + K3 + 20) * B = K1 * B + K2 * B + K3 * B + 20 * B := by ring
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by rw [hadd]; omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  refine Assn.mul_le_mul_of_le ?_ le_rfl
  refine le_iSup_of_le bh (le_iSup_of_le phiBase (le_iSup_of_le vNodeBase (le_iSup_of_le forScr
    (le_iSup_of_le outSBase (le_iSup_of_le ch (le_iSup_of_le colPhi ?_))))))
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  refine Assn.le_pure_mul ⟨rfl, rfl, hnCol_le, hcolNd, hmem_col, hsurj_col⟩ ?_
  dsimp only [prepD, finD, e2eD, PathUFEndToEndData.fRes]
  sep_entail

/-- Uniform-constant version of `pathUFRunForLoop_meetsO` across all graph sizes `(n, m)`. -/
theorem pathUFRunForLoop_meets_uniform {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 6 < 2 ^ w)
    (hpF : pathUFForMod.Placed p idx) (hpC : pathUFCoreMod.Placed p idx) :
    ∃ K : ℕ, ∀ {n m : ℕ},
      Meets w p (idx "pathUFRunForLoop")
        (pathUFRunForLoopSpec (n := n) (m := m) |>.withCost fun D _ =>
          K * ((D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1))) := by
  have hw2 : 2 < 2 ^ w := by wr_omega
  obtain ⟨hInit, hClear, _, hPar, _, hFlip, hOther, hMiss, _, hMerge⟩ := pathUFCoreMod_meetsO hw hpC
  have hAdd := pathUFAddTrackedEdge_meetsO hw2
    (hpF.get (n := "pathUFAddTrackedEdge")
      (b := fun idx => pathUFAddTrackedEdge (idx "pathUFFindParity") (idx "pathUFMerge"))
      (by simp [pathUFForMod])) hPar hMerge
  have hForClear := pathUFForClear_meetsO hw2
    (hpF.get (n := "pathUFForClear")
      (b := fun idx => pathUFForClear (idx "pathUFClear"))
      (by simp [pathUFForMod])) hClear
  obtain ⟨KInit, hKInit⟩ := hInit
  obtain ⟨KPar, hKPar⟩ := hPar
  obtain ⟨KFlip, hKFlip⟩ := hFlip
  obtain ⟨KOther, hKOther⟩ := hOther
  obtain ⟨KMiss, hKMiss⟩ := hMiss
  obtain ⟨KAdd, hKAdd⟩ := hAdd
  obtain ⟨KClear, hKClear⟩ := hForClear
  let K1 := 65
  let K2 := KInit + KAdd + 80
  let K3 := 4 * KMiss + KOther + KFlip + KAdd + 280
  let K4 := KPar + 90
  let K5 := KClear
  refine ⟨10 * (K1 + K2 + K3 + K4 + K5 + 100), fun {n m} => ?_⟩
  have h1_u : Meets w p (idx "pathUFInitActInc")
      (pathUFInitActIncSpec (n := n) (m := m) |>.withCost fun x _ => K1 * (x.2.2.2.2 + 1)) :=
    Meets.withCost_mono
      (pathUFInitActInc_meets (n := n) (m := m) hw2
        (hpF.get (n := "pathUFInitActInc") (b := fun _ => pathUFInitActInc) (by simp [pathUFForMod])))
      fun x _ => by dsimp only [K1]; omega
  have h2_u : Meets w p (idx "pathUFInitAB")
      (pathUFInitABSpec (n := n) (m := m) |>.withCost fun D _ =>
        K2 * (D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1))) :=
    Meets.withCost_mono
      (pathUFInitAB_meets (n := n) (m := m)
        (FInit := fun V => KInit * (V + 1)) (FAdd := fun V => KAdd * (Nat.log 2 V + 1)) hw2
        (hpF.get (n := "pathUFInitAB")
          (b := fun idx => pathUFInitAB (idx "pathUFInit") (idx "pathUFAddTrackedEdge"))
          (by simp [pathUFForMod])) hKInit hKAdd)
      fun D _ => by
        dsimp only [K2]
        have hL : 1 ≤ Nat.log 2 D.M.V + 1 := by omega
        have h1 : D.kAB * (Nat.log 2 D.M.V + 1) ≤ (D.kAB + 1) * (Nat.log 2 D.M.V + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : D.kAB + 1 ≤ (D.kAB + 1) * (Nat.log 2 D.M.V + 1) :=
          Nat.le_mul_of_pos_right _ hL
        have h3 : 1 ≤ D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1) := by omega
        nlinarith
  have hStep_u : Meets w p (idx "pathUFForStep")
      (pathUFForStepSpec (n := n) (m := m) |>.withCost fun x _ =>
        (4 * KMiss + KOther + KFlip + KAdd + 180) * (Nat.log 2 x.1.M.V + 1)) :=
    Meets.withCost_mono
      (pathUFForStep_meets (n := n) (m := m)
        (FMiss := fun V => KMiss * (Nat.log 2 V + 1))
        (FOther := fun V => KOther * (Nat.log 2 V + 1))
        (FFlip := fun V => KFlip * (Nat.log 2 V + 1))
        (FAdd := fun V => KAdd * (Nat.log 2 V + 1)) hw2
        (hpF.get (n := "pathUFForStep")
          (b := fun idx => pathUFForStep (idx "pathUFIsMiss") (idx "pathUFOtherEnd")
            (idx "pathUFFlip") (idx "pathUFAddTrackedEdge"))
          (by simp [pathUFForMod])) hKMiss hKOther hKFlip hKAdd)
      fun x _ => by
        have hL : 1 ≤ Nat.log 2 x.1.M.V + 1 := by omega
        nlinarith
  have h3_u : Meets w p (idx "pathUFForRun")
      (pathUFForLoopSpec (n := n) (m := m) |>.withCost fun D _ =>
        K3 * ((D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1))) :=
    Meets.withCost_mono
      (pathUFForRun_meets (n := n) (m := m)
        (FStep := fun V => (4 * KMiss + KOther + KFlip + KAdd + 180) * (Nat.log 2 V + 1)) hw2
        (hpF.get (n := "pathUFForRun")
          (b := fun idx => pathUFForRun (idx "pathUFForStep"))
          (by simp [pathUFForMod])) hStep_u)
      fun D _ => by
        dsimp only [K3]
        have hL : 1 ≤ Nat.log 2 D.S.M.V + 1 := by omega
        have h1 : D.S.kPhi * (Nat.log 2 D.S.M.V + 1) ≤ (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : D.S.kPhi + 1 ≤ (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1) :=
          Nat.le_mul_of_pos_right _ hL
        nlinarith
  have h4_u : Meets w p (idx "pathUFReadout")
      (pathUFReadoutSpec (n := n) (m := m) |>.withCost fun x _ =>
        K4 * ((x.1.K + 1) * (Nat.log 2 x.1.V + 1))) :=
    Meets.withCost_mono
      (pathUFReadout_meets (n := n) (m := m)
        (FPar := fun V => KPar * (Nat.log 2 V + 1)) hw2
        (hpF.get (n := "pathUFReadout")
          (b := fun idx => pathUFReadout (idx "pathUFFindParity"))
          (by simp [pathUFForMod])) hKPar)
      fun x _ => by
        dsimp only [K4]
        have hL : 1 ≤ Nat.log 2 x.1.V + 1 := by omega
        have h1 : x.1.K * (Nat.log 2 x.1.V + 1) ≤ (x.1.K + 1) * (Nat.log 2 x.1.V + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : x.1.K + 1 ≤ (x.1.K + 1) * (Nat.log 2 x.1.V + 1) :=
          Nat.le_mul_of_pos_right _ hL
        nlinarith
  have hrun := pathUFRunForLoop_meets (n := n) (m := m)
    (F1 := fun _ _ _ kPhi => K1 * (kPhi + 1))
    (F2 := fun V _ kAB _ => K2 * (V + (kAB + 1) * (Nat.log 2 V + 1)))
    (F3 := fun V _ _ kPhi => K3 * ((kPhi + 1) * (Nat.log 2 V + 1)))
    (F4 := fun V K _ _ => K4 * ((K + 1) * (Nat.log 2 V + 1)))
    (F5 := fun V K _ kPhi => K5 * (V + K + kPhi + 1))
    (hpF.get (n := "pathUFRunForLoop")
      (b := fun idx => pathUFRunForLoop (idx "pathUFInitActInc") (idx "pathUFInitAB")
        (idx "pathUFForRun") (idx "pathUFReadout") (idx "pathUFForClear"))
      (by simp [pathUFForMod])) h1_u h2_u h3_u h4_u hKClear
  refine Meets.withCost_mono_on (P := fun D _ => D.Valid) hrun (fun D args => ?_) fun D _ hVal => ?_
  · simp only [pathUFRunForLoopSpec]
    refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    intro g c hx
    have hValid : D.Valid := by
      rcases hx with ⟨_, _, _, _, _, _, _, h1, _⟩
      rcases h1 with ⟨_, _, _, _, _, _, _, h2, _⟩
      rcases h2 with ⟨_, _, _, _, _, _, _, h3, _⟩
      rcases h3 with ⟨_, _, _, _, _, _, _, h4, _⟩
      rcases h4 with ⟨_, _, _, _, _, _, _, h5, _⟩
      rcases h5 with ⟨_, _, _, _, _, _, _, h6, _⟩
      rcases h6 with ⟨_, _, _, _, _, _, _, h7, _⟩
      rcases h7 with ⟨_, _, _, _, _, _, _, h8, _⟩
      exact h8.1.2
    exact ⟨Heap.empty, g, 0, c, Heap.disjoint_empty_left g, (Heap.empty_union g).symm,
      (zero_add c).symm, ⟨hValid, rfl, rfl⟩, trivial⟩
  · have hkAB : D.kAB = D.abSetup := D.kAB_eq_abSetup hVal
    have hkPhi : D.kPhi = D.stMid.Φ.card := D.kPhi_eq_card hVal
    have hcard : D.stMid.Φ.card ≤ 2 * D.fRes.steps :=
      forLoopRun_card_le_two_steps hVal.isBip hVal.isMatch hVal.hα hVal.hβ
        (forInv_init hVal.whileInv) (by simp [initForLoopState])
    have hsum : D.kAB + D.kPhi = D.M.K := hVal.sum_eq
    have hV2K : D.M.V ≤ 2 * D.M.K := hVal.v_le_2K
    have hVn : D.M.V ≤ max n 2 := le_trans D.V_le_n (le_max_left n 2)
    have hlog : Nat.log 2 D.M.V ≤ Nat.log 2 (max n 2) := Nat.log_mono_right hVn
    have hK_le : D.M.K ≤ D.abSetup + 2 * D.fRes.steps := by omega
    have hV_le : D.M.V ≤ 2 * D.abSetup + 4 * D.fRes.steps := by omega
    have hL1 : Nat.log 2 D.M.V + 1 ≤ Nat.log 2 (max n 2) + 1 := by omega
    have hLpos : 1 ≤ Nat.log 2 (max n 2) + 1 := by omega
    set B := (D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1)
    have hbase : D.abSetup + D.fRes.steps + 1 ≤ B := Nat.le_mul_of_pos_right _ hLpos
    have h1_le : D.kPhi + 1 ≤ 2 * B := by omega
    have h2a : (D.kAB + 1) * (Nat.log 2 D.M.V + 1) ≤ B := Nat.mul_le_mul (by omega) hL1
    have h2_le : D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1) ≤ 5 * B := by omega
    have h3_le : (D.kPhi + 1) * (Nat.log 2 D.M.V + 1) ≤ 2 * B := by
      calc (D.kPhi + 1) * (Nat.log 2 D.M.V + 1)
          ≤ (2 * (D.abSetup + D.fRes.steps + 1)) * (Nat.log 2 (max n 2) + 1) :=
            Nat.mul_le_mul (by omega) hL1
        _ = 2 * B := by ring
    have h4_le : (D.M.K + 1) * (Nat.log 2 D.M.V + 1) ≤ 2 * B := by
      calc (D.M.K + 1) * (Nat.log 2 D.M.V + 1)
          ≤ (2 * (D.abSetup + D.fRes.steps + 1)) * (Nat.log 2 (max n 2) + 1) :=
            Nat.mul_le_mul (by omega) hL1
        _ = 2 * B := by ring
    have h5_le : D.M.V + D.M.K + D.kPhi + 1 ≤ 8 * B := by omega
    have hB1 : 1 ≤ B := by omega
    nlinarith

theorem alg1ForLoop_meetsO {w : ℕ} {p : Program} {f fPrep fRunFor fFinish : ℕ}
    (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForLoop fPrep fRunFor fFinish))
    (h1 : MeetsO w p fPrep alg1ForPrepSpec fun D _ =>
      D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1)
    (h2 : ∃ K2 : ℕ, ∀ {n m : ℕ}, Meets w p fRunFor
      (pathUFRunForLoopSpec (n := n) (m := m) |>.withCost fun D _ =>
        K2 * ((D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1))))
    (h3 : MeetsO w p fFinish alg1ForFinishSpec fun D _ => D.wb.M.K + 1) :
    MeetsO w p f alg1ForLoopSpec fun D _ =>
      (D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1) *
        (Nat.log 2 (max D.cfg.n 2) + 1) := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨K3, hK3⟩ := h3
  exact MeetsO.of_meets (alg1ForLoop_meets hw hp hK1 hK2 hK3)
    ⟨K1 + K2 + K3 + 180, fun D => by
      dsimp only
      have h1 : 1 ≤ (D.1.G.colorCount D.1.stMid.χ D.1.α + D.1.G.colorCount D.1.stMid.χ D.1.β +
        D.1.stMid.Φ.card + 1) * (Nat.log 2 (max D.1.cfg.n 2) + 1) :=
        Nat.mul_pos (by omega) (by omega)
      nlinarith⟩

/-! ### Module bundle (`alg1ForMod`) -/

/-- Non-recursive module bundling Algorithm 1's `for`-loop wrapper procedures (callers precede
callees; calls `bipBaseColorClassCopy`, `bipBaseSetColor`, and `pathUFForMod`). -/
def alg1ForMod : Module String :=
  ⟨[("alg1ForLoop", fun idx =>
      alg1ForLoop (idx "alg1ForPrep") (idx "pathUFRunForLoop") (idx "alg1ForFinish")),
    ("alg1ForPrep", fun idx =>
      alg1ForPrep (idx "alg1ForPrepAB") (idx "alg1ForFillEnds") (idx "pathUFMapVerts")),
    ("alg1ForFinish", fun idx =>
      alg1ForFinish (idx "alg1ForWriteBack") (idx "pathUFUnmapVerts") (idx "alg1ForClearAux")),
    ("alg1ForPrepAB", fun idx => alg1ForPrepAB (idx "bipBaseColorClassCopy")),
    ("alg1ForFillEnds", fun _ => alg1ForFillEnds),
    ("alg1ForWriteBack", fun idx => alg1ForWriteBack (idx "bipBaseSetColor")),
    ("alg1ForClearAux", fun _ => alg1ForClearAux)]⟩

theorem alg1ForMod_noRand : alg1ForMod.NoRand := by
  unfold alg1ForMod; wram_no_rand

theorem alg1ForMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 26 < 2 ^ w)
    (hpA : alg1ForMod.Placed p idx)
    (hpF : pathUFForMod.Placed p idx) (hpC : pathUFCoreMod.Placed p idx)
    (hCCC : MeetsO w p (idx "bipBaseColorClassCopy") bipBaseColorClassCopySpec
      fun x _ => x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1)
    (hSet : MeetsO w p (idx "bipBaseSetColor") bipBaseSetColorSpec fun _ _ => 1) :
    MeetsO w p (idx "alg1ForLoop") alg1ForLoopSpec fun D _ =>
      (D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β + D.stMid.Φ.card + 1) *
        (Nat.log 2 (max D.cfg.n 2) + 1) := by
  have hw6 : 6 < 2 ^ w := by wr_omega
  obtain ⟨_, _, _, _, _, _, _, _, _, hMapV, hUnmap⟩ := pathUFForMod_meetsO (n := 0) (m := 0) hw6 hpF hpC
  have hRunU := pathUFRunForLoop_meets_uniform hw6 hpF hpC
  have hPrepAB : MeetsO w p (idx "alg1ForPrepAB") alg1ForPrepABSpec fun D _ =>
      D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 1 :=
    let ⟨K, hK⟩ := hCCC
    MeetsO.of_meets
      (alg1ForPrepAB_meets (hpA.get (n := "alg1ForPrepAB")
        (b := fun idx => alg1ForPrepAB (idx "bipBaseColorClassCopy")) (by simp [alg1ForMod])) hK)
      ⟨2 * (K + 80) + 120, fun _ => by dsimp only; nlinarith⟩
  have hFill : MeetsO w p (idx "alg1ForFillEnds") alg1ForFillEndsSpec fun x _ => x.2.2.2.length + 1 :=
    MeetsO.of_meets
      (alg1ForFillEnds_meets (hpA.get (n := "alg1ForFillEnds")
        (b := fun _ => alg1ForFillEnds) (by simp [alg1ForMod])))
      ⟨90, fun _ => by dsimp only; omega⟩
  have hWB : MeetsO w p (idx "alg1ForWriteBack") alg1ForWriteBackSpec fun D _ => D.M.K + 1 :=
    let ⟨K, hK⟩ := hSet
    MeetsO.of_meets
      (alg1ForWriteBack_meets (K_set := K * 1) (hpA.get (n := "alg1ForWriteBack")
        (b := fun idx => alg1ForWriteBack (idx "bipBaseSetColor")) (by simp [alg1ForMod])) hK)
      ⟨2 * K + 350, fun _ => by dsimp only; nlinarith⟩
  have hClr : MeetsO w p (idx "alg1ForClearAux") alg1ForClearAuxSpec
      fun x _ => x.1.length + x.2.2.2.2.length + 1 :=
    MeetsO.of_meets
      (alg1ForClearAux_meets (by wr_omega : 2 < 2 ^ w) (hpA.get (n := "alg1ForClearAux")
        (b := fun _ => alg1ForClearAux) (by simp [alg1ForMod])))
      ⟨140, fun _ => by dsimp only; omega⟩
  have hPrep := alg1ForPrep_meetsO
    (hpA.get (n := "alg1ForPrep")
      (b := fun idx => alg1ForPrep (idx "alg1ForPrepAB") (idx "alg1ForFillEnds") (idx "pathUFMapVerts"))
      (by simp [alg1ForMod])) hPrepAB hFill hMapV
  have hFin := alg1ForFinish_meetsO hw
    (hpA.get (n := "alg1ForFinish")
      (b := fun idx => alg1ForFinish (idx "alg1ForWriteBack") (idx "pathUFUnmapVerts") (idx "alg1ForClearAux"))
      (by simp [alg1ForMod])) hWB hUnmap hClr
  exact alg1ForLoop_meetsO hw
    (hpA.get (n := "alg1ForLoop")
      (b := fun idx => alg1ForLoop (idx "alg1ForPrep") (idx "pathUFRunForLoop") (idx "alg1ForFinish"))
      (by simp [alg1ForMod])) hPrep hRunU hFin

end Sec3

end Vizing
