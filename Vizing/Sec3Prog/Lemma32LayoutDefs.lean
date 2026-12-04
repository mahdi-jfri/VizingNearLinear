module

public import Vizing.Sec3Prog.BipColorMulti
public import Vizing.Sec3Prog.Alg1CopyState
public import Vizing.Sec3Prog.Alg1ForViewFinish
public import Vizing.Sec3Prog.Sec3Prob

/-!
# Memory layout, arithmetic helpers, and per-copy assertions for parallel Lemma 3.2 (`Lemma32LayoutDefs`)

Defines the exact scratch-memory layout, arithmetic helpers, and per-copy state assertions for
running `r = 3 * (Nat.log 2 (max n 2) + 1)` interleaved parallel copies of Algorithm 1
(`bipartiteExtensionCopies` in `Vizing/Bipartite/Lemma32.lean`):

* Batch parameters (`parBudget`, `parHorizon`, `parCopies`, `parMaxDraws`, `parViewCap`,
  `parMaxTick`, `copyBlockStride`, `lemma32ParScratchSize`, `lemma32ParScratchBound`,
  `lemma32ParWordBound`), with polynomial upper bounds and unconditional `0 < baseV`.
* Arithmetic helpers `parLog2Max2Plus1` and `parCeilPow2Mask` (both `NoRand`, `O(log)` steps).
* Per-copy phase state `CopyPhase`, `CopySlotState`, `copySlotMem`, `copySlotsRange`, `copySlots`,
  and zero-cost focus lemma `copySlots_split`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### 1. Batch parameters and scratch layout -/

/-- Per-copy while-loop step budget: exact model cutoff `singleWhileBudget m Δ = 68 * m / Δ + 1`. -/
def parBudget (m Δ : ℕ) : ℕ := singleWhileBudget m Δ

/-- Per-copy while-loop horizon: `singleWhileHorizon m Δ = parBudget m Δ + 1`. -/
def parHorizon (m Δ : ℕ) : ℕ := singleWhileHorizon m Δ

/-- Number of parallel copies per batch: `r = 3 * (Nat.log 2 (max n 2) + 1)`.
Pairing Markov failure `≤ 1 / 2` on `singleWhileBudget` with rejection-sampling exhaustion `≤ 1 / 4`
on `parMaxDraws = 8 * parHorizon` draws gives per-copy failure `≤ 1 / 2 + 1 / 4 = 3 / 4`, so
`r = 3 * (Nat.log 2 (max n 2) + 1)` independent copies fail simultaneously with probability at most
`(3 / 4) ^ r ≤ (max n 2)⁻¹`. -/
def parCopies (n : ℕ) : ℕ := 3 * (Nat.log 2 (max n 2) + 1)

/-- Tape words allocated per copy: `8 * parHorizon m Δ` (chosen so rejection-sampling exhaustion
contributes at most `1 / 4` to the `1 / 2 + 1 / 4 = 3 / 4` per-copy failure split). -/
def parMaxDraws (m Δ : ℕ) : ℕ := 8 * parHorizon m Δ

/-- Per-view modification capacity: `32 * parBudget m Δ` (covers while loop `≤ 4 * B` plus winning
`alg1ForViewWriteBack` `≤ 4 * K ≤ 24 * B`). -/
def parViewCap (m Δ : ℕ) : ℕ := 32 * parBudget m Δ

/-- Virtual-clock tick limit: `8 * parBudget m Δ + 2`, strictly larger than `totalSteps` of every
succeeding copy. -/
def parMaxTick (m Δ : ℕ) : ℕ := 8 * parBudget m Δ + 2

/-- Size (in words) of one copy's private working block (`cs` + `vInPhi` + `inPhiC` + `phiArr` +
`cArr` + `bufU` + `bufV` + `tmp4` + `vNode` + `forScr`). -/
def copyBlockStride (n m Δ : ℕ) : ℕ :=
  let B := parBudget m Δ
  2 * n + 28 * m + 4 * B + 20

/-- Exact total scratch memory (in words) for one parallel Lemma 3.2 batch. -/
def lemma32ParScratchSize (n m Δ : ℕ) : ℕ :=
  let r := parCopies n
  let maxDraws := parMaxDraws m Δ
  let cap := parViewCap m Δ
  20 + m + r * maxDraws + 8 * r + r * copyBlockStride n m Δ + bipMultiViewSpace n m Δ cap r

/-- Monotonic polynomial upper bound on `lemma32ParScratchSize n m' Δ` for all `m' ≤ m` and `2 ≤ Δ`. -/
def lemma32ParScratchBound (n m : ℕ) : ℕ :=
  50000 * (n + m + 2) ^ 3

/-- Monotonic polynomial word-size bound ensuring every intermediate integer in Lemma 3.2 fits in `< 2 ^ w`. -/
def lemma32ParWordBound (n m _ : ℕ) : ℕ :=
  1000 * (n + m + 2) ^ 2 + 256

theorem parBudget_pos (m Δ : ℕ) : 1 ≤ parBudget m Δ := by
  unfold parBudget singleWhileBudget; exact Nat.le_add_left 1 _

theorem parBudget_le (m Δ : ℕ) (hΔ : 2 ≤ Δ) : parBudget m Δ ≤ 34 * m + 1 := by
  unfold parBudget singleWhileBudget
  have h1 : 68 * m / Δ ≤ 68 * m / 2 := Nat.div_le_div_left hΔ (by omega)
  omega

theorem parCopies_ge_six (n : ℕ) : 6 ≤ parCopies n := by
  unfold parCopies
  have h1 : 1 ≤ Nat.log 2 (max n 2) := Nat.log_pos (by omega) (le_max_right n 2)
  omega

theorem parCopies_le (n : ℕ) : parCopies n ≤ 3 * (n + 2) := by
  unfold parCopies
  have hlt : Nat.log 2 (max n 2) < max n 2 := Nat.log_lt_self 2 (by omega)
  have hmax : max n 2 ≤ n + 2 := max_le (by omega) (by omega)
  omega

theorem parViewCap_pos (m Δ : ℕ) : 1 ≤ parViewCap m Δ := by
  have := parBudget_pos m Δ; unfold parViewCap; omega

theorem lemma32ParScratchSize_le_bound {n m m' Δ : ℕ} (hm : m' ≤ m) (hΔ : 2 ≤ Δ) (hΔm : Δ ≤ m') :
    lemma32ParScratchSize n m' Δ ≤ lemma32ParScratchBound n m := by
  unfold lemma32ParScratchSize lemma32ParScratchBound bipMultiViewSpace bipViewSpace
    copyBlockStride parViewCap parMaxDraws parHorizon singleWhileHorizon
  dsimp only
  have hB : parBudget m' Δ ≤ 34 * m + 1 := le_trans (parBudget_le m' Δ hΔ) (by omega)
  have hr : parCopies n ≤ 3 * (n + 2) := parCopies_le n
  set B := parBudget m' Δ
  set r := parCopies n
  have hnm : n * Δ ≤ n * m := Nat.mul_le_mul_left n (le_trans hΔm hm)
  have hper : 8 * (B + 1) + 8 + (2 * n + 28 * m' + 4 * B + 20) +
      (n * Δ + 2 * n + m' + 13 * (32 * B) + 18) ≤
      n * m + 4 * n + 15000 * m + 500 := by
    omega
  have hr_mul : r * (8 * (B + 1)) + 8 * r + r * (2 * n + 28 * m' + 4 * B + 20) +
      r * (n * Δ + 2 * n + m' + 13 * (32 * B) + 18) =
      r * (8 * (B + 1) + 8 + (2 * n + 28 * m' + 4 * B + 20) +
        (n * Δ + 2 * n + m' + 13 * (32 * B) + 18)) := by ring
  have h1 : r * (8 * (B + 1) + 8 + (2 * n + 28 * m' + 4 * B + 20) +
      (n * Δ + 2 * n + m' + 13 * (32 * B) + 18)) ≤
      (3 * (n + 2)) * (n * m + 4 * n + 15000 * m + 500) :=
    Nat.mul_le_mul hr hper
  have h2 : 20 + m' + (3 * (n + 2)) * (n * m + 4 * n + 15000 * m + 500) ≤
      50000 * (n + m + 2) ^ 3 := by
    nlinarith [sq_nonneg (n : ℤ), sq_nonneg (m : ℤ)]
  change 20 + m' + r * (8 * (B + 1)) + 8 * r + r * (2 * n + 28 * m' + 4 * B + 20) +
    r * (n * Δ + 2 * n + m' + 13 * (32 * B) + 18) ≤ 50000 * (n + m + 2) ^ 3
  omega

/-- Sub-region addresses derived from `scrPtr` (`hdr`). -/
def parBaseAB (scr : ℕ) : ℕ := scr + 20
def parTapeBase (scr m : ℕ) : ℕ := scr + 20 + m
def parCtrlBase (scr n m Δ : ℕ) : ℕ :=
  parTapeBase scr m + parCopies n * parMaxDraws m Δ
def parCopyBase (scr n m Δ : ℕ) : ℕ :=
  parCtrlBase scr n m Δ + 8 * parCopies n
def parBaseV (scr n m Δ : ℕ) : ℕ :=
  parCopyBase scr n m Δ + parCopies n * copyBlockStride n m Δ

theorem parBaseV_pos (scr n m Δ : ℕ) : 0 < parBaseV scr n m Δ := by
  unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega

/-- Address of copy `j`'s private working block (`0 ≤ j < r`). -/
def copyBlockAddr (copyBase n m Δ j : ℕ) : ℕ :=
  copyBase + j * copyBlockStride n m Δ

/-- `Alg1CopyCfg` laid out sequentially inside copy `j`'s private block `cb`. -/
def copyBlockCfg (cb n m Δ : ℕ) : Alg1CopyCfg where
  n := n
  m := m
  capPC := parBudget m Δ
  bufCap := parBudget m Δ
  vInPhi := cb + 12
  inPhiC := cb + 12 + n
  phiArr := cb + 12 + n + m
  cArr := cb + 12 + n + m + parBudget m Δ
  bufU := cb + 12 + n + m + 2 * parBudget m Δ
  bufV := cb + 12 + n + m + 3 * parBudget m Δ
  tmp4 := cb + 12 + n + m + 4 * parBudget m Δ

def copyBlockVNode (cb n m Δ : ℕ) : ℕ :=
  cb + 16 + n + m + 4 * parBudget m Δ

def copyBlockForScr (cb n m Δ : ℕ) : ℕ :=
  cb + 16 + 2 * n + m + 4 * parBudget m Δ

/-- The 20-word batch header stored at `scrPtr` (`hdr`). Notice `hdr[0..4]` is `[α, β, baseAB,
kBaseA, kBaseAB]`, which serves directly as `abInfo` for `alg1ForViewSetup`! -/
def parBatchHdr (scr n m Δ lenU mask α β kBaseA kBaseAB : ℕ) : List ℕ :=
  [ α, β, parBaseAB scr, kBaseA, kBaseAB,
    n, m, Δ, parCopies n, parBudget m Δ,
    parMaxDraws m Δ, lenU, mask, parTapeBase scr m, parCtrlBase scr n m Δ,
    parCopyBase scr n m Δ, copyBlockStride n m Δ, parBaseV scr n m Δ,
    bipViewSpace n m Δ (parViewCap m Δ), parViewCap m Δ ]

@[simp] theorem length_parBatchHdr (scr n m Δ lenU mask α β kBaseA kBaseAB : ℕ) :
    (parBatchHdr scr n m Δ lenU mask α β kBaseA kBaseAB).length = 20 := rfl

theorem parBatchHdr_split_abInfo (scr n m Δ lenU mask α β kBaseA kBaseAB : ℕ) :
    Assn.list scr (parBatchHdr scr n m Δ lenU mask α β kBaseA kBaseAB) =
      Assn.list scr [α, β, parBaseAB scr, kBaseA, kBaseAB] *
      Assn.list (scr + 5)
        [n, m, Δ, parCopies n, parBudget m Δ,
         parMaxDraws m Δ, lenU, mask, parTapeBase scr m, parCtrlBase scr n m Δ,
         parCopyBase scr n m Δ, copyBlockStride n m Δ, parBaseV scr n m Δ,
         bipViewSpace n m Δ (parViewCap m Δ), parViewCap m Δ] := by
  have h : parBatchHdr scr n m Δ lenU mask α β kBaseA kBaseAB =
      [α, β, parBaseAB scr, kBaseA, kBaseAB] ++
      [n, m, Δ, parCopies n, parBudget m Δ,
       parMaxDraws m Δ, lenU, mask, parTapeBase scr m, parCtrlBase scr n m Δ,
       parCopyBase scr n m Δ, copyBlockStride n m Δ, parBaseV scr n m Δ,
       bipViewSpace n m Δ (parViewCap m Δ), parViewCap m Δ] := rfl
  rw [h, Assn.list_append]; rfl

theorem lemma32ParScratch_split (scr n m Δ : ℕ) :
    Assn.free scr (lemma32ParScratchSize n m Δ) =
      Assn.free scr 20 *
      Assn.free (parBaseAB scr) m *
      Assn.free (parTapeBase scr m) (parCopies n * parMaxDraws m Δ) *
      Assn.free (parCtrlBase scr n m Δ) (8 * parCopies n) *
      Assn.free (parCopyBase scr n m Δ) (parCopies n * copyBlockStride n m Δ) *
      Assn.free (parBaseV scr n m Δ) (bipMultiViewSpace n m Δ (parViewCap m Δ) (parCopies n)) := by
  simp only [lemma32ParScratchSize, parBaseAB, parTapeBase, parCtrlBase, parCopyBase, parBaseV,
    ← Assn.free_add', Nat.add_assoc]

theorem free_copyBlock_split (cb n m Δ : ℕ) :
    Assn.free cb (copyBlockStride n m Δ) =
      Assn.free cb 12 *
      Assn.free (copyBlockCfg cb n m Δ).vInPhi n *
      Assn.free (copyBlockCfg cb n m Δ).inPhiC m *
      Assn.free (copyBlockCfg cb n m Δ).phiArr (copyBlockCfg cb n m Δ).capPC *
      Assn.free (copyBlockCfg cb n m Δ).cArr (copyBlockCfg cb n m Δ).capPC *
      Assn.free (copyBlockCfg cb n m Δ).bufU (copyBlockCfg cb n m Δ).bufCap *
      Assn.free (copyBlockCfg cb n m Δ).bufV (copyBlockCfg cb n m Δ).bufCap *
      Assn.free (copyBlockCfg cb n m Δ).tmp4 4 *
      Assn.free (copyBlockVNode cb n m Δ) n *
      Assn.free (copyBlockForScr cb n m Δ) (alg1ForScratchSize m) := by
  unfold copyBlockStride copyBlockCfg copyBlockVNode copyBlockForScr alg1ForScratchSize
  dsimp only
  have h1 : Assn.free cb 12 * Assn.free (cb + 12) n = Assn.free cb (12 + n) :=
    (Assn.free_add' cb 12 n).symm
  have h2 : Assn.free cb (12 + n) * Assn.free (cb + 12 + n) m = Assn.free cb (12 + n + m) := by
    simpa [Nat.add_assoc] using (Assn.free_add' cb (12 + n) m).symm
  have h3 : Assn.free cb (12 + n + m) * Assn.free (cb + 12 + n + m) (parBudget m Δ) =
      Assn.free cb (12 + n + m + parBudget m Δ) := by
    simpa [Nat.add_assoc] using (Assn.free_add' cb (12 + n + m) (parBudget m Δ)).symm
  have h4 : Assn.free cb (12 + n + m + parBudget m Δ) *
      Assn.free (cb + 12 + n + m + parBudget m Δ) (parBudget m Δ) =
      Assn.free cb (12 + n + m + 2 * parBudget m Δ) := by
    have := (Assn.free_add' cb (12 + n + m + parBudget m Δ) (parBudget m Δ)).symm
    have ha : cb + (12 + n + m + parBudget m Δ) = cb + 12 + n + m + parBudget m Δ := by omega
    have hb : 12 + n + m + parBudget m Δ + parBudget m Δ = 12 + n + m + 2 * parBudget m Δ := by omega
    rwa [ha, hb] at this
  have h5 : Assn.free cb (12 + n + m + 2 * parBudget m Δ) *
      Assn.free (cb + 12 + n + m + 2 * parBudget m Δ) (parBudget m Δ) =
      Assn.free cb (12 + n + m + 3 * parBudget m Δ) := by
    have := (Assn.free_add' cb (12 + n + m + 2 * parBudget m Δ) (parBudget m Δ)).symm
    have ha : cb + (12 + n + m + 2 * parBudget m Δ) = cb + 12 + n + m + 2 * parBudget m Δ := by omega
    have hb : 12 + n + m + 2 * parBudget m Δ + parBudget m Δ = 12 + n + m + 3 * parBudget m Δ := by omega
    rwa [ha, hb] at this
  have h6 : Assn.free cb (12 + n + m + 3 * parBudget m Δ) *
      Assn.free (cb + 12 + n + m + 3 * parBudget m Δ) (parBudget m Δ) =
      Assn.free cb (12 + n + m + 4 * parBudget m Δ) := by
    have := (Assn.free_add' cb (12 + n + m + 3 * parBudget m Δ) (parBudget m Δ)).symm
    have ha : cb + (12 + n + m + 3 * parBudget m Δ) = cb + 12 + n + m + 3 * parBudget m Δ := by omega
    have hb : 12 + n + m + 3 * parBudget m Δ + parBudget m Δ = 12 + n + m + 4 * parBudget m Δ := by omega
    rwa [ha, hb] at this
  have h7 : Assn.free cb (12 + n + m + 4 * parBudget m Δ) *
      Assn.free (cb + 12 + n + m + 4 * parBudget m Δ) 4 =
      Assn.free cb (16 + n + m + 4 * parBudget m Δ) := by
    have := (Assn.free_add' cb (12 + n + m + 4 * parBudget m Δ) 4).symm
    have ha : cb + (12 + n + m + 4 * parBudget m Δ) = cb + 12 + n + m + 4 * parBudget m Δ := by omega
    have hb : 12 + n + m + 4 * parBudget m Δ + 4 = 16 + n + m + 4 * parBudget m Δ := by omega
    rwa [ha, hb] at this
  have h8 : Assn.free cb (16 + n + m + 4 * parBudget m Δ) *
      Assn.free (cb + 16 + n + m + 4 * parBudget m Δ) n =
      Assn.free cb (16 + 2 * n + m + 4 * parBudget m Δ) := by
    have := (Assn.free_add' cb (16 + n + m + 4 * parBudget m Δ) n).symm
    have ha : cb + (16 + n + m + 4 * parBudget m Δ) = cb + 16 + n + m + 4 * parBudget m Δ := by omega
    have hb : 16 + n + m + 4 * parBudget m Δ + n = 16 + 2 * n + m + 4 * parBudget m Δ := by omega
    rwa [ha, hb] at this
  have h9 : Assn.free cb (16 + 2 * n + m + 4 * parBudget m Δ) *
      Assn.free (cb + 16 + 2 * n + m + 4 * parBudget m Δ) (27 * m + 4) =
      Assn.free cb (2 * n + 28 * m + 4 * parBudget m Δ + 20) := by
    have := (Assn.free_add' cb (16 + 2 * n + m + 4 * parBudget m Δ) (27 * m + 4)).symm
    have ha : cb + (16 + 2 * n + m + 4 * parBudget m Δ) = cb + 16 + 2 * n + m + 4 * parBudget m Δ := by omega
    have hb : 16 + 2 * n + m + 4 * parBudget m Δ + (27 * m + 4) = 2 * n + 28 * m + 4 * parBudget m Δ + 20 := by omega
    rwa [ha, hb] at this
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ### 2. Arithmetic helpers: `parLog2Max2Plus1` and `parCeilPow2Mask` -/

/-- Compute `Nat.log 2 (max n 2) + 1` in `O(Nat.log 2 (max n 2) + 1)` steps. -/
wram_def parLog2Max2Plus1 (n) {
  x := n
  if x < 2 {
    x := 2
  }
  lg := 0
  while 1 < x {
    x := x / 2
    lg := lg + 1
  }
  return lg + 1
}

def parLog2Max2Plus1Spec (w : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ 2 < 2 ^ w⌝
  post n args v := ⌜args = [n] ∧ v = Nat.log 2 (max n 2) + 1⌝

theorem parLog2Max2Plus1_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some parLog2Max2Plus1) :
    Meets w p f ((parLog2Max2Plus1Spec w).withCost fun n _ => 25 * (Nat.log 2 (max n 2) + 1) + 40) := by
  sep_enter n with hw2
  sep_words
  sep_step
  have hlog_div : ∀ a : ℕ, 1 < a → Nat.log 2 a = Nat.log 2 (a / 2) + 1 := fun a ha => by
    rw [Nat.log_of_one_lt_of_le (by omega) ha]
  sep_step
  · -- `n < 2`: `x := 2`
    have hmax : max n 2 = 2 := max_eq_right (by omega)
    sep_step; sep_step
    sep_while (fun q : ℕ × ℕ =>
      (⟨[n, q.1, q.2], 1 ≤ q.1 ∧ Nat.log 2 q.1 + q.2 = Nat.log 2 (max n 2),
        20 * Nat.log 2 q.1 + 12, []⟩ : SInv))
      (fun q => Nat.log 2 q.1) from (2, 0) with ⟨xc, lgc⟩
    · have hld := hlog_div xc hcond_1
      have hlg_lt : lgc + 1 < 2 ^ w := by
        have : Nat.log 2 (max n 2) = 1 := by rw [hmax]; decide
        omega
      sep_run
    · have hx1 : xc = 1 := by omega
      have hlg_eq : lgc = Nat.log 2 (max n 2) := by
        rw [hx1, Nat.log_one_right, zero_add] at hinv_1; exact hinv_1
      have hlg_w : lgc + 1 < 2 ^ w := by
        have : Nat.log 2 (max n 2) = 1 := by rw [hmax]; decide
        omega
      sep_run
    · have h2 : Nat.log 2 2 = 1 := by decide
      rw [hmax, h2]; norm_num
  · -- `2 ≤ n`: `x = n`
    have hmax : max n 2 = n := max_eq_left (by omega)
    sep_step; sep_step
    sep_while (fun q : ℕ × ℕ =>
      (⟨[n, q.1, q.2], 1 ≤ q.1 ∧ Nat.log 2 q.1 + q.2 = Nat.log 2 (max n 2),
        20 * Nat.log 2 q.1 + 12, []⟩ : SInv))
      (fun q => Nat.log 2 q.1) from (n, 0) with ⟨xc, lgc⟩
    · have hld := hlog_div xc hcond_1
      have hlg_lt : lgc + 1 < 2 ^ w := by
        have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
        rw [hmax] at hinv_1; omega
      sep_run
    · have hx1 : xc = 1 := by omega
      have hlg_eq : lgc = Nat.log 2 (max n 2) := by
        rw [hx1, Nat.log_one_right, zero_add] at hinv_1; exact hinv_1
      have hlg_w : lgc + 1 < 2 ^ w := by
        have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
        rw [hmax] at hlg_eq; omega
      sep_run
    · rw [hmax]; push_cast; linarith

/-- Smallest exponent `b` such that `k ≤ 2 ^ b` (for `1 ≤ k`, also satisfies `2 ^ b < 2 * k`). -/
def ceilLog2 (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1

theorem le_two_pow_ceilLog2 {k : ℕ} (_hk : 1 ≤ k) : k ≤ 2 ^ ceilLog2 k := by
  unfold ceilLog2
  split_ifs with h1
  · simp; omega
  · have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k - 1)
    omega

theorem two_pow_ceilLog2_lt {k : ℕ} (hk : 1 ≤ k) : 2 ^ ceilLog2 k < 2 * k := by
  unfold ceilLog2
  split_ifs with h1
  · simp; omega
  · rw [Nat.pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : k - 1 ≠ 0)
    omega

theorem ceilLog2_le_of_two_mul_lt {k w : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ 2 ^ w) :
    ceilLog2 k ≤ w := by
  have hlt : 2 ^ ceilLog2 k < 2 ^ w := lt_of_lt_of_le (two_pow_ceilLog2_lt hk) h2k
  by_contra hgt
  push Not at hgt
  have hle : 2 ^ w ≤ 2 ^ ceilLog2 k := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Compute `2 ^ ceilLog2 k - 1` in `O(ceilLog2 k + 1)` steps. -/
wram_def parCeilPow2Mask (k) {
  p := 1
  while p < k {
    p := p + p
  }
  return p - 1
}

def parCeilPow2MaskSpec (w : ℕ) : Spec ℕ where
  pre k args := ⌜args = [k] ∧ 1 ≤ k ∧ 2 * k < 2 ^ w⌝
  post k args v := ⌜args = [k] ∧ v = 2 ^ ceilLog2 k - 1⌝

theorem parCeilPow2Mask_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some parCeilPow2Mask) :
    Meets w p f ((parCeilPow2MaskSpec w).withCost fun k _ => 25 * (ceilLog2 k + 1) + 30) := by
  sep_enter k with hk1 h2k
  sep_words
  have h1w : 1 < 2 ^ w := by omega
  sep_step
  sep_while (fun b : ℕ =>
    (⟨[k, 2 ^ b], b ≤ ceilLog2 k, 20 * (ceilLog2 k - b) + 12, []⟩ : SInv))
    (fun b => ceilLog2 k - b) from 0 with b
  · have hb_lt : b < ceilLog2 k := by
      by_contra hge
      have hbeq : b = ceilLog2 k := by omega
      have := le_two_pow_ceilLog2 hk1
      rw [← hbeq] at this; omega
    have h2p : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
    have h2p_w : 2 ^ b + 2 ^ b < 2 ^ w := by
      rw [h2p]
      calc 2 ^ (b + 1) ≤ 2 ^ ceilLog2 k := Nat.pow_le_pow_right (by omega) (by omega)
        _ < 2 * k := two_pow_ceilLog2_lt hk1
        _ < 2 ^ w := h2k
    sep_run
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le (b + 1) le_rfl) le_rfl)
    rw [h2p]
    sep_entail
  · have hb_eq : b = ceilLog2 k := by
      by_contra hne
      have hblt : b < ceilLog2 k := by omega
      unfold ceilLog2 at hblt
      split_ifs at hblt with h1
      · omega
      · have hle : 2 ^ b ≤ 2 ^ Nat.log 2 (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle2 : 2 ^ Nat.log 2 (k - 1) ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
    subst hb_eq
    sep_run

/-! ### 3. Per-copy phase state and `copySlots` multi-copy assertion -/

/-- Execution phase of one parallel copy in the virtual-clock scheduler. -/
inductive CopyPhase where
  | whilePhase
  | forSetupPhase
  | forPhase
  | failedPhase
  deriving DecidableEq

/-- Numeric code stored at `ctrl_j[0]`. -/
def CopyPhase.code : CopyPhase → ℕ
  | .whilePhase => 0
  | .forSetupPhase => 1
  | .forPhase => 2
  | .failedPhase => 3

/-- Pure state of copy `j` between virtual-clock ticks. -/
structure CopySlotState {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ α β : ℕ) where
  phase : CopyPhase
  clock : ℕ
  drawPos : ℕ
  phiL : List (Fin m)
  cL : List (Fin m)
  remCap : ℕ
  trunc : ℕ
  tmpDraw : ℕ
  forLive : Option (ForViewLiveState G Δ α β)

/-- Initial slot state of copy `j` right after `lemma32ParPrep`. -/
def CopySlotState.init {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ α β j : ℕ) :
    CopySlotState G Δ α β where
  phase := .whilePhase
  clock := 1
  drawPos := j * parMaxDraws m Δ
  phiL := []
  cL := []
  remCap := parBudget m Δ
  trunc := 0
  tmpDraw := 0
  forLive := none

/-- 8-word control record stored at `ctrlBase + 8 * j`. -/
def copySlotCtrlList {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (S : CopySlotState G Δ α β) : List ℕ :=
  match S.forLive with
  | none => [S.phase.code, S.clock, S.drawPos, 0, 0, 0, S.tmpDraw, 0]
  | some L => [S.phase.code, S.clock, S.drawPos, L.kAB, L.kPhi, L.forIdx, S.tmpDraw, 0]

@[simp] theorem length_copySlotCtrlList {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (S : CopySlotState G Δ α β) : (copySlotCtrlList S).length = 8 := by
  unfold copySlotCtrlList; cases S.forLive <;> rfl

/-- Ownership of copy `j`'s `vNode` + `forScr` region (free before phase 2, live `PathUF` in phase 2). -/
def copySlotForMem (vNodeBase forScr n m : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} :
    Option (ForViewLiveState G Δ α β) → Assn
  | none => Assn.free vNodeBase n * Assn.free forScr (alg1ForScratchSize m)
  | some L => alg1ForViewLiveMem vNodeBase forScr n m L

theorem noDebt_copySlotForMem (vNodeBase forScr n m : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} (o : Option (ForViewLiveState G Δ α β)) :
    Assn.NoDebt (copySlotForMem vNodeBase forScr n m o) := by
  cases o with
  | none => exact (Assn.noDebt_free _ _).mul (Assn.noDebt_free _ _)
  | some L => exact noDebt_alg1ForViewLiveMem _ _ _ _ L

/-- Ownership of copy `j`'s complete private memory: 8-word `ctrl_j`, `alg1CopyMem`, and `forMem`. -/
def copySlotMem (ctrlBase copyBase n m Δ j : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (S : CopySlotState G Δ α β) : Assn :=
  let cb := copyBlockAddr copyBase n m Δ j
  Assn.list (ctrlBase + 8 * j) (copySlotCtrlList S) *
  alg1CopyMem cb (copyBlockCfg cb n m Δ) G S.phiL S.cL S.remCap S.trunc *
  copySlotForMem (copyBlockVNode cb n m Δ) (copyBlockForScr cb n m Δ) n m S.forLive

theorem noDebt_alg1CopyMem' (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) :
    Assn.NoDebt (alg1CopyMem cs ccfg G phiL cL remCap trunc) := by
  unfold alg1CopyMem alg1CopyHdr
  exact (((((((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _))

theorem noDebt_copySlotMem (ctrlBase copyBase n m Δ j : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} (S : CopySlotState G Δ α β) :
    Assn.NoDebt (copySlotMem ctrlBase copyBase n m Δ j S) :=
  ((Assn.noDebt_list _ _).mul (noDebt_alg1CopyMem' _ _ _ _ _ _ _)).mul
    (noDebt_copySlotForMem _ _ _ _ _)

instance Affine.copySlotMem {ctrlBase copyBase n m Δ j : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} {S : CopySlotState G Δ α β} :
    Affine (copySlotMem ctrlBase copyBase n m Δ j S) :=
  ⟨noDebt_copySlotMem ctrlBase copyBase n m Δ j S⟩

/-- Ownership of a contiguous range `lo, …, lo + len - 1` of copy slots. -/
def copySlotsRange (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) (lo : ℕ) : ℕ → Assn
  | 0 => 1
  | len + 1 =>
      copySlotMem ctrlBase copyBase n m Δ lo (slots lo) *
      copySlotsRange ctrlBase copyBase n m Δ slots (lo + 1) len

/-- Ownership of all `r` parallel copy slots `0, …, r - 1`. -/
def copySlots (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) (r : ℕ) : Assn :=
  copySlotsRange ctrlBase copyBase n m Δ slots 0 r

theorem copySlotsRange_add (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} (slots : ℕ → CopySlotState G Δ α β) (lo a b : ℕ) :
    copySlotsRange ctrlBase copyBase n m Δ slots lo (a + b) =
      copySlotsRange ctrlBase copyBase n m Δ slots lo a *
      copySlotsRange ctrlBase copyBase n m Δ slots (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [copySlotsRange]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega, copySlotsRange, copySlotsRange,
      ih (lo + 1), show lo + 1 + k = lo + (k + 1) by omega, mul_assoc]

theorem copySlotsRange_snoc (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} (slots : ℕ → CopySlotState G Δ α β) (lo a : ℕ) :
    copySlotsRange ctrlBase copyBase n m Δ slots lo (a + 1) =
      copySlotsRange ctrlBase copyBase n m Δ slots lo a *
      copySlotMem ctrlBase copyBase n m Δ (lo + a) (slots (lo + a)) := by
  rw [copySlotsRange_add, copySlotsRange, copySlotsRange, mul_one]

/-- Zero-cost focus lemma: split `copySlots` around copy `j < r`. -/
theorem copySlots_split (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (slots : ℕ → CopySlotState G Δ α β) {r j : ℕ} (hj : j < r) :
    copySlots ctrlBase copyBase n m Δ slots r =
      copySlotsRange ctrlBase copyBase n m Δ slots 0 j *
      copySlotMem ctrlBase copyBase n m Δ j (slots j) *
      copySlotsRange ctrlBase copyBase n m Δ slots (j + 1) (r - j - 1) := by
  unfold copySlots
  have hr : r = j + (1 + (r - j - 1)) := by omega
  conv_lhs => rw [hr]
  rw [copySlotsRange_add, zero_add, copySlotsRange_add, copySlotsRange, copySlotsRange,
    mul_one, mul_assoc]

theorem copySlotsRange_congr (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} {s₁ s₂ : ℕ → CopySlotState G Δ α β} {lo len : ℕ}
    (h : ∀ k, lo ≤ k → k < lo + len → s₁ k = s₂ k) :
    copySlotsRange ctrlBase copyBase n m Δ s₁ lo len =
      copySlotsRange ctrlBase copyBase n m Δ s₂ lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ k ih =>
    simp only [copySlotsRange]
    rw [h lo le_rfl (by omega), ih (lo := lo + 1) (fun t ht1 ht2 => h t (by omega) (by omega))]

theorem noDebt_copySlotsRange (ctrlBase copyBase n m Δ : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} (slots : ℕ → CopySlotState G Δ α β) (lo len : ℕ) :
    Assn.NoDebt (copySlotsRange ctrlBase copyBase n m Δ slots lo len) := by
  induction len generalizing lo with
  | zero => exact Assn.noDebt_one
  | succ k ih => exact (noDebt_copySlotMem _ _ _ _ _ _ _).mul (ih _)

instance Affine.copySlotsRange {ctrlBase copyBase n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} {slots : ℕ → CopySlotState G Δ α β} {lo len : ℕ} :
    Affine (copySlotsRange ctrlBase copyBase n m Δ slots lo len) :=
  ⟨noDebt_copySlotsRange ctrlBase copyBase n m Δ slots lo len⟩

instance Affine.copySlots {ctrlBase copyBase n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} {slots : ℕ → CopySlotState G Δ α β} {r : ℕ} :
    Affine (copySlots ctrlBase copyBase n m Δ slots r) :=
  ⟨noDebt_copySlotsRange ctrlBase copyBase n m Δ slots 0 r⟩


end Sec3

end Vizing
