module

public import Vizing.Sec10Prog.BaseCombineProg
public import Vizing.Graph.EulerProg
public import Vizing.Sec10Prog.ExtendToSpec
public import WordRAM.Sep.Tactic

/-!
# Shared deterministic glue procedures for `Euler-Color` and multigraph `Euler-Color`

Provides two linear-time (`MeetsPriv`) helper procedures shared by both simple-graph `Euler-Color`
(`EulerColorProg.lean`) and multigraph `Euler-Color` (`MultiEulerColorProg.lean`):

* `eulerPrepPartProg`: computes `m₁ = (m' + 1) / 2`, slices `pool[0..m₁-1]`, `pool[m₁..m'-1]`,
  and `pool[m'..L-1]`, invokes `eulerPartition`, and returns `m₁` with `sub₁` and `sub₂` written
  in `pool[0..m'-1]` and `pool[m'..L-1]` restored to zeros.
* `eulerPostCombProg`: invokes `combineUncolorRelabelProg` using scratch at `pool[m'..L-1]`,
  zeroes `pool[0..m'-1]` via `fill`, recombines the entire zeroed `pool[0..L-1]`, and returns the
  resulting uncolored edge count `uncol`.
* Shared sizing constants `eulerPoolB`, `eulerPoolC0`, `eulerWordBound`, `eulerDetCnode` and
  pool-sizing inequalities.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Shared pool, word-size, and deterministic-cost constants -/

/-- Pool linear slope `B ≥ max 25 cfg.scratchSlope`. -/
def eulerPoolB (cfg : ExtendToCfg) : ℕ := max 25 cfg.scratchSlope

/-- Pool constant term `C₀ ≥ max 20 cfg.scratchConst`. -/
def eulerPoolC0 (cfg : ExtendToCfg) : ℕ := max 20 cfg.scratchConst

/-- Uniform global word-size bound covering `Extend-To` and all deterministic helpers across
every recursive level (`m' ≤ m`). -/
def eulerWordBound (cfg : ExtendToCfg) (n m : ℕ) : ℕ :=
  max (cfg.wordBound n m) (6 * m + 20)

/-- Per-node deterministic cost constant `Cnode = 8000` for `eulerDetBound`. -/
def eulerDetCnode : ℕ := 8000

theorem eulerPoolB_ge_25 (cfg : ExtendToCfg) : 25 ≤ eulerPoolB cfg := le_max_left _ _
theorem eulerPoolB_ge_slope (cfg : ExtendToCfg) : cfg.scratchSlope ≤ eulerPoolB cfg := le_max_right _ _
theorem eulerPoolC0_ge_20 (cfg : ExtendToCfg) : 20 ≤ eulerPoolC0 cfg := le_max_left _ _
theorem eulerPoolC0_ge_const (cfg : ExtendToCfg) : cfg.scratchConst ≤ eulerPoolC0 cfg := le_max_right _ _

theorem eulerPoolSize_ge_part (cfg : ExtendToCfg) (m' depth : ℕ) :
    m' + eulerScratchSize m' ≤ eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m' depth := by
  have hB := eulerPoolB_ge_25 cfg
  have hC := eulerPoolC0_ge_20 cfg
  unfold eulerScratchSize eulerPoolSize
  nlinarith

theorem eulerPoolSize_ge_comb (cfg : ExtendToCfg) {m' K depth : ℕ} (hK : K ≤ 2 * m' + 3) :
    m' + 2 * (K + 1) ≤ eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m' depth := by
  have hB := eulerPoolB_ge_25 cfg
  have hC := eulerPoolC0_ge_20 cfg
  unfold eulerPoolSize
  nlinarith

theorem eulerPoolSize_ge_ext (cfg : ExtendToCfg) (m' depth : ℕ) :
    cfg.edgeScratchSize m' ≤ eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m' depth := by
  have hB := eulerPoolB_ge_slope cfg
  have hC := eulerPoolC0_ge_const cfg
  unfold ExtendToCfg.edgeScratchSize eulerPoolSize
  nlinarith

/-! ### `eulerPrepPartProg`: slice `pool` and invoke `eulerPartition` -/

/-- Compute `m₁ := (m' + 1) / 2`, run `eulerPartition` with `out₁ = pool`, `out₂ = pool + m₁`,
and scratch at `pool + m'`, and return `m₁`. -/
wram_def eulerPrepPartProg (partP : ℕ) (edges, sub, m', n, head, deg, pool) {
  m1 := (m' + 1) / 2
  sub2 := pool + m1
  pool2 := pool + m'
  r := partP(edges, sub, m', n, head, deg, pool2, pool, sub2)
  return m1
}

def eulerPrepPartSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ) where
  pre := fun ⟨n, es, sub, L⟩ args =>
    let m' := sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (poolP : ℕ),
      ⌜args = [eP, sP, m', n, headP, degP, poolP] ∧
        IsLoopless es ∧
        (∀ e ∈ sub, e < es.length) ∧
        m' + eulerScratchSize m' ≤ L ∧
        m' + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list poolP (List.replicate L 0)
  post := fun ⟨n, es, sub, L⟩ args r =>
    let m' := sub.length
    let sp := eulerPartitionModel es sub
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (poolP : ℕ),
      ⌜args = [eP, sP, m', n, headP, degP, poolP] ∧ r = (m' + 1) / 2⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list poolP sp.1 *
      Assn.list (poolP + (m' + 1) / 2) sp.2 *
      Assn.list (poolP + m') (List.replicate (L - m') 0)

def eulerPrepPartCost (m' : ℕ) : ℕ := 5200 * m' + 1250

private theorem eulerPrepPartProg_omeets {w : ℕ} {p : Program} {f partP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (eulerPrepPartProg partP))
    (hpart : OMeets (Oracle.priv isPriv) w p partP
      (((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, L⟩ with hloop hsub hL hmw hw
  set m' := sub.length
  set m1 := (m' + 1) / 2
  set m2 := m' / 2
  have hm12 : m1 + m2 = m' := by omega
  have hcost : eulerPrepPartCost m' = 5200 * m' + 1250 := rfl
  have hpcost : eulerPartitionCost sub.length = 5200 * m' + 1200 := rfl
  have hL_pos : 0 < L := by unfold eulerScratchSize at hL; omega
  have hne_L : List.replicate L 0 ≠ [] := by simp [Nat.ne_of_gt hL_pos]
  sep_words
  have hpool_bound : poolP + L ≤ 2 ^ w := by
    have := hwords_5 hne_L; simp at this; wr_omega
  have hsplit1 : Assn.list poolP (List.replicate L 0) =
      Assn.list poolP (List.replicate m1 0) *
      Assn.list (poolP + m1) (List.replicate m2 0) *
      Assn.list (poolP + m') (List.replicate (eulerScratchSize m') 0) *
      Assn.list (poolP + m' + eulerScratchSize m') (List.replicate (L - m' - eulerScratchSize m') 0) := by
    have hL1 : L = m1 + (m2 + (eulerScratchSize m' + (L - m' - eulerScratchSize m'))) := by omega
    conv_lhs => rw [hL1]
    rw [list_replicate_split_add poolP m1,
      list_replicate_split_add (poolP + m1) m2,
      show poolP + m1 + m2 = poolP + m' by omega,
      list_replicate_split_add (poolP + m') (eulerScratchSize m')]
    simp only [mul_assoc]
  sep_apply hsplit1.le
  sep_step; sep_step; sep_step
  sep_step from (⟨n, es, sub⟩ : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
  have hrecomb : Assn.list (poolP + m') (List.replicate (eulerScratchSize m') 0) *
      Assn.list (poolP + m' + eulerScratchSize m') (List.replicate (L - m' - eulerScratchSize m') 0) ≤
      Assn.list (poolP + m') (List.replicate (L - m') 0) := by
    have hL2 : L - m' = eulerScratchSize m' + (L - m' - eulerScratchSize m') := by omega
    conv_rhs => rw [hL2]
    rw [list_replicate_split_add (poolP + m') (eulerScratchSize m')]
  sep_apply hrecomb
  sep_run
  all_goals (unfold eulerScratchSize at hL; wr_omega)

theorem eulerPrepPartProg_meetsPriv {w : ℕ} {p : Program} {f partP : ℕ}
    (hp : p.procs[f]? = some (eulerPrepPartProg partP))
    (hpart : MeetsPriv w p partP
      ((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length)) :
    MeetsPriv w p f ((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length) :=
  fun isPriv => eulerPrepPartProg_omeets isPriv hp (hpart isPriv)

/-! ### `eulerPostCombProg`: combine, uncolor, relabel, and zero `pool` -/

/-- Combine child colorings on `sub₁, sub₂` (stored in `pool[0..m'-1]`), drop `s = (k1 + k2) - target`
smallest classes, relabel to `1 .. target`, zero `pool[0..m'-1]` via `fill` so the entire `pool`
is restored to zeros, and return `uncol`. -/
wram_def eulerPostCombProg (combP fillP : ℕ)
    (sub, m', sub2, m2, k1, k2, target, col, pool) {
  K := k1 + k2
  s := K - target
  pool2 := pool + m'
  uncol := combP(sub, m', sub2, m2, k1, K, s, col, pool2)
  r := fillP(pool, m', 0)
  return uncol
}

def eulerPostCombSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun ⟨sub, sub1, sub2, k1, k2, target, col, L⟩ args =>
    let m' := sub.length
    let K := k1 + k2
    ⨆ (sP : ℕ) (cP : ℕ) (poolP : ℕ),
      ⌜args = [sP, m', poolP + sub1.length, sub2.length, k1, k2, target, cP, poolP] ∧
        sub1.length + sub2.length = m' ∧
        sub.Nodup ∧ sub2.Nodup ∧
        (∀ e ∈ sub, e < col.length) ∧
        (∀ e ∈ sub2, e < col.length) ∧
        (∀ e ∈ sub2, col.getD e 0 + k1 ≤ K) ∧
        (∀ e ∈ sub, (shiftSub2Run k1 col sub2).getD e 0 ≤ K) ∧
        target ≤ K ∧
        m' + 2 * (K + 1) ≤ L ∧
        m' + 1 < 2 ^ w ∧
        2 * (K + 1) + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list sP sub *
      Assn.list cP col *
      Assn.list poolP sub1 *
      Assn.list (poolP + sub1.length) sub2 *
      Assn.list (poolP + m') (List.replicate (L - m') 0)
  post := fun ⟨sub, _, sub2, k1, k2, target, col, L⟩ args r =>
    let m' := sub.length
    let K := k1 + k2
    let s := K - target
    let res := combineUncolorRelabelModel sub sub2 k1 K s col
    ⨆ (sP : ℕ) (cP : ℕ) (poolP : ℕ),
      ⌜args = [sP, m', poolP + (m' - sub2.length), sub2.length, k1, k2, target, cP, poolP] ∧
        r = res.2⌝ *
      Assn.list sP sub *
      Assn.list cP res.1 *
      Assn.list poolP (List.replicate L 0)

def eulerPostCombCost (m' m2 K s : ℕ) : ℕ :=
  combineUncolorRelabelCost m' m2 K s + 14 * m' + 60

private theorem eulerPostCombProg_omeets {w : ℕ} {p : Program} {f combP fillP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (eulerPostCombProg combP fillP))
    (hcomb : OMeets (Oracle.priv isPriv) w p combP
      (((combineUncolorRelabelSpec w).withCost fun x _ =>
        combineUncolorRelabelCost x.1.length x.2.1.length x.2.2.2.1 x.2.2.2.2.1).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((eulerPostCombSpec w).withCost fun x _ =>
        eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
          (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)).toOSpec Unit) := by
  sep_enter ⟨sub, sub1, sub2, k1, k2, target, col, L⟩ with hlen12 hnd hnd2 hsub hsub2 hle2 hleC htK hL hmw hKw hw
  set m' := sub.length
  set K := k1 + k2
  set s := K - target
  have hcost : eulerPostCombCost m' sub2.length K s =
      combineUncolorRelabelCost sub.length sub2.length K s + 14 * m' + 60 := rfl
  have htail_pos : 0 < L - m' := by omega
  have hne_tail : List.replicate (L - m') 0 ≠ [] := by simp [Nat.ne_of_gt htail_pos]
  sep_words
  have hpool2_bound : poolP + m' + (L - m') ≤ 2 ^ w := by
    have := hwords_5 hne_tail; simp at this; wr_omega
  have hsplit_tail : Assn.list (poolP + m') (List.replicate (L - m') 0) =
      Assn.list (poolP + m') (List.replicate (2 * (K + 1)) 0) *
      Assn.list (poolP + m' + 2 * (K + 1)) (List.replicate (L - m' - 2 * (K + 1)) 0) := by
    have hL1 : L - m' = 2 * (K + 1) + (L - m' - 2 * (K + 1)) := by omega
    conv_lhs => rw [hL1]
    rw [list_replicate_split_add (poolP + m') (2 * (K + 1))]
  sep_apply hsplit_tail.le
  sep_step; sep_step; sep_step
  sep_step from (sub, sub2, k1, K, s, col)
  have hcat_subs : Assn.list poolP sub1 * Assn.list (poolP + sub1.length) sub2 ≤
      Assn.list poolP (sub1 ++ sub2) :=
    (Assn.list_append poolP sub1 sub2).ge
  sep_apply hcat_subs
  have hcat_len : (sub1 ++ sub2).length = m' := by rw [List.length_append]; omega
  sep_step from (sub1 ++ sub2, 0)
  have hrecomb_pool : Assn.list poolP (List.replicate (sub1 ++ sub2).length 0) *
      Assn.list (poolP + m') (List.replicate (2 * (K + 1)) 0) *
      Assn.list (poolP + m' + 2 * (K + 1)) (List.replicate (L - m' - 2 * (K + 1)) 0) ≤
      Assn.list poolP (List.replicate L 0) := by
    rw [hcat_len]
    have hL2 : L = m' + (2 * (K + 1) + (L - m' - 2 * (K + 1))) := by omega
    conv_rhs => rw [hL2]
    rw [list_replicate_split_add poolP m',
      list_replicate_split_add (poolP + m') (2 * (K + 1)), mul_assoc]
  sep_apply hrecomb_pool
  sep_run

theorem eulerPostCombProg_meetsPriv {w : ℕ} {p : Program} {f combP fillP : ℕ}
    (hp : p.procs[f]? = some (eulerPostCombProg combP fillP))
    (hcomb : MeetsPriv w p combP ((combineUncolorRelabelSpec w).withCost fun x _ =>
      combineUncolorRelabelCost x.1.length x.2.1.length x.2.2.2.1 x.2.2.2.2.1))
    (hfill : MeetsPriv w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((eulerPostCombSpec w).withCost fun x _ =>
      eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
        (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)) :=
  fun isPriv => eulerPostCombProg_omeets isPriv hp (hcomb isPriv) (hfill isPriv)

end Vizing
