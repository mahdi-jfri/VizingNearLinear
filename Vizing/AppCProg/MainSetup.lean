module

public import Vizing.AppCProg.MultiLemmaC4Prog
public import Vizing.AppCProg.MultiLemmaC2Prog
public import Vizing.Sec10Prog.Module
public import Vizing.Sec10Prog.MainSetup
public import Vizing.DictWrap.OneSession
public import Vizing.Pipeline.Input
public import Vizing.Pipeline.Output
public import Vizing.Prob.OFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setup, Stage 1 `OMeetsP` lifts, single-session dictionary opener, and linear-space layout

Provides the shared building blocks for the simple-graph and multigraph Corollary C.1 main
procedures (`Vizing/AppCProg/SimpleMainProg.lean`, `Vizing/AppCProg/MultiMainProg.lean`) under
the single shared dynamic dictionary (`Vizing/DS9/DictOracle.lean`,
`Vizing/DictWrap/OneSession.lean`):

* `appCInitRangeProg` (`MeetsPriv`, `O(m + 1)`): initializes `mem[dst + i] := i`.
* `eulerColorMod_appC_omeetsP` & `multiEulerColorMod_appC_omeetsP`: lift
  `eulerColorMod_lemma_10_4` and `multiEulerColorMod_lemma_A_10` to `OMeetsP` under `n ≤ 2 * m`
  with step budget `O_d(m (log₂ Δ + 1) + 1)`, failure bound `≤ ((max n 2) ^ (d + 3))⁻¹`, and
  static dictionary invariant `dictCleanInv dictH K`.
* Affine `O(n + m)` shared-arena and single-dictionary layout: `appCArenaSize`, `appCAlgSpace`,
  `appCDictCap`, `appCDictMemSize`, `appCTotalSpace`, `appCIsPriv`, `appCEffDictCap`,
  `appCLinearWordC`, `appCLinearWordC_bounds`, and `appCIsPriv_privCapLe`.
* `appCOpenDictProg` (`appCOpenDictProg_omeets`): deterministic `O(m + 1)` helper called once
  when `m ≥ 1` (never closed; never calls `rdictClear`) that computes `bWord = w / 2` via
  `log2WordProg`, computes `dictH = appCAlgSpace` and `K = appCDictCap`, and calls
  `rdictInit(dictH, K, bWord)` under `rdictOracle`, establishing `dictCleanInv dictH K`.
* `AppCSimpleInput` & `AppCMultiInput`: structured input types and bridges to `IsEdgeColoring`
  and `IsMultiEdgeColoring`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-! ### 1. `appCInitRangeProg`: initialize `mem[dst + i] := i` in `O(m)` time -/

/-- Fill `mem[dst .. dst + len - 1]` with `0, 1, ..., len - 1` and return `0`. -/
wram_def appCInitRangeProg (dst, len) {
  for i in 0 .. len {
    mem[dst + i] := i
  }
  return 0
}

def appCInitRangeSpec (w : ℕ) : Spec (List ℕ) where
  pre buf args := ⨆ dst : ℕ,
    ⌜args = [dst, buf.length] ∧ 1 < 2 ^ w ∧ dst + buf.length < 2 ^ w⌝ *
    Assn.list dst buf
  post buf args r := ⨆ dst : ℕ,
    ⌜args = [dst, buf.length] ∧ r = 0⌝ *
    Assn.list dst (List.range buf.length)

def appCInitRangeCost (m : ℕ) : ℕ := 20 * m + 15

private theorem list_set_range_append_drop' {buf : List ℕ} {i : ℕ} (hi : i < buf.length) :
    (List.range i ++ buf.drop i).set i i = List.range (i + 1) ++ buf.drop (i + 1) := by
  rw [List.set_append]
  simp only [List.length_range, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.range_succ, List.append_assoc,
    List.singleton_append]

theorem appCInitRangeProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some appCInitRangeProg) :
    MeetsPriv w p f ((appCInitRangeSpec w).withCost fun buf _ => appCInitRangeCost buf.length) := by
  intro isPriv
  sep_enter buf with hw1 hdst
  sep_for fun i =>
    ⟨[dst, buf.length, i], (), i ≤ buf.length, 10 * (buf.length - i) + 4,
      [Assn.list dst (List.range i ++ buf.drop i)]⟩
  · sep_run
    exact list_set_range_append_drop' hhi
  · sep_run
  · unfold appCInitRangeCost; omega

/-! ### 2. Stage 1 `OMeetsP` lifts for simple and multigraph `Euler-Color` (`n ≤ 2m`) -/

/-- Top-level input bundle for Stage 1 (`Euler-Color` / `Multi-Euler-Color`) on the full graph. -/
structure EulerAppCInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es

/-- High-probability step constant for Stage 1 at confidence parameter `d` (giving failure
`≤ ((max n 2) ^ (d + 3))⁻¹` under `n ≤ 2 * m`). -/
def eulerAppCWhpConst (cfg : ExtendToCfg) (d : ℕ) : ℕ :=
  max eulerDetCnode (3204 * eulerProgCeul cfg * (d + 3)) + 2

/-- Top-level separation-logic `OSpec` for simple-graph `eulerColorProg` under `n ≤ 2 * m` and
the static shared-dictionary invariant `dictCleanInv dictH K`. -/
def eulerAppCTopOSpec (cfg : ExtendToCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState EulerAppCInput where
  pre x args ds :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        dictCleanInv dictH K ds ∧ 16 * m + cfg.dictCapConst ≤ K ∧
        G.IsSimple ∧ x.n ≤ 2 * m ∧ eulerWordBound cfg x.n m < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)
  post x args _ r ds' :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ) (col' : List ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        r = Δ + 1 ∧ dictCleanInv dictH K ds' ∧ col'.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
        (G.uncolored (colOfList m col')).card ≤ ceilDiv m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m col')).card = 0)⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col' *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)

/-- Top-level separation-logic `OSpec` for multigraph `multiEulerColorProg` under `n ≤ 2 * m` and
the static shared-dictionary invariant `dictCleanInv dictH K`. -/
def multiEulerAppCTopOSpec (cfg : ExtendToCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState EulerAppCInput where
  pre x args ds :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        dictCleanInv dictH K ds ∧ 16 * m + cfg.dictCapConst ≤ K ∧
        x.n ≤ 2 * m ∧ eulerWordBound cfg x.n m < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)
  post x args _ r ds' :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    let L := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ) (col' : List ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        r = Δ + μ ∧ dictCleanInv dictH K ds' ∧ col'.length = m ∧
        G.IsPartialColoring (Δ + μ) (colOfList m col') ∧
        (G.uncolored (colOfList m col')).card ≤ ceilDiv m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m col')).card = 0)⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col' *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)

private theorem coins_le_of_real_le {S : Set (ℕ → Bool)} {r : ℝ}
    (hr : coins.real S ≤ r) : coins S ≤ ENNReal.ofReal r := by
  have hne : coins S ≠ ⊤ := measure_ne_top coins S
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hr

private theorem ofReal_inv_pow_eq (n k : ℕ) :
    ENNReal.ofReal ((((max n 2 : ℕ) : ℝ) ^ k)⁻¹) = (((max n 2 : ℕ) : ℝ≥0∞) ^ k)⁻¹ := by
  have hpos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem eulerTop_whp_of_tail {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {body : Stmt} {Q : Outcome → Regs → σ → Assn} {st : State} {ds₀ : σ} {hf : Heap}
    {cfg : ExtendToCfg} {n m Δ d : ℕ} {c : ℤ} {T₀ : ℝ}
    (hnm : n ≤ 2 * m) (hΔm : Δ ≤ m)
    (hc : (eulerAppCWhpConst cfg d * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) ≤ c)
    (hdet : Δ ≤ 2 → ∀ ω, costOfO O w p body Q st ds₀ hf ω ≤ (eulerDetCnode * (m + 1) : ℕ))
    (hrec : 3 ≤ Δ →
      T₀ ≤ (eulerProgCeul cfg : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ∧
      ∀ δ : ℝ, 0 < δ →
        coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ costOfO O w p body Q st ds₀ hf ω} ≤
          Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ))))) :
    coins {ω | ¬OEndsOk O w p ω body Q st ds₀ hf c} ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹ := by
  let T := eulerAppCWhpConst cfg d * (m * (Nat.log 2 Δ + 1) + 1)
  have hT_le_c : (T : ℤ) ≤ c := hc
  by_cases hΔ2 : Δ ≤ 2
  · have hdet' := hdet hΔ2
    have hT_ge : eulerDetCnode * (m + 1) ≤ T := by
      have hm_le : m + 1 ≤ m * (Nat.log 2 Δ + 1) + 1 := by
        have := Nat.le_mul_of_pos_right m (by omega : 0 < Nat.log 2 Δ + 1); omega
      have hC_le : eulerDetCnode ≤ eulerAppCWhpConst cfg d := by
        unfold eulerAppCWhpConst; omega
      exact Nat.mul_le_mul hC_le hm_le
    have hzero : coins {ω | ENNReal.ofReal ((T + 1 : ℕ) : ℝ) ≤ costOfO O w p body Q st ds₀ hf ω} ≤ 0 := by
      have hemp : {ω | ENNReal.ofReal ((T + 1 : ℕ) : ℝ) ≤ costOfO O w p body Q st ds₀ hf ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h1 : costOfO O w p body Q st ds₀ hf ω ≤ (T : ℝ≥0∞) :=
          le_trans (hdet' ω) (by exact_mod_cast hT_ge)
        have h2 : (T : ℝ≥0∞) < ENNReal.ofReal ((T + 1 : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast]; exact_mod_cast Nat.lt_succ_self T
        exact lt_of_le_of_lt h1 h2
      rw [hemp, measure_empty]
    exact le_trans (coins_not_oEndsOk_of_costOfO_le le_rfl hT_le_c hzero) bot_le
  · have hΔ3 : 3 ≤ Δ := by omega
    obtain ⟨hT₀, htail⟩ := hrec hΔ3
    have harith := lemma_10_4_no_isolated_whp_arith_all (C_eul := eulerProgCeul cfg) (d := d + 1)
      hΔ3 hΔm hnm hT₀
    have hpow_eq : d + 1 + 2 = d + 3 := by omega
    rw [hpow_eq] at harith
    have hBT : (1 + (800 * (d + 1 + 2) : ℝ)) * (2 * T₀) ≤ ((T + 1 : ℕ) : ℝ) := by
      have h3 := harith.2.2
      have hC_le : 3204 * eulerProgCeul cfg * (d + 3) ≤ eulerAppCWhpConst cfg d := by
        unfold eulerAppCWhpConst; omega
      have hmul : 3204 * eulerProgCeul cfg * (d + 3) * (m * (Nat.log 2 Δ + 1) + 1) ≤ T :=
        Nat.mul_le_mul_right _ hC_le
      have hcast : ((3204 * eulerProgCeul cfg * (d + 3) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3204 * eulerProgCeul cfg * (d + 3) * (m * (Nat.log 2 Δ + 1) + 1) ≤ T + 1)
      have h3' : (1 + (800 * (d + 1 + 2) : ℝ)) * (2 * T₀) ≤
          ((3204 * eulerProgCeul cfg * (d + 3) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using h3
      exact le_trans h3' hcast
    have hδ_pos : 0 < (800 * (d + 1 + 2) : ℝ) := by positivity
    have htail_enn : coins {ω | ENNReal.ofReal ((1 + (800 * (d + 1 + 2) : ℝ)) * (2 * T₀)) ≤
          costOfO O w p body Q st ds₀ hf ω} ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹ := by
      have h1 := coins_le_of_real_le (htail (800 * (d + 1 + 2) : ℝ) hδ_pos)
      have h2 := ENNReal.ofReal_le_ofReal harith.2.1
      rw [ofReal_inv_pow_eq] at h2
      exact le_trans h1 (by simpa only [Nat.cast_add, Nat.cast_one] using h2)
    exact coins_not_oEndsOk_of_costOfO_le hBT hT_le_c htail_enn

/-- **Stage 1 `OMeetsP` lift for simple-graph `eulerColorMod`** under `n ≤ 2 * m`:
budget `eulerAppCWhpConst cfg d * (m * (log₂ Δ + 1) + 1)`, failure `≤ ((max n 2) ^ (d + 3))⁻¹`.

Departure from the paper: Derives the `O(d m log Δ)` high-probability bound from the explicit
exponential tail of `eulerColorMod_lemma_10_4` together with `n ≤ 2 m`, because the paper's
proof of Lemma 10.4 (`logn.tex:112-115, 145-146`) does not give failure `1 / poly(n)` when `m`
is small next to `n`. See `corrections/paper.md`, "Lemma 10.4, small `m`" and "Corollary C.1,
isolated vertices". -/
theorem eulerColorMod_appC_omeetsP {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {idx : String → ℕ} {extName : String}
    (heul : (eulerColorMod extName).Placed p idx)
    (hs : sec10BaseMod.Placed p idx) (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hOself : O.call (idx "eulerColor") = none)
    (hOdet : ∀ name ∈ sec10DetNames, O.call (idx name) = none)
    (hext : ExtendToMeetsTail cfg K O w p (idx extName))
    (d : ℕ) :
    OMeetsP O w p (idx "eulerColor")
      ((eulerAppCTopOSpec cfg K w).withCost fun x _ =>
        eulerAppCWhpConst cfg d * (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  unfold OMeetsP; rw [hOself]
  refine ⟨_, heul.get (n := "eulerColor") (by simp [eulerColorMod]; rfl), fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let m := x.es.length
  let T := eulerAppCWhpConst cfg d * (m * (Nat.log 2 Δ + 1) + 1)
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨⟨hρ, rfl⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hpre
  have hpre0 := Assn.mul_credits_apply.mp hpre_c
  obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
  obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
  obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
  obtain ⟨headP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
  obtain ⟨degP_ptr, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
  obtain ⟨vScrP, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
  obtain ⟨poolP, h7⟩ := (Assn.iSup_apply _ _ _).mp h6
  obtain ⟨dictH, h8⟩ := (Assn.iSup_apply _ _ _).mp h7
  simp only [mul_assoc] at h8
  obtain ⟨⟨rfl, hDs, hKcap, hsimp, hnm, hwb⟩, hheap⟩ := Assn.pure_mul_apply.mp h8
  have hheap' : (Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m
        (eulerExactDepth Δ)) 0)) h (c - (T : ℤ)) := by
    simpa only [mul_assoc] using hheap
  have hzc : c - (T : ℤ) = 0 :=
    (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) h (c - (T : ℤ)) hheap'
  have hres := eulerColorMod_lemma_10_4 (cfg := cfg) (K := K)
    heul hs hg ha hOself hOdet hext x.es x.hloop hsimp hDs hKcap hwb (by omega : c - (T : ℤ) ≤ 0)
    hρ hheap' hd hin hok hw
  have hΔm : Δ ≤ m := by
    have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
    simpa [hcard] using G.maxDeg_le_card_edges
  have hok_inner := eulerTop_whp_of_tail hnm hΔm (by omega : (T : ℤ) ≤ c) hres.1 hres.2
  refine le_trans (measure_mono ?_) hok_inner
  intro ω hnot hend
  apply hnot
  refine hend.mono_post fun o _ ds' h' c' hp => ?_
  dsimp only [eulerColorOSpec] at hp
  obtain ⟨ctr', p1⟩ := (Assn.iSup_apply _ _ _).mp hp
  obtain ⟨eP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
  obtain ⟨sP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
  obtain ⟨cP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
  obtain ⟨headP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
  obtain ⟨degP', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
  obtain ⟨vScrP', p7⟩ := (Assn.iSup_apply _ _ _).mp p6
  obtain ⟨poolP', p8⟩ := (Assn.iSup_apply _ _ _).mp p7
  obtain ⟨dictH', p9⟩ := (Assn.iSup_apply _ _ _).mp p8
  obtain ⟨col', p10⟩ := (Assn.iSup_apply _ _ _).mp p9
  simp only [mul_assoc] at p10
  obtain ⟨⟨hargs', hr', hDs', hagree, hpart', hunc', hle2'⟩, hheap_out⟩ := Assn.pure_mul_apply.mp p10
  simp only [List.cons.injEq, and_true] at hargs'
  rcases hargs' with ⟨-, rfl, -, -, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hGeq : subEdgeGraph x.es x.hloop (List.range m) = G := subEdgeGraph_range_eq_ofEdgeList x.es x.hloop
  have hcol_len' : col'.length = m := by
    have := hagree.1; simpa using this.symm
  dsimp only [EulerColorInput.graph] at hr' hpart' hunc' hle2'
  rw [hGeq] at hr' hpart' hunc' hle2'
  refine Assn.le_mul_gc _ h' c' ?_
  dsimp only [OSpec.withCost, eulerAppCTopOSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
    (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨headP,
    (Assn.iSup_apply _ _ _).mpr ⟨degP_ptr, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
    (Assn.iSup_apply _ _ _).mpr ⟨poolP, (Assn.iSup_apply _ _ _).mpr ⟨dictH,
    (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  simp only [mul_assoc]
  refine Assn.pure_mul_apply.mpr ⟨⟨trivial, hr', hDs', hcol_len', hpart',
    by simpa [List.length_range] using hunc', hle2'⟩, ?_⟩
  simpa only [EulerColorInput.poolLen, List.length_range] using hheap_out

/-- **Stage 1 `OMeetsP` lift for multigraph `multiEulerColorMod`** under `n ≤ 2 * m`:
budget `eulerAppCWhpConst cfg d * (m * (log₂ Δ + 1) + 1)`, failure `≤ ((max n 2) ^ (d + 3))⁻¹`.

Departure from the paper: Derives the `O(d m log Δ)` high-probability bound from the explicit
exponential tail of `multiEulerColorMod_lemma_A_10` together with `n ≤ 2 m`, because the paper's
proof of Lemma 10.4 and Lemma A.10 (`logn.tex:112-115, 145-146`) does not give failure `1 / poly(n)`
when `m` is small next to `n`. See `corrections/paper.md`, "Lemma 10.4, small `m`" and "Corollary
C.1, isolated vertices". -/
theorem multiEulerColorMod_appC_omeetsP {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {idx : String → ℕ} {multiExtName : String}
    (heul : (multiEulerColorMod multiExtName).Placed p idx)
    (hs : sec10BaseMod.Placed p idx) (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hOself : O.call (idx "multiEulerColor") = none)
    (hOdet : ∀ name ∈ sec10DetNames, O.call (idx name) = none)
    (hext : MultiExtendToMeetsTail cfg K O w p (idx multiExtName))
    (d : ℕ) :
    OMeetsP O w p (idx "multiEulerColor")
      ((multiEulerAppCTopOSpec cfg K w).withCost fun x _ =>
        eulerAppCWhpConst cfg d * (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  unfold OMeetsP; rw [hOself]
  refine ⟨_, heul.get (n := "multiEulerColor") (by simp [multiEulerColorMod]; rfl), fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let m := x.es.length
  let T := eulerAppCWhpConst cfg d * (m * (Nat.log 2 Δ + 1) + 1)
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨⟨hρ, rfl⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hpre
  have hpre0 := Assn.mul_credits_apply.mp hpre_c
  obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
  obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
  obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
  obtain ⟨headP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
  obtain ⟨degP_ptr, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
  obtain ⟨vScrP, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
  obtain ⟨poolP, h7⟩ := (Assn.iSup_apply _ _ _).mp h6
  obtain ⟨dictH, h8⟩ := (Assn.iSup_apply _ _ _).mp h7
  simp only [mul_assoc] at h8
  obtain ⟨⟨rfl, hDs, hKcap, hnm, hwb⟩, hheap⟩ := Assn.pure_mul_apply.mp h8
  have hheap' : (Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m
        (eulerExactDepth Δ)) 0)) h (c - (T : ℤ)) := by
    simpa only [mul_assoc] using hheap
  have hzc : c - (T : ℤ) = 0 :=
    (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)) h (c - (T : ℤ)) hheap'
  have hres := multiEulerColorMod_lemma_A_10 (cfg := cfg) (K := K)
    heul hs hg ha hOself hOdet hext x.es x.hloop hDs hKcap hwb (by omega : c - (T : ℤ) ≤ 0)
    hρ hheap' hd hin hok hw
  have hΔm : Δ ≤ m := by
    have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
    simpa [hcard] using G.maxDeg_le_card_edges
  have hok_inner := eulerTop_whp_of_tail hnm hΔm (by omega : (T : ℤ) ≤ c) hres.1
    (fun h3 => ⟨(hres.2 h3).1, (hres.2 h3).2.1⟩)
  refine le_trans (measure_mono ?_) hok_inner
  intro ω hnot hend
  apply hnot
  refine hend.mono_post fun o _ ds' h' c' hp => ?_
  dsimp only [multiEulerColorOSpec] at hp
  obtain ⟨ctr', p1⟩ := (Assn.iSup_apply _ _ _).mp hp
  obtain ⟨eP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
  obtain ⟨sP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
  obtain ⟨cP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
  obtain ⟨headP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
  obtain ⟨degP', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
  obtain ⟨vScrP', p7⟩ := (Assn.iSup_apply _ _ _).mp p6
  obtain ⟨poolP', p8⟩ := (Assn.iSup_apply _ _ _).mp p7
  obtain ⟨dictH', p9⟩ := (Assn.iSup_apply _ _ _).mp p8
  obtain ⟨col', p10⟩ := (Assn.iSup_apply _ _ _).mp p9
  simp only [mul_assoc] at p10
  obtain ⟨⟨hargs', hr', hDs', hagree, hpart', hunc', hle2'⟩, hheap_out⟩ := Assn.pure_mul_apply.mp p10
  simp only [List.cons.injEq, and_true] at hargs'
  rcases hargs' with ⟨-, rfl, -, -, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hGeq : subEdgeGraph x.es x.hloop (List.range m) = G := subEdgeGraph_range_eq_ofEdgeList x.es x.hloop
  have hcol_len' : col'.length = m := by
    have := hagree.1; simpa using this.symm
  dsimp only [EulerColorInput.graph] at hr' hpart' hunc' hle2'
  rw [hGeq] at hr' hpart' hunc' hle2'
  refine Assn.le_mul_gc _ h' c' ?_
  dsimp only [OSpec.withCost, multiEulerAppCTopOSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
    (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨headP,
    (Assn.iSup_apply _ _ _).mpr ⟨degP_ptr, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
    (Assn.iSup_apply _ _ _).mpr ⟨poolP, (Assn.iSup_apply _ _ _).mpr ⟨dictH,
    (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  simp only [mul_assoc]
  refine Assn.pure_mul_apply.mpr ⟨⟨trivial, hr', hDs', hcol_len', hpart',
    by simpa [List.length_range] using hunc', hle2'⟩, ?_⟩
  simpa only [EulerColorInput.poolLen, List.length_range] using hheap_out

/-! ### 3. Unified affine `O(n + m)` shared-arena and single-dictionary layout -/

/-- Vertex-count slope of the shared reusable zeroed arena. -/
def appCArenaSlopeN (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) : ℕ :=
  max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002)

/-- Edge-count slope of the shared reusable zeroed arena. -/
def appCArenaSlopeM (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) : ℕ :=
  max (max (3 * eulerPoolB extCfg) extCfg.scratchSlope) (max vCfg.scratchSlope 8)

/-- Constant offset of the shared reusable zeroed arena. -/
def appCArenaConst (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) : ℕ :=
  max (1 + max (eulerPoolC0 extCfg) extCfg.scratchConst) (max vCfg.scratchConst 10)

/-- Shared reusable zeroed arena size at `arenaP = 4 * m + 2`: affine in `(n, m)` so
`appCOpenDictProg` computes `dictH = appCAlgSpace extCfg vCfg n m` in `O(1)` operations, and
large enough for Stage 1 (`head + deg + vScr + pool`), Stage 2 (`vScr + eScr`), `subMaxDeg` (`n`),
Stage 3 (`lemmaC4ArenaSize`), and the multigraph `n ≤ Δ` bypass. -/
def appCArenaSize (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (n m : ℕ) : ℕ :=
  appCArenaSlopeN extCfg vCfg * n + appCArenaSlopeM extCfg vCfg * m + appCArenaConst extCfg vCfg

/-- Total non-private algorithm workspace words `[0 .. appCAlgSpace extCfg vCfg n m)`:
`encodeGraph (2 + 2m) + sub (m) + col (m) + arena`. The single shared dictionary
is opened at base handle `dictH = appCAlgSpace extCfg vCfg n m`. -/
def appCAlgSpace (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (n m : ℕ) : ℕ :=
  4 * m + 2 + appCArenaSize extCfg vCfg n m

theorem lemmaC4ArenaSize_le_appCArenaSize (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (n m : ℕ) :
    lemmaC4ArenaSize vCfg n m ≤ appCArenaSize extCfg vCfg n m := by
  unfold lemmaC4ArenaSize appCArenaSize appCArenaSlopeN appCArenaSlopeM appCArenaConst
    VizingBatchExtendCfg.vertScratchSize VizingBatchExtendCfg.edgeScratchSize msvaCase2ArenaSize
  have hvn : vCfg.vertArrays * n ≤
      max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002) * n :=
    Nat.mul_le_mul_right n (le_trans (le_max_left _ _) (le_max_right _ _))
  have hvm : vCfg.scratchSlope * m ≤
      max (max (3 * eulerPoolB extCfg) extCfg.scratchSlope) (max vCfg.scratchSlope 8) * m :=
    Nat.mul_le_mul_right m (le_trans (le_max_left _ _) (le_max_right _ _))
  have hmn : 4200002 * n ≤
      max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002) * n :=
    Nat.mul_le_mul_right n (le_trans (le_max_right _ _) (le_max_right _ _))
  have hmm : 8 * m ≤
      max (max (3 * eulerPoolB extCfg) extCfg.scratchSlope) (max vCfg.scratchSlope 8) * m :=
    Nat.mul_le_mul_right m (le_trans (le_max_right _ _) (le_max_right _ _))
  omega

/-- Combined additive dictionary capacity constant covering both `Extend-To` and batch Vizing. -/
def appCDictCapConst (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) : ℕ :=
  max extCfg.dictCapConst vCfg.dictCapConst

/-- Single shared dictionary capacity opened when `m ≥ 1`:
`max (16 * m + appCDictCapConst extCfg vCfg) dpKMin`. -/
def appCDictCap (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin m : ℕ) : ℕ :=
  max (16 * m + appCDictCapConst extCfg vCfg) dpKMin

/-- Private memory footprint (in words) of the single shared dictionary (`rdictMemSize`). -/
def appCDictMemSize (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin m : ℕ) : ℕ :=
  DictWrap.rdictMemSize (appCDictCap extCfg vCfg dpKMin m)

/-- Total address space (algorithm workspace + dictionary private region) on an `(n, m)` graph. -/
def appCTotalSpace (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin n m : ℕ) : ℕ :=
  appCAlgSpace extCfg vCfg n m + appCDictMemSize extCfg vCfg dpKMin m

/-- Private memory indicator for the single shared dictionary: empty (`fun _ => false`) when
`m = 0` (no dictionary opened), and the interval `[appCAlgSpace, appCAlgSpace + appCDictMemSize)`
when `m ≥ 1`. -/
def appCIsPriv (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin n m : ℕ) : ℕ → Bool :=
  if m = 0 then fun _ => false
  else fun a => decide (appCAlgSpace extCfg vCfg n m ≤ a ∧
    a < appCAlgSpace extCfg vCfg n m + appCDictMemSize extCfg vCfg dpKMin m)

/-- Effective dictionary capacity (`0` when `m = 0`, `appCDictCap` when `m ≥ 1`). -/
def appCEffDictCap (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin m : ℕ) : ℕ :=
  if m = 0 then 0 else appCDictCap extCfg vCfg dpKMin m

theorem appCIsPriv_alg (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin n m : ℕ) :
    ∀ a < appCAlgSpace extCfg vCfg n m, appCIsPriv extCfg vCfg dpKMin n m a = false := by
  intro a ha
  unfold appCIsPriv
  split_ifs
  · rfl
  · simp; omega

theorem appCIsPriv_dict (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin : ℕ)
    {n m : ℕ} (hm : 1 ≤ m) :
    ∀ a, appCAlgSpace extCfg vCfg n m ≤ a →
      a < appCAlgSpace extCfg vCfg n m + appCDictMemSize extCfg vCfg dpKMin m →
      appCIsPriv extCfg vCfg dpKMin n m a = true := by
  intro a h1 h2
  unfold appCIsPriv
  have hm0 : m ≠ 0 := by omega
  simp [hm0, h1, h2]

theorem appCIsPriv_privCapLe (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (dpKMin n m : ℕ) :
    DictWrap.PrivCapLe (appCIsPriv extCfg vCfg dpKMin n m) DictWrap.rdictMemSize
      (appCEffDictCap extCfg vCfg dpKMin m) := by
  unfold appCIsPriv appCEffDictCap appCDictMemSize
  split_ifs with hm
  · exact DictWrap.privCapLe_false
  · exact DictWrap.privCapLe_interval (appCAlgSpace extCfg vCfg n m)
      (appCDictCap extCfg vCfg dpKMin m)

/-- Fixed linear word-size constant `c₀` (independent of `n`, `m`, `Δ`, `μ`, `d`) guaranteeing
that the entire algorithm workspace, the single shared dictionary private region (`rdictMemSize`),
and every callee word bound fit strictly below `2 ^ linearWordSize c (encodeGraph n es)` for all
`c ≥ appCLinearWordC extCfg vCfg dpKMin`. -/
def appCLinearWordC (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin : ℕ) : ℕ :=
  let Kn := appCArenaSlopeN extCfg vCfg + extCfg.wordN + vCfg.wordN
  let Km := 4 + appCArenaSlopeM extCfg vCfg + 703 * 16 + extCfg.wordM + vCfg.wordM + 10
  let Kc := 4 + appCArenaConst extCfg vCfg +
    703 * (appCDictCapConst extCfg vCfg + dpKMin) + 716 +
    extCfg.wordConst + vCfg.wordConst + 4200
  let K := max Kn (max Km Kc)
  Nat.log 2 (K + 1) + 1

theorem appCLinearWordC_bounds (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg) (dpKMin : ℕ)
    {c : ℕ} (hc : appCLinearWordC extCfg vCfg dpKMin ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    let w := linearWordSize c (encodeGraph n es)
    let m := es.length
    appCTotalSpace extCfg vCfg dpKMin n m + 2 < 2 ^ w ∧
    appCAlgSpace extCfg vCfg n m + 2 < 2 ^ w ∧
    eulerWordBound extCfg n m < 2 ^ w ∧
    extCfg.wordBound n m < 2 ^ w ∧
    vCfg.wordBound n m < 2 ^ w ∧
    4096 < 2 ^ w := by
  intro w m
  let Kn := appCArenaSlopeN extCfg vCfg + extCfg.wordN + vCfg.wordN
  let Km := 4 + appCArenaSlopeM extCfg vCfg + 703 * 16 + extCfg.wordM + vCfg.wordM + 10
  let Kc := 4 + appCArenaConst extCfg vCfg +
    703 * (appCDictCapConst extCfg vCfg + dpKMin) + 716 +
    extCfg.wordConst + vCfg.wordConst + 4200
  let K := max Kn (max Km Kc)
  have h2c : K + 1 ≤ 2 ^ c := by
    have hlt : K + 1 < 2 ^ appCLinearWordC extCfg vCfg dpKMin :=
      Nat.lt_pow_succ_log_self (by norm_num) (K + 1)
    have hpow : 2 ^ appCLinearWordC extCfg vCfg dpKMin ≤ 2 ^ c :=
      Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hprod : (K + 1) * (n + 2 * m + 5) ≤ 2 ^ w :=
    le_trans (Nat.mul_le_mul_right _ h2c) (two_pow_linearWordSize_encodeGraph c n es)
  have hKn : Kn ≤ K := le_max_left _ _
  have hKm : Km ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKc : Kc ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hexp : (K + 1) * (n + 2 * m + 5) = K * n + 2 * (K * m) + 5 * K + n + 2 * m + 5 := by ring
  have hlin_bound : ∀ a b d : ℕ, a ≤ Kn → b ≤ Km → d ≤ Kc → a * n + b * m + d < 2 ^ w := by
    intro a b d ha hb hd
    have h1 : a * n ≤ K * n := Nat.mul_le_mul_right n (le_trans ha hKn)
    have h2 : b * m ≤ K * m := Nat.mul_le_mul_right m (le_trans hb hKm)
    have h3 : d ≤ K := le_trans hd hKc
    omega
  have htot : appCTotalSpace extCfg vCfg dpKMin n m + 2 < 2 ^ w := by
    unfold appCTotalSpace appCAlgSpace appCArenaSize appCDictMemSize appCDictCap
    rw [DictWrap.rdictMemSize_eq]
    have hcap_le : max (16 * m + appCDictCapConst extCfg vCfg) dpKMin ≤
        16 * m + appCDictCapConst extCfg vCfg + dpKMin := by omega
    have h703 := Nat.mul_le_mul_left 703 hcap_le
    have hlt := hlin_bound (appCArenaSlopeN extCfg vCfg)
      (4 + appCArenaSlopeM extCfg vCfg + 703 * 16)
      (4 + appCArenaConst extCfg vCfg + 703 * (appCDictCapConst extCfg vCfg + dpKMin) + 716)
      (by dsimp only [Kn]; omega) (by dsimp only [Km]; omega) (by dsimp only [Kc]; omega)
    have hdist : (4 + appCArenaSlopeM extCfg vCfg + 703 * 16) * m =
        4 * m + appCArenaSlopeM extCfg vCfg * m + 703 * (16 * m) := by ring
    have hdist2 : 703 * (16 * m + appCDictCapConst extCfg vCfg + dpKMin) =
        703 * (16 * m) + 703 * (appCDictCapConst extCfg vCfg + dpKMin) := by ring
    linarith
  refine ⟨htot, by unfold appCTotalSpace at htot; omega, ?_, ?_, ?_, ?_⟩
  · have hlt1 := hlin_bound extCfg.wordN extCfg.wordM extCfg.wordConst
      (by dsimp only [Kn]; omega) (by dsimp only [Km]; omega) (by dsimp only [Kc]; omega)
    have hlt2 := hlin_bound 0 6 20
      (by omega) (by dsimp only [Km]; omega) (by dsimp only [Kc]; omega)
    unfold eulerWordBound ExtendToCfg.wordBound
    exact max_lt hlt1 (by omega)
  · have hlt := hlin_bound extCfg.wordN extCfg.wordM extCfg.wordConst
      (by dsimp only [Kn]; omega) (by dsimp only [Km]; omega) (by dsimp only [Kc]; omega)
    unfold ExtendToCfg.wordBound; omega
  · have hlt := hlin_bound vCfg.wordN vCfg.wordM vCfg.wordConst
      (by dsimp only [Kn]; omega) (by dsimp only [Km]; omega) (by dsimp only [Kc]; omega)
    unfold VizingBatchExtendCfg.wordBound; omega
  · have hlt := hlin_bound 0 0 4096 (by omega) (by omega) (by dsimp only [Kc]; omega)
    omega

/-! ### 4. Single-session dictionary opener (`appCOpenDictProg`) -/

/-- **Single-session dictionary opener**: given `(n, m)` with `m ≥ 1`, computes
`bWord = (Nat.log 2 (2 * m + max n m + 4) + 1 + cProg) / 2 = linearWordSize cProg (encodeGraph n es) / 2`,
computes `dictH = appCAlgSpace extCfg vCfg n m` and `cap = max (16 * m + dictCapConst) dpKMin`,
calls `rdictInitP(dictH, cap, bWord)` once, and returns `dictH`. Never calls `rdictClear`. -/
wram_def appCOpenDictProg (cProg arenaSlopeN arenaSlopeM arenaConst dictCapConst dpKMin : ℕ)
    (log2P rdictInitP : ℕ) (n, m) {
  mx := n
  if mx < m {
    mx := m
  }
  encN := 2 * m + mx + 4
  lg := log2P(encN)
  bWord := (lg + 1 + cProg) / 2
  dictH := 4 * m + 2 + arenaSlopeN * n + arenaSlopeM * m + arenaConst
  cap := 16 * m + dictCapConst
  if cap < dpKMin {
    cap := dpKMin
  }
  r := rdictInitP(dictH, cap, bWord)
  return dictH
}

/-- Specification of `appCOpenDictProg`: transitions a closed `DS9.DictState` (`ds (3, 0) = none`)
to a clean open state `dictCleanInv (appCAlgSpace extCfg vCfg n m) (appCDictCap extCfg vCfg dp.kMin m) ds'`
and returns `dictH = appCAlgSpace extCfg vCfg n m`, using zero heap. -/
def appCOpenDictOSpec (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (cProg : ℕ) (dp : DS9.RDictProcs) (isPriv : ℕ → Bool) (w : ℕ) :
    OSpec DS9.DictState (ℕ × ℕ) where
  pre := fun ⟨n, m⟩ args ds =>
    ⌜args = [n, m] ∧
      ds (3, 0) = none ∧
      1 ≤ m ∧
      2 ≤ n ∧
      n ≤ 2 * m ∧
      2 ≤ dp.kMin ∧
      dp.memSize = DictWrap.rdictMemSize ∧
      dp.colorBound = none ∧
      dp.keyBound = none ∧
      w = Nat.log 2 (2 * m + max n m + 4) + 1 + cProg ∧
      appCTotalSpace extCfg vCfg dp.kMin n m + 2 < 2 ^ w ∧
      4096 < 2 ^ w ∧
      (∀ a, appCAlgSpace extCfg vCfg n m ≤ a →
        a < appCAlgSpace extCfg vCfg n m + appCDictMemSize extCfg vCfg dp.kMin m →
        isPriv a = true)⌝
  post := fun ⟨n, m⟩ args _ r ds' =>
    ⌜args = [n, m] ∧
      r = appCAlgSpace extCfg vCfg n m ∧
      dictCleanInv (appCAlgSpace extCfg vCfg n m)
        (appCDictCap extCfg vCfg dp.kMin m) ds'⌝

/-- Deterministic step bound for `appCOpenDictProg` under `n ≤ 2 * m`: `O(m + 1)` (no `log n`
factor because `Nat.log 2 (2 * m + max n m + 4) ≤ 4 * m + 4`). -/
def appCOpenDictCost (m : ℕ) : ℕ := 80 * m + 300

private theorem log2WordCost_encN_le {n m : ℕ} (hnm : n ≤ 2 * m) :
    log2WordCost (2 * m + max n m + 4) ≤ 80 * m + 95 := by
  unfold log2WordCost
  have hle : Nat.log 2 (2 * m + max n m + 4) ≤ 2 * m + max n m + 4 := Nat.log_le_self 2 _
  omega

/-- Deterministic `OMeets` verification of `appCOpenDictProg` under `DS9.rdictOracle`. -/
theorem appCOpenDictProg_omeets {extCfg : ExtendToCfg} {vCfg : VizingBatchExtendCfg}
    {cProg : ℕ} {dp : DS9.RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {f log2P : ℕ}
    (hOf : (DS9.rdictOracle w dp isPriv).call f = none)
    (hp : p.procs[f]? = some (appCOpenDictProg cProg
      (appCArenaSlopeN extCfg vCfg) (appCArenaSlopeM extCfg vCfg) (appCArenaConst extCfg vCfg)
      (appCDictCapConst extCfg vCfg) dp.kMin log2P dp.fInit))
    (hlog : MeetsPriv w p log2P ((log2WordSpec w).withCost fun x _ => log2WordCost x))
    (hno_log : p.NoOracle (DS9.rdictOracle w dp isPriv) log2P) :
    OMeets (DS9.rdictOracle w dp isPriv) w p f
      ((appCOpenDictOSpec extCfg vCfg cProg dp isPriv w).withCost fun x _ =>
        appCOpenDictCost x.2) := by
  let O := DS9.rdictOracle w dp isPriv
  have hlogO := hlog.toOracle (O := O) hno_log
  have hinitO : OMeets O w p dp.fInit (DS9.rdictInitSpec w dp isPriv) :=
    DS9.rdictInit_omeets isPriv
  sep_enter ⟨n, m⟩ with hclosed hm1 hn2 hnm hKmin2 hmem hcb hkb hw_eq htot h4096 hpriv
  have hFits : dp.KeyBoundFits (appCDictCap extCfg vCfg dp.kMin m) :=
    DS9.keyBoundFits_of_none hkb
  have halg_lt : appCAlgSpace extCfg vCfg n m + 2 < 2 ^ w := by
    unfold appCTotalSpace at htot; omega
  have hdictMem_lt : appCDictMemSize extCfg vCfg dp.kMin m < 2 ^ w := by
    unfold appCTotalSpace at htot; omega
  have hcap_lt : appCDictCap extCfg vCfg dp.kMin m < 2 ^ w := by
    unfold appCDictMemSize at hdictMem_lt
    rw [DictWrap.rdictMemSize_eq] at hdictMem_lt; omega
  have hslopeN_lt : appCArenaSlopeN extCfg vCfg < 2 ^ w := by
    unfold appCAlgSpace appCArenaSize at halg_lt
    have := Nat.le_mul_of_pos_right (appCArenaSlopeN extCfg vCfg) (by omega : 0 < n)
    omega
  have hslopeM_lt : appCArenaSlopeM extCfg vCfg < 2 ^ w := by
    unfold appCAlgSpace appCArenaSize at halg_lt
    have := Nat.le_mul_of_pos_right (appCArenaSlopeM extCfg vCfg) (by omega : 0 < m)
    omega
  have hconst_lt : appCArenaConst extCfg vCfg < 2 ^ w := by
    unfold appCAlgSpace appCArenaSize at halg_lt; omega
  have hdcc_lt : appCDictCapConst extCfg vCfg < 2 ^ w := by
    unfold appCDictCap at hcap_lt; omega
  have hkmin_lt : dp.kMin < 2 ^ w := by
    unfold appCDictCap at hcap_lt; omega
  have hcProg_lt : cProg < 2 ^ w := by
    have : w < 2 ^ w := Nat.lt_two_pow_self
    omega
  have hencN_lt : 2 * m + max n m + 4 < 2 ^ w := by
    unfold appCAlgSpace appCArenaSize appCArenaSlopeN appCArenaSlopeM appCArenaConst at halg_lt
    have h1 : 4 * m + 4 ≤ 4 * m + 2 +
        (max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002) * n +
         max (max (3 * eulerPoolB extCfg) extCfg.scratchSlope) (max vCfg.scratchSlope 8) * m +
         max (1 + max (eulerPoolC0 extCfg) extCfg.scratchConst) (max vCfg.scratchConst 10)) := by
      omega
    omega
  have hlog_cost : log2WordCost (2 * m + max n m + 4) ≤ 80 * m + 95 :=
    log2WordCost_encN_le hnm
  have hInitOk : DS9.RDictInitOk w dp isPriv
      (appCAlgSpace extCfg vCfg n m) (appCDictCap extCfg vCfg dp.kMin m) (w / 2) := by
    refine DS9.rdictInitOk_halfWord (by unfold appCDictCap; omega)
      (by unfold appCDictCap; omega) h4096 (by omega) hcap_lt
      (by rw [hmem]; exact hdictMem_lt)
      (by rw [hmem]; unfold appCTotalSpace appCDictMemSize at htot; omega)
      (fun a h1 h2 => hpriv a h1 (by rw [hmem] at h2; exact h2))
  -- Factor the post-`mx := max n m` suffix so `sep_run` stays fast in both branches
  have hsuff : ∀ (mx : ℕ) (cr : ℤ), mx = max n m → (80 * m + 260 : ℤ) ≤ cr →
      OSE O w p ["n", "m", "mx", "encN", "lg", "bWord", "dictH", "cap", "r"]
        [n, m, mx, 0, 0, 0, 0, 0, 0] ds cr []
        (.seq (.assign 3 (.bin .add (.bin .add (.bin .mul (.const 2) (.reg 1)) (.reg 2)) (.const 4)))
          (.seq (.call 4 log2P [.reg 3])
            (.seq (.assign 5 (.bin .div (.bin .add (.bin .add (.reg 4) (.const 1)) (.const cProg)) (.const 2)))
              (.seq (.assign 6 (.bin .add (.bin .add (.bin .add (.bin .add (.bin .mul (.const 4) (.reg 1)) (.const 2))
                  (.bin .mul (.const (appCArenaSlopeN extCfg vCfg)) (.reg 0)))
                  (.bin .mul (.const (appCArenaSlopeM extCfg vCfg)) (.reg 1)))
                  (.const (appCArenaConst extCfg vCfg))))
                (.seq (.assign 7 (.bin .add (.bin .mul (.const 16) (.reg 1)) (.const (appCDictCapConst extCfg vCfg))))
                  (.seq (.cond (.bin .lt (.reg 7) (.const dp.kMin)) (.assign 7 (.const dp.kMin)) .nop)
                    (.seq (.call 8 dp.fInit [.reg 6, .reg 7, .reg 5])
                      (.ret (.reg 6)))))))))
        (fun o _ ds' =>
          ((appCOpenDictOSpec extCfg vCfg cProg dp isPriv w).withCost fun x _ =>
            appCOpenDictCost x.2).post (n, m) [n, m] ds o.value ds') := by
    intro mx cr hmx hcr
    subst hmx
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have halg_eq : 4 * m + 2 + appCArenaSlopeN extCfg vCfg * n +
        appCArenaSlopeM extCfg vCfg * m + appCArenaConst extCfg vCfg =
        appCAlgSpace extCfg vCfg n m := by
      unfold appCAlgSpace appCArenaSize; omega
    have hcap1_lt : 16 * m + appCDictCapConst extCfg vCfg < 2 ^ w := by
      unfold appCDictCap at hcap_lt; omega
    sep_step
    sep_step from (2 * m + max n m + 4)
    sep_step
    sep_step
    sep_step
    sep_step
    · sep_step
      have hcap_eq : dp.kMin = appCDictCap extCfg vCfg dp.kMin m := by
        unfold appCDictCap; omega
      sep_step from (appCAlgSpace extCfg vCfg n m, appCDictCap extCfg vCfg dp.kMin m, w / 2)
      sep_run
      rw [hkb, hcb]
      exact dictCleanInv_of_dictOpenState _ _ _
    · sep_step
      have hcap_eq : 16 * m + appCDictCapConst extCfg vCfg =
          appCDictCap extCfg vCfg dp.kMin m := by
        unfold appCDictCap; omega
      sep_step from (appCAlgSpace extCfg vCfg n m, appCDictCap extCfg vCfg dp.kMin m, w / 2)
      sep_run
      rw [hkb, hcb]
      exact dictCleanInv_of_dictOpenState _ _ _
  sep_step
  sep_step
  · sep_step
    exact hsuff m _ (by omega) (by unfold appCOpenDictCost; omega)
  · sep_step
    exact hsuff n _ (by omega) (by unfold appCOpenDictCost; omega)

/-! ### 5. Heap splitting helpers for the shared arena -/

theorem encodeGraph_assn_split {n : ℕ} (es : List (Fin n × Fin n)) :
    Assn.list 0 (encodeGraph n es) =
      (0 ↦ n) * (1 ↦ es.length) * Assn.list 2 (edgeCells (toNatEdges es)) := by
  rw [encodeGraph_eq es]
  simp only [Assn.list, zero_add, mul_assoc]

theorem encodeGraph_length_eq' {n : ℕ} (es : List (Fin n × Fin n)) :
    (encodeGraph n es).length = 2 + 2 * es.length := by
  rw [length_encodeGraph]; omega

/-- Split the non-private zeroed cells `[2 + 2m .. 2^w)` into `sub (m)`, `col (m)`,
`arena (appCArenaSize)`, and leftover `gc`. -/
theorem cells_to_appC_workspace {isPriv : ℕ → Bool} {w n m : ℕ}
    (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (hpriv : ∀ a < appCAlgSpace extCfg vCfg n m, isPriv a = false)
    (hfit : appCAlgSpace extCfg vCfg n m ≤ 2 ^ w) :
    Assn.cells {a | 2 + 2 * m ≤ a ∧ a < 2 ^ w ∧ isPriv a = false} (fun _ => 0) ≤
      (Assn.list (2 + 2 * m) (List.replicate m 0) *
       Assn.list (3 * m + 2) (List.replicate m 0) *
       Assn.free (4 * m + 2) (appCArenaSize extCfg vCfg n m)) * Assn.gc := by
  have hlen : 2 + 2 * m + (appCAlgSpace extCfg vCfg n m - (2 + 2 * m)) =
      appCAlgSpace extCfg vCfg n m := by
    unfold appCAlgSpace; omega
  have h1 := cells_nonPriv_le_free_gc (w := w) (len := 2 + 2 * m)
    (k := appCAlgSpace extCfg vCfg n m - (2 + 2 * m)) (isPriv := isPriv)
    (by omega) (fun a _ ha => hpriv a (by omega))
  have hfree_split : Assn.free (2 + 2 * m) (appCAlgSpace extCfg vCfg n m - (2 + 2 * m)) =
      Assn.list (2 + 2 * m) (List.replicate m 0) *
      Assn.list (3 * m + 2) (List.replicate m 0) *
      Assn.free (4 * m + 2) (appCArenaSize extCfg vCfg n m) := by
    have hsum : appCAlgSpace extCfg vCfg n m - (2 + 2 * m) =
        m + (m + appCArenaSize extCfg vCfg n m) := by
      unfold appCAlgSpace; omega
    unfold Assn.free
    rw [hsum, List.replicate_add, List.replicate_add, Assn.list_append, Assn.list_append,
      List.length_replicate]
    have ha1 : 2 + 2 * m + m = 3 * m + 2 := by omega
    have ha2 : 2 + 2 * m + m + m = 4 * m + 2 := by omega
    rw [ha2, ha1, mul_assoc]
  rwa [hfree_split] at h1

private theorem eulerExactDepth_le_self' : ∀ B : ℕ, eulerExactDepth B ≤ B := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases h2 : B ≤ 2
    · rw [eulerExactDepth_of_le_two h2]; omega
    · have h3 : 3 ≤ B := by omega
      rw [← eulerExactDepth_step h3]
      have hih := ih (B / 2 + 1) (by omega)
      omega

/-- Split `Assn.free arenaP (appCArenaSize extCfg vCfg n m)` for Stage 1 (`Euler-Color` /
`Multi-Euler-Color`) and recombine identically after Stage 1 returns all scratch zeroed. -/
theorem appC_arena_split_stage1 (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (arenaP n m Δ : ℕ) (hΔm : Δ ≤ m) :
    let L := eulerPoolSize (eulerPoolB extCfg) (eulerPoolC0 extCfg) m (eulerExactDepth Δ)
    let used := (n + 1) + n + extCfg.vertScratchSize n + L
    used ≤ appCArenaSize extCfg vCfg n m ∧
    Assn.free arenaP (appCArenaSize extCfg vCfg n m) =
      (Assn.list arenaP (List.replicate (n + 1) 0) *
       Assn.list (arenaP + n + 1) (List.replicate n 0) *
       Assn.list (arenaP + 2 * n + 1) (List.replicate (extCfg.vertScratchSize n) 0) *
       Assn.list (arenaP + 2 * n + 1 + extCfg.vertScratchSize n) (List.replicate L 0)) *
      Assn.free (arenaP + used) (appCArenaSize extCfg vCfg n m - used) := by
  intro L used
  have hL_le : L ≤ 3 * eulerPoolB extCfg * m + eulerPoolC0 extCfg :=
    eulerPoolSize_linear_le (le_trans (eulerExactDepth_le_self' Δ) hΔm)
  have hused_le : used ≤ appCArenaSize extCfg vCfg n m := by
    unfold appCArenaSize appCArenaSlopeN appCArenaSlopeM appCArenaConst
    have h1 : (2 + extCfg.vertArrays) * n ≤
        max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002) * n :=
      Nat.mul_le_mul_right n (le_max_left _ _)
    have h2 : 3 * eulerPoolB extCfg * m ≤
        max (max (3 * eulerPoolB extCfg) extCfg.scratchSlope) (max vCfg.scratchSlope 8) * m :=
      Nat.mul_le_mul_right m (le_trans (le_max_left _ _) (le_max_left _ _))
    have hdist : (2 + extCfg.vertArrays) * n = n + n + extCfg.vertScratchSize n := by
      unfold ExtendToCfg.vertScratchSize; ring
    dsimp only [used]
    omega
  refine ⟨hused_le, ?_⟩
  rw [free_split_sub_c4 arenaP used (appCArenaSize extCfg vCfg n m) hused_le]
  congr 1
  unfold Assn.free
  dsimp only [used]
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate]
  have ha1 : arenaP + (n + 1) = arenaP + n + 1 := by omega
  have ha2 : arenaP + (n + 1 + n) = arenaP + 2 * n + 1 := by omega
  have ha3 : arenaP + (n + 1 + n + extCfg.vertScratchSize n) =
      arenaP + 2 * n + 1 + extCfg.vertScratchSize n := by omega
  rw [ha1, ha2, ha3]

/-- Split `Assn.free arenaP (appCArenaSize extCfg vCfg n m)` for Stage 2 (`Lemma C.2`). -/
theorem appC_arena_split_stage2 (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (arenaP n m : ℕ) :
    let used := extCfg.vertScratchSize n + extCfg.edgeScratchSize m
    used ≤ appCArenaSize extCfg vCfg n m ∧
    Assn.free arenaP (appCArenaSize extCfg vCfg n m) =
      (Assn.list arenaP (List.replicate (extCfg.vertScratchSize n) 0) *
       Assn.list (arenaP + extCfg.vertScratchSize n) (List.replicate (extCfg.edgeScratchSize m) 0)) *
      Assn.free (arenaP + used) (appCArenaSize extCfg vCfg n m - used) := by
  intro used
  have hused_le : used ≤ appCArenaSize extCfg vCfg n m := by
    dsimp only [used]
    unfold appCArenaSize appCArenaSlopeN appCArenaSlopeM appCArenaConst
      ExtendToCfg.vertScratchSize ExtendToCfg.edgeScratchSize
    have h1 : extCfg.vertArrays * n ≤
        max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002) * n :=
      Nat.mul_le_mul_right n (le_trans (by omega : extCfg.vertArrays ≤ 2 + extCfg.vertArrays)
        (le_max_left _ _))
    have h2 : extCfg.scratchSlope * m ≤
        max (max (3 * eulerPoolB extCfg) extCfg.scratchSlope) (max vCfg.scratchSlope 8) * m :=
      Nat.mul_le_mul_right m (le_trans (le_max_right _ _) (le_max_left _ _))
    omega
  refine ⟨hused_le, ?_⟩
  rw [free_split_sub_c4 arenaP used (appCArenaSize extCfg vCfg n m) hused_le]
  congr 1
  unfold Assn.free
  dsimp only [used]
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-! ### 6. Structured inputs and bridges to `IsEdgeColoring` / `IsMultiEdgeColoring` -/

/-- Structured input for Corollary C.1 part 1 (`SmallDegreeEdgeColoringStatement`): a simple graph
on `Fin n` with no isolated vertices, given as a valid edge list `es`. -/
structure AppCSimpleInput where
  n : ℕ
  G : SimpleGraph (Fin n)
  hdec : DecidableRel G.Adj
  es : List (Fin n × Fin n)
  hnoiso : ∀ v, ∃ w, G.Adj v w
  hes : IsEdgeList G es

attribute [instance] AppCSimpleInput.hdec

def AppCSimpleInput.enc (x : AppCSimpleInput) : List ℕ :=
  encodeGraph x.n x.es

def AppCSimpleInput.IsValidColoring (x : AppCSimpleInput) (out : List ℕ) : Prop :=
  ∃ χ : Sym2 (Fin x.n) → ℕ,
    IsEdgeColoring x.G (x.G.maxDegree + 1) χ ∧ out = x.es.map fun e => χ s(e.1, e.2)

theorem appCSimple_isValidColoring_nil {x : AppCSimpleInput} (hm : x.es.length = 0) :
    x.IsValidColoring [] := by
  have hes_nil : x.es = [] := List.eq_nil_of_length_eq_zero hm
  refine ⟨fun _ => 0, ⟨fun e he => ?_, fun e he => ?_⟩, by simp [hes_nil]⟩
  · have := (x.hes.2 e).mp he; simp [hes_nil] at this
  · have := (x.hes.2 e).mp he; simp [hes_nil] at this

theorem appCSimple_isValidColoring_of_fullColoring {x : AppCSimpleInput} {col' : List ℕ}
    (hlen : col'.length = x.es.length)
    (hfull : (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).IsFullColoring
      ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg + 1)
      (colOfList x.es.length col')) :
    x.IsValidColoring col' := by
  have hΔ : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).maxDeg = x.G.maxDegree :=
    EdgeGraph.maxDeg_ofSimpleGraph x.hes
  have hfull' : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).IsFullColoring
      (x.G.maxDegree + 1) (colOfList x.es.length col') := by
    rw [← hΔ]; exact hfull
  obtain ⟨χ, hcol, hagree⟩ := EdgeGraph.exists_isEdgeColoring_of_isFullColoring hfull'
  refine ⟨χ, hcol, ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi_es : i < x.es.length := by omega
  have hsome := hagree ⟨i, hi_es⟩
  have hval := (colOfList_eq_some_iff.mp hsome).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.get_eq_getElem] at hval
  simpa using hval

theorem appCSimple_n_le_two_mul_m (x : AppCSimpleInput) : x.n ≤ 2 * x.es.length := by
  let hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
  let G' := EdgeGraph.ofEdgeList x.es hloop
  have hno : ∀ v : Fin x.n, 0 < G'.deg v := by
    intro v
    obtain ⟨w, hadj⟩ := x.hnoiso v
    have hmem_s : s(v, w) ∈ x.es.map (fun e => s(e.1, e.2)) := (x.hes.2 s(v, w)).mp hadj
    obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hmem_s
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_mem
    have hv_in : v ∈ G'.ends ⟨i, hi⟩ := by
      simp only [G', EdgeGraph.ofEdgeList, List.get_eq_getElem, hp_eq, Sym2.mem_iff]
      exact Or.inl trivial
    exact Finset.card_pos.mpr ⟨⟨i, hi⟩, EdgeGraph.mem_incident.mpr ⟨Finset.mem_univ _, hv_in⟩⟩
  have hcard := card_le_two_mul_card_edges_of_no_isolated hno
  simpa [G', EdgeGraph.ofEdgeList, Fintype.card_fin] using hcard

theorem appCSimple_two_le_n_of_edges_pos (x : AppCSimpleInput) (hm : 1 ≤ x.es.length) :
    2 ≤ x.n := by
  have hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
  have he : x.es[0] ∈ x.es := List.getElem_mem (by omega)
  have hne : x.es[0].1 ≠ x.es[0].2 := hloop _ he
  have h1 : x.es[0].1.val < x.n := x.es[0].1.isLt
  have h2 : x.es[0].2.val < x.n := x.es[0].2.isLt
  have hval_ne : x.es[0].1.val ≠ x.es[0].2.val := fun h => hne (Fin.ext h)
  omega

/-- Structured input for Corollary C.1 part 2 (`SmallDegreeMultigraphEdgeColoringStatement`): a
loopless multigraph on `Fin n` with no isolated vertices, given as an edge list `es`. -/
structure AppCMultiInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  hnoiso : ∀ v : Fin n, 0 < multiDegree es v

def AppCMultiInput.enc (x : AppCMultiInput) : List ℕ :=
  encodeGraph x.n x.es

def AppCMultiInput.IsValidColoring (x : AppCMultiInput) (out : List ℕ) : Prop :=
  ∃ χ : Fin x.es.length → ℕ,
    IsMultiEdgeColoring x.es (multiMaxDegree x.es + maxEdgeMultiplicity x.es) χ ∧
    out = List.ofFn χ

theorem appCMulti_isValidColoring_nil {x : AppCMultiInput} (hm : x.es.length = 0) :
    x.IsValidColoring [] := by
  refine ⟨fun i => Fin.elim0 (hm ▸ i), ⟨fun i => Fin.elim0 (hm ▸ i),
    fun i => Fin.elim0 (hm ▸ i)⟩, ?_⟩
  rw [List.ofFn_eq_nil_iff.mpr hm]

theorem appCMulti_isValidColoring_of_fullColoring {x : AppCMultiInput} {col' : List ℕ}
    (hlen : col'.length = x.es.length)
    (hfull : (EdgeGraph.ofEdgeList x.es x.hloop).IsFullColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
      (colOfList x.es.length col')) :
    x.IsValidColoring col' := by
  have hΔ : (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg = multiMaxDegree x.es :=
    EdgeGraph.maxDeg_ofEdgeList x.es x.hloop
  have hμ : (EdgeGraph.ofEdgeList x.es x.hloop).maxMult = maxEdgeMultiplicity x.es :=
    EdgeGraph.maxMult_ofEdgeList x.es x.hloop
  rw [hΔ, hμ] at hfull
  obtain ⟨hmc, hsome⟩ := EdgeGraph.isMultiEdgeColoring_of_isFullColoring hfull
  refine ⟨fun i => (colOfList x.es.length col' i).getD 0, hmc, ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi_es : i < x.es.length := by omega
  have h1 := hsome ⟨i, hi_es⟩
  have hval := (colOfList_eq_some_iff.mp h1).1
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ hi] at hval
  exact hval

theorem appCMulti_n_le_two_mul_m (x : AppCMultiInput) : x.n ≤ 2 * x.es.length := by
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  have hno : ∀ v : Fin x.n, 0 < G.deg v := fun v => by
    have hdeg_eq : G.deg v = multiDegree x.es v := EdgeGraph.deg_ofEdgeList x.es x.hloop v
    rw [hdeg_eq]; exact x.hnoiso v
  have hcard := card_le_two_mul_card_edges_of_no_isolated hno
  simpa [G, EdgeGraph.ofEdgeList, Fintype.card_fin] using hcard

theorem appCMulti_two_le_n_of_edges_pos (x : AppCMultiInput) (hm : 1 ≤ x.es.length) :
    2 ≤ x.n := by
  have he : x.es[0] ∈ x.es := List.getElem_mem (by omega)
  have hne : x.es[0].1 ≠ x.es[0].2 := x.hloop _ he
  have h1 : x.es[0].1.val < x.n := x.es[0].1.isLt
  have h2 : x.es[0].2.val < x.n := x.es[0].2.isLt
  have hval_ne : x.es[0].1.val ≠ x.es[0].2.val := fun h => hne (Fin.ext h)
  omega

end Vizing.AppCProg
