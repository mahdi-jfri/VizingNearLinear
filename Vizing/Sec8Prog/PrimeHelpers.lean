module

public import Vizing.Sec8Prog.ModelBridge
public import Vizing.DS9.AltPathProg
public import Vizing.DS9.AltPathFlipU
public import WordRAM.Syntax

/-!
# Helper procedures for `Prime-U-Fans` (Algorithm 7)

Implements and verifies the path-traversal and path-flipping building blocks of `primeStepProg`
using `Vizing/DS9/` operations (`altPathTraverse`, `altPathFlipBufU`):

* `primeTraverseOne (fTraverse) (cH, m, x0, a, b, rem, buf, endOut)`: traverses up to
  `min (rem + 1) m` edges of `G.maxAltPath cfg.κ χ a b x0` (handling the `a = b` degenerate case
  when `α' = γ` or `β' = δ`), returning `min |P| (rem + 1)` in `O(min |P| (rem + 1) + 1)` oracle
  time.
* `primeTraversePaths (fTravOne) (cH, m, cap, recBuf, α', β', bufU, bufV, bufW, metaOut)`:
  traverses `Pu`, `Pv`, `Pw` with shared budget `cap`, aborting as soon as the cumulative length
  exceeds `cap`. Writes `[lenU, yu, lenV, yv, lenW, yw]` into `metaOut[0..5]` and returns `1` iff
  `|Pu| + |Pv| + |Pw| ≤ cap`, in `O(cap + 1)` oracle time.
* `primeFlipPaths (fFlipBufU) (cH, uH, recBuf, α', β', bufU, bufV, bufW, metaOut)`:
  flips `Pu`, `Pv`, and (if `yv ≠ w`) `Pw` in `(ColoringDS, UCompDS)` via `altPathFlipBufU`
  (skipping empty paths so `a ≠ b` always holds), in `O(|Pu| + |Pv| + |Pw| + 1)` oracle time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.Sec8Prog

open Vizing.DS9 Vizing.EdgeGraph

/-! ### `primeTraverseOne`: single capped path traversal handling `a = b` -/

/-- Traverse up to `min (rem + 1) m` edges of the maximal `{a, b}`-alternating path from `x0`
(handling `a = b`, where the maximal path is empty). Writes the visited edges into `buf` and the
reached vertex into `mem[endOut]`, returning `min |P| (rem + 1)`. -/
wram_def primeTraverseOne (fTraverse : ℕ) (cH, m, x0, a, b, rem, buf, endOut) {
  if a == b {
    mem[endOut] := x0
    return 0
  }
  if rem < m {
    cap := rem + 1
  } else {
    cap := m
  }
  len := fTraverse(cH, x0, a, b, cap, buf, endOut)
  return len
}

/-- Specification of `primeTraverseOne`: returns `len = min |P| (rem + 1)` where
`P = G.maxAltPath cfg.κ χ a b x0`. Whenever `len ≤ rem`, we have `|P| = len ≤ rem`,
`bufL'.take len = P`, and `endV = G.maxAltPathEnd cfg.κ χ a b x0`. -/
def primeTraverseOneSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (cfg, G, χ, x0, a, b, rem, bufL, endVal) args ds =>
    ⨆ (cH : ℕ) (buf : ℕ) (endOut : ℕ),
      ⌜args = [cH, cfg.m, x0, a, b, rem, buf, endOut] ∧
        x0 < cfg.n ∧ 1 ≤ a ∧ a ≤ cfg.κ ∧ 1 ≤ b ∧ b ≤ cfg.κ ∧
        b ∈ G.miss cfg.κ χ x0 ∧ cfg.m ≤ bufL.length⌝ *
      coloringDS w cH cfg G χ ds * Assn.list buf bufL * (endOut ↦ endVal)
  post := fun (cfg, G, χ, x0, a, b, rem, bufL, _) args ds len ds' =>
    ⨆ (cH : ℕ) (buf : ℕ) (endOut : ℕ) (bufL' : List ℕ) (endV : ℕ),
      let P := G.maxAltPath cfg.κ χ a b x0
      ⌜args = [cH, cfg.m, x0, a, b, rem, buf, endOut] ∧ ds' = ds ∧
        len = min P.length (rem + 1) ∧
        bufL'.length = bufL.length ∧
        (len ≤ rem → P.length = len ∧ bufL'.take len = P ∧
          endV = G.maxAltPathEnd cfg.κ χ a b x0) ∧
        (rem < len → rem < P.length) ∧
        endV < cfg.n⌝ *
      coloringDS w cH cfg G χ ds * Assn.list buf bufL' * (endOut ↦ endV)

theorem primeTraverseOne_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fTraverse : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeTraverseOne fTraverse))
    (isPriv : ℕ → Bool)
    (hTrav : OMeets (rdictOracle w dp isPriv) w p fTraverse
      ((altPathTraverseSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, cap, _, _) := x
        160 * min (G.maxAltPath cfg.κ χ a b x0).length cap + 200)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeTraverseOneSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, rem, _, _) := x
        160 * min (G.maxAltPath cfg.κ χ a b x0).length (rem + 1) + 235) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, x0, a, b, rem, bufL, endVal⟩ with hx0 ha1 ha2 hb1 hb2 hmiss hbuf
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  set P := G.maxAltPath cfg.κ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cfg.κ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cfg.κ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
      (Or.inr hmiss)
  have hP_le_m : P.length ≤ cfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hmiss_or : a ∈ G.miss cfg.κ χ x0 ∨ b ∈ G.miss cfg.κ χ x0 := Or.inr hmiss
  sep_step
  · -- `a = b`: `P = []` and `y = x0`
    have hP_nil : P = [] := by
      by_contra hne
      exact hP_spec.ne_colors_of_ne_nil hne hcond
    have hy_eq : x0 = y := (hP_nil ▸ hP_spec.1.1).eq_of_nil
    sep_run
    · simp [hP_nil]
    · intro _; refine ⟨by simp [hP_nil], by simp [hP_nil], hy_eq⟩
  · -- `a ≠ b`: call `altPathTraverse` with `cap = min (rem + 1) cfg.m`
    sep_step; sep_step
    · -- `rem < cfg.m`, so `cap = rem + 1 ≤ cfg.m`
      have hcap_le : rem + 1 ≤ bufL.length := by omega
      have hcap_w : rem + 1 < 2 ^ w := by have := hW.m_lt; omega
      sep_step
      sep_step from (cfg, G, χ, x0, a, b, rem + 1, bufL, endVal)
      subst hlen
      have hbl' : bufL'.length = bufL.length := by assumption
      have htake : bufL'.take (min P.length (rem + 1)) = P.take (min P.length (rem + 1)) := by assumption
      have hend_eq : P.length ≤ rem + 1 → endV = y := by assumption
      have hend_lt : endV < cfg.n := by assumption
      sep_run
      · rw [← hP_def]; omega
      · intro hgt; rw [← hP_def] at hgt; omega
      · intro hle
        rw [← hP_def] at hle ⊢
        have hPle : P.length ≤ rem := by omega
        have hPeq : P.length = min P.length (rem + 1) := by omega
        refine ⟨hPeq, ?_, hend_eq (by omega)⟩
        rw [htake, ← hPeq, List.take_length]
    · -- `cfg.m ≤ rem`, so `cap = cfg.m`
      have hcap_w : cfg.m < 2 ^ w := hW.m_lt
      have hmin_eq : min P.length cfg.m = min P.length (rem + 1) := by omega
      sep_step
      sep_step from (cfg, G, χ, x0, a, b, cfg.m, bufL, endVal)
      subst hlen
      have hbl' : bufL'.length = bufL.length := by assumption
      have htake : bufL'.take (min P.length cfg.m) = P.take (min P.length cfg.m) := by assumption
      have hend_eq : P.length ≤ cfg.m → endV = y := by assumption
      have hend_lt : endV < cfg.n := by assumption
      sep_run
      · rw [← hP_def]; omega
      · intro hle
        have hPeq : P.length = min P.length cfg.m := by omega
        refine ⟨by omega, ?_, hend_eq hP_le_m⟩
        rw [← hP_def, htake, ← hPeq, List.take_length]

/-! ### `primeTraversePaths`: capped traversal of `Pu`, `Pv`, `Pw` -/

/-- Traverse `Pu` (`{α', γ}` from `u`), `Pv` (`{β', δ}` from `v`), and `Pw` (`{β', δ}` from `w`)
with shared length cap `cap`, aborting as soon as the combined length exceeds `cap`.
Reads `(u, v, wv, γ, δ)` from `recBuf[1, 2, 3, 6, 7]` and writes `[lenU, yu, lenV, yv, lenW, yw]`
to `metaOut[0..5]`. Returns `1` iff `|Pu| + |Pv| + |Pw| ≤ cap`. -/
wram_def primeTraversePaths (fTravOne : ℕ)
    (cH, m, cap, recBuf, α', β', bufU, bufV, bufW, metaOut) {
  u := mem[recBuf + 1]
  γ := mem[recBuf + 6]
  lenU := fTravOne(cH, m, u, α', γ, cap, bufU, metaOut + 1)
  if cap < lenU {
    return 0
  }
  mem[metaOut] := lenU
  rem1 := cap - lenU
  v := mem[recBuf + 2]
  δ := mem[recBuf + 7]
  lenV := fTravOne(cH, m, v, β', δ, rem1, bufV, metaOut + 3)
  if rem1 < lenV {
    return 0
  }
  mem[metaOut + 2] := lenV
  rem2 := rem1 - lenV
  wv := mem[recBuf + 3]
  lenW := fTravOne(cH, m, wv, β', δ, rem2, bufW, metaOut + 5)
  if rem2 < lenW {
    return 0
  }
  mem[metaOut + 4] := lenW
  return 1
}

/-- Specification of `primeTraversePaths` on a valid u-fan `fan` stored in `recBuf` with color
pair `(α', β') = primeColorPair α β fan.alpha fan.beta`. Always halts in `≤ 160 * cap + 1350`
oracle steps (for all outcomes), returning `1` iff `G.primeUFanCost cfg.κ χ α β fan ≤ cap`. -/
def primeTraversePathsSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × UFan ℕ ℕ ×
      ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, G, χ, fan, α, β, cap, bU, bV, bW, mL) args ds =>
    let ab := primeColorPair α β fan.alpha fan.beta
    ⨆ (cH : ℕ) (recBuf : ℕ) (bufU : ℕ) (bufV : ℕ) (bufW : ℕ) (metaOut : ℕ),
      ⌜args = [cH, cfg.m, cap, recBuf, ab.1, ab.2, bufU, bufV, bufW, metaOut] ∧
        α ∈ Finset.Icc 1 cfg.κ ∧ β ∈ Finset.Icc 1 cfg.κ ∧ α ≠ β ∧
        G.IsUFan cfg.κ χ fan ∧
        fan.center < cfg.n ∧ fan.leaf₁ < cfg.n ∧ fan.leaf₂ < cfg.n ∧
        cfg.m ≤ bU.length ∧ cfg.m ≤ bV.length ∧ cfg.m ≤ bW.length ∧
        mL.length = 6 ∧ 1 < 2 ^ w⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.list recBuf (compRecord (some (.fan fan))) *
      Assn.list bufU bU * Assn.list bufV bV * Assn.list bufW bW *
      Assn.list metaOut mL
  post := fun (cfg, G, χ, fan, α, β, cap, bU, bV, bW, _) args ds r ds' =>
    let ab := primeColorPair α β fan.alpha fan.beta
    let Pu := G.primeSlotPath cfg.κ χ α β fan ⟨0, by omega⟩
    let Pv := G.primeSlotPath cfg.κ χ α β fan ⟨1, by omega⟩
    let Pw := G.primeSlotPath cfg.κ χ α β fan ⟨2, by omega⟩
    let yu := G.primeSlotEnd cfg.κ χ α β fan ⟨0, by omega⟩
    let yv := G.primeSlotEnd cfg.κ χ α β fan ⟨1, by omega⟩
    let yw := G.primeSlotEnd cfg.κ χ α β fan ⟨2, by omega⟩
    ⨆ (cH : ℕ) (recBuf : ℕ) (bufU : ℕ) (bufV : ℕ) (bufW : ℕ) (metaOut : ℕ)
      (bU' : List ℕ) (bV' : List ℕ) (bW' : List ℕ) (mL' : List ℕ),
      ⌜args = [cH, cfg.m, cap, recBuf, ab.1, ab.2, bufU, bufV, bufW, metaOut] ∧ ds' = ds ∧
        bU'.length = bU.length ∧ bV'.length = bV.length ∧ bW'.length = bW.length ∧ mL'.length = 6 ∧
        (r = 0 ∨ r = 1) ∧
        (r = 1 ↔ G.primeUFanCost cfg.κ χ α β fan ≤ cap) ∧
        (r = 1 →
          bU'.take Pu.length = Pu ∧ bV'.take Pv.length = Pv ∧ bW'.take Pw.length = Pw ∧
          mL' = [Pu.length, yu, Pv.length, yv, Pw.length, yw] ∧
          yu < cfg.n ∧ yv < cfg.n ∧ yw < cfg.n)⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.list recBuf (compRecord (some (.fan fan))) *
      Assn.list bufU bU' * Assn.list bufV bV' * Assn.list bufW bW' *
      Assn.list metaOut mL'

private theorem list_split_six (a : ℕ) (xs : List ℕ) (hlen : xs.length = 6) :
    Assn.list a xs =
      (a ↦ xs[0]'(by omega)) * (a + 1 ↦ xs[1]'(by omega)) * (a + 2 ↦ xs[2]'(by omega)) *
      (a + 3 ↦ xs[3]'(by omega)) * (a + 4 ↦ xs[4]'(by omega)) * (a + 5 ↦ xs[5]'(by omega)) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp [Assn.list, mul_assoc, Nat.add_assoc]

private theorem list_join_six (a x0 x1 x2 x3 x4 x5 : ℕ) :
    (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) *
      (a + 3 ↦ x3) * (a + 4 ↦ x4) * (a + 5 ↦ x5) =
    Assn.list a [x0, x1, x2, x3, x4, x5] := by
  simp [Assn.list, mul_assoc, Nat.add_assoc]

theorem primeTraversePaths_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fTravOne : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeTraversePaths fTravOne))
    (isPriv : ℕ → Bool)
    (hTravOne : OMeets (rdictOracle w dp isPriv) w p fTravOne
      ((primeTraverseOneSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, rem, _, _) := x
        160 * min (G.maxAltPath cfg.κ χ a b x0).length (rem + 1) + 235)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeTraversePathsSpec w).withCost fun x _ => 160 * x.2.2.2.2.2.2.1 + 1350) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, fan, α, β, cap, bU, bV, bW, mL⟩ with
    hα hβ hαβ hfan hu hv hwv hbU hbV hbW hmL hw1
  sep_words
  set ab := primeColorPair α β fan.alpha fan.beta
  have hα'_Icc : ab.1 ∈ Finset.Icc 1 cfg.κ := by
    rcases primeColorPair_cases α β fan.alpha fan.beta with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      [rw [show ab.1 = α from h1]; rw [show ab.1 = β from h1]] <;> assumption
  have hβ'_Icc : ab.2 ∈ Finset.Icc 1 cfg.κ := by
    rcases primeColorPair_cases α β fan.alpha fan.beta with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      [rw [show ab.2 = β from h2]; rw [show ab.2 = α from h2]] <;> assumption
  have hγ_miss : fan.alpha ∈ G.miss cfg.κ χ fan.center := hfan.2.2.2.2.2.2.2.2.2.2.1
  have hδ_v : fan.beta ∈ G.miss cfg.κ χ fan.leaf₁ := hfan.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_w : fan.beta ∈ G.miss cfg.κ χ fan.leaf₂ := hfan.2.2.2.2.2.2.2.2.2.2.2.2
  have hγ_Icc := (EdgeGraph.mem_miss.mp hγ_miss).1
  have hδ_Icc := (EdgeGraph.mem_miss.mp hδ_v).1
  have hα'1 := (Finset.mem_Icc.mp hα'_Icc).1
  have hα'2 := (Finset.mem_Icc.mp hα'_Icc).2
  have hβ'1 := (Finset.mem_Icc.mp hβ'_Icc).1
  have hβ'2 := (Finset.mem_Icc.mp hβ'_Icc).2
  -- Relate `primeSlotPath` / `primeSlotEnd` / `primeUFanCost` to `maxAltPath`.
  have hPu_eq : G.primeSlotPath cfg.κ χ α β fan ⟨0, by omega⟩ =
      G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center := rfl
  have hPv_eq : G.primeSlotPath cfg.κ χ α β fan ⟨1, by omega⟩ =
      G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁ := rfl
  have hPw_eq : G.primeSlotPath cfg.κ χ α β fan ⟨2, by omega⟩ =
      G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂ := rfl
  have hyu_eq : G.primeSlotEnd cfg.κ χ α β fan ⟨0, by omega⟩ =
      G.maxAltPathEnd cfg.κ χ ab.1 fan.alpha fan.center := rfl
  have hyv_eq : G.primeSlotEnd cfg.κ χ α β fan ⟨1, by omega⟩ =
      G.maxAltPathEnd cfg.κ χ ab.2 fan.beta fan.leaf₁ := rfl
  have hyw_eq : G.primeSlotEnd cfg.κ χ α β fan ⟨2, by omega⟩ =
      G.maxAltPathEnd cfg.κ χ ab.2 fan.beta fan.leaf₂ := rfl
  have hcost_def : G.primeUFanCost cfg.κ χ α β fan =
      (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length +
      (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length +
      (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂).length := rfl
  have hrec1 : ∀ h, (compRecord (some (.fan fan)))[1]'h = fan.center := fun _ => rfl
  have hrec2 : ∀ h, (compRecord (some (.fan fan)))[2]'h = fan.leaf₁ := fun _ => rfl
  have hrec3 : ∀ h, (compRecord (some (.fan fan)))[3]'h = fan.leaf₂ := fun _ => rfl
  have hrec6 : ∀ h, (compRecord (some (.fan fan)))[6]'h = fan.alpha := fun _ => rfl
  have hrec7 : ∀ h, (compRecord (some (.fan fan)))[7]'h = fan.beta := fun _ => rfl
  sep_apply list_split_six metaOut mL hmL
  sep_step; simp only [hrec1] at hu_1 ⊢; subst hu_1
  sep_step; simp only [hrec6] at hγ ⊢; subst hγ
  sep_step from (cfg, G, χ, fan.center, ab.1, fan.alpha, cap, bU, mL[1]'(by omega))
  have hlenU_eq : lenU = min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1) := by assumption
  subst hlenU_eq
  have hblU : bufL'.length = bU.length := by assumption
  have hU_ok : min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1) ≤ cap →
      (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length =
        min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1) ∧
      bufL'.take (min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1)) =
        G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center ∧
      endV = G.maxAltPathEnd cfg.κ χ ab.1 fan.alpha fan.center := by assumption
  have hU_fail : cap < min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1) →
      cap < (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length := by assumption
  have hyu_lt : endV < cfg.n := by assumption
  sep_step
  · -- `cap < lenU`: abort with 0
    have hgt : cap < (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length := hU_fail hcond
    sep_apply list_join_six metaOut (mL[0]'(by omega)) endV (mL[2]'(by omega))
      (mL[3]'(by omega)) (mL[4]'(by omega)) (mL[5]'(by omega))
    sep_run
    · simp
    · intro h; omega
  · -- `lenU ≤ cap`
    obtain ⟨hPu_len, hPu_take, hyu_val⟩ := hU_ok (by omega)
    sep_step; sep_step; sep_step; subst hrem1
    sep_step
    have hv_eq : v = (compRecord (some (.fan fan)))[2]'(by simp [compRecord]) := by assumption
    simp only [hrec2] at hv_eq; subst hv_eq
    sep_step
    have hδ_eq : δ = (compRecord (some (.fan fan)))[7]'(by simp [compRecord]) := by assumption
    simp only [hrec7] at hδ_eq; subst hδ_eq
    sep_step from (cfg, G, χ, fan.leaf₁, ab.2, fan.beta, cap - min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1), bV, mL[3]'(by omega))
    have hlenV_eq : lenV = min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length
        (cap - min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1) + 1) := by assumption
    subst hlenV_eq
    set lenU := min (G.maxAltPath cfg.κ χ ab.1 fan.alpha fan.center).length (cap + 1)
    have hblV : bufL'_1.length = bV.length := by assumption
    have hV_ok : min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length (cap - lenU + 1) ≤ cap - lenU →
        (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length =
          min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length (cap - lenU + 1) ∧
        bufL'_1.take (min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length (cap - lenU + 1)) =
          G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁ ∧
        endV_1 = G.maxAltPathEnd cfg.κ χ ab.2 fan.beta fan.leaf₁ := by assumption
    have hV_fail : cap - lenU < min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length (cap - lenU + 1) →
        cap - lenU < (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length := by assumption
    have hyv_lt : endV_1 < cfg.n := by assumption
    sep_step
    · -- `cap - lenU < lenV`: abort with 0
      have hgt : cap - lenU < (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length := hV_fail hcond_1
      sep_apply list_join_six metaOut lenU endV (mL[2]'(by omega))
        endV_1 (mL[4]'(by omega)) (mL[5]'(by omega))
      sep_run
      · simp
      · intro h; omega
    · -- `lenV ≤ cap - lenU`
      obtain ⟨hPv_len, hPv_take, hyv_val⟩ := hV_ok (by omega)
      sep_step; sep_step; sep_step; subst hrem2
      set lenV := min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₁).length (cap - lenU + 1)
      sep_step
      have hwv_eq : wv = (compRecord (some (.fan fan)))[3]'(by simp [compRecord]) := by assumption
      simp only [hrec3] at hwv_eq; subst hwv_eq
      sep_step from (cfg, G, χ, fan.leaf₂, ab.2, fan.beta, cap - lenU - lenV, bW, mL[5]'(by omega))
      have hlenW_eq : lenW = min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂).length (cap - lenU - lenV + 1) := by assumption
      subst hlenW_eq
      set lenW := min (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂).length (cap - lenU - lenV + 1)
      have hblW : bufL'_2.length = bW.length := by assumption
      have hW_ok : lenW ≤ cap - lenU - lenV →
          (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂).length = lenW ∧
          bufL'_2.take lenW = G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂ ∧
          endV_2 = G.maxAltPathEnd cfg.κ χ ab.2 fan.beta fan.leaf₂ := by assumption
      have hW_fail : cap - lenU - lenV < lenW →
          cap - lenU - lenV < (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂).length := by assumption
      have hyw_lt : endV_2 < cfg.n := by assumption
      sep_step
      · -- `cap - lenU - lenV < lenW`: abort with 0
        have hgt : cap - lenU - lenV < (G.maxAltPath cfg.κ χ ab.2 fan.beta fan.leaf₂).length :=
          hW_fail hcond_2
        sep_apply list_join_six metaOut lenU endV lenV endV_1 (mL[4]'(by omega)) endV_2
        sep_run
        · simp
        · intro h; omega
      · -- `lenW ≤ cap - lenU - lenV`: success, return 1!
        obtain ⟨hPw_len, hPw_take, hyw_val⟩ := hW_ok (by omega)
        sep_step; sep_step
        sep_apply list_join_six metaOut lenU endV lenV endV_1 lenW endV_2
        sep_run
        intro _
        rw [hPu_eq, hPv_eq, hPw_eq, hyu_eq, hyv_eq, hyw_eq, hPu_len, hPv_len, hPw_len,
          ← hyu_val, ← hyv_val, ← hyw_val]
        exact ⟨hPu_take, hPv_take, hPw_take, rfl, hyu_lt, hyv_lt, hyw_lt⟩

/-! ### `primeFlipOne` and `primeFlipPaths`: flip `Pu`, `Pv`, and (if `yv ≠ w`) `Pw` -/

/-- Flip a pre-traversed maximal `{a, b}`-alternating path in `(ColoringDS, UCompDS)`, skipping
the call when `len == 0` so `a = b` is handled without violating `altPathFlipBufUSpec`. -/
wram_def primeFlipOne (fFlipBufU : ℕ) (cH, uH, buf, len, a, b) {
  if 0 < len {
    r := fFlipBufU(cH, uH, buf, len, a, b)
  }
  return 0
}

def primeFlipOneSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, buf, P.length, a, b] ∧
        1 ≤ a ∧ a ≤ cCfg.κ ∧ 1 ≤ b ∧ b ≤ cCfg.κ ∧
        G.IsMaxAltPath cCfg.κ χ a b P ∧
        P.length ≤ bufL.length ∧ bufL.take P.length = P⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list buf bufL
  post := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, buf, P.length, a, b] ∧ v = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (flipPath χ a b P) ds' *
      uCompDS w uH cCfg uCfg G (flipPath χ a b P) U idMap ds' * Assn.list buf bufL

theorem primeFlipOne_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fFlipBufU : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeFlipOne fFlipBufU))
    (isPriv : ℕ → Bool)
    (hFlip : OMeets (rdictOracle w dp isPriv) w p fFlipBufU
      ((altPathFlipBufUSpec w).withCost fun x _ => 5200 * x.2.2.2.2.2.2.2.1.length + 180)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeFlipOneSpec w).withCost fun x _ => 5200 * x.2.2.2.2.2.2.2.1.length + 210) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b⟩ with ha1 ha2 hb1 hb2 hP hlen htake
  sep_words
  sep_step
  · obtain ⟨x0, y, hPfrom⟩ := hP
    have hne : P ≠ [] := List.ne_nil_of_length_pos hcond
    have hab : a ≠ b := hPfrom.ne_colors_of_ne_nil hne
    have hPmax : G.IsMaxAltPath cCfg.κ χ a b P := ⟨x0, y, hPfrom⟩
    sep_step from (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b)
    sep_run
  · have hnil : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, flipPath_nil]
    sep_run

/-- Flip `Pu`, `Pv`, and (if `yv ≠ w`) `Pw` in `(ColoringDS, UCompDS)` via `primeFlipOne`. -/
wram_def primeFlipPaths (fFlipOne : ℕ)
    (cH, uH, recBuf, α', β', bufU, bufV, bufW, metaOut) {
  γ := mem[recBuf + 6]
  lenU := mem[metaOut]
  r := fFlipOne(cH, uH, bufU, lenU, α', γ)
  δ := mem[recBuf + 7]
  lenV := mem[metaOut + 2]
  r := fFlipOne(cH, uH, bufV, lenV, β', δ)
  wv := mem[recBuf + 3]
  yv := mem[metaOut + 3]
  if yv == wv {
    return 0
  }
  lenW := mem[metaOut + 4]
  r := fFlipOne(cH, uH, bufW, lenW, β', δ)
  return 0
}

/-- Specification of `primeFlipPaths`: transforms `χ` into the exact post-flip coloring `χ'` of
`primeUFansStepK`, updating both `coloringDS` and `uCompDS` while preserving non-`φ'` dictionary
entries, in `O(|Pu| + |Pv| + |Pw| + 1)` oracle time. -/
def primeFlipPathsSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × UFan ℕ ℕ ×
      ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, fan, α, β, bU, bV, bW) args ds =>
    let ab := primeColorPair α β fan.alpha fan.beta
    let Pu := G.primeSlotPath cCfg.κ χ α β fan ⟨0, by omega⟩
    let Pv := G.primeSlotPath cCfg.κ χ α β fan ⟨1, by omega⟩
    let Pw := G.primeSlotPath cCfg.κ χ α β fan ⟨2, by omega⟩
    let yu := G.primeSlotEnd cCfg.κ χ α β fan ⟨0, by omega⟩
    let yv := G.primeSlotEnd cCfg.κ χ α β fan ⟨1, by omega⟩
    let yw := G.primeSlotEnd cCfg.κ χ α β fan ⟨2, by omega⟩
    ⨆ (cH : ℕ) (uH : ℕ) (recBuf : ℕ) (bufU : ℕ) (bufV : ℕ) (bufW : ℕ) (metaOut : ℕ),
      ⌜args = [cH, uH, recBuf, ab.1, ab.2, bufU, bufV, bufW, metaOut] ∧
        α ∈ Finset.Icc 1 cCfg.κ ∧ β ∈ Finset.Icc 1 cCfg.κ ∧ α ≠ β ∧
        G.IsUFan cCfg.κ χ fan ∧
        Pu.length ≤ bU.length ∧ bU.take Pu.length = Pu ∧
        Pv.length ≤ bV.length ∧ bV.take Pv.length = Pv ∧
        Pw.length ≤ bW.length ∧ bW.take Pw.length = Pw⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list recBuf (compRecord (some (.fan fan))) *
      Assn.list bufU bU * Assn.list bufV bV * Assn.list bufW bW *
      Assn.list metaOut [Pu.length, yu, Pv.length, yv, Pw.length, yw]
  post := fun (cCfg, uCfg, G, χ, U, idMap, fan, α, β, bU, bV, bW) args ds r ds' =>
    let ab := primeColorPair α β fan.alpha fan.beta
    let Pu := G.primeSlotPath cCfg.κ χ α β fan ⟨0, by omega⟩
    let Pv := G.primeSlotPath cCfg.κ χ α β fan ⟨1, by omega⟩
    let Pw := G.primeSlotPath cCfg.κ χ α β fan ⟨2, by omega⟩
    let yu := G.primeSlotEnd cCfg.κ χ α β fan ⟨0, by omega⟩
    let yv := G.primeSlotEnd cCfg.κ χ α β fan ⟨1, by omega⟩
    let yw := G.primeSlotEnd cCfg.κ χ α β fan ⟨2, by omega⟩
    let χ₁ := flipPath χ ab.1 fan.alpha Pu
    let χ₂ := flipPath χ₁ ab.2 fan.beta Pv
    let χ' := if yv = fan.leaf₂ then χ₂ else flipPath χ₂ ab.2 fan.beta Pw
    ⨆ (cH : ℕ) (uH : ℕ) (recBuf : ℕ) (bufU : ℕ) (bufV : ℕ) (bufW : ℕ) (metaOut : ℕ),
      ⌜args = [cH, uH, recBuf, ab.1, ab.2, bufU, bufV, bufW, metaOut] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' * uCompDS w uH cCfg uCfg G χ' U idMap ds' *
      Assn.list recBuf (compRecord (some (.fan fan))) *
      Assn.list bufU bU * Assn.list bufV bV * Assn.list bufW bW *
      Assn.list metaOut [Pu.length, yu, Pv.length, yv, Pw.length, yw]

theorem primeFlipPaths_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fFlipOne : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeFlipPaths fFlipOne))
    (isPriv : ℕ → Bool)
    (hFlipOne : OMeets (rdictOracle w dp isPriv) w p fFlipOne
      ((primeFlipOneSpec w).withCost fun x _ => 5200 * x.2.2.2.2.2.2.2.1.length + 210)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeFlipPathsSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, fan, α, β, _, _, _) := x
        5200 * G.primeUFanCost cCfg.κ χ α β fan + 750) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, fan, α, β, bU, bV, bW⟩ with
    hα hβ hαβ hfan hlenU htakeU hlenV htakeV hlenW htakeW
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  set ab := primeColorPair α β fan.alpha fan.beta
  set α' := ab.1
  set β' := ab.2
  set Pu := G.primeSlotPath cCfg.κ χ α β fan ⟨0, by omega⟩
  set Pv := G.primeSlotPath cCfg.κ χ α β fan ⟨1, by omega⟩
  set Pw := G.primeSlotPath cCfg.κ χ α β fan ⟨2, by omega⟩
  set yu := G.primeSlotEnd cCfg.κ χ α β fan ⟨0, by omega⟩
  set yv := G.primeSlotEnd cCfg.κ χ α β fan ⟨1, by omega⟩
  set yw := G.primeSlotEnd cCfg.κ χ α β fan ⟨2, by omega⟩
  set χ₁ := flipPath χ α' fan.alpha Pu
  set χ₂ := flipPath χ₁ β' fan.beta Pv
  set χ' := if yv = fan.leaf₂ then χ₂ else flipPath χ₂ β' fan.beta Pw
  have hdisj_cols := primeColorPair_disjoint hαβ hfan.2.2.2.1
  have hα'β' : α' ≠ β' := hdisj_cols.2.2.1
  have hγβ' : fan.alpha ≠ β' := hdisj_cols.1
  have hδα' : fan.beta ≠ α' := hdisj_cols.2.1
  have hα'_Icc : α' ∈ Finset.Icc 1 cCfg.κ := by
    rcases primeColorPair_cases α β fan.alpha fan.beta with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      [rw [show α' = α from h1]; rw [show α' = β from h1]] <;> assumption
  have hβ'_Icc : β' ∈ Finset.Icc 1 cCfg.κ := by
    rcases primeColorPair_cases α β fan.alpha fan.beta with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      [rw [show β' = β from h2]; rw [show β' = α from h2]] <;> assumption
  have hγ_Icc : fan.alpha ∈ Finset.Icc 1 cCfg.κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hfan.2.2.2.2.2.2.2.2.2.2.1).1
  have hδ_Icc : fan.beta ∈ Finset.Icc 1 cCfg.κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hfan.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hα'1 := (Finset.mem_Icc.mp hα'_Icc).1; have hα'2 := (Finset.mem_Icc.mp hα'_Icc).2
  have hβ'1 := (Finset.mem_Icc.mp hβ'_Icc).1; have hβ'2 := (Finset.mem_Icc.mp hβ'_Icc).2
  have hγ1 := (Finset.mem_Icc.mp hγ_Icc).1; have hγ2 := (Finset.mem_Icc.mp hγ_Icc).2
  have hδ1 := (Finset.mem_Icc.mp hδ_Icc).1; have hδ2 := (Finset.mem_Icc.mp hδ_Icc).2
  have hPu : G.IsMaxAltPathFrom cCfg.κ χ α' fan.alpha fan.center yu Pu :=
    G.maxAltPath_spec hproper hα'_Icc hγ_Icc (Or.inr hfan.2.2.2.2.2.2.2.2.2.2.1)
  have hPv : G.IsMaxAltPathFrom cCfg.κ χ β' fan.beta fan.leaf₁ yv Pv :=
    G.maxAltPath_spec hproper hβ'_Icc hδ_Icc (Or.inr hfan.2.2.2.2.2.2.2.2.2.2.2.1)
  have hPw : G.IsMaxAltPathFrom cCfg.κ χ β' fan.beta fan.leaf₂ yw Pw :=
    G.maxAltPath_spec hproper hβ'_Icc hδ_Icc (Or.inr hfan.2.2.2.2.2.2.2.2.2.2.2.2)
  have hχ₁_prop : G.IsPartialColoring cCfg.κ χ₁ := hPu.flipPath_isPartialColoring hproper hα'_Icc hγ_Icc
  have hPv₁ : G.IsMaxAltPathFrom cCfg.κ χ₁ β' fan.beta fan.leaf₁ yv Pv :=
    hPv.flipPath_of_disjoint_colors hα'β'.symm hγβ'.symm hδα' hfan.2.2.2.1.symm Pu
  have hPw₁ : G.IsMaxAltPathFrom cCfg.κ χ₁ β' fan.beta fan.leaf₂ yw Pw :=
    hPw.flipPath_of_disjoint_colors hα'β'.symm hγβ'.symm hδα' hfan.2.2.2.1.symm Pu
  have hPw₂ : yv ≠ fan.leaf₂ → G.IsMaxAltPathFrom cCfg.κ χ₂ β' fan.beta fan.leaf₂ yw Pw :=
    fun hne => hPv₁.flipPath_of_disjoint_path hχ₁_prop hPw₁ hfan.2.2.1.symm hne.symm
  have hcost_def : G.primeUFanCost cCfg.κ χ α β fan = Pu.length + Pv.length + Pw.length := rfl
  have hPu_max : G.IsMaxAltPath cCfg.κ χ α' fan.alpha Pu := ⟨fan.center, yu, hPu⟩
  have hPv_max : G.IsMaxAltPath cCfg.κ χ₁ β' fan.beta Pv := ⟨fan.leaf₁, yv, hPv₁⟩
  have hrec6 : ∀ h, (compRecord (some (.fan fan)))[6]'h = fan.alpha := fun _ => rfl
  have hrec7 : ∀ h, (compRecord (some (.fan fan)))[7]'h = fan.beta := fun _ => rfl
  have hrec3 : ∀ h, (compRecord (some (.fan fan)))[3]'h = fan.leaf₂ := fun _ => rfl
  sep_step; simp only [hrec6] at hγ ⊢; subst hγ
  sep_step; dsimp at hlenU_1; subst hlenU_1
  sep_step from (cCfg, uCfg, G, χ, U, idMap, bU, Pu, α', fan.alpha)
  have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
  sep_step; simp only [hrec7] at hδ ⊢; subst hδ
  sep_step; dsimp at hlenV_1; subst hlenV_1
  sep_step from (cCfg, uCfg, G, χ₁, U, idMap, bV, Pv, β', fan.beta)
  have hpres2 : DictPreservesNonPhi ds_1 ds_2 := by assumption
  sep_step; simp only [hrec3] at hwv ⊢; subst hwv
  sep_step; dsimp at hyv_1; subst hyv_1
  sep_step
  · have hpres_all : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
    have hχ'_eq : χ' = χ₂ := by dsimp only [χ']; exact ite_eq_left_iff.mpr fun h => absurd hcond h
    rw [hχ'_eq]; sep_run
  · sep_step; sep_step; dsimp at hlenW_1; subst hlenW_1
    have hPw_max : G.IsMaxAltPath cCfg.κ χ₂ β' fan.beta Pw := ⟨fan.leaf₂, yw, hPw₂ hcond⟩
    sep_step from (cCfg, uCfg, G, χ₂, U, idMap, bW, Pw, β', fan.beta)
    have hpres3 : DictPreservesNonPhi ds_2 ds_3 := by assumption
    have hpres_all : DictPreservesNonPhi ds ds_3 := (hpres1.trans hpres2).trans hpres3
    have hχ'_eq : χ' = flipPath χ₂ β' fan.beta Pw := by
      dsimp only [χ']; exact ite_eq_right_iff.mpr fun h => absurd h hcond
    rw [hχ'_eq]; sep_run

end Vizing.Sec8Prog
