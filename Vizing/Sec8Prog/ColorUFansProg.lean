module

public import Vizing.Sec8Prog.PrimeUFansProg
public import Vizing.Sec8Prog.ActivateProg
public import Vizing.Sec8Prog.Scratch
public import Vizing.DS9.ColoringOps
public import Vizing.Prob.Uniform

/-!
# Algorithm 6 (`Color-U-Fans`, Section 8) and Lemma 10.1 (`logn.tex:29-55`) as WordRAM programs

Implements and verifies Algorithm 6 (`Color-U-Fans(U)`, `color-ufans.tex:1-34`, Appendix A
Lemma A.8) on top of `ColoringDS` / `UCompDS` (`Vizing/DS9/`), `Prime-U-Fans` (`PrimeUFansProg`),
`Activate-U-Fans` (`ActivateProg`), and the contiguous `5 * m + 26`-word scratch layout (`Scratch`),
and proves the exponential-tail bound of **Lemma 10.1** (`logn.tex:29-55`) on the actual WordRAM
program:

* `colorUFansProg`: initializes `sec8Scratch` in `O(1)`, computes `lam0 := uFanCount(uH)` and
  `mask := nextPow2Mask(lam0)` once, runs `Δ / 2` rounds guarded by `lam0 ≤ 2 * |U|` (calling
  `colLeast(cH, 2, colBuf)`, `primeUFansProg`, and `activateUFansProg`), and clears all scratch
  back to `Assn.free scratch (5 * m + 26) * Assn.free inPhi n` in `O(m)` without scanning `inPhi`.
* `colorUFansProg_omeetsBinom`: global binomial-domination specification (`OMeetsBinom`) with
  `pEff = (1 / 4) / 8 = 1 / 32`, `m₀ = |U₀|`, `C_raw = 5360 * capMax + 7 * cDel + 4760`, and
  deterministic budget `d₀ = O(m)`. (Whereas `logn.tex:49` assumes exact `O(1)` uniform sampling
  from `[|U|]` and gets per-attempt success probability `1 / 4`, WordRAM rejection sampling with
  the fixed start-of-call mask `nextPow2Mask |U₀|` incurs the sharp acceptance factor `≥ 1 / 8`,
  giving `pEff = (1 / 4) / 8 = 1 / 32` while preserving the `O(m)` time bound and the
  `exp(-δ · |U₀| / 100)` tail.)
* `colorUFansProg_lemma_10_1_tail`: **Lemma 10.1** (`OMeetsTail`) under `rdictOracle w dp isPriv`
  for every `isPriv : ℕ → Bool`: for every `δ > 0`,
  `Pr[cost ≥ (1 + δ) · (colorUFansTimeConst cDel * m)] ≤ exp(-δ · |U₀| / 100)`,
  extending `χ₀` to `C ⊆ G.uncolored χ₀` with `|U₀| ≤ 864 * |C|` while preserving
  `IsSeparableUFans`, preserving dictionary keys with `k.1 % 4 ≥ 2` (`DictPreservesTagGe2`),
  and restoring all scratch to `Assn.free`.

Departure from the paper: This file inherits the Algorithm 6 (`2 * curLam < lam0` guard for
`λ < 48Δ`), Algorithm 7, and Algorithm 8 repairs documented in `PrimeStep.lean`,
`ActivateDefs.lean`, and `SeqInterface.lean`, giving `|U₀| ≤ 864 * |C|` (making explicit the
constant in `Θ(|U₀|)`). See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8", "`Prime-U-Fans`",
and "`Activate-U-Fans`, Lemmas 8.9 and 8.10".
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### Pure arithmetic helpers for Algorithm 6 and Lemma 10.1 -/

/-- Any separable set of u-fans `U` in a graph with `m` edges satisfies `2 * U.card ≤ m`. -/
theorem two_mul_card_le_edges_of_separableUFans {G : EdgeGraph ℕ ℕ} {κ m : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan ℕ ℕ)}
    (hU : G.IsSeparableUFans κ χ U) (hE : G.edges = Finset.range m) :
    2 * U.card ≤ m := by
  have hsub : U.biUnion UFan.edges ⊆ G.edges := by
    intro e he
    obtain ⟨f, hfU, hef⟩ := Finset.mem_biUnion.mp he
    have hf := hU.isUFan hfU
    simp only [UFan.edges, Finset.mem_insert, Finset.mem_singleton] at hef
    rcases hef with rfl | rfl
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.1
  have hdisj : Set.PairwiseDisjoint (U : Set (UFan ℕ ℕ)) UFan.edges := fun f₁ hf₁ f₂ hf₂ hne =>
    hU.disjoint_edges hf₁ hf₂ hne
  have hcard : (U.biUnion UFan.edges).card = ∑ f ∈ U, f.edges.card :=
    Finset.card_biUnion hdisj
  have htwo : ∀ f ∈ U, f.edges.card = 2 := by
    intro f hfU
    have hf := hU.isUFan hfU
    have hene : f.edge₁ ≠ f.edge₂ := by
      intro heq
      have h1 := hf.2.2.2.2.2.1
      have h2 := hf.2.2.2.2.2.2.2.2.1
      rw [heq] at h1
      rw [h1] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨_, hvw⟩ | ⟨huv, _⟩
      · exact hf.2.2.1 hvw
      · exact hf.2.1 huv
    simp [UFan.edges, Finset.card_pair hene]
  have hsum : ∑ f ∈ U, f.edges.card = 2 * U.card := by
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle := Finset.card_le_card hsub
  rw [hcard, hsum, hE, Finset.card_range] at hle
  exact hle

/-- Cap monotonicity: when `1 ≤ lam0 ≤ 2 * curLam`, `128 * m / curLam ≤ 256 * m / lam0`. -/
private theorem primeCostCap_le_double {G : EdgeGraph ℕ ℕ} {m lam0 curLam : ℕ}
    (hE : G.edges = Finset.range m) (hlam0 : 1 ≤ lam0) (hhalf : lam0 ≤ 2 * curLam) :
    G.primeCostCap curLam ≤ 256 * m / lam0 := by
  simp only [primeCostCap, hE, Finset.card_range]
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have hcur_pos : 0 < curLam := by omega
  have h1 : (128 * m / curLam) * lam0 ≤ (128 * m / curLam) * (2 * curLam) :=
    Nat.mul_le_mul_left _ hhalf
  have h2 : (128 * m / curLam) * (2 * curLam) = 2 * ((128 * m / curLam) * curLam) := by ring
  have h3 : (128 * m / curLam) * curLam ≤ 128 * m := Nat.div_mul_le_self _ _
  omega

/-- Active-round budget and invariant arithmetic for Algorithm 6 (matching `SeqInterface.lean`). -/
private theorem colorUFans_round_arith {Δ lam0 i curLam sSmall sLarge m_rem cCard : ℕ}
    (hΔ : 2 ≤ Δ) (hlam : 1 ≤ lam0) (hi : i < Δ / 2)
    (hhalf : lam0 ≤ 2 * curLam) (hcur_le : curLam ≤ lam0)
    (hsm : sSmall + curLam ≤ lam0) (hlg : 24 * Δ * sLarge ≤ i * lam0)
    (hsum : sSmall + sLarge + m_rem = lam0)
    (hU5 : lam0 - 5 * (sSmall + sLarge) ≤ curLam)
    (hlow : i * lam0 ≤ 96 * Δ * (sSmall + sLarge))
    (hcol : sSmall + sLarge ≤ 3 * cCard) :
    let t := primeTarget Δ curLam
    1 ≤ t ∧ t ≤ m_rem ∧
    ∀ uAfter cDelta,
      curLam - 5 * t ≤ uAfter → uAfter + cDelta ≤ curLam → t ≤ 3 * cDelta →
      ∃ sSmall' sLarge',
        sSmall' + sLarge' = sSmall + sLarge + t ∧
        sSmall' + uAfter ≤ lam0 ∧
        24 * Δ * sLarge' ≤ (i + 1) * lam0 ∧
        sSmall' + sLarge' ≤ 3 * (cCard + cDelta) ∧
        lam0 - 5 * (sSmall' + sLarge') ≤ uAfter ∧
        (i + 1) * lam0 ≤ 96 * Δ * (sSmall' + sLarge') := by
  intro t
  have hΔpos : 0 < Δ := by omega
  have hcur_pos : 1 ≤ curLam := by omega
  have ht_pos : 1 ≤ t := primeTarget_pos (by omega) hcur_pos
  have h2sm : 2 * sSmall ≤ lam0 := by omega
  by_cases hsmall : curLam ≤ 48 * Δ
  · have ht1 : t = 1 := primeTarget_eq_one_of_le (by omega) hcur_pos hsmall
    have h48lg : 48 * sLarge < lam0 := by
      have h2i : 2 * i < Δ := by omega
      have h1 : 48 * Δ * sLarge ≤ 2 * i * lam0 := by
        have hL : 48 * Δ * sLarge = 2 * (24 * Δ * sLarge) := by ring
        have hR : 2 * i * lam0 = 2 * (i * lam0) := by ring
        omega
      have h2 : 2 * i * lam0 < Δ * lam0 := Nat.mul_lt_mul_of_pos_right h2i (by omega)
      have h3 : Δ * (48 * sLarge) < Δ * lam0 := by
        have : Δ * (48 * sLarge) = 48 * Δ * sLarge := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h3
    refine ⟨ht_pos, by omega, fun uAfter cDelta huLo huHi hcLo => ?_⟩
    have hc1 : 1 ≤ cDelta := by omega
    refine ⟨sSmall + 1, sLarge, by omega, by omega, ?_, by omega, by omega, ?_⟩
    · have : (i + 1) * lam0 = i * lam0 + lam0 := by ring
      omega
    · have hL : (i + 1) * lam0 = i * lam0 + lam0 := by ring
      have hR : 96 * Δ * (sSmall + 1 + sLarge) = 96 * Δ * (sSmall + sLarge) + 96 * Δ := by ring
      omega
  · have h24t : 24 * Δ * t ≤ lam0 :=
      le_trans (mul_primeTarget_le (by omega) (by omega)) hcur_le
    have h48t : curLam ≤ 48 * Δ * t := le_mul_primeTarget (by omega)
    have h48lg : 48 * (sLarge + t) ≤ lam0 := by
      have h1 : 24 * Δ * (sLarge + t) ≤ (i + 1) * lam0 := by
        have hL : 24 * Δ * (sLarge + t) = 24 * Δ * sLarge + 24 * Δ * t := by ring
        have hR : (i + 1) * lam0 = i * lam0 + lam0 := by ring
        omega
      have h2i : 2 * (i + 1) ≤ Δ := by omega
      have h2 : 48 * Δ * (sLarge + t) ≤ Δ * lam0 := by
        have hL : 48 * Δ * (sLarge + t) = 2 * (24 * Δ * (sLarge + t)) := by ring
        have hmul : 2 * ((i + 1) * lam0) ≤ Δ * lam0 := by
          calc 2 * ((i + 1) * lam0) = (2 * (i + 1)) * lam0 := by ring
            _ ≤ Δ * lam0 := Nat.mul_le_mul_right lam0 h2i
        omega
      have h3 : Δ * (48 * (sLarge + t)) ≤ Δ * lam0 := by
        have : Δ * (48 * (sLarge + t)) = 48 * Δ * (sLarge + t) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h3 hΔpos
    refine ⟨ht_pos, by omega, fun uAfter cDelta huLo huHi hcLo => ?_⟩
    refine ⟨sSmall, sLarge + t, by omega, by omega, ?_, by omega, by omega, ?_⟩
    · have hL : 24 * Δ * (sLarge + t) = 24 * Δ * sLarge + 24 * Δ * t := by ring
      have hR : (i + 1) * lam0 = i * lam0 + lam0 := by ring
      omega
    · have hL : (i + 1) * lam0 = i * lam0 + lam0 := by ring
      have hR : 96 * Δ * (sSmall + (sLarge + t)) = 96 * Δ * (sSmall + sLarge) + 96 * Δ * t := by ring
      have h2t : 96 * Δ * t = 2 * (48 * Δ * t) := by ring
      omega

/-- Post-loop exit arithmetic: `lam0 ≤ 864 * C.card`. -/
private theorem colorUFans_exit_arith {Δ lam0 curLam sSmall sLarge cCard : ℕ}
    (hΔ : 2 ≤ Δ) (hU5 : lam0 - 5 * (sSmall + sLarge) ≤ curLam)
    (hcol : sSmall + sLarge ≤ 3 * cCard)
    (hlow : lam0 ≤ 2 * curLam → (Δ / 2) * lam0 ≤ 96 * Δ * (sSmall + sLarge)) :
    lam0 ≤ 864 * cCard := by
  by_cases hhalf : lam0 ≤ 2 * curLam
  · have h1 := hlow hhalf
    have hΔ3 : Δ ≤ 3 * (Δ / 2) := by omega
    have h2 : Δ * lam0 ≤ 3 * ((Δ / 2) * lam0) := by
      calc Δ * lam0 ≤ (3 * (Δ / 2)) * lam0 := Nat.mul_le_mul_right lam0 hΔ3
        _ = 3 * ((Δ / 2) * lam0) := by ring
    have h3 : 3 * (96 * Δ * (sSmall + sLarge)) ≤ Δ * (864 * cCard) := by
      have hL : 3 * (96 * Δ * (sSmall + sLarge)) = Δ * (288 * (sSmall + sLarge)) := by ring
      rw [hL]; exact Nat.mul_le_mul_left Δ (by omega)
    exact Nat.le_of_mul_le_mul_left (le_trans h2 (le_trans (Nat.mul_le_mul_left 3 h1) h3)) (by omega)
  · omega

/-- Helper: `Nat.clog 2 k ≤ k` for every `k : ℕ`. -/
private theorem clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k := by
  exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)

/-! ### `colorUFansProg`: Algorithm 6 (`Color-U-Fans`) -/

/-- **Algorithm 6 (`Color-U-Fans(U)`, `color-ufans.tex:1-34`, Appendix A Lemma A.8)** as a
WordRAM procedure. Operates on `coloringDS` + `uCompDS` with contiguous `5 * m + 26`-word
zeroed scratch `scratch` and reusable `n`-word zeroed array `inPhi`, returning both scratch
regions completely zeroed (`Assn.free`) without ever scanning `inPhi`.

Departure from the paper: Adds the guard `2 * curLam < lam0` at the top of the `Δ / 2` loop of
Algorithm 6 (which never fires for `λ₀ ≥ 96 * Δ` and keeps `|U| ≥ λ₀ / 2` when `λ₀ < 48 * Δ`), and
calls the repaired `Prime-U-Fans` and `Activate-U-Fans` subroutines (`primeStepProg`,
`activateUFansProg`). See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8", "`Prime-U-Fans`", and
"`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
wram_def colorUFansProg
    (fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate : ℕ)
    (cH, uH, scratch, inPhi, Δ) {
  m := mem[cH + 1]
  d := fScrInit(scratch, inPhi, m)
  lam0 := fFanCount(uH)
  mask := fPow2Mask(lam0)
  rounds := Δ / 2
  colBuf := scratch + 22
  for i in 0 .. rounds {
    curLam := fFanCount(uH)
    if 2 * curLam < lam0 {
      d := 0
    } else {
      d := fColLeast(cH, 2, colBuf)
      α := mem[colBuf]
      β := mem[colBuf + 1]
      d := fPrime(cH, uH, scratch, Δ, curLam, mask, α, β)
      d := fActivate(cH, uH, scratch)
    }
  }
  d := fScrClear(scratch, m)
  return 0
}

/-- Call data for `colorUFansProg`. -/
structure ColorUFansCallData where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UFan ℕ ℕ)
  idMap₀ : ℕ → Option (UComponent ℕ ℕ)
  Δ : ℕ

/-- Explicit deterministic budget helper for round `i` with remaining binomial budget `m_rem`. -/
def colorRoundBudget (cDel m Δ i m_rem : ℕ) : ℕ :=
  (Δ / 2 - i) * (2 * (2600 + cDel) * (2 * m / Δ) + 650) + 15 * (2600 + cDel) * m_rem

/-- Total deterministic budget of `colorUFansProg` on `m` edges with deletion cost `cDel`. -/
def colorUFansDetBudget (cDel m : ℕ) : ℕ :=
  (10 * (2600 + cDel) + 750) * m + 1000

/-- Uniform linear-time constant `K` in Lemma 10.1 (`T₀ = K · m`). -/
def colorUFansTimeConst (cDel : ℕ) : ℕ :=
  88000000 + 250 * cDel

/-- Precondition of `colorUFansProg` (standard `OSpec` form for Lemma 10.1 `OMeetsTail`). -/
def colorUFansPre (w : ℕ) (d : ColorUFansCallData) (args : List ℕ) (ds : DictState) : Assn :=
  ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (inPhi : ℕ),
    ⌜args = [cH, uH, scratch, inPhi, d.Δ] ∧
      2 ≤ d.Δ ∧ d.Δ ≤ d.cCfg.κ ∧ d.cCfg.κ ≤ 2 * d.Δ ∧ d.Δ ≤ 2 * d.cCfg.m ∧
      (∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) ∧
      1 ≤ d.U₀.card ∧
      d.G.IsPartialColoring d.cCfg.κ d.χ₀ ∧
      d.G.IsSeparableUFans d.cCfg.κ d.χ₀ d.U₀ ∧
      scratch + sec8ScratchWords d.cCfg.m ≤ 2 ^ w ∧
      128 * d.cCfg.m + 48 * d.Δ < 2 ^ w ∧ 15 < 2 ^ w⌝ *
    coloringDS w cH d.cCfg d.G d.χ₀ ds *
    uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
    Assn.free scratch (sec8ScratchWords d.cCfg.m) *
    Assn.free inPhi d.cCfg.n

/-- Postcondition of `colorUFansProg`: extends `χ₀` to `C ⊆ G.uncolored χ₀` with
`|U₀| ≤ 864 * |C|`, preserves `IsSeparableUFans` and dictionary keys with `k.1 % 4 ≥ 2`,
and restores both scratch regions to `Assn.free`. -/
def colorUFansPost (w : ℕ) (d : ColorUFansCallData) (args : List ℕ) (ds₀ : DictState)
    (v : ℕ) (ds' : DictState) : Assn :=
  ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (inPhi : ℕ)
    (χ' : ℕ → Option ℕ) (U' : Finset (UFan ℕ ℕ)) (C : Finset ℕ)
    (idMap' : ℕ → Option (UComponent ℕ ℕ)),
    ⌜args = [cH, uH, scratch, inPhi, d.Δ] ∧ v = 0 ∧
      d.G.ExtendsTo d.cCfg.κ d.χ₀ χ' C ∧
      C ⊆ d.G.uncolored d.χ₀ ∧
      d.U₀.card ≤ 864 * C.card ∧
      d.G.IsSeparableUFans d.cCfg.κ χ' U' ∧
      DictPreservesTagGe2 ds₀ ds'⌝ *
    coloringDS w cH d.cCfg d.G χ' ds' *
    uCompDS w uH d.cCfg d.uCfg d.G χ' (U'.image UComponent.fan) idMap' ds' *
    Assn.free scratch (sec8ScratchWords d.cCfg.m) *
    Assn.free inPhi d.cCfg.n

/-- Full `OSpec` for `colorUFansProg` (Lemma 10.1 target). -/
def colorUFansSpec (w : ℕ) : OSpec DictState ColorUFansCallData where
  pre := colorUFansPre w
  post := colorUFansPost w

/-! ### Heap & register helpers for `colorUFansProg` -/

private theorem mul_left_exists_c {P Q : Assn} {h : Heap} {c : ℤ}
    (H : (P * Q) h c) : ∃ h₁ c₁, P h₁ c₁ := by
  obtain ⟨h₁, _, c₁, _, _, _, _, hP, _⟩ := H; exact ⟨h₁, c₁, hP⟩

private theorem coloringDS_read_m_c {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} {h : Heap} {c : ℤ} {mem : ℕ → ℕ} {isPriv : ℕ → Bool}
    (H : coloringDS w cH cfg G χ ds h c) (hin : h.In mem) (hok : h.AddrOkO isPriv w) :
    cH + 1 < 2 ^ w ∧ isPriv (cH + 1) = false ∧ mem (cH + 1) = cfg.m ∧
    1 ≤ cfg.m ∧ G.edges = Finset.range cfg.m ∧ cH < 2 ^ w := by
  rw [coloringDS_eq] at H
  obtain ⟨uL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨vL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨degL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨activeL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨phiL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨actLen, H⟩ := (Assn.iSup_apply _ _ _).mp H
  have hsub : ∀ {P Q : Assn} {h0 : Heap} {c0 : ℤ},
      (P * Q) h0 c0 → h0.In mem → h0.AddrOkO isPriv w →
      ∃ h1 c1, P h1 c1 ∧ h1.In mem ∧ h1.AddrOkO isPriv w := by
    intro P Q h0 c0 hPQ hin0 hok0
    obtain ⟨h1, _, c1, _, hd, rfl, _, hP, _⟩ := hPQ
    exact ⟨h1, c1, hP, ((Heap.in_union hd).mp hin0).1, (Heap.addrOkO_union.mp hok0).1⟩
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨⟨hG, _, _⟩, Hhdr⟩ := Assn.pure_mul_apply.mp H
  simp only [ColoringCfg.header, Assn.list] at Hhdr
  obtain ⟨h0, htail, _, _, hd_0, rfl, _, ⟨rfl, _⟩, Htail⟩ := Hhdr
  have h0_ok : (Heap.single cH cfg.n).AddrOkO isPriv w := (Heap.addrOkO_union.mp hok).1
  have hcH_lt : cH < 2 ^ w := (h0_ok cH cfg.n (by simp [Heap.single])).1
  have hin_t : htail.In mem := ((Heap.in_union hd_0).mp hin0).2
  have hok_t : htail.AddrOkO isPriv w := (Heap.addrOkO_union.mp hok).2
  obtain ⟨h1, _, _, _, hd_1, rfl, _, ⟨rfl, _⟩, _⟩ := Htail
  have h1_in : (Heap.single (cH + 1) cfg.m).In mem := ((Heap.in_union hd_1).mp hin_t).1
  have h1_ok : (Heap.single (cH + 1) cfg.m).AddrOkO isPriv w := (Heap.addrOkO_union.mp hok_t).1
  have hok1 := h1_ok (cH + 1) cfg.m (by simp [Heap.single])
  have hin1 := h1_in (cH + 1) cfg.m (by simp [Heap.single])
  exact ⟨hok1.1, hok1.2, hin1, hG.m_pos, hG.edges_eq, hcH_lt⟩

/-- Split `sec8Scratch` into `Assn.list sCfg.colBuf cL` and the remaining scratch assertion. -/
private def sec8ScratchNoCol (w sH : ℕ) (sCfg : Sec8Cfg) (m n : ℕ)
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (Φ : Finset (UFan ℕ ℕ)) : Assn :=
  ⨆ (bU : List ℕ) (bV : List ℕ) (bW : List ℕ) (rL : List ℕ) (mL : List ℕ),
    ⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧ rL.length = 8 ∧ mL.length = 6⌝ *
    Assn.list sH sCfg.header *
    phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
    Assn.list sCfg.bufU bU *
    Assn.list sCfg.bufV bV *
    Assn.list sCfg.bufW bW *
    Assn.list sCfg.recBuf rL *
    Assn.list sCfg.metaOut mL

private theorem zeroCredit_sec8ScratchNoCol (w sH : ℕ) (sCfg : Sec8Cfg) (m n : ℕ)
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (Φ : Finset (UFan ℕ ℕ)) :
    Assn.ZeroCredit (sec8ScratchNoCol w sH sCfg m n idMap Φ) := by
  unfold sec8ScratchNoCol
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                  (zeroCredit_phiDS _ _ _ _ _ _ _))
                (Assn.zeroCredit_list _ _))
              (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

private theorem sec8Scratch_unpack_colBuf {w sH : ℕ} {sCfg : Sec8Cfg} {m n : ℕ}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {Φ : Finset (UFan ℕ ℕ)} {h : Heap} {c : ℤ}
    (H : sec8Scratch w sH sCfg m n idMap Φ h c) :
    ∃ (cL : List ℕ) (hNo hCol : Heap),
      cL.length = 2 ∧ hNo.Disjoint hCol ∧ h = hNo.union hCol ∧ c = 0 ∧
      sec8ScratchNoCol w sH sCfg m n idMap Φ hNo 0 ∧
      Assn.list sCfg.colBuf cL hCol 0 := by
  have hc0 : c = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h c H
  subst hc0
  rw [sec8Scratch_eq] at H
  obtain ⟨bU, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨bV, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨bW, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨rL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨mL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨cL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨hNo, hCol, cNo, cCol, hd, rfl, hcs, Hno, Hcol⟩ := H
  have hcCol : cCol = 0 := Assn.zeroCredit_list _ _ hCol cCol Hcol
  subst hcCol
  have hcNo : cNo = 0 := by omega
  subst hcNo
  -- Unpack `hcL : cL.length = 2` from the nested pure conjunct on the left
  have Hno' : (⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧ rL.length = 8 ∧ mL.length = 6 ∧
      cL.length = 2⌝ *
      (Assn.list sH sCfg.header *
        phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
        Assn.list sCfg.bufU bU *
        Assn.list sCfg.bufV bV *
        Assn.list sCfg.bufW bW *
        Assn.list sCfg.recBuf rL *
        Assn.list sCfg.metaOut mL)) hNo 0 := by
    simpa only [mul_assoc] using Hno
  obtain ⟨⟨hbU, hbV, hbW, hrL, hmL, hcL⟩, Hbody⟩ := Assn.pure_mul_apply.mp Hno'
  refine ⟨cL, hNo, hCol, hcL, hd, rfl, rfl, ?_, Hcol⟩
  unfold sec8ScratchNoCol
  refine (Assn.iSup_apply _ _ _).mpr ⟨bU, (Assn.iSup_apply _ _ _).mpr ⟨bV,
    (Assn.iSup_apply _ _ _).mpr ⟨bW, (Assn.iSup_apply _ _ _).mpr ⟨rL,
    (Assn.iSup_apply _ _ _).mpr ⟨mL, ?_⟩⟩⟩⟩⟩
  have H1 : (⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧ rL.length = 8 ∧ mL.length = 6⌝ *
      (Assn.list sH sCfg.header *
        phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
        Assn.list sCfg.bufU bU *
        Assn.list sCfg.bufV bV *
        Assn.list sCfg.bufW bW *
        Assn.list sCfg.recBuf rL *
        Assn.list sCfg.metaOut mL)) hNo 0 :=
    Assn.pure_mul_apply.mpr ⟨⟨hbU, hbV, hbW, hrL, hmL⟩, Hbody⟩
  simpa only [mul_assoc] using H1

private theorem sec8Scratch_repack_colBuf {w sH : ℕ} {sCfg : Sec8Cfg} {m n : ℕ}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {Φ : Finset (UFan ℕ ℕ)}
    {cL : List ℕ} {hNo hCol : Heap}
    (hcL : cL.length = 2) (hd : hNo.Disjoint hCol)
    (Hno : sec8ScratchNoCol w sH sCfg m n idMap Φ hNo 0)
    (Hcol : Assn.list sCfg.colBuf cL hCol 0) :
    sec8Scratch w sH sCfg m n idMap Φ (hNo.union hCol) 0 := by
  unfold sec8ScratchNoCol at Hno
  obtain ⟨bU, Hno⟩ := (Assn.iSup_apply _ _ _).mp Hno
  obtain ⟨bV, Hno⟩ := (Assn.iSup_apply _ _ _).mp Hno
  obtain ⟨bW, Hno⟩ := (Assn.iSup_apply _ _ _).mp Hno
  obtain ⟨rL, Hno⟩ := (Assn.iSup_apply _ _ _).mp Hno
  obtain ⟨mL, Hno⟩ := (Assn.iSup_apply _ _ _).mp Hno
  have Hno' : (⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧ rL.length = 8 ∧ mL.length = 6⌝ *
      (Assn.list sH sCfg.header *
        phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
        Assn.list sCfg.bufU bU *
        Assn.list sCfg.bufV bV *
        Assn.list sCfg.bufW bW *
        Assn.list sCfg.recBuf rL *
        Assn.list sCfg.metaOut mL)) hNo 0 := by
    simpa only [mul_assoc] using Hno
  obtain ⟨⟨hbU, hbV, hbW, hrL, hmL⟩, Hbody⟩ := Assn.pure_mul_apply.mp Hno'
  rw [sec8Scratch_eq]
  refine (Assn.iSup_apply _ _ _).mpr ⟨bU, (Assn.iSup_apply _ _ _).mpr ⟨bV,
    (Assn.iSup_apply _ _ _).mpr ⟨bW, (Assn.iSup_apply _ _ _).mpr ⟨rL,
    (Assn.iSup_apply _ _ _).mpr ⟨mL, (Assn.iSup_apply _ _ _).mpr ⟨cL, ?_⟩⟩⟩⟩⟩⟩
  refine ⟨hNo, hCol, 0, 0, hd, rfl, rfl, ?_, Hcol⟩
  have H1 : (⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧ rL.length = 8 ∧ mL.length = 6 ∧
      cL.length = 2⌝ *
      (Assn.list sH sCfg.header *
        phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
        Assn.list sCfg.bufU bU *
        Assn.list sCfg.bufV bV *
        Assn.list sCfg.bufW bW *
        Assn.list sCfg.recBuf rL *
        Assn.list sCfg.metaOut mL)) hNo 0 :=
    Assn.pure_mul_apply.mpr ⟨⟨hbU, hbV, hbW, hrL, hmL, hcL⟩, Hbody⟩
  simpa only [mul_assoc] using H1

/-! ### Loop invariant and decomposed sub-proofs for `colorUFansProg` -/

/-- Loop invariant at round `i ≤ Δ / 2` of `colorUFansProg`. -/
private def colorLoopInv (w : ℕ) (d : ColorUFansCallData) (cH uH scratch inPhi cDel : ℕ)
    (ds₀ : DictState) (i m_rem d_rem : ℕ) (ρ : Regs) (ds' : DictState) : Assn :=
  ⨆ (χ : ℕ → Option ℕ) (U : Finset (UFan ℕ ℕ)) (idMap : ℕ → Option (UComponent ℕ ℕ))
    (C : Finset ℕ) (sSmall : ℕ) (sLarge : ℕ),
    ⌜ρ 0 = cH ∧ ρ 1 = uH ∧ ρ 2 = scratch ∧ ρ 3 = inPhi ∧ ρ 4 = d.Δ ∧
      ρ 5 = d.cCfg.m ∧ ρ 7 = d.U₀.card ∧ ρ 8 = 2 ^ Nat.clog 2 d.U₀.card - 1 ∧
      ρ 9 = d.Δ / 2 ∧ ρ 10 = scratch + 22 ∧ ρ 11 = i ∧
      i ≤ d.Δ / 2 ∧
      U.card ≤ d.U₀.card ∧
      sSmall + U.card ≤ d.U₀.card ∧
      24 * d.Δ * sLarge ≤ i * d.U₀.card ∧
      sSmall + sLarge + m_rem = d.U₀.card ∧
      d.U₀.card - 5 * (sSmall + sLarge) ≤ U.card ∧
      (d.U₀.card ≤ 2 * U.card → i * d.U₀.card ≤ 96 * d.Δ * (sSmall + sLarge)) ∧
      sSmall + sLarge ≤ 3 * C.card ∧
      colorRoundBudget cDel d.cCfg.m d.Δ i m_rem ≤ d_rem ∧
      d.G.ExtendsTo d.cCfg.κ d.χ₀ χ C ∧
      C ⊆ d.G.uncolored d.χ₀ ∧
      d.G.IsSeparableUFans d.cCfg.κ χ U ∧
      DictPreservesTagGe2 ds₀ ds'⌝ *
    (coloringDS w cH d.cCfg d.G χ ds' *
      uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds' *
      sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅)

private theorem colorLoopInv_zeroCredit (w : ℕ) (d : ColorUFansCallData)
    (cH uH scratch inPhi cDel : ℕ) (ds₀ : DictState) (i m_rem d_rem : ℕ)
    (ρ : Regs) (ds' : DictState) :
    Assn.ZeroCredit (colorLoopInv w d cH uH scratch inPhi cDel ds₀ i m_rem d_rem ρ ds') := by
  unfold colorLoopInv
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
          (zeroCredit_sec8Scratch _ _ _ _ _ _ _))

/-- Statement AST helpers matching `wram_def colorUFansProg`. -/
private def colorPrefixStmt (fScrInit fFanCount fPow2Mask : ℕ) : Stmt :=
  .seq (.seq (.seq (.seq (.seq
    (.assign 5 (.load (.bin .add (.reg 0) (.const 1))))
    (.call 6 fScrInit [.reg 2, .reg 3, .reg 5]))
    (.call 7 fFanCount [.reg 1]))
    (.call 8 fPow2Mask [.reg 7]))
    (.assign 9 (.bin .div (.reg 4) (.const 2))))
    (.assign 10 (.bin .add (.reg 2) (.const 22)))

private def colorPickABStmt (fColLeast : ℕ) : Stmt :=
  .seq (.seq (.call 6 fColLeast [.reg 0, .const 2, .reg 10])
      (.assign 13 (.load (.reg 10))))
    (.assign 14 (.load (.bin .add (.reg 10) (.const 1))))

private def colorActiveStmt (fColLeast fPrime fActivate : ℕ) : Stmt :=
  .seq (.call 6 fColLeast [.reg 0, .const 2, .reg 10])
    (.seq (.assign 13 (.load (.reg 10)))
      (.seq (.assign 14 (.load (.bin .add (.reg 10) (.const 1))))
        (.seq (.call 6 fPrime [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14])
          (.call 6 fActivate [.reg 0, .reg 1, .reg 2]))))

private def colorRoundBodyStmt (fFanCount fColLeast fPrime fActivate : ℕ) : Stmt :=
  .seq (.call 12 fFanCount [.reg 1])
    (.cond (.bin .lt (.bin .mul (.const 2) (.reg 12)) (.reg 7))
      (.assign 6 (.const 0))
      (colorActiveStmt fColLeast fPrime fActivate))

private def colorTeardownStmt (fScrClear : ℕ) : Stmt :=
  .seq (.call 6 fScrClear [.reg 2, .reg 5]) (.ret (.const 0))

/-- Helper: deterministic `OTri` for `colorPrefixStmt`. -/
private theorem colorUFansPrefix_otri {w : ℕ} {dp : RDictProcs} {p : Program}
    {fScrInit fFanCount fPow2Mask cDel : ℕ}
    (isPriv : ℕ → Bool)
    (hScrInit : OMeets (rdictOracle w dp isPriv) w p fScrInit
      (((sec8ScratchInitSpec w).withCost fun _ _ => 160).toOSpec DictState))
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hPow2Mask : OMeets (rdictOracle w dp isPriv) w p fPow2Mask
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec DictState))
    {d : ColorUFansCallData} {cH uH scratch inPhi : ℕ} {ds : DictState}
    (_hΔ2 : 2 ≤ d.Δ) (hlam1 : 1 ≤ d.U₀.card)
    (hχ₀ : d.G.IsPartialColoring d.cCfg.κ d.χ₀)
    (hU₀ : d.G.IsSeparableUFans d.cCfg.κ d.χ₀ d.U₀)
    (hscr_end : scratch + sec8ScratchWords d.cCfg.m ≤ 2 ^ w)
    (h128 : 128 * d.cCfg.m + 48 * d.Δ < 2 ^ w) (hw15 : 15 < 2 ^ w)
    {d_init : ℕ} (hd_init : colorRoundBudget cDel d.cCfg.m d.Δ 0 d.U₀.card ≤ d_init) :
    let O := rdictOracle w dp isPriv
    OTri O w p
      (fun ρ ds' => $ ((13 * d.cCfg.m + 250 : ℕ) : ℤ) *
        (⌜ρ = argRegs [cH, uH, scratch, inPhi, d.Δ] ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G d.χ₀ ds *
            uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
            Assn.free scratch (sec8ScratchWords d.cCfg.m) *
            Assn.free inPhi d.cCfg.n)))
      (colorPrefixStmt fScrInit fFanCount fPow2Mask)
      (fun o ρ ds' => outcomePostO
        (fun ρ' ds'' => colorLoopInv w d cH uH scratch inPhi cDel ds 0 d.U₀.card d_init
          (Function.update ρ' 11 0) ds'')
        (fun _ _ _ => ⊥) o ρ ds') := by
  intro O st ds' ω h hf cr hpre hd hin hok hw
  obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, Hpre⟩ := hpre
  simp only [Heap.empty_union] at hd hin hok ⊢
  obtain ⟨⟨hρ, hds'⟩, Hmem⟩ := Assn.pure_mul_apply.mp Hpre
  subst ds'
  obtain ⟨h123, h4, c123, c4, hd123_4, rfl, rfl, H123, H4⟩ := Hmem
  obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, H12, H3⟩ := H123
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2⟩ := H12
  have hc1 : c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h1 c1 H1
  have hc2 : c2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h2 c2 H2
  have hc3 : c3 = 0 := Assn.zeroCredit_free _ _ h3 c3 H3
  have hc4 : c4 = 0 := Assn.zeroCredit_free _ _ h4 c4 H4
  subst hc1; subst hc2; subst hc3; subst hc4
  have hin1 : h1.In st.mem :=
    ((Heap.in_union hd12).mp ((Heap.in_union hd12_3).mp ((Heap.in_union hd123_4).mp hin.of_union_left).1).1).1
  have hok1 : h1.AddrOkO O.isPriv w :=
    (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok).1).1).1
  obtain ⟨hcH1_lt, hcH1_priv, hmem_m, hm1, hE, hcH_lt⟩ := coloringDS_read_m_c H1 hin1 hok1
  have h2lam_le_m : 2 * d.U₀.card ≤ d.cCfg.m := two_mul_card_le_edges_of_separableUFans hU₀ hE
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  -- Step 1: `m := mem[cH + 1]`
  let st1 : State := { st with regs := Function.update st.regs 5 d.cCfg.m }
  have hr1 : RunsO O w p ω (.assign 5 (.load (.bin .add (.reg 0) (.const 1)))) st ds .normal st1 ds 5 :=
    runsO_assign_iff.mpr ⟨d.cCfg.m, by
      simp [Expr.evalOut, BinOp.eval, hρ, argRegs, hw1, hcH1_lt, hcH1_priv, hmem_m],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hw_st1 : WordsOk w st1 := (hr1.wordsOk hw).1
  -- Step 2: `d := fScrInit(scratch, inPhi, m)`
  have hd_34 : h3.Disjoint h4 := (Heap.disjoint_union_left.mp hd123_4).2
  have hd_12_34 : (h1.union h2).Disjoint (h3.union h4) :=
    Heap.disjoint_union_right.mpr ⟨hd12_3, (Heap.disjoint_union_left.mp hd123_4).1⟩
  have hunion_swap1 : ((h1.union h2).union h3).union h4 = (h3.union h4).union (h1.union h2) := by
    rw [Heap.union_assoc, Heap.union_comm hd_12_34]
  have hScrCall := OTri.call (O := O) (w := w) (p := p) (f := fScrInit) (r := 6)
    (args := [.reg 2, .reg 3, .reg 5]) hScrInit
    (x := (d.cCfg.m, d.cCfg.n, d.idMap₀)) (vs := [scratch, inPhi, d.cCfg.m])
    (ρ := st1.regs) (ds := ds) (c := 4)
    (F := coloringDS w cH d.cCfg d.G d.χ₀ ds *
      uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds)
    (fun st' _ _ hρ' _ _ _ => by
      simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', st1, hρ, argRegs])
  have hpre2 : (⌜st1.regs = st1.regs ∧ ds = ds⌝ * $ (4 : ℤ) *
      ((((sec8ScratchInitSpec w).withCost fun _ _ => 160).toOSpec DictState).pre
        (d.cCfg.m, d.cCfg.n, d.idMap₀) [scratch, inPhi, d.cCfg.m] ds *
        (coloringDS w cH d.cCfg d.G d.χ₀ ds *
          uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds)))
      ((h3.union h4).union (h1.union h2)) 164 := by
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    refine ⟨h3.union h4, h1.union h2, 160, 0, hd_12_34.symm, rfl, by omega, ?_,
      ⟨h1, h2, 0, 0, hd12, rfl, rfl, H1, H2⟩⟩
    simp only [Spec.toOSpec, Spec.withCost, sec8ScratchInitSpec]
    refine ⟨h3.union h4, Heap.empty, 0, 160, Heap.disjoint_empty_right _, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨scratch, (Assn.iSup_apply _ _ _).mpr ⟨inPhi, ?_⟩⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨rfl, hm1, hscr_end⟩,
      ⟨h3, h4, 0, 0, hd_34, rfl, rfl, H3, H4⟩⟩
  rw [hunion_swap1] at hd hin hok
  obtain ⟨o2, st2, ds2, k2, h2_tot, c2_tot, hr2, hq2, hd2, hin2, hok2, hk2⟩ :=
    hScrCall st1 ds ω ((h3.union h4).union (h1.union h2)) hf 164 hpre2 hd hin hok hw_st1
  obtain ⟨h2a, h2g, c2a, c2g, hd2ag, rfl, rfl, hq2a, hc2g⟩ := hq2
  obtain ⟨v2, hq2v⟩ := (Assn.iSup_apply _ _ _).mp hq2a
  obtain ⟨⟨ho2, hregs2⟩, hq2b⟩ := Assn.pure_credits_apply.mp hq2v
  rcases ho2 with rfl
  obtain ⟨h_s2, h_cu2, c_s2, c_cu2, hd_scu2, rfl, hc2a_eq, H_s2, H_cu2⟩ := hq2b
  obtain ⟨hds2, H_s2'⟩ := Assn.pure_mul_apply.mp H_s2
  subst ds2
  obtain ⟨scr', H_s2'⟩ := (Assn.iSup_apply _ _ _).mp H_s2'
  obtain ⟨inP', H_s2'⟩ := (Assn.iSup_apply _ _ _).mp H_s2'
  obtain ⟨⟨hargs2, _⟩, H_scr2⟩ := Assn.pure_mul_apply.mp H_s2'
  have hscr' : scr' = scratch := (List.cons.inj hargs2).1.symm
  have hinP' : inP' = inPhi := (List.cons.inj (List.cons.inj hargs2).2).1.symm
  subst scr'; subst inP'
  obtain ⟨h_c2, h_u2, c_c2, c_u2, hd_cu2, rfl, rfl, H_c2, H_u2⟩ := H_cu2
  have hc_s2 : c_s2 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h_s2 c_s2 H_scr2
  have hc_c2 : c_c2 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h_c2 c_c2 H_c2
  have hc_u2 : c_u2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h_u2 c_u2 H_u2
  subst hc_s2; subst hc_c2; subst hc_u2
  have hc2g0 : 0 ≤ c2g := hc2g
  have hk2_le : k2 ≤ 164 := by have : argsSize [.reg 2, .reg 3, .reg 5] = 3 := rfl; omega
  have hw_st2 : WordsOk w st2 := (hr2.wordsOk hw_st1).1
  -- Step 3: `lam0 := fFanCount(uH)`
  have hd_u_cs2 : h_u2.Disjoint (h_c2.union h_s2) :=
    Heap.disjoint_union_right.mpr ⟨hd_cu2.symm, (Heap.disjoint_union_right.mp hd_scu2).2.symm⟩
  have hd_cs2 : h_c2.Disjoint h_s2 := (Heap.disjoint_union_right.mp hd_scu2).1.symm
  have hswap2 : h_s2.union (h_c2.union h_u2) = h_u2.union (h_c2.union h_s2) := by
    rw [Heap.union_comm hd_scu2, Heap.union_assoc, ← Heap.union_assoc, Heap.union_comm hd_cu2,
      Heap.union_assoc]
  have hFanCall := OTri.call (O := O) (w := w) (p := p) (f := fFanCount) (r := 7)
    (args := [.reg 1]) hFanCount
    (x := (d.cCfg, d.uCfg, d.G, d.χ₀, d.U₀.image UComponent.fan, d.idMap₀, ds))
    (vs := [uH]) (ρ := st2.regs) (ds := ds) (c := 2)
    (F := coloringDS w cH d.cCfg d.G d.χ₀ ds *
      sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n d.idMap₀ ∅)
    (fun st' _ _ hρ' _ _ _ => by
      simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', hregs2, st1, hρ, argRegs])
  have hpre3 : (⌜st2.regs = st2.regs ∧ ds = ds⌝ * $ (2 : ℤ) *
      ((((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState).pre
        (d.cCfg, d.uCfg, d.G, d.χ₀, d.U₀.image UComponent.fan, d.idMap₀, ds) [uH] ds *
        (coloringDS w cH d.cCfg d.G d.χ₀ ds *
          sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n d.idMap₀ ∅)))
      (h_u2.union (h_c2.union h_s2)) 32 := by
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    refine ⟨h_u2, h_c2.union h_s2, 30, 0, hd_u_cs2, rfl, by omega, ?_,
      ⟨h_c2, h_s2, 0, 0, hd_cs2, rfl, rfl, H_c2, H_scr2⟩⟩
    simp only [Spec.toOSpec, Spec.withCost, uFanCountSpec]
    exact ⟨h_u2, Heap.empty, 0, 30, Heap.disjoint_empty_right _, by simp, by omega,
      (Assn.iSup_apply _ _ _).mpr ⟨uH, Assn.pure_mul_apply.mpr ⟨rfl, H_u2⟩⟩, ⟨rfl, rfl⟩⟩
  have hd3_in : (h_u2.union (h_c2.union h_s2)).Disjoint (h2g.union hf) := by
    rw [← hswap2]
    exact Heap.disjoint_union_right.mpr ⟨hd2ag, (Heap.disjoint_union_left.mp hd2).1⟩
  have hin3_in : ((h_u2.union (h_c2.union h_s2)).union (h2g.union hf)).In st2.mem := by
    rw [← hswap2, ← Heap.union_assoc]; exact hin2
  have hok3_in : (h_u2.union (h_c2.union h_s2)).AddrOkO O.isPriv w := by
    rw [← hswap2]; exact (Heap.addrOkO_union.mp hok2).1
  obtain ⟨o3, st3, ds3, k3, h3_tot, c3_tot, hr3, hq3, hd3, hin3, hok3, hk3⟩ :=
    hFanCall st2 ds ω (h_u2.union (h_c2.union h_s2)) (h2g.union hf) 32 hpre3 hd3_in hin3_in hok3_in hw_st2
  obtain ⟨h3a, h3g, c3a, c3g, hd3ag, rfl, rfl, hq3a, hc3g⟩ := hq3
  obtain ⟨v3, hq3v⟩ := (Assn.iSup_apply _ _ _).mp hq3a
  obtain ⟨⟨ho3, hregs3⟩, hq3b⟩ := Assn.pure_credits_apply.mp hq3v
  rcases ho3 with rfl
  obtain ⟨h_u3, h_cs3, c_u3, c_cs3, hd_ucs3, rfl, hc3a_eq, H_u3, H_cs3⟩ := hq3b
  obtain ⟨hds3, H_u3'⟩ := Assn.pure_mul_apply.mp H_u3
  subst ds3
  obtain ⟨uH', H_u3'⟩ := (Assn.iSup_apply _ _ _).mp H_u3'
  obtain ⟨⟨huH_eq, _, hv3_card⟩, H_uc3⟩ := Assn.pure_mul_apply.mp H_u3'
  have huH' : uH' = uH := (List.cons.inj huH_eq).1.symm
  subst uH'
  have hv3_eq : v3 = d.U₀.card := by
    rw [hv3_card]
    have hfilt : (d.U₀.image UComponent.fan).filter (fun g => isFanComp g = true) =
        d.U₀.image UComponent.fan :=
      Finset.filter_true_of_mem fun g hg => by obtain ⟨f', _, rfl⟩ := Finset.mem_image.mp hg; rfl
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => UComponent.fan.inj h)]
  subst hv3_eq
  obtain ⟨h_c3, h_s3, c_c3, c_s3, hd_cs3, rfl, rfl, H_c3, H_s3⟩ := H_cs3
  have hc_u3 : c_u3 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h_u3 c_u3 H_uc3
  have hc_c3 : c_c3 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h_c3 c_c3 H_c3
  have hc_s3 : c_s3 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h_s3 c_s3 H_s3
  subst hc_u3; subst hc_c3; subst hc_s3
  have hc3g0 : 0 ≤ c3g := hc3g
  have hk3_le : k3 ≤ 32 := by have : argsSize [.reg 1] = 1 := rfl; omega
  have hw_st3 : WordsOk w st3 := (hr3.wordsOk hw_st2).1
  -- Step 4: `mask := fPow2Mask(lam0)`
  let h_m3 : Heap := (h_c3.union h_u3).union h_s3
  have hd_cu3 : h_c3.Disjoint h_u3 := (Heap.disjoint_union_right.mp hd_ucs3).1.symm
  have hd_us3 : h_u3.Disjoint h_s3 := (Heap.disjoint_union_right.mp hd_ucs3).2
  have hd_cus3 : (h_c3.union h_u3).Disjoint h_s3 := Heap.disjoint_union_left.mpr ⟨hd_cs3, hd_us3⟩
  have hswap3 : h_u3.union (h_c3.union h_s3) = h_m3 := by
    dsimp only [h_m3]; rw [Heap.union_comm hd_cu3, Heap.union_assoc]
  let F_m3 : Assn := coloringDS w cH d.cCfg d.G d.χ₀ ds *
    uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n d.idMap₀ ∅
  have H_m3 : F_m3 h_m3 0 :=
    ⟨h_c3.union h_u3, h_s3, 0, 0, hd_cus3, rfl, rfl, ⟨h_c3, h_u3, 0, 0, hd_cu3, rfl, rfl, H_c3, H_uc3⟩, H_s3⟩
  have hPowCall := OTri.call (O := O) (w := w) (p := p) (f := fPow2Mask) (r := 8)
    (args := [.reg 7]) hPow2Mask
    (x := d.U₀.card) (vs := [d.U₀.card]) (ρ := st3.regs) (ds := ds) (c := 2) (F := F_m3)
    (fun st' _ _ hρ' _ _ _ => by simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', hregs3])
  let cPow : ℕ := 13 * Nat.clog 2 d.U₀.card + 16
  have hpre4 : (⌜st3.regs = st3.regs ∧ ds = ds⌝ * $ (2 : ℤ) *
      ((((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec DictState).pre
        d.U₀.card [d.U₀.card] ds * F_m3)) h_m3 (2 + cPow) := by
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    refine ⟨Heap.empty, h_m3, cPow, 0, Heap.disjoint_empty_left _, by simp, by omega, ?_, H_m3⟩
    simp only [Spec.toOSpec, Spec.withCost, nextPow2MaskSpec]
    exact ⟨Heap.empty, Heap.empty, 0, cPow, Heap.disjoint_empty_left _, by simp, by omega,
      ⟨⟨trivial, hlam1, hw1⟩, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hd4_in : h_m3.Disjoint (h3g.union (h2g.union hf)) := by
    rw [← hswap3]
    exact Heap.disjoint_union_right.mpr ⟨hd3ag, (Heap.disjoint_union_left.mp hd3).1⟩
  have hin4_in : (h_m3.union (h3g.union (h2g.union hf))).In st3.mem := by
    rw [← hswap3, ← Heap.union_assoc]; exact hin3
  have hok4_in : h_m3.AddrOkO O.isPriv w := by
    rw [← hswap3]; exact (Heap.addrOkO_union.mp hok3).1
  obtain ⟨o4, st4, ds4, k4, h4_tot, c4_tot, hr4, hq4, hd4, hin4, hok4, hk4⟩ :=
    hPowCall st3 ds ω h_m3 (h3g.union (h2g.union hf)) (2 + cPow) hpre4 hd4_in hin4_in hok4_in hw_st3
  obtain ⟨h4a, h4g, c4a, c4g, hd4ag, rfl, rfl, hq4a, hc4g⟩ := hq4
  obtain ⟨v4, hq4v⟩ := (Assn.iSup_apply _ _ _).mp hq4a
  obtain ⟨⟨ho4, hregs4⟩, hq4b⟩ := Assn.pure_credits_apply.mp hq4v
  rcases ho4 with rfl
  obtain ⟨h_p4, h_m4, c_p4, c_m4, hd_pm4, rfl, hc4a_eq, H_p4, H_m4⟩ := hq4b
  obtain ⟨hds4, ⟨_, hv4_eq⟩, hp4e, hcp4⟩ := Assn.pure_mul_apply.mp H_p4
  subst ds4; subst hp4e; subst hcp4; subst hv4_eq
  simp only [Heap.empty_union, zero_add] at hd4ag hd4 hin4 hok4 hc4a_eq ⊢
  have hc_m4 : c_m4 = 0 :=
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
      (zeroCredit_sec8Scratch _ _ _ _ _ _ _)) h_m4 c_m4 H_m4
  subst hc_m4
  have hc4g0 : 0 ≤ c4g := hc4g
  have hclog_le : Nat.clog 2 d.U₀.card ≤ d.cCfg.m := le_trans (clog_two_le_self _) (by omega)
  have hk4_le : k4 ≤ 13 * d.cCfg.m + 18 := by
    have : argsSize [.reg 7] = 1 := rfl
    dsimp only [cPow] at hk4; omega
  -- Steps 5 & 6: `rounds := Δ / 2` and `colBuf := scratch + 22`
  have hΔ_div_lt : d.Δ / 2 < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have h22_lt : 22 < 2 ^ w := by unfold sec8ScratchWords at hscr_end; omega
  have hcolBuf_lt : scratch + 22 < 2 ^ w := by unfold sec8ScratchWords at hscr_end; omega
  let st5 : State := { st4 with regs := Function.update st4.regs 9 (d.Δ / 2) }
  let st6 : State := { st5 with regs := Function.update st5.regs 10 (scratch + 22) }
  have hr5 : RunsO O w p ω (.assign 9 (.bin .div (.reg 4) (.const 2))) st4 ds .normal st5 ds 4 :=
    runsO_assign_iff.mpr ⟨d.Δ / 2, by
      simp [Expr.evalOut, BinOp.eval, hregs4, hregs3, hregs2, st1, hρ, argRegs, hw2, hΔ_div_lt],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr6 : RunsO O w p ω (.assign 10 (.bin .add (.reg 2) (.const 22))) st5 ds .normal st6 ds 4 :=
    runsO_assign_iff.mpr ⟨scratch + 22, by
      simp [Expr.evalOut, BinOp.eval, st5, hregs4, hregs3, hregs2, st1, hρ, argRegs, h22_lt, hcolBuf_lt],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr12 : RunsO O w p ω _ st ds .normal st2 ds (5 + k2 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st1, ds, 5, k2, hr1, hr2, rfl⟩)
  have hr123 : RunsO O w p ω _ st ds .normal st3 ds ((5 + k2 + 1) + k3 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st2, ds, 5 + k2 + 1, k3, hr12, hr3, rfl⟩)
  have hr1234 : RunsO O w p ω _ st ds .normal st4 ds (((5 + k2 + 1) + k3 + 1) + k4 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st3, ds, (5 + k2 + 1) + k3 + 1, k4, hr123, hr4, rfl⟩)
  have hr12345 : RunsO O w p ω _ st ds .normal st5 ds ((((5 + k2 + 1) + k3 + 1) + k4 + 1) + 4 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st4, ds, ((5 + k2 + 1) + k3 + 1) + k4 + 1, 4, hr1234, hr5, rfl⟩)
  have hr_all : RunsO O w p ω (colorPrefixStmt fScrInit fFanCount fPow2Mask)
      st ds .normal st6 ds (((((5 + k2 + 1) + k3 + 1) + k4 + 1) + 4 + 1) + 4 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st5, ds, (((5 + k2 + 1) + k3 + 1) + k4 + 1) + 4 + 1, 4, hr12345, hr6, rfl⟩)
  -- Reassemble garbage heaps `h4g, h3g, h2g`
  have hd4_split := Heap.disjoint_union_right.mp hd4
  have hd3_split := Heap.disjoint_union_right.mp hd4_split.2
  have hd_h4_g : (h_m4.union h4g).Disjoint (h3g.union h2g) :=
    Heap.disjoint_union_right.mpr ⟨hd4_split.1, hd3_split.1⟩
  have hd_3g_2g : h3g.Disjoint h2g := (Heap.disjoint_union_left.mp hd3).2 |> fun h =>
    (Heap.disjoint_union_right.mp h).1
  have htot_disj : ((h_m4.union h4g).union (h3g.union h2g)).Disjoint hf :=
    Heap.disjoint_union_left.mpr ⟨hd3_split.2,
      Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd3).2).2,
        (Heap.disjoint_union_left.mp hd2).2⟩⟩
  have htot_in : (((h_m4.union h4g).union (h3g.union h2g)).union hf).In st6.mem := by
    have : ((h_m4.union h4g).union (h3g.union h2g)).union hf =
        (h_m4.union h4g).union (h3g.union (h2g.union hf)) := by
      rw [Heap.union_assoc (h_m4.union h4g), Heap.union_assoc h3g]
    rw [this]; exact hin4
  have htot_ok : ((h_m4.union h4g).union (h3g.union h2g)).AddrOkO O.isPriv w :=
    Heap.addrOkO_union.mpr ⟨hok4,
      Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok3).2, (Heap.addrOkO_union.mp hok2).2⟩⟩
  refine ⟨.normal, st6, ds, (((((5 + k2 + 1) + k3 + 1) + k4 + 1) + 4 + 1) + 4 + 1),
    (h_m4.union h4g).union (h3g.union h2g), 0, hr_all, ?_, htot_disj, htot_in, htot_ok, by omega⟩
  refine ⟨h_m4, h4g.union (h3g.union h2g), 0, 0,
    Heap.disjoint_union_right.mpr ⟨hd4ag, (Heap.disjoint_union_left.mp hd_h4_g).1⟩,
    by rw [Heap.union_assoc], rfl, ?_, le_rfl⟩
  unfold outcomePostO colorLoopInv
  refine (Assn.iSup_apply _ _ _).mpr ⟨d.χ₀, (Assn.iSup_apply _ _ _).mpr ⟨d.U₀,
    (Assn.iSup_apply _ _ _).mpr ⟨d.idMap₀, (Assn.iSup_apply _ _ _).mpr ⟨∅,
    (Assn.iSup_apply _ _ _).mpr ⟨0, (Assn.iSup_apply _ _ _).mpr ⟨0, ?_⟩⟩⟩⟩⟩⟩
  refine Assn.pure_mul_apply.mpr ⟨?_, H_m4⟩
  refine ⟨by simp [st6, st5, hregs4, hregs3, hregs2, st1, hρ, argRegs],
    by simp [st6, st5, hregs4, hregs3, hregs2, st1, hρ, argRegs],
    by simp [st6, st5, hregs4, hregs3, hregs2, st1, hρ, argRegs],
    by simp [st6, st5, hregs4, hregs3, hregs2, st1, hρ, argRegs],
    by simp [st6, st5, hregs4, hregs3, hregs2, st1, hρ, argRegs],
    by simp [st6, st5, hregs4, hregs3, hregs2, st1],
    by simp [st6, st5, hregs4, hregs3],
    by simp [st6, st5, hregs4],
    by simp [st6, st5],
    by simp [st6],
    by simp,
    Nat.zero_le _, le_rfl, by simp, by simp, by simp, by simp, fun _ => by simp, by simp,
    hd_init,
    ⟨hχ₀, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
    Finset.empty_subset _, hU₀, DictPreservesTagGe2.refl ds⟩

/-- Helper: deterministic `OTri` for `colorPickABStmt` (`colLeast` + two loads from `colBuf`),
producing `(α, β)` satisfying `G.IsTwoLeastCommon cCfg.κ χ α β` and repacking `sec8Scratch`. -/
private theorem colorPickAB_otri {w : ℕ} {dp : RDictProcs} {p : Program} {fColLeast : ℕ}
    (isPriv : ℕ → Bool)
    (hColLeast : OMeets (rdictOracle w dp isPriv) w p fColLeast
      (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState))
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {cH uH scratch inPhi : ℕ} {ρ : Regs} {ds : DictState}
    (hκ2 : 2 ≤ cCfg.κ) (hw2 : 2 < 2 ^ w)
    (hρ0 : ρ 0 = cH) (hρ10 : ρ 10 = scratch + 22) :
    let O := rdictOracle w dp isPriv
    OTri O w p
      (fun ρ' ds' => $ (210 : ℤ) *
        (⌜ρ' = ρ ∧ ds' = ds⌝ *
          (coloringDS w cH cCfg G χ ds *
            uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
            sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi cCfg.m) cCfg.m cCfg.n idMap ∅)))
      (colorPickABStmt fColLeast)
      (fun o ρ' ds' =>
        ⨆ (α : ℕ) (β : ℕ),
          ⌜o = .normal ∧
            ρ' = Function.update (Function.update (Function.update ρ 6 0) 13 α) 14 β ∧
            ds' = ds ∧
            G.IsTwoLeastCommon cCfg.κ χ α β⌝ *
          (coloringDS w cH cCfg G χ ds *
            uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
            sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi cCfg.m) cCfg.m cCfg.n idMap ∅)) := by
  intro O st ds' ω h hf cr hpre hd hin hok hw
  obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, Hpre⟩ := hpre
  simp only [Heap.empty_union] at hd hin hok ⊢
  obtain ⟨⟨hρ_eq, hds_eq⟩, Hmem⟩ := Assn.pure_mul_apply.mp Hpre
  subst ds'
  obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, H12, H3⟩ := Hmem
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2⟩ := H12
  have hc1 : c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h1 c1 H1
  have hc2 : c2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h2 c2 H2
  have hc3 : c3 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h3 c3 H3
  subst hc1; subst hc2; subst hc3
  obtain ⟨cL, hNo, hCol, hcL_len, hd_nc, rfl, _, Hno, Hcol⟩ := sec8Scratch_unpack_colBuf H3
  have hd_1_col : h1.Disjoint hCol :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd12_3).1).2
  have hd_2_no : h2.Disjoint hNo :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd12_3).2).1
  have hd_1col_2no : (h1.union hCol).Disjoint (h2.union hNo) :=
    Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_union_right.mpr ⟨hd12, (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd12_3).1).1⟩,
       Heap.disjoint_union_right.mpr ⟨(Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd12_3).2).2.symm, hd_nc.symm⟩⟩
  have hswap : (h1.union h2).union (hNo.union hCol) = (h1.union hCol).union (h2.union hNo) := by
    have h1a : (h1.union h2).union (hNo.union hCol) = h1.union (h2.union (hNo.union hCol)) :=
      Heap.union_assoc h1 h2 _
    have h2a : h2.union (hNo.union hCol) = hCol.union (h2.union hNo) := by
      rw [← Heap.union_assoc, Heap.union_comm
        (Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd12_3).2).2, hd_nc⟩)]
    rw [h1a, h2a, ← Heap.union_assoc]
  have hCLCall := OTri.call (O := O) (w := w) (p := p) (f := fColLeast) (r := 6)
    (args := [.reg 0, .const 2, .reg 10]) hColLeast
    (x := (cCfg, G, χ, ds, cL)) (vs := [cH, 2, scratch + 22])
    (ρ := ρ) (ds := ds) (c := 4)
    (F := uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
      sec8ScratchNoCol w scratch (Sec8Cfg.ofScratch scratch inPhi cCfg.m) cCfg.m cCfg.n idMap ∅)
    (fun st' _ _ hρ' _ _ _ => by
      simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', hρ0, hρ10, hw2])
  have hpre_cl : (⌜st.regs = ρ ∧ ds = ds⌝ * $ (4 : ℤ) *
      ((((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState).pre
        (cCfg, G, χ, ds, cL) [cH, 2, scratch + 22] ds *
        (uCompDS w uH cCfg uCfg G χ (U.image UComponent.fan) idMap ds *
          sec8ScratchNoCol w scratch (Sec8Cfg.ofScratch scratch inPhi cCfg.m) cCfg.m cCfg.n idMap ∅)))
      ((h1.union hCol).union (h2.union hNo)) 189 := by
    refine Assn.pure_credits_apply.mpr ⟨⟨hρ_eq, rfl⟩, ?_⟩
    refine ⟨h1.union hCol, h2.union hNo, 185, 0, hd_1col_2no, rfl, by omega, ?_,
      ⟨h2, hNo, 0, 0, hd_2_no, rfl, rfl, H2, Hno⟩⟩
    simp only [Spec.toOSpec, Spec.withCost, colLeastSpec, hcL_len]
    refine ⟨h1.union hCol, Heap.empty, 0, 185, Heap.disjoint_empty_right _, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨scratch + 22, ?_⟩⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨⟨rfl, hκ2⟩,
      ⟨h1, hCol, 0, 0, hd_1_col, rfl, rfl, H1, Hcol⟩⟩
  rw [hswap] at hd hin hok
  obtain ⟨o1, st1, ds1, k1, h1_tot, c1_tot, hr1, hq1, hd1, hin1, hok1, hk1⟩ :=
    hCLCall st ds ω ((h1.union hCol).union (h2.union hNo)) hf 189 hpre_cl hd hin hok hw
  obtain ⟨h1a, h1g, c1a, c1g, hd1ag, rfl, rfl, hq1a, hc1g⟩ := hq1
  obtain ⟨v1, hq1v⟩ := (Assn.iSup_apply _ _ _).mp hq1a
  obtain ⟨⟨ho1, hregs1⟩, hq1b⟩ := Assn.pure_credits_apply.mp hq1v
  rcases ho1 with rfl
  obtain ⟨h_cl, h_2n, c_cl, c_2n, hd_cl2n, rfl, hc1a_eq, H_cl, H_2n⟩ := hq1b
  obtain ⟨hds1, H_cl'⟩ := Assn.pure_mul_apply.mp H_cl
  subst ds1
  obtain ⟨cH', H_cl'⟩ := (Assn.iSup_apply _ _ _).mp H_cl'
  obtain ⟨dst', H_cl'⟩ := (Assn.iSup_apply _ _ _).mp H_cl'
  obtain ⟨ls, H_cl'⟩ := (Assn.iSup_apply _ _ _).mp H_cl'
  obtain ⟨⟨hargs1, hv1_0, hls_len, hls_nd, hls_mem, hls_min⟩, H_cl_body⟩ :=
    Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using H_cl')
  have hcH' : cH' = cH := (List.cons.inj hargs1).1.symm
  have hdst' : dst' = scratch + 22 := (List.cons.inj (List.cons.inj hargs1).2).2 |> fun h =>
    (List.cons.inj h).1.symm
  subst cH'; subst dst'; subst hv1_0
  obtain ⟨h_c1, h_ls, c_c1, c_ls, hd_cls, rfl, rfl, H_c1, H_ls⟩ := H_cl_body
  obtain ⟨h_u1, h_no1, c_u1, c_no1, hd_uno1, rfl, rfl, H_u1, H_no1⟩ := H_2n
  have hc_c1 : c_c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h_c1 c_c1 H_c1
  have hc_ls : c_ls = 0 := Assn.zeroCredit_list _ _ h_ls c_ls H_ls
  have hc_u1 : c_u1 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h_u1 c_u1 H_u1
  have hc_no1 : c_no1 = 0 := zeroCredit_sec8ScratchNoCol _ _ _ _ _ _ _ h_no1 c_no1 H_no1
  subst hc_c1; subst hc_ls; subst hc_u1; subst hc_no1
  have hc1g0 : 0 ≤ c1g := hc1g
  have hk1_le : k1 ≤ 189 := by have : argsSize [.reg 0, .const 2, .reg 10] = 3 := rfl; omega
  have hls_len2 : ls.length = 2 := by rw [hls_len, hcL_len]
  have htwo : G.IsTwoLeastCommon cCfg.κ χ (ls[0]'(by omega)) (ls[1]'(by omega)) :=
    colLeast_two_isTwoLeastCommon hls_len2 hls_nd hls_mem hls_min
  rcases ls with _ | ⟨α, _ | ⟨β, _ | _⟩⟩ <;> simp at hls_len2
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at htwo
  -- Read `α := mem[colBuf]` and `β := mem[colBuf + 1]`
  have hin_ls : h_ls.In st1.mem :=
    ((Heap.in_union hd_cls).mp ((Heap.in_union hd_cl2n).mp ((Heap.in_union hd1ag).mp hin1.of_union_left).1).1).2
  have hok_ls : h_ls.AddrOkO O.isPriv w :=
    (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok1).1).1).2
  have H_ls' := H_ls
  simp only [Assn.list] at H_ls'
  obtain ⟨hα, hβ_t, _, _, hd_αβ, hls_eq, _, ⟨rfl, _⟩, Hβ_t⟩ := H_ls'
  obtain ⟨hβ, h_emp, _, _, hd_βe, rfl, _, ⟨rfl, _⟩, ⟨rfl, _⟩⟩ := Hβ_t
  simp only [Heap.union_empty] at hd_αβ hls_eq
  rw [hls_eq] at hin_ls hok_ls
  have hα_in := ((Heap.in_union hd_αβ).mp hin_ls).1 (scratch + 22) α (by simp [Heap.single])
  have hα_ok := (Heap.addrOkO_union.mp hok_ls).1 (scratch + 22) α (by simp [Heap.single])
  have hβ_in := ((Heap.in_union hd_αβ).mp hin_ls).2 (scratch + 22 + 1) β (by simp [Heap.single])
  have hβ_ok := (Heap.addrOkO_union.mp hok_ls).2 (scratch + 22 + 1) β (by simp [Heap.single])
  let st2 : State := { st1 with regs := Function.update st1.regs 13 α }
  let st3 : State := { st2 with regs := Function.update st2.regs 14 β }
  have hr2 : RunsO O w p ω (.assign 13 (.load (.reg 10))) st1 ds .normal st2 ds 3 :=
    runsO_assign_iff.mpr ⟨α, by
      simp [Expr.evalOut, hregs1, hρ10, hα_ok.2, hα_in],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr3 : RunsO O w p ω (.assign 14 (.load (.bin .add (.reg 10) (.const 1)))) st2 ds .normal st3 ds 5 :=
    runsO_assign_iff.mpr ⟨β, by
      simp [Expr.evalOut, BinOp.eval, st2, hregs1, hρ10, show 1 < 2 ^ w by omega,
        hβ_ok.1, hβ_ok.2, hβ_in],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr12 : RunsO O w p ω _ st ds .normal st2 ds (k1 + 3 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st1, ds, k1, 3, hr1, hr2, rfl⟩)
  have hr_all : RunsO O w p ω (colorPickABStmt fColLeast) st ds .normal st3 ds ((k1 + 3 + 1) + 5 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st2, ds, k1 + 3 + 1, 5, hr12, hr3, rfl⟩)
  -- Repack `sec8Scratch` from `H_no1` and `H_ls`
  have hd_cu1 : h_c1.Disjoint h_u1 :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_cl2n).1).1
  have hd_nols : h_no1.Disjoint h_ls :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_cl2n).2).2.symm
  have hd_ls_u1 : h_ls.Disjoint h_u1 :=
    (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_cl2n).2).1
  have hd_cu_s : (h_c1.union h_u1).Disjoint (h_no1.union h_ls) :=
    Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_union_right.mpr ⟨(Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd_cl2n).1).2, hd_cls⟩,
       Heap.disjoint_union_right.mpr ⟨hd_uno1, hd_ls_u1.symm⟩⟩
  have hrepack_eq : (h_c1.union h_ls).union (h_u1.union h_no1) = (h_c1.union h_u1).union (h_no1.union h_ls) := by
    have h1a : (h_c1.union h_ls).union (h_u1.union h_no1) = h_c1.union (h_ls.union (h_u1.union h_no1)) :=
      Heap.union_assoc _ _ _
    have h2a : h_ls.union (h_u1.union h_no1) = h_u1.union (h_no1.union h_ls) := by
      rw [← Heap.union_assoc, Heap.union_comm hd_ls_u1, Heap.union_assoc, Heap.union_comm hd_nols.symm]
    rw [h1a, h2a, ← Heap.union_assoc]
  have H_scr' : sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi cCfg.m) cCfg.m cCfg.n idMap ∅
      (h_no1.union h_ls) 0 :=
    sec8Scratch_repack_colBuf (sCfg := Sec8Cfg.ofScratch scratch inPhi cCfg.m) rfl hd_nols H_no1 H_ls
  refine ⟨.normal, st3, ds, (k1 + 3 + 1) + 5 + 1, ((h_c1.union h_u1).union (h_no1.union h_ls)).union h1g, 0,
    hr_all, ?_, by rwa [← hrepack_eq], by rwa [← hrepack_eq], by rwa [← hrepack_eq], by omega⟩
  refine ⟨(h_c1.union h_u1).union (h_no1.union h_ls), h1g, 0, 0, by rwa [← hrepack_eq], rfl, rfl, ?_, le_rfl⟩
  refine (Assn.iSup_apply _ _ _).mpr ⟨α, (Assn.iSup_apply _ _ _).mpr ⟨β, ?_⟩⟩
  refine Assn.pure_mul_apply.mpr ⟨⟨rfl, by simp [st3, st2, hregs1], rfl, htwo⟩,
    ⟨h_c1.union h_u1, h_no1.union h_ls, 0, 0, hd_cu_s, rfl, rfl,
      ⟨h_c1, h_u1, 0, 0, hd_cu1, rfl, rfl, H_c1, H_u1⟩, H_scr'⟩⟩

/-- Helper: `OTriBinom` for the active-round body (`colorActiveStmt`) at fixed round `i` and state. -/
private theorem colorActiveBody_otriBinom {w : ℕ} {dp : RDictProcs} {p : Program}
    {fColLeast fPrime fActivate cDel capMax : ℕ}
    (isPriv : ℕ → Bool)
    (hColLeast : OMeets (rdictOracle w dp isPriv) w p fColLeast
      (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState))
    (hPrime : OMeetsBinom (rdictOracle w dp isPriv) w p fPrime
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160))
    (hActivate : OMeets (rdictOracle w dp isPriv) w p fActivate
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + cDel) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120))
    {d : ColorUFansCallData} {cH uH scratch inPhi i m_rem d_rem : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {C : Finset ℕ} {sSmall sLarge : ℕ} {ρ : Regs} {ds₀ ds : DictState}
    (hΔ2 : 2 ≤ d.Δ) (hΔκ : d.Δ ≤ d.cCfg.κ) (hκ2Δ : d.cCfg.κ ≤ 2 * d.Δ)
    (hdeg : ∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) (hlam1 : 1 ≤ d.U₀.card)
    (hE : d.G.edges = Finset.range d.cCfg.m)
    (h128 : 128 * d.cCfg.m + 48 * d.Δ < 2 ^ w) (hw15 : 15 < 2 ^ w)
    (hcapMax : 256 * d.cCfg.m / d.U₀.card ≤ capMax)
    (hi : i < d.Δ / 2) (hhalf : d.U₀.card ≤ 2 * U.card)
    (hρ0 : ρ 0 = cH) (hρ1 : ρ 1 = uH) (hρ2 : ρ 2 = scratch) (hρ3 : ρ 3 = inPhi)
    (hρ4 : ρ 4 = d.Δ) (hρ5 : ρ 5 = d.cCfg.m) (hρ7 : ρ 7 = d.U₀.card)
    (hρ8 : ρ 8 = 2 ^ Nat.clog 2 d.U₀.card - 1) (hρ9 : ρ 9 = d.Δ / 2)
    (hρ10 : ρ 10 = scratch + 22) (hρ11 : ρ 11 = i) (hρ12 : ρ 12 = U.card)
    (hUle : U.card ≤ d.U₀.card) (hsm : sSmall + U.card ≤ d.U₀.card)
    (hlg : 24 * d.Δ * sLarge ≤ i * d.U₀.card) (hsum : sSmall + sLarge + m_rem = d.U₀.card)
    (hU5 : d.U₀.card - 5 * (sSmall + sLarge) ≤ U.card)
    (hlow : i * d.U₀.card ≤ 96 * d.Δ * (sSmall + sLarge))
    (hcol : sSmall + sLarge ≤ 3 * C.card)
    (hd_rem : colorRoundBudget cDel d.cCfg.m d.Δ i m_rem ≤ d_rem + 40)
    (hext : d.G.ExtendsTo d.cCfg.κ d.χ₀ χ C) (hCsub : C ⊆ d.G.uncolored d.χ₀)
    (hUsep : d.G.IsSeparableUFans d.cCfg.κ χ U) (hpres : DictPreservesTagGe2 ds₀ ds) :
    let O := rdictOracle w dp isPriv
    OTriBinom O w p (5360 * capMax + 7 * cDel + 4760) primePEff m_rem d_rem
      (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ *
        (coloringDS w cH d.cCfg d.G χ ds *
          uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
          sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅))
      (colorActiveStmt fColLeast fPrime fActivate)
      (fun m' d' o ρ' ds' => outcomePostO
        (fun ρ'' ds'' => ⌜ρ'' 11 = i⌝ *
          colorLoopInv w d cH uH scratch inPhi cDel ds₀ (i + 1) m' d' (Function.update ρ'' 11 (i + 1)) ds'')
        (fun _ _ _ => ⊥) o ρ' ds') := by
  intro O
  set C_raw := 5360 * capMax + 7 * cDel + 4760
  set t := primeTarget d.Δ U.card
  set b := Nat.clog 2 d.U₀.card
  set sCfg := Sec8Cfg.ofScratch scratch inPhi d.cCfg.m
  have hw2 : 2 < 2 ^ w := by omega
  have hUpos : 1 ≤ U.card := by omega
  have hlam_le_m : d.U₀.card ≤ d.cCfg.m := by
    have h1 := two_mul_card_le_edges_of_separableUFans hUsep hE
    omega
  have hb_lo : U.card ≤ 2 ^ b := le_trans hUle (le_two_pow_clog d.U₀.card)
  have hb_hi : 2 ^ b ≤ 4 * U.card := by
    have hlt : 2 ^ b < 2 * d.U₀.card := two_pow_clog_lt_two_mul hlam1
    omega
  have hbw : b ≤ w := clog_le_of_lt_two_pow (by omega)
  have hcap_le : d.G.primeCostCap U.card ≤ capMax :=
    le_trans (primeCostCap_le_double hE hlam1 hhalf) hcapMax
  obtain ⟨ht_pos, ht_le_m, hround_upd⟩ :=
    colorUFans_round_arith hΔ2 hlam1 hi hhalf hUle hsm hlg hsum hU5 hlow hcol
  -- Rewrite `colorActiveStmt` as `.seq (colorPickABStmt fColLeast) (.seq fPrime fActivate)`
  have hstmt_eq : colorActiveStmt fColLeast fPrime fActivate =
      .seq (.call 6 fColLeast [.reg 0, .const 2, .reg 10])
        (.seq (.assign 13 (.load (.reg 10)))
          (.seq (.assign 14 (.load (.bin .add (.reg 10) (.const 1))))
            (.seq (.call 6 fPrime [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14])
              (.call 6 fActivate [.reg 0, .reg 1, .reg 2])))) := rfl
  rw [hstmt_eq]
  refine otriBinom_seq_left_assoc (otriBinom_seq_left_assoc ?_)
  -- Step 1: `colorPickABStmt` (deterministic `≤ 210` steps, shifted by `m_rem` and `d_rem - 210`)
  have hpick_otri := colorPickAB_otri isPriv hColLeast (cCfg := d.cCfg) (uCfg := d.uCfg) (G := d.G)
    (χ := χ) (U := U) (idMap := idMap) (cH := cH) (uH := uH) (scratch := scratch) (inPhi := inPhi)
    (ρ := ρ) (ds := ds) (by omega) hw2 hρ0 hρ10
  have hpick_zc : ∀ (o : Outcome) (ρ' : Regs) (ds' : DictState),
      Assn.ZeroCredit (⨆ (α : ℕ) (β : ℕ),
        ⌜o = .normal ∧
          ρ' = Function.update (Function.update (Function.update ρ 6 0) 13 α) 14 β ∧
          ds' = ds ∧ d.G.IsTwoLeastCommon d.cCfg.κ χ α β⌝ *
        (coloringDS w cH d.cCfg d.G χ ds *
          uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
          sec8Scratch w scratch sCfg d.cCfg.m d.cCfg.n idMap ∅)) := fun _ _ _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
          (zeroCredit_sec8Scratch _ _ _ _ _ _ _))
  have hd_ge_211 : 211 ≤ d_rem := by
    have hbud : 650 ≤ colorRoundBudget cDel d.cCfg.m d.Δ i m_rem := by
      unfold colorRoundBudget
      have h1 : 1 ≤ d.Δ / 2 - i := by omega
      have h2 := Nat.mul_le_mul_right (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) h1
      rw [one_mul] at h2
      have h3 : 650 ≤ 2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650 := Nat.le_add_left _ _
      exact le_trans h3 (le_trans h2 (Nat.le_add_right _ _))
    omega
  have hpick_binom :
      OTriBinom O w p C_raw primePEff m_rem (210 + (d_rem - 211))
        (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G χ ds *
            uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
            sec8Scratch w scratch sCfg d.cCfg.m d.cCfg.n idMap ∅))
        (colorPickABStmt fColLeast)
        (fun m' d' o ρ' ds' =>
          outcomePostO
            (fun ρ'' ds'' =>
              ⌜m' = m_rem ∧ d' = d_rem - 211⌝ *
              ⨆ (α : ℕ) (β : ℕ),
                ⌜d.G.IsTwoLeastCommon d.cCfg.κ χ α β⌝ *
                (⌜ρ'' = Function.update (Function.update (Function.update ρ 6 0) 13 α) 14 β ∧
                  ds'' = ds⌝ *
                (coloringDS w cH d.cCfg d.G χ ds *
                  uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                  sec8Scratch w scratch sCfg d.cCfg.m d.cCfg.n idMap ∅)))
            (fun _ _ _ => ⊥) o ρ' ds') := by
    have h0 := (OTriBinom.of_otri (C := C_raw) (pEff := primePEff) (m₀ := 0) le_rfl hpick_otri hpick_zc)
    have h1 := (otriBinom_add_m h0 m_rem).add_d (d_rem - 211)
    rw [zero_add] at h1
    refine h1.mono_post fun m' d' o ρ' ds' h c H => ?_
    obtain ⟨hd_le, H'⟩ := Assn.pure_mul_apply.mp H
    obtain ⟨hm_le, H''⟩ := Assn.pure_mul_apply.mp H'
    obtain ⟨⟨hm0, hd0⟩, Hq⟩ := Assn.pure_mul_apply.mp H''
    obtain ⟨α, Hq⟩ := (Assn.iSup_apply _ _ _).mp Hq
    obtain ⟨β, Hq⟩ := (Assn.iSup_apply _ _ _).mp Hq
    obtain ⟨⟨ho, hρ1, hds1, hlc⟩, Hmem⟩ := Assn.pure_mul_apply.mp Hq
    subst ho
    refine Assn.le_mul_gc _ h c ?_
    unfold outcomePostO
    refine Assn.pure_mul_apply.mpr ⟨⟨by omega, by omega⟩, ?_⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨α, (Assn.iSup_apply _ _ _).mpr ⟨β, ?_⟩⟩
    exact Assn.pure_mul_apply.mpr ⟨hlc, Assn.pure_mul_apply.mpr ⟨⟨hρ1, hds1⟩, Hmem⟩⟩
  -- Chain Step 1 with Step 2 (`fPrime`) and Step 3 (`fActivate`)
  have hd_eq_tot : 210 + (d_rem - 211) + 1 = d_rem := by omega
  rw [← hd_eq_tot]
  refine OTriBinom.seq hpick_binom (fun m₁ d₁ => ?_) (fun _ _ _ _ _ _ _ h => by cases h)
  refine OTriBinom.pure_pre fun ⟨hm₁, hd₁⟩ => ?_
  rw [hm₁, hd₁]
  refine OTriBinom.exists_pre fun α => OTriBinom.exists_pre fun β => ?_
  let ρ₁ : Regs := Function.update (Function.update (Function.update ρ 6 0) 13 α) 14 β
  refine OTriBinom.pure_pre fun hlc => ?_
  let hpd : PrimeCallData := ⟨d.cCfg, d.uCfg, sCfg, d.G, χ, U, idMap, d.Δ, b, α, β⟩
  -- Step 2: `d := fPrime(cH, uH, scratch, Δ, curLam, mask, α, β)`
  have hprime_call := OTriBinom.call (O := O) (w := w) (p := p) (C := C_raw) (pEff := primePEff)
    (f := fPrime) (r := 6)
    (es := [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14])
    hPrime (F := 1) Assn.zeroCredit_one
    (x := hpd) (vs := [cH, uH, scratch, d.Δ, U.card, 2 ^ b - 1, α, β]) (ρ := ρ₁) (ds₀ := ds)
    (fun st' _ _ hρ' _ _ _ => by
      simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', ρ₁, hρ0, hρ1, hρ2, hρ4, hρ12, hρ8, b])
  have hd_after_prime : 160 + argsSize [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14] + 1 ≤
      d_rem - 211 := by
    have has : argsSize [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14] = 8 := rfl
    have hbud : 650 ≤ colorRoundBudget cDel d.cCfg.m d.Δ i m_rem := by
      unfold colorRoundBudget
      have h1 : 1 ≤ d.Δ / 2 - i := by omega
      have h2 := Nat.mul_le_mul_right (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) h1
      rw [one_mul] at h2
      have h3 : 650 ≤ 2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650 := Nat.le_add_left _ _
      exact le_trans h3 (le_trans h2 (Nat.le_add_right _ _))
    omega
  let d_post_p : ℕ := (d_rem - 211) - 1 - 169
  have hprime_shifted :
      OTriBinom O w p C_raw primePEff m_rem (169 + d_post_p)
        (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G χ ds *
            uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
            sec8Scratch w scratch sCfg d.cCfg.m d.cCfg.n idMap ∅))
        (.call 6 fPrime [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14])
        (fun m' d' o ρ' ds' =>
          outcomePostO
            (fun ρ'' ds'' =>
              ⌜m' = m_rem - t ∧ d_post_p ≤ d'⌝ *
              ⨆ (st' : PrimeState ℕ ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
                ⌜d.G.PrimeInvK d.cCfg.κ α β st' ∧
                  st'.primed.card = t ∧
                  U.card - 3 * t ≤ st'.ufans.card ∧
                  st'.ufans.card ≤ U.card ∧
                  d.G.uncolored st'.coloring = d.G.uncolored χ⌝ *
                (⌜ρ'' = Function.update ρ₁ 6 0 ∧ DictPreservesTagGe2 ds ds''⌝ *
                (coloringDS w cH d.cCfg d.G st'.coloring ds'' *
                  uCompDS w uH d.cCfg d.uCfg d.G st'.coloring (st'.ufans.image UComponent.fan) idMap' ds'' *
                  sec8Scratch w scratch sCfg d.cCfg.m d.cCfg.n idMap' st'.primed)))
            (fun _ _ _ => ⊥) o ρ' ds') := by
    have hshift := (otriBinom_add_m hprime_call (m_rem - t)).add_d d_post_p
    have hm_eq : t + (m_rem - t) = m_rem := Nat.add_sub_of_le ht_le_m
    have hd_eq : 160 + argsSize [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14] + 1 + d_post_p =
        169 + d_post_p := by
      have : argsSize [.reg 0, .reg 1, .reg 2, .reg 4, .reg 12, .reg 8, .reg 13, .reg 14] = 8 := rfl
      omega
    rw [show primeTarget hpd.Δ hpd.U₀.card = t from rfl, hm_eq, hd_eq] at hshift
    refine hshift.conseq (fun ρ' ds' h c H => ?_) (fun m' d' o ρ' ds' h c H => ?_)
    · obtain ⟨⟨hρ_eq, hds_eq⟩, Hmem⟩ := Assn.pure_mul_apply.mp H
      subst ρ'; subst ds'
      refine Assn.le_mul_gc _ h c ?_
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      refine ⟨h, Heap.empty, c, 0, Heap.disjoint_empty_right h, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
      unfold primeUFansPre
      refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
        (Assn.iSup_apply _ _ _).mpr ⟨scratch, ?_⟩⟩⟩
      have hpinv : d.G.PrimeInvK d.cCfg.κ α β ⟨χ, U, ∅⟩ := primeInvK_init hext.1 hUsep hlc
      dsimp only [hpd]
      rw [mul_assoc, mul_assoc]
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, by omega, hκ2Δ, hdeg, hUpos, hb_lo, hb_hi, hbw,
        by omega, by omega, hw2, hpinv, hcap_le⟩, ?_⟩
      simpa only [mul_assoc] using Hmem
    · obtain ⟨hd_le, H'⟩ := Assn.pure_mul_apply.mp H
      obtain ⟨hm_le, Hq⟩ := Assn.pure_mul_apply.mp H'
      obtain ⟨v, Hq⟩ := (Assn.iSup_apply _ _ _).mp Hq
      obtain ⟨⟨ho, hρ''⟩, Hbody⟩ := Assn.pure_mul_apply.mp Hq
      subst ho
      obtain ⟨h_p, h_1, c_p, c_1, _, rfl, rfl, Hp, ⟨h1e, hc1e⟩⟩ := Hbody
      subst h1e; subst hc1e
      simp only [Heap.union_empty, add_zero]
      unfold primeUFansPost at Hp
      obtain ⟨cH', Hp⟩ := (Assn.iSup_apply _ _ _).mp Hp
      obtain ⟨uH', Hp⟩ := (Assn.iSup_apply _ _ _).mp Hp
      obtain ⟨sH', Hp⟩ := (Assn.iSup_apply _ _ _).mp Hp
      obtain ⟨st', Hp⟩ := (Assn.iSup_apply _ _ _).mp Hp
      obtain ⟨idMap', Hp⟩ := (Assn.iSup_apply _ _ _).mp Hp
      obtain ⟨⟨hargs', hv0, hm_sub0, hinv', hcard', hUlo', hUhi', huncol', hpres_p⟩, Hmem'⟩ :=
        Assn.pure_mul_apply.mp Hp
      have hcH' : cH' = cH := (List.cons.inj hargs').1.symm
      have huH' : uH' = uH := (List.cons.inj (List.cons.inj hargs').2).1.symm
      have hsH' : sH' = scratch := (List.cons.inj (List.cons.inj (List.cons.inj hargs').2).2).1.symm
      subst cH'; subst uH'; subst sH'; subst hv0
      refine Assn.le_mul_gc _ h_p c_p ?_
      unfold outcomePostO
      refine Assn.pure_mul_apply.mpr ⟨⟨by omega, hd_le⟩, ?_⟩
      refine (Assn.iSup_apply _ _ _).mpr ⟨st', (Assn.iSup_apply _ _ _).mpr ⟨idMap', ?_⟩⟩
      exact Assn.pure_mul_apply.mpr ⟨⟨hinv', hcard', hUlo', hUhi', huncol'⟩,
        Assn.pure_mul_apply.mpr ⟨⟨hρ'', hpres_p⟩, Hmem'⟩⟩
  -- Chain Step 2 (`fPrime`) with Step 3 (`fActivate`)
  have hd_eq_p : 169 + d_post_p + 1 = d_rem - 211 := by
    have hbud : 650 ≤ colorRoundBudget cDel d.cCfg.m d.Δ i m_rem := by
      unfold colorRoundBudget
      have h1 : 1 ≤ d.Δ / 2 - i := by omega
      have h2 := Nat.mul_le_mul_right (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) h1
      rw [one_mul] at h2
      have h3 : 650 ≤ 2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650 := Nat.le_add_left _ _
      exact le_trans h3 (le_trans h2 (Nat.le_add_right _ _))
    dsimp only [d_post_p]; omega
  rw [← hd_eq_p]
  refine OTriBinom.seq hprime_shifted (fun m₂ d₂ => ?_) (fun _ _ _ _ _ _ _ h => by cases h)
  refine OTriBinom.pure_pre fun ⟨hm₂, hd₂⟩ => ?_
  rw [hm₂]
  refine OTriBinom.exists_pre fun st' => OTriBinom.exists_pre fun idMap' => ?_
  exact OTriBinom.pure_pre fun ⟨hinv', hcard', hUlo', hUhi', huncol'⟩ => by
      -- Step 3: `d := fActivate(cH, uH, scratch)`
      let ρ₂ : Regs := Function.update ρ₁ 6 0
      have hact_mAB : d.G.colorCount st'.coloring α + d.G.colorCount st'.coloring β ≤
          2 * d.cCfg.m / d.Δ := by
        have hsmall := hinv'.2.2.2.2.2.2
        have hΔmul : d.Δ * (d.G.colorCount st'.coloring α + d.G.colorCount st'.coloring β) ≤
            2 * d.cCfg.m := by
          have h1 := Nat.mul_le_mul_right (d.G.colorCount st'.coloring α + d.G.colorCount st'.coloring β) hΔκ
          rw [hE, Finset.card_range] at hsmall
          exact le_trans h1 hsmall
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hΔmul)
      let cAct : ℕ := (2600 + cDel) *
        (2 * (d.G.colorCount st'.coloring α + d.G.colorCount st'.coloring β) + 15 * st'.primed.card) + 120
      have hcAct_le : cAct + 4 + colorRoundBudget cDel d.cCfg.m d.Δ (i + 1) (m_rem - t) ≤ d₂ := by
        have hbud_drop :
            (2600 + cDel) * (2 * (2 * d.cCfg.m / d.Δ) + 15 * t) + 650 +
              colorRoundBudget cDel d.cCfg.m d.Δ (i + 1) (m_rem - t) ≤
            colorRoundBudget cDel d.cCfg.m d.Δ i m_rem := by
          unfold colorRoundBudget
          have hsub : d.Δ / 2 - i = (d.Δ / 2 - (i + 1)) + 1 := by omega
          have hL : (d.Δ / 2 - i) * (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) =
              (d.Δ / 2 - (i + 1)) * (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) +
              (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) := by
            rw [hsub, Nat.add_mul, one_mul]
          rw [hL]
          have hm_sub : 15 * (2600 + cDel) * m_rem =
              15 * (2600 + cDel) * (m_rem - t) + 15 * (2600 + cDel) * t := by
            rw [← Nat.mul_add, Nat.sub_add_cancel ht_le_m]
          rw [hm_sub]
          have hmul_eq : (2600 + cDel) * (2 * (2 * d.cCfg.m / d.Δ) + 15 * t) =
              2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 15 * (2600 + cDel) * t := by ring
          omega
        have hc_le : cAct ≤ (2600 + cDel) * (2 * (2 * d.cCfg.m / d.Δ) + 15 * t) + 120 := by
          dsimp only [cAct]
          rw [hcard']
          have := Nat.mul_le_mul_left (2600 + cDel) (show 2 * (d.G.colorCount st'.coloring α + d.G.colorCount st'.coloring β) + 15 * t ≤
            2 * (2 * d.cCfg.m / d.Δ) + 15 * t by omega)
          omega
        dsimp only [d_post_p] at hd₂
        omega
      let d_after_act : ℕ := d₂ - (cAct + 4)
      have hact_otri : OTri O w p
          (fun ρ' ds' => $ ((cAct + 4 : ℕ) : ℤ) *
            (⌜ρ' = ρ₂ ∧ DictPreservesTagGe2 ds ds'⌝ *
              (coloringDS w cH d.cCfg d.G st'.coloring ds' *
                uCompDS w uH d.cCfg d.uCfg d.G st'.coloring (st'.ufans.image UComponent.fan) idMap' ds' *
                sec8Scratch w scratch sCfg d.cCfg.m d.cCfg.n idMap' st'.primed)))
          (.call 6 fActivate [.reg 0, .reg 1, .reg 2])
          (fun o ρ' ds' => outcomePostO
            (fun ρ'' ds'' => ⌜ρ'' 11 = i⌝ *
              colorLoopInv w d cH uH scratch inPhi cDel ds₀ (i + 1) (m_rem - t) d_after_act
                (Function.update ρ'' 11 (i + 1)) ds'')
            (fun _ _ _ => ⊥) o ρ' ds') := by
        intro stA dsA ω hA hfA crA hpreA hdA hinA hokA hwA
        obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, HpreA⟩ := hpreA
        simp only [Heap.empty_union] at hdA hinA hokA ⊢
        obtain ⟨⟨hρA, hpres_p⟩, HmemA⟩ := Assn.pure_mul_apply.mp HpreA
        have hcA0 : c_r = 0 :=
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
            (zeroCredit_sec8Scratch _ _ _ _ _ _ _)) h_r c_r HmemA
        subst hcA0
        have hActCall := OTri.call (O := O) (w := w) (p := p) (f := fActivate) (r := 6)
          (args := [.reg 0, .reg 1, .reg 2]) hActivate
          (x := (d.cCfg, d.uCfg, sCfg, d.G, st', idMap', α, β)) (vs := [cH, uH, scratch])
          (ρ := ρ₂) (ds := dsA) (c := 4) (F := 1)
          (fun st' _ _ hρ' _ _ _ => by
            simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', ρ₂, ρ₁, hρ0, hρ1, hρ2])
        have hpre_act : (⌜stA.regs = ρ₂ ∧ dsA = dsA⌝ * $ (4 : ℤ) *
            (((activateUFansSpec w).withCost fun x _ =>
                let (_, _, _, G, st₀, _, α, β) := x
                (2600 + cDel) *
                  (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
                    15 * st₀.primed.card) + 120).pre
              (d.cCfg, d.uCfg, sCfg, d.G, st', idMap', α, β) [cH, uH, scratch] dsA * 1))
            h_r (4 + cAct) := by
          refine Assn.pure_credits_apply.mpr ⟨⟨hρA, rfl⟩, ?_⟩
          refine ⟨h_r, Heap.empty, cAct, 0, Heap.disjoint_empty_right _, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
          simp only [OSpec.withCost, activateUFansSpec]
          refine ⟨h_r, Heap.empty, 0, cAct, Heap.disjoint_empty_right _, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
          refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
            (Assn.iSup_apply _ _ _).mpr ⟨scratch, ?_⟩⟩⟩
          simpa only [mul_assoc] using Assn.pure_mul_apply.mpr
            ⟨⟨trivial, hinv'.2.2.2.1, hinv'.2.2.2.2.1, hinv'.2.2.2.2.2.1, hw2⟩,
              by simpa only [mul_assoc] using HmemA⟩
        obtain ⟨oA, stB, dsB, kA, hB, cB, hrA, hqA, hdB, hinB, hokB, hkA⟩ :=
          hActCall stA dsA ω h_r hfA (4 + cAct) hpre_act hdA hinA hokA hwA
        obtain ⟨hBa, hBg, cBa, cBg, hdBag, rfl, rfl, hqBa, hcBg⟩ := hqA
        obtain ⟨vA, hqAv⟩ := (Assn.iSup_apply _ _ _).mp hqBa
        obtain ⟨⟨hoA, hregsB⟩, hqAb⟩ := Assn.pure_credits_apply.mp hqAv
        rcases hoA with rfl
        obtain ⟨hBp, hB1, cBp, cB1, hdBp1, rfl, hcBa_eq, HBp, ⟨hB1e, hcB1e⟩⟩ := hqAb
        subst hB1e; subst hcB1e
        simp only [Heap.union_empty, add_zero] at hdBag hdB hinB hokB hcBa_eq ⊢
        obtain ⟨cH', HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨uH', HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨sH', HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨χ', HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨U', HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨C_act, HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨idMap'', HBp⟩ := (Assn.iSup_apply _ _ _).mp HBp
        obtain ⟨⟨hargsB, hvA0, hext_act, hCact_sub, hΦlo_act, hUlo_act, hUhi_act, hU'_sep, hpres_a⟩, HmemB'⟩ :=
          Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using HBp)
        have HmemB : (coloringDS w cH' d.cCfg d.G χ' dsB *
            uCompDS w uH' d.cCfg d.uCfg d.G χ' (U'.image UComponent.fan) idMap'' dsB *
            sec8Scratch w sH' sCfg d.cCfg.m d.cCfg.n idMap'' ∅) hBp cBp := by
          simpa only [mul_assoc] using HmemB'
        have hcH' : cH' = cH := (List.cons.inj hargsB).1.symm
        have huH' : uH' = uH := (List.cons.inj (List.cons.inj hargsB).2).1.symm
        have hsH' : sH' = scratch := (List.cons.inj (List.cons.inj (List.cons.inj hargsB).2).2).1.symm
        subst cH'; subst uH'; subst sH'; subst hvA0
        have hcBp0 : cBp = 0 :=
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
            (zeroCredit_sec8Scratch _ _ _ _ _ _ _)) hBp cBp HmemB
        subst hcBp0
        have hcBg0 : 0 ≤ cBg := hcBg
        have hkA_le : kA ≤ cAct + 4 := by
          have : argsSize [.reg 0, .reg 1, .reg 2] = 3 := rfl
          omega
        -- Combine `ExtendsTo` across `Prime-U-Fans` (same `uncolored`) and `Activate-U-Fans`
        have hCact_sub_χ : C_act ⊆ d.G.uncolored χ := by rwa [← huncol']
        have hCact_sub_χ₀ : C_act ⊆ d.G.uncolored d.χ₀ := fun e he =>
          (Finset.mem_sdiff.mp (hext.uncolored_subset (hCact_sub_χ he))).1
        have hdisj_C : Disjoint C C_act := Finset.disjoint_left.mpr fun e heC heAct =>
          hext.2.1 e heC (EdgeGraph.mem_uncolored.mp (hCact_sub_χ heAct)).2
        have hCunion_card : (C ∪ C_act).card = C.card + C_act.card :=
          Finset.card_union_of_disjoint hdisj_C
        have hext_prime : d.G.ExtendsTo d.cCfg.κ d.χ₀ st'.coloring C := by
          refine ⟨hinv'.2.2.2.1, fun e heC => ?_, fun e heG hcol => ?_⟩
          · intro hnone
            have heG : e ∈ d.G.edges := (EdgeGraph.mem_uncolored.mp (hCsub heC)).1
            have : e ∈ d.G.uncolored st'.coloring := EdgeGraph.mem_uncolored.mpr ⟨heG, hnone⟩
            rw [huncol'] at this
            exact hext.2.1 e heC (EdgeGraph.mem_uncolored.mp this).2
          · intro hnone
            have : e ∈ d.G.uncolored st'.coloring := EdgeGraph.mem_uncolored.mpr ⟨heG, hnone⟩
            rw [huncol'] at this
            exact hext.2.2 e heG hcol (EdgeGraph.mem_uncolored.mp this).2
        have hext_tot : d.G.ExtendsTo d.cCfg.κ d.χ₀ χ' (C ∪ C_act) :=
          hext_prime.trans (fun e he => (EdgeGraph.mem_uncolored.mp (hCsub he)).1) hext_act
        have hCtot_sub : C ∪ C_act ⊆ d.G.uncolored d.χ₀ := Finset.union_subset hCsub hCact_sub_χ₀
        obtain ⟨sSmall', sLarge', hss_eq, hsm', hlg', hcol', hU5', hlow'⟩ :=
          hround_upd U'.card C_act.card (by omega) (by omega) (by omega)
        refine ⟨.normal, stB, dsB, kA, hBp.union hBg, 0, hrA, ?_, hdB, hinB, hokB, by omega⟩
        refine ⟨hBp, hBg, 0, 0, hdBag, rfl, rfl, ?_, le_rfl⟩
        unfold outcomePostO
        refine Assn.pure_mul_apply.mpr ⟨by simp [hregsB, ρ₂, ρ₁, hρ11], ?_⟩
        unfold colorLoopInv
        refine (Assn.iSup_apply _ _ _).mpr ⟨χ', (Assn.iSup_apply _ _ _).mpr ⟨U',
          (Assn.iSup_apply _ _ _).mpr ⟨idMap'', (Assn.iSup_apply _ _ _).mpr ⟨C ∪ C_act,
          (Assn.iSup_apply _ _ _).mpr ⟨sSmall', (Assn.iSup_apply _ _ _).mpr ⟨sLarge', ?_⟩⟩⟩⟩⟩⟩
        refine Assn.pure_mul_apply.mpr ⟨?_, HmemB⟩
        refine ⟨by simp [hregsB, ρ₂, ρ₁, hρ0],
          by simp [hregsB, ρ₂, ρ₁, hρ1],
          by simp [hregsB, ρ₂, ρ₁, hρ2],
          by simp [hregsB, ρ₂, ρ₁, hρ3],
          by simp [hregsB, ρ₂, ρ₁, hρ4],
          by simp [hregsB, ρ₂, ρ₁, hρ5],
          by simp [hregsB, ρ₂, ρ₁, hρ7],
          by simp [hregsB, ρ₂, ρ₁, hρ8, b],
          by simp [hregsB, ρ₂, ρ₁, hρ9],
          by simp [hregsB, ρ₂, ρ₁, hρ10],
          by simp,
          by omega, by omega, hsm', hlg', by omega, hU5', fun _ => hlow', by omega,
          by dsimp only [d_after_act]; omega, hext_tot, hCtot_sub, hU'_sep,
          hpres.trans (hpres_p.trans hpres_a)⟩
      have hact_post_zc : ∀ (o : Outcome) (ρ' : Regs) (ds' : DictState),
          Assn.ZeroCredit (outcomePostO
            (fun ρ'' ds'' => ⌜ρ'' 11 = i⌝ *
              colorLoopInv w d cH uH scratch inPhi cDel ds₀ (i + 1) (m_rem - t) d_after_act
                (Function.update ρ'' 11 (i + 1)) ds'')
            (fun _ _ _ => ⊥) o ρ' ds') := by
        intro o ρ' ds'
        cases o with
        | normal =>
          exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
            (colorLoopInv_zeroCredit _ _ _ _ _ _ _ _ _ _ _ _ _)
        | returned _ => intro _ _ h; cases h
      have hact_binom :=
        (otriBinom_add_m
          (OTriBinom.of_otri (C := C_raw) (pEff := primePEff) (m₀ := 0) le_rfl hact_otri hact_post_zc)
          (m_rem - t)).add_d d_after_act
      have hd2_eq : cAct + 4 + d_after_act = d₂ := by dsimp only [d_after_act]; omega
      rw [zero_add, hd2_eq] at hact_binom
      refine hact_binom.conseq (fun ρ' ds' h c H => Assn.le_mul_gc _ h c H)
        (fun m' d' o ρ' ds' h c H => ?_)
      obtain ⟨hd_le', H'⟩ := Assn.pure_mul_apply.mp H
      obtain ⟨hm_le', H''⟩ := Assn.pure_mul_apply.mp H'
      obtain ⟨⟨hm0, hd0⟩, Hq⟩ := Assn.pure_mul_apply.mp H''
      have hm'_eq : m' = m_rem - t := by omega
      have hd'_eq : d' = d_after_act := by omega
      rw [hm'_eq, hd'_eq]
      exact Assn.le_mul_gc _ h c Hq

/-- Helper: `OTriBinom` for the `for i in 0 .. rounds` loop of `colorUFansProg`. -/
private theorem colorUFansLoop_otriBinom {w : ℕ} {dp : RDictProcs} {p : Program}
    {fFanCount fColLeast fPrime fActivate cDel capMax : ℕ}
    (isPriv : ℕ → Bool)
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hColLeast : OMeets (rdictOracle w dp isPriv) w p fColLeast
      (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState))
    (hPrime : OMeetsBinom (rdictOracle w dp isPriv) w p fPrime
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160))
    (hActivate : OMeets (rdictOracle w dp isPriv) w p fActivate
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + cDel) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120))
    {d : ColorUFansCallData} {cH uH scratch inPhi : ℕ} {ds₀ : DictState}
    (hΔ2 : 2 ≤ d.Δ) (hΔκ : d.Δ ≤ d.cCfg.κ) (hκ2Δ : d.cCfg.κ ≤ 2 * d.Δ)
    (hdeg : ∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) (hlam1 : 1 ≤ d.U₀.card)
    (hE : d.G.edges = Finset.range d.cCfg.m)
    (h128 : 128 * d.cCfg.m + 48 * d.Δ < 2 ^ w) (hw15 : 15 < 2 ^ w)
    (hcapMax : 256 * d.cCfg.m / d.U₀.card ≤ capMax)
    (d_init : ℕ) :
    let O := rdictOracle w dp isPriv
    OTriBinom O w p (5360 * capMax + 7 * cDel + 4760) primePEff d.U₀.card
      (d_init + (d.Δ / 2) * 9 + 7)
      (fun ρ ds => colorLoopInv w d cH uH scratch inPhi cDel ds₀ 0 d.U₀.card d_init
        (Function.update ρ 11 0) ds)
      (forRange 11 (.const 0) (.reg 9) (colorRoundBodyStmt fFanCount fColLeast fPrime fActivate))
      (fun m' d' o ρ ds => outcomePostO
        (fun ρ' ds' => colorLoopInv w d cH uH scratch inPhi cDel ds₀ (d.Δ / 2) m' d' ρ' ds')
        (fun _ _ _ => ⊥) o ρ ds) := by
  intro O
  set C_raw := 5360 * capMax + 7 * cDel + 4760
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hrounds_lt : d.Δ / 2 < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hfor := OTriBinom.forRange (O := O) (w := w) (p := p) (C := C_raw) (pEff := primePEff)
    (r := 11) (lo := .const 0) (hi := .reg 9)
    (body := colorRoundBodyStmt fFanCount fColLeast fPrime fActivate)
    (i₀ := 0) (n := d.Δ / 2) (m := d.U₀.card) (d := d_init)
    hw1 (Nat.zero_le _) hrounds_lt
    (fun ρ ds => colorLoopInv w d cH uH scratch inPhi cDel ds₀ 0 d.U₀.card d_init
      (Function.update ρ 11 0) ds)
    (colorLoopInv w d cH uH scratch inPhi cDel ds₀)
    (Q_ret := fun _ _ _ _ _ => ⊥)
    (fun ρ ds st _ _ hρ _ _ _ => by simp [Expr.evalOut, show 0 < 2 ^ w by omega])
    (fun ρ ds => le_rfl)
    (fun i _ m_cur d_cur ρ ds h c H => by
      unfold colorLoopInv at H
      obtain ⟨χ, H⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨U, H⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨idMap, H⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨C, H⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨sSmall, H⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨sLarge, H⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨hpure, Hmem⟩ := Assn.pure_mul_apply.mp H
      refine Assn.pure_mul_apply.mpr ⟨hpure.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      unfold colorLoopInv
      refine (Assn.iSup_apply _ _ _).mpr ⟨χ, (Assn.iSup_apply _ _ _).mpr ⟨U,
        (Assn.iSup_apply _ _ _).mpr ⟨idMap, (Assn.iSup_apply _ _ _).mpr ⟨C,
        (Assn.iSup_apply _ _ _).mpr ⟨sSmall, (Assn.iSup_apply _ _ _).mpr ⟨sLarge, ?_⟩⟩⟩⟩⟩⟩
      exact Assn.pure_mul_apply.mpr ⟨hpure, Hmem⟩)
    (fun i _ m_cur d_cur ρ ds st h c hρ hH _ _ => by
      obtain ⟨h', _, c', _, _, _, _, hH, _⟩ := hH
      unfold colorLoopInv at hH
      obtain ⟨_, hH⟩ := (Assn.iSup_apply _ _ _).mp hH
      obtain ⟨_, hH⟩ := (Assn.iSup_apply _ _ _).mp hH
      obtain ⟨_, hH⟩ := (Assn.iSup_apply _ _ _).mp hH
      obtain ⟨_, hH⟩ := (Assn.iSup_apply _ _ _).mp hH
      obtain ⟨_, hH⟩ := (Assn.iSup_apply _ _ _).mp hH
      obtain ⟨_, hH⟩ := (Assn.iSup_apply _ _ _).mp hH
      obtain ⟨hpure, _⟩ := Assn.pure_mul_apply.mp hH
      simp [Expr.evalOut, hρ, hpure.2.2.2.2.2.2.2.2.1])
    (fun i _ m_cur d_cur ρ ds => colorLoopInv_zeroCredit w d cH uH scratch inPhi cDel ds₀ i m_cur d_cur ρ ds)
    (fun i hi m_cur d_cur ρ ds => by
      -- Unpack `colorLoopInv` existential witnesses via `exists_pre` + `pure_pre`
      let P_unp : Regs → DictState → Assn := fun ρ' ds' =>
        ⨆ (χ : ℕ → Option ℕ) (U : Finset (UFan ℕ ℕ)) (idMap : ℕ → Option (UComponent ℕ ℕ))
          (C : Finset ℕ) (sSmall : ℕ) (sLarge : ℕ),
          ⌜ρ 0 = cH ∧ ρ 1 = uH ∧ ρ 2 = scratch ∧ ρ 3 = inPhi ∧
            ρ 4 = d.Δ ∧ ρ 5 = d.cCfg.m ∧ ρ 7 = d.U₀.card ∧
            ρ 8 = 2 ^ Nat.clog 2 d.U₀.card - 1 ∧ ρ 9 = d.Δ / 2 ∧ ρ 10 = scratch + 22 ∧
            ρ 11 = i ∧ i ≤ d.Δ / 2 ∧ U.card ≤ d.U₀.card ∧
            sSmall + U.card ≤ d.U₀.card ∧ 24 * d.Δ * sLarge ≤ i * d.U₀.card ∧
            sSmall + sLarge + m_cur = d.U₀.card ∧
            d.U₀.card - 5 * (sSmall + sLarge) ≤ U.card ∧
            (d.U₀.card ≤ 2 * U.card → i * d.U₀.card ≤ 96 * d.Δ * (sSmall + sLarge)) ∧
            sSmall + sLarge ≤ 3 * C.card ∧
            colorRoundBudget cDel d.cCfg.m d.Δ i m_cur ≤ d_cur ∧
            d.G.ExtendsTo d.cCfg.κ d.χ₀ χ C ∧ C ⊆ d.G.uncolored d.χ₀ ∧
            d.G.IsSeparableUFans d.cCfg.κ χ U ∧
            DictPreservesTagGe2 ds₀ ds⌝ *
          (⌜ρ' = ρ ∧ ds' = ds⌝ *
            (coloringDS w cH d.cCfg d.G χ ds *
              uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
              sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅))
      refine OTriBinom.mono_pre (P := P_unp)
        (by
          refine OTriBinom.exists_pre fun χ => OTriBinom.exists_pre fun U =>
            OTriBinom.exists_pre fun idMap => OTriBinom.exists_pre fun C =>
            OTriBinom.exists_pre fun sSmall => OTriBinom.exists_pre fun sLarge =>
            OTriBinom.pure_pre
              fun ⟨hρ0, hρ1, hρ2, hρ3, hρ4, hρ5, hρ7, hρ8, hρ9, hρ10, hρ11,
                _, hUle, hsm, hlg, hsum, hU5, hlow, hcol, hd_cur, hext, hCsub, hUsep, hpres⟩ => ?_
          have hbud_ge : 650 ≤ colorRoundBudget cDel d.cCfg.m d.Δ i m_cur := by
            unfold colorRoundBudget
            have h1 : 1 ≤ d.Δ / 2 - i := by omega
            have h2 := Nat.mul_le_mul_right (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) h1
            rw [one_mul] at h2
            have h3 : 650 ≤ 2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650 := Nat.le_add_left _ _
            exact le_trans h3 (le_trans h2 (Nat.le_add_right _ _))
          -- Step A: `curLam := fFanCount(uH)` (`32` steps)
          let d_after_fc : ℕ := d_cur - 33
          have hfc_otri : OTri O w p
              (fun ρ' ds' => $ (32 : ℤ) *
                (⌜ρ' = ρ ∧ ds' = ds⌝ *
                  (coloringDS w cH d.cCfg d.G χ ds *
                    uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅)))
              (.call 12 fFanCount [.reg 1])
              (fun o ρ' ds' => outcomePostO
                (fun ρ'' ds'' =>
                  ⌜ρ'' = Function.update ρ 12 U.card ∧ ds'' = ds⌝ *
                  (coloringDS w cH d.cCfg d.G χ ds *
                    uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅))
                (fun _ _ _ => ⊥) o ρ' ds') := by
            intro stF dsF ω hF hfF crF hpreF hdF hinF hokF hwF
            obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, HpreF⟩ := hpreF
            simp only [Heap.empty_union] at hdF hinF hokF ⊢
            obtain ⟨⟨hρF, hdsF⟩, HmemF⟩ := Assn.pure_mul_apply.mp HpreF
            subst dsF
            obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, H12, H3⟩ := HmemF
            obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2⟩ := H12
            have hc1 : c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h1 c1 H1
            have hc2 : c2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h2 c2 H2
            have hc3 : c3 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h3 c3 H3
            subst hc1; subst hc2; subst hc3
            have hd_swap : h2.Disjoint (h1.union h3) :=
              Heap.disjoint_union_right.mpr ⟨hd12.symm, (Heap.disjoint_union_left.mp hd12_3).2⟩
            have hswap : (h1.union h2).union h3 = h2.union (h1.union h3) := by
              rw [Heap.union_comm hd12, Heap.union_assoc]
            have hFC := OTri.call (O := O) (w := w) (p := p) (f := fFanCount) (r := 12)
              (args := [.reg 1]) hFanCount
              (x := (d.cCfg, d.uCfg, d.G, χ, U.image UComponent.fan, idMap, ds))
              (vs := [uH]) (ρ := ρ) (ds := ds) (c := 2)
              (F := coloringDS w cH d.cCfg d.G χ ds *
                sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅)
              (fun st' _ _ hρ' _ _ _ => by simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', hρ1])
            have hpre_fc : (⌜stF.regs = ρ ∧ ds = ds⌝ * $ (2 : ℤ) *
                ((((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState).pre
                  (d.cCfg, d.uCfg, d.G, χ, U.image UComponent.fan, idMap, ds) [uH] ds *
                  (coloringDS w cH d.cCfg d.G χ ds *
                    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅)))
                (h2.union (h1.union h3)) 32 := by
              refine Assn.pure_credits_apply.mpr ⟨⟨hρF, rfl⟩, ?_⟩
              refine ⟨h2, h1.union h3, 30, 0, hd_swap, rfl, by omega, ?_,
                ⟨h1, h3, 0, 0, (Heap.disjoint_union_left.mp hd12_3).1, rfl, rfl, H1, H3⟩⟩
              simp only [Spec.toOSpec, Spec.withCost, uFanCountSpec]
              exact ⟨h2, Heap.empty, 0, 30, Heap.disjoint_empty_right _, by simp, by omega,
                (Assn.iSup_apply _ _ _).mpr ⟨uH, Assn.pure_mul_apply.mpr ⟨rfl, H2⟩⟩, ⟨rfl, rfl⟩⟩
            rw [hswap] at hdF hinF hokF
            obtain ⟨oF, stG, dsG, kF, hG, cG, hrF, hqF, hdG, hinG, hokG, hkF⟩ :=
              hFC stF ds ω (h2.union (h1.union h3)) hfF 32 hpre_fc hdF hinF hokF hwF
            obtain ⟨hGa, hGg, cGa, cGg, hdGag, rfl, rfl, hqGa, hcGg⟩ := hqF
            obtain ⟨vF, hqFv⟩ := (Assn.iSup_apply _ _ _).mp hqGa
            obtain ⟨⟨hoF, hregsG⟩, hqFb⟩ := Assn.pure_credits_apply.mp hqFv
            rcases hoF with rfl
            obtain ⟨hGu, hGcs, cGu, cGcs, hdGucs, rfl, hcGa_eq, HGu, HGcs⟩ := hqFb
            obtain ⟨hdsG, HGu'⟩ := Assn.pure_mul_apply.mp HGu
            subst dsG
            obtain ⟨uH', HGu'⟩ := (Assn.iSup_apply _ _ _).mp HGu'
            obtain ⟨⟨huH_eq, _, hvF_card⟩, HucG⟩ := Assn.pure_mul_apply.mp HGu'
            have huH' : uH' = uH := (List.cons.inj huH_eq).1.symm
            subst uH'
            have hvF_eq : vF = U.card := by
              rw [hvF_card]
              have hfilt : (U.image UComponent.fan).filter (fun g => isFanComp g = true) =
                  U.image UComponent.fan :=
                Finset.filter_true_of_mem fun g hg => by obtain ⟨f', _, rfl⟩ := Finset.mem_image.mp hg; rfl
              rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => UComponent.fan.inj h)]
            subst hvF_eq
            obtain ⟨hGc, hGs, cGc, cGs, hdGcs, rfl, rfl, HGc, HGs⟩ := HGcs
            have hcGu : cGu = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ hGu cGu HucG
            have hcGc : cGc = 0 := zeroCredit_coloringDS _ _ _ _ _ _ hGc cGc HGc
            have hcGs : cGs = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ hGs cGs HGs
            subst hcGu; subst hcGc; subst hcGs
            have hcGg0 : 0 ≤ cGg := hcGg
            have hkF_le : kF ≤ 32 := by have : argsSize [.reg 1] = 1 := rfl; omega
            have hd_cuG : hGc.Disjoint hGu := (Heap.disjoint_union_right.mp hdGucs).1.symm
            have hd_usG : hGu.Disjoint hGs := (Heap.disjoint_union_right.mp hdGucs).2
            have hd_cusG : (hGc.union hGu).Disjoint hGs := Heap.disjoint_union_left.mpr ⟨hdGcs, hd_usG⟩
            have hre_eq : hGu.union (hGc.union hGs) = (hGc.union hGu).union hGs := by
              rw [Heap.union_comm hd_cuG, Heap.union_assoc]
            refine ⟨.normal, stG, ds, kF, ((hGc.union hGu).union hGs).union hGg, 0, hrF, ?_,
              by rwa [← hre_eq], by rwa [← hre_eq], by rwa [← hre_eq], by omega⟩
            refine ⟨(hGc.union hGu).union hGs, hGg, 0, 0, by rwa [← hre_eq], rfl, rfl, ?_, le_rfl⟩
            unfold outcomePostO
            exact Assn.pure_mul_apply.mpr ⟨⟨hregsG, rfl⟩,
              ⟨hGc.union hGu, hGs, 0, 0, hd_cusG, rfl, rfl,
                ⟨hGc, hGu, 0, 0, hd_cuG, rfl, rfl, HGc, HucG⟩, HGs⟩⟩
          have hfc_zc : ∀ (o : Outcome) (ρ' : Regs) (ds' : DictState),
              Assn.ZeroCredit (outcomePostO
                (fun ρ'' ds'' => ⌜ρ'' = Function.update ρ 12 U.card ∧ ds'' = ds⌝ *
                  (coloringDS w cH d.cCfg d.G χ ds *
                    uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅))
                (fun _ _ _ => ⊥) o ρ' ds') := by
            intro o ρ' ds'
            cases o with
            | normal =>
              exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
                  (zeroCredit_sec8Scratch _ _ _ _ _ _ _))
            | returned _ => intro _ _ h; cases h
          have hfc_binom :=
            (otriBinom_add_m
              (OTriBinom.of_otri (C := C_raw) (pEff := primePEff) (m₀ := 0) le_rfl hfc_otri hfc_zc)
              m_cur).add_d d_after_fc
          have hd_fc_eq : 32 + d_after_fc + 1 = d_cur := by dsimp only [d_after_fc]; omega
          rw [zero_add] at hfc_binom
          rw [← hd_fc_eq]
          have hfc_binom' :
              OTriBinom O w p C_raw primePEff m_cur (32 + d_after_fc)
                (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ *
                  (coloringDS w cH d.cCfg d.G χ ds *
                    uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅))
                (.call 12 fFanCount [.reg 1])
                (fun m' d' o ρ' ds' => outcomePostO
                  (fun ρ'' ds'' => ⌜m' = m_cur ∧ d' = d_after_fc⌝ *
                    (⌜ρ'' = Function.update ρ 12 U.card ∧ ds'' = ds⌝ *
                      (coloringDS w cH d.cCfg d.G χ ds *
                        uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                        sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅)))
                  (fun _ _ _ => ⊥) o ρ' ds') := by
            refine hfc_binom.mono_post fun m' d' o ρ' ds' h c H => ?_
            obtain ⟨hd', H1⟩ := Assn.pure_mul_apply.mp H
            obtain ⟨hm', H2⟩ := Assn.pure_mul_apply.mp H1
            obtain ⟨⟨hm0, hd0⟩, Hq⟩ := Assn.pure_mul_apply.mp H2
            refine Assn.le_mul_gc _ h c ?_
            cases o with
            | returned _ => cases Hq
            | normal => exact Assn.pure_mul_apply.mpr ⟨⟨by omega, by omega⟩, Hq⟩
          refine OTriBinom.seq hfc_binom' (fun m₁ d₁ => ?_) (fun _ _ _ _ _ _ _ h => by cases h)
          refine OTriBinom.pure_pre fun ⟨hm₁, hd₁⟩ => ?_
          rw [hm₁, hd₁]
          -- Step B: `if 2 * curLam < lam0 { d := 0 } else { colorActiveStmt }`
          let ρ_fc : Regs := Function.update ρ 12 U.card
          have h2U_lt : 2 * U.card < 2 ^ w := by
            have := two_mul_card_le_edges_of_separableUFans hUsep hE
            omega
          let vCond : ℕ := if 2 * U.card < d.U₀.card then 1 else 0
          have hguard_sz : (Expr.bin .lt (.bin .mul (.const 2) (.reg 12)) (.reg 7)).size = 5 := rfl
          have hd_cond_eq : (d_after_fc - 6) + ((Expr.bin .lt (.bin .mul (.const 2) (.reg 12)) (.reg 7)).size + 1) =
              d_after_fc := by
            rw [hguard_sz]; dsimp only [d_after_fc]; omega
          rw [← hd_cond_eq]
          refine OTriBinom.cond (v := vCond)
            (fun ρ' ds' st _ _ hρ' hH _ _ => by
              obtain ⟨_, _, _, _, _, _, _, hH, _⟩ := hH
              obtain ⟨⟨rfl, _⟩, _⟩ := Assn.pure_mul_apply.mp hH
              simp only [Expr.evalOut, BinOp.eval, hρ', Function.update_self,
                Function.update_of_ne (by decide : (7 : ℕ) ≠ 12), hρ7, hw2, h2U_lt, ↓reduceIte]
              by_cases hc : 2 * U.card < d.U₀.card
              · simp [hc, hw1, vCond]
              · simp [hc, show 0 < 2 ^ w by omega, vCond])
            (fun hv_ne => ?_) (fun hv_eq => ?_)
          · -- Inactive round (`2 * U.card < d.U₀.card`): execute `d := 0` (`2` steps)
            have hlt : 2 * U.card < d.U₀.card := by dsimp only [vCond] at hv_ne; split_ifs at hv_ne <;> omega
            let d_inact : ℕ := (d_after_fc - 6) - 2
            have hinact_otri : OTri O w p
                (fun ρ' ds' => $ (2 : ℤ) *
                  (⌜ρ' = ρ_fc ∧ ds' = ds⌝ *
                    (coloringDS w cH d.cCfg d.G χ ds *
                      uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds *
                      sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi d.cCfg.m) d.cCfg.m d.cCfg.n idMap ∅)))
                (.assign 6 (.const 0))
                (fun o ρ' ds' => outcomePostO
                  (fun ρ'' ds'' => ⌜ρ'' 11 = i⌝ *
                    colorLoopInv w d cH uH scratch inPhi cDel ds₀ (i + 1) m_cur d_inact
                      (Function.update ρ'' 11 (i + 1)) ds'')
                  (fun _ _ _ => ⊥) o ρ' ds') := by
              intro stI dsI ω hI hfI crI hpreI hdI hinI hokI hwI
              obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, HpreI⟩ := hpreI
              simp only [Heap.empty_union] at hdI hinI hokI ⊢
              obtain ⟨⟨hρI, hdsI⟩, HmemI⟩ := Assn.pure_mul_apply.mp HpreI
              subst dsI
              have hcI0 : c_r = 0 :=
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
                  (zeroCredit_sec8Scratch _ _ _ _ _ _ _)) h_r c_r HmemI
              subst hcI0
              let stJ : State := { stI with regs := Function.update stI.regs 6 0 }
              have hrJ : RunsO O w p ω (.assign 6 (.const 0)) stI ds .normal stJ ds 2 :=
                runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega],
                  rfl, rfl, rfl, by simp [Expr.size]⟩
              have hbud_inact : colorRoundBudget cDel d.cCfg.m d.Δ (i + 1) m_cur ≤ d_inact := by
                have hdrop : 650 + colorRoundBudget cDel d.cCfg.m d.Δ (i + 1) m_cur ≤
                    colorRoundBudget cDel d.cCfg.m d.Δ i m_cur := by
                  unfold colorRoundBudget
                  have hsub : d.Δ / 2 - i = (d.Δ / 2 - (i + 1)) + 1 := by omega
                  rw [hsub, Nat.add_mul, one_mul]; omega
                dsimp only [d_inact, d_after_fc]; omega
              refine ⟨.normal, stJ, ds, 2, h_r, 0, hrJ, ?_, hdI, hinI, hokI, by omega⟩
              refine Assn.le_mul_gc _ h_r 0 ?_
              unfold outcomePostO
              refine Assn.pure_mul_apply.mpr ⟨by simp [stJ, hρI, ρ_fc, hρ11], ?_⟩
              unfold colorLoopInv
              refine (Assn.iSup_apply _ _ _).mpr ⟨χ, (Assn.iSup_apply _ _ _).mpr ⟨U,
                (Assn.iSup_apply _ _ _).mpr ⟨idMap, (Assn.iSup_apply _ _ _).mpr ⟨C,
                (Assn.iSup_apply _ _ _).mpr ⟨sSmall, (Assn.iSup_apply _ _ _).mpr ⟨sLarge, ?_⟩⟩⟩⟩⟩⟩
              refine Assn.pure_mul_apply.mpr ⟨?_, HmemI⟩
              refine ⟨by simp [stJ, hρI, ρ_fc, hρ0],
                by simp [stJ, hρI, ρ_fc, hρ1],
                by simp [stJ, hρI, ρ_fc, hρ2],
                by simp [stJ, hρI, ρ_fc, hρ3],
                by simp [stJ, hρI, ρ_fc, hρ4],
                by simp [stJ, hρI, ρ_fc, hρ5],
                by simp [stJ, hρI, ρ_fc, hρ7],
                by simp [stJ, hρI, ρ_fc, hρ8],
                by simp [stJ, hρI, ρ_fc, hρ9],
                by simp [stJ, hρI, ρ_fc, hρ10],
                by simp,
                by omega, hUle, hsm,
                by
                  have hmul1 : (i + 1) * d.U₀.card = i * d.U₀.card + d.U₀.card := by ring
                  omega,
                hsum, hU5, fun hge => absurd hge (by omega), hcol, hbud_inact, hext, hCsub, hUsep, hpres⟩
            have hinact_zc : ∀ (o : Outcome) (ρ' : Regs) (ds' : DictState),
                Assn.ZeroCredit (outcomePostO
                  (fun ρ'' ds'' => ⌜ρ'' 11 = i⌝ *
                    colorLoopInv w d cH uH scratch inPhi cDel ds₀ (i + 1) m_cur d_inact
                      (Function.update ρ'' 11 (i + 1)) ds'')
                  (fun _ _ _ => ⊥) o ρ' ds') := by
              intro o ρ' ds'
              cases o with
              | normal =>
                exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
                  (colorLoopInv_zeroCredit _ _ _ _ _ _ _ _ _ _ _ _ _)
              | returned _ => intro _ _ h; cases h
            have hinact_b :=
              (otriBinom_add_m
                (OTriBinom.of_otri (C := C_raw) (pEff := primePEff) (m₀ := 0) le_rfl hinact_otri hinact_zc)
                m_cur).add_d d_inact
            have hd_in_eq : 2 + d_inact = d_after_fc - 6 := by
              dsimp only [d_inact, d_after_fc]; omega
            rw [zero_add, hd_in_eq] at hinact_b
            refine hinact_b.mono_post fun m' d' o ρ' ds' h c H => ?_
            obtain ⟨hd', H1⟩ := Assn.pure_mul_apply.mp H
            obtain ⟨hm', H2⟩ := Assn.pure_mul_apply.mp H1
            obtain ⟨⟨hm0, hd0⟩, Hq⟩ := Assn.pure_mul_apply.mp H2
            have hm'_eq : m' = m_cur := by omega
            have hd'_eq : d' = d_inact := by omega
            subst hm'_eq; subst hd'_eq
            exact Assn.le_mul_gc _ h c Hq
          · -- Active round (`d.U₀.card ≤ 2 * U.card`): delegate to `colorActiveBody_otriBinom`
            have hhalf : d.U₀.card ≤ 2 * U.card := by
              dsimp only [vCond] at hv_eq; split_ifs at hv_eq; omega
            exact colorActiveBody_otriBinom isPriv hColLeast hPrime hActivate
              hΔ2 hΔκ hκ2Δ hdeg hlam1 hE h128 hw15 hcapMax hi hhalf
              (by simp [hρ0]) (by simp [hρ1]) (by simp [hρ2])
              (by simp [hρ3]) (by simp [hρ4]) (by simp [hρ5])
              (by simp [hρ7]) (by simp [hρ8]) (by simp [hρ9])
              (by simp [hρ10]) (by simp [hρ11]) (by simp)
              hUle hsm hlg hsum hU5 (hlow hhalf) hcol
              (by dsimp only [d_after_fc]; omega) hext hCsub hUsep hpres)
        (fun ρ' ds' h c H => by
          obtain ⟨⟨rfl, rfl⟩, Hinv⟩ := Assn.pure_mul_apply.mp H
          unfold colorLoopInv at Hinv
          obtain ⟨χ, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
          obtain ⟨U, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
          obtain ⟨idMap, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
          obtain ⟨C, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
          obtain ⟨sSmall, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
          obtain ⟨sLarge, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
          obtain ⟨hpure, Hmem⟩ := Assn.pure_mul_apply.mp Hinv
          refine (Assn.iSup_apply _ _ _).mpr ⟨χ, (Assn.iSup_apply _ _ _).mpr ⟨U,
            (Assn.iSup_apply _ _ _).mpr ⟨idMap, (Assn.iSup_apply _ _ _).mpr ⟨C,
            (Assn.iSup_apply _ _ _).mpr ⟨sSmall, (Assn.iSup_apply _ _ _).mpr ⟨sLarge, ?_⟩⟩⟩⟩⟩⟩
          exact Assn.pure_mul_apply.mpr ⟨hpure, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Hmem⟩⟩))
  have hfor_d : d_init + (d.Δ / 2 - 0) * ((Expr.reg 9).size + 8) + ((Expr.reg 9).size + 3) +
      ((Expr.const 0).size + 1) + 1 = d_init + (d.Δ / 2) * 9 + 7 := by
    simp [Expr.size]
  rw [hfor_d] at hfor
  refine hfor.mono_post fun m' d' o ρ ds h c H => ?_
  cases o with
  | normal => exact Assn.le_mul_gc _ h c H
  | returned _ =>
    obtain ⟨_, H⟩ := (Assn.iSup_apply _ _ _).mp H
    obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H
    cases hbot

/-- Helper: deterministic `OTri` for `colorTeardownStmt` (`fScrClear(scratch, m); return 0`). -/
private theorem colorUFansTeardown_otri {w : ℕ} {dp : RDictProcs} {p : Program}
    {fScrClear cDel : ℕ}
    (isPriv : ℕ → Bool)
    (hScrClear : OMeets (rdictOracle w dp isPriv) w p fScrClear
      (((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650).toOSpec DictState))
    {d : ColorUFansCallData} {cH uH scratch inPhi m_fin d_fin : ℕ} {ds₀ : DictState}
    (hΔ2 : 2 ≤ d.Δ) (hm1 : 1 ≤ d.cCfg.m)
    (hscr_end : scratch + sec8ScratchWords d.cCfg.m ≤ 2 ^ w) (hw15 : 15 < 2 ^ w) :
    let O := rdictOracle w dp isPriv
    OTri O w p
      (fun ρ ds => $ ((60 * d.cCfg.m + 660 : ℕ) : ℤ) *
        colorLoopInv w d cH uH scratch inPhi cDel ds₀ (d.Δ / 2) m_fin d_fin ρ ds)
      (colorTeardownStmt fScrClear)
      (fun o _ ds' => colorUFansPost w d [cH, uH, scratch, inPhi, d.Δ] ds₀ o.value ds') := by
  intro O st ds ω h hf cr hpre hd hin hok hw
  obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, Hinv⟩ := hpre
  simp only [Heap.empty_union] at hd hin hok ⊢
  unfold colorLoopInv at Hinv
  obtain ⟨χ, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
  obtain ⟨U, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
  obtain ⟨idMap, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
  obtain ⟨C, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
  obtain ⟨sSmall, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
  obtain ⟨sLarge, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
  obtain ⟨⟨hρ0, hρ1, hρ2, hρ3, hρ4, hρ5, _, _, _, _, _, _, _, _, _, _, hU5, hlow, hcol, _,
    hext, hCsub, hUsep, hpres⟩, Hmem⟩ := Assn.pure_mul_apply.mp Hinv
  obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, H12, H3⟩ := Hmem
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2⟩ := H12
  have hc1 : c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h1 c1 H1
  have hc2 : c2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h2 c2 H2
  have hc3 : c3 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h3 c3 H3
  subst hc1; subst hc2; subst hc3
  have hswap : (h1.union h2).union h3 = h3.union (h1.union h2) := Heap.union_comm hd12_3
  have hClrCall := OTri.call (O := O) (w := w) (p := p) (f := fScrClear) (r := 6)
    (args := [.reg 2, .reg 5]) hScrClear
    (x := (inPhi, d.cCfg.m, d.cCfg.n, idMap)) (vs := [scratch, d.cCfg.m])
    (ρ := st.regs) (ds := ds) (c := 3)
    (F := coloringDS w cH d.cCfg d.G χ ds *
      uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds)
    (fun st' _ _ hρ' _ _ _ => by simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', hρ2, hρ5])
  let cClr : ℕ := 60 * d.cCfg.m + 650
  have hpre_clr : (⌜st.regs = st.regs ∧ ds = ds⌝ * $ (3 : ℤ) *
      ((((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650).toOSpec DictState).pre
        (inPhi, d.cCfg.m, d.cCfg.n, idMap) [scratch, d.cCfg.m] ds *
        (coloringDS w cH d.cCfg d.G χ ds *
          uCompDS w uH d.cCfg d.uCfg d.G χ (U.image UComponent.fan) idMap ds)))
      (h3.union (h1.union h2)) (3 + cClr) := by
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    refine ⟨h3, h1.union h2, cClr, 0, hd12_3.symm, rfl, by omega, ?_,
      ⟨h1, h2, 0, 0, hd12, rfl, rfl, H1, H2⟩⟩
    simp only [Spec.toOSpec, Spec.withCost, sec8ScratchClearSpec]
    refine ⟨h3, Heap.empty, 0, cClr, Heap.disjoint_empty_right _, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨scratch, Assn.pure_mul_apply.mpr ⟨⟨rfl, hm1, hscr_end⟩, H3⟩⟩
  rw [hswap] at hd hin hok
  obtain ⟨o1, st1, ds1, k1, h1_tot, c1_tot, hr1, hq1, hd1, hin1, hok1, hk1⟩ :=
    hClrCall st ds ω (h3.union (h1.union h2)) hf (3 + cClr) hpre_clr hd hin hok hw
  obtain ⟨h1a, h1g, c1a, c1g, hd1ag, rfl, rfl, hq1a, hc1g⟩ := hq1
  obtain ⟨v1, hq1v⟩ := (Assn.iSup_apply _ _ _).mp hq1a
  obtain ⟨⟨ho1, _⟩, hq1b⟩ := Assn.pure_credits_apply.mp hq1v
  rcases ho1 with rfl
  obtain ⟨h_f1, h_cu1, c_f1, c_cu1, hd_fcu1, rfl, hc1a_eq, H_f1, H_cu1⟩ := hq1b
  obtain ⟨hds1, H_f1'⟩ := Assn.pure_mul_apply.mp H_f1
  subst ds1
  obtain ⟨scr', H_f1'⟩ := (Assn.iSup_apply _ _ _).mp H_f1'
  obtain ⟨⟨hargs1, _⟩, H_free1⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using H_f1')
  have hscr' : scr' = scratch := (List.cons.inj hargs1).1.symm
  subst scr'
  obtain ⟨h_fs, h_fi, c_fs, c_fi, hd_fsi, rfl, rfl, H_fs, H_fi⟩ := H_free1
  obtain ⟨h_c1, h_u1, c_c1, c_u1, hd_cu1, rfl, rfl, H_c1, H_u1⟩ := H_cu1
  have hc_fs : c_fs = 0 := Assn.zeroCredit_free _ _ h_fs c_fs H_fs
  have hc_fi : c_fi = 0 := Assn.zeroCredit_free _ _ h_fi c_fi H_fi
  have hc_c1 : c_c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h_c1 c_c1 H_c1
  have hc_u1 : c_u1 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h_u1 c_u1 H_u1
  subst hc_fs; subst hc_fi; subst hc_c1; subst hc_u1
  have hc1g0 : 0 ≤ c1g := hc1g
  have hk1_le : k1 ≤ cClr + 3 := by have : argsSize [.reg 2, .reg 5] = 2 := rfl; omega
  have hr2 : RunsO O w p ω (.ret (.const 0)) st1 ds (.returned 0) st1 ds 2 :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr12 : RunsO O w p ω (colorTeardownStmt fScrClear) st ds (.returned 0) st1 ds (k1 + 2 + 1) :=
    runsO_seq_iff.mpr (Or.inr ⟨st1, ds, k1, 2, hr1, hr2, rfl⟩)
  have hcard_864 : d.U₀.card ≤ 864 * C.card := colorUFans_exit_arith hΔ2 hU5 hcol hlow
  -- Reassociate `((h_fs ∪ h_fi) ∪ (h_c1 ∪ h_u1))` to `(((h_c1 ∪ h_u1) ∪ h_fs) ∪ h_fi)`
  have hd_cu_fs : (h_c1.union h_u1).Disjoint h_fs := (Heap.disjoint_union_left.mp hd_fcu1).1.symm
  have hd_cufs_fi : ((h_c1.union h_u1).union h_fs).Disjoint h_fi :=
    Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_left.mp hd_fcu1).2.symm, hd_fsi⟩
  have hre_eq : (h_fs.union h_fi).union (h_c1.union h_u1) = ((h_c1.union h_u1).union h_fs).union h_fi := by
    rw [Heap.union_comm hd_fcu1, ← Heap.union_assoc]
  refine ⟨.returned 0, st1, ds, k1 + 2 + 1, (((h_c1.union h_u1).union h_fs).union h_fi).union h1g, 0,
    hr12, ?_, by rwa [← hre_eq], by rwa [← hre_eq], by rwa [← hre_eq], by dsimp only [cClr] at hk1_le; omega⟩
  refine ⟨((h_c1.union h_u1).union h_fs).union h_fi, h1g, 0, 0, by rwa [← hre_eq], rfl, rfl, ?_, le_rfl⟩
  unfold colorUFansPost
  refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
    (Assn.iSup_apply _ _ _).mpr ⟨scratch, (Assn.iSup_apply _ _ _).mpr ⟨inPhi,
    (Assn.iSup_apply _ _ _).mpr ⟨χ, (Assn.iSup_apply _ _ _).mpr ⟨U,
    (Assn.iSup_apply _ _ _).mpr ⟨C, (Assn.iSup_apply _ _ _).mpr ⟨idMap, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  rw [mul_assoc, mul_assoc, mul_assoc]
  exact Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl, hext, hCsub, hcard_864, hUsep, hpres⟩,
    ⟨h_c1, (h_u1.union h_fs).union h_fi, 0, 0,
      Heap.disjoint_union_right.mpr
        ⟨Heap.disjoint_union_right.mpr ⟨hd_cu1, (Heap.disjoint_union_left.mp hd_cu_fs).1⟩,
         (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_cufs_fi).1).1⟩,
      by rw [Heap.union_assoc, Heap.union_assoc, Heap.union_assoc], rfl, H_c1,
      ⟨h_u1, h_fs.union h_fi, 0, 0,
        Heap.disjoint_union_right.mpr
          ⟨(Heap.disjoint_union_left.mp hd_cu_fs).2,
           (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_cufs_fi).1).2⟩,
        by rw [Heap.union_assoc], rfl, H_u1,
        ⟨h_fs, h_fi, 0, 0, hd_fsi, rfl, rfl, H_fs, H_fi⟩⟩⟩⟩

/-! ### Main theorems: `colorUFansProg_omeetsBinom` and **Lemma 10.1 (`colorUFansProg_lemma_10_1_tail`)** -/

/-- Core body proof for `colorUFansProg` at any `capMax ≥ 256 * m / |U₀|`. -/
private theorem colorUFansBody_otriBinom {w : ℕ} {dp : RDictProcs} {p : Program}
    {fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate cDel capMax : ℕ}
    (isPriv : ℕ → Bool)
    (hScrInit : OMeets (rdictOracle w dp isPriv) w p fScrInit
      (((sec8ScratchInitSpec w).withCost fun _ _ => 160).toOSpec DictState))
    (hScrClear : OMeets (rdictOracle w dp isPriv) w p fScrClear
      (((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650).toOSpec DictState))
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hPow2Mask : OMeets (rdictOracle w dp isPriv) w p fPow2Mask
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec DictState))
    (hColLeast : OMeets (rdictOracle w dp isPriv) w p fColLeast
      (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState))
    (hPrime : OMeetsBinom (rdictOracle w dp isPriv) w p fPrime
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160))
    (hActivate : OMeets (rdictOracle w dp isPriv) w p fActivate
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + cDel) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120))
    (d : ColorUFansCallData) (args : List ℕ) (ds : DictState)
    (hcapMax : 256 * d.cCfg.m / d.U₀.card ≤ capMax) :
    let O := rdictOracle w dp isPriv
    OTriBinom O w p (5360 * capMax + 7 * cDel + 4760) primePEff
      d.U₀.card (colorUFansDetBudget cDel d.cCfg.m)
      (fun ρ ds' => ⌜ρ = argRegs args ∧ ds' = ds⌝ * colorUFansPre w d args ds)
      (colorUFansProg fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate)
      (fun _ _ o _ ds' => colorUFansPost w d args ds o.value ds') := by
  intro O
  set C_raw := 5360 * capMax + 7 * cDel + 4760
  -- Unpack `colorUFansPre` existentials and pure side conditions
  let P1 : Regs → DictState → Assn := fun ρ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (inPhi : ℕ),
      ⌜args = [cH, uH, scratch, inPhi, d.Δ] ∧
        2 ≤ d.Δ ∧ d.Δ ≤ d.cCfg.κ ∧ d.cCfg.κ ≤ 2 * d.Δ ∧ d.Δ ≤ 2 * d.cCfg.m ∧
        (∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) ∧
        1 ≤ d.U₀.card ∧
        d.G.IsPartialColoring d.cCfg.κ d.χ₀ ∧
        d.G.IsSeparableUFans d.cCfg.κ d.χ₀ d.U₀ ∧
        scratch + sec8ScratchWords d.cCfg.m ≤ 2 ^ w ∧
        128 * d.cCfg.m + 48 * d.Δ < 2 ^ w ∧ 15 < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds' = ds⌝ *
        (coloringDS w cH d.cCfg d.G d.χ₀ ds *
          uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
          Assn.free scratch (sec8ScratchWords d.cCfg.m) *
          Assn.free inPhi d.cCfg.n))
  refine OTriBinom.mono_pre (P := P1)
    (OTriBinom.exists_pre fun cH => OTriBinom.exists_pre fun uH =>
      OTriBinom.exists_pre fun scratch => OTriBinom.exists_pre fun inPhi =>
      OTriBinom.pure_pre
        fun ⟨hargs, hΔ2, hΔκ, hκ2Δ, hΔ2m, hdeg, hlam1, hχ₀, hU₀, hscr_end, h128, hw15⟩ => ?_)
    (fun ρ ds' h c H => ?_)
  · subst hargs
    -- Extract `1 ≤ m` and `G.edges = Finset.range m` from `coloringDS`
    let P2 : Regs → DictState → Assn := fun ρ ds' =>
      ⌜1 ≤ d.cCfg.m ∧ d.G.edges = Finset.range d.cCfg.m⌝ *
        (⌜ρ = argRegs [cH, uH, scratch, inPhi, d.Δ] ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G d.χ₀ ds *
            uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
            Assn.free scratch (sec8ScratchWords d.cCfg.m) *
            Assn.free inPhi d.cCfg.n))
    refine OTriBinom.mono_pre (P := P2)
      (OTriBinom.pure_pre fun ⟨hm1, hE⟩ => ?_)
      (fun ρ ds' h c H => ?_)
    · have h2lam_le_m : 2 * d.U₀.card ≤ d.cCfg.m := two_mul_card_le_edges_of_separableUFans hU₀ hE
      -- Reassociate body into `seq (colorPrefixStmt) (seq (forRange ...) (colorTeardownStmt))`
      have hbody_eq :
          colorUFansProg fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate =
          .seq (.assign 5 (.load (.bin .add (.reg 0) (.const 1))))
            (.seq (.call 6 fScrInit [.reg 2, .reg 3, .reg 5])
              (.seq (.call 7 fFanCount [.reg 1])
                (.seq (.call 8 fPow2Mask [.reg 7])
                  (.seq (.assign 9 (.bin .div (.reg 4) (.const 2)))
                    (.seq (.assign 10 (.bin .add (.reg 2) (.const 22)))
                      (.seq (forRange 11 (.const 0) (.reg 9)
                          (colorRoundBodyStmt fFanCount fColLeast fPrime fActivate))
                        (colorTeardownStmt fScrClear))))))) := rfl
      rw [hbody_eq]
      refine otriBinom_seq_left_assoc (otriBinom_seq_left_assoc (otriBinom_seq_left_assoc
        (otriBinom_seq_left_assoc (otriBinom_seq_left_assoc ?_))))
      -- Budget decomposition: `d_bud0 = colorRoundBudget cDel m Δ 0 |U₀|` + teardown `d_td = 60 * m + 660`
      let d_td : ℕ := 60 * d.cCfg.m + 660
      let d_bud0 : ℕ := colorRoundBudget cDel d.cCfg.m d.Δ 0 d.U₀.card
      have hd_bud0_le : d_bud0 ≤ (10 * (2600 + cDel) + 650) * d.cCfg.m := by
        dsimp only [d_bud0, colorRoundBudget]
        have h1 : (d.Δ / 2) * (2 * d.cCfg.m / d.Δ) ≤ d.cCfg.m := by
          have ha : d.Δ * (2 * d.cCfg.m / d.Δ) ≤ 2 * d.cCfg.m := Nat.mul_div_le _ _
          have hb : 2 * (d.Δ / 2) ≤ d.Δ := by omega
          have hc : 2 * ((d.Δ / 2) * (2 * d.cCfg.m / d.Δ)) ≤ 2 * d.cCfg.m := by
            calc 2 * ((d.Δ / 2) * (2 * d.cCfg.m / d.Δ))
                = (2 * (d.Δ / 2)) * (2 * d.cCfg.m / d.Δ) := by ring
              _ ≤ d.Δ * (2 * d.cCfg.m / d.Δ) := Nat.mul_le_mul_right _ hb
              _ ≤ 2 * d.cCfg.m := ha
          omega
        have h2 : (d.Δ / 2) * (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ)) ≤
            2 * (2600 + cDel) * d.cCfg.m := by
          have : (d.Δ / 2) * (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ)) =
              2 * (2600 + cDel) * ((d.Δ / 2) * (2 * d.cCfg.m / d.Δ)) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ h1
        have h3 : (d.Δ / 2) * 650 ≤ 650 * d.cCfg.m := by
          have : d.Δ / 2 ≤ d.cCfg.m := by omega
          nlinarith
        have h4 : 15 * (2600 + cDel) * d.U₀.card ≤ 8 * (2600 + cDel) * d.cCfg.m := by
          have h15 : 15 * d.U₀.card ≤ 8 * d.cCfg.m := by omega
          have hmul := Nat.mul_le_mul_left (2600 + cDel) h15
          have hL : (2600 + cDel) * (15 * d.U₀.card) = 15 * (2600 + cDel) * d.U₀.card := by ring
          have hR : (2600 + cDel) * (8 * d.cCfg.m) = 8 * (2600 + cDel) * d.cCfg.m := by ring
          omega
        have h5 : (d.Δ / 2 - 0) * (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ) + 650) =
            (d.Δ / 2) * (2 * (2600 + cDel) * (2 * d.cCfg.m / d.Δ)) + (d.Δ / 2) * 650 := by
          rw [Nat.sub_zero, Nat.mul_add]
        have h6 : (10 * (2600 + cDel) + 650) * d.cCfg.m =
            2 * (2600 + cDel) * d.cCfg.m + 650 * d.cCfg.m + 8 * (2600 + cDel) * d.cCfg.m := by ring
        rw [h5, h6]; omega
      have hd_tot_le : (13 * d.cCfg.m + 250) + (d_bud0 + (d.Δ / 2) * 9 + 7 + d_td + 1) + 1 ≤
          colorUFansDetBudget cDel d.cCfg.m := by
        unfold colorUFansDetBudget
        dsimp only [d_td]
        have h9 : (d.Δ / 2) * 9 ≤ 9 * d.cCfg.m := by omega
        have hmul : (10 * (2600 + cDel) + 750) * d.cCfg.m =
            (10 * (2600 + cDel) + 650) * d.cCfg.m + 100 * d.cCfg.m := by ring
        omega
      -- Prefix `OTri` lifted to `OTriBinom`
      have hpre_otri := colorUFansPrefix_otri (cDel := cDel) isPriv hScrInit hFanCount hPow2Mask
        (d := d) (cH := cH) (uH := uH) (scratch := scratch) (inPhi := inPhi) (ds := ds)
        hΔ2 hlam1 hχ₀ hU₀ hscr_end h128 hw15 (d_init := d_bud0) (by dsimp only [d_bud0]; omega)
      have hpre_zc : ∀ (o : Outcome) (ρ' : Regs) (ds' : DictState),
          Assn.ZeroCredit (outcomePostO
            (fun ρ'' ds'' => colorLoopInv w d cH uH scratch inPhi cDel ds 0 d.U₀.card d_bud0
              (Function.update ρ'' 11 0) ds'')
            (fun _ _ _ => ⊥) o ρ' ds') := by
        intro o ρ' ds'
        cases o with
        | normal => exact colorLoopInv_zeroCredit _ _ _ _ _ _ _ _ _ _ _ _ _
        | returned _ => intro _ _ h; cases h
      have hpre_b :=
        (otriBinom_add_m
          (OTriBinom.of_otri (C := C_raw) (pEff := primePEff) (m₀ := 0) le_rfl hpre_otri hpre_zc)
          d.U₀.card).add_d (d_bud0 + (d.Δ / 2) * 9 + 7 + d_td + 1)
      rw [zero_add] at hpre_b
      -- Loop `OTriBinom` shifted by `d_td`, then sequenced with Teardown `OTri`
      have hloop_b := (colorUFansLoop_otriBinom (cDel := cDel) (capMax := capMax) isPriv
        hFanCount hColLeast hPrime hActivate (d := d) (cH := cH) (uH := uH)
        (scratch := scratch) (inPhi := inPhi) (ds₀ := ds)
        hΔ2 hΔκ hκ2Δ hdeg hlam1 hE h128 hw15 hcapMax d_bud0).add_d d_td
      have hpost_zc : ∀ (o : Outcome) (_ : Regs) (ds' : DictState),
          Assn.ZeroCredit (colorUFansPost w d [cH, uH, scratch, inPhi, d.Δ] ds o.value ds') := by
        intro o _ ds'
        unfold colorUFansPost
        exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
          Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
          Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
          Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
          Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
                (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
              (Assn.zeroCredit_free _ _))
            (Assn.zeroCredit_free _ _)
      have hloop_td :
          OTriBinom O w p C_raw primePEff d.U₀.card (d_bud0 + (d.Δ / 2) * 9 + 7 + d_td + 1)
            (fun ρ ds' => colorLoopInv w d cH uH scratch inPhi cDel ds 0 d.U₀.card d_bud0
              (Function.update ρ 11 0) ds')
            (.seq (forRange 11 (.const 0) (.reg 9)
                (colorRoundBodyStmt fFanCount fColLeast fPrime fActivate))
              (colorTeardownStmt fScrClear))
            (fun _ _ o _ ds' => colorUFansPost w d [cH, uH, scratch, inPhi, d.Δ] ds o.value ds') := by
        refine OTriBinom.seq hloop_b (fun m_fin d_fin => ?_)
          (fun _ _ _ _ _ _ _ H => by obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H; cases hbot)
        refine OTriBinom.pure_pre fun hd_td_le => ?_
        have htd_otri := colorUFansTeardown_otri (cDel := cDel) isPriv hScrClear
          (d := d) (cH := cH) (uH := uH) (scratch := scratch) (inPhi := inPhi)
          (m_fin := m_fin) (d_fin := d_fin - d_td) (ds₀ := ds) hΔ2 hm1 hscr_end hw15
        exact (OTriBinom.of_otri (C := C_raw) (pEff := primePEff) (m₀ := m_fin) (d₀ := d_fin)
          (K := d_td) hd_td_le htd_otri hpost_zc).mono_post fun _ _ o _ ds' h c H =>
          Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mp H).2
      refine (OTriBinom.seq hpre_b (fun m₁ d₁ => by
        refine OTriBinom.pure_pre fun hd_ge => OTriBinom.pure_pre fun hm_ge =>
          OTriBinom.pure_pre fun ⟨hm0, hd0⟩ => ?_
        have hm1_eq : m₁ = d.U₀.card := by omega
        have hd1_eq : d₁ = d_bud0 + (d.Δ / 2) * 9 + 7 + d_td + 1 := by omega
        rw [hm1_eq, hd1_eq]
        exact hloop_td)
        (fun _ _ _ _ _ _ _ H => by
          obtain ⟨_, H⟩ := Assn.pure_mul_apply.mp H
          obtain ⟨_, H⟩ := Assn.pure_mul_apply.mp H
          obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H
          cases hbot)).mono_d hd_tot_le
    · obtain ⟨⟨rfl, rfl⟩, Hmem⟩ := Assn.pure_mul_apply.mp H
      have Hmem_copy := Hmem
      obtain ⟨h123, _, _, _, _, _, _, H123, _⟩ := Hmem_copy
      obtain ⟨h12, _, _, _, _, _, _, H12, _⟩ := H123
      obtain ⟨h1, _, _, _, _, _, _, H1, _⟩ := H12
      rw [coloringDS_eq] at H1
      obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
      obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
      obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
      obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
      obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
      obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
      obtain ⟨⟨hG, _, _⟩, _⟩ := Assn.pure_mul_apply.mp H1
      exact Assn.pure_mul_apply.mpr ⟨⟨hG.m_pos, hG.edges_eq⟩,
        Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Hmem⟩⟩
  · obtain ⟨⟨rfl, rfl⟩, Hpre⟩ := Assn.pure_mul_apply.mp H
    unfold colorUFansPre at Hpre
    obtain ⟨cH, Hpre⟩ := (Assn.iSup_apply _ _ _).mp Hpre
    obtain ⟨uH, Hpre⟩ := (Assn.iSup_apply _ _ _).mp Hpre
    obtain ⟨scratch, Hpre⟩ := (Assn.iSup_apply _ _ _).mp Hpre
    obtain ⟨inPhi, Hpre⟩ := (Assn.iSup_apply _ _ _).mp Hpre
    obtain ⟨hpure, Hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using Hpre)
    refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
      (Assn.iSup_apply _ _ _).mpr ⟨scratch, (Assn.iSup_apply _ _ _).mpr ⟨inPhi, ?_⟩⟩⟩⟩
    exact Assn.pure_mul_apply.mpr ⟨hpure,
      Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, by simpa only [mul_assoc] using Hmem⟩⟩

/-- **`Color-U-Fans` (Algorithm 6, Section 8) — `OMeetsBinom` specification** at any fixed
per-step traversal cap `capMax ≥ 256 * m / |U₀|`. -/
theorem colorUFansProg_omeetsBinom {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate cDel capMax : ℕ}
    (isPriv : ℕ → Bool)
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (colorUFansProg fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate))
    (hScrInit : OMeets (rdictOracle w dp isPriv) w p fScrInit
      (((sec8ScratchInitSpec w).withCost fun _ _ => 160).toOSpec DictState))
    (hScrClear : OMeets (rdictOracle w dp isPriv) w p fScrClear
      (((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650).toOSpec DictState))
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hPow2Mask : OMeets (rdictOracle w dp isPriv) w p fPow2Mask
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec DictState))
    (hColLeast : OMeets (rdictOracle w dp isPriv) w p fColLeast
      (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState))
    (hPrime : OMeetsBinom (rdictOracle w dp isPriv) w p fPrime
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160))
    (hActivate : OMeets (rdictOracle w dp isPriv) w p fActivate
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + cDel) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120)) :
    OMeetsBinom (rdictOracle w dp isPriv) w p f
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (fun d args ds => ⌜256 * d.cCfg.m / d.U₀.card ≤ capMax⌝ * colorUFansPre w d args ds)
      (fun d args ds _ _ v ds' => colorUFansPost w d args ds v ds')
      (fun d _ _ => d.U₀.card)
      (fun d _ _ => colorUFansDetBudget cDel d.cCfg.m) := by
  refine OMeetsBinom.of_body (rdictOracle_call_of_not_isHash hf) hp fun d args ds => ?_
  refine OTriBinom.mono_pre
    (OTriBinom.pure_pre fun hcap =>
      colorUFansBody_otriBinom isPriv hScrInit hScrClear hFanCount hPow2Mask hColLeast
        hPrime hActivate d args ds hcap)
    (fun ρ ds' h c H => ?_)
  obtain ⟨hρ, Hpre⟩ := Assn.pure_mul_apply.mp H
  obtain ⟨hcap, Hpre⟩ := Assn.pure_mul_apply.mp Hpre
  exact Assn.pure_mul_apply.mpr ⟨hcap, Assn.pure_mul_apply.mpr ⟨hρ, Hpre⟩⟩

/-- **Lemma 10.1 (`logn.tex:29-55`) for `colorUFansProg` (Algorithm 6, Section 8)**:
under `rdictOracle w dp isPriv` (for every private-address predicate `isPriv`), `colorUFansProg`
satisfies `OMeetsTail` with:
- linear expected-time parameter `T₀ = colorUFansTimeConst cDel * m = O(m)` (independent of `Δ`, `|U₀|`),
- exponential tail `Pr[T ≥ (1 + δ) · T₀] ≤ exp(-δ · |U₀| / 100)` for all `δ > 0`,
- correctness: extends `χ₀` to `C ⊆ G.uncolored χ₀` with `|U₀| ≤ 864 · |C|` (`Ω(|U₀|)` edges colored),
  preserves `IsSeparableUFans`, and restores both scratch regions (`5 * m + 26` and `n` words)
  to `Assn.free` without scanning `inPhi`.

Departure from the paper: Verifies `colorUFansProg` with the `2 * curLam < lam0` guard in
Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in Algorithm 7, and the merge-blocking
repair in Algorithm 8 (with `⌈μ / 3⌉` in Lemma 8.9). The `O(m)` expectation parameter and
`exp(-δ · |U₀| / 100)` tail of Lemma 10.1 stand unchanged. See `corrections/paper.md`,
"Claim 8.2 and Lemma 8.8", "`Prime-U-Fans`", and "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem colorUFansProg_lemma_10_1_tail {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate cDel : ℕ}
    (isPriv : ℕ → Bool)
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (colorUFansProg fScrInit fScrClear fFanCount fPow2Mask fColLeast fPrime fActivate))
    (hScrInit : OMeets (rdictOracle w dp isPriv) w p fScrInit
      (((sec8ScratchInitSpec w).withCost fun _ _ => 160).toOSpec DictState))
    (hScrClear : OMeets (rdictOracle w dp isPriv) w p fScrClear
      (((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650).toOSpec DictState))
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hPow2Mask : OMeets (rdictOracle w dp isPriv) w p fPow2Mask
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec DictState))
    (hColLeast : OMeets (rdictOracle w dp isPriv) w p fColLeast
      (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState))
    (hPrime : ∀ capMax : ℕ, OMeetsBinom (rdictOracle w dp isPriv) w p fPrime
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160))
    (hActivate : OMeets (rdictOracle w dp isPriv) w p fActivate
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + cDel) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (colorUFansSpec w)
      (fun d _ _ => ((colorUFansTimeConst cDel * d.cCfg.m : ℕ) : ℝ))
      (fun d _ _ => (d.U₀.card : ℝ) / 100) := by
  unfold OMeetsTail
  rw [rdictOracle_call_of_not_isHash hf]
  refine ⟨_, hp, fun d args ds => ?_⟩
  -- Extract `1 ≤ d.cCfg.m ∧ 2 * d.U₀.card ≤ d.cCfg.m` from `colorUFansPre` before tightening `T₀`
  refine OTriTail.mono_pre
    (P := fun ρ ds' => ⌜1 ≤ d.cCfg.m ∧ 2 * d.U₀.card ≤ d.cCfg.m⌝ *
      (⌜ρ = argRegs args ∧ ds' = ds⌝ * colorUFansPre w d args ds))
    (OTriTail.pure_pre fun ⟨hm1, h2lam_le_m⟩ => ?_)
    (fun ρ ds' h c H => ?_)
  · set capMax : ℕ := 256 * d.cCfg.m / d.U₀.card
    have hbody := colorUFansBody_otriBinom (capMax := capMax) isPriv
      hScrInit hScrClear hFanCount hPow2Mask hColLeast (hPrime capMax) hActivate d args ds le_rfl
    have hp_pos : (0 : ℝ) < (primePEff : ℝ) := by simp [primePEff]
    have hlam_le : (d.U₀.card : ℝ) / 100 ≤ (d.U₀.card : ℝ) := by
      have : (0 : ℝ) ≤ (d.U₀.card : ℝ) := Nat.cast_nonneg _
      linarith
    have htail := hbody.to_otriTail_lemma_10_1_of_p hp_pos hlam_le
    have hT0_nat : colorUFansDetBudget cDel d.cCfg.m +
        64 * d.U₀.card * (5360 * capMax + 7 * cDel + 4760) ≤
        colorUFansTimeConst cDel * d.cCfg.m := by
      have hcap_mul : d.U₀.card * capMax ≤ 256 * d.cCfg.m := Nat.mul_div_le _ _
      have h1 : 64 * d.U₀.card * (5360 * capMax) ≤ 87818240 * d.cCfg.m := by
        have : 64 * d.U₀.card * (5360 * capMax) = 343040 * (d.U₀.card * capMax) := by ring
        rw [this]
        have hmul := Nat.mul_le_mul_left 343040 hcap_mul
        have hR : 343040 * (256 * d.cCfg.m) = 87818240 * d.cCfg.m := by ring
        omega
      have h2 : 64 * d.U₀.card * (7 * cDel) ≤ 224 * cDel * d.cCfg.m := by
        have : 64 * d.U₀.card * (7 * cDel) = 224 * cDel * (2 * d.U₀.card) := by ring
        rw [this]
        exact Nat.mul_le_mul_left (224 * cDel) h2lam_le_m
      have h3 : 64 * d.U₀.card * 4760 ≤ 152320 * d.cCfg.m := by
        have : 64 * d.U₀.card * 4760 = 152320 * (2 * d.U₀.card) := by ring
        rw [this]
        exact Nat.mul_le_mul_left 152320 h2lam_le_m
      have hsplit : 64 * d.U₀.card * (5360 * capMax + 7 * cDel + 4760) =
          64 * d.U₀.card * (5360 * capMax) + 64 * d.U₀.card * (7 * cDel) +
          64 * d.U₀.card * 4760 := by ring
      unfold colorUFansDetBudget colorUFansTimeConst
      have hdet : (10 * (2600 + cDel) + 750) * d.cCfg.m + 1000 ≤
          27750 * d.cCfg.m + 10 * cDel * d.cCfg.m := by
        have : (10 * (2600 + cDel) + 750) * d.cCfg.m = 26750 * d.cCfg.m + 10 * cDel * d.cCfg.m := by
          ring
        omega
      have hrhs : (88000000 + 250 * cDel) * d.cCfg.m =
          88000000 * d.cCfg.m + 224 * cDel * d.cCfg.m + 10 * cDel * d.cCfg.m +
          16 * cDel * d.cCfg.m := by ring
      omega
    have hT0_real : (colorUFansDetBudget cDel d.cCfg.m : ℝ) +
        (2 * (d.U₀.card : ℝ) / (primePEff : ℝ)) *
          ((5360 * capMax + 7 * cDel + 4760 : ℕ) : ℝ) ≤
        ((colorUFansTimeConst cDel * d.cCfg.m : ℕ) : ℝ) := by
      have hp_val : (primePEff : ℝ) = (1 : ℝ) / 32 := by simp [primePEff]; norm_num
      rw [hp_val]
      have hcast : ((colorUFansDetBudget cDel d.cCfg.m +
          64 * d.U₀.card * (5360 * capMax + 7 * cDel + 4760) : ℕ) : ℝ) ≤
          ((colorUFansTimeConst cDel * d.cCfg.m : ℕ) : ℝ) := by exact_mod_cast hT0_nat
      have heq : (colorUFansDetBudget cDel d.cCfg.m : ℝ) +
          2 * (d.U₀.card : ℝ) / (1 / 32) * ((5360 * capMax + 7 * cDel + 4760 : ℕ) : ℝ) =
          ((colorUFansDetBudget cDel d.cCfg.m +
            64 * d.U₀.card * (5360 * capMax + 7 * cDel + 4760) : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    exact htail.conseq (fun _ _ => Assn.le_mul_gc _)
      (fun o _ ds' h c H => by
        obtain ⟨_, H⟩ := (Assn.iSup_apply _ _ _).mp H
        obtain ⟨_, H⟩ := (Assn.iSup_apply _ _ _).mp H
        exact Assn.le_mul_gc _ h c H)
      hT0_real le_rfl
  · obtain ⟨hρ, Hpre⟩ := Assn.pure_mul_apply.mp H
    have Hpre_copy := Hpre
    obtain ⟨cH, Hpre_copy⟩ := (Assn.iSup_apply _ _ _).mp Hpre_copy
    obtain ⟨uH, Hpre_copy⟩ := (Assn.iSup_apply _ _ _).mp Hpre_copy
    obtain ⟨scratch, Hpre_copy⟩ := (Assn.iSup_apply _ _ _).mp Hpre_copy
    obtain ⟨inPhi, Hpre_copy⟩ := (Assn.iSup_apply _ _ _).mp Hpre_copy
    obtain ⟨⟨_, _, _, _, _, _, _, _, hU₀, _, _, _⟩, Hmem⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using Hpre_copy)
    obtain ⟨h1, _, _, _, _, _, _, H1, _⟩ := Hmem
    rw [coloringDS_eq] at H1
    obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨_, _, H1⟩ := mul_left_exists_c H1
    obtain ⟨⟨hG, _, _⟩, _⟩ := Assn.pure_mul_apply.mp H1
    exact Assn.pure_mul_apply.mpr
      ⟨⟨hG.m_pos, two_mul_card_le_edges_of_separableUFans hU₀ hG.edges_eq⟩,
        Assn.pure_mul_apply.mpr ⟨hρ, Hpre⟩⟩

end Vizing.Sec8Prog

