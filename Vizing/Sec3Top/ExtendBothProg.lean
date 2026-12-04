module

public import Vizing.Sec3Top.ExtendMatchingProg
import Mathlib.Tactic.Ring

/-!
# Extending `bipBase` to both uncolored matchings (`ExtendBothProg`)

Implements and verifies the two-matching extension step of Theorem 3.1:

* `bipExtendBothCoreProg` (`baseH, u1Buf, u1Len, u2Buf, u2Len, scr`): invokes `fExtMatch` on `U₁`,
  compacts `U₂` via `fCompactU`, and invokes `fExtMatch` on the remaining uncolored subset `U₂'`,
  producing a full `dH`-coloring of `G` with `u1Buf`, `u2Buf`, and `scr` completely zeroed.
* `bipExtendBothProg` (`n, m', dH, work`): loads `u1Len, u2Len` from `work[0..1]`, computes the
  sequential `work` offsets (`locU, u1Buf, u2Buf, baseH, scr`), and delegates to
  `bipExtendBothCoreProg`.
* Total step budget: `bipExtendBothCost l32Cfg d' n m' = (80 * l32Cfg.C32 + 8500) * d' * m' *
  (Nat.log 2 (max n 2) + 1) ^ 3`.
* Failure bound: `bipExtendBothErr d' n dH = (40 * dH * (Nat.log 2 (max n 2) + 1)) *
  ((max n 2) ^ d')⁻¹`.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open scoped ENNReal

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3

/-! ### 1. Register-update and cost/error arithmetic helpers -/

/-- Updating register `k = xs.length` in `argRegs xs` appends the value to `xs`. -/
theorem update_argRegs_snoc (xs : List ℕ) {k : ℕ} (hk : k = xs.length) (v : ℕ) :
    Function.update (argRegs xs) k v = argRegs (xs ++ [v]) := by
  subst hk
  funext i
  by_cases hi : i = xs.length
  · subst hi; simp [argRegs, List.getD_eq_getElem?_getD]
  · rw [Function.update_of_ne hi]
    simp only [argRegs, List.getD_eq_getElem?_getD]
    by_cases hlt : i < xs.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := xs) (by omega),
          List.getElem?_eq_none (by simp; omega)]

/-- Updating an in-bounds register `k < xs.length` in `argRegs xs` sets index `k` of `xs`. -/
theorem update_argRegs_set (xs : List ℕ) {k : ℕ} (hk : k < xs.length) (v : ℕ) :
    Function.update (argRegs xs) k v = argRegs (xs.set k v) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [argRegs, List.getD_eq_getElem?_getD, hk]
  · rw [Function.update_of_ne hi]
    simp [argRegs, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]

theorem le_pt_top {a v : ℕ} {A B : Assn} (h : A ≤ (a ↦ v) * B) : A ≤ (a ↦ v) * ⊤ :=
  le_trans h (Assn.mul_le_mul_of_le le_rfl fun _ _ _ => trivial)

/-- Variant of `triP_seq_assign` rewriting `Function.update ρ r v` directly to `ρ'`. -/
theorem triP_seq_assign_eq {w : ℕ} {p : Program} {ρ ρ' : Regs} {c : ℤ} {H : Assn}
    {r : ℕ} {e : Expr} {v : ℕ} {t : Stmt} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (he : EvalsTo w ρ H e v) (hρ : Function.update ρ r v = ρ')
    (ht : TriP w p (fun ρ₀ => ⌜ρ₀ = ρ'⌝ * $ (c - (e.size + 2)) * H) t Q δ) :
    TriP w p (fun ρ₀ => ⌜ρ₀ = ρ⌝ * $ c * H) (.seq (.assign r e) t) Q δ :=
  triP_seq_assign he (hρ ▸ ht)

/-- Cost budget of `bipExtendBothCoreProg` at confidence parameter `d' ≥ 1`. -/
def bipExtendBothCoreCost (l32Cfg : Lemma32Cfg) (d' n m' : ℕ) : ℕ :=
  (80 * l32Cfg.C32 + 8400) * d' * m' * (Nat.log 2 (max n 2) + 1) ^ 3

/-- Cost budget of `bipExtendBothProg` at confidence parameter `d' ≥ 1`. -/
def bipExtendBothCost (l32Cfg : Lemma32Cfg) (d' n m' : ℕ) : ℕ :=
  (80 * l32Cfg.C32 + 8500) * d' * m' * (Nat.log 2 (max n 2) + 1) ^ 3

/-- Failure bound of `bipExtendBothCoreProg` and `bipExtendBothProg` at confidence `d' ≥ 1`. -/
noncomputable def bipExtendBothErr (d' n dH : ℕ) : ENNReal :=
  ((40 * dH * (Nat.log 2 (max n 2) + 1) : ℕ) : ENNReal) *
    (((max n 2 : ℕ) : ENNReal) ^ d')⁻¹

theorem matchingIters_le_of_matching {n m' Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m')}
    {uList : List ℕ} (hΔ : 1 ≤ Δ) (hnd : uList.Nodup) (hlt : ∀ e ∈ uList, e < m')
    (hm : G.IsMatching (edgeFinsetOfList m' uList)) :
    matchingIters Δ uList.length ≤ 20 * Δ * (Nat.log 2 (max n 2) + 1) := by
  have hlen_le_n : uList.length ≤ n := by
    rw [← card_edgeFinsetOfList_of_nodup hnd hlt]
    exact isMatching_card_le_n hm
  exact matchingIters_le hΔ (by omega)

theorem bipExtendBothCore_cost_le {l32Cfg : Lemma32Cfg} {d' n m' dH u1 u2 u2' : ℕ}
    (hd' : 1 ≤ d') (hdH2 : 2 ≤ dH) (hdHm : dH ≤ m')
    (hu2 : u2 ≤ m')
    (hk1 : matchingIters dH u1 ≤ 20 * dH * (Nat.log 2 (max n 2) + 1))
    (hk2 : matchingIters dH u2' ≤ 20 * dH * (Nat.log 2 (max n 2) + 1)) :
    bipExtMatchCost l32Cfg d' n m' dH u1 +
      bipCompactUCost u2 +
      bipExtMatchCost l32Cfg d' n m' dH u2' + 100 ≤
    bipExtendBothCoreCost l32Cfg d' n m' := by
  set L := Nat.log 2 (max n 2) + 1
  have hLdef : Nat.log 2 (max n 2) + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hm1 : 1 ≤ m' := by omega
  have hdiv : dH * (m' / dH) ≤ m' := Nat.mul_div_le m' dH
  have hdiv1 : dH * (m' / dH + 1) ≤ 2 * m' := by
    rw [Nat.mul_add, mul_one]; omega
  have hiter_mul : dH * bipExtIterCost l32Cfg d' n m' dH ≤
      (2 * l32Cfg.C32 * d' * L ^ 2 + 175) * m' := by
    unfold bipExtIterCost lemma32Cost
    rw [hLdef]
    have h1 : dH * (l32Cfg.C32 * d' * L ^ 2 * (m' / dH + 1)) =
        l32Cfg.C32 * d' * L ^ 2 * (dH * (m' / dH + 1)) := by ring
    have h2 : dH * (95 * (m' / dH)) = 95 * (dH * (m' / dH)) := by ring
    have h3 : l32Cfg.C32 * d' * L ^ 2 * (dH * (m' / dH + 1)) ≤
        l32Cfg.C32 * d' * L ^ 2 * (2 * m') := Nat.mul_le_mul_left _ hdiv1
    have h4 : dH * (l32Cfg.C32 * d' * L ^ 2 * (m' / dH + 1) + 95 * (m' / dH) + 80) =
        dH * (l32Cfg.C32 * d' * L ^ 2 * (m' / dH + 1)) + dH * (95 * (m' / dH)) + 80 * dH := by
      ring
    rw [h4, h1, h2]; nlinarith
  have hsum_k : matchingIters dH u1 + matchingIters dH u2' ≤ 40 * dH * L := by
    have : 20 * dH * L + 20 * dH * L = 40 * dH * L := by ring
    omega
  have hcalls : (matchingIters dH u1 + matchingIters dH u2') *
      bipExtIterCost l32Cfg d' n m' dH ≤
      40 * L * ((2 * l32Cfg.C32 * d' * L ^ 2 + 175) * m') := by
    calc (matchingIters dH u1 + matchingIters dH u2') * bipExtIterCost l32Cfg d' n m' dH
        ≤ (40 * dH * L) * bipExtIterCost l32Cfg d' n m' dH := Nat.mul_le_mul_right _ hsum_k
      _ = 40 * L * (dH * bipExtIterCost l32Cfg d' n m' dH) := by ring
      _ ≤ 40 * L * ((2 * l32Cfg.C32 * d' * L ^ 2 + 175) * m') := Nat.mul_le_mul_left _ hiter_mul
  have hL_le_L3 : L ≤ L ^ 3 := by nlinarith
  have h1_le_L3 : 1 ≤ L ^ 3 := by nlinarith
  have hcomp : bipCompactUCost u2 ≤ 95 * m' + 45 := by unfold bipCompactUCost; omega
  have h7000 : 7000 * m' * L ≤ 7000 * d' * m' * L ^ 3 := by
    have h1 : m' * L ≤ m' * L ^ 3 := Nat.mul_le_mul_left m' hL_le_L3
    have h2 : 1 * (m' * L ^ 3) ≤ d' * (m' * L ^ 3) := Nat.mul_le_mul_right _ hd'
    nlinarith
  have hextra : 95 * m' + 205 ≤ 1400 * d' * m' * L ^ 3 := by
    have h1 : m' * 1 ≤ m' * L ^ 3 := Nat.mul_le_mul_left m' h1_le_L3
    have h2 : 1 * (m' * L ^ 3) ≤ d' * (m' * L ^ 3) := Nat.mul_le_mul_right _ hd'
    nlinarith
  unfold bipExtMatchCost bipExtendBothCoreCost
  rw [hLdef]
  have hrew : matchingIters dH u1 * bipExtIterCost l32Cfg d' n m' dH + 30 +
      bipCompactUCost u2 +
      (matchingIters dH u2' * bipExtIterCost l32Cfg d' n m' dH + 30) + 100 =
      (matchingIters dH u1 + matchingIters dH u2') * bipExtIterCost l32Cfg d' n m' dH +
        bipCompactUCost u2 + 160 := by ring
  rw [hrew]
  have h40 : 40 * L * ((2 * l32Cfg.C32 * d' * L ^ 2 + 175) * m') =
      80 * l32Cfg.C32 * d' * m' * L ^ 3 + 7000 * m' * L := by ring
  have hrhs : (80 * l32Cfg.C32 + 8400) * d' * m' * L ^ 3 =
      80 * l32Cfg.C32 * d' * m' * L ^ 3 + 7000 * d' * m' * L ^ 3 + 1400 * d' * m' * L ^ 3 := by
    ring
  linarith

theorem bipExtendBoth_err_add {d' n dH k : ℕ}
    (hk : k ≤ 20 * dH * (Nat.log 2 (max n 2) + 1)) :
    (k : ENNReal) * (((max n 2 : ℕ) : ENNReal) ^ d')⁻¹ +
      ((20 * dH * (Nat.log 2 (max n 2) + 1) : ℕ) : ENNReal) *
        (((max n 2 : ℕ) : ENNReal) ^ d')⁻¹ ≤
    bipExtendBothErr d' n dH := by
  unfold bipExtendBothErr
  rw [← add_mul]
  gcongr
  rw [← Nat.cast_add]
  have hle : k + 20 * dH * (Nat.log 2 (max n 2) + 1) ≤
      40 * dH * (Nat.log 2 (max n 2) + 1) := by
    have h40 : 20 * dH * (Nat.log 2 (max n 2) + 1) + 20 * dH * (Nat.log 2 (max n 2) + 1) =
        40 * dH * (Nat.log 2 (max n 2) + 1) := by ring
    omega
  exact_mod_cast hle

theorem bipExtendBoth_cost_wrapper {l32Cfg : Lemma32Cfg} {d' n m' : ℕ}
    (hd' : 1 ≤ d') (hm' : 1 ≤ m') :
    bipExtendBothCoreCost l32Cfg d' n m' + 100 ≤ bipExtendBothCost l32Cfg d' n m' := by
  unfold bipExtendBothCoreCost bipExtendBothCost
  set L := Nat.log 2 (max n 2) + 1
  have h1 : 1 ≤ d' * m' * L ^ 3 := by
    have hL : 1 ≤ L := by omega
    have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL
    have hdm : 1 ≤ d' * m' := Nat.mul_pos hd' hm'
    exact Nat.mul_pos hdm hL3
  have hrhs : (80 * l32Cfg.C32 + 8500) * d' * m' * L ^ 3 =
      (80 * l32Cfg.C32 + 8400) * d' * m' * L ^ 3 + 100 * (d' * m' * L ^ 3) := by ring
  omega

/-! ### 2. Core two-matching extension (`bipExtendBothCoreProg`) -/

/-- Core two-matching extension on explicit pointers `(baseH, u1Buf, u1Len, u2Buf, u2Len, scr)`:
extends `bipBase` to `U₁`, compacts `U₂` to `U₂'`, and extends `bipBase` to `U₂'`. -/
wram_def bipExtendBothCoreProg (fExtMatch fCompactU : ℕ) (baseH, u1Buf, u1Len, u2Buf, u2Len, scr) {
  r := fExtMatch(baseH, u1Buf, u1Len, scr)
  u2Len := fCompactU(baseH, u2Buf, u2Len)
  r := fExtMatch(baseH, u2Buf, u2Len, scr)
  return 0
}

/-- Bundled input for `bipExtendBothCoreSpec`. -/
structure BipExtBothCoreInput where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ₀ : Fin cfg.m → Option ℕ
  u1L : List ℕ
  u2L : List ℕ

/-- Specification of `bipExtendBothCoreProg`. -/
def bipExtendBothCoreSpec (l32Cfg : Lemma32Cfg) (w : ℕ) : Spec BipExtBothCoreInput where
  pre x args :=
    ⨆ (h : ℕ) (u1P : ℕ) (u2P : ℕ) (scr : ℕ),
      ⌜args = [h, u1P, x.u1L.length, u2P, x.u2L.length, scr] ∧
        x.G.toSimpleGraph.IsBipartite ∧
        2 ≤ x.cfg.Δ ∧ x.cfg.Δ ≤ x.cfg.m ∧
        x.u1L.length ≤ x.cfg.m / x.cfg.Δ ∧ x.u2L.length ≤ x.cfg.m / x.cfg.Δ ∧
        x.u1L.length ≤ x.cfg.m ∧ x.u2L.length ≤ x.cfg.m ∧
        x.u1L.Nodup ∧ x.u2L.Nodup ∧
        (∀ e ∈ x.u1L, e < x.cfg.m) ∧ (∀ e ∈ x.u2L, e < x.cfg.m) ∧
        x.G.IsMatching (edgeFinsetOfList x.cfg.m x.u1L) ∧
        x.G.IsMatching (edgeFinsetOfList x.cfg.m x.u2L) ∧
        (∀ e : Fin x.cfg.m, x.χ₀ e = none ↔
          e ∈ edgeFinsetOfList x.cfg.m x.u1L ∨ e ∈ edgeFinsetOfList x.cfg.m x.u2L) ∧
        x.cfg.m + 1 < 2 ^ w ∧
        l32Cfg.wordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ w⌝ *
      Assn.list u1P (x.u1L ++ List.replicate (x.cfg.m - x.u1L.length) 0) *
      Assn.list u2P (x.u2L ++ List.replicate (x.cfg.m - x.u2L.length) 0) *
      bipBase h x.cfg x.G x.χ₀ *
      Assn.free scr (l32Cfg.scratchSize x.cfg.n x.cfg.m x.cfg.Δ)
  post x args v :=
    ⨆ (h : ℕ) (u1P : ℕ) (u2P : ℕ) (scr : ℕ) (χ₂ : Fin x.cfg.m → Option ℕ),
      ⌜args = [h, u1P, x.u1L.length, u2P, x.u2L.length, scr] ∧ v = 0 ∧
        x.G.IsFullColoring x.cfg.Δ χ₂⌝ *
      Assn.free u1P x.cfg.m * Assn.free u2P x.cfg.m *
      bipBase h x.cfg x.G χ₂ *
      Assn.free scr (l32Cfg.scratchSize x.cfg.n x.cfg.m x.cfg.Δ)

theorem bipExtendBothCoreProg_meetsP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {f fExtMatch fCompactU : ℕ}
    (hp : p.procs[f]? = some (bipExtendBothCoreProg fExtMatch fCompactU))
    {d' : ℕ} (hd' : 1 ≤ d')
    (hExt : MeetsP w p fExtMatch
      ((bipExtendMatchingSpec l32Cfg w).withCost fun x _ =>
        bipExtMatchCost l32Cfg d' x.cfg.n x.cfg.m x.cfg.Δ x.uList.length)
      (fun x _ => (matchingIters x.cfg.Δ x.uList.length : ENNReal) *
        (((max x.cfg.n 2 : ℕ) : ENNReal) ^ d')⁻¹))
    (hComp : Meets w p fCompactU ((bipCompactUSpec w).withCost fun x _ =>
      bipCompactUCost x.2.2.2.length)) :
    MeetsP w p f
      ((bipExtendBothCoreSpec l32Cfg w).withCost fun x _ =>
        bipExtendBothCoreCost l32Cfg d' x.cfg.n x.cfg.m)
      (fun x _ => bipExtendBothErr d' x.cfg.n x.cfg.Δ) := by
  refine ⟨bipExtendBothCoreProg fExtMatch fCompactU, hp, fun x args => ?_⟩
  rcases x with ⟨cfg, G, χ₀, u1L, u2L⟩
  set U₁ := edgeFinsetOfList cfg.m u1L
  set U₂ := edgeFinsetOfList cfg.m u2L
  set δ : ENNReal := (((max cfg.n 2 : ℕ) : ENNReal) ^ d')⁻¹
  set C0 : ℕ := bipExtendBothCoreCost l32Cfg d' cfg.n cfg.m
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (h : ℕ) (u1P : ℕ) (u2P : ℕ) (scr : ℕ),
      ⌜args = [h, u1P, u1L.length, u2P, u2L.length, scr] ∧
        G.toSimpleGraph.IsBipartite ∧ 2 ≤ cfg.Δ ∧ cfg.Δ ≤ cfg.m ∧
        u1L.length ≤ cfg.m / cfg.Δ ∧ u2L.length ≤ cfg.m / cfg.Δ ∧
        u1L.length ≤ cfg.m ∧ u2L.length ≤ cfg.m ∧
        u1L.Nodup ∧ u2L.Nodup ∧
        (∀ e ∈ u1L, e < cfg.m) ∧ (∀ e ∈ u2L, e < cfg.m) ∧
        G.IsMatching U₁ ∧ G.IsMatching U₂ ∧
        (∀ e : Fin cfg.m, χ₀ e = none ↔ e ∈ U₁ ∨ e ∈ U₂) ∧
        cfg.m + 1 < 2 ^ w ∧ l32Cfg.wordBound cfg.n cfg.m cfg.Δ < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ C0 *
        (Assn.list u1P (u1L ++ List.replicate (cfg.m - u1L.length) 0) *
          Assn.list u2P (u2L ++ List.replicate (cfg.m - u2L.length) 0) *
          bipBase h cfg G χ₀ *
          Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ))))
    ?_ fun ρ => by
      simp only [Spec.withCost, bipExtendBothCoreSpec, Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun h => iSup_le fun u1P => iSup_le fun u2P => iSup_le fun scr => ?_
      refine Assn.le_iSup_of h (Assn.le_iSup_of u1P (Assn.le_iSup_of u2P (Assn.le_iSup_of scr ?_)))
      sep_entail
  refine TriP.exists_pre fun h => TriP.exists_pre fun u1P => TriP.exists_pre fun u2P =>
    TriP.exists_pre fun scr => ?_
  refine TriP.pure_pre fun ⟨hargs, hbip, hd2, hdm, hu1d, hu2d, hu1l, hu2l, hnd1, hnd2,
      hlt1, hlt2, hm1, hm2, huncol, hmw, hwb⟩ => ?_
  subst hargs
  set ρ₀ := argRegs [h, u1P, u1L.length, u2P, u2L.length, scr]
  have hK1_le := matchingIters_le_of_matching (Δ := cfg.Δ) (by omega) hnd1 hlt1 hm1
  refine TriP.mono_pre
    (P := fun ρ => ⌜ρ = ρ₀⌝ *
      $ ((C0 : ℤ) - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u1L.length : ℤ)) *
      (((bipExtendMatchingSpec l32Cfg w).withCost fun x _ =>
          bipExtMatchCost l32Cfg d' x.cfg.n x.cfg.m x.cfg.Δ x.uList.length).pre
          ⟨cfg, G, χ₀, u1L, cfg.m⟩ [h, u1P, u1L.length, scr] *
        Assn.list u2P (u2L ++ List.replicate (cfg.m - u2L.length) 0)))
    ?_ fun ρ => by
      simp only [Spec.withCost, bipExtendMatchingSpec, Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of h (Assn.le_iSup_of u1P (Assn.le_iSup_of scr ?_))
      sep_entail
      exact fun e he => (huncol e).mpr (Or.inl he)
  -- 1. `r := fExtMatch(baseH, u1Buf, u1Len, scr)`
  refine (triP_seq_call hExt (r := 6) (args := [.reg 0, .reg 1, .reg 2, .reg 5])
    (x := ⟨cfg, G, χ₀, u1L, cfg.m⟩) (vs := [h, u1P, u1L.length, scr])
    (ρ := ρ₀) (c := (C0 : ℤ) - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u1L.length : ℤ))
    (F := Assn.list u2P (u2L ++ List.replicate (cfg.m - u2L.length) 0))
    (δ₂ := ((20 * cfg.Δ * (Nat.log 2 (max cfg.n 2) + 1) : ℕ) : ENNReal) * δ)
    (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl) EvalsArgs.nil))))
    fun v1 => ?_).mono_bound (bipExtendBoth_err_add hK1_le)
  have hρ₁_eq : Function.update ρ₀ 6 v1 =
      argRegs [h, u1P, u1L.length, u2P, u2L.length, scr, v1] :=
    update_argRegs_snoc [h, u1P, u1L.length, u2P, u2L.length, scr] rfl v1
  simp only [hρ₁_eq]
  set ρ₁ := argRegs [h, u1P, u1L.length, u2P, u2L.length, scr, v1]
  set c₁ : ℤ := (C0 : ℤ) - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u1L.length : ℤ) -
    ((argsSize [.reg 0, .reg 1, .reg 2, .reg 5] : ℤ) + 2)
  -- Unpack `χ₁` and call `fCompactU(baseH, u2Buf, u2Len)`
  refine TriP.mono_pre
    (P := fun ρ' => ⨆ (χ₁ : Fin cfg.m → Option ℕ),
      ⌜G.ExtendsTo cfg.Δ χ₀ χ₁ U₁⌝ *
      (⌜ρ' = ρ₁⌝ * $ (c₁ - (bipCompactUCost u2L.length : ℤ)) *
        (((bipCompactUSpec w).withCost fun x _ => bipCompactUCost x.2.2.2.length).pre
            ⟨cfg, G, χ₁, u2L⟩ [h, u2P, u2L.length] *
          (Assn.free u1P cfg.m *
            Assn.free (u2P + u2L.length) (cfg.m - u2L.length) *
            Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)))))
    ?_ fun ρ' => ?_
  swap
  · simp only [Spec.withCost, bipExtendMatchingSpec, bipCompactUSpec]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (h_1 : ℕ) (uPtr_1 : ℕ) (scrPtr_1 : ℕ) (χ₁ : Fin cfg.m → Option ℕ),
        ⌜[h, u1P, u1L.length, scr] = [h_1, uPtr_1, u1L.length, scrPtr_1] ∧
          v1 = 0 ∧ G.ExtendsTo cfg.Δ χ₀ χ₁ U₁⌝ *
        bipBase h_1 cfg G χ₁ * Assn.free uPtr_1 cfg.m *
        Assn.free scrPtr_1 (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
        Assn.list u2P (u2L ++ List.replicate (cfg.m - u2L.length) 0)) h0 (c0 - c₁) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨h_1, uPtr_1, scrPtr_1, χ₁, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, _, hext1⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, rfl, _, rfl⟩ := heqs
    refine (Assn.iSup_apply _ _ _).mpr ⟨χ₁, Assn.pure_mul_apply.mpr ⟨hext1, ?_⟩⟩
    have hle :
        bipBase h cfg G χ₁ * Assn.free u1P cfg.m *
          Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
          Assn.list u2P (u2L ++ List.replicate (cfg.m - u2L.length) 0) ≤
        $ (-c₁) * (⌜ρ₁ = ρ₁⌝ * $ (c₁ - (bipCompactUCost u2L.length : ℤ)) *
          ((⨆ (h_1 : ℕ) (uPtr_1 : ℕ),
              ⌜[h, u2P, u2L.length] = [h_1, uPtr_1, u2L.length] ∧
                (∀ e ∈ u2L, e < cfg.m) ∧ u2L.length + 1 < 2 ^ w⌝ *
              bipBase h_1 cfg G χ₁ * Assn.list uPtr_1 u2L) *
            $ (bipCompactUCost u2L.length) *
            (Assn.free u1P cfg.m *
              Assn.free (u2P + u2L.length) (cfg.m - u2L.length) *
              Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)))) := by
      rw [list_split_pad]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of h (Assn.le_iSup_of u2P ?_)
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply] at hres
    convert hres using 1; ring
  refine TriP.exists_pre fun χ₁ => TriP.pure_pre fun hext1 => ?_
  -- 2. `u2Len := fCompactU(baseH, u2Buf, u2Len)`
  refine triP_seq_det_call hComp (r := 4) (args := [.reg 0, .reg 3, .reg 4])
    (x := ⟨cfg, G, χ₁, u2L⟩) (vs := [h, u2P, u2L.length])
    (ρ := ρ₁) (c := c₁ - (bipCompactUCost u2L.length : ℤ))
    (F := Assn.free u1P cfg.m * Assn.free (u2P + u2L.length) (cfg.m - u2L.length) *
      Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ))
    (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl) EvalsArgs.nil)))
    fun u2Len' => ?_
  have hρ₂_eq : Function.update ρ₁ 4 u2Len' =
      argRegs [h, u1P, u1L.length, u2P, u2Len', scr, v1] :=
    update_argRegs_set [h, u1P, u1L.length, u2P, u2L.length, scr, v1] (k := 4) (by simp) u2Len'
  simp only [hρ₂_eq]
  set ρ₂ := argRegs [h, u1P, u1L.length, u2P, u2Len', scr, v1]
  set c₂ : ℤ := c₁ - (bipCompactUCost u2L.length : ℤ) - ((argsSize [.reg 0, .reg 3, .reg 4] : ℤ) + 2)
  set u2L' := filterUncolList χ₁ u2L
  have hU2'_eq : edgeFinsetOfList cfg.m u2L' = U₂.filter fun e => χ₁ e = none :=
    edgeFinsetOfList_filterUncol χ₁ u2L
  have hnd2' : u2L'.Nodup := filterUncolList_nodup χ₁ hnd2
  have hlt2' : ∀ e ∈ u2L', e < cfg.m := filterUncolList_lt χ₁ hlt2
  have hlen2'_le : u2L'.length ≤ u2L.length := filterUncolList_length_le χ₁ u2L
  have hm2' : G.IsMatching (edgeFinsetOfList cfg.m u2L') :=
    hm2.subset (hU2'_eq ▸ Finset.filter_subset _ _)
  have huncol2' : ∀ e ∈ edgeFinsetOfList cfg.m u2L', χ₁ e = none := fun e he => by
    rw [hU2'_eq] at he; exact (Finset.mem_filter.mp he).2
  have hK2_le := matchingIters_le_of_matching (Δ := cfg.Δ) (by omega) hnd2' hlt2' hm2'
  -- Unpack `fCompactU` post and call `fExtMatch(baseH, u2Buf, u2Len', scr)`
  refine TriP.mono_pre
    (P := fun ρ' => ⌜u2Len' = u2L'.length⌝ *
      (⌜ρ' = ρ₂⌝ * $ (c₂ - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length : ℤ)) *
        (((bipExtendMatchingSpec l32Cfg w).withCost fun x _ =>
            bipExtMatchCost l32Cfg d' x.cfg.n x.cfg.m x.cfg.Δ x.uList.length).pre
            ⟨cfg, G, χ₁, u2L', cfg.m⟩ [h, u2P, u2L'.length, scr] *
          Assn.free u1P cfg.m)))
    ?_ fun ρ' => ?_
  swap
  · simp only [Spec.withCost, bipCompactUSpec, bipExtendMatchingSpec]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (h_1 : ℕ) (uPtr_1 : ℕ),
        ⌜[h, u2P, u2L.length] = [h_1, uPtr_1, u2L.length] ∧ u2Len' = u2L'.length⌝ *
        bipBase h_1 cfg G χ₁ *
        Assn.list uPtr_1 (u2L' ++ List.replicate (u2L.length - u2L'.length) 0) *
        (Assn.free u1P cfg.m *
          Assn.free (u2P + u2L.length) (cfg.m - u2L.length) *
          Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ))) h0 (c0 - c₂) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨h_1, uPtr_1, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, hu2eq⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, rfl, _⟩ := heqs
    refine Assn.pure_mul_apply.mpr ⟨hu2eq, ?_⟩
    have hrejoin := list_rejoin_pad (uPtr := u2P) hlen2'_le hu2l
    have hle :
        bipBase h cfg G χ₁ *
          Assn.list u2P (u2L' ++ List.replicate (u2L.length - u2L'.length) 0) *
          (Assn.free u1P cfg.m *
            Assn.free (u2P + u2L.length) (cfg.m - u2L.length) *
            Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) ≤
        $ (-c₂) * (⌜ρ₂ = ρ₂⌝ * $ (c₂ - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length : ℤ)) *
          ((⨆ (h_1 : ℕ) (uPtr_1 : ℕ) (scrPtr_1 : ℕ),
              ⌜[h, u2P, u2L'.length, scr] = [h_1, uPtr_1, u2L'.length, scrPtr_1] ∧
                G.toSimpleGraph.IsBipartite ∧ 2 ≤ cfg.Δ ∧ cfg.Δ ≤ cfg.m ∧
                u2L'.length ≤ cfg.m ∧ u2L'.length ≤ cfg.m / cfg.Δ ∧ u2L'.Nodup ∧
                (∀ e ∈ u2L', e < cfg.m) ∧ G.IsMatching (edgeFinsetOfList cfg.m u2L') ∧
                (∀ e ∈ edgeFinsetOfList cfg.m u2L', χ₁ e = none) ∧
                cfg.m + 1 < 2 ^ w ∧ l32Cfg.wordBound cfg.n cfg.m cfg.Δ < 2 ^ w⌝ *
              bipBase h_1 cfg G χ₁ *
              Assn.list uPtr_1 (u2L' ++ List.replicate (cfg.m - u2L'.length) 0) *
              Assn.free scrPtr_1 (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) *
            $ (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length) *
            Assn.free u1P cfg.m)) := by
      have hrearr :
          Assn.list u2P (u2L' ++ List.replicate (u2L.length - u2L'.length) 0) *
            (Assn.free u1P cfg.m *
              Assn.free (u2P + u2L.length) (cfg.m - u2L.length) *
              Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) =
          Assn.list u2P (u2L' ++ List.replicate (cfg.m - u2L'.length) 0) *
            (Assn.free u1P cfg.m *
              Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) := by
        rw [← hrejoin]; ac_rfl
      rw [mul_assoc (bipBase h cfg G χ₁), hrearr]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of h (Assn.le_iSup_of u2P (Assn.le_iSup_of scr ?_))
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply] at hres
    convert hres using 1; ring
  refine TriP.pure_pre fun hu2eq => ?_
  -- 3. `r := fExtMatch(baseH, u2Buf, u2Len', scr)`
  refine (triP_seq_call hExt (r := 6) (args := [.reg 0, .reg 3, .reg 4, .reg 5])
    (x := ⟨cfg, G, χ₁, u2L', cfg.m⟩) (vs := [h, u2P, u2L'.length, scr])
    (ρ := ρ₂) (c := c₂ - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length : ℤ))
    (F := Assn.free u1P cfg.m) (δ₂ := 0)
    (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 4).congr_val (by change u2Len' = u2L'.length; exact hu2eq))
          (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl) EvalsArgs.nil))))
    fun v2 => ?_).mono_bound (by
      rw [add_zero]
      change (matchingIters cfg.Δ u2L'.length : ENNReal) * δ ≤ _
      gcongr)
  -- 4. `return 0`
  have hcost_ok := bipExtendBothCore_cost_le (l32Cfg := l32Cfg) hd' hd2 hdm hu2l hK1_le hK2_le
  refine triP_ret_const (v := 0) (by omega) ?_
  simp only [Spec.withCost, bipExtendMatchingSpec, bipExtendBothCoreSpec, Outcome.value,
    Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun h_1 => iSup_le fun uPtr_1 => iSup_le fun scrPtr_1 => iSup_le fun χ₂ => ?_
  refine Assn.le_iSup_of h (Assn.le_iSup_of u1P (Assn.le_iSup_of u2P
    (Assn.le_iSup_of scr (Assn.le_iSup_of χ₂ ?_))))
  intro h0 c0 hx
  have hx1 := Assn.credits_mul_apply.mp hx
  obtain ⟨⟨heqs, _, hext2⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx1)
  simp only [List.cons.injEq, and_true] at heqs
  obtain ⟨rfl, rfl, _, rfl⟩ := heqs
  have hfull : G.IsFullColoring cfg.Δ χ₂ :=
    isFullColoring_of_extendBoth (fun e _ => huncol e) hext1 (hU2'_eq ▸ hext2)
  have hc2_def : c₂ - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length : ℤ) -
      ((argsSize [.reg 0, .reg 3, .reg 4, .reg 5] : ℤ) + 2) - 2 =
      (C0 : ℤ) - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u1L.length : ℤ) -
      (bipCompactUCost u2L.length : ℤ) -
      (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length : ℤ) - 19 := by
    simp only [c₂, c₁, argsSize, Expr.size]; ring
  have hfin :
      $ (c₂ - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u2L'.length : ℤ) -
          ((argsSize [.reg 0, .reg 3, .reg 4, .reg 5] : ℤ) + 2) - 2) *
        (bipBase h cfg G χ₂ * (Assn.free u2P cfg.m *
          (Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) * Assn.free u1P cfg.m))) ≤
      (⌜[h, u1P, u1L.length, u2P, u2L.length, scr] = [h, u1P, u1L.length, u2P, u2L.length, scr] ∧
          0 = 0 ∧ G.IsFullColoring cfg.Δ χ₂⌝ *
        Assn.free u1P cfg.m * Assn.free u2P cfg.m *
        bipBase h cfg G χ₂ *
        Assn.free scr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) * Assn.gc := by
    rw [hc2_def]
    sep_entail
  simpa only [eq_self_iff_true] using hfin h0 c0 (Assn.credits_mul_apply.mpr hmem)

/-! ### 3. Work-buffer wrapper (`bipExtendBothProg`) -/

/-- Wrapper around `bipExtendBothCoreProg` that reads `u1Len, u2Len` from `work[0..1]` and
computes the sequential `work` offsets `(locU, u1Buf, u2Buf, baseH, scr)`. -/
wram_def bipExtendBothProg (fExtBothCore : ℕ) (n, m', dH, work) {
  u1Len := mem[work]
  u2Len := mem[work + 1]
  locU := work + n + 7
  u1Buf := locU + 2 * m'
  u2Buf := locU + 3 * m'
  baseH := locU + 4 * m'
  scr := baseH + n * dH + n + 4 * dH + 14 * m' + 22
  r := fExtBothCore(baseH, u1Buf, u1Len, u2Buf, u2Len, scr)
  return 0
}

/-- Bundled input for `bipExtendBothSpec`. -/
structure BipExtBothInput where
  n : ℕ
  m' : ℕ
  dH : ℕ
  G : EdgeGraph (Fin n) (Fin m')
  χ₀ : Fin m' → Option ℕ
  u1L : List ℕ
  u2L : List ℕ

/-- Specification of `bipExtendBothProg`. -/
def bipExtendBothSpec (l32Cfg : Lemma32Cfg) (w : ℕ) : Spec BipExtBothInput where
  pre x args :=
    ⨆ (work : ℕ),
      let locU := work + x.n + 7
      let locV := locU + x.m'
      let u1Buf := locU + 2 * x.m'
      let u2Buf := locU + 3 * x.m'
      let baseH := locU + 4 * x.m'
      let scr := baseH + bipBaseSpace x.n x.m' x.dH
      let cfg := BipBaseCfg.sequential baseH x.n x.m' x.dH locU locV
      ⌜args = [x.n, x.m', x.dH, work] ∧
        x.G.toSimpleGraph.IsBipartite ∧
        2 ≤ x.dH ∧ x.dH ≤ x.m' ∧
        x.u1L.length ≤ x.m' / x.dH ∧ x.u2L.length ≤ x.m' / x.dH ∧
        x.u1L.length ≤ x.m' ∧ x.u2L.length ≤ x.m' ∧
        x.u1L.Nodup ∧ x.u2L.Nodup ∧
        (∀ e ∈ x.u1L, e < x.m') ∧ (∀ e ∈ x.u2L, e < x.m') ∧
        x.G.IsMatching (edgeFinsetOfList x.m' x.u1L) ∧
        x.G.IsMatching (edgeFinsetOfList x.m' x.u2L) ∧
        (∀ e : Fin x.m', x.χ₀ e = none ↔
          e ∈ edgeFinsetOfList x.m' x.u1L ∨ e ∈ edgeFinsetOfList x.m' x.u2L) ∧
        work + ((x.n + 7) + 4 * x.m' + bipBaseSpace x.n x.m' x.dH) < 2 ^ w ∧
        l32Cfg.wordBound x.n x.m' x.dH < 2 ^ w⌝ *
      (work ↦ x.u1L.length) * (work + 1 ↦ x.u2L.length) *
      Assn.list u1Buf (x.u1L ++ List.replicate (x.m' - x.u1L.length) 0) *
      Assn.list u2Buf (x.u2L ++ List.replicate (x.m' - x.u2L.length) 0) *
      bipBase baseH cfg x.G x.χ₀ *
      Assn.free scr (l32Cfg.scratchSize x.n x.m' x.dH)
  post x args v :=
    ⨆ (work : ℕ) (χ₂ : Fin x.m' → Option ℕ),
      let locU := work + x.n + 7
      let locV := locU + x.m'
      let u1Buf := locU + 2 * x.m'
      let u2Buf := locU + 3 * x.m'
      let baseH := locU + 4 * x.m'
      let scr := baseH + bipBaseSpace x.n x.m' x.dH
      let cfg := BipBaseCfg.sequential baseH x.n x.m' x.dH locU locV
      ⌜args = [x.n, x.m', x.dH, work] ∧ v = 0 ∧
        x.G.IsFullColoring x.dH χ₂⌝ *
      (work ↦ x.u1L.length) * (work + 1 ↦ x.u2L.length) *
      Assn.free u1Buf x.m' * Assn.free u2Buf x.m' *
      bipBase baseH cfg x.G χ₂ *
      Assn.free scr (l32Cfg.scratchSize x.n x.m' x.dH)

theorem bipExtendBothProg_meetsP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {f fExtBothCore : ℕ}
    (hp : p.procs[f]? = some (bipExtendBothProg fExtBothCore))
    {d' : ℕ} (hd' : 1 ≤ d')
    (hCore : MeetsP w p fExtBothCore
      ((bipExtendBothCoreSpec l32Cfg w).withCost fun x _ =>
        bipExtendBothCoreCost l32Cfg d' x.cfg.n x.cfg.m)
      (fun x _ => bipExtendBothErr d' x.cfg.n x.cfg.Δ)) :
    MeetsP w p f
      ((bipExtendBothSpec l32Cfg w).withCost fun x _ =>
        bipExtendBothCost l32Cfg d' x.n x.m')
      (fun x _ => bipExtendBothErr d' x.n x.dH) := by
  refine ⟨bipExtendBothProg fExtBothCore, hp, fun x args => ?_⟩
  rcases x with ⟨n, m', dH, G, χ₀, u1L, u2L⟩
  set U₁ := edgeFinsetOfList m' u1L
  set U₂ := edgeFinsetOfList m' u2L
  set C0 : ℕ := bipExtendBothCost l32Cfg d' n m'
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (work : ℕ),
      let locU := work + n + 7
      let locV := locU + m'
      let u1Buf := locU + 2 * m'
      let u2Buf := locU + 3 * m'
      let baseH := locU + 4 * m'
      let scr := baseH + bipBaseSpace n m' dH
      let cfg := BipBaseCfg.sequential baseH n m' dH locU locV
      ⌜args = [n, m', dH, work] ∧
        G.toSimpleGraph.IsBipartite ∧ 2 ≤ dH ∧ dH ≤ m' ∧
        u1L.length ≤ m' / dH ∧ u2L.length ≤ m' / dH ∧
        u1L.length ≤ m' ∧ u2L.length ≤ m' ∧
        u1L.Nodup ∧ u2L.Nodup ∧
        (∀ e ∈ u1L, e < m') ∧ (∀ e ∈ u2L, e < m') ∧
        G.IsMatching U₁ ∧ G.IsMatching U₂ ∧
        (∀ e : Fin m', χ₀ e = none ↔ e ∈ U₁ ∨ e ∈ U₂) ∧
        work + ((n + 7) + 4 * m' + bipBaseSpace n m' dH) < 2 ^ w ∧
        l32Cfg.wordBound n m' dH < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ C0 *
        ((work ↦ u1L.length) * (work + 1 ↦ u2L.length) *
        Assn.list u1Buf (u1L ++ List.replicate (m' - u1L.length) 0) *
        Assn.list u2Buf (u2L ++ List.replicate (m' - u2L.length) 0) *
        bipBase baseH cfg G χ₀ *
        Assn.free scr (l32Cfg.scratchSize n m' dH))))
    ?_ fun ρ => by
      simp only [Spec.withCost, bipExtendBothSpec, Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun work => Assn.le_iSup_of work ?_
      sep_entail
  refine TriP.exists_pre fun work => ?_
  refine TriP.pure_pre fun ⟨hargs, hbip, hdH2, hdHm, hu1div, hu2div, hu1le, hu2le,
      hnd1, hnd2, hlt1, hlt2, hm1, hm2, huncol, hspace, hwb⟩ => ?_
  subst hargs
  set locU := work + n + 7
  set locV := locU + m'
  set u1Buf := locU + 2 * m'
  set u2Buf := locU + 3 * m'
  set baseH := locU + 4 * m'
  set scr := baseH + bipBaseSpace n m' dH
  set cfg := BipBaseCfg.sequential baseH n m' dH locU locV
  have hsp : bipBaseSpace n m' dH = n * dH + n + 4 * dH + 14 * m' + 22 := rfl
  have hscr_eq : scr = baseH + n * dH + n + 4 * dH + 14 * m' + 22 := by omega
  have hlt_w : scr < 2 ^ w := by omega
  set H0 : Assn := (work ↦ u1L.length) * (work + 1 ↦ u2L.length) *
    Assn.list u1Buf (u1L ++ List.replicate (m' - u1L.length) 0) *
    Assn.list u2Buf (u2L ++ List.replicate (m' - u2L.length) 0) *
    bipBase baseH cfg G χ₀ *
    Assn.free scr (l32Cfg.scratchSize n m' dH)
  change TriP w p (fun ρ' => ⌜ρ' = argRegs [n, m', dH, work]⌝ * $ C0 * H0) _ _ _
  -- 7 pointer-setup assignments
  refine triP_seq_assign_eq (r := 4) (v := u1L.length)
    (EvalsTo.load ((EvalsTo.reg 3).congr_val (show argRegs _ 3 = work from rfl))
      (le_pt_top (B := (work + 1 ↦ u2L.length) *
        Assn.list u1Buf (u1L ++ List.replicate (m' - u1L.length) 0) *
        Assn.list u2Buf (u2L ++ List.replicate (m' - u2L.length) 0) *
        bipBase baseH cfg G χ₀ * Assn.free scr (l32Cfg.scratchSize n m' dH))
        (by simp only [H0]; sep_entail)))
    (update_argRegs_snoc [n, m', dH, work] rfl u1L.length) ?_
  refine triP_seq_assign_eq (r := 5) (v := u2L.length)
    (EvalsTo.load (EvalsTo.add ((EvalsTo.reg 3).congr_val (show argRegs _ 3 = work from rfl))
        (EvalsTo.const (show 1 < 2 ^ w by omega)) (by omega))
      (le_pt_top (B := (work ↦ u1L.length) *
        Assn.list u1Buf (u1L ++ List.replicate (m' - u1L.length) 0) *
        Assn.list u2Buf (u2L ++ List.replicate (m' - u2L.length) 0) *
        bipBase baseH cfg G χ₀ * Assn.free scr (l32Cfg.scratchSize n m' dH))
        (by simp only [H0]; sep_entail)))
    (update_argRegs_snoc [n, m', dH, work, u1L.length] rfl u2L.length) ?_
  refine triP_seq_assign_eq (r := 6) (v := locU)
    (EvalsTo.add (EvalsTo.add ((EvalsTo.reg 3).congr_val (show argRegs _ 3 = work from rfl))
        ((EvalsTo.reg 0).congr_val (show argRegs _ 0 = n from rfl)) (by omega))
      (EvalsTo.const (show 7 < 2 ^ w by omega)) (by omega))
    (update_argRegs_snoc [n, m', dH, work, u1L.length, u2L.length] rfl locU) ?_
  refine triP_seq_assign_eq (r := 7) (v := u1Buf)
    (EvalsTo.add ((EvalsTo.reg 6).congr_val (show argRegs _ 6 = locU from rfl))
      (EvalsTo.mul (EvalsTo.const (show 2 < 2 ^ w by omega))
        ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = m' from rfl)) (by omega)) (by omega))
    (update_argRegs_snoc [n, m', dH, work, u1L.length, u2L.length, locU] rfl u1Buf) ?_
  refine triP_seq_assign_eq (r := 8) (v := u2Buf)
    (EvalsTo.add ((EvalsTo.reg 6).congr_val (show argRegs _ 6 = locU from rfl))
      (EvalsTo.mul (EvalsTo.const (show 3 < 2 ^ w by omega))
        ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = m' from rfl)) (by omega)) (by omega))
    (update_argRegs_snoc [n, m', dH, work, u1L.length, u2L.length, locU, u1Buf] rfl u2Buf) ?_
  refine triP_seq_assign_eq (r := 9) (v := baseH)
    (EvalsTo.add ((EvalsTo.reg 6).congr_val (show argRegs _ 6 = locU from rfl))
      (EvalsTo.mul (EvalsTo.const (show 4 < 2 ^ w by omega))
        ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = m' from rfl)) (by omega)) (by omega))
    (update_argRegs_snoc [n, m', dH, work, u1L.length, u2L.length, locU, u1Buf, u2Buf] rfl baseH) ?_
  refine triP_seq_assign_eq (r := 10) (v := scr)
    (by
      rw [hscr_eq]
      exact EvalsTo.add
        (EvalsTo.add
          (EvalsTo.add
            (EvalsTo.add
              (EvalsTo.add ((EvalsTo.reg 9).congr_val (show argRegs _ 9 = baseH from rfl))
                (EvalsTo.mul ((EvalsTo.reg 0).congr_val (show argRegs _ 0 = n from rfl))
                  ((EvalsTo.reg 2).congr_val (show argRegs _ 2 = dH from rfl)) (by omega)) (by omega))
              ((EvalsTo.reg 0).congr_val (show argRegs _ 0 = n from rfl)) (by omega))
            (EvalsTo.mul (EvalsTo.const (show 4 < 2 ^ w by omega))
              ((EvalsTo.reg 2).congr_val (show argRegs _ 2 = dH from rfl)) (by omega)) (by omega))
          (EvalsTo.mul (EvalsTo.const (show 14 < 2 ^ w by omega))
            ((EvalsTo.reg 1).congr_val (show argRegs _ 1 = m' from rfl)) (by omega)) (by omega))
        (EvalsTo.const (show 22 < 2 ^ w by omega)) (by omega))
    (update_argRegs_snoc [n, m', dH, work, u1L.length, u2L.length, locU, u1Buf, u2Buf, baseH] rfl scr) ?_
  set ρ₇ := argRegs [n, m', dH, work, u1L.length, u2L.length, locU, u1Buf, u2Buf, baseH, scr]
  set c₇ : ℤ := (C0 : ℤ) - 57
  refine TriP.mono_pre
    (P := fun ρ' => ⌜ρ' = ρ₇⌝ * $ (c₇ - (bipExtendBothCoreCost l32Cfg d' n m' : ℤ)) *
      (((bipExtendBothCoreSpec l32Cfg w).withCost fun x _ =>
          bipExtendBothCoreCost l32Cfg d' x.cfg.n x.cfg.m).pre
          ⟨cfg, G, χ₀, u1L, u2L⟩ [baseH, u1Buf, u1L.length, u2Buf, u2L.length, scr] *
        ((work ↦ u1L.length) * (work + 1 ↦ u2L.length))))
    ?_ fun ρ' => by
      have hc7_eq :
          (C0 : ℤ) - (((Expr.reg 3).load.size : ℤ) + 2) -
            (((Expr.bin .add (.reg 3) (.const 1)).load.size : ℤ) + 2) -
            (((Expr.bin .add (.bin .add (.reg 3) (.reg 0)) (.const 7)).size : ℤ) + 2) -
            (((Expr.bin .add (.reg 6) (.bin .mul (.const 2) (.reg 1))).size : ℤ) + 2) -
            (((Expr.bin .add (.reg 6) (.bin .mul (.const 3) (.reg 1))).size : ℤ) + 2) -
            (((Expr.bin .add (.reg 6) (.bin .mul (.const 4) (.reg 1))).size : ℤ) + 2) -
            (((Expr.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.reg 9)
                (.bin .mul (.reg 0) (.reg 2))) (.reg 0)) (.bin .mul (.const 4) (.reg 2)))
                (.bin .mul (.const 14) (.reg 1))) (.const 22)).size : ℤ) + 2) = c₇ := by
        simp only [Expr.size, c₇]; push_cast; ring
      have hρ7_eq : argRegs ([n, m', dH, work, u1L.length, u2L.length, locU, u1Buf, u2Buf, baseH] ++
          [scr]) = ρ₇ := rfl
      rw [hc7_eq, hρ7_eq]
      simp only [H0, Spec.withCost, bipExtendBothCoreSpec, Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of baseH (Assn.le_iSup_of u1Buf (Assn.le_iSup_of u2Buf
        (Assn.le_iSup_of scr ?_)))
      rw [show bipExtendBothCoreCost l32Cfg d' cfg.n cfg.m = bipExtendBothCoreCost l32Cfg d' n m'
            from rfl,
          show l32Cfg.scratchSize cfg.n cfg.m cfg.Δ = l32Cfg.scratchSize n m' dH from rfl]
      sep_entail
      · exact hdH2
      · exact hdHm
      · exact hu1div
      · exact hu2div
      · exact hu1le
      · exact hu2le
      · dsimp only [cfg, BipBaseCfg.sequential]; omega
      · exact hwb
  -- Single call to `fExtBothCore`, then `return 0`
  refine (triP_seq_call hCore (r := 11) (args := [.reg 9, .reg 7, .reg 4, .reg 8, .reg 5, .reg 10])
    (x := ⟨cfg, G, χ₀, u1L, u2L⟩) (vs := [baseH, u1Buf, u1L.length, u2Buf, u2L.length, scr])
    (ρ := ρ₇) (c := c₇ - (bipExtendBothCoreCost l32Cfg d' n m' : ℤ))
    (F := (work ↦ u1L.length) * (work + 1 ↦ u2L.length)) (δ₂ := 0)
    (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 10).congr_val rfl) EvalsArgs.nil))))))
    fun v => ?_).mono_bound (by rw [add_zero]; exact le_rfl)
  have hcw := bipExtendBoth_cost_wrapper (l32Cfg := l32Cfg) (d' := d') (n := n) (m' := m')
    hd' (by omega)
  refine triP_ret_const (v := 0) (by omega) ?_
  simp only [Spec.withCost, bipExtendBothCoreSpec, bipExtendBothSpec, Outcome.value,
    Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun h_1 => iSup_le fun u1_1 => iSup_le fun u2_1 => iSup_le fun scr_1 =>
    iSup_le fun χ₂ => ?_
  refine Assn.le_iSup_of work (Assn.le_iSup_of χ₂ ?_)
  intro h0 c0 hx
  have hx1 := Assn.credits_mul_apply.mp hx
  obtain ⟨⟨heqs, _, hfull⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx1)
  simp only [List.cons.injEq, and_true] at heqs
  obtain ⟨rfl, rfl, _, rfl, _, rfl⟩ := heqs
  have hc_rem : c₇ - (bipExtendBothCoreCost l32Cfg d' n m' : ℤ) -
      ((argsSize [.reg 9, .reg 7, .reg 4, .reg 8, .reg 5, .reg 10] : ℤ) + 2) - 2 =
      (C0 : ℤ) - (bipExtendBothCoreCost l32Cfg d' n m' : ℤ) - 67 := by
    simp only [c₇, argsSize, Expr.size]; ring
  have hfin :
      $ (c₇ - (bipExtendBothCoreCost l32Cfg d' n m' : ℤ) -
          ((argsSize [.reg 9, .reg 7, .reg 4, .reg 8, .reg 5, .reg 10] : ℤ) + 2) - 2) *
        (Assn.free u1Buf m' * (Assn.free u2Buf m' * (bipBase baseH cfg G χ₂ *
          (Assn.free scr (l32Cfg.scratchSize n m' dH) *
            ((work ↦ u1L.length) * (work + 1 ↦ u2L.length)))))) ≤
      (⌜[n, m', dH, work] = [n, m', dH, work] ∧ 0 = 0 ∧ G.IsFullColoring dH χ₂⌝ *
        (work ↦ u1L.length) * (work + 1 ↦ u2L.length) *
        Assn.free u1Buf m' * Assn.free u2Buf m' *
        bipBase baseH cfg G χ₂ *
        Assn.free scr (l32Cfg.scratchSize n m' dH)) * Assn.gc := by
    rw [hc_rem]
    sep_entail
  simpa only [eq_self_iff_true] using hfin h0 c0 (Assn.credits_mul_apply.mpr hmem)

end Sec3Top

end Vizing
