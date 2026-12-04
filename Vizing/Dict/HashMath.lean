module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Hash families and Barrett reduction

This file proves the pure-mathematics foundations for the hash functions of the dynamic dictionary
(Proposition 5.6):

1. **Multiply-shift 2-universality** (`mulShift_collision_card`, `mulShiftPair_collision_card`):
   For bit-widths `q ≤ m`, the hash `h_a(x) = ((a * x) % 2^(2*m)) / 2^(2*m - q)` (and its
   two-word pair form `((a1 * k1 + a2 * k2) % 2^(2*m)) / 2^(2*m - q)`) has collision probability at
   most `2 / 2^q` on any pair of distinct keys `< 2^m`, with no primes and no division.
2. **Barrett reduction** (`barrett_eq_mod`):
   For base `B ≥ 2`, `M ≥ 1`, `B^(M - 1) < p < B^M`, `μ = B^(2*M) / p`, and `X < B^(2*M)`,
   two conditional subtractions after the approximate quotient `q3 = (X / B^(M - 1)) * μ / B^(M + 1)`
   compute `X % p` exactly.
3. **Polynomial `d`-wise independence over `ZMod p`** (`polyEval_bijective`,
   `polyEval_uniform`, `polyHashMod_marginals`):
   For prime `p`, evaluating a random polynomial of degree `< d` at `d` distinct points of `ZMod p`
   is a bijection on `Fin d → ZMod p`, hence exactly `d`-wise independent and uniform. Reducing
   modulo `s` preserves `d`-wise independence with each bucket probability in
   `[⌊p/s⌋/p, ⌈p/s⌉/p]`.
-/

@[expose] public section

namespace Vizing.Dict

open Finset

/-! ### 1. Multiply-shift 2-universality -/

/-- One-word multiply-shift hash: maps `x < 2^m` to `[0, 2^q)` using multiplier `a < 2^(2*m)`. -/
def mulShift (m q a x : ℕ) : ℕ :=
  (a * x % 2 ^ (2 * m)) / 2 ^ (2 * m - q)

/-- Two-word multiply-shift hash: maps `(k1, k2) ∈ [0, 2^m)^2` to `[0, 2^q)` using
`a1, a2 < 2^(2*m)`. -/
def mulShiftPair (m q a1 a2 k1 k2 : ℕ) : ℕ :=
  ((a1 * k1 + a2 * k2) % 2 ^ (2 * m)) / 2 ^ (2 * m - q)

theorem mulShift_lt {m q a x : ℕ} (hq : q ≤ 2 * m) : mulShift m q a x < 2 ^ q := by
  unfold mulShift
  have h1 : a * x % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (2 * m) = 2 ^ q * 2 ^ (2 * m - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← h2]; exact h1)

theorem mulShiftPair_lt {m q a1 a2 k1 k2 : ℕ} (hq : q ≤ 2 * m) :
    mulShiftPair m q a1 a2 k1 k2 < 2 ^ q := by
  unfold mulShiftPair
  have h1 : (a1 * k1 + a2 * k2) % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (2 * m) = 2 ^ q * 2 ^ (2 * m - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← h2]; exact h1)

/-- If two numbers `< N` have the same quotient by `W`, their difference mod `N` lies in
`[0, W) ∪ (N - W, N)`. -/
private theorem zmod_diff_of_div_eq {N W u v : ℕ} (hW : 0 < W) (hu : u < N) (hv : v < N)
    (hdiv : u / W = v / W) :
    ((u : ZMod N) - (v : ZMod N)).val < W ∨ N - W < ((u : ZMod N) - (v : ZMod N)).val := by
  have : NeZero N := ⟨by omega⟩
  have hdist : (u ≤ v ∧ v - u < W) ∨ (v ≤ u ∧ u - v < W) := by
    have hu' := Nat.div_add_mod u W
    have hv' := Nat.div_add_mod v W
    have hmu := Nat.mod_lt u hW
    have hmv := Nat.mod_lt v hW
    rw [hdiv] at hu'
    omega
  rcases hdist with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
  · by_cases heq : u = v
    · left; subst heq; simp [hW]
    · right
      have hcast : ((u : ZMod N) - (v : ZMod N)) = ((N - (v - u) : ℕ) : ZMod N) := by
        have h1 : (N - (v - u) + v : ℕ) = u + N := by omega
        have h2 : ((N - (v - u) : ℕ) : ZMod N) + (v : ZMod N) = (u : ZMod N) := by
          rw [← Nat.cast_add, h1, Nat.cast_add, ZMod.natCast_self, add_zero]
        exact (eq_sub_of_add_eq h2).symm
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
  · left
    have hcast : ((u : ZMod N) - (v : ZMod N)) = ((u - v : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hle]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    exact hlt

/-- Count of elements in `ZMod N` whose `.val` lies in `[0, W) ∪ (N - W, N)` and satisfies a
fixed residue modulo `G` where `G ∣ W` and `W ∣ N`. -/
private theorem card_bad_coset {N W G r : ℕ} [NeZero N] (hG : 0 < G) (hGW : G ∣ W) (hWN : W ∣ N)
    (hN : 0 < N) :
    ((Finset.univ : Finset (ZMod N)).filter fun z =>
      (z.val < W ∨ N - W < z.val) ∧ z.val % G = r % G).card ≤ 2 * (W / G) := by
  set A := (Finset.univ : Finset (ZMod N)).filter fun z => z.val < W ∧ z.val % G = r % G
  set B := (Finset.univ : Finset (ZMod N)).filter fun z => N - W < z.val ∧ z.val % G = r % G
  have hsub : ((Finset.univ : Finset (ZMod N)).filter fun z =>
      (z.val < W ∨ N - W < z.val) ∧ z.val % G = r % G) ⊆ A ∪ B := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_union, A, B] at hz ⊢
    tauto
  have hA : A.card ≤ W / G := by
    -- Map `z ↦ z.val / G`, which is injective on `A` and lands in `Finset.range (W / G)`.
    have hcard := Finset.card_le_card_of_injOn (fun z : ZMod N => z.val / G)
      (s := A) (t := Finset.range (W / G))
      (fun z hz => by
        simp only [A, Finset.mem_coe, mem_filter, mem_univ, true_and, mem_range] at hz ⊢
        obtain ⟨q, hq⟩ := hGW
        rw [hq, Nat.mul_div_cancel_left _ hG]
        exact (Nat.div_lt_iff_lt_mul hG).2 (by rw [mul_comm q G, ← hq]; exact hz.1))
      (fun z₁ hz₁ z₂ hz₂ heq => by
        simp only [A, Finset.mem_coe, mem_filter, mem_univ, true_and] at hz₁ hz₂
        apply ZMod.val_injective
        have h1 := Nat.div_add_mod z₁.val G
        have h2 := Nat.div_add_mod z₂.val G
        dsimp only at heq
        rw [heq, hz₁.2, ← hz₂.2] at h1
        omega)
    simpa using hcard
  have hB : B.card ≤ W / G := by
    -- Map `z ↦ (z.val - (N - W)) / G`, injective on `B` and landing in `Finset.range (W / G)`.
    have hWN_le : W ≤ N := Nat.le_of_dvd hN hWN
    have hG_dvd_NW : G ∣ (N - W) := Nat.dvd_sub (dvd_trans hGW hWN) hGW
    have hcard := Finset.card_le_card_of_injOn (fun z : ZMod N => (z.val - (N - W)) / G)
      (s := B) (t := Finset.range (W / G))
      (fun z hz => by
        simp only [B, Finset.mem_coe, mem_filter, mem_univ, true_and, mem_range] at hz ⊢
        have hzN : z.val < N := ZMod.val_lt z
        obtain ⟨q, hq⟩ := hGW
        rw [hq, Nat.mul_div_cancel_left _ hG]
        exact (Nat.div_lt_iff_lt_mul hG).2 (by rw [mul_comm q G, ← hq]; omega))
      (fun z₁ hz₁ z₂ hz₂ heq => by
        simp only [B, Finset.mem_coe, mem_filter, mem_univ, true_and] at hz₁ hz₂
        apply ZMod.val_injective
        obtain ⟨k, hk⟩ := hG_dvd_NW
        have hm1 : (z₁.val - (N - W)) % G = z₁.val % G := by
          have : z₁.val = (z₁.val - (N - W)) + G * k := by omega
          conv_rhs => rw [this, Nat.add_mul_mod_self_left]
        have hm2 : (z₂.val - (N - W)) % G = z₂.val % G := by
          have : z₂.val = (z₂.val - (N - W)) + G * k := by omega
          conv_rhs => rw [this, Nat.add_mul_mod_self_left]
        have h1 := Nat.div_add_mod (z₁.val - (N - W)) G
        have h2 := Nat.div_add_mod (z₂.val - (N - W)) G
        dsimp only at heq
        rw [heq, hm1, hz₁.2, ← hz₂.2, ← hm2] at h1
        omega)
    simpa using hcard
  calc ((Finset.univ : Finset (ZMod N)).filter fun z =>
          (z.val < W ∨ N - W < z.val) ∧ z.val % G = r % G).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ W / G + W / G := Nat.add_le_add hA hB
    _ = 2 * (W / G) := by ring

/-- Counting solutions `a ∈ ZMod (2^n)` to `a * d + t ∈ Bad`, where `d ≠ 0` has `2`-adic
valuation `e < n` with `2^e ∣ W` and `W ∣ 2^n`. -/
private theorem card_mul_add_bad {n W Δ : ℕ} (hWN : W ∣ 2 ^ n)
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < W) (sign : Bool) (t : ZMod (2 ^ n)) :
    let d : ZMod (2 ^ n) := if sign then (Δ : ZMod (2 ^ n)) else -(Δ : ZMod (2 ^ n))
    ((Finset.univ : Finset (ZMod (2 ^ n))).filter fun a =>
      (a * d + t).val < W ∨ 2 ^ n - W < (a * d + t).val).card ≤ 2 * W := by
  intro d
  have hN_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have : NeZero (2 ^ n) := ⟨by omega⟩
  -- Factor `Δ = 2 ^ e * u` with `u` odd.
  let e := Δ.factorization 2
  let u := Δ / 2 ^ e
  have he_dvd : 2 ^ e ∣ Δ := Nat.ordProj_dvd Δ 2
  have hΔ_eq : 2 ^ e * u = Δ := Nat.mul_div_cancel' he_dvd
  have hu_odd : ¬ 2 ∣ u := by
    intro h2
    have h2e : 2 ^ (e + 1) ∣ Δ := by
      rw [pow_succ, ← hΔ_eq]
      exact mul_dvd_mul_left (2 ^ e) h2
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2e
    omega
  have hu_coprime : Nat.Coprime u (2 ^ n) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu_odd |>.symm.pow_right n
  have he_lt_W : 2 ^ e < W := lt_of_le_of_lt (Nat.le_of_dvd hΔ_pos he_dvd) hΔ_lt
  -- Since `W ∣ 2^n`, `W = 2^w_exp`, and `2^e < W` implies `2^e ∣ W`.
  have hGW : 2 ^ e ∣ W := by
    obtain ⟨w_exp, hw_le, hw_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hWN
    rw [hw_eq]
    refine Nat.pow_dvd_pow 2 ?_
    by_contra hgt
    have : W ≤ 2 ^ e := by
      rw [hw_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hGN : 2 ^ e ∣ 2 ^ n := dvd_trans hGW hWN
  -- The unit `v = ± u` in `ZMod (2^n)` acts bijectively by multiplication.
  let v : ZMod (2 ^ n) := if sign then (u : ZMod (2 ^ n)) else -(u : ZMod (2 ^ n))
  have hv_unit : IsUnit v := by
    have hu_unit : IsUnit (u : ZMod (2 ^ n)) := (ZMod.isUnit_iff_coprime u (2 ^ n)).2 hu_coprime
    cases sign <;> simp [v, hu_unit]
  have hd_eq : d = ((2 ^ e : ℕ) : ZMod (2 ^ n)) * v := by
    cases sign <;> simp only [d, v, ↓reduceIte, Bool.false_eq_true, ← hΔ_eq, Nat.cast_mul, mul_neg]
  -- Define `f a = a * d + t`. Its image lies in the bad coset with residue `t.val % 2^e`,
  -- and every fiber has size at most `2^e`.
  let S := (Finset.univ : Finset (ZMod (2 ^ n))).filter fun a =>
    (a * d + t).val < W ∨ 2 ^ n - W < (a * d + t).val
  let T := (Finset.univ : Finset (ZMod (2 ^ n))).filter fun z =>
    (z.val < W ∨ 2 ^ n - W < z.val) ∧ z.val % 2 ^ e = t.val % 2 ^ e
  have hmap : ∀ a ∈ S, a * d + t ∈ T := by
    intro a ha
    simp only [S, T, mem_filter, mem_univ, true_and] at ha ⊢
    refine ⟨ha, ?_⟩
    -- Show `(a * d + t).val % 2^e = t.val % 2^e` because `2^e ∣ (a * d).val` and `2^e ∣ 2^n`.
    have hmul : (a * d + t).val ≡ (a.val * d.val + t.val) [MOD 2 ^ n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    have hmodG : (a * d + t).val ≡ (a.val * d.val + t.val) [MOD 2 ^ e] := hmul.of_dvd hGN
    have hd_modG : d.val % 2 ^ e = 0 := by
      rw [hd_eq]
      have h1 : (((2 ^ e : ℕ) : ZMod (2 ^ n)) * v).val ≡ 2 ^ e * v.val [MOD 2 ^ n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp
      have h2 := h1.of_dvd hGN
      change _ % 2 ^ e = _
      rw [h2, Nat.mul_mod_right]
    change (a * d + t).val % 2 ^ e = t.val % 2 ^ e
    rw [hmodG, Nat.add_mod, Nat.mul_mod, hd_modG, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
  -- Each fiber `{a | a * d + t = z}` has size at most `2^e`.
  have hfiber : ∀ z ∈ T, (S.filter fun a => a * d + t = z).card ≤ 2 ^ e := by
    intro z _
    -- If `a₁ * d + t = z` and `a₂ * d + t = z`, then `(a₁ - a₂) * 2^e * v = 0` in `ZMod (2^n)`,
    -- so `2^n ∣ (a₁ - a₂).val * 2^e`, hence `(2^n / 2^e) ∣ (a₁ - a₂).val`.
    obtain ⟨qN, hqN⟩ := hGN
    have hqN_pos : 0 < qN := Nat.pos_of_ne_zero fun h => by simp [h] at hqN
    by_cases hne : (S.filter fun a => a * d + t = z).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀_eq : a₀ * d + t = z := (mem_filter.mp ha₀).2
      have hcard := Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a - a₀).val / qN)
        (s := S.filter fun a => a * d + t = z) (t := Finset.range (2 ^ e))
        (fun a ha => by
          simp only [Finset.mem_coe, mem_range]
          have hlt : (a - a₀).val < 2 ^ n := ZMod.val_lt _
          exact (Nat.div_lt_iff_lt_mul hqN_pos).2 (by rw [← hqN]; exact hlt))
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have he1 : a₁ * d + t = z := (mem_filter.mp (Finset.mem_coe.mp ha₁)).2
          have he2 : a₂ * d + t = z := (mem_filter.mp (Finset.mem_coe.mp ha₂)).2
          have hsub : ∀ a, a * d + t = z → qN ∣ (a - a₀).val := by
            intro a ha
            have h0 : (a - a₀) * d = 0 := by
              rw [sub_mul, sub_eq_zero]
              exact add_right_cancel (ha.trans ha₀_eq.symm)
            rw [hd_eq, ← mul_assoc] at h0
            have h0' : (a - a₀) * ((2 ^ e : ℕ) : ZMod (2 ^ n)) = 0 := by
              obtain ⟨uv, huv⟩ := hv_unit
              rw [← huv] at h0
              exact (Units.mul_left_eq_zero uv).mp h0
            have hdvd : 2 ^ n ∣ (a - a₀).val * 2 ^ e := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
              exact h0'
            have hdvd' : qN * 2 ^ e ∣ (a - a₀).val * 2 ^ e := by rwa [mul_comm qN, ← hqN]
            exact Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos e) hdvd'
          have hd1 := hsub a₁ he1
          have hd2 := hsub a₂ he2
          have hval : (a₁ - a₀).val = (a₂ - a₀).val := by
            dsimp only at heq
            rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, heq]
          have : a₁ - a₀ = a₂ - a₀ := ZMod.val_injective _ hval
          exact sub_left_inj.mp this)
      simpa using hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hsum : S.card = ∑ z ∈ T, (S.filter fun a => a * d + t = z).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  calc S.card
      = ∑ z ∈ T, (S.filter fun a => a * d + t = z).card := hsum
    _ ≤ ∑ _z ∈ T, 2 ^ e := Finset.sum_le_sum hfiber
    _ = T.card * 2 ^ e := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * (W / 2 ^ e)) * 2 ^ e :=
        Nat.mul_le_mul_right _ (card_bad_coset (Nat.two_pow_pos e) hGW hWN hN_pos)
    _ = 2 * W := by rw [mul_assoc, Nat.div_mul_cancel hGW]

/-- **2-universality of two-word multiply-shift** (fixing `a2`):
If `k1 ≠ k1'` and `k1, k1' < 2^m` with `q ≤ m`, then for EVERY fixed `a2`, at most `2 * 2^(2m - q)`
choices of `a1 ∈ [0, 2^(2m))` cause a collision `mulShiftPair m q a1 a2 k1 k2 = mulShiftPair m q a1 a2 k1' k2'`. -/
theorem mulShiftPair_collision_card_fst {m q a2 k1 k2 k1' k2' : ℕ} (hq : q ≤ m)
    (hk1 : k1 < 2 ^ m) (hk1' : k1' < 2 ^ m) (hne : k1 ≠ k1') :
    ((Finset.range (2 ^ (2 * m))).filter fun a1 =>
      mulShiftPair m q a1 a2 k1 k2 = mulShiftPair m q a1 a2 k1' k2').card ≤
      2 * 2 ^ (2 * m - q) := by
  set n := 2 * m
  set W := 2 ^ (2 * m - q)
  have hW_pos : 0 < W := Nat.two_pow_pos _
  have hWN : W ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
  have h2m_le_W : 2 ^ m ≤ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  let Δ := if k1 ≥ k1' then k1 - k1' else k1' - k1
  let sign : Bool := decide (k1 ≥ k1')
  have hΔ_pos : 0 < Δ := by simp only [Δ]; split_ifs <;> omega
  have hΔ_lt : Δ < W := lt_of_lt_of_le (by simp only [Δ]; split_ifs <;> omega) h2m_le_W
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  let t : ZMod (2 ^ n) := (a2 : ZMod (2 ^ n)) * ((k2 : ZMod (2 ^ n)) - (k2' : ZMod (2 ^ n)))
  let d : ZMod (2 ^ n) := if sign then (Δ : ZMod (2 ^ n)) else -(Δ : ZMod (2 ^ n))
  have hd_eq : d = (k1 : ZMod (2 ^ n)) - (k1' : ZMod (2 ^ n)) := by
    by_cases hle : k1' ≤ k1
    · simp only [d, sign, Δ, ge_iff_le, hle, decide_true, ↓reduceIte, Nat.cast_sub hle]
    · have hlt : k1 ≤ k1' := by omega
      simp only [d, sign, Δ, ge_iff_le, hle, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_sub hlt, neg_sub]
  have hbound := card_mul_add_bad (n := n) (W := W) (Δ := Δ) hWN hΔ_pos hΔ_lt sign t
  refine le_trans ?_ hbound
  -- Inject the filtered `Finset.range (2^n)` into the filtered `ZMod (2^n)`.
  refine Finset.card_le_card_of_injOn (fun a1 : ℕ => (a1 : ZMod (2 ^ n))) ?_ ?_
  · intro a1 ha1
    simp only [Finset.mem_coe, mem_filter, mem_range, mem_univ, true_and] at ha1 ⊢
    obtain ⟨_, hcol⟩ := ha1
    set u := (a1 * k1 + a2 * k2) % 2 ^ n
    set v := (a1 * k1' + a2 * k2') % 2 ^ n
    have hdiff : ((u : ZMod (2 ^ n)) - (v : ZMod (2 ^ n))) = (a1 : ZMod (2 ^ n)) * d + t := by
      have hu : (u : ZMod (2 ^ n)) = (a1 : ZMod (2 ^ n)) * (k1 : ZMod (2 ^ n)) +
          (a2 : ZMod (2 ^ n)) * (k2 : ZMod (2 ^ n)) := by
        simp [u, ZMod.natCast_mod]
      have hv : (v : ZMod (2 ^ n)) = (a1 : ZMod (2 ^ n)) * (k1' : ZMod (2 ^ n)) +
          (a2 : ZMod (2 ^ n)) * (k2' : ZMod (2 ^ n)) := by
        simp [v, ZMod.natCast_mod]
      rw [hu, hv, hd_eq]; simp only [t]; ring
    rw [← hdiff]
    exact zmod_diff_of_div_eq hW_pos (Nat.mod_lt _ (Nat.two_pow_pos n))
      (Nat.mod_lt _ (Nat.two_pow_pos n)) hcol
  · intro a₁ ha₁ a₂' ha₂' heq
    have h1 := (mem_filter.mp (Finset.mem_coe.mp ha₁)).1
    have h2 := (mem_filter.mp (Finset.mem_coe.mp ha₂')).1
    have h1' := ZMod.val_natCast_of_lt (n := 2 ^ n) (mem_range.mp h1)
    have h2' := ZMod.val_natCast_of_lt (n := 2 ^ n) (mem_range.mp h2)
    dsimp only at heq
    rw [← h1', ← h2', heq]

/-- **2-universality of two-word multiply-shift** (over pairs `(a1, a2) ∈ [0, 2^(2m))^2`):
For any distinct `(k1, k2) ≠ (k1', k2')` with `k1, k2, k1', k2' < 2^m` and `q ≤ m`, at most
`2 * 2^(4m - q)` pairs `(a1, a2)` cause a collision. -/
theorem mulShiftPair_collision_card {m q k1 k2 k1' k2' : ℕ} (hq : q ≤ m)
    (hk1 : k1 < 2 ^ m) (hk2 : k2 < 2 ^ m) (hk1' : k1' < 2 ^ m) (hk2' : k2' < 2 ^ m)
    (hne : (k1, k2) ≠ (k1', k2')) :
    (((Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))).filter fun p =>
      mulShiftPair m q p.1 p.2 k1 k2 = mulShiftPair m q p.1 p.2 k1' k2').card ≤
      2 * 2 ^ (2 * m) * 2 ^ (2 * m - q) := by
  by_cases h1 : k1 ≠ k1'
  · -- Sum over `a2`
    have hsum :
        (((Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))).filter fun p =>
          mulShiftPair m q p.1 p.2 k1 k2 = mulShiftPair m q p.1 p.2 k1' k2').card =
        ∑ a2 ∈ Finset.range (2 ^ (2 * m)),
          ((Finset.range (2 ^ (2 * m))).filter fun a1 =>
            mulShiftPair m q a1 a2 k1 k2 = mulShiftPair m q a1 a2 k1' k2').card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ a2 ∈ Finset.range (2 ^ (2 * m)),
            ((Finset.range (2 ^ (2 * m))).filter fun a1 =>
              mulShiftPair m q a1 a2 k1 k2 = mulShiftPair m q a1 a2 k1' k2').card
        ≤ ∑ _a2 ∈ Finset.range (2 ^ (2 * m)), 2 * 2 ^ (2 * m - q) :=
          Finset.sum_le_sum fun a2 _ => mulShiftPair_collision_card_fst hq hk1 hk1' h1
      _ = 2 ^ (2 * m) * (2 * 2 ^ (2 * m - q)) := by simp
      _ = 2 * 2 ^ (2 * m) * 2 ^ (2 * m - q) := by ring
  · have h2 : k2 ≠ k2' := by
      intro heq; apply hne; exact Prod.ext (not_not.mp h1) heq
    have hsum :
        (((Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))).filter fun p =>
          mulShiftPair m q p.1 p.2 k1 k2 = mulShiftPair m q p.1 p.2 k1' k2').card =
        ∑ a1 ∈ Finset.range (2 ^ (2 * m)),
          ((Finset.range (2 ^ (2 * m))).filter fun a2 =>
            mulShiftPair m q a2 a1 k2 k1 = mulShiftPair m q a2 a1 k2' k1').card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      refine if_congr ?_ rfl rfl
      simp only [mulShiftPair]
      rw [add_comm (a1 * k1), add_comm (a1 * k1')]
    rw [hsum]
    calc ∑ a1 ∈ Finset.range (2 ^ (2 * m)),
            ((Finset.range (2 ^ (2 * m))).filter fun a2 =>
              mulShiftPair m q a2 a1 k2 k1 = mulShiftPair m q a2 a1 k2' k1').card
        ≤ ∑ _a1 ∈ Finset.range (2 ^ (2 * m)), 2 * 2 ^ (2 * m - q) :=
          Finset.sum_le_sum fun a1 _ => mulShiftPair_collision_card_fst hq hk2 hk2' h2
      _ = 2 ^ (2 * m) * (2 * 2 ^ (2 * m - q)) := by simp
      _ = 2 * 2 ^ (2 * m) * 2 ^ (2 * m - q) := by ring

/-- **2-universality of one-word multiply-shift**:
For distinct `x ≠ y < 2^m` and `q ≤ m`, at most `2 * 2^(2m - q)` multipliers `a ∈ [0, 2^(2m))`
cause a collision `mulShift m q a x = mulShift m q a y`. -/
theorem mulShift_collision_card {m q x y : ℕ} (hq : q ≤ m) (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (hne : x ≠ y) :
    ((Finset.range (2 ^ (2 * m))).filter fun a => mulShift m q a x = mulShift m q a y).card ≤
      2 * 2 ^ (2 * m - q) := by
  have h := mulShiftPair_collision_card_fst (a2 := 0) (k2 := 0) (k2' := 0) hq hx hy hne
  have heq :
      ((Finset.range (2 ^ (2 * m))).filter fun a => mulShift m q a x = mulShift m q a y) =
      ((Finset.range (2 ^ (2 * m))).filter fun a =>
        mulShiftPair m q a 0 x 0 = mulShiftPair m q a 0 y 0) := by
    ext a; rw [mem_filter, mem_filter]; simp [mulShift, mulShiftPair]
  rw [heq]; exact h

/-! ### 2. Barrett reduction -/

/-- Barrett reduction step: given precomputed `μ = B^(2*M) / p`, computes `X % p` using only
multiplications, shifts by powers of `B`, and at most two subtractions of `p`. -/
def barrettStep (B M p μ X : ℕ) : ℕ :=
  let q1 := X / B ^ (M - 1)
  let q3 := (q1 * μ) / B ^ (M + 1)
  let r0 := X - q3 * p
  let r1 := if p ≤ r0 then r0 - p else r0
  if p ≤ r1 then r1 - p else r1

/-- **Correctness of Barrett reduction**: for `B ≥ 2`, `M ≥ 1`, `B^(M - 1) < p < B^M`,
`μ = B^(2*M) / p`, and `X < B^(2*M)`, the approximate quotient `q3` satisfies
`q3 ≤ X / p ≤ q3 + 2`, so `barrettStep B M p μ X = X % p`. -/
theorem barrett_eq_mod {B M p X : ℕ} (hB : 2 ≤ B) (hM : 1 ≤ M)
    (hp_lo : B ^ (M - 1) < p) (hX : X < B ^ (2 * M)) :
    let μ := B ^ (2 * M) / p
    let q1 := X / B ^ (M - 1)
    let q3 := (q1 * μ) / B ^ (M + 1)
    q3 * p ≤ X ∧ X < (q3 + 3) * p ∧ barrettStep B M p μ X = X % p := by
  intro μ q1 q3
  have hBpos : 0 < B := by omega
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp_lo
  have hBM1 : 0 < B ^ (M - 1) := pow_pos hBpos _
  have hBMp1 : 0 < B ^ (M + 1) := pow_pos hBpos _
  have hpow_split : B ^ (M - 1) * B ^ (M + 1) = B ^ (2 * M) := by
    rw [← pow_add]; congr 1; omega
  -- Upper bound on `q3`: `q3 * p ≤ X`.
  have hq3_le : q3 * p ≤ X := by
    have h1 : q3 * B ^ (M + 1) ≤ q1 * μ := Nat.div_mul_le_self _ _
    have h2 : μ * p ≤ B ^ (2 * M) := Nat.div_mul_le_self _ _
    have h3 : q1 * B ^ (M - 1) ≤ X := Nat.div_mul_le_self _ _
    have h4 : (q3 * p) * B ^ (M + 1) ≤ X * B ^ (M + 1) := by
      calc (q3 * p) * B ^ (M + 1)
          = (q3 * B ^ (M + 1)) * p := by ring
        _ ≤ (q1 * μ) * p := Nat.mul_le_mul_right p h1
        _ = q1 * (μ * p) := by ring
        _ ≤ q1 * B ^ (2 * M) := Nat.mul_le_mul_left q1 h2
        _ = (q1 * B ^ (M - 1)) * B ^ (M + 1) := by rw [← hpow_split]; ring
        _ ≤ X * B ^ (M + 1) := Nat.mul_le_mul_right _ h3
    exact Nat.le_of_mul_le_mul_right h4 hBMp1
  -- Lower bound on `q3`: `X < (q3 + 3) * p`.
  have hq1_lt : q1 < B ^ (M + 1) := by
    exact (Nat.div_lt_iff_lt_mul hBM1).2 (by rw [mul_comm, hpow_split]; exact hX)
  have hμ_lt : μ < B ^ (M + 1) := by
    apply (Nat.div_lt_iff_lt_mul hp_pos).2
    calc B ^ (2 * M) = B ^ (M + 1) * B ^ (M - 1) := by rw [← hpow_split, mul_comm]
      _ < B ^ (M + 1) * p := Nat.mul_lt_mul_of_pos_left hp_lo hBMp1
  have hX_lt : X < (q3 + 3) * p := by
    have h1 : X < (q1 + 1) * B ^ (M - 1) := by
      have : X < q1 * B ^ (M - 1) + B ^ (M - 1) := Nat.lt_div_mul_add (a := X) hBM1
      linarith
    have h2 : B ^ (2 * M) < (μ + 1) * p := by
      have : B ^ (2 * M) < μ * p + p := Nat.lt_div_mul_add (a := B ^ (2 * M)) hp_pos
      linarith
    have h3 : q1 * μ < (q3 + 1) * B ^ (M + 1) := by
      have : q1 * μ < q3 * B ^ (M + 1) + B ^ (M + 1) := Nat.lt_div_mul_add (a := q1 * μ) hBMp1
      linarith
    have h4 : X * B ^ (M + 1) < ((q3 + 3) * p) * B ^ (M + 1) := by
      calc X * B ^ (M + 1)
          < ((q1 + 1) * B ^ (M - 1)) * B ^ (M + 1) := Nat.mul_lt_mul_of_pos_right h1 hBMp1
        _ = (q1 + 1) * B ^ (2 * M) := by rw [mul_assoc, hpow_split]
        _ < (q1 + 1) * ((μ + 1) * p) := Nat.mul_lt_mul_of_pos_left h2 (Nat.succ_pos _)
        _ = (q1 * μ + q1 + μ + 1) * p := by ring
        _ < ((q3 + 3) * B ^ (M + 1)) * p := by
            apply Nat.mul_lt_mul_of_pos_right _ hp_pos
            have hsum : q1 + μ + 1 < 2 * B ^ (M + 1) := by omega
            linarith
        _ = ((q3 + 3) * p) * B ^ (M + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h4
  -- Deduce `barrettStep B M p μ X = X % p`.
  refine ⟨hq3_le, hX_lt, ?_⟩
  unfold barrettStep
  dsimp only
  set r0 := X - q3 * p
  have hr0_mod : X % p = r0 % p := by
    have : X = r0 + q3 * p := (Nat.sub_add_cancel hq3_le).symm
    conv_lhs => rw [this, Nat.add_mul_mod_self_right]
  have hq3_expand : (q3 + 3) * p = q3 * p + 3 * p := by ring
  have hr0_lt : r0 < 3 * p := by omega
  rw [hr0_mod]
  split_ifs with h1 h2
  · have : r0 = (r0 - p - p) + 2 * p := by omega
    conv_rhs => rw [this, Nat.add_mul_mod_self_right]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have : r0 = (r0 - p) + 1 * p := by omega
    conv_rhs => rw [this, Nat.add_mul_mod_self_right]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ### 3. Polynomial `d`-wise independence over `ZMod p` -/

/-- Evaluate a polynomial with coefficients `a : Fin d → ZMod p` at `z : ZMod p`. -/
def polyEval {p d : ℕ} (a : Fin d → ZMod p) (z : ZMod p) : ZMod p :=
  ∑ j : Fin d, a j * z ^ (j : ℕ)

/-- **Exact `d`-wise independence of random degree-`< d` polynomials over `ZMod p`**:
for prime `p` and any `d` distinct points `zs : Fin d → ZMod p`, the evaluation map
`a ↦ (i ↦ polyEval a (zs i))` is a bijection on `Fin d → ZMod p`. -/
theorem polyEval_bijective {p d : ℕ} [Fact p.Prime] {zs : Fin d → ZMod p}
    (hinj : Function.Injective zs) :
    Function.Bijective (fun (a : Fin d → ZMod p) (i : Fin d) => polyEval a (zs i)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  intro a b hab
  have hdiff : ∀ i : Fin d, ∑ j : Fin d, (zs i) ^ (j : ℕ) * (a j - b j) = 0 := by
    intro i
    have hi := congrFun hab i
    simp only [polyEval] at hi
    calc ∑ j : Fin d, (zs i) ^ (j : ℕ) * (a j - b j)
        = ∑ j : Fin d, (a j * (zs i) ^ (j : ℕ) - b j * (zs i) ^ (j : ℕ)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin d, a j * (zs i) ^ (j : ℕ)) - ∑ j : Fin d, b j * (zs i) ^ (j : ℕ) :=
            Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hi
  have hzero : ∀ j : Fin d, a j - b j = 0 := fun j =>
    congrFun (Matrix.eq_zero_of_mulVec_eq_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
      (funext fun i => by simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde] using hdiff i)) j
  funext j
  exact sub_eq_zero.mp (hzero j)

/-- Splitting a degree-`< d` polynomial at `t ≤ d` into its bottom `t` terms and top `d - t` terms. -/
private theorem polyEval_split {p d t : ℕ} (ht : t ≤ d) (a : Fin d → ZMod p) (z : ZMod p) :
    polyEval a z =
      polyEval (fun j : Fin t => a ⟨j.1, lt_of_lt_of_le j.2 ht⟩) z +
      ∑ j : Fin (d - t), a ⟨t + j.1, by omega⟩ * z ^ (t + j.1) := by
  simp only [polyEval]
  have hrange : ∀ n (f : Fin n → ZMod p),
      ∑ j : Fin n, f j = ∑ k ∈ Finset.range n, if hk : k < n then f ⟨k, hk⟩ else 0 := fun n f =>
    Finset.sum_fin_eq_sum_range f
  rw [hrange d, hrange t, hrange (d - t)]
  have h1 : Finset.range d = Finset.range (t + (d - t)) := by congr 1; omega
  rw [h1, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k < t := Finset.mem_range.mp hk
    simp [hkt, lt_of_lt_of_le hkt ht]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k < d - t := Finset.mem_range.mp hk
    simp [hkd, show t + k < d by omega]

/-- For prime `p` and `t ≤ d` distinct points `zs : Fin t → ZMod p`, every target tuple
`ys : Fin t → ZMod p` is hit by exactly `p ^ (d - t)` coefficient vectors `a : Fin d → ZMod p`. -/
theorem card_polyEval_eq {p d t : ℕ} [Fact p.Prime] (ht : t ≤ d) {zs : Fin t → ZMod p}
    (hinj : Function.Injective zs) (ys : Fin t → ZMod p) :
    ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
      ∀ i : Fin t, polyEval a (zs i) = ys i).card = p ^ (d - t) := by
  have hcard_split :
      ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        ∀ i : Fin t, polyEval a (zs i) = ys i).card =
      (Finset.univ : Finset (Fin (d - t) → ZMod p)).card := by
    let e := Equiv.ofBijective _ (polyEval_bijective (p := p) (d := t) hinj)
    refine Finset.card_bij
      (fun a _ (j : Fin (d - t)) => a ⟨t + j.1, by omega⟩)
      (fun _ _ => mem_univ _) ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [mem_filter, mem_univ, true_and] at ha₁ ha₂
      have hhi : ∀ j : Fin (d - t), a₁ ⟨t + j.1, by omega⟩ = a₂ ⟨t + j.1, by omega⟩ :=
        fun j => congrFun heq j
      let lo₁ : Fin t → ZMod p := fun j => a₁ ⟨j.1, lt_of_lt_of_le j.2 ht⟩
      let lo₂ : Fin t → ZMod p := fun j => a₂ ⟨j.1, lt_of_lt_of_le j.2 ht⟩
      have hlo_eq : e lo₁ = e lo₂ := by
        funext i
        have h1 := (polyEval_split ht a₁ (zs i)).symm.trans (ha₁ i)
        have h2 := (polyEval_split ht a₂ (zs i)).symm.trans (ha₂ i)
        have htail :
            ∑ j : Fin (d - t), a₁ ⟨t + j.1, by omega⟩ * (zs i) ^ (t + j.1) =
            ∑ j : Fin (d - t), a₂ ⟨t + j.1, by omega⟩ * (zs i) ^ (t + j.1) :=
          Finset.sum_congr rfl fun j _ => by rw [hhi j]
        rw [htail] at h1
        exact add_right_cancel (h1.trans h2.symm)
      have hlo := e.injective hlo_eq
      funext ⟨k, hk⟩
      by_cases hkt : k < t
      · exact congrFun hlo ⟨k, hkt⟩
      · simpa [show t + (k - t) = k by omega] using hhi ⟨k - t, by omega⟩
    · intro hi _
      let rem : Fin t → ZMod p := fun i =>
        ys i - ∑ j : Fin (d - t), hi j * (zs i) ^ (t + j.1)
      let lo : Fin t → ZMod p := e.symm rem
      let a : Fin d → ZMod p := fun ⟨k, hk⟩ =>
        if hkt : k < t then lo ⟨k, hkt⟩ else hi ⟨k - t, by omega⟩
      refine ⟨a, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro i
        rw [polyEval_split ht a (zs i)]
        have hlo_eq : (fun j : Fin t => a ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = lo := by
          funext j; simp [a, j.2]
        have hhi_eq :
            ∑ j : Fin (d - t), a ⟨t + j.1, by omega⟩ * (zs i) ^ (t + j.1) =
            ∑ j : Fin (d - t), hi j * (zs i) ^ (t + j.1) :=
          Finset.sum_congr rfl fun j _ => by simp [a, show ¬ t + j.1 < t by omega]
        rw [hlo_eq, hhi_eq]
        have hlo_eval : polyEval lo (zs i) = rem i := congrFun (e.apply_symm_apply rem) i
        rw [hlo_eval]; simp [rem]
      · funext ⟨j, hj⟩
        simp [a, show ¬ t + j < t by omega]
  rw [hcard_split, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Count of residues in `ZMod p` congruent to `c` modulo `s`: at most `p / s + 1`. -/
theorem card_mod_eq_le {p s c : ℕ} [NeZero p] :
    ((Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c).card ≤ p / s + 1 := by
  have hcard := Finset.card_le_card_of_injOn (fun x : ZMod p => x.val / s)
    (s := (Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c)
    (t := Finset.range (p / s + 1))
    (fun x _ => by
      simp only [Finset.mem_coe, mem_range]
      have hx : x.val < p := ZMod.val_lt x
      have : x.val / s ≤ p / s := Nat.div_le_div_right hx.le
      omega)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx₁ hx₂
      apply ZMod.val_injective
      have h1 := Nat.div_add_mod x₁.val s
      have h2 := Nat.div_add_mod x₂.val s
      dsimp only at heq
      rw [heq, hx₁, ← hx₂] at h1
      omega)
  simpa using hcard

/-- For `p ≥ s`, the marginal probability `(p / s + 1) / p` of any bucket `c < s` is at most
`2 / s` (in fact, `(p / s + 1) * s ≤ 2 * p`). -/
theorem bucket_count_mul_le {p s : ℕ} (hsp : s ≤ p) :
    (p / s + 1) * s ≤ 2 * p := by
  have := Nat.div_mul_le_self p s
  nlinarith

end Vizing.Dict
