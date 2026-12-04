module

public import Vizing.Dict.DictSim
public import Vizing.Dict.ProbModel
import Mathlib.Tactic

/-!
# Secondary-hash collision bound, unconditional `dictRunOps`, and exact tape semantics (`DictTape`)

1. **2-parameter secondary hash collision bound** (`secHash_collision_card_le`): for prime
   `p ∈ [2^q, 2^(q + 3))` (`q = dictQ k`), `c ≤ ncap ≤ 2 * dictMaxBucket k`, and `c` pairwise
   distinct residues in `ZMod p`, at most `1 / 4` of all raw pairs `(r1, r2) ∈ [0, 2^(q + 6))^2`
   produce any collision under `secSlotVal p (r1 % p) (r2 % p) z ncap`.
2. **Miller–Rabin single-round bound on `[0, 2^(logp + 1))`** (`mrNonWitness_band_le`): for odd
   composite `n ∈ [2^logp, 2^(logp + 1))` (`logp ≥ 2`), at most `31 / 32` of `[0, 2^(logp + 1))`
   are non-witnesses.
3. **Unconditional batch driver correctness** (`dictRunOps_meets`): for EVERY random tape `ω`,
   `dictRunOps` on `dictProgram` halts, writes exact `encodeDictAnss (evalAllOps DictState.empty ops).2`
   to `ansBuf`, and returns the `dictMemSize k = 700 * (k + 1)` buffer all-zero.
4. **Exact tape semantics on `dictProgram`**:
   - Determinism `Runs.det` and deterministic position preservation `Runs.pos_eq_of_noRand`.
   - Exact tape-reading functions (`drawA1A2Pure`, `testPrimeCandPure`, `findPrimePure`,
     `samplePolyCoeffPure`, `samplePolyCoeffsPure`, `pickSecParamsPure`) proved to match the
     actual memory/register outputs and final tape position `st'.pos` of `Runs w dictProgram ω`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory Finset

namespace Vizing.Dict

/-! ### 1. 2-parameter secondary hash collision bound and MR band bound -/

/-- Exact count of residues `y < p` having `y % m = u % m`: at most `p / m + 1`. -/
private lemma card_mod_eq_le' (p m r : ℕ) (_hm : 0 < m) :
    ((Finset.range p).filter fun y => y % m = r).card ≤ p / m + 1 := by
  have hsub : (Finset.range p).filter (fun y => y % m = r) ⊆
      (Finset.range (p / m + 1)).image (fun q => q * m + r) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hy ⊢
    refine ⟨y / m, ?_, ?_⟩
    · have : y / m ≤ p / m := Nat.div_le_div_right (le_of_lt hy.1)
      omega
    · have := Nat.div_add_mod y m
      rw [hy.2] at this
      linarith
  calc ((Finset.range p).filter fun y => y % m = r).card
      ≤ ((Finset.range (p / m + 1)).image (fun q => q * m + r)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (p / m + 1)).card := Finset.card_image_le
    _ = p / m + 1 := Finset.card_range _

/-- For prime `p`, `m > 0`, and two distinct `z1 ≠ z2` in `ZMod p`, the number of pairs
`(g1, g2) ∈ ZMod p × ZMod p` with `(g1 * z1 + g2).val % m = (g1 * z2 + g2).val % m`
is at most `p * (p / m + 1)`. -/
private lemma card_pair_secColl_zmod {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {z1 z2 : ZMod p} (hne : z1 ≠ z2) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun g =>
      (g.1 * z1 + g.2).val % m = (g.1 * z2 + g.2).val % m).card ≤ p * (p / m + 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  -- Bijection `φ (g1, g2) = (g1 * z1 + g2, g1 * z2 + g2)` on `ZMod p × ZMod p`.
  let φ : ZMod p × ZMod p → ZMod p × ZMod p := fun g => (g.1 * z1 + g.2, g.1 * z2 + g.2)
  have hφ_inj : Function.Injective φ := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    have hdiff : (a1 - a2) * (z1 - z2) = 0 := by linear_combination heq.1 - heq.2
    have hne_sub : z1 - z2 ≠ 0 := sub_ne_zero.mpr hne
    have ha : a1 - a2 = 0 := (mul_eq_zero.mp hdiff).resolve_right hne_sub
    have ha' : a1 = a2 := sub_eq_zero.mp ha
    subst ha'
    have hb' : b1 = b2 := add_left_cancel heq.1
    exact Prod.ext rfl hb'
  let T : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun u => u.1.val % m = u.2.val % m
  have himg_sub : (Finset.univ.filter fun g : ZMod p × ZMod p =>
      (g.1 * z1 + g.2).val % m = (g.1 * z2 + g.2).val % m).image φ ⊆ T := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, φ] at hg ⊢
    exact hg
  have hcard_le : ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun g =>
      (g.1 * z1 + g.2).val % m = (g.1 * z2 + g.2).val % m).card ≤ T.card := by
    calc _ = ((Finset.univ.filter fun g : ZMod p × ZMod p =>
              (g.1 * z1 + g.2).val % m = (g.1 * z2 + g.2).val % m).image φ).card :=
            (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ T.card := Finset.card_le_card himg_sub
  -- Bound `T.card` by fiber over `u.1 : ZMod p`.
  have hT_eq : T.card = ∑ u1 : ZMod p,
      ((Finset.univ : Finset (ZMod p)).filter fun u2 => u1.val % m = u2.val % m).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    simp only [Finset.sum_boole, Nat.cast_id]
  have hfiber : ∀ u1 : ZMod p,
      ((Finset.univ : Finset (ZMod p)).filter fun u2 => u1.val % m = u2.val % m).card ≤ p / m + 1 := by
    intro u1
    have hbij : ((Finset.univ : Finset (ZMod p)).filter fun u2 => u1.val % m = u2.val % m).card ≤
        ((Finset.range p).filter fun y => y % m = u1.val % m).card := by
      have hsub : ((Finset.univ : Finset (ZMod p)).filter fun u2 => u1.val % m = u2.val % m).image
          ZMod.val ⊆ (Finset.range p).filter fun y => y % m = u1.val % m := by
        intro y hy
        obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu2 ⊢
        exact ⟨ZMod.val_lt u2, hu2.symm⟩
      calc _ = (((Finset.univ : Finset (ZMod p)).filter fun u2 =>
                u1.val % m = u2.val % m).image ZMod.val).card :=
              (Finset.card_image_of_injective _ (ZMod.val_injective p)).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact hbij.trans (card_mod_eq_le' p m (u1.val % m) hm)
  calc ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun g =>
          (g.1 * z1 + g.2).val % m = (g.1 * z2 + g.2).val % m).card
      ≤ T.card := hcard_le
    _ = ∑ u1 : ZMod p,
          ((Finset.univ : Finset (ZMod p)).filter fun u2 => u1.val % m = u2.val % m).card := hT_eq
    _ ≤ ∑ _u1 : ZMod p, (p / m + 1) := Finset.sum_le_sum fun u1 _ => hfiber u1
    _ = p * (p / m + 1) := by simp [ZMod.card]

private theorem secHash_collision_card_le_aux {k p ncap c R : ℕ} [Fact p.Prime]
    (hk : K0 ≤ k) (hp_lo : 2 ^ dictQ k ≤ p) (hp_hi : p < 2 ^ (dictQ k + 3))
    (hR : R = 2 ^ (dictQ k + 6))
    (hncap1 : 1 ≤ ncap) (hncap_le : ncap ≤ 2 * dictMaxBucket k) (hc_le : c ≤ ncap)
    (zs : Fin c → ZMod p) (hinj : Function.Injective zs) :
    4 * ((Finset.univ : Finset (Fin R × Fin R)).filter fun r =>
      ∃ i j : Fin c, i ≠ j ∧
        secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs i).val ncap =
          secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs j).val ncap).card ≤ R * R := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨by omega⟩
  set m := 4 * ncap ^ 2
  have hm_pos : 0 < m := by positivity
  -- Step 1: Bound colliding pairs in `ZMod p × ZMod p`.
  let BadZ : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun g =>
      ∃ i j : Fin c, i.1 < j.1 ∧
        (g.1 * zs i + g.2).val % m = (g.1 * zs j + g.2).val % m
  let Pairs : Finset (Fin c × Fin c) := Finset.univ.filter fun ij => ij.1.1 < ij.2.1
  have hPairs_card : 2 * Pairs.card ≤ c * c := by
    have hdisj : Disjoint Pairs (Pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h2
      omega
    have hsub : Pairs ∪ Pairs.image Prod.swap ⊆ (Finset.univ : Finset (Fin c × Fin c)) :=
      Finset.subset_univ _
    have hcard_u : (Pairs ∪ Pairs.image Prod.swap).card ≤ c * c := by
      calc (Pairs ∪ Pairs.image Prod.swap).card
          ≤ (Finset.univ : Finset (Fin c × Fin c)).card := Finset.card_le_card hsub
        _ = c * c := by simp
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Prod.swap_injective] at hcard_u
    omega
  have hBadZ_sub : BadZ ⊆ Pairs.biUnion fun ij =>
      (Finset.univ : Finset (ZMod p × ZMod p)).filter fun g =>
        (g.1 * zs ij.1 + g.2).val % m = (g.1 * zs ij.2 + g.2).val % m := by
    intro g hg
    simp only [BadZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Pairs] at hg ⊢
    obtain ⟨i, j, hij, heq⟩ := hg
    exact ⟨(i, j), hij, heq⟩
  have hBadZ_card : BadZ.card ≤ Pairs.card * (p * (p / m + 1)) := by
    calc BadZ.card
        ≤ (Pairs.biUnion fun ij =>
            (Finset.univ : Finset (ZMod p × ZMod p)).filter fun g =>
              (g.1 * zs ij.1 + g.2).val % m = (g.1 * zs ij.2 + g.2).val % m).card :=
          Finset.card_le_card hBadZ_sub
      _ ≤ ∑ ij ∈ Pairs,
            ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun g =>
              (g.1 * zs ij.1 + g.2).val % m = (g.1 * zs ij.2 + g.2).val % m).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ Pairs, (p * (p / m + 1)) := by
          refine Finset.sum_le_sum fun ij hij => ?_
          have hlt : ij.1.1 < ij.2.1 := (Finset.mem_filter.mp hij).2
          exact card_pair_secColl_zmod hm_pos (fun heq => by have := hinj heq; omega)
      _ = Pairs.card * (p * (p / m + 1)) := by simp
  -- Step 2: `16 * m ≤ p`, so `128 * BadZ.card ≤ 17 * p^2`.
  have h16m_le_p : 16 * m ≤ p := by
    have hk1 : 1 ≤ k := by unfold K0 at hk; omega
    have hq_gt : k ^ 10 < 2 ^ dictQ k := dictTwoPowQ_gt hk1
    have hmb_le : dictMaxBucket k ≤ 20 * Nat.sqrt (Nat.sqrt k) := by
      unfold dictMaxBucket
      have h8 : 8 ≤ Nat.sqrt (Nat.sqrt k) := dictSqrt4_ge hk
      omega
    have hmb_sq : (dictMaxBucket k) ^ 2 ≤ 400 * Nat.sqrt k := by
      have hsq : (Nat.sqrt (Nat.sqrt k)) ^ 2 ≤ Nat.sqrt k := by rw [sq]; exact Nat.sqrt_le _
      calc (dictMaxBucket k) ^ 2 ≤ (20 * Nat.sqrt (Nat.sqrt k)) ^ 2 := Nat.pow_le_pow_left hmb_le 2
        _ = 400 * (Nat.sqrt (Nat.sqrt k)) ^ 2 := by ring
        _ ≤ 400 * Nat.sqrt k := Nat.mul_le_mul_left 400 hsq
    have h16m_le : 16 * m ≤ 256 * (dictMaxBucket k) ^ 2 := by
      have hncap_sq : ncap ^ 2 ≤ 4 * (dictMaxBucket k) ^ 2 := by
        calc ncap ^ 2 ≤ (2 * dictMaxBucket k) ^ 2 := Nat.pow_le_pow_left hncap_le 2
          _ = 4 * (dictMaxBucket k) ^ 2 := by ring
      unfold m; omega
    have hsqrt_le : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
    have hk_ge : 4096 ≤ k := hk
    have hk2 : 102400 * k ≤ k ^ 10 := by
      have hk2_le : 4096 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge
      have hk3 : 102400 ≤ 4096 * 4096 := by norm_num
      have hpow : 4096 * 4096 ≤ k ^ 9 := by
        calc 4096 * 4096 = 4096 ^ 2 := by ring
          _ ≤ k ^ 2 := Nat.pow_le_pow_left hk_ge 2
          _ ≤ k ^ 9 := Nat.pow_le_pow_right hk1 (by norm_num)
      calc 102400 * k ≤ (4096 * 4096) * k := Nat.mul_le_mul_right k hk3
        _ ≤ k ^ 9 * k := Nat.mul_le_mul_right k hpow
        _ = k ^ 10 := by ring
    omega
  have hBadZ_128 : 128 * BadZ.card ≤ 17 * p ^ 2 := by
    have h2p_le : 2 * Pairs.card ≤ ncap ^ 2 := by
      have hc2 : c * c ≤ ncap ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hc_le hc_le
      omega
    have h8p_le : 8 * Pairs.card ≤ m := by unfold m; omega
    have h16div : 16 * (p / m + 1) * m ≤ 17 * p := by
      have hdm : (p / m) * m ≤ p := Nat.div_mul_le_self p m
      nlinarith
    have h1 : 128 * BadZ.card * m ≤ 17 * p ^ 2 * m := by
      calc 128 * BadZ.card * m
          ≤ 128 * (Pairs.card * (p * (p / m + 1))) * m := by gcongr
        _ = (8 * Pairs.card) * (p * (16 * (p / m + 1) * m)) := by ring
        _ ≤ m * (p * (17 * p)) := by gcongr
        _ = 17 * p ^ 2 * m := by ring
    exact Nat.le_of_mul_le_mul_right h1 hm_pos
  -- Step 3: Lift from `ZMod p × ZMod p` to `Fin R × Fin R` (`R = 2^(q+6)`).
  let BadR : Finset (Fin R × Fin R) :=
    Finset.univ.filter fun r =>
      ∃ i j : Fin c, i ≠ j ∧
        secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs i).val ncap =
          secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs j).val ncap
  let proj : Fin R × Fin R → ZMod p × ZMod p := fun r => ((r.1.1 : ZMod p), (r.2.1 : ZMod p))
  have hmaps : ∀ r ∈ BadR, proj r ∈ BadZ := by
    intro r hr
    simp only [BadR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨i, j, hne, heq⟩ := hr
    -- Show `secSlotVal p (r.1 % p) (r.2 % p) (zs x).val ncap = (proj r.1 * zs x + proj r.2).val % m`.
    have hval : ∀ x : Fin c,
        secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs x).val ncap =
          ((r.1.1 : ZMod p) * zs x + (r.2.1 : ZMod p)).val % m := by
      intro x
      unfold secSlotVal
      have hmod : (((r.1.1 % p) * (zs x).val + (r.2.1 % p)) % p) =
          ((r.1.1 : ZMod p) * zs x + (r.2.1 : ZMod p)).val := by
        rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast]
        simp [Nat.add_mod, Nat.mul_mod]
      rw [hmod]
    rw [hval i, hval j] at heq
    simp only [BadZ, Finset.mem_filter, Finset.mem_univ, true_and, proj]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  -- Each fiber of `proj` over `g ∈ ZMod p × ZMod p` has size `≤ (R / p + 1)^2`.
  have hfiber_R : ∀ g : ZMod p × ZMod p,
      ((Finset.univ : Finset (Fin R × Fin R)).filter fun r => proj r = g).card ≤
        (R / p + 1) * (R / p + 1) := by
    intro ⟨g1, g2⟩
    have h1d : ∀ y : ZMod p,
        ((Finset.univ : Finset (Fin R)).filter fun x => (x.1 : ZMod p) = y).card ≤ R / p + 1 := by
      intro y
      have hsub : ((Finset.univ : Finset (Fin R)).filter fun x => (x.1 : ZMod p) = y).image
          Fin.val ⊆ (Finset.range R).filter fun n => n % p = y.val := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
        refine ⟨x.2, ?_⟩
        have := congrArg ZMod.val hx
        simpa [ZMod.val_natCast] using this
      calc _ = (((Finset.univ : Finset (Fin R)).filter fun x =>
                (x.1 : ZMod p) = y).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ((Finset.range R).filter fun n => n % p = y.val).card := Finset.card_le_card hsub
        _ ≤ R / p + 1 := card_mod_eq_le' R p y.val hp_pos
    have hprod : ((Finset.univ : Finset (Fin R × Fin R)).filter fun r => proj r = (g1, g2)) =
        ((Finset.univ : Finset (Fin R)).filter fun x => (x.1 : ZMod p) = g1) ×ˢ
        ((Finset.univ : Finset (Fin R)).filter fun x => (x.1 : ZMod p) = g2) := by
      ext ⟨r1, r2⟩; simp [proj]
    rw [hprod, Finset.card_product]
    exact Nat.mul_le_mul (h1d g1) (h1d g2)
  have hBadR_le : BadR.card ≤ BadZ.card * ((R / p + 1) * (R / p + 1)) := by
    have hcard_map : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
        (A : Finset α) (B : Finset β) (f : α → β) (C : ℕ),
        (∀ x ∈ A, f x ∈ B) →
        (∀ y ∈ B, ((Finset.univ : Finset α).filter fun x => f x = y).card ≤ C) →
        A.card ≤ B.card * C := by
      intro α β _ _ _ A B f C hmap hfib
      have hsub : A ⊆ B.biUnion fun y => (Finset.univ : Finset α).filter fun x => f x = y := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨f x, hmap x hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc A.card
          ≤ (B.biUnion fun y => (Finset.univ : Finset α).filter fun x => f x = y).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y ∈ B, ((Finset.univ : Finset α).filter fun x => f x = y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ B, C := Finset.sum_le_sum hfib
        _ = B.card * C := by simp
    exact hcard_map BadR BadZ proj ((R / p + 1) * (R / p + 1)) hmaps (fun g _ => hfiber_R g)
  -- Step 4: Since `8 * p ≤ R`, `8 * (R / p + 1) * p ≤ 9 * R`, so `4 * BadR.card ≤ R * R`.
  have h8p_le_R : 8 * p ≤ R := by
    have : R = 8 * 2 ^ (dictQ k + 3) := by
      rw [hR, show dictQ k + 6 = (dictQ k + 3) + 3 by omega, pow_add]; ring
    omega
  have h9R : 8 * (R / p + 1) * p ≤ 9 * R := by
    have hdp : (R / p) * p ≤ R := Nat.div_mul_le_self R p
    nlinarith
  set Q := R / p + 1
  have hfinal : 4 * BadR.card * (2048 * p ^ 2) ≤ (R * R) * (2048 * p ^ 2) := by
    have hstep1 : 4 * BadR.card * (2048 * p ^ 2) ≤ 4 * (BadZ.card * (Q * Q)) * (2048 * p ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hBadR_le)
    have hstep2 : (128 * BadZ.card) * ((8 * Q * p) * (8 * Q * p)) ≤
        (17 * p ^ 2) * ((9 * R) * (9 * R)) :=
      Nat.mul_le_mul hBadZ_128 (Nat.mul_le_mul h9R h9R)
    have hstep3 : 1377 * (R * R) * p ^ 2 ≤ 2048 * (R * R) * p ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    calc 4 * BadR.card * (2048 * p ^ 2)
        ≤ 4 * (BadZ.card * (Q * Q)) * (2048 * p ^ 2) := hstep1
      _ = (128 * BadZ.card) * ((8 * Q * p) * (8 * Q * p)) := by ring
      _ ≤ (17 * p ^ 2) * ((9 * R) * (9 * R)) := hstep2
      _ = 1377 * (R * R) * p ^ 2 := by ring
      _ ≤ 2048 * (R * R) * p ^ 2 := hstep3
      _ = (R * R) * (2048 * p ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_right hfinal (by positivity)

/-- **2-parameter secondary hash collision bound**: for `k ≥ K0`, prime `p ∈ [2^q, 2^(q + 3))`
(`q = dictQ k`), `1 ≤ ncap ≤ 2 * dictMaxBucket k`, `c ≤ ncap`, and `c` pairwise distinct
keys `zs : Fin c → ZMod p`, at most `1 / 4` of all raw pairs `(r1, r2) ∈ [0, 2^(q + 6))^2`
cause any collision under `secSlotVal p (r1 % p) (r2 % p) (zs i).val ncap`. -/
theorem secHash_collision_card_le {k p ncap c : ℕ} [Fact p.Prime]
    (hk : K0 ≤ k) (hp_lo : 2 ^ dictQ k ≤ p) (hp_hi : p < 2 ^ (dictQ k + 3))
    (hncap1 : 1 ≤ ncap) (hncap_le : ncap ≤ 2 * dictMaxBucket k) (hc_le : c ≤ ncap)
    (zs : Fin c → ZMod p) (hinj : Function.Injective zs) :
    let R := 2 ^ (dictQ k + 6)
    4 * ((Finset.univ : Finset (Fin R × Fin R)).filter fun r =>
      ∃ i j : Fin c, i ≠ j ∧
        secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs i).val ncap =
          secSlotVal p (r.1.1 % p) (r.2.1 % p) (zs j).val ncap).card ≤ R * R :=
  secHash_collision_card_le_aux hk hp_lo hp_hi rfl hncap1 hncap_le hc_le zs hinj

/-- **Miller–Rabin rejection bound on `[0, 2^(logp + 1))`**: for any odd composite
`n ∈ [2^logp, 2^(logp + 1))` with `logp ≥ 2`, at most `31 / 32` of `[0, 2^(logp + 1))` fail to
witness compositeness (i.e. satisfy `a = 0 ∨ n ≤ a ∨ mrPass n a`). -/
theorem mrNonWitness_band_le {logp n : ℕ} (hlogp : 2 ≤ logp)
    (hn_lo : 2 ^ logp ≤ n) (hn_hi : n < 2 ^ (logp + 1))
    (hodd : Odd n) (hcomp : ¬ n.Prime) :
    32 * ((Finset.range (2 ^ (logp + 1))).filter fun a => a = 0 ∨ n ≤ a ∨ mrPass n a).card ≤
      31 * 2 ^ (logp + 1) := by
  have hn3 : 3 ≤ n := by
    have : 4 ≤ 2 ^ logp := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ logp := Nat.pow_le_pow_right (by norm_num) hlogp
    omega
  set W := (Finset.Ico 1 n).filter fun a => ¬ mrPass n a
  set L := (Finset.Ico 1 n).filter fun a => mrPass n a
  have hWL : W.card + L.card = n - 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 n) (p := mrPass n)
    simpa [W, L, add_comm] using hpart
  have hliar : 2 * L.card ≤ n - 1 := card_mrLiars_le hn3 hodd hcomp
  have hW_ge : 2 * W.card ≥ n - 1 := by omega
  set Bad := (Finset.range (2 ^ (logp + 1))).filter fun a => a = 0 ∨ n ≤ a ∨ mrPass n a
  have hdisj : Disjoint W Bad := by
    rw [Finset.disjoint_left]
    intro a haW haBad
    simp only [W, Bad, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at haW haBad
    rcases haBad.2 with rfl | hle | hpass
    · omega
    · omega
    · exact haW.2 hpass
  have hsub : W ∪ Bad ⊆ Finset.range (2 ^ (logp + 1)) := by
    intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with haW | haBad
    · simp only [W, Finset.mem_filter, Finset.mem_Ico] at haW
      exact Finset.mem_range.mpr (by omega)
    · exact (Finset.mem_filter.mp haBad).1
  have hsum_le : W.card + Bad.card ≤ 2 ^ (logp + 1) := by
    calc W.card + Bad.card = (W ∪ Bad).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range (2 ^ (logp + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (logp + 1) := Finset.card_range _
  have h4_le : 4 ≤ 2 ^ logp := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ logp := Nat.pow_le_pow_right (by norm_num) hlogp
  have hpow : 2 ^ (logp + 1) = 2 * 2 ^ logp := by rw [pow_succ']
  omega

/-! ### 2. Unconditional `dictRunOps_meets` -/

/-- Evaluate a sequence of `DictOp`s, recording the per-operation `Option ℕ` answer (`none` for
insert/delete, `st (k1, k2)` for lookup) for every operation in order. -/
def evalAllOps (st : DictState) : List DictOp → DictState × List (Option ℕ)
  | [] => (st, [])
  | op :: rest =>
    let (st', ans) := op.eval st
    let (st'', anss) := evalAllOps st' rest
    (st'', ans :: anss)

theorem evalAllOps_append (st : DictState) (ops1 ops2 : List DictOp) :
    evalAllOps st (ops1 ++ ops2) =
      let (st1, anss1) := evalAllOps st ops1
      let (st2, anss2) := evalAllOps st1 ops2
      (st2, anss1 ++ anss2) := by
  induction ops1 generalizing st with
  | nil => simp [evalAllOps]
  | cons op rest ih =>
    simp only [List.cons_append, evalAllOps, ih]

theorem evalAllOps_length (st : DictState) (ops : List DictOp) :
    (evalAllOps st ops).2.length = ops.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih => simp [evalAllOps, ih]

theorem encodeDictOps_getD (ops : List DictOp) {i : ℕ} (hi : i < ops.length) :
    let op := ops[i]
    (encodeDictOps ops)[4 * i]'(by rw [encodeDictOps_length]; omega) =
      (match op with | .lookup _ _ => 0 | .insert _ _ _ => 1 | .delete _ _ => 2) ∧
    (encodeDictOps ops)[4 * i + 1]'(by rw [encodeDictOps_length]; omega) =
      (match op with | .lookup k1 _ => k1 | .insert k1 _ _ => k1 | .delete k1 _ => k1) ∧
    (encodeDictOps ops)[4 * i + 2]'(by rw [encodeDictOps_length]; omega) =
      (match op with | .lookup _ k2 => k2 | .insert _ k2 _ => k2 | .delete _ k2 => k2) ∧
    (encodeDictOps ops)[4 * i + 3]'(by rw [encodeDictOps_length]; omega) =
      (match op with | .lookup _ _ => 0 | .insert _ _ v => v | .delete _ _ => 0) := by
  induction ops generalizing i with
  | nil => simp at hi
  | cons op rest ih =>
    cases i with
    | zero =>
      cases op <;> simp [encodeDictOps, encodeDictOp]
    | succ j =>
      have hj : j < rest.length := by rw [List.length_cons] at hi; omega
      have hlen_op : (encodeDictOp op).length = 4 := by cases op <;> rfl
      have hflat : encodeDictOps (op :: rest) = encodeDictOp op ++ encodeDictOps rest := by
        simp [encodeDictOps]
      have hsub := ih hj
      have hget_off : ∀ (r : ℕ) (hr : r < 4),
          (encodeDictOps (op :: rest))[4 * (j + 1) + r]'(by rw [encodeDictOps_length, List.length_cons]; omega) =
            (encodeDictOps rest)[4 * j + r]'(by rw [encodeDictOps_length]; omega) := by
        intro r hr
        simp only [hflat]
        rw [List.getElem_append_right (by rw [hlen_op]; omega)]
        congr 1; rw [hlen_op]; omega
      exact ⟨by simpa using (hget_off 0 (by omega)).trans hsub.1,
        by simpa using (hget_off 1 (by omega)).trans hsub.2.1,
        by simpa using (hget_off 2 (by omega)).trans hsub.2.2.1,
        by simpa using (hget_off 3 (by omega)).trans hsub.2.2.2⟩

/-- Every key and value occurring in `ops` fits in `< 2 ^ w` (and `< 2 ^ bWord` when `K0 ≤ k`,
wait: each key word only needs `< 2 ^ w` since `wordToLimbs` splits any `w`-bit word into
`≤ 3` `bWord`-bit limbs when `w ≤ 3 * bWord`!). -/
def DictOpsValid (w : ℕ) (ops : List DictOp) : Prop :=
  ∀ x ∈ encodeDictOps ops, x < 2 ^ w

/-- Specification of `dictRunOps` (independent of cost bound; used both unconditionally and
probabilistically). -/
def dictRunOpsSpec (w : ℕ) : Spec (ℕ × ℕ × List DictOp) where
  pre := fun (k, bWord, ops) args =>
    ⨆ (buf : ℕ) (opsBuf : ℕ) (ansBuf : ℕ),
      ⌜args = [buf, k, bWord, opsBuf, ops.length, ansBuf] ∧
        1 ≤ k ∧ ops.length ≤ k ∧ 4096 < 2 ^ w ∧ dictMemSize k < 2 ^ w ∧
        (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧
          6 * bWord < 2 ^ w) ∧
        DictOpsValid w ops⌝ *
      Assn.list buf (List.replicate (dictMemSize k) 0) *
      Assn.list opsBuf (encodeDictOps ops) *
      Assn.list ansBuf (List.replicate (2 * ops.length) 0)
  post := fun (k, bWord, ops) args v =>
    ⨆ (buf : ℕ) (opsBuf : ℕ) (ansBuf : ℕ),
      ⌜args = [buf, k, bWord, opsBuf, ops.length, ansBuf] ∧ v = 0⌝ *
      Assn.list buf (List.replicate (dictMemSize k) 0) *
      Assn.list opsBuf (encodeDictOps ops) *
      Assn.list ansBuf (encodeDictAnss (evalAllOps DictState.empty ops).2)

private lemma encodeDictAnss_append (a1 a2 : List (Option ℕ)) :
    encodeDictAnss (a1 ++ a2) = encodeDictAnss a1 ++ encodeDictAnss a2 := by
  simp [encodeDictAnss]

private lemma list_take_append_set2 {l : List ℕ} {i a b : ℕ}
    (hi : 2 * i + 2 ≤ l.length) :
    ((l.set (2 * i) a).set (2 * i + 1) b).take (2 * (i + 1)) = l.take (2 * i) ++ [a, b] := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  simp only [List.getElem_take]
  by_cases hj : j < 2 * i
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    have htk : (l.take (2 * i)).length = 2 * i := by simp; omega
    simp only [htk]
    rcases (show j = 2 * i ∨ j = 2 * i + 1 by simp at hj1; omega) with rfl | rfl
    · simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    · simp only [show 2 * i + 1 - 2 * i = 1 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero, List.getElem_set_self]

private abbrev dictRunOpsLoopInv (w k buf bWord opsBuf ansBuf : ℕ) (S : DictProgramSpecs w)
    (ops : List DictOp) (StepCap : ℕ)
    (q : ℕ × DictMemState × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : SInv :=
  ⟨[buf, k, bWord, opsBuf, ops.length, ansBuf, q.2.2.2.1, q.1,
    q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1,
    q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2],
   q.1 ≤ ops.length ∧
   DictFullInv w k q.2.1 (evalAllOps DictState.empty (ops.take q.1)).1 ∧
   q.2.1.hdr.getD HDR_POOLLEN 0 ≤ q.1 ∧
   q.2.2.1.length = 2 * ops.length ∧
   q.2.2.1.take (2 * q.1) = encodeDictAnss (evalAllOps DictState.empty (ops.take q.1)).2 ∧
   (∀ j, 2 * q.1 ≤ j → j < 2 * ops.length → q.2.2.1.getD j 0 = 0),
   (ops.length - q.1) * (StepCap + 100) + S.K_clr * (k + 1) + 40,
   [q.2.1.toAssn buf k, Assn.list opsBuf (encodeDictOps ops), Assn.list ansBuf q.2.2.1]⟩

private theorem dictRunOps_stepCap_le {w k : ℕ} (S : DictProgramSpecs w) (ms : DictMemState)
    (hpl : ms.hdr.getD HDR_POOLLEN 0 ≤ k) :
    let StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
    (if ms.isFast then S.K_ff else S.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 100 ≤ StepCap ∧
    (if ms.isFast then S.K_ff else S.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 90 ≤ StepCap ∧
    (if ms.isFast then S.K_ff + S.K_inf else S.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 160 ≤ StepCap := by
  have h1 : S.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1) ≤ S.K_ps * (k + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hff : S.K_ff ≤ S.K_ff * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hinf : S.K_inf ≤ S.K_inf * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have h260 : 260 ≤ 260 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hdist : (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) =
      S.K_ps * (k + 1) + S.K_ff * (k + 1) + S.K_inf * (k + 1) + 260 * (k + 1) := by ring
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> rw [hdist] <;> omega)

private theorem dictRunOps_entry_cost_le {w k nOps : ℕ} (S : DictProgramSpecs w) (hk : 1 ≤ k) (hn : nOps ≤ k) :
    let StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
    S.K_cr * (k + 1) + nOps * (StepCap + 100) + S.K_clr * (k + 1) + 60 ≤
      (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (k + 1) ^ 2 := by
  dsimp only
  have hmul : nOps * ((S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) + 100) ≤
      (k + 1) * ((S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) + 100) :=
    Nat.mul_le_mul_right _ (by omega)
  have hk_sq : k + 1 ≤ (k + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hcr : S.K_cr * (k + 1) ≤ S.K_cr * (k + 1) ^ 2 := Nat.mul_le_mul_left _ hk_sq
  have hclr : S.K_clr * (k + 1) ≤ S.K_clr * (k + 1) ^ 2 := Nat.mul_le_mul_left _ hk_sq
  have h100 : (k + 1) * 100 + 60 ≤ 140 * (k + 1) ^ 2 := by
    have h4 : 4 ≤ (k + 1) ^ 2 := by
      have hk2 : 2 ≤ k + 1 := by omega
      calc 4 = 2 * 2 := by decide
        _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul hk2 hk2
        _ = (k + 1) ^ 2 := by rw [sq]
    have h2 : (k + 1) * 100 ≤ 100 * (k + 1) ^ 2 := by
      rw [Nat.mul_comm (k + 1) 100]; exact Nat.mul_le_mul_left 100 hk_sq
    omega
  have hstep_eq : (k + 1) * ((S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) + 100) =
      (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) ^ 2 + (k + 1) * 100 := by ring
  have hrhs : (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (k + 1) ^ 2 =
      S.K_cr * (k + 1) ^ 2 + S.K_clr * (k + 1) ^ 2 +
      (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) ^ 2 + 140 * (k + 1) ^ 2 := by ring
  rw [hrhs]
  omega

private theorem dictRunOps_branch_lookup {w k buf bWord opsBuf ansBuf i ru rbase rtag rk1 rk2 rval rabase rfound : ℕ}
    {c : ℤ} (S : DictProgramSpecs w) {ops : List DictOp}
    {msCur : DictMemState} {ansCur : List ℕ} {lk1 lk2 : ℕ}
    {Q : Outcome → Regs → Assn}
    (h1w : 1 < 2 ^ w)
    (hi_lt : i < ops.length) (h2i : 2 * i + 2 ≤ ansCur.length)
    (hinv_1 : DictFullInv w k msCur (evalAllOps DictState.empty (ops.take i)).1)
    (hinv_2 : msCur.hdr.getD HDR_POOLLEN 0 ≤ i)
    (hinv_3 : ansCur.length = 2 * ops.length)
    (hinv_4 : ansCur.take (2 * i) = encodeDictAnss (evalAllOps DictState.empty (ops.take i)).2)
    (hinv_5 : ∀ j, 2 * i ≤ j → j < 2 * ops.length → ansCur.getD j 0 = 0)
    (hop : ops[i] = DictOp.lookup lk1 lk2)
    (heval_succ : evalAllOps DictState.empty (ops.take (i + 1)) =
      let (ds', ans') := (ops[i]).eval (evalAllOps DictState.empty (ops.take i)).1
      (ds', (evalAllOps DictState.empty (ops.take i)).2 ++ [ans']))
    (hcap1 : (if msCur.isFast then S.K_ff else S.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1)) + 100 ≤
      (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1))
    (hc : (((ops.length : ℤ) - i) * (((S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) : ℕ) + 100) +
        S.K_clr * (k + 1) + 40 : ℤ) - 60 ≤ c) :
    let StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
    SE w dictProgram
      ["buf", "k", "bWord", "opsBuf", "nOps", "ansBuf", "u", "i", "base", "tag", "k1", "k2", "val", "abase", "found"]
      [buf, k, bWord, opsBuf, ops.length, ansBuf, ru, i, 4 * i, 0, lk1, lk2, 0, 2 * i, rfound]
      c
      [msCur.toAssn buf k, Assn.list opsBuf (encodeDictOps ops), Assn.list ansBuf ansCur]
      (.seq
        (.cond (.bin .eq (.reg 9) (.const 0))
          (.seq
            (.call 14 (dictIdx "dictLookup")
              [.reg 0, .reg 10, .reg 11, .bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)])
            (.store (.bin .add (.reg 5) (.reg 13)) (.reg 14)))
          (.seq (.store (.bin .add (.reg 5) (.reg 13)) (.const 0))
            (.seq (.store (.bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)) (.const 0))
              (.cond (.bin .eq (.reg 9) (.const 1))
                (.call 6 (dictIdx "dictInsert") [.reg 0, .reg 10, .reg 11, .reg 12])
                (.call 6 (dictIdx "dictDelete") [.reg 0, .reg 10, .reg 11])))))
        (.assign 7 (.bin .add (.reg 7) (.const 1))))
      (SE.loopPost (fun q => ops.length - q.1)
        (dictRunOpsLoopInv w k buf bWord opsBuf ansBuf S ops StepCap)
        (i, msCur, ansCur, ru, rbase, rtag, rk1, rk2, rval, rabase, rfound) Q) := by
  dsimp only
  set StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
  have hLk := S.hLookup
  sep_step -- if tag == 0 (auto then)
  sep_step -- reassociate seq
  have hready := hinv_1.toFindReady
  have hbd := hinv_1.findEntryVal_bound lk1 lk2
  sep_apply dict_list_split3 ansBuf (xs := ansCur) (off := 2 * i + 1) (len := 1) (by omega)
  have h1_eq : (ansCur.drop (2 * i + 1)).take 1 = [ansCur.getD (2 * i + 1) 0] := by
    rw [List.getD_eq_getElem _ 0 (by omega),
        List.drop_eq_getElem_cons (by omega : 2 * i + 1 < ansCur.length)]
    rfl
  have h0_val : ansCur.getD (2 * i + 1) 0 = 0 := hinv_5 (2 * i + 1) (by omega) (by omega)
  rw [h1_eq, h0_val, Assn.list_singleton]
  sep_step -- found := lk(buf, k1, k2, ansBuf + abase + 1)
  have hlk_pres := hinv_1.lookup_preserves (ms' := ms') (by cases msCur <;> cases ms' <;> assumption)
  have hlk_ans := hinv_1.lookup_ans lk1 lk2 0
  rw [← Assn.list_singleton]
  have hj3 := dict_list_join3 ansBuf (xs := ansCur) (ys := [outVal']) (off := 2 * i + 1) (by simp; omega)
  simp only [List.length_singleton] at hj3
  sep_apply hj3
  set ans1 := listWriteAt ansCur (2 * i + 1) [outVal']
  have hans1_len : ans1.length = 2 * ops.length := by
    rw [listWriteAt_length (by simp; omega)]; exact hinv_3
  have hans1_eq : ans1 = ansCur.set (2 * i + 1) outVal' := by
    refine List.ext_getElem (by simp [hans1_len, hinv_3]) fun j hj1 hj2 => ?_
    have hlt1 : j < ans1.length := hj1
    rw [← List.getD_eq_getElem ans1 0 hlt1, ← List.getD_eq_getElem _ 0 hj2]
    by_cases hj : j = 2 * i + 1
    · subst hj
      rw [getD_listWriteAt_mem (by simp; omega) le_rfl (by simp),
          inv_getD_set_self (by omega)]; simp
    · rcases Nat.lt_or_gt_of_ne hj with hlt' | hgt'
      · rw [getD_listWriteAt_lt (by simp; omega) hlt', inv_getD_set_ne (by omega)]
      · rw [getD_listWriteAt_ge (by simp; omega) (by simp; omega), inv_getD_set_ne (by omega)]
  rw [hans1_eq]
  sep_run
  · have hcr : ((ops.length : ℤ) - i) * (StepCap + 100) =
        ((ops.length : ℤ) - (i + 1)) * (StepCap + 100) + StepCap + 100 := by ring
    cases hfast : msCur.isFast <;> simp only [hfast, ↓reduceIte, Bool.false_eq_true] at hcap1 ⊢
    · have hcap1z : ((S.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1) + 100 : ℕ) : ℤ) ≤ (StepCap : ℤ) := by
        exact_mod_cast hcap1
      push_cast at hcap1z hc ⊢; omega
    · have hcap1z : ((S.K_ff + 100 : ℕ) : ℤ) ≤ (StepCap : ℤ) := by exact_mod_cast hcap1
      push_cast at hcap1z hc ⊢; omega
  · rw [heval_succ, hop]; exact hlk_pres.1
  · rw [heval_succ, hop, encodeDictAnss_append]
    dsimp only [DictOp.eval]
    have hswap : (ansCur.set (2 * i + 1) outVal').set (2 * i) found =
        (ansCur.set (2 * i) found).set (2 * i + 1) outVal' :=
      List.set_comm _ _ (by omega)
    rw [hswap, list_take_append_set2 (by omega), hinv_4]
    congr 1
    have hres : (found, outVal') = match (evalAllOps DictState.empty (ops.take i)).1 (lk1, lk2) with
        | none => (0, 0) | some v => (1, v) :=
      (Prod.ext ‹_› ‹_›).trans hlk_ans
    cases hds : (evalAllOps DictState.empty (ops.take i)).1 (lk1, lk2) with
    | none =>
      rw [hds] at hres; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; rfl
    | some v =>
      rw [hds] at hres; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; rfl
  · intro j hj1 hj2
    rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]
    exact hinv_5 j (by omega) hj2

private theorem dictRunOps_branch_insert {w k buf bWord opsBuf ansBuf i ru rbase rtag rk1 rk2 rval rabase rfound : ℕ}
    {c : ℤ} (S : DictProgramSpecs w) {ops : List DictOp}
    {msCur : DictMemState} {ansCur : List ℕ} {ik1 ik2 iv : ℕ}
    {Q : Outcome → Regs → Assn}
    (h1w : 1 < 2 ^ w)
    (hi_lt : i < ops.length) (hops_le : ops.length ≤ k) (h2i : 2 * i + 2 ≤ ansCur.length)
    (hinv_1 : DictFullInv w k msCur (evalAllOps DictState.empty (ops.take i)).1)
    (hinv_2 : msCur.hdr.getD HDR_POOLLEN 0 ≤ i)
    (hinv_3 : ansCur.length = 2 * ops.length)
    (hinv_4 : ansCur.take (2 * i) = encodeDictAnss (evalAllOps DictState.empty (ops.take i)).2)
    (hinv_5 : ∀ j, 2 * i ≤ j → j < 2 * ops.length → ansCur.getD j 0 = 0)
    (hop : ops[i] = DictOp.insert ik1 ik2 iv)
    (heval_succ : evalAllOps DictState.empty (ops.take (i + 1)) =
      let (ds', ans') := (ops[i]).eval (evalAllOps DictState.empty (ops.take i)).1
      (ds', (evalAllOps DictState.empty (ops.take i)).2 ++ [ans']))
    (hcap3 : (if msCur.isFast then S.K_ff + S.K_inf else S.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1)) + 160 ≤
      (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1))
    (hc : (((ops.length : ℤ) - i) * (((S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) : ℕ) + 100) +
        S.K_clr * (k + 1) + 40 : ℤ) - 60 ≤ c) :
    let StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
    SE w dictProgram
      ["buf", "k", "bWord", "opsBuf", "nOps", "ansBuf", "u", "i", "base", "tag", "k1", "k2", "val", "abase", "found"]
      [buf, k, bWord, opsBuf, ops.length, ansBuf, ru, i, 4 * i, 1, ik1, ik2, iv, 2 * i, rfound]
      c
      [msCur.toAssn buf k, Assn.list opsBuf (encodeDictOps ops), Assn.list ansBuf ansCur]
      (.seq
        (.cond (.bin .eq (.reg 9) (.const 0))
          (.seq
            (.call 14 (dictIdx "dictLookup")
              [.reg 0, .reg 10, .reg 11, .bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)])
            (.store (.bin .add (.reg 5) (.reg 13)) (.reg 14)))
          (.seq (.store (.bin .add (.reg 5) (.reg 13)) (.const 0))
            (.seq (.store (.bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)) (.const 0))
              (.cond (.bin .eq (.reg 9) (.const 1))
                (.call 6 (dictIdx "dictInsert") [.reg 0, .reg 10, .reg 11, .reg 12])
                (.call 6 (dictIdx "dictDelete") [.reg 0, .reg 10, .reg 11])))))
        (.assign 7 (.bin .add (.reg 7) (.const 1))))
      (SE.loopPost (fun q => ops.length - q.1)
        (dictRunOpsLoopInv w k buf bWord opsBuf ansBuf S ops StepCap)
        (i, msCur, ansCur, ru, rbase, rtag, rk1, rk2, rval, rabase, rfound) Q) := by
  dsimp only
  set StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
  have hIns := S.hInsert
  sep_step -- if tag == 0 (auto else)
  sep_step -- reassociate seq
  sep_step -- mem[ansBuf + abase] := 0
  sep_step -- reassociate seq
  sep_step -- mem[ansBuf + abase + 1] := 0
  sep_step -- if tag == 1 (auto then)
  obtain ⟨hpre1, hpre2, hpre3, hpre4⟩ := hinv_1.insert_pre ik1 ik2 iv (fun _ => by omega)
  have hpre4' : match msCur with
      | .big st =>
        dictFindEntryVal msCur ik1 ik2 = 0 → st.hdr.getD HDR_FALLBACK 0 = 0 →
          ∀ scr', scr'.length = 815 →
            DictInsertNewFastPre w k ik1 ik2 (msCur.hdr.getD HDR_POOLLEN 0 + 1)
              { st with hdr := st.hdr.set HDR_POOLLEN (msCur.hdr.getD HDR_POOLLEN 0 + 1),
                        pool := poolWriteNew st.pool (msCur.hdr.getD HDR_POOLLEN 0) ik1 ik2 iv,
                        scr := scr' } (BigInv w k)
      | .small _ => True := by cases msCur <;> exact hpre4
  sep_step from (k, msCur, ik1, ik2, iv, BigInv w k) -- u := ins(buf, k1, k2, val)
  have hins_pres := hinv_1.insert_preserves (ms' := ms') ‹_› (fun _ => by omega) ‹_›
  sep_run
  · have hcr : ((ops.length : ℤ) - i) * (StepCap + 100) =
        ((ops.length : ℤ) - (i + 1)) * (StepCap + 100) + StepCap + 100 := by ring
    cases hfast : msCur.isFast <;> simp only [hfast, ↓reduceIte, Bool.false_eq_true] at hcap3 ⊢
    · have hcap3z : ((S.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1) + 160 : ℕ) : ℤ) ≤ (StepCap : ℤ) := by
        exact_mod_cast hcap3
      push_cast at hcap3z hc ⊢; omega
    · have hcap3z : ((S.K_ff + S.K_inf + 160 : ℕ) : ℤ) ≤ (StepCap : ℤ) := by exact_mod_cast hcap3
      push_cast at hcap3z hc ⊢; omega
  · rw [heval_succ, hop]; exact hins_pres.1
  · rw [heval_succ, hop, encodeDictAnss_append, list_take_append_set2 (by omega), hinv_4]
    rfl
  · intro j hj1 hj2
    rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]
    exact hinv_5 j (by omega) hj2
  · exact hpre4'

private theorem dictRunOps_branch_delete {w k buf bWord opsBuf ansBuf i ru rbase rtag rk1 rk2 rval rabase rfound : ℕ}
    {c : ℤ} (S : DictProgramSpecs w) {ops : List DictOp}
    {msCur : DictMemState} {ansCur : List ℕ} {dk1 dk2 : ℕ}
    {Q : Outcome → Regs → Assn}
    (h1w : 1 < 2 ^ w)
    (hi_lt : i < ops.length) (h2i : 2 * i + 2 ≤ ansCur.length)
    (hinv_1 : DictFullInv w k msCur (evalAllOps DictState.empty (ops.take i)).1)
    (hinv_2 : msCur.hdr.getD HDR_POOLLEN 0 ≤ i)
    (hinv_3 : ansCur.length = 2 * ops.length)
    (hinv_4 : ansCur.take (2 * i) = encodeDictAnss (evalAllOps DictState.empty (ops.take i)).2)
    (hinv_5 : ∀ j, 2 * i ≤ j → j < 2 * ops.length → ansCur.getD j 0 = 0)
    (hop : ops[i] = DictOp.delete dk1 dk2)
    (heval_succ : evalAllOps DictState.empty (ops.take (i + 1)) =
      let (ds', ans') := (ops[i]).eval (evalAllOps DictState.empty (ops.take i)).1
      (ds', (evalAllOps DictState.empty (ops.take i)).2 ++ [ans']))
    (hcap2 : (if msCur.isFast then S.K_ff else S.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1)) + 90 ≤
      (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1))
    (hc : (((ops.length : ℤ) - i) * (((S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1) : ℕ) + 100) +
        S.K_clr * (k + 1) + 40 : ℤ) - 60 ≤ c) :
    let StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
    SE w dictProgram
      ["buf", "k", "bWord", "opsBuf", "nOps", "ansBuf", "u", "i", "base", "tag", "k1", "k2", "val", "abase", "found"]
      [buf, k, bWord, opsBuf, ops.length, ansBuf, ru, i, 4 * i, 2, dk1, dk2, 0, 2 * i, rfound]
      c
      [msCur.toAssn buf k, Assn.list opsBuf (encodeDictOps ops), Assn.list ansBuf ansCur]
      (.seq
        (.cond (.bin .eq (.reg 9) (.const 0))
          (.seq
            (.call 14 (dictIdx "dictLookup")
              [.reg 0, .reg 10, .reg 11, .bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)])
            (.store (.bin .add (.reg 5) (.reg 13)) (.reg 14)))
          (.seq (.store (.bin .add (.reg 5) (.reg 13)) (.const 0))
            (.seq (.store (.bin .add (.bin .add (.reg 5) (.reg 13)) (.const 1)) (.const 0))
              (.cond (.bin .eq (.reg 9) (.const 1))
                (.call 6 (dictIdx "dictInsert") [.reg 0, .reg 10, .reg 11, .reg 12])
                (.call 6 (dictIdx "dictDelete") [.reg 0, .reg 10, .reg 11])))))
        (.assign 7 (.bin .add (.reg 7) (.const 1))))
      (SE.loopPost (fun q => ops.length - q.1)
        (dictRunOpsLoopInv w k buf bWord opsBuf ansBuf S ops StepCap)
        (i, msCur, ansCur, ru, rbase, rtag, rk1, rk2, rval, rabase, rfound) Q) := by
  dsimp only
  set StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
  have hDel := S.hDelete
  sep_step -- if tag == 0 (auto else)
  sep_step -- reassociate seq
  sep_step -- mem[ansBuf + abase] := 0
  sep_step -- reassociate seq
  sep_step -- mem[ansBuf + abase + 1] := 0
  sep_step -- if tag == 1 (auto else)
  have hready := hinv_1.toFindReady
  have hbd := hinv_1.findEntryVal_bound dk1 dk2
  sep_step -- u := del(buf, k1, k2)
  have hdel_pres := hinv_1.delete_preserves (ms' := ms') ‹_› (by cases msCur <;> cases ms' <;> assumption)
  sep_run
  · have hcr : ((ops.length : ℤ) - i) * (StepCap + 100) =
        ((ops.length : ℤ) - (i + 1)) * (StepCap + 100) + StepCap + 100 := by ring
    cases hfast : msCur.isFast <;> simp only [hfast, ↓reduceIte, Bool.false_eq_true] at hcap2 ⊢
    · have hcap2z : ((S.K_ps * (msCur.hdr.getD HDR_POOLLEN 0 + 1) + 90 : ℕ) : ℤ) ≤ (StepCap : ℤ) := by
        exact_mod_cast hcap2
      push_cast at hcap2z hc ⊢; omega
    · have hcap2z : ((S.K_ff + 90 : ℕ) : ℤ) ≤ (StepCap : ℤ) := by exact_mod_cast hcap2
      push_cast at hcap2z hc ⊢; omega
  · rw [heval_succ, hop]; exact hdel_pres.1
  · rw [heval_succ, hop, encodeDictAnss_append, list_take_append_set2 (by omega), hinv_4]
    rfl
  · intro j hj1 hj2
    rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]
    exact hinv_5 j (by omega) hj2

/-- **Unconditional exactness of `dictRunOps`**: for EVERY random tape `ω : ℕ → Bool`, `dictRunOps`
on `dictProgram` halts, writes exact `encodeDictAnss (evalAllOps DictState.empty ops).2` to `ansBuf`,
and returns `buf` (`dictMemSize k = 700 * (k + 1)` cells) all-zero, in worst-case `O((k + 1)^2)`
steps. -/
theorem dictRunOps_meets {w : ℕ} (S : DictProgramSpecs w) :
    Meets w dictProgram (dictIdx "dictRunOps")
      ((dictRunOpsSpec w).withCost fun x _ =>
        (S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (x.1 + 1) ^ 2) := by
  have pDrv : dictDriverMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hp : dictProgram.procs[dictIdx "dictRunOps"]? =
      some (dictRunOps (dictIdx "dictCreate") (dictIdx "dictLookup")
        (dictIdx "dictDelete") (dictIdx "dictInsert") (dictIdx "dictClear")) :=
    pDrv.get (n := "dictRunOps") (b := fun idx => dictRunOps (idx "dictCreate") (idx "dictLookup")
      (idx "dictDelete") (idx "dictInsert") (idx "dictClear")) (by simp [dictDriverMod])
  have hCr := S.hCreate
  have hClr := S.hClear
  sep_enter ⟨k, bWord, ops⟩
  set StepCap : ℕ := (S.K_ps + S.K_ff + S.K_inf + 260) * (k + 1)
  sep_words
  have h1w : 1 < 2 ^ w := by omega
  have h2w : 2 < 2 ^ w := by omega
  have h4w : 4 < 2 ^ w := by omega
  sep_step -- u := cr(buf, k, bWord)
  have hInv0 : DictFullInv w k ms DictState.empty := DictFullInv.of_postCreate h h_3 h_7
  have hPlen0 : ms.hdr.getD HDR_POOLLEN 0 = 0 := by
    cases ms with
    | small st => exact h_7.2.2.2.2.2.2.1
    | big st => exact h_7.2.2.2.2.2.2.1
  sep_step -- i := 0
  sep_while (fun q : ℕ × DictMemState × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[buf, k, bWord, opsBuf, ops.length, ansBuf, q.2.2.2.1, q.1,
       q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2],
      q.1 ≤ ops.length ∧
      DictFullInv w k q.2.1 (evalAllOps DictState.empty (ops.take q.1)).1 ∧
      q.2.1.hdr.getD HDR_POOLLEN 0 ≤ q.1 ∧
      q.2.2.1.length = 2 * ops.length ∧
      q.2.2.1.take (2 * q.1) = encodeDictAnss (evalAllOps DictState.empty (ops.take q.1)).2 ∧
      (∀ j, 2 * q.1 ≤ j → j < 2 * ops.length → q.2.2.1.getD j 0 = 0),
      (ops.length - q.1) * (StepCap + 100) + S.K_clr * (k + 1) + 40,
      [q.2.1.toAssn buf k, Assn.list opsBuf (encodeDictOps ops), Assn.list ansBuf q.2.2.1]⟩ : SInv))
    (fun q => ops.length - q.1)
    from (0, ms, List.replicate (2 * ops.length) 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨i, msCur, ansCur, ru, rbase, rtag, rk1, rk2, rval, rabase, rfound⟩
  · have hi_lt : i < ops.length := by omega
    have h4i : 4 * i + 4 ≤ (encodeDictOps ops).length := by rw [encodeDictOps_length]; omega
    have h2i : 2 * i + 2 ≤ ansCur.length := by omega
    have hops_w : opsBuf + (encodeDictOps ops).length ≤ 2 ^ w :=
      hwords_2 (List.ne_nil_of_length_pos (by omega))
    have hans_w : ansBuf + ansCur.length ≤ 2 ^ w := by
      have h3 := hwords_3 (List.ne_nil_of_length_pos (by simp; omega))
      simp only [List.length_replicate] at h3; omega
    have h4i_w : 4 * i < 2 ^ w := by omega
    have h2i_w : 2 * i < 2 ^ w := by omega
    have htake_succ : ops.take (i + 1) = ops.take i ++ [ops[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt]; rfl
    have heval_succ : evalAllOps DictState.empty (ops.take (i + 1)) =
        let (ds', ans') := (ops[i]).eval (evalAllOps DictState.empty (ops.take i)).1
        (ds', (evalAllOps DictState.empty (ops.take i)).2 ++ [ans']) := by
      rw [htake_succ, evalAllOps_append]
      simp [evalAllOps]
    have hget := encodeDictOps_getD ops hi_lt
    have hcaps := dictRunOps_stepCap_le (k := k) S msCur (by omega)
    sep_step -- base := 4 * i
    sep_step -- tag := mem[opsBuf + base]
    sep_step -- k1 := mem[opsBuf + base + 1]
    sep_step -- k2 := mem[opsBuf + base + 2]
    sep_step -- val := mem[opsBuf + base + 3]
    sep_step -- abase := 2 * i
    subst tag k1 k2 val
    cases hop : ops[i] with
    | lookup lk1 lk2 =>
      rw [hop] at hget; dsimp only at hget
      rw [hget.1, hget.2.1, hget.2.2.1, hget.2.2.2]
      refine dictRunOps_branch_lookup S h1w hi_lt h2i
        hinv_1 hinv_2 hinv_3 hinv_4 hinv_5 hop heval_succ hcaps.1 ?_
      dsimp only [StepCap]; push_cast; omega
    | insert ik1 ik2 iv =>
      rw [hop] at hget; dsimp only at hget
      rw [hget.1, hget.2.1, hget.2.2.1, hget.2.2.2]
      refine dictRunOps_branch_insert S h1w hi_lt h_1 h2i
        hinv_1 hinv_2 hinv_3 hinv_4 hinv_5 hop heval_succ hcaps.2.2 ?_
      dsimp only [StepCap]; push_cast; omega
    | delete dk1 dk2 =>
      rw [hop] at hget; dsimp only at hget
      rw [hget.1, hget.2.1, hget.2.2.1, hget.2.2.2]
      refine dictRunOps_branch_delete S h1w hi_lt h2i
        hinv_1 hinv_2 hinv_3 hinv_4 hinv_5 hop heval_succ hcaps.2.1 ?_
      dsimp only [StepCap]; push_cast; omega
  · have hi_eq : i = ops.length := by omega
    subst hi_eq
    have hans_eq : ansCur = encodeDictAnss (evalAllOps DictState.empty ops).2 := by
      have htk := hinv_4
      rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl] at htk
      exact htk
    rw [hans_eq]
    sep_apply DictMemState.toAssn_eq_list hinv_1.1.hwf buf
    have hmlen : msCur.toList.length = dictMemSize k := msCur.toList_length hinv_1.1.hwf
    sep_step -- u := clr(buf, k)
    sep_run
  · have h1z : ((S.K_cr * (k + 1) + ops.length * (StepCap + 100) + S.K_clr * (k + 1) + 60 : ℕ) : ℤ) ≤
        (((S.K_cr + S.K_clr + S.K_ps + S.K_ff + S.K_inf + 400) * (k + 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast dictRunOps_entry_cost_le S h h_1
    push_cast at h1z ⊢; simp only [sub_zero]; omega

/-! ### 3. Determinism, position preservation, and exact-tape semantics on `dictProgram` -/

/-- `exec` is monotone in fuel: if it returns `some res` at `fuel₁`, it returns the same
`some res` at any `fuel₂ ≥ fuel₁`. -/
theorem exec_fuel_mono {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {fuel₁ fuel₂ : ℕ} {s : Stmt} {st : State} {res : Outcome × State × ℕ},
      fuel₁ ≤ fuel₂ → exec w p ω fuel₁ s st = some res → exec w p ω fuel₂ s st = some res
  | 0, _, _, _, _, _, h => by simp [exec] at h
  | fuel₁ + 1, fuel₂, s, st, res, hle, h => by
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      have hle' : fuel₁ ≤ fuel₂ := by omega
      cases s with
      | nop | assign _ _ | store _ _ | rand _ | ret _ =>
        simpa [exec] using h
      | seq s1 s2 =>
        simp only [exec] at h ⊢
        cases h1 : exec w p ω fuel₁ s1 st with
        | none => simp [h1] at h
        | some r1 =>
          simp only [h1] at h
          rw [exec_fuel_mono hle' h1]
          rcases r1 with ⟨o1, st1, c1⟩
          cases o1 with
          | returned v => exact h
          | normal =>
            dsimp only
            cases h2 : exec w p ω fuel₁ s2 st1 with
            | none => simp [h2] at h
            | some r2 => simp only [h2] at h; rw [exec_fuel_mono hle' h2]; exact h
      | cond e s1 s2 =>
        simp only [exec] at h ⊢
        cases he : e.eval w st with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h
          dsimp only
          cases hb : exec w p ω fuel₁ (if v = 0 then s2 else s1) st with
          | none => simp [hb] at h
          | some r => simp only [hb] at h; rw [exec_fuel_mono hle' hb]; exact h
      | loop e body =>
        simp only [exec] at h ⊢
        cases he : e.eval w st with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h ⊢; exact h
          · simp only [hv, ↓reduceIte] at h ⊢
            cases hb : exec w p ω fuel₁ body st with
            | none => simp [hb] at h
            | some r1 =>
              simp only [hb] at h; rw [exec_fuel_mono hle' hb]
              rcases r1 with ⟨o1, st1, c1⟩
              cases o1 with
              | returned u => exact h
              | normal =>
                dsimp only
                cases hl : exec w p ω fuel₁ (.loop e body) st1 with
                | none => simp [hl] at h
                | some r2 => simp only [hl] at h; rw [exec_fuel_mono hle' hl]; exact h
      | call r f args =>
        simp only [exec] at h ⊢
        cases ha : evalArgs w st args with
        | none => rw [ha] at h; cases h
        | some vs =>
          rw [ha] at h
          cases hp : p.procs[f]? with
          | none => rw [hp] at h; cases h
          | some body =>
            rw [hp] at h
            dsimp only at h ⊢
            cases hb : exec w p ω fuel₁ body { st with regs := fun i => vs.getD i 0 } with
            | none => rw [hb] at h; cases h
            | some r1 => rw [hb] at h; rw [exec_fuel_mono hle' hb]; exact h

/-- **Determinism of `Runs`**: for fixed `(w, p, ω, s, st)`, any two runs produce the exact same
`(o, st', k)`. -/
theorem Runs.det {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {st : State}
    {o₁ o₂ : Outcome} {st₁ st₂ : State} {k₁ k₂ : ℕ}
    (h₁ : Runs w p ω s st o₁ st₁ k₁) (h₂ : Runs w p ω s st o₂ st₂ k₂) :
    o₁ = o₂ ∧ st₁ = st₂ ∧ k₁ = k₂ := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  have h1 := exec_fuel_mono (Nat.le_max_left f₁ f₂) hf₁
  have h2 := exec_fuel_mono (Nat.le_max_right f₁ f₂) hf₂
  rw [h1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h2
  exact ⟨h2.1, h2.2.1, h2.2.2⟩

/-- Depth-1 check that a statement contains no `.rand` and only calls procedures accepted by `ok`. -/
def stmtNoRandIn (ok : ℕ → Bool) : Stmt → Bool
  | .rand _ => false
  | .seq s1 s2 => stmtNoRandIn ok s1 && stmtNoRandIn ok s2
  | .cond _ s1 s2 => stmtNoRandIn ok s1 && stmtNoRandIn ok s2
  | .loop _ body => stmtNoRandIn ok body
  | .call _ f _ => ok f
  | _ => true

private theorem exec_pos_eq_of_stmtNoRandIn {w : ℕ} {p : Program} {ω : ℕ → Bool} {ok : ℕ → Bool}
    (hok : ∀ f body, ok f = true → p.procs[f]? = some body → stmtNoRandIn ok body = true) :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ},
      stmtNoRandIn ok s = true → exec w p ω fuel s st = some (o, st', k) → st'.pos = st.pos
  | 0, _, _, _, _, _, _, h => by simp [exec] at h
  | fuel + 1, s, st, o, st', k, hnr, h => by
    cases s with
    | nop => simp [exec] at h; rcases h with ⟨_, rfl, _⟩; rfl
    | assign r e =>
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v => simp [he] at h; rcases h with ⟨_, rfl, _⟩; rfl
    | store a e =>
      simp only [exec] at h
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h
      rcases h with ⟨_, rfl, _⟩; rfl
    | rand _ => simp [stmtNoRandIn] at hnr
    | ret e =>
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v => simp [he] at h; rcases h with ⟨_, rfl, _⟩; rfl
    | seq s1 s2 =>
      simp only [stmtNoRandIn, Bool.and_eq_true] at hnr
      simp only [exec] at h
      cases h1 : exec w p ω fuel s1 st with
      | none => simp [h1] at h
      | some r1 =>
        simp only [h1] at h
        rcases r1 with ⟨o1, st1, c1⟩
        have hp1 := exec_pos_eq_of_stmtNoRandIn hok hnr.1 h1
        cases o1 with
        | returned v => simp at h; rcases h with ⟨_, rfl, _⟩; exact hp1
        | normal =>
          cases h2 : exec w p ω fuel s2 st1 with
          | none => simp [h2] at h
          | some r2 =>
            simp only [h2] at h; rcases r2 with ⟨o2, st2, c2⟩; simp at h
            rcases h with ⟨_, rfl, _⟩
            exact (exec_pos_eq_of_stmtNoRandIn hok hnr.2 h2).trans hp1
    | cond e s1 s2 =>
      simp only [stmtNoRandIn, Bool.and_eq_true] at hnr
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : exec w p ω fuel (if v = 0 then s2 else s1) st with
        | none => simp [hb] at h
        | some r1 =>
          simp only [hb] at h; rcases r1 with ⟨o1, st1, c1⟩; simp at h
          rcases h with ⟨_, rfl, _⟩
          split_ifs at hb
          · exact exec_pos_eq_of_stmtNoRandIn hok hnr.2 hb
          · exact exec_pos_eq_of_stmtNoRandIn hok hnr.1 hb
    | loop e body =>
      simp only [stmtNoRandIn] at hnr
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp [hv] at h; rcases h with ⟨_, rfl, _⟩; rfl
        · simp only [hv, ↓reduceIte] at h
          cases hb : exec w p ω fuel body st with
          | none => simp [hb] at h
          | some r1 =>
            simp only [hb] at h; rcases r1 with ⟨o1, st1, c1⟩
            have hp1 := exec_pos_eq_of_stmtNoRandIn hok hnr hb
            cases o1 with
            | returned u => simp at h; rcases h with ⟨_, rfl, _⟩; exact hp1
            | normal =>
              cases hl : exec w p ω fuel (.loop e body) st1 with
              | none => simp [hl] at h
              | some r2 =>
                simp only [hl] at h; rcases r2 with ⟨o2, st2, c2⟩; simp at h
                rcases h with ⟨_, rfl, _⟩
                exact (exec_pos_eq_of_stmtNoRandIn hok (s := .loop e body) hnr hl).trans hp1
    | call r f args =>
      simp only [stmtNoRandIn] at hnr
      simp only [exec] at h
      cases ha : evalArgs w st args with
      | none => rw [ha] at h; cases h
      | some vs =>
        rw [ha] at h
        cases hp : p.procs[f]? with
        | none => rw [hp] at h; cases h
        | some body =>
          rw [hp] at h
          dsimp only at h
          cases hb : exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => rw [hb] at h; cases h
          | some r1 =>
            rw [hb] at h; rcases r1 with ⟨o1, st1, c1⟩; dsimp only at h
            rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            have hp1 := exec_pos_eq_of_stmtNoRandIn hok (hok f body hnr hp) hb
            simpa using hp1

/-- If `ok` is closed under `stmtNoRandIn` in `p`, then any run of a statement with
`stmtNoRandIn ok s = true` leaves `st.pos` unchanged. -/
theorem Runs.pos_eq_of_noRandIn {w : ℕ} {p : Program} {ω : ℕ → Bool} {ok : ℕ → Bool}
    (hok : ∀ f body, ok f = true → p.procs[f]? = some body → stmtNoRandIn ok body = true)
    {s : Stmt} {st st' : State} {o : Outcome} {k : ℕ}
    (hnr : stmtNoRandIn ok s = true) (hrun : Runs w p ω s st o st' k) :
    st'.pos = st.pos := by
  obtain ⟨fuel, hf⟩ := hrun
  exact exec_pos_eq_of_stmtNoRandIn hok hnr hf

/-- Procedure indices in `dictProgram` that may (directly or transitively) execute `rand`. -/
def dictRandIdxs : List ℕ :=
  ["randLimbs", "randBits", "samplePolyCoeff", "samplePolyCoeffs",
   "testPrimeCand", "tryPrimeCand", "findPrime", "pickSecParams",
   "bgStepPick", "bgStep", "dictDrawA1A2", "dictCreateBig",
   "dictCreate", "dictInsertNewFast", "dictInsert", "dictRunOps"].map dictIdx

/-- `isDictDet f = true` iff procedure `f` in `dictProgram` is purely deterministic (no `rand`). -/
def isDictDet (f : ℕ) : Bool :=
  decide (f < dictProgram.procs.length) && !(dictRandIdxs.contains f)

private theorem dictProgram_det_closed_bool :
    (List.range dictProgram.procs.length).all (fun f =>
      if isDictDet f then
        match dictProgram.procs[f]? with
        | some body => stmtNoRandIn isDictDet body
        | none => false
      else true) = true := by
  decide

theorem dictProgram_det_closed :
    ∀ f body, isDictDet f = true → dictProgram.procs[f]? = some body →
      stmtNoRandIn isDictDet body = true := by
  intro f body hf hproc
  have hlt : f < dictProgram.procs.length := by
    simp only [isDictDet, Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1
  have h := List.all_eq_true.mp dictProgram_det_closed_bool f (List.mem_range.mpr hlt)
  simp only [hf, ↓reduceIte, hproc] at h
  exact h

/-- Any run of a deterministic procedure `f` (`isDictDet f = true`) in `dictProgram` preserves
`st.pos`. -/
theorem dictProgram_det_pos_eq {w f : ℕ} {ω : ℕ → Bool} {body : Stmt}
    {st st' : State} {o : Outcome} {cost : ℕ}
    (hf : isDictDet f = true) (hproc : dictProgram.procs[f]? = some body)
    (hrun : Runs w dictProgram ω body st o st' cost) :
    st'.pos = st.pos :=
  Runs.pos_eq_of_noRandIn dictProgram_det_closed (dictProgram_det_closed f body hf hproc) hrun

theorem isDictDet_copy : isDictDet (dictIdx "copy") = true := by decide
theorem isDictDet_limbsCmp : isDictDet (dictIdx "limbsCmp") = true := by decide
theorem isDictDet_computeBarrettMu : isDictDet (dictIdx "computeBarrettMu") = true := by decide
theorem isDictDet_limbsDecompMR : isDictDet (dictIdx "limbsDecompMR") = true := by decide
theorem isDictDet_mrWitnessTest : isDictDet (dictIdx "mrWitnessTest") = true := by decide
theorem isDictDet_barrettReduce : isDictDet (dictIdx "barrettReduce") = true := by decide
theorem isDictDet_initMathParams : isDictDet (dictIdx "initMathParams") = true := by decide
theorem isDictDet_evalKeyBuckets : isDictDet (dictIdx "evalKeyBuckets") = true := by decide
theorem isDictDet_qTabInsert : isDictDet (dictIdx "qTabInsert") = true := by decide
theorem isDictDet_bgStepIdle : isDictDet (dictIdx "bgStepIdle") = true := by decide
theorem isDictDet_bgStepCopy : isDictDet (dictIdx "bgStepCopy") = true := by decide
theorem isDictDet_bgStepInsert : isDictDet (dictIdx "bgStepInsert") = true := by decide
theorem isDictDet_bgStepClear : isDictDet (dictIdx "bgStepClear") = true := by decide
theorem isDictDet_bgStepCommit : isDictDet (dictIdx "bgStepCommit") = true := by decide

/-! ### 4. Exact-tape functions and proofs for the randomized kernels -/

/-- Exact masked limb list written by `randBits(dst, n, b, totalBits)` from tape `(ω, pos)`. -/
def randBitsList (ω : ℕ → Bool) (pos w b n totalBits : ℕ) : List ℕ :=
  let raw := randLimbsList ω pos w b n
  let full := totalBits / b
  let rem := totalBits % b
  List.ofFn fun i : Fin n =>
    if i.1 < full then raw.getD i.1 0
    else if i.1 = full then raw.getD i.1 0 % 2 ^ rem
    else 0

theorem randBitsList_length (ω : ℕ → Bool) (pos w b n totalBits : ℕ) :
    (randBitsList ω pos w b n totalBits).length = n := by
  simp [randBitsList]

theorem randBitsList_limbs {ω : ℕ → Bool} {pos w b n totalBits : ℕ} (hb : 1 ≤ b) :
    Limbs b (randBitsList ω pos w b n totalBits) := by
  intro x hx
  simp only [randBitsList, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  split_ifs
  · rw [List.getD_eq_getElem _ 0 (by simp [randLimbsList])]
    simp [randLimbsList, readWord_lt]
  · have hrem : totalBits % b < b := Nat.mod_lt _ (by omega)
    exact lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_lt_pow_right (by norm_num) hrem)
  · exact Nat.two_pow_pos b

/-- Packed value of `randBitsList ω pos w b n totalBits` equals `randBitsVal ω pos w b n totalBits`. -/
theorem ofDigits_randBitsList {ω : ℕ → Bool} {pos w b n totalBits : ℕ}
    (hb : 1 ≤ b) (_htot : totalBits ≤ b * n) :
    Nat.ofDigits (2 ^ b) (randBitsList ω pos w b n totalBits) =
      randBitsVal ω pos w b n totalBits := by
  set raw := randLimbsList ω pos w b n
  set full := totalBits / b
  set rem := totalBits % b
  have hraw_len : raw.length = n := by simp [raw, randLimbsList]
  have hraw_lim : Limbs b raw := randLimbsList_limbs ω pos w b n
  have hdiv_add : b * full + rem = totalBits := Nat.div_add_mod totalBits b
  have hrem_lt : rem < b := Nat.mod_lt totalBits (by omega)
  have hval_mod : ∀ m ≤ n,
      Nat.ofDigits (2 ^ b) ((randBitsList ω pos w b n totalBits).take m) =
        if m ≤ full then Nat.ofDigits (2 ^ b) (raw.take m)
        else Nat.ofDigits (2 ^ b) raw % 2 ^ totalBits := by
    intro m
    induction m with
    | zero => intro _; simp [randBitsList]
    | succ m ih =>
      intro hm
      have hm_lt : m < n := by omega
      have hrb_len : (randBitsList ω pos w b n totalBits).length = n := randBitsList_length ..
      rw [ofDigits_take_succ (2 ^ b) (by omega), ih (by omega),
          List.getD_eq_getElem _ 0 (by omega)]
      simp only [randBitsList, List.getElem_ofFn]
      change (if m ≤ full then Nat.ofDigits (2 ^ b) (raw.take m)
              else Nat.ofDigits (2 ^ b) raw % 2 ^ totalBits) +
            (2 ^ b) ^ m * (if m < full then raw.getD m 0
              else if m = full then raw.getD m 0 % 2 ^ rem else 0) =
            if m + 1 ≤ full then Nat.ofDigits (2 ^ b) (raw.take (m + 1))
            else Nat.ofDigits (2 ^ b) raw % 2 ^ totalBits
      by_cases hmf : m < full
      · have hle1 : m + 1 ≤ full := by omega
        have hle0 : m ≤ full := by omega
        simp only [hle0, hle1, hmf, ↓reduceIte]
        rw [← ofDigits_take_succ (2 ^ b) (by omega)]
      · by_cases hmeq : m = full
        · subst hmeq
          have hle0 : full ≤ full := le_rfl
          have hnot1 : ¬ full + 1 ≤ full := by omega
          simp only [hle0, hnot1, hmf, ↓reduceIte]
          -- Express `Nat.ofDigits (2^b) raw % 2^(b*full + rem)` via `raw.take full` and `raw[full]`.
          have hsplit := (List.take_append_drop full raw).symm
          have hdrop : raw.drop full = raw.getD full 0 :: raw.drop (full + 1) := by
            rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem raw 0 (by omega)]
          have hraw_eq : Nat.ofDigits (2 ^ b) raw =
              Nat.ofDigits (2 ^ b) (raw.take full) +
                (2 ^ b) ^ full * (raw.getD full 0 + 2 ^ b * Nat.ofDigits (2 ^ b) (raw.drop (full + 1))) := by
            conv_lhs => rw [hsplit, Nat.ofDigits_append, hdrop, Nat.ofDigits_cons]
            rw [List.length_take, Nat.min_eq_left (by omega)]
          have hlo_lt : Nat.ofDigits (2 ^ b) (raw.take full) < (2 ^ b) ^ full := by
            have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ b) (l := raw.take full)
              (lt_of_lt_of_le (by omega) (two_le_pow hb))
              (fun x hx => hraw_lim x (List.mem_of_mem_take hx))
            rwa [List.length_take, Nat.min_eq_left (by omega)] at this
          rw [hraw_eq, ← hdiv_add, pow_add, pow_mul]
          have h1 : raw.getD full 0 + 2 ^ b * Nat.ofDigits (2 ^ b) (raw.drop (full + 1)) =
              raw.getD full 0 % 2 ^ rem +
                2 ^ rem * (raw.getD full 0 / 2 ^ rem + 2 ^ (b - rem) * Nat.ofDigits (2 ^ b) (raw.drop (full + 1))) := by
            have hdm := Nat.div_add_mod (raw.getD full 0) (2 ^ rem)
            have hpow : 2 ^ b = 2 ^ rem * 2 ^ (b - rem) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrem_lt)]
            rw [hpow]; linarith
          have hmod_le : raw.getD full 0 % 2 ^ rem + 1 ≤ 2 ^ rem := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hlt_all : Nat.ofDigits (2 ^ b) (raw.take full) + (2 ^ b) ^ full * (raw.getD full 0 % 2 ^ rem) <
              (2 ^ b) ^ full * 2 ^ rem := by
            calc Nat.ofDigits (2 ^ b) (raw.take full) + (2 ^ b) ^ full * (raw.getD full 0 % 2 ^ rem)
                < (2 ^ b) ^ full + (2 ^ b) ^ full * (raw.getD full 0 % 2 ^ rem) := by omega
              _ = (2 ^ b) ^ full * (raw.getD full 0 % 2 ^ rem + 1) := by ring
              _ ≤ (2 ^ b) ^ full * 2 ^ rem := Nat.mul_le_mul_left _ hmod_le
          rw [h1, mul_add, ← add_assoc, ← mul_assoc ((2 ^ b) ^ full) (2 ^ rem),
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_all]
        · have hnot0 : ¬ m ≤ full := by omega
          have hnot1 : ¬ m + 1 ≤ full := by omega
          simp only [hnot0, hnot1, hmf, hmeq, ↓reduceIte, mul_zero, add_zero]
  have hfull := hval_mod n le_rfl
  rw [List.take_of_length_le (by rw [randBitsList_length])] at hfull
  rw [hfull]
  unfold randBitsVal randLimbsVal
  split_ifs with hnf
  · rw [List.take_of_length_le (by omega)]
    have hbn : b * n ≤ totalBits := by
      have := Nat.mul_le_mul_left b hnf
      omega
    have hlt : Nat.ofDigits (2 ^ b) raw < 2 ^ totalBits := by
      calc Nat.ofDigits (2 ^ b) raw < (2 ^ b) ^ raw.length :=
            Nat.ofDigits_lt_base_pow_length (lt_of_lt_of_le (by omega) (two_le_pow hb)) hraw_lim
        _ = 2 ^ (b * n) := by rw [hraw_len, ← pow_mul]
        _ ≤ 2 ^ totalBits := Nat.pow_le_pow_right (by norm_num) hbn
    exact (Nat.mod_eq_of_lt hlt).symm
  · rfl

/-- Helper to read a contiguous list from `st.mem`. -/
def memSlice (mem : ℕ → ℕ) (addr len : ℕ) : List ℕ :=
  List.ofFn fun i : Fin len => mem (addr + i.1)

theorem memSlice_eq_of_listAt {mem : ℕ → ℕ} {addr : ℕ} {xs : List ℕ}
    (h : ListAt mem addr xs) : memSlice mem addr xs.length = xs := by
  refine List.ext_getElem (by simp [memSlice]) fun i hi1 hi2 => ?_
  simp only [memSlice, List.getElem_ofFn]
  exact h i hi2

/-- Decidable predicate certifying that a statement never executes a `ret` (calls always return
`.normal` to their caller). -/
def stmtNoRet : Stmt → Bool
  | .ret _ => false
  | .seq s1 s2 => stmtNoRet s1 && stmtNoRet s2
  | .cond _ s1 s2 => stmtNoRet s1 && stmtNoRet s2
  | .loop _ body => stmtNoRet body
  | _ => true

private theorem exec_normal_of_stmtNoRet {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ},
      stmtNoRet s = true → exec w p ω fuel s st = some (o, st', k) → o = .normal
  | 0, _, _, _, _, _, _, h => by simp [exec] at h
  | fuel + 1, s, st, o, st', k, hnr, h => by
    cases s with
    | nop => simp [exec] at h; exact h.1.symm
    | assign r e =>
      simp only [exec] at h; cases he : e.eval w st <;> simp [he] at h; exact h.1.symm
    | store a e =>
      simp only [exec] at h; cases ha : a.eval w st <;> cases he : e.eval w st <;>
        simp [ha, he] at h; exact h.1.symm
    | rand r => simp [exec] at h; exact h.1.symm
    | ret _ => simp [stmtNoRet] at hnr
    | seq s1 s2 =>
      simp only [stmtNoRet, Bool.and_eq_true] at hnr
      simp only [exec] at h
      cases h1 : exec w p ω fuel s1 st with
      | none => simp [h1] at h
      | some r1 =>
        simp only [h1] at h; rcases r1 with ⟨o1, st1, c1⟩
        have ho1 := exec_normal_of_stmtNoRet hnr.1 h1; subst ho1
        cases h2 : exec w p ω fuel s2 st1 with
        | none => simp [h2] at h
        | some r2 =>
          simp only [h2] at h; rcases r2 with ⟨o2, st2, c2⟩; simp at h
          rcases h with ⟨rfl, _, _⟩
          exact exec_normal_of_stmtNoRet hnr.2 h2
    | cond e s1 s2 =>
      simp only [stmtNoRet, Bool.and_eq_true] at hnr
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : exec w p ω fuel (if v = 0 then s2 else s1) st with
        | none => simp [hb] at h
        | some r1 =>
          simp only [hb] at h; rcases r1 with ⟨o1, st1, c1⟩; simp at h
          rcases h with ⟨rfl, _, _⟩
          split_ifs at hb
          · exact exec_normal_of_stmtNoRet hnr.2 hb
          · exact exec_normal_of_stmtNoRet hnr.1 hb
    | loop e body =>
      simp only [stmtNoRet] at hnr
      simp only [exec] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp [hv] at h; exact h.1.symm
        · simp only [hv, ↓reduceIte] at h
          cases hb : exec w p ω fuel body st with
          | none => simp [hb] at h
          | some r1 =>
            simp only [hb] at h; rcases r1 with ⟨o1, st1, c1⟩
            have ho1 := exec_normal_of_stmtNoRet hnr hb; subst ho1
            cases hl : exec w p ω fuel (.loop e body) st1 with
            | none => simp [hl] at h
            | some r2 =>
              simp only [hl] at h; rcases r2 with ⟨o2, st2, c2⟩; simp at h
              rcases h with ⟨rfl, _, _⟩
              exact exec_normal_of_stmtNoRet (s := .loop e body) hnr hl
    | call r f args =>
      simp only [exec] at h
      cases ha : evalArgs w st args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h
        cases hp : p.procs[f]? with
        | none => simp [hp] at h
        | some body =>
          simp only [hp] at h
          cases hb : exec w p ω fuel body { st with regs := fun i => vs[i]?.getD 0 } with
          | none => simp [hb] at h
          | some r1 => simp [hb] at h; exact h.1.symm

/-- If `stmtNoRet s = true`, every run of `s` ends `.normal`. -/
theorem Runs.normal_of_noRet {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    {st st' : State} {o : Outcome} {k : ℕ}
    (hnr : stmtNoRet s = true) (hrun : Runs w p ω s st o st' k) : o = .normal := by
  obtain ⟨fuel, hf⟩ := hrun
  exact exec_normal_of_stmtNoRet hnr hf

/-- Sequence inversion when the first statement has no `ret`. -/
theorem runs_seq_of_noRet {w : ℕ} {p : Program} {ω : ℕ → Bool} {s1 s2 : Stmt}
    {st st' : State} {o : Outcome} {k : ℕ}
    (hnr : stmtNoRet s1 = true) (hrun : Runs w p ω (.seq s1 s2) st o st' k) :
    ∃ st1 k1 k2, Runs w p ω s1 st .normal st1 k1 ∧ Runs w p ω s2 st1 o st' k2 ∧ k = k1 + k2 + 1 := by
  rcases runs_seq_iff.mp hrun with ⟨_, _, h1, _, _⟩ | ⟨st1, k1, k2, h1, h2, hk⟩
  · exfalso; have := Runs.normal_of_noRet hnr h1; cases this
  · exact ⟨st1, k1, k2, h1, h2, hk⟩

/-- Apply an existing `Meets w p f S` specification to an ACTUAL run `hrun` of procedure `f`,
extracting `S.post` and exact frame preservation on the exact output state `st'` via `Runs.det`. -/
theorem Meets.apply_runs {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (hM : Meets w p f S) {body : Stmt} (hproc : p.procs[f]? = some body)
    {x : α} {vs : List ℕ} {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost : ℕ}
    {h₀ : Heap} {c₀ : ℤ}
    (hregs : st.regs = argRegs vs)
    (hpre : S.pre x vs h₀ c₀) (hin : h₀.In st.mem) (hok : h₀.AddrOk w) (hw : WordsOk w st)
    (hrun : Runs w p ω body st o st' cost) :
    (∃ h' c', (S.post x vs o.value * Assn.gc) h' c' ∧ h'.In st'.mem ∧ h'.AddrOk w ∧
      (cost : ℤ) + c' ≤ c₀ ∧ (∀ a, h₀ a = none → st'.mem a = st.mem a)) ∧ WordsOk w st' := by
  let rest : Heap := fun a => if h₀ a = none then some (st.mem a) else none
  have hdisj : h₀.Disjoint rest := by
    intro a
    by_cases ha : h₀ a = none
    · exact Or.inl ha
    · exact Or.inr (by simp [rest, ha])
  have hunion : (h₀.union rest).In st.mem :=
    (Heap.in_union hdisj).mpr ⟨hin, fun a v hv => by
      dsimp only [rest] at hv; split_ifs at hv
      exact Option.some.inj hv⟩
  have ht := hM.tri hproc x vs
  obtain ⟨o₂, st₂, k₂, h', c', hrun₂, hq, hd', hin', hok', hk'⟩ :=
    ht st ω h₀ rest c₀ (Assn.pure_mul_apply.mpr ⟨hregs, hpre⟩) hdisj hunion hok hw
  obtain ⟨rfl, rfl, rfl⟩ := Runs.det hrun hrun₂
  have hrest_in : rest.In st'.mem := ((Heap.in_union hd').mp hin').2
  have hsame : ∀ a, h₀ a = none → st'.mem a = st.mem a := fun a ha =>
    hrest_in a (st.mem a) (by simp [rest, ha])
  exact ⟨⟨h', c', hq, hin'.of_union_left, hok', hk', hsame⟩, (Runs.wordsOk hrun hw).1⟩

/-- Exact-tape characterization of `randLimbs`: any run from `args = [dst, n, b]` (`1 ≤ b < w`)
writes `randLimbsList ω st.pos w b n` at `dst` and advances `pos` by `n * w`. -/
theorem randLimbs_tape {w : ℕ} {p : Program} {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost dst n b : ℕ}
    (hregs : st.regs = argRegs [dst, n, b]) (hb1 : 1 ≤ b) (hbw : b < w)
    (hrun : Runs w p ω randLimbs st o st' cost) :
    o = .returned 0 ∧ st'.pos = st.pos + n * w ∧
    memSlice st'.mem dst n = randLimbsList ω st.pos w b n ∧
    (∀ a, a < dst ∨ dst + n ≤ a → st'.mem a = st.mem a) := by
  have h2b_lt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hbw
  have h1_lt : 1 < 2 ^ w := lt_of_le_of_lt (by omega) (lt_of_le_of_lt (two_le_pow hb1) h2b_lt)
  have hshl : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
  unfold randLimbs at hrun
  obtain ⟨st1, _, _, h1, hrest1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v1, hv1, _, rfl, _⟩ := runs_assign_iff.mp h1
  have hv1_eq : v1 = 2 ^ b - 1 := by
    simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h1_lt, hshl, h2b_lt, ↓reduceIte, show 2 ^ b - 1 < 2 ^ w by omega] at hv1
    exact (Option.some.inj hv1).symm
  subst hv1_eq
  obtain ⟨st2, _, _, h2, hrest2, _⟩ := runs_seq_of_noRet rfl hrest1
  obtain ⟨v2, hv2, _, rfl, _⟩ := runs_assign_iff.mp h2
  have hv2_eq : v2 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv2; exact hv2.symm
  subst hv2_eq
  obtain ⟨st3, _, _, h3, hrest3, _⟩ := runs_seq_of_noRet rfl hrest2
  obtain ⟨v3, hv3, _, rfl, _⟩ := runs_assign_iff.mp h3
  have hv3_eq : v3 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv3; exact hv3.symm
  subst hv3_eq
  obtain ⟨st4, _, _, hl, hret, _⟩ := runs_seq_of_noRet rfl hrest3
  have hloop : ∀ (rem i : ℕ) (sa sb : State) (c : ℕ),
      rem + i = n →
      sa.regs 0 = dst → sa.regs 1 = n → sa.regs 3 = 2 ^ b - 1 → sa.regs 4 = i →
      Runs w p ω (.loop (.bin .lt (.reg 4) (.reg 1))
        (.seq (.rand 5) (.seq (.store (.bin .add (.reg 0) (.reg 4)) (.bin .and (.reg 5) (.reg 3)))
          (.seq (.assign 5 (.const 0)) (.assign 4 (.bin .add (.reg 4) (.const 1)))))))
        sa .normal sb c →
      sb.pos = sa.pos + rem * w ∧
      (∀ j, i ≤ j → j < n → sb.mem (dst + j) = readWord ω (sa.pos + (j - i) * w) b) ∧
      (∀ a, a < dst + i ∨ dst + n ≤ a → sb.mem a = sa.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i sa sb c hri r0 r1 r3 r4 hlr
      rcases runs_loop_iff.mp hlr with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, _, _, _, hev, hv, _, _, _⟩
      · exact ⟨by simp, fun j hj1 hj2 => by omega, fun _ _ => rfl⟩
      · cases hno
      · exfalso
        simp only [Expr.eval, BinOp.eval, r4, r1] at hev
        split_ifs at hev <;> simp_all
    | succ rem ih =>
      intro i sa sb c hri r0 r1 r3 r4 hlr
      rcases runs_loop_iff.mp hlr with ⟨hev, _, _, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, s1, _, _, _, _, hbody, htail, _⟩
      · exfalso
        simp only [Expr.eval, BinOp.eval, r4, r1] at hev
        have hlt : i < n := by omega
        simp [hlt, h1_lt] at hev
      · cases hno
      · obtain ⟨sa1, _, _, ha, hb1', _⟩ := runs_seq_of_noRet rfl hbody
        obtain ⟨_, rfl, _⟩ := runs_rand_iff.mp ha
        obtain ⟨sa2, _, _, hb, hb2, _⟩ := runs_seq_of_noRet rfl hb1'
        obtain ⟨xa, va, hxa, hva, _, rfl, _⟩ := runs_store_iff.mp hb
        have hxa_eq : xa = dst + i := by
          simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
            Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), r0, r4] at hxa
          by_cases hlt : dst + i < 2 ^ w
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hxa; exact hxa.symm
          · simp [hlt] at hxa
        have hva_eq : va = readWord ω sa.pos b := by
          simp only [Expr.eval, BinOp.eval, Function.update_self,
            Function.update_of_ne (by decide : (3 : ℕ) ≠ 5), r3] at hva
          have hval_lt : (readWord ω sa.pos w &&& (2 ^ b - 1)) < 2 ^ w := by
            rw [Nat.and_two_pow_sub_one_eq_mod]
            exact lt_trans (Nat.mod_lt _ (Nat.two_pow_pos b)) h2b_lt
          simp only [hval_lt, ↓reduceIte, Option.some.injEq] at hva
          rw [← hva, Nat.and_two_pow_sub_one_eq_mod, readWord_mod ω sa.pos (le_of_lt hbw)]
        subst hxa_eq; subst hva_eq
        obtain ⟨sa3, _, _, hc, hd, _⟩ := runs_seq_of_noRet rfl hb2
        obtain ⟨vc, _, _, rfl, _⟩ := runs_assign_iff.mp hc
        obtain ⟨vd, hvd, _, rfl, _⟩ := runs_assign_iff.mp hd
        have hvd_eq : vd = i + 1 := by
          simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), r4, h1_lt, ↓reduceIte] at hvd
          by_cases hlt : i + 1 < 2 ^ w
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hvd; exact hvd.symm
          · simp [hlt] at hvd
        subst hvd_eq
        have hih := ih (i + 1) _ sb _ (by omega)
          (by simp [r0]) (by simp [r1]) (by simp [r3]) (by simp) htail
        refine ⟨by rw [hih.1]; ring, fun j hj1 hj2 => ?_, fun a ha => ?_⟩
        · by_cases hji : j = i
          · subst hji; rw [hih.2.2 (dst + j) (Or.inl (by omega))]; simp
          · have hgt := hih.2.1 j (by omega) hj2
            simpa [show sa.pos + w + (j - (i + 1)) * w = sa.pos + (j - i) * w by
              have : j - i = (j - (i + 1)) + 1 := by omega
              rw [this, Nat.add_mul, one_mul]; ring] using hgt
        · rw [hih.2.2 a (by omega)]
          exact Function.update_of_ne (by omega) _ _
  have hl_res := hloop n 0 _ st4 _ (by omega)
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp) (by simp) hl
  obtain ⟨vr, hvr, ho, rfl, _⟩ := runs_ret_iff.mp hret
  have hvr_eq : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
  subst hvr_eq
  refine ⟨ho, hl_res.1, ?_, fun a ha => hl_res.2.2 a (by simpa using ha)⟩
  refine List.ext_getElem (by simp [memSlice, randLimbsList]) fun j hj1 hj2 => ?_
  simp only [memSlice, randLimbsList, List.getElem_ofFn]
  have := hl_res.2.1 j (Nat.zero_le j) (by simp [memSlice] at hj1; exact hj1)
  simpa using this

/-- Exact-tape characterization of `randBits`: writes `randBitsList ω st.pos w b n totalBits` at
`dst`, preserves memory outside `[dst, dst + n)`, and advances `pos` by `n * w`. -/
theorem randBits_tape {w : ℕ} {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost dst n b totalBits : ℕ}
    (hregs : st.regs = argRegs [dst, n, b, totalBits])
    (hb1 : 1 ≤ b) (hbw : b < w) (_htot : totalBits ≤ b * n)
    (hrun : Runs w dictProgram ω (randBits (dictIdx "randLimbs")) st o st' cost) :
    o = .returned 0 ∧ st'.pos = st.pos + n * w ∧
    memSlice st'.mem dst n = randBitsList ω st.pos w b n totalBits ∧
    (∀ a, a < dst ∨ dst + n ≤ a → st'.mem a = st.mem a) := by
  have pRand : dictRandMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hrl_proc : dictProgram.procs[dictIdx "randLimbs"]? = some randLimbs :=
    pRand.get (n := "randLimbs") (b := fun _ => randLimbs) (by simp [dictRandMod])
  have h2b_lt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hbw
  have h1_lt : 1 < 2 ^ w := lt_of_le_of_lt (by omega) (lt_of_le_of_lt (two_le_pow hb1) h2b_lt)
  unfold randBits at hrun
  -- 1. `u := rl(dst, n, b)`
  obtain ⟨st1, _, _, hc, hrest1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vs, body, o1, sb1, k1, hargs, hproc, hbody, _, rfl, _⟩ := runs_call_iff.mp hc
  rw [hrl_proc, Option.some.injEq] at hproc; subst hproc
  have hvs : vs = [dst, n, b] := by
    simp only [evalArgs, Expr.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ] at hargs
    exact (Option.some.inj hargs).symm
  subst hvs
  have hrl := randLimbs_tape (st := { st with regs := argRegs [dst, n, b] }) rfl hb1 hbw hbody
  -- 2. `full := totalBits / b; rem := totalBits % b`
  obtain ⟨st2, _, _, ha1, hrest2, _⟩ := runs_seq_of_noRet rfl hrest1
  obtain ⟨vf, hvf, _, rfl, _⟩ := runs_assign_iff.mp ha1
  have hvf_eq : vf = totalBits / b := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 4), hregs, argRegs,
      List.getD_cons_zero, List.getD_cons_succ] at hvf
    split_ifs at hvf <;> simp_all
  subst hvf_eq
  obtain ⟨st3, _, _, ha2, hrest3, _⟩ := runs_seq_of_noRet rfl hrest2
  obtain ⟨vr, hvr, _, rfl, _⟩ := runs_assign_iff.mp ha2
  have hvr_eq : vr = totalBits % b := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 4), hregs, argRegs,
      List.getD_cons_zero, List.getD_cons_succ] at hvr
    split_ifs at hvr <;> simp_all
  subst hvr_eq
  -- 3. `if full < n { ... }; ret 0`
  obtain ⟨st4, _, _, hif, hret, _⟩ := runs_seq_of_noRet rfl hrest3
  have hif_pos : st4.pos = sb1.pos := by
    simpa using Runs.pos_eq_of_noRandIn (ok := fun _ => false) (fun _ _ h => by cases h) rfl hif
  obtain ⟨vr0, hvr0, ho0, rfl, _⟩ := runs_ret_iff.mp hret
  have hvr0_eq : vr0 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr0; exact hvr0.symm
  subst hvr0_eq
  obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hif
  have hvc_eq : vc = if totalBits / b < n then 1 else 0 := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
      Function.update_self, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ] at hvc
    split_ifs at hvc <;> simp_all
  subst hvc_eq
  have hrl_get : ∀ i < n, sb1.mem (dst + i) = (randLimbsList ω st.pos w b n).getD i 0 := by
    intro i hi
    have h1 := congrArg (fun l => l.getD i 0) hrl.2.2.1
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
    simpa [memSlice] using h1
  by_cases hfn : totalBits / b < n
  · simp only [hfn, ↓reduceIte] at hbr
    obtain ⟨sm1, _, _, hst_m, hbr2, _⟩ := runs_seq_of_noRet rfl hbr
    obtain ⟨xa, va, hxa, hva, _, rfl, _⟩ := runs_store_iff.mp hst_m
    have hxa_eq : xa = dst + totalBits / b := by
      simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 6),
        Function.update_self, hregs, argRegs, List.getD_cons_zero] at hxa
      split_ifs at hxa <;> simp_all
    have hrem_lt : totalBits % b < b := Nat.mod_lt totalBits (by omega)
    have hshl_rem : 1 <<< (totalBits % b) = 2 ^ (totalBits % b) := by simp [Nat.shiftLeft_eq]
    have h2rem_lt : 2 ^ (totalBits % b) < 2 ^ w :=
      lt_trans (Nat.pow_lt_pow_right (by norm_num) hrem_lt) h2b_lt
    have hva_eq : va = sb1.mem (dst + totalBits / b) % 2 ^ (totalBits % b) := by
      have hmod_lt : sb1.mem (dst + totalBits / b) % 2 ^ (totalBits % b) < 2 ^ w :=
        lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) h2rem_lt
      simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 6),
        Function.update_self, hregs, argRegs, List.getD_cons_zero,
        h1_lt, hshl_rem, h2rem_lt, ↓reduceIte] at hva
      by_cases haddr : dst + totalBits / b < 2 ^ w
      · simp only [haddr, ↓reduceIte, Option.map_some, hmod_lt, Option.some.injEq] at hva
        exact hva.symm
      · simp [haddr] at hva
    subst hxa_eq; subst hva_eq
    obtain ⟨sm2, _, _, hj0, hloop, _⟩ := runs_seq_of_noRet rfl hbr2
    obtain ⟨vj, hvj, _, rfl, _⟩ := runs_assign_iff.mp hj0
    have hvj_eq : vj = totalBits / b + 1 := by
      simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6),
        Function.update_self, h1_lt, ↓reduceIte] at hvj
      split_ifs at hvj <;> simp_all
    subst hvj_eq
    have hzloop : ∀ (rem j : ℕ) (sa sb : State) (c : ℕ),
        rem + j = n → sa.regs 0 = dst → sa.regs 1 = n → sa.regs 7 = j →
        Runs w dictProgram ω (.loop (.bin .lt (.reg 7) (.reg 1))
          (.seq (.store (.bin .add (.reg 0) (.reg 7)) (.const 0)) (.assign 7 (.bin .add (.reg 7) (.const 1)))))
          sa .normal sb c →
        (∀ i, j ≤ i → i < n → sb.mem (dst + i) = 0) ∧
        (∀ a, a < dst + j ∨ dst + n ≤ a → sb.mem a = sa.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro j sa sb c hrj r0 r1 r7 hlr
        rcases runs_loop_iff.mp hlr with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, _, _, _, hev, hv, _, _, _⟩
        · exact ⟨fun i hi1 hi2 => by omega, fun _ _ => rfl⟩
        · cases hno
        · exfalso
          simp only [Expr.eval, BinOp.eval, r7, r1] at hev
          split_ifs at hev <;> simp_all
      | succ rem ih =>
        intro j sa sb c hrj r0 r1 r7 hlr
        rcases runs_loop_iff.mp hlr with ⟨hev, _, _, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, s1, _, _, _, _, hb, ht, _⟩
        · exfalso
          simp only [Expr.eval, BinOp.eval, r7, r1] at hev
          have hlt : j < n := by omega
          simp [hlt, h1_lt] at hev
        · cases hno
        · obtain ⟨sb1', _, _, hst', ha', _⟩ := runs_seq_of_noRet rfl hb
          obtain ⟨xb, vb, hxb, hvb, _, rfl, _⟩ := runs_store_iff.mp hst'
          have hxb_eq : xb = dst + j := by
            simp only [Expr.eval, BinOp.eval, r0, r7] at hxb
            by_cases hlt : dst + j < 2 ^ w
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hxb; exact hxb.symm
            · simp [hlt] at hxb
          have hvb_eq : vb = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvb; exact hvb.symm
          subst hxb_eq; subst hvb_eq
          obtain ⟨vn, hvn, _, rfl, _⟩ := runs_assign_iff.mp ha'
          have hvn_eq : vn = j + 1 := by
            simp only [Expr.eval, BinOp.eval, r7, h1_lt, ↓reduceIte] at hvn
            by_cases hlt : j + 1 < 2 ^ w
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hvn; exact hvn.symm
            · simp [hlt] at hvn
          subst hvn_eq
          have hih := ih (j + 1) _ sb _ (by omega)
            (by simp [r0]) (by simp [r1]) (by simp) ht
          refine ⟨fun i hi1 hi2 => ?_, fun a ha => ?_⟩
          · by_cases hij : i = j
            · subst hij; rw [hih.2 (dst + i) (Or.inl (by omega))]; simp
            · exact hih.1 i (by omega) hi2
          · rw [hih.2 a (by omega)]; exact Function.update_of_ne (by omega) _ _
    have hzl := hzloop (n - (totalBits / b + 1)) (totalBits / b + 1) _ st' _ (by omega)
      (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp) hloop
    refine ⟨ho0, hif_pos.trans hrl.2.1, ?_, fun a ha => ?_⟩
    · refine List.ext_getElem (by simp [memSlice, randBitsList]) fun i hi1 hi2 => ?_
      have hi : i < n := by simp [memSlice] at hi1; exact hi1
      simp only [memSlice, randBitsList, List.getElem_ofFn]
      by_cases h1 : i < totalBits / b
      · simp only [h1, ↓reduceIte]
        rw [hzl.2 (dst + i) (Or.inl (by omega))]
        dsimp only
        rw [Function.update_of_ne (by omega), hrl_get i hi]
      · by_cases h2 : i = totalBits / b
        · subst h2
          simp only [h1, ↓reduceIte]
          rw [hzl.2 (dst + totalBits / b) (Or.inl (by omega))]
          dsimp only
          rw [Function.update_self, hrl_get (totalBits / b) hi]
        · simp only [h1, h2, ↓reduceIte]
          exact hzl.1 i (by omega) hi
    · rcases ha with hlt | hge
      · have hlt1 : a < dst + (totalBits / b + 1) := Nat.lt_add_right (totalBits / b + 1) hlt
        have hne1 : a ≠ dst + totalBits / b := ne_of_lt (Nat.lt_add_right (totalBits / b) hlt)
        rw [hzl.2 a (Or.inl hlt1)]
        dsimp only
        rw [Function.update_of_ne hne1]
        exact hrl.2.2.2 a (Or.inl hlt)
      · have hne2 : a ≠ dst + totalBits / b := by
          have : dst + totalBits / b < dst + n := Nat.add_lt_add_left hfn dst
          exact ne_of_gt (lt_of_lt_of_le this hge)
        rw [hzl.2 a (Or.inr hge)]
        dsimp only
        rw [Function.update_of_ne hne2]
        exact hrl.2.2.2 a (Or.inr hge)
  · simp only [hfn, ↓reduceIte] at hbr
    obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr
    refine ⟨ho0, hif_pos.trans hrl.2.1, ?_, hrl.2.2.2⟩
    refine List.ext_getElem (by simp [memSlice, randBitsList]) fun i hi1 hi2 => ?_
    have hi : i < n := by simp [memSlice] at hi1; exact hi1
    simp only [memSlice, randBitsList, List.getElem_ofFn, show i < totalBits / b by omega, ↓reduceIte]
    exact hrl_get i hi

/-- Pure tape function for `dictDrawA1A2`: exact `(a1s', a2s', pos')` written from `(ω, pos)`. -/
def drawA1A2Pure (ω : ℕ → Bool) (pos w bWord bk q : ℕ) (a1s0 a2s0 : List ℕ) :
    List ℕ × List ℕ × ℕ :=
  if 3 * bWord < q then
    (randBitsList ω pos w bk 48 (48 * bk),
     randBitsList ω (pos + 48 * w) w bk 48 (48 * bk),
     pos + 96 * w)
  else
    (randBitsList ω pos w bWord 6 (6 * bWord) ++ a1s0.drop 6,
     randBitsList ω (pos + 6 * w) w bWord 6 (6 * bWord) ++ a2s0.drop 6,
     pos + 12 * w)

/-- Pure tape function for `testPrimeCand`: returns `true` iff all `mrRounds` witnesses
`a_r = randBitsVal ω (pos + r * M * w) w b M (logp + 1)` satisfy `a_r = 0 ∨ P ≤ a_r ∨ mrPass P a_r`. -/
noncomputable def testPrimeCandPure (ω : ℕ → Bool) (pos w b logp M P mrRounds : ℕ) : Bool :=
  (List.range mrRounds).all fun r =>
    let a := randBitsVal ω (pos + r * M * w) w b M (logp + 1)
    decide (a = 0 ∨ P ≤ a ∨ mrPass P a)

/-- Pure tape function for `findPrime`: runs `cands` iterations starting at `pos`, returning
`(foundLog, P_val, pos')` where `foundLog = 0` on failure and `foundLog ∈ {q, q+1, q+2}` with
`P_val ∈ [2^foundLog, 2^(foundLog+1))` odd on success. -/
noncomputable def findPrimePure (ω : ℕ → Bool) (pos w b q cands mrRounds : ℕ) : ℕ × ℕ × ℕ :=
  match cands with
  | 0 => (0, 0, pos)
  | c + 1 =>
    let raw := randBitsVal ω pos w b 24 (q + 3)
    let cand := raw ||| 1
    let pos1 := pos + 24 * w
    if 2 ^ q ≤ cand then
      let logp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
      let M := logp / b + 1
      let ok := testPrimeCandPure ω pos1 w b logp M cand mrRounds
      let pos2 := pos1 + mrRounds * M * w
      if ok then (logp, cand, pos2)
      else findPrimePure ω pos2 w b q c mrRounds
    else
      findPrimePure ω pos1 w b q c mrRounds

/-- Pure tape function for `samplePolyCoeff`: returns `(ok, val, pos + trials * M * w)`. -/
def samplePolyCoeffPure (ω : ℕ → Bool) (pos w b logp M P : ℕ) : ℕ → Bool × ℕ × ℕ
  | 0 => (false, 0, pos)
  | t + 1 =>
    let v := randBitsVal ω pos w b M (logp + 1)
    let rest := samplePolyCoeffPure ω (pos + M * w) w b logp M P t
    if v < P then (true, v, pos + (t + 1) * M * w)
    else rest

/-- Pure tape function for `samplePolyCoeffs`: samples `d` coefficients sequentially, returning
`(allOk, vals, pos + d * trials * M * w)`. -/
def samplePolyCoeffsPure (ω : ℕ → Bool) (pos w b logp M P trials : ℕ) :
    ℕ → Bool × List ℕ × ℕ
  | 0 => (true, [], pos)
  | d + 1 =>
    let (ok1, v1, pos1) := samplePolyCoeffPure ω pos w b logp M P trials
    let (okRest, vsRest, pos2) := samplePolyCoeffsPure ω pos1 w b logp M P trials d
    (ok1 && okRest, v1 :: vsRest, pos2)

/-- Pure tape function for `pickSecParams`: returns `(g1, g2, pos + 4 * M * w)`. -/
def pickSecParamsPure (ω : ℕ → Bool) (pos w bk q M P : ℕ) : ℕ × ℕ × ℕ :=
  let r1 := randBitsVal ω pos w bk (2 * M) (q + 6)
  let r2 := randBitsVal ω (pos + 2 * M * w) w bk (2 * M) (q + 6)
  (r1 % P, r2 % P, pos + 4 * M * w)

/-- Pure tape function for `dictCreateBig`: returns
`(ok, a1s, a2s, logp, P, hVals, hqVals, pos')`. -/
noncomputable def createBigPure (ω : ℕ → Bool) (pos w k bWord : ℕ) :
    Bool × List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ :=
  let da :=
    drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
  let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
  if fp.1 = 0 then (false, da.1, da.2.1, 0, 0, [], [], fp.2.2)
  else
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictD
    if !hR.1 then (false, da.1, da.2.1, fp.1, fp.2.1, hR.2.1, [], hR.2.2)
    else
      let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictDQ
      (hqR.1, da.1, da.2.1, fp.1, fp.2.1, hR.2.1, hqR.2.1, hqR.2.2)

/-! ### 5. Heap-slice bridge, `DictDetSpecs`, and exact-tape proofs -/

/-- Construct the exact heap owning `[a, a + xs.length)` with contents `xs`. -/
def heapOfList (a : ℕ) (xs : List ℕ) : Heap :=
  fun x => if a ≤ x ∧ x < a + xs.length then some (xs.getD (x - a) 0) else none

theorem heapOfList_nil (a : ℕ) : heapOfList a [] = Heap.empty := by
  funext x; simp [heapOfList, Heap.empty]

theorem heapOfList_cons (a x : ℕ) (xs : List ℕ) :
    heapOfList a (x :: xs) = (Heap.single a x).union (heapOfList (a + 1) xs) := by
  funext y
  by_cases hy : y = a
  · subst hy
    simp [heapOfList, Heap.single, Heap.union]
  · simp only [heapOfList, Heap.single, Heap.union, List.length_cons, hy, ↓reduceIte]
    by_cases hrange : a + 1 ≤ y ∧ y < a + 1 + xs.length
    · have hr1 : a ≤ y ∧ y < a + (xs.length + 1) := ⟨by omega, by omega⟩
      simp only [hr1, hrange, and_self, ↓reduceIte, Option.or]
      have hsub : y - a = (y - (a + 1)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
    · have hr1 : ¬ (a ≤ y ∧ y < a + (xs.length + 1)) := by omega
      simp only [hr1, hrange, ↓reduceIte, Option.or]

theorem heapOfList_disjoint_single (a x : ℕ) (xs : List ℕ) :
    (Heap.single a x).Disjoint (heapOfList (a + 1) xs) := by
  rw [Heap.disjoint_single_left]
  simp [heapOfList]

theorem assn_list_heapOfList (a : ℕ) (xs : List ℕ) :
    Assn.list a xs (heapOfList a xs) 0 := by
  induction xs generalizing a with
  | nil => rw [heapOfList_nil]; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [Assn.list_cons, heapOfList_cons]
    exact ⟨Heap.single a x, heapOfList (a + 1) xs, 0, 0,
      heapOfList_disjoint_single a x xs, rfl, (add_zero 0).symm, ⟨rfl, rfl⟩, ih (a + 1)⟩

theorem heapOfList_in_of_memSlice {mem : ℕ → ℕ} {a : ℕ} {xs : List ℕ}
    (h : memSlice mem a xs.length = xs) : (heapOfList a xs).In mem := by
  intro x v hx
  simp only [heapOfList] at hx
  split_ifs at hx with hr
  have h1 := congrArg (fun l => l.getD (x - a) 0) h
  rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
  simp only [memSlice, List.getElem_ofFn] at h1
  have hadd : a + (x - a) = x := by omega
  rw [hadd] at h1
  rw [← Option.some.inj hx, ← h1]

theorem heapOfList_in_self (mem : ℕ → ℕ) (a len : ℕ) :
    (heapOfList a (memSlice mem a len)).In mem :=
  heapOfList_in_of_memSlice (by simp [memSlice])

theorem heapOfList_addrOk {w a : ℕ} {xs : List ℕ} (h : a + xs.length ≤ 2 ^ w) :
    (heapOfList a xs).AddrOk w := by
  intro x v hx
  simp only [heapOfList] at hx
  split_ifs at hx with hr
  omega

theorem heapOfList_disjoint {a₁ a₂ : ℕ} {xs₁ xs₂ : List ℕ}
    (h : a₁ + xs₁.length ≤ a₂ ∨ a₂ + xs₂.length ≤ a₁) :
    (heapOfList a₁ xs₁).Disjoint (heapOfList a₂ xs₂) := by
  intro x
  by_cases h1 : a₁ ≤ x ∧ x < a₁ + xs₁.length
  · right; simp only [heapOfList, show ¬ (a₂ ≤ x ∧ x < a₂ + xs₂.length) by omega, ↓reduceIte]
  · left; simp only [heapOfList, h1, ↓reduceIte]

theorem heapOfList_apply_none {a x : ℕ} {xs : List ℕ} (h : x < a ∨ a + xs.length ≤ x) :
    heapOfList a xs x = none := by
  simp only [heapOfList, show ¬ (a ≤ x ∧ x < a + xs.length) by omega, ↓reduceIte]

theorem mem_eq_of_memSlice_eq {m1 m2 : ℕ → ℕ} {a n x : ℕ}
    (h : memSlice m1 a n = memSlice m2 a n) (h1 : a ≤ x) (h2 : x < a + n) : m1 x = m2 x := by
  have hg := congrArg (fun l => l.getD (x - a) 0) h
  rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
      List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at hg
  simp only [memSlice, List.getElem_ofFn, show a + (x - a) = x by omega] at hg
  exact hg

theorem memSlice_of_assn_list_in {a : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hP : Assn.list a xs h c) (hin : h.In mem) : memSlice mem a xs.length = xs := by
  refine List.ext_getElem (by simp [memSlice]) fun i hi1 hi2 => ?_
  simp only [memSlice, List.getElem_ofFn]
  have hle := Assn.list_le_pointsTo (a := a) (l := xs) hi2 h c hP
  obtain ⟨h₁, h₂, _, _, _, rfl, _, ⟨rfl, _⟩, _⟩ := hle
  exact hin (a + i) xs[i] (Heap.union_apply_of_some (by simp [Heap.single]))

theorem memSlice_of_assn_list_mul {a : ℕ} {xs : List ℕ} {R : Assn} {h : Heap} {c : ℤ}
    {mem : ℕ → ℕ} (hP : (Assn.list a xs * R) h c) (hin : h.In mem) :
    memSlice mem a xs.length = xs := by
  obtain ⟨h₁, h₂, _, _, _, rfl, _, h1, _⟩ := hP
  exact memSlice_of_assn_list_in h1 hin.of_union_left

theorem memSlice_length (mem : ℕ → ℕ) (a n : ℕ) : (memSlice mem a n).length = n := by
  simp [memSlice]

theorem memSlice_congr {mem₁ mem₂ : ℕ → ℕ} {a n : ℕ}
    (h : ∀ x, a ≤ x → x < a + n → mem₁ x = mem₂ x) :
    memSlice mem₁ a n = memSlice mem₂ a n := by
  refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
  simp only [memSlice, List.getElem_ofFn]
  exact h (a + i) (by omega) (by simp [memSlice] at hi1; omega)

theorem memSlice_append (mem : ℕ → ℕ) (a m n : ℕ) :
    memSlice mem a (m + n) = memSlice mem a m ++ memSlice mem (a + m) n := by
  refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
  have hi : i < m + n := by simp [memSlice] at hi1; exact hi1
  simp only [memSlice, List.getElem_ofFn]
  by_cases him : i < m
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 1; omega

/-- Bundle of deterministic callee specifications on `dictProgram` needed for exact-tape proofs. -/
structure DictDetSpecs (w : ℕ) where
  K_copy : ℕ
  hCopy : Meets w dictProgram (dictIdx "copy")
    ((copySpec w).withCost fun x _ => K_copy * (x.1.length + 1))
  K_cmp : ℕ
  hCmp : Meets w dictProgram (dictIdx "limbsCmp")
    (limbsCmpSpec.withCost fun x _ => K_cmp * (x.2.1.length + 1))
  K_mu : ℕ
  hMu : Meets w dictProgram (dictIdx "computeBarrettMu")
    ((computeBarrettMuSpec w).withCost fun x _ =>
      K_mu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1))
  K_dec : ℕ
  hDecomp : Meets w dictProgram (dictIdx "limbsDecompMR")
    ((limbsDecompMRSpec w).withCost fun x _ =>
      K_dec * (x.1 * x.2.1.length + x.2.1.length + 1))
  K_mrw : ℕ
  hMRTest : Meets w dictProgram (dictIdx "mrWitnessTest")
    ((mrWitnessTestSpec w).withCost fun x _ =>
      K_mrw * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)))
  K_bar : ℕ
  hBRed : Meets w dictProgram (dictIdx "barrettReduce")
    ((barrettReduceSpec w).withCost fun x _ => K_bar * (x.2.2.1.length ^ 2 + 1))
  K_init : ℕ
  hInit : Meets w dictProgram (dictIdx "initMathParams")
    ((initMathParamsSpec w).withCost fun x _ => K_init * (x.1 + 1))
  K_ekb : ℕ
  hEKB : Meets w dictProgram (dictIdx "evalKeyBuckets")
    ((evalKeyBucketsSpec w).withCost fun _ _ => K_ekb)
  K_qins : ℕ
  hQIns : Meets w dictProgram (dictIdx "qTabInsert")
    ((qTabInsertSpec w).withCost fun _ _ => K_qins)
  K_bg : ℕ
  hBgStep : Meets w dictProgram (dictIdx "bgStep")
    ((bgStepSpec w).withCost fun _ _ => K_bg)
  prog : DictProgramSpecs w

/-- Construct `DictDetSpecs w` for any word size `w` with `2 < 2 ^ w`. -/
theorem dictDetSpecs {w : ℕ} (hw : 2 < 2 ^ w) : Nonempty (DictDetSpecs w) := by
  have pArr : arrayMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pLim : limbsMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pBits : limbsBitsMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pMul : limbsMulMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pDiv : dictLimbsDivMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pRand : dictRandMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pUtil : dictUtilMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pArith : dictArithMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pHash : dictHashMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pPrime : dictPrimeMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pMR : dictMRMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pTab : dictTableMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pReh : dictRehashMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pBg1 : dictBg1Mod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pBg2 : dictBg2Mod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pBgS : dictBgStepMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hCopy := copy_meetsO (w := w) (pArr.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod]))
  have hFill := fill_meetsO (w := w) (pArr.get (n := "fill") (b := fun _ => fill) (by simp [arrayMod]))
  obtain ⟨hAdd, hSub, _, hCmp⟩ := limbsMod_meets hw pLim
  obtain ⟨hIsZ, hEq, _, _, _, _, _, hShr, _, _⟩ := limbsBitsMod_meets (w := w) (by omega) pBits
  have hMul := limbsMulMod_meets (w := w) pMul
  have hShl1 := limbsShl1_meetsO (w := w)
    (pDiv.get (n := "limbsShl1") (b := fun _ => limbsShl1) (by simp [dictLimbsDivMod]))
  have hDiv := limbsDivMod_meetsO (w := w)
    (pDiv.get (n := "limbsDivMod") (b := fun idx => limbsDivMod (idx "limbsIsZero")
      (idx "limbsShl1") (idx "limbsSub") (idx "copy")) (by simp [dictLimbsDivMod]))
    hIsZ hShl1 hSub hCopy
  have hRL := dictRandMod_meets (w := w) pRand
  have hRB := randBits_meetsO
    (pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])) hRL
  have hIs1 := limbsIsOne_meetsO (w := w)
    (pUtil.get (n := "limbsIsOne") (b := fun _ => limbsIsOne) (by simp [dictUtilMod]))
  have hModW := limbsModWord_meetsO (w := w)
    (pUtil.get (n := "limbsModWord") (b := fun _ => limbsModWord) (by simp [dictUtilMod]))
  have hReb := rebaseLimbs_meetsO (w := w)
    (pUtil.get (n := "rebaseLimbs") (b := fun _ => rebaseLimbs) (by simp [dictUtilMod]))
  have hMu := computeBarrettMu_meetsO
    (pUtil.get (n := "computeBarrettMu") (b := fun idx => computeBarrettMu (idx "fill")
      (idx "copy") (idx "limbsDivMod")) (by simp [dictUtilMod])) hFill hCopy hDiv
  have hW2L := wordToLimbs_meetsO (w := w)
    (pArith.get (n := "wordToLimbs") (b := fun _ => wordToLimbs) (by simp [dictArithMod]))
  have hCSub := limbsCondSub_meetsO
    (pArith.get (n := "limbsCondSub") (b := fun idx => limbsCondSub (idx "limbsCmp")
      (idx "limbsSub") (idx "copy")) (by simp [dictArithMod])) hCmp hSub hCopy
  have hBRem0 := barrettRem0_meetsO
    (pArith.get (n := "barrettRem0") (b := fun idx => barrettRem0 (idx "fill")
      (idx "limbsMul") (idx "limbsSub")) (by simp [dictArithMod])) hFill hMul hSub
  have hBRed := barrettReduce_meetsO
    (pArith.get (n := "barrettReduce") (b := fun idx => barrettReduce (idx "barrettRem0")
      (idx "fill") (idx "copy") (idx "limbsCondSub")) (by simp [dictArithMod]))
    hBRem0 hFill hCopy hCSub
  have hMulMod := mulModBarrett_meetsO
    (pHash.get (n := "mulModBarrett") (b := fun idx => mulModBarrett (idx "fill")
      (idx "limbsMul") (idx "barrettReduce")) (by simp [dictHashMod])) hFill hMul hBRed
  have hHorn := hornerStepClean_meetsO
    (pHash.get (n := "hornerStepClean") (b := fun idx => hornerStepClean (idx "fill")
      (idx "copy") (idx "limbsMul") (idx "limbsAdd") (idx "barrettReduce")) (by simp [dictHashMod]))
    hFill hCopy hMul hAdd hBRed
  have hEMSP := evalMulShiftPair_meetsO
    (pHash.get (n := "evalMulShiftPair") (b := fun idx => evalMulShiftPair (idx "fill")
      (idx "limbsMul") (idx "limbsAdd") (idx "limbsShr")) (by simp [dictHashMod]))
    hFill hMul hAdd hShr
  have hPoly := polyEvalMod_meetsO
    (pPrime.get (n := "polyEvalMod") (b := fun idx => polyEvalMod (idx "fill")
      (idx "hornerStepClean")) (by simp [dictPrimeMod])) hFill hHorn
  have hModPow := modPowBarrett_meetsO
    (pPrime.get (n := "modPowBarrett") (b := fun idx => modPowBarrett (idx "fill")
      (idx "copy") (idx "mulModBarrett")) (by simp [dictPrimeMod])) hFill hCopy hMulMod
  have hDecomp := limbsDecompMR_meetsO
    (pMR.get (n := "limbsDecompMR") (b := fun idx => limbsDecompMR (idx "copy")
      (idx "limbsShr")) (by simp [dictMRMod])) hCopy hShr
  have hMRCore := mrWitnessCore_meetsO
    (pMR.get (n := "mrWitnessCore") (b := fun idx => mrWitnessCore (idx "copy") (idx "limbsEq")
      (idx "limbsIsOne") (idx "modPowBarrett") (idx "mulModBarrett")) (by simp [dictMRMod]))
    hCopy hEq hIs1 hModPow hMulMod
  have hMRTest := mrWitnessTest_meetsO
    (pMR.get (n := "mrWitnessTest") (b := fun idx => mrWitnessTest (idx "limbsIsZero")
      (idx "limbsCmp") (idx "mrWitnessCore")) (by simp [dictMRMod]))
    hIsZ hCmp hMRCore
  have hQIns := qTabInsert_meetsO (w := w)
    (pTab.get (n := "qTabInsert") (b := fun _ => qTabInsert) (by simp [dictTableMod]))
  have hQDel := qTabDelete_meetsO (w := w)
    (pTab.get (n := "qTabDelete") (b := fun _ => qTabDelete) (by simp [dictTableMod]))
  have hEKZ := evalKeyZ_meetsO
    (pReh.get (n := "evalKeyZ") (b := fun idx => evalKeyZ (idx "wordToLimbs")
      (idx "evalMulShiftPair") (idx "rebaseLimbs") (idx "copy")) (by simp [dictRehashMod]))
    hW2L hEMSP hReb hCopy
  have hLModS := limbsModS_meetsO (w := w)
    (pReh.get (n := "limbsModS") (b := fun _ => limbsModS) (by simp [dictRehashMod]))
  have hEPB := evalPolyBucket_meetsO
    (pReh.get (n := "evalPolyBucket") (b := fun idx => evalPolyBucket (idx "polyEvalMod")
      (idx "limbsModS")) (by simp [dictRehashMod])) hPoly hLModS
  have hESec := evalSecSlot_meetsO
    (pReh.get (n := "evalSecSlot") (b := fun idx => evalSecSlot (idx "copy")
      (idx "hornerStepClean") (idx "limbsModWord")) (by simp [dictRehashMod]))
    hCopy hHorn hModW
  have hPick := pickSecParams_meetsO
    (pReh.get (n := "pickSecParams") (b := fun idx => pickSecParams (idx "randBits")
      (idx "barrettReduce")) (by simp [dictRehashMod])) hRB hBRed
  have hInit := initMathParams_meetsO (w := w)
    (pBg1.get (n := "initMathParams") (b := fun _ => initMathParams) (by simp [dictBg1Mod]))
  have hBgIdle := bgStepIdle_meetsO (w := w)
    (pBg1.get (n := "bgStepIdle") (b := fun _ => bgStepIdle) (by simp [dictBg1Mod]))
  have hBgAlloc := bgCopyAlloc_meetsO (w := w)
    (pBg1.get (n := "bgCopyAlloc") (b := fun _ => bgCopyAlloc) (by simp [dictBg1Mod]))
  have hBgCopy := bgStepCopy_meetsO
    (pBg1.get (n := "bgStepCopy") (b := fun idx => bgStepCopy (idx "bgCopyAlloc")) (by simp [dictBg1Mod]))
    hBgAlloc
  have hEPSS := evalPoolEntrySecSlot_meetsO
    (pBg2.get (n := "evalPoolEntrySecSlot") (b := fun idx => evalPoolEntrySecSlot (idx "evalKeyZ")
      (idx "evalSecSlot")) (by simp [dictBg2Mod])) hEKZ hESec
  have hEPQB := evalPoolEntryQBucket_meetsO
    (pBg2.get (n := "evalPoolEntryQBucket") (b := fun idx => evalPoolEntryQBucket (idx "evalKeyZ")
      (idx "evalPolyBucket")) (by simp [dictBg2Mod])) hEKZ hEPB
  have hBgPick := bgStepPick_meetsO
    (pBg2.get (n := "bgStepPick") (b := fun idx => bgStepPick (idx "pickSecParams")) (by simp [dictBg2Mod]))
    hPick
  have hBgInst := bgInstallBucket_meetsO
    (pBg2.get (n := "bgInstallBucket") (b := fun idx => bgInstallBucket (idx "copy")) (by simp [dictBg2Mod]))
    hCopy
  have hBgIE := bgStepInsertElem_meetsO
    (pBg2.get (n := "bgStepInsertElem") (b := fun idx => bgStepInsertElem (idx "evalPoolEntrySecSlot"))
      (by simp [dictBg2Mod])) hEPSS
  have hBgIns := bgStepInsert_meetsO
    (pBg2.get (n := "bgStepInsert") (b := fun idx => bgStepInsert (idx "bgStepInsertElem")
      (idx "bgInstallBucket")) (by simp [dictBg2Mod])) hBgIE hBgInst
  have hBgClr := bgStepClear_meetsO
    (pBg2.get (n := "bgStepClear") (b := fun idx => bgStepClear (idx "evalPoolEntrySecSlot"))
      (by simp [dictBg2Mod])) hEPSS
  have hBgCQD := bgCommitQDel_meetsO
    (pBg2.get (n := "bgCommitQDel") (b := fun idx => bgCommitQDel (idx "evalPoolEntryQBucket")
      (idx "qTabDelete")) (by simp [dictBg2Mod])) hEPQB hQDel
  have hBgCOC := bgCommitOldClr_meetsO
    (pBg2.get (n := "bgCommitOldClr") (b := fun idx => bgCommitOldClr (idx "evalPoolEntrySecSlot"))
      (by simp [dictBg2Mod])) hEPSS
  have hBgCF := bgCommitFinish_meetsO (w := w)
    (pBg2.get (n := "bgCommitFinish") (b := fun _ => bgCommitFinish) (by simp [dictBg2Mod]))
  have hBgCom := bgStepCommit_meetsO
    (pBg2.get (n := "bgStepCommit") (b := fun idx => bgStepCommit (idx "bgCommitQDel")
      (idx "bgCommitOldClr") (idx "bgCommitFinish")) (by simp [dictBg2Mod])) hBgCQD hBgCOC hBgCF
  have hEKB := evalKeyBuckets_meetsO
    (pBgS.get (n := "evalKeyBuckets") (b := fun idx => evalKeyBuckets (idx "evalKeyZ")
      (idx "evalPolyBucket")) (by simp [dictBgStepMod])) hEKZ hEPB
  have hBgStep := bgStep_meetsO
    (pBgS.get (n := "bgStep") (b := fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy")
      (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))
      (by simp [dictBgStepMod])) hBgIdle hBgCopy hBgPick hBgIns hBgClr hBgCom
  obtain ⟨K_copy, hCopyM⟩ := hCopy
  obtain ⟨K_cmp, hCmpM⟩ := hCmp
  obtain ⟨K_mu, hMuM⟩ := hMu
  obtain ⟨K_dec, hDecM⟩ := hDecomp
  obtain ⟨K_mrw, hMRM⟩ := hMRTest
  obtain ⟨K_bar, hBarM⟩ := hBRed
  obtain ⟨K_init, hInitM⟩ := hInit
  obtain ⟨K_ekb, hEKBM⟩ := hEKB
  obtain ⟨K_qins, hQInsM⟩ := hQIns
  obtain ⟨K_bg, hBgM⟩ := hBgStep
  obtain ⟨prog⟩ := dictProgram_specs hw
  exact ⟨⟨K_copy, hCopyM, K_cmp, hCmpM, K_mu, hMuM, K_dec, hDecM, K_mrw, hMRM, K_bar, hBarM,
    K_init, hInitM, K_ekb, by simpa using hEKBM, K_qins, by simpa using hQInsM,
    K_bg, by simpa using hBgM, prog⟩⟩

/-- Exact-tape characterization of `dictDrawA1A2`. -/
theorem dictDrawA1A2_tape {w : ℕ} {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost buf bWord bk q : ℕ}
    (hregs : st.regs = argRegs [buf, bWord, bk, q])
    (hbk1 : 1 ≤ bk) (hbkw : bk < w) (hbw1 : 1 ≤ bWord) (hbww : bWord < w)
    (h48bk : 48 * bk < 2 ^ w) (h6bw : 6 * bWord < 2 ^ w) (hbuf : buf + OFF_FIXED ≤ 2 ^ w)
    (hrun : Runs w dictProgram ω (dictDrawA1A2 (dictIdx "randBits")) st o st' cost) :
    let r := drawA1A2Pure ω st.pos w bWord bk q (memSlice st.mem (buf + 32) 48) (memSlice st.mem (buf + 80) 48)
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    st'.mem (buf + 10) = (if 3 * bWord < q then 1 else 0) ∧
    memSlice st'.mem (buf + 32) 48 = r.1 ∧
    memSlice st'.mem (buf + 80) 48 = r.2.1 ∧
    (∀ a, a ≠ buf + 10 → (a < buf + 32 ∨ buf + 128 ≤ a) → st'.mem a = st.mem a) := by
  have pRand : dictRandMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hrb_proc : dictProgram.procs[dictIdx "randBits"]? = some (randBits (dictIdx "randLimbs")) :=
    pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])
  have h1_lt : 1 < 2 ^ w := lt_of_le_of_lt (by omega) hbuf
  have h3bw_lt : 3 * bWord < 2 ^ w := by omega
  have h32_lt : buf + 32 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
  have h80_lt : buf + 80 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
  have h10_lt : buf + 10 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
  have h48_lt : 48 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
  have h6_lt : 6 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
  unfold dictDrawA1A2 at hrun
  obtain ⟨st1, _, _, hif, hret, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vr, hvr, ho, rfl, _⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
  subst hvr0
  obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hif
  have hvc_eq : vc = if 3 * bWord < q then 1 else 0 := by
    have h3_lt : 3 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h3_lt, h3bw_lt, ↓reduceIte] at hvc
    split_ifs at hvc <;> simp_all
  subst hvc_eq
  dsimp only [drawA1A2Pure]
  by_cases hcase : 3 * bWord < q
  · simp only [hcase, ↓reduceIte] at hbr ⊢
    obtain ⟨sa1, _, _, hst0, hbr1, _⟩ := runs_seq_of_noRet rfl hbr
    obtain ⟨xa, va, hxa, hva, _, rfl, _⟩ := runs_store_iff.mp hst0
    have hxa_eq : xa = buf + 10 := by
      have h10' : 10 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
      simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, h10', h10_lt,
        ↓reduceIte, Option.some.injEq] at hxa
      exact hxa.symm
    have hva_eq : va = 1 := by simp [Expr.eval, h1_lt] at hva; exact hva.symm
    subst hxa_eq; subst hva_eq
    obtain ⟨sa2, _, _, hc1, hc2, _⟩ := runs_seq_of_noRet rfl hbr1
    obtain ⟨vs1, body1, o1, sb1, k1, ha1, hp1, hb1, _, rfl, _⟩ := runs_call_iff.mp hc1
    rw [hrb_proc, Option.some.injEq] at hp1; subst hp1
    have hvs1 : vs1 = [buf + 32, 48, bk, 48 * bk] := by
      have h32' : 32 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
      simp only [evalArgs, Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero,
        List.getD_cons_succ, h32', h32_lt, h48_lt, h48bk, ↓reduceIte, Option.some.injEq] at ha1
      exact ha1.symm
    subst hvs1
    have hrb1 := randBits_tape (st := startState [buf + 32, 48, bk, 48 * bk] _ st.pos)
      rfl hbk1 hbkw (by omega) hb1
    dsimp only [startState] at hrb1
    obtain ⟨vs2, body2, o2, sb2, k2, ha2, hp2, hb2, _, rfl, _⟩ := runs_call_iff.mp hc2
    rw [hrb_proc, Option.some.injEq] at hp2; subst hp2
    have hvs2 : vs2 = [buf + 80, 48, bk, 48 * bk] := by
      have h80' : 80 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
      simp only [evalArgs, Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 4), hregs, argRegs, List.getD_cons_zero,
        List.getD_cons_succ, h80', h80_lt, h48_lt, h48bk, ↓reduceIte, Option.some.injEq] at ha2
      exact ha2.symm
    subst hvs2
    have hrb2 := randBits_tape (st := startState [buf + 80, 48, bk, 48 * bk] sb1.mem sb1.pos)
      rfl hbk1 hbkw (by omega) hb2
    dsimp only [startState] at hrb2
    refine ⟨ho, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hrb2.2.1, hrb1.2.1]; ring
    · dsimp only
      rw [hrb2.2.2.2 (buf + 10) (Or.inl (by omega)), hrb1.2.2.2 (buf + 10) (Or.inl (by omega))]
      simp
    · dsimp only
      rw [memSlice_congr (mem₂ := sb1.mem) fun x hx1 hx2 =>
        hrb2.2.2.2 x (Or.inl (by omega))]
      exact hrb1.2.2.1
    · dsimp only; rw [hrb2.2.2.1, hrb1.2.1]
    · intro a ha10 haout
      dsimp only
      rcases haout with hlt | hge
      · rw [hrb2.2.2.2 a (Or.inl (by omega)), hrb1.2.2.2 a (Or.inl hlt)]
        exact Function.update_of_ne ha10 _ _
      · rw [hrb2.2.2.2 a (Or.inr (by omega)), hrb1.2.2.2 a (Or.inr (by omega))]
        exact Function.update_of_ne ha10 _ _
  · simp only [hcase, ↓reduceIte] at hbr ⊢
    obtain ⟨sa1, _, _, hst0, hbr1, _⟩ := runs_seq_of_noRet rfl hbr
    obtain ⟨xa, va, hxa, hva, _, rfl, _⟩ := runs_store_iff.mp hst0
    have hxa_eq : xa = buf + 10 := by
      have h10' : 10 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
      simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, h10', h10_lt,
        ↓reduceIte, Option.some.injEq] at hxa
      exact hxa.symm
    have hva_eq : va = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hva; exact hva.symm
    subst hxa_eq; subst hva_eq
    obtain ⟨sa2, _, _, hc1, hc2, _⟩ := runs_seq_of_noRet rfl hbr1
    obtain ⟨vs1, body1, o1, sb1, k1, ha1, hp1, hb1, _, rfl, _⟩ := runs_call_iff.mp hc1
    rw [hrb_proc, Option.some.injEq] at hp1; subst hp1
    have hvs1 : vs1 = [buf + 32, 6, bWord, 6 * bWord] := by
      have h32' : 32 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
      simp only [evalArgs, Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero,
        List.getD_cons_succ, h32', h32_lt, h6_lt, h6bw, ↓reduceIte, Option.some.injEq] at ha1
      exact ha1.symm
    subst hvs1
    have hrb1 := randBits_tape (st := startState [buf + 32, 6, bWord, 6 * bWord] _ st.pos)
      rfl hbw1 hbww (by omega) hb1
    dsimp only [startState] at hrb1
    obtain ⟨vs2, body2, o2, sb2, k2, ha2, hp2, hb2, _, rfl, _⟩ := runs_call_iff.mp hc2
    rw [hrb_proc, Option.some.injEq] at hp2; subst hp2
    have hvs2 : vs2 = [buf + 80, 6, bWord, 6 * bWord] := by
      have h80' : 80 < 2 ^ w := by unfold OFF_FIXED at hbuf; omega
      simp only [evalArgs, Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 4), hregs, argRegs, List.getD_cons_zero,
        List.getD_cons_succ, h80', h80_lt, h6_lt, h6bw, ↓reduceIte, Option.some.injEq] at ha2
      exact ha2.symm
    subst hvs2
    have hrb2 := randBits_tape (st := startState [buf + 80, 6, bWord, 6 * bWord] sb1.mem sb1.pos)
      rfl hbw1 hbww (by omega) hb2
    dsimp only [startState] at hrb2
    refine ⟨ho, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hrb2.2.1, hrb1.2.1]; ring
    · dsimp only
      rw [hrb2.2.2.2 (buf + 10) (Or.inl (by omega)), hrb1.2.2.2 (buf + 10) (Or.inl (by omega))]
      simp
    · dsimp only
      have hsp := memSlice_append sb2.mem (buf + 32) 6 42
      rw [show (6 : ℕ) + 42 = 48 from rfl] at hsp
      rw [hsp]
      congr 1
      · rw [memSlice_congr (mem₂ := sb1.mem) fun x hx1 hx2 => hrb2.2.2.2 x (Or.inl (by omega))]
        exact hrb1.2.2.1
      · have hsp0 := memSlice_append st.mem (buf + 32) 6 42
        rw [show (6 : ℕ) + 42 = 48 from rfl] at hsp0
        rw [hsp0, List.drop_append_of_le_length (by simp [memSlice]),
            List.drop_of_length_le (by simp [memSlice]), List.nil_append]
        refine memSlice_congr fun x hx1 hx2 => ?_
        rw [hrb2.2.2.2 x (Or.inl (by omega)), hrb1.2.2.2 x (Or.inr (by omega))]
        exact Function.update_of_ne (by omega) _ _
    · dsimp only
      have hsp := memSlice_append sb2.mem (buf + 80) 6 42
      rw [show (6 : ℕ) + 42 = 48 from rfl] at hsp
      rw [hsp]
      congr 1
      · rw [hrb2.2.2.1, hrb1.2.1]
      · have hsp0 := memSlice_append st.mem (buf + 80) 6 42
        rw [show (6 : ℕ) + 42 = 48 from rfl] at hsp0
        rw [hsp0, List.drop_append_of_le_length (by simp [memSlice]),
            List.drop_of_length_le (by simp [memSlice]), List.nil_append]
        refine memSlice_congr fun x hx1 hx2 => ?_
        rw [hrb2.2.2.2 x (Or.inr (by omega)), hrb1.2.2.2 x (Or.inr (by omega))]
        exact Function.update_of_ne (by omega) _ _
    · intro a ha10 haout
      dsimp only
      rcases haout with hlt | hge
      · rw [hrb2.2.2.2 a (Or.inl (by omega)), hrb1.2.2.2 a (Or.inl hlt)]
        exact Function.update_of_ne ha10 _ _
      · rw [hrb2.2.2.2 a (Or.inr (by omega)), hrb1.2.2.2 a (Or.inr (by omega))]
        exact Function.update_of_ne ha10 _ _

/-- Helper wrapping one `barrettReduce` call inside `pickSecParams_tape`. -/
private theorem barrettReduce_call_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {mem : ℕ → ℕ} {pos : ℕ} {sb : State} {o : Outcome} {k ptmp pp pmu pg M bk : ℕ}
    {xs ps0 mus0 : List ℕ}
    (hbar_proc : dictProgram.procs[dictIdx "barrettReduce"]? =
      some (barrettReduce (dictIdx "barrettRem0") (dictIdx "fill") (dictIdx "copy")
        (dictIdx "limbsCondSub")))
    (hmem_w : ∀ a, mem a < 2 ^ w)
    (hM1 : 1 ≤ M) (hbk1 : 1 ≤ bk) (h2bk : 2 * bk ≤ w)
    (hxs_len : xs.length = 2 * M) (hps0_len : ps0.length = M) (hmus0_len : mus0.length = M + 1)
    (hxs_lim : Limbs bk xs) (hps_lim : Limbs bk ps0) (hmus_lim : Limbs bk mus0)
    (hP_lo : (2 ^ bk) ^ (M - 1) < Nat.ofDigits (2 ^ bk) ps0)
    (hmu_val : Nat.ofDigits (2 ^ bk) mus0 = (2 ^ bk) ^ (2 * M) / Nat.ofDigits (2 ^ bk) ps0)
    (hxs_mem : memSlice mem ptmp (2 * M) = xs)
    (hps_mem : memSlice mem pp M = ps0)
    (hmus_mem : memSlice mem pmu (M + 1) = mus0)
    (hd_gp : pg + M ≤ pp ∨ pp + M ≤ pg)
    (hd_gmu : pg + M ≤ pmu ∨ pmu + (M + 1) ≤ pg)
    (hd_gt : pg + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg)
    (hd_pmu : pp + M ≤ pmu ∨ pmu + (M + 1) ≤ pp)
    (hd_pt : pp + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pp)
    (hd_mut : pmu + (M + 1) ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pmu)
    (haddr : pg + M ≤ 2 ^ w ∧ pp + M ≤ 2 ^ w ∧ pmu + (M + 1) ≤ 2 ^ w ∧ ptmp + (8 * M + 4) ≤ 2 ^ w)
    (hb : Runs w dictProgram ω (barrettReduce (dictIdx "barrettRem0") (dictIdx "fill")
      (dictIdx "copy") (dictIdx "limbsCondSub"))
      (startState [ptmp, pp, pmu, pg, ptmp + 2 * M, M, bk] mem pos) o sb k) :
    sb.pos = pos ∧ WordsOk w sb ∧
    (∃ res, memSlice sb.mem pg M = res ∧ res.length = M ∧ Limbs bk res ∧
      Nat.ofDigits (2 ^ bk) res = Nat.ofDigits (2 ^ bk) xs % Nat.ofDigits (2 ^ bk) ps0) ∧
    memSlice sb.mem pp M = ps0 ∧
    memSlice sb.mem pmu (M + 1) = mus0 ∧
    (∀ a, (a < pg ∨ pg + M ≤ a) → (a < ptmp ∨ ptmp + (8 * M + 4) ≤ a) →
      (a < pp ∨ pp + M ≤ a) → (a < pmu ∨ pmu + (M + 1) ≤ a) → sb.mem a = mem a) := by
  have hbkw : bk < w := by omega
  have hbk_w2 : bk < 2 ^ w := lt_trans hbkw Nat.lt_two_pow_self
  have hbar_pos : sb.pos = pos := by
    simpa [startState] using dictProgram_det_pos_eq isDictDet_barrettReduce hbar_proc hb
  set g0 := memSlice mem pg M
  set tbar0 := memSlice mem (ptmp + 2 * M) (6 * M + 4)
  let hBar : Heap :=
    ((((heapOfList ptmp xs).union (heapOfList pp ps0)).union (heapOfList pmu mus0)).union
      (heapOfList pg g0)).union (heapOfList (ptmp + 2 * M) tbar0)
  have hd1 : (heapOfList ptmp xs).Disjoint (heapOfList pp ps0) :=
    heapOfList_disjoint (by rw [hxs_len, hps0_len]; rcases hd_pt with h | h <;> omega)
  have hd2 : ((heapOfList ptmp xs).union (heapOfList pp ps0)).Disjoint (heapOfList pmu mus0) := by
    rw [Heap.disjoint_union_left]
    exact ⟨heapOfList_disjoint (by rw [hxs_len, hmus0_len]; rcases hd_mut with h | h <;> omega),
      heapOfList_disjoint (by rw [hps0_len, hmus0_len]; exact hd_pmu)⟩
  have hd3 : (((heapOfList ptmp xs).union (heapOfList pp ps0)).union (heapOfList pmu mus0)).Disjoint
      (heapOfList pg g0) := by
    rw [Heap.disjoint_union_left, Heap.disjoint_union_left]
    exact ⟨⟨heapOfList_disjoint (by rw [hxs_len, memSlice_length]; rcases hd_gt with h | h <;> omega),
      heapOfList_disjoint (by rw [hps0_len, memSlice_length]; exact hd_gp.symm)⟩,
      heapOfList_disjoint (by rw [hmus0_len, memSlice_length]; exact hd_gmu.symm)⟩
  have hd4 : ((((heapOfList ptmp xs).union (heapOfList pp ps0)).union (heapOfList pmu mus0)).union
      (heapOfList pg g0)).Disjoint (heapOfList (ptmp + 2 * M) tbar0) := by
    rw [Heap.disjoint_union_left, Heap.disjoint_union_left, Heap.disjoint_union_left]
    exact ⟨⟨⟨heapOfList_disjoint (by rw [hxs_len, memSlice_length]; exact Or.inl le_rfl),
      heapOfList_disjoint (by rw [hps0_len, memSlice_length]; rcases hd_pt with h | h <;> omega)⟩,
      heapOfList_disjoint (by rw [hmus0_len, memSlice_length]; rcases hd_mut with h | h <;> omega)⟩,
      heapOfList_disjoint (by rw [memSlice_length, memSlice_length]; rcases hd_gt with h | h <;> omega)⟩
  have hBar_in : hBar.In mem := by
    simp only [hBar]
    rw [Heap.in_union hd4, Heap.in_union hd3, Heap.in_union hd2, Heap.in_union hd1]
    exact ⟨⟨⟨⟨heapOfList_in_of_memSlice (by rw [hxs_len]; exact hxs_mem),
      heapOfList_in_of_memSlice (by rw [hps0_len]; exact hps_mem)⟩,
      heapOfList_in_of_memSlice (by rw [hmus0_len]; exact hmus_mem)⟩,
      heapOfList_in_self mem pg M⟩,
      heapOfList_in_self mem (ptmp + 2 * M) (6 * M + 4)⟩
  have hBar_ok : hBar.AddrOk w := by
    simp only [hBar]
    rw [Heap.addrOk_union, Heap.addrOk_union, Heap.addrOk_union, Heap.addrOk_union]
    exact ⟨⟨⟨⟨heapOfList_addrOk (by rw [hxs_len]; omega),
      heapOfList_addrOk (by rw [hps0_len]; omega)⟩,
      heapOfList_addrOk (by rw [hmus0_len]; omega)⟩,
      heapOfList_addrOk (by rw [memSlice_length]; omega)⟩,
      heapOfList_addrOk (by rw [memSlice_length]; omega)⟩
  have hBar_pre : ((barrettReduceSpec w).withCost fun x _ => D.K_bar * (x.2.2.1.length ^ 2 + 1)).pre
      (bk, xs, ps0, mus0, g0, tbar0) [ptmp, pp, pmu, pg, ptmp + 2 * M, M, bk]
      hBar ((D.K_bar * (M ^ 2 + 1) : ℕ) : ℤ) := by
    simp only [Spec.withCost, barrettReduceSpec]
    refine ⟨hBar, Heap.empty, 0, ((D.K_bar * (M ^ 2 + 1) : ℕ) : ℤ), Heap.disjoint_empty_right _,
      (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, by rw [hps0_len]⟩⟩
    simp only [Assn.iSup_apply]
    refine ⟨ptmp, pp, pmu, pg, ptmp + 2 * M, ?_⟩
    have hmul : (⌜[ptmp, pp, pmu, pg, ptmp + 2 * M, M, bk] = [ptmp, pp, pmu, pg, ptmp + 2 * M, ps0.length, bk] ∧
        1 ≤ ps0.length ∧ xs.length = 2 * ps0.length ∧ mus0.length = ps0.length + 1 ∧
        g0.length = ps0.length ∧ tbar0.length = 6 * ps0.length + 4 ∧
        Limbs bk xs ∧ Limbs bk ps0 ∧ Limbs bk mus0 ∧ 1 ≤ bk ∧ 2 * bk ≤ w ∧
        (2 ^ bk) ^ (ps0.length - 1) < Nat.ofDigits (2 ^ bk) ps0 ∧
        Nat.ofDigits (2 ^ bk) mus0 = (2 ^ bk) ^ (2 * ps0.length) / Nat.ofDigits (2 ^ bk) ps0⌝ *
        ((((Assn.list ptmp xs * Assn.list pp ps0) * Assn.list pmu mus0) * Assn.list pg g0) *
          Assn.list (ptmp + 2 * M) tbar0)) hBar 0 :=
      Assn.pure_mul_apply.mpr ⟨⟨by rw [hps0_len], by rw [hps0_len]; exact hM1,
        by rw [hxs_len, hps0_len], by rw [hmus0_len, hps0_len],
        by rw [memSlice_length, hps0_len], by rw [memSlice_length, hps0_len],
        hxs_lim, hps_lim, hmus_lim, hbk1, h2bk,
        by rw [hps0_len]; exact hP_lo, by rw [hps0_len]; exact hmu_val⟩,
        ⟨_, _, 0, 0, hd4, rfl, rfl,
          ⟨_, _, 0, 0, hd3, rfl, rfl,
            ⟨_, _, 0, 0, hd2, rfl, rfl,
              ⟨_, _, 0, 0, hd1, rfl, rfl,
                assn_list_heapOfList ptmp xs, assn_list_heapOfList pp ps0⟩,
              assn_list_heapOfList pmu mus0⟩,
            assn_list_heapOfList pg g0⟩,
          assn_list_heapOfList (ptmp + 2 * M) tbar0⟩⟩
    simpa only [mul_assoc] using hmul
  have hw_start : WordsOk w (startState [ptmp, pp, pmu, pg, ptmp + 2 * M, M, bk] mem pos) :=
    ⟨fun r => by
      simp only [startState]
      rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> omega, hmem_w⟩
  obtain ⟨⟨h', c', hq', hin', _, _, hsame⟩, hw_sb⟩ :=
    Meets.apply_runs D.hBRed hbar_proc
      (st := startState [ptmp, pp, pmu, pg, ptmp + 2 * M, M, bk] mem pos)
      rfl hBar_pre hBar_in hBar_ok hw_start hb
  obtain ⟨ha, hg, ca, cg, _, rfl, _, hpost, _⟩ := hq'
  simp only [Spec.withCost, barrettReduceSpec] at hpost
  obtain ⟨pp1, pp2, pp3, pp4, pp5, res, tmps, hpost⟩ := by
    simpa only [Assn.iSup_apply] using hpost
  simp only [mul_assoc] at hpost
  obtain ⟨⟨hargs, _, hres_len, _, hres_lim, hres_val⟩, hlist⟩ := Assn.pure_mul_apply.mp hpost
  simp only [List.cons.injEq, and_true] at hargs
  rw [← hargs.1, ← hargs.2.1, ← hargs.2.2.1, ← hargs.2.2.2.1, ← hargs.2.2.2.2.1] at hlist
  have hres_slice : memSlice sb.mem pg M = res := by
    have hmul : (Assn.list pg res *
        (Assn.list ptmp xs * Assn.list pp ps0 * Assn.list pmu mus0 *
          Assn.list (ptmp + 2 * M) tmps)) ha ca := by
      have heq : Assn.list ptmp xs * (Assn.list pp ps0 * (Assn.list pmu mus0 *
          (Assn.list pg res * Assn.list (ptmp + 2 * M) tmps))) =
          Assn.list pg res * (Assn.list ptmp xs * Assn.list pp ps0 *
            Assn.list pmu mus0 * Assn.list (ptmp + 2 * M) tmps) := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hin'.of_union_left
    rwa [hres_len, hps0_len] at hs
  have hps_sb : memSlice sb.mem pp M = ps0 := by
    have hmul : (Assn.list pp ps0 *
        (Assn.list ptmp xs * Assn.list pmu mus0 * Assn.list pg res *
          Assn.list (ptmp + 2 * M) tmps)) ha ca := by
      have heq : Assn.list ptmp xs * (Assn.list pp ps0 * (Assn.list pmu mus0 *
          (Assn.list pg res * Assn.list (ptmp + 2 * M) tmps))) =
          Assn.list pp ps0 * (Assn.list ptmp xs * Assn.list pmu mus0 *
            Assn.list pg res * Assn.list (ptmp + 2 * M) tmps) := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hin'.of_union_left
    rwa [hps0_len] at hs
  have hmus_sb : memSlice sb.mem pmu (M + 1) = mus0 := by
    have hmul : (Assn.list pmu mus0 *
        (Assn.list ptmp xs * Assn.list pp ps0 * Assn.list pg res *
          Assn.list (ptmp + 2 * M) tmps)) ha ca := by
      have heq : Assn.list ptmp xs * (Assn.list pp ps0 * (Assn.list pmu mus0 *
          (Assn.list pg res * Assn.list (ptmp + 2 * M) tmps))) =
          Assn.list pmu mus0 * (Assn.list ptmp xs * Assn.list pp ps0 *
            Assn.list pg res * Assn.list (ptmp + 2 * M) tmps) := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hin'.of_union_left
    rwa [hmus0_len] at hs
  have hbar_out : ∀ a, (a < pg ∨ pg + M ≤ a) → (a < ptmp ∨ ptmp + (8 * M + 4) ≤ a) →
      (a < pp ∨ pp + M ≤ a) → (a < pmu ∨ pmu + (M + 1) ≤ a) → sb.mem a = mem a := by
    intro a ha1 ha2 ha3 ha4
    apply hsame a
    simp only [hBar, Heap.union_eq_none, heapOfList, g0, tbar0, hxs_len, hps0_len, hmus0_len,
      memSlice_length]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (split_ifs with h; exact absurd h (by omega); rfl)
  exact ⟨hbar_pos, hw_sb, ⟨res, hres_slice, hres_len.trans hps0_len, hres_lim, hres_val⟩,
    hps_sb, hmus_sb, hbar_out⟩

/-- Exact-tape characterization of `pickSecParams`: reads `4 * M * w` bits, writes `(g1, g2)`
with values equal to `pickSecParamsPure ω st.pos w bk q M P`, and preserves all memory outside
`[pg1, pg1 + M)`, `[pg2, pg2 + M)`, `[ptmp, ptmp + 8 * M + 4)`. -/
theorem pickSecParams_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost pg1 pg2 pp pmu ptmp M bk q : ℕ}
    (hregs : st.regs = argRegs [pg1, pg2, pp, pmu, ptmp, M, bk, q])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hbk1 : 1 ≤ bk) (h2bk : 2 * bk ≤ w)
    (hq6 : q + 6 ≤ bk * (2 * M)) (h2M : bk * (2 * M) < 2 ^ w)
    (hps_lim : Limbs bk (memSlice st.mem pp M))
    (hmus_lim : Limbs bk (memSlice st.mem pmu (M + 1)))
    (hP_lo : (2 ^ bk) ^ (M - 1) < Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M))
    (hmu_val : Nat.ofDigits (2 ^ bk) (memSlice st.mem pmu (M + 1)) =
      (2 ^ bk) ^ (2 * M) / Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M))
    (hdisj :
      (pg1 + M ≤ pg2 ∨ pg2 + M ≤ pg1) ∧
      (pg1 + M ≤ pp ∨ pp + M ≤ pg1) ∧
      (pg1 + M ≤ pmu ∨ pmu + (M + 1) ≤ pg1) ∧
      (pg1 + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg1) ∧
      (pg2 + M ≤ pp ∨ pp + M ≤ pg2) ∧
      (pg2 + M ≤ pmu ∨ pmu + (M + 1) ≤ pg2) ∧
      (pg2 + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pg2) ∧
      (pp + M ≤ pmu ∨ pmu + (M + 1) ≤ pp) ∧
      (pp + M ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pp) ∧
      (pmu + (M + 1) ≤ ptmp ∨ ptmp + (8 * M + 4) ≤ pmu))
    (haddr : pg1 + M ≤ 2 ^ w ∧ pg2 + M ≤ 2 ^ w ∧ pp + M ≤ 2 ^ w ∧
      pmu + (M + 1) ≤ 2 ^ w ∧ ptmp + (8 * M + 4) ≤ 2 ^ w)
    (hrun : Runs w dictProgram ω (pickSecParams (dictIdx "randBits") (dictIdx "barrettReduce"))
      st o st' cost) :
    let P := Nat.ofDigits (2 ^ bk) (memSlice st.mem pp M)
    let r := pickSecParamsPure ω st.pos w bk q M P
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    Limbs bk (memSlice st'.mem pg1 M) ∧ Limbs bk (memSlice st'.mem pg2 M) ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem pg1 M) = r.1 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem pg2 M) = r.2.1 ∧
    (∀ a, (a < pg1 ∨ pg1 + M ≤ a) → (a < pg2 ∨ pg2 + M ≤ a) →
      (a < ptmp ∨ ptmp + (8 * M + 4) ≤ a) → st'.mem a = st.mem a) := by
  have pRand : dictRandMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hrb_proc : dictProgram.procs[dictIdx "randBits"]? = some (randBits (dictIdx "randLimbs")) :=
    pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])
  have pArith : dictArithMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hbar_proc : dictProgram.procs[dictIdx "barrettReduce"]? =
      some (barrettReduce (dictIdx "barrettRem0") (dictIdx "fill") (dictIdx "copy")
        (dictIdx "limbsCondSub")) :=
    pArith.get (n := "barrettReduce")
      (b := fun idx => barrettReduce (idx "barrettRem0") (idx "fill") (idx "copy")
        (idx "limbsCondSub")) (by simp [dictArithMod])
  have hbkw : bk < w := by omega
  have h2M_lt : M + M < 2 ^ w := by omega
  have hq6_lt : q + 6 < 2 ^ w := by omega
  have h6_lt : 6 < 2 ^ w := by omega
  set ps0 := memSlice st.mem pp M
  set mus0 := memSlice st.mem pmu (M + 1)
  have hps0_len : ps0.length = M := memSlice_length ..
  have hmus0_len : mus0.length = M + 1 := memSlice_length ..
  unfold pickSecParams at hrun
  -- 1. `m2 := M + M; tbar := ptmp + m2`
  obtain ⟨st1, _, _, ha1, hrest1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vm2, hvm2, _, rfl, _⟩ := runs_assign_iff.mp ha1
  have hvm2_eq : vm2 = 2 * M := by
    simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h2M_lt, ↓reduceIte, Option.some.injEq] at hvm2
    omega
  subst hvm2_eq
  obtain ⟨st2, _, _, ha2, hrest2, _⟩ := runs_seq_of_noRet rfl hrest1
  obtain ⟨vtb, hvtb, _, rfl, _⟩ := runs_assign_iff.mp ha2
  have hvtb_eq : vtb = ptmp + 2 * M := by
    have htb' : ptmp + 2 * M < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 8),
      Function.update_self, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      htb', ↓reduceIte, Option.some.injEq] at hvtb
    exact hvtb.symm
  subst hvtb_eq
  -- 2. `rl(ptmp, m2, bk, q + 6)`
  obtain ⟨st3, _, _, hc1, hrest3, _⟩ := runs_seq_of_noRet rfl hrest2
  obtain ⟨vs1, body1, o1, sb1, k1, harg1, hp1, hb1, _, rfl, _⟩ := runs_call_iff.mp hc1
  rw [hrb_proc, Option.some.injEq] at hp1; subst hp1
  have hvs1 : vs1 = [ptmp, 2 * M, bk, q + 6] := by
    simp only [evalArgs, Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 9), Function.update_of_ne (by decide : (4 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_of_ne (by decide : (6 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 8), Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), Function.update_self,
      hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h6_lt, hq6_lt, ↓reduceIte, Option.some.injEq] at harg1
    exact harg1.symm
  subst hvs1
  have hrb1 := randBits_tape (st := startState [ptmp, 2 * M, bk, q + 6] st.mem st.pos)
    rfl hbk1 hbkw hq6 hb1
  dsimp only [startState] at hrb1
  have hw_sb1 : WordsOk w sb1 := by
    have hbk_w2 : bk < 2 ^ w := lt_trans hbkw Nat.lt_two_pow_self
    have hw_start : WordsOk w (startState [ptmp, 2 * M, bk, q + 6] st.mem st.pos) :=
      ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | r <;> simp <;> omega, hw.2⟩
    exact (Runs.wordsOk hb1 hw_start).1
  -- 3. `bar(ptmp, pp, pmu, pg1, tbar, M, bk)`
  obtain ⟨st4, _, _, hc2, hrest4, _⟩ := runs_seq_of_noRet rfl hrest3
  obtain ⟨vs2, body2, o2, sb2, k2, harg2, hp2, hb2, _, rfl, _⟩ := runs_call_iff.mp hc2
  rw [hbar_proc, Option.some.injEq] at hp2; subst hp2
  have hvs2 : vs2 = [ptmp, pp, pmu, pg1, ptmp + 2 * M, M, bk] := by
    simp only [evalArgs, Expr.eval,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 10), Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 8), Function.update_of_ne (by decide : (2 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 9), Function.update_of_ne (by decide : (2 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 10), Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 8), Function.update_of_ne (by decide : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 9), Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 10), Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 9), Function.update_of_ne (by decide : (5 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 10), Function.update_of_ne (by decide : (6 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 8), Function.update_self,
      hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at harg2
    exact harg2.symm
  subst hvs2
  set xs1 := randBitsList ω st.pos w bk (2 * M) (q + 6)
  have hps_sb1 : memSlice sb1.mem pp M = ps0 :=
    memSlice_congr fun x hx1 hx2 => hrb1.2.2.2 x (by rcases hdisj.2.2.2.2.2.2.2.2.1 with h | h <;> omega)
  have hmus_sb1 : memSlice sb1.mem pmu (M + 1) = mus0 :=
    memSlice_congr fun x hx1 hx2 => hrb1.2.2.2 x (by rcases hdisj.2.2.2.2.2.2.2.2.2 with h | h <;> omega)
  obtain ⟨hbar1_pos, hw_sb2, ⟨res1, hres1_slice, _, hres1_lim, hres1_val⟩, hps_sb2, hmus_sb2, hbar1_out⟩ :=
    barrettReduce_call_tape D hbar_proc hw_sb1.2 hM1 hbk1 h2bk
      (randBitsList_length ..) hps0_len hmus0_len (randBitsList_limbs hbk1) hps_lim hmus_lim
      hP_lo hmu_val hrb1.2.2.1 hps_sb1 hmus_sb1
      hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2.2.1
      hdisj.2.2.2.2.2.2.2.2.2 ⟨haddr.1, haddr.2.2.1, haddr.2.2.2.1, haddr.2.2.2.2⟩ hb2
  -- 4. `rl(ptmp, m2, bk, q + 6)`
  obtain ⟨st5, _, _, hc3, hrest5, _⟩ := runs_seq_of_noRet rfl hrest4
  obtain ⟨vs3, body3, o3, sb3, k3, harg3, hp3, hb3, _, rfl, _⟩ := runs_call_iff.mp hc3
  rw [hrb_proc, Option.some.injEq] at hp3; subst hp3
  have hvs3 : vs3 = [ptmp, 2 * M, bk, q + 6] := by
    simp only [evalArgs, Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 10), Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 8), Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_of_ne (by decide : (6 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 9), Function.update_of_ne (by decide : (6 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), Function.update_self,
      hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h6_lt, hq6_lt, ↓reduceIte, Option.some.injEq] at harg3
    exact harg3.symm
  subst hvs3
  have hrb2 := randBits_tape (st := startState [ptmp, 2 * M, bk, q + 6] sb2.mem sb2.pos)
    rfl hbk1 hbkw hq6 hb3
  dsimp only [startState] at hrb2
  have hw_sb3 : WordsOk w sb3 := by
    have hbk_w2 : bk < 2 ^ w := lt_trans hbkw Nat.lt_two_pow_self
    have hw_start : WordsOk w (startState [ptmp, 2 * M, bk, q + 6] sb2.mem sb2.pos) :=
      ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | r <;> simp <;> omega, hw_sb2.2⟩
    exact (Runs.wordsOk hb3 hw_start).1
  -- 5. `bar(ptmp, pp, pmu, pg2, tbar, M, bk); ret 0`
  obtain ⟨st6, _, _, hc4, hret, _⟩ := runs_seq_of_noRet rfl hrest5
  obtain ⟨vs4, body4, o4, sb4, k4, harg4, hp4, hb4, _, rfl, _⟩ := runs_call_iff.mp hc4
  rw [hbar_proc, Option.some.injEq] at hp4; subst hp4
  have hvs4 : vs4 = [ptmp, pp, pmu, pg2, ptmp + 2 * M, M, bk] := by
    simp only [evalArgs, Expr.eval,
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 10), Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 8), Function.update_of_ne (by decide : (2 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 9), Function.update_of_ne (by decide : (2 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 10), Function.update_of_ne (by decide : (3 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 8), Function.update_of_ne (by decide : (1 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 9), Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 10), Function.update_of_ne (by decide : (5 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 9), Function.update_of_ne (by decide : (5 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 10), Function.update_of_ne (by decide : (6 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 8), Function.update_self,
      hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at harg4
    exact harg4.symm
  subst hvs4
  obtain ⟨vr, hvr, ho, rfl, _⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
  subst hvr0
  have hps_sb3 : memSlice sb3.mem pp M = ps0 := by
    rw [← hps_sb2]
    exact memSlice_congr fun x hx1 hx2 => hrb2.2.2.2 x (by rcases hdisj.2.2.2.2.2.2.2.2.1 with h | h <;> omega)
  have hmus_sb3 : memSlice sb3.mem pmu (M + 1) = mus0 := by
    rw [← hmus_sb2]
    exact memSlice_congr fun x hx1 hx2 => hrb2.2.2.2 x (by rcases hdisj.2.2.2.2.2.2.2.2.2 with h | h <;> omega)
  obtain ⟨hbar2_pos, _, ⟨res2, hres2_slice, _, hres2_lim, hres2_val⟩, hps_sb4, hmus_sb4, hbar2_out⟩ :=
    barrettReduce_call_tape D hbar_proc hw_sb3.2 hM1 hbk1 h2bk
      (randBitsList_length ..) hps0_len hmus0_len (randBitsList_limbs hbk1) hps_lim hmus_lim
      hP_lo hmu_val hrb2.2.2.1 hps_sb3 hmus_sb3
      hdisj.2.2.2.2.1 hdisj.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2.1
      hdisj.2.2.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2.2.2
      ⟨haddr.2.1, haddr.2.2.1, haddr.2.2.2.1, haddr.2.2.2.2⟩ hb4
  have hres1_final : memSlice sb4.mem pg1 M = res1 := by
    rw [← hres1_slice]
    refine memSlice_congr fun x hx1 hx2 => ?_
    rw [hbar2_out x (by rcases hdisj.1 with h | h <;> omega)
      (by rcases hdisj.2.2.2.1 with h | h <;> omega)
      (by rcases hdisj.2.1 with h | h <;> omega)
      (by rcases hdisj.2.2.1 with h | h <;> omega)]
    exact hrb2.2.2.2 x (by rcases hdisj.2.2.2.1 with h | h <;> omega)
  have hpos2_eq : sb2.pos = st.pos + 2 * M * w := by rw [hbar1_pos, hrb1.2.1]
  have hpos4_eq : sb4.pos = st.pos + 4 * M * w := by
    rw [hbar2_pos, hrb2.2.1, hpos2_eq]; ring
  refine ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pickSecParamsPure]; exact hpos4_eq
  · dsimp only; rw [hres1_final]; exact hres1_lim
  · dsimp only; rw [hres2_slice]; exact hres2_lim
  · dsimp only [pickSecParamsPure]
    rw [hres1_final, hres1_val, ofDigits_randBitsList hbk1 hq6]
  · dsimp only [pickSecParamsPure]
    rw [hres2_slice, hres2_val, ofDigits_randBitsList hbk1 hq6, hpos2_eq]
  · intro a ha1 ha2 ha3
    dsimp only
    by_cases happ : pp ≤ a ∧ a < pp + M
    · have h1 := congrArg (fun l => l.getD (a - pp) 0) hps_sb4
      rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
          List.getD_eq_getElem _ 0 (by simp [ps0, memSlice]; omega)] at h1
      simp only [ps0, memSlice, List.getElem_ofFn, show pp + (a - pp) = a by omega] at h1
      exact h1
    · by_cases hamu : pmu ≤ a ∧ a < pmu + (M + 1)
      · have h1 := congrArg (fun l => l.getD (a - pmu) 0) hmus_sb4
        rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
            List.getD_eq_getElem _ 0 (by simp [mus0, memSlice]; omega)] at h1
        simp only [mus0, memSlice, List.getElem_ofFn, show pmu + (a - pmu) = a by omega] at h1
        exact h1
      · have ha4 : a < pp ∨ pp + M ≤ a := by omega
        have ha5 : a < pmu ∨ pmu + (M + 1) ≤ a := by omega
        rw [hbar2_out a ha2 ha3 ha4 ha5,
            hrb2.2.2.2 a (by rcases ha3 with h | h <;> omega),
            hbar1_out a ha1 ha3 ha4 ha5,
            hrb1.2.2.2 a (by rcases ha3 with h | h <;> omega)]

/-- Exact-tape characterization of `bgStepPick`: calls `pickSecParams` from `(buf + 2289, buf + 2313,
buf + 128, buf + 152, buf + 2385, M, bk, q)`, sets `wPos := 0`, `wColl := 0`, `wState := 3`, and
advances `st.pos` by `4 * M * w`. -/
theorem bgStepPick_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost buf : ℕ} {dbs : DictBigState}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk w st)
    (hhdr : memSlice st.mem buf 32 = dbs.hdr)
    (hps : memSlice st.mem (buf + OFF_P) 24 = dbs.pBuf)
    (hmus : memSlice st.mem (buf + OFF_MU) 25 = dbs.muBuf)
    (_hWF : dbs.hdr.length = 32 ∧ dbs.pBuf.length = 24 ∧ dbs.muBuf.length = 25)
    (hM1 : 1 ≤ dbs.hdr.getD HDR_M 0) (hM24 : dbs.hdr.getD HDR_M 0 ≤ 24)
    (hbk1 : 1 ≤ dbs.hdr.getD HDR_BK 0) (h2bk : 2 * dbs.hdr.getD HDR_BK 0 ≤ w)
    (hq6 : dbs.hdr.getD HDR_Q 0 + 6 ≤ dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0))
    (h2M : dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0) < 2 ^ w)
    (hps_lim : Limbs (dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hmus_lim : Limbs (dbs.hdr.getD HDR_BK 0) dbs.mus)
    (hP_lo : (2 ^ dbs.hdr.getD HDR_BK 0) ^ (dbs.hdr.getD HDR_M 0 - 1) <
      Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hmu_val : Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.mus =
      (2 ^ dbs.hdr.getD HDR_BK 0) ^ (2 * dbs.hdr.getD HDR_M 0) /
        Nat.ofDigits (2 ^ dbs.hdr.getD HDR_BK 0) dbs.ps)
    (hbuf : buf + OFF_FIXED ≤ 2 ^ w)
    (hrun : Runs w dictProgram ω (bgStepPick (dictIdx "pickSecParams")) st o st' cost) :
    let M := dbs.hdr.getD HDR_M 0
    let bk := dbs.hdr.getD HDR_BK 0
    let q := dbs.hdr.getD HDR_Q 0
    let P := Nat.ofDigits (2 ^ bk) dbs.ps
    let r := pickSecParamsPure ω st.pos w bk q M P
    o = .returned 0 ∧ st'.pos = r.2.2 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG1) M) = r.1 ∧
    Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG2) M) = r.2.1 := by
  have pReh : dictRehashMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hpk_proc : dictProgram.procs[dictIdx "pickSecParams"]? =
      some (pickSecParams (dictIdx "randBits") (dictIdx "barrettReduce")) :=
    pReh.get (n := "pickSecParams")
      (b := fun idx => pickSecParams (idx "randBits") (idx "barrettReduce")) (by simp [dictRehashMod])
  set M := dbs.hdr.getD HDR_M 0
  set bk := dbs.hdr.getD HDR_BK 0
  set q := dbs.hdr.getD HDR_Q 0
  have hmem_hdr : ∀ i < 32, st.mem (buf + i) = dbs.hdr.getD i 0 := by
    intro i hi
    have h1 := congrArg (fun l => l.getD i 0) hhdr
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
    simp only [memSlice, List.getElem_ofFn] at h1
    exact h1
  have hps_slice : memSlice st.mem (buf + OFF_P) M = dbs.ps := by
    have hsp := memSlice_append st.mem (buf + OFF_P) M (24 - M)
    rw [show M + (24 - M) = 24 by omega, hps] at hsp
    have := congrArg (List.take M) hsp
    rw [List.take_left' (memSlice_length ..)] at this
    exact this.symm
  have hmus_slice : memSlice st.mem (buf + OFF_MU) (M + 1) = dbs.mus := by
    have hsp := memSlice_append st.mem (buf + OFF_MU) (M + 1) (25 - (M + 1))
    rw [show (M + 1) + (25 - (M + 1)) = 25 by omega, hmus] at hsp
    have := congrArg (List.take (M + 1)) hsp
    rw [List.take_left' (memSlice_length ..)] at this
    exact this.symm
  have hfixed : buf + 3200 ≤ 2 ^ w := hbuf
  unfold bgStepPick at hrun
  obtain ⟨st1, _, _, ha1, hrest1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vM, hvM, _, rfl, _⟩ := runs_assign_iff.mp ha1
  have hvM_eq : vM = M := by
    have h9 : 9 < 2 ^ w := by omega
    have h9b : buf + 9 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, h9, h9b, ↓reduceIte,
      Option.map_some, Option.some.injEq] at hvM
    rw [← hvM]; exact hmem_hdr 9 (by omega)
  subst hvM_eq
  obtain ⟨st2, _, _, ha2, hrest2, _⟩ := runs_seq_of_noRet rfl hrest1
  obtain ⟨vbk, hvbk, _, rfl, _⟩ := runs_assign_iff.mp ha2
  have hvbk_eq : vbk = bk := by
    have h7 : 7 < 2 ^ w := by omega
    have h7b : buf + 7 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      hregs, argRegs, List.getD_cons_zero, h7, h7b, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hvbk
    rw [← hvbk]; exact hmem_hdr 7 (by omega)
  subst hvbk_eq
  obtain ⟨st3, _, _, ha3, hrest3, _⟩ := runs_seq_of_noRet rfl hrest2
  obtain ⟨vq, hvq, _, rfl, _⟩ := runs_assign_iff.mp ha3
  have hvq_eq : vq = q := by
    have h8 : 8 < 2 ^ w := by omega
    have h8b : buf + 8 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      hregs, argRegs, List.getD_cons_zero, h8, h8b, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hvq
    rw [← hvq]; exact hmem_hdr 8 (by omega)
  subst hvq_eq
  obtain ⟨st4, _, _, hcall, hrest4, _⟩ := runs_seq_of_noRet rfl hrest3
  obtain ⟨vs, body, o1, sb1, k1, hargs, hp, hbody, _, rfl, _⟩ := runs_call_iff.mp hcall
  rw [hpk_proc, Option.some.injEq] at hp; subst hp
  have hvs : vs = [buf + 2289, buf + 2313, buf + 128, buf + 152, buf + 2385, M, bk, q] := by
    simp only [evalArgs, Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
      Function.update_self, hregs, argRegs, List.getD_cons_zero,
      show 2289 < 2 ^ w by omega, show buf + 2289 < 2 ^ w by omega,
      show 2313 < 2 ^ w by omega, show buf + 2313 < 2 ^ w by omega,
      show 128 < 2 ^ w by omega, show buf + 128 < 2 ^ w by omega,
      show 152 < 2 ^ w by omega, show buf + 152 < 2 ^ w by omega,
      show 2385 < 2 ^ w by omega, show buf + 2385 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hargs
    exact hargs.symm
  subst hvs
  have hbk_w2 : bk < 2 ^ w := lt_trans (by omega) Nat.lt_two_pow_self
  have hq_w2 : q < 2 ^ w := by omega
  have hw_start : WordsOk w (startState [buf + 2289, buf + 2313, buf + 128, buf + 152, buf + 2385, M, bk, q]
      st.mem st.pos) :=
    ⟨fun r => by
      simp only [startState]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> omega, hw.2⟩
  have hpk := pickSecParams_tape D (st := startState [buf + 2289, buf + 2313, buf + 128, buf + 152,
      buf + 2385, M, bk, q] st.mem st.pos) rfl hw_start hM1 hbk1 h2bk hq6 h2M
    (by simpa [startState, OFF_P] using hps_slice ▸ hps_lim)
    (by simpa [startState, OFF_MU] using hmus_slice ▸ hmus_lim)
    (by simpa [startState, OFF_P] using hps_slice ▸ hP_lo)
    (by simpa [startState, OFF_P, OFF_MU] using hps_slice ▸ hmus_slice ▸ hmu_val)
    ⟨Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
     Or.inr (by omega), Or.inr (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega)⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ hbody
  dsimp only [startState] at hpk
  -- 3 stores + ret 0
  obtain ⟨st5, _, _, hs1, hrest5, _⟩ := runs_seq_of_noRet rfl hrest4
  obtain ⟨x1, v1, hx1, _, _, rfl, _⟩ := runs_store_iff.mp hs1
  have hx1_eq : x1 = buf + 20 := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2), Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      hregs, argRegs, List.getD_cons_zero, show 20 < 2 ^ w by omega, show buf + 20 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hx1
    exact hx1.symm
  subst hx1_eq
  obtain ⟨st6, _, _, hs2, hrest6, _⟩ := runs_seq_of_noRet rfl hrest5
  obtain ⟨x2, v2, hx2, _, _, rfl, _⟩ := runs_store_iff.mp hs2
  have hx2_eq : x2 = buf + 26 := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2), Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      hregs, argRegs, List.getD_cons_zero, show 26 < 2 ^ w by omega, show buf + 26 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hx2
    exact hx2.symm
  subst hx2_eq
  obtain ⟨st7, _, _, hs3, hret, _⟩ := runs_seq_of_noRet rfl hrest6
  obtain ⟨x3, v3, hx3, _, _, rfl, _⟩ := runs_store_iff.mp hs3
  have hx3_eq : x3 = buf + 15 := by
    simp only [Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 4), Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2), Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      hregs, argRegs, List.getD_cons_zero, show 15 < 2 ^ w by omega, show buf + 15 < 2 ^ w by omega,
      ↓reduceIte, Option.some.injEq] at hx3
    exact hx3.symm
  subst hx3_eq
  obtain ⟨vr, hvr, ho, rfl, _⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
  subst hvr0
  have hwg1_eq : memSlice (Function.update (Function.update (Function.update sb1.mem (buf + 20) v1)
      (buf + 26) v2) (buf + 15) v3) (buf + OFF_WG1) M = memSlice sb1.mem (buf + 2289) M :=
    memSlice_congr fun x hx1 hx2 => by
      unfold OFF_WG1 at hx1 hx2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
  have hwg2_eq : memSlice (Function.update (Function.update (Function.update sb1.mem (buf + 20) v1)
      (buf + 26) v2) (buf + 15) v3) (buf + OFF_WG2) M = memSlice sb1.mem (buf + 2313) M :=
    memSlice_congr fun x hx1 hx2 => by
      unfold OFF_WG2 at hx1 hx2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
  refine ⟨ho, ?_, ?_, ?_⟩
  · dsimp only [pickSecParamsPure] at hpk ⊢; exact hpk.2.1
  · dsimp only [pickSecParamsPure] at hpk ⊢
    rw [hwg1_eq, hpk.2.2.2.2.1, show memSlice st.mem (buf + 128) M = dbs.ps from hps_slice]
  · dsimp only [pickSecParamsPure] at hpk ⊢
    rw [hwg2_eq, hpk.2.2.2.2.2.1, show memSlice st.mem (buf + 128) M = dbs.ps from hps_slice]

/-- Exact-tape characterization of `bgStep`:
- If `ws ≠ 2`: `st'.pos = st.pos` (no random bits read).
- If `ws = 2`: `st'.pos = st.pos + 4 * M * w` and `(wg1', wg2')` have values equal to
  `pickSecParamsPure ω st.pos w bk q M P`. -/
theorem bgStep_tape {w k : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost buf : ℕ} {dbs : DictBigState}
    (hregs : st.regs = argRegs [buf]) (hw : WordsOk w st)
    (hsafe : BgStepSafe w k dbs) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hmem : memSlice st.mem buf (dictMemSize k) = dbs.toList)
    (hrun : Runs w dictProgram ω (bgStep (dictIdx "bgStepIdle") (dictIdx "bgStepCopy")
      (dictIdx "bgStepPick") (dictIdx "bgStepInsert") (dictIdx "bgStepClear")
      (dictIdx "bgStepCommit")) st o st' cost) :
    let ws := dbs.hdr.getD HDR_WSTATE 0
    let M := dbs.hdr.getD HDR_M 0
    let bk := dbs.hdr.getD HDR_BK 0
    let q := dbs.hdr.getD HDR_Q 0
    let P := Nat.ofDigits (2 ^ bk) dbs.ps
    o = .returned 0 ∧
    (if ws = 2 then
      let r := pickSecParamsPure ω st.pos w bk q M P
      st'.pos = r.2.2 ∧
      Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG1) M) = r.1 ∧
      Nat.ofDigits (2 ^ bk) (memSlice st'.mem (buf + OFF_WG2) M) = r.2.1
    else
      st'.pos = st.pos) := by
  have pBg1 : dictBg1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have pBg2 : dictBg2Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hbi_proc : dictProgram.procs[dictIdx "bgStepIdle"]? = some bgStepIdle :=
    pBg1.get (n := "bgStepIdle") (b := fun _ => bgStepIdle) (by simp [dictBg1Mod])
  have hbc_proc : dictProgram.procs[dictIdx "bgStepCopy"]? =
      some (bgStepCopy (dictIdx "bgCopyAlloc")) :=
    pBg1.get (n := "bgStepCopy") (b := fun idx => bgStepCopy (idx "bgCopyAlloc")) (by simp [dictBg1Mod])
  have hbp_proc : dictProgram.procs[dictIdx "bgStepPick"]? =
      some (bgStepPick (dictIdx "pickSecParams")) :=
    pBg2.get (n := "bgStepPick") (b := fun idx => bgStepPick (idx "pickSecParams")) (by simp [dictBg2Mod])
  have hbins_proc : dictProgram.procs[dictIdx "bgStepInsert"]? =
      some (bgStepInsert (dictIdx "bgStepInsertElem") (dictIdx "bgInstallBucket")) :=
    pBg2.get (n := "bgStepInsert") (b := fun idx => bgStepInsert (idx "bgStepInsertElem")
      (idx "bgInstallBucket")) (by simp [dictBg2Mod])
  have hbclr_proc : dictProgram.procs[dictIdx "bgStepClear"]? =
      some (bgStepClear (dictIdx "evalPoolEntrySecSlot")) :=
    pBg2.get (n := "bgStepClear") (b := fun idx => bgStepClear (idx "evalPoolEntrySecSlot"))
      (by simp [dictBg2Mod])
  have hbcom_proc : dictProgram.procs[dictIdx "bgStepCommit"]? =
      some (bgStepCommit (dictIdx "bgCommitQDel") (dictIdx "bgCommitOldClr") (dictIdx "bgCommitFinish")) :=
    pBg2.get (n := "bgStepCommit") (b := fun idx => bgStepCommit (idx "bgCommitQDel")
      (idx "bgCommitOldClr") (idx "bgCommitFinish")) (by simp [dictBg2Mod])
  have hdet0 : isDictDet (dictIdx "bgStepIdle") = true := isDictDet_bgStepIdle
  have hdet1 : isDictDet (dictIdx "bgStepCopy") = true := isDictDet_bgStepCopy
  have hdet3 : isDictDet (dictIdx "bgStepInsert") = true := isDictDet_bgStepInsert
  have hdet4 : isDictDet (dictIdx "bgStepClear") = true := isDictDet_bgStepClear
  have hdet5 : isDictDet (dictIdx "bgStepCommit") = true := isDictDet_bgStepCommit
  have hwf := hsafe.1
  have hk_ge := hsafe.2.1
  have hhv := hsafe.2.2.2.2.2.2.1
  have h3200 : 3200 ≤ dictMemSize k := by unfold K0 at hk_ge; unfold dictMemSize; omega
  have hfixed_w : buf + OFF_FIXED ≤ 2 ^ w := by unfold OFF_FIXED; omega
  -- Extract `hdr`, `pBuf`, `muBuf` slices from `memSlice st.mem buf (dictMemSize k) = dbs.toList`.
  have hlist_in : (heapOfList buf dbs.toList).In st.mem :=
    heapOfList_in_of_memSlice (by rw [dbs.toList_length hk_ge hwf]; exact hmem)
  have hhdr_slice : memSlice st.mem buf 32 = dbs.hdr := by
    have hsp := memSlice_append st.mem buf 32 (dictMemSize k - 32)
    rw [show 32 + (dictMemSize k - 32) = dictMemSize k by omega, hmem] at hsp
    have htk := congrArg (List.take 32) hsp
    rw [List.take_left' (memSlice_length ..)] at htk
    have hdb : dbs.toList.take 32 = dbs.hdr := by
      unfold DictBigState.toList DictBigState.fixedList
      simp only [List.append_assoc, List.take_left' hwf.1]
    rw [hdb] at htk; exact htk.symm
  have hws_mem : st.mem (buf + 15) = dbs.hdr.getD HDR_WSTATE 0 := by
    have h1 := congrArg (fun l => l.getD 15 0) hhdr_slice
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice])] at h1
    simp only [memSlice, List.getElem_ofFn] at h1
    exact h1
  -- Step past the 11 pure assigns at the start of `bgStep`
  unfold bgStep at hrun
  obtain ⟨s1, _, _, h1, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vws, hvws, _, rfl, _⟩ := runs_assign_iff.mp h1
  have hvws_eq : vws = dbs.hdr.getD HDR_WSTATE 0 := by
    have h15 : 15 < 2 ^ w := by omega
    have h15b : buf + 15 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, h15, h15b, ↓reduceIte,
      Option.map_some, Option.some.injEq] at hvws
    rw [← hvws, hws_mem]
  subst hvws_eq
  -- Remaining 10 assigns all leave `mem`, `pos`, `regs 0 = buf`, `regs 1 = ws` unchanged
  have hass10 : ∀ {r : ℕ} {e : Expr} {sa sb : State} {c : ℕ},
      2 ≤ r → Runs w dictProgram ω (.assign r e) sa .normal sb c →
      sb.mem = sa.mem ∧ sb.pos = sa.pos ∧ sb.regs 0 = sa.regs 0 ∧ sb.regs 1 = sa.regs 1 := by
    intro r e sa sb c hgt hr
    obtain ⟨_, _, _, rfl, _⟩ := runs_assign_iff.mp hr
    exact ⟨rfl, rfl, Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
  obtain ⟨s2, _, _, h2, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨s3, _, _, h3, r3, _⟩ := runs_seq_of_noRet rfl r2
  obtain ⟨s4, _, _, h4, r4, _⟩ := runs_seq_of_noRet rfl r3
  obtain ⟨s5, _, _, h5, r5, _⟩ := runs_seq_of_noRet rfl r4
  obtain ⟨s6, _, _, h6, r6, _⟩ := runs_seq_of_noRet rfl r5
  obtain ⟨s7, _, _, h7, r7, _⟩ := runs_seq_of_noRet rfl r6
  obtain ⟨s8, _, _, h8, r8, _⟩ := runs_seq_of_noRet rfl r7
  obtain ⟨s9, _, _, h9, r9, _⟩ := runs_seq_of_noRet rfl r8
  obtain ⟨s10, _, _, h10, r10, _⟩ := runs_seq_of_noRet rfl r9
  obtain ⟨s11, _, _, h11, r11, _⟩ := runs_seq_of_noRet rfl r10
  have hp2 := hass10 (by omega) h2
  have hp3 := hass10 (by omega) h3
  have hp4 := hass10 (by omega) h4
  have hp5 := hass10 (by omega) h5
  have hp6 := hass10 (by omega) h6
  have hp7 := hass10 (by omega) h7
  have hp8 := hass10 (by omega) h8
  have hp9 := hass10 (by omega) h9
  have hp10 := hass10 (by omega) h10
  have hp11 := hass10 (by omega) h11
  have hs11_mem : s11.mem = st.mem :=
    hp11.1.trans (hp10.1.trans (hp9.1.trans (hp8.1.trans (hp7.1.trans (hp6.1.trans
      (hp5.1.trans (hp4.1.trans (hp3.1.trans hp2.1))))))))
  have hs11_pos : s11.pos = st.pos :=
    hp11.2.1.trans (hp10.2.1.trans (hp9.2.1.trans (hp8.2.1.trans (hp7.2.1.trans (hp6.2.1.trans
      (hp5.2.1.trans (hp4.2.1.trans (hp3.2.1.trans hp2.2.1))))))))
  have hs11_r0 : s11.regs 0 = buf := by
    rw [hp11.2.2.1, hp10.2.2.1, hp9.2.2.1, hp8.2.2.1, hp7.2.2.1, hp6.2.2.1, hp5.2.2.1, hp4.2.2.1,
      hp3.2.2.1, hp2.2.2.1]; simp [hregs, argRegs]
  have hs11_r1 : s11.regs 1 = dbs.hdr.getD HDR_WSTATE 0 := by
    rw [hp11.2.2.2, hp10.2.2.2, hp9.2.2.2, hp8.2.2.2, hp7.2.2.2, hp6.2.2.2, hp5.2.2.2, hp4.2.2.2,
      hp3.2.2.2, hp2.2.2.2]; simp
  -- Dispatch on `ws = dbs.hdr.getD HDR_WSTATE 0`
  set ws := dbs.hdr.getD HDR_WSTATE 0
  have hcond_eq : ∀ (sa : State) (n : ℕ), sa.regs 1 = ws → n < 2 ^ w →
      Expr.eval w sa (.bin .eq (.reg 1) (.const n)) = some (if ws = n then 1 else 0) := by
    intro sa n hr1 hn
    have h1 : 1 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, hr1, hn, ↓reduceIte]
    by_cases hwn : ws = n
    · simp [hwn, h1]
    · simp [hwn, Nat.two_pow_pos w]
  by_cases hws2 : ws = 2
  · simp only [hws2, ↓reduceIte]
    -- Skip `if ws == 0`
    rcases runs_seq_iff.mp r11 with ⟨_, _, hc0, _, _⟩ | ⟨sa1, _, _, hc0, r12, _⟩
    · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc0
      rw [hcond_eq s11 0 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
      simp only [hws2, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hbr
      obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc0
      rw [hcond_eq s11 0 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
      simp only [hws2, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hbr
      obtain ⟨_, hsa1, _⟩ := runs_nop_iff.mp hbr
      rw [hsa1] at r12
      -- Skip `if ws == 1`
      rcases runs_seq_iff.mp r12 with ⟨_, _, hc1, _, _⟩ | ⟨sa2, _, _, hc1, r13, _⟩
      · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc1
        rw [hcond_eq s11 1 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
        simp only [hws2, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hbr
        obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
      · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc1
        rw [hcond_eq s11 1 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
        simp only [hws2, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hbr
        obtain ⟨_, hsa2, _⟩ := runs_nop_iff.mp hbr
        rw [hsa2] at r13
        -- Enter `if ws == 2 { u := bp(buf); return 0 }`
        rcases runs_seq_iff.mp r13 with ⟨u, _, hc2, ho, _⟩ | ⟨sa3, _, _, hc2, _, _⟩
        · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc2
          rw [hcond_eq s11 2 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
          simp only [hws2, ↓reduceIte, one_ne_zero] at hbr
          obtain ⟨sb0, _, _, hcall, hret, _⟩ := runs_seq_of_noRet rfl hbr
          obtain ⟨vs, body, ob, sb, kb, ha, hp, hb, _, rfl, _⟩ := runs_call_iff.mp hcall
          rw [hbp_proc, Option.some.injEq] at hp; subst hp
          have hvs : vs = [buf] := by
            simp only [evalArgs, Expr.eval, hs11_r0, Option.some.injEq] at ha; exact ha.symm
          subst hvs
          obtain ⟨vr, hvr, hor, rfl, _⟩ := runs_ret_iff.mp hret
          have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
          subst hvr0; cases hor
          -- Extract `pBuf` and `muBuf` slices from `dbs.toList`
          have hpbuf_slice : memSlice st.mem (buf + OFF_P) 24 = dbs.pBuf := by
            have hto := dbs.toAssn_eq_list hwf buf
            have hAssn : dbs.toAssn buf k (heapOfList buf dbs.toList) 0 := by
              rw [hto]; exact assn_list_heapOfList buf dbs.toList
            have hmul : (Assn.list (buf + OFF_P) dbs.pBuf *
                (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s *
                 Assn.list (buf + OFF_A2) dbs.a2s * Assn.list (buf + OFF_MU) dbs.muBuf *
                 Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
                 Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
                 Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
                 Assn.list (buf + OFF_SCRATCH) dbs.scr * dbs.dynAssn buf k))
                (heapOfList buf dbs.toList) 0 := by
              have heq : dbs.toAssn buf k = Assn.list (buf + OFF_P) dbs.pBuf *
                  (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s *
                   Assn.list (buf + OFF_A2) dbs.a2s * Assn.list (buf + OFF_MU) dbs.muBuf *
                   Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
                   Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
                   Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
                   Assn.list (buf + OFF_SCRATCH) dbs.scr * dbs.dynAssn buf k) := by
                unfold DictBigState.toAssn DictBigState.fixedAssn; ac_rfl
              rwa [← heq]
            have hs := memSlice_of_assn_list_mul hmul hlist_in
            rwa [hwf.2.2.2.1] at hs
          have hmubuf_slice : memSlice st.mem (buf + OFF_MU) 25 = dbs.muBuf := by
            have hto := dbs.toAssn_eq_list hwf buf
            have hAssn : dbs.toAssn buf k (heapOfList buf dbs.toList) 0 := by
              rw [hto]; exact assn_list_heapOfList buf dbs.toList
            have hmul : (Assn.list (buf + OFF_MU) dbs.muBuf *
                (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s *
                 Assn.list (buf + OFF_A2) dbs.a2s * Assn.list (buf + OFF_P) dbs.pBuf *
                 Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
                 Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
                 Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
                 Assn.list (buf + OFF_SCRATCH) dbs.scr * dbs.dynAssn buf k))
                (heapOfList buf dbs.toList) 0 := by
              have heq : dbs.toAssn buf k = Assn.list (buf + OFF_MU) dbs.muBuf *
                  (Assn.list buf dbs.hdr * Assn.list (buf + OFF_A1) dbs.a1s *
                   Assn.list (buf + OFF_A2) dbs.a2s * Assn.list (buf + OFF_P) dbs.pBuf *
                   Assn.list (buf + OFF_H) dbs.hBuf * Assn.list (buf + OFF_HQ) dbs.hqBuf *
                   Assn.list (buf + OFF_WG1) dbs.wg1Buf * Assn.list (buf + OFF_WG2) dbs.wg2Buf *
                   Assn.list (buf + OFF_WOLDG1) dbs.woldg1Buf * Assn.list (buf + OFF_WOLDG2) dbs.woldg2Buf *
                   Assn.list (buf + OFF_SCRATCH) dbs.scr * dbs.dynAssn buf k) := by
                unfold DictBigState.toAssn DictBigState.fixedAssn; ac_rfl
              rwa [← heq]
            have hs := memSlice_of_assn_list_mul hmul hlist_in
            rwa [hwf.2.2.2.2.1] at hs
          have hw_bp : WordsOk w (startState [buf] s11.mem s11.pos) :=
            ⟨fun r => by
              simp only [startState]
              rcases r with _ | r
              · simp; omega
              · simp [Nat.two_pow_pos w],
             by rw [hs11_mem]; exact hw.2⟩
          have hbk2M : dbs.hdr.getD HDR_BK 0 * (2 * dbs.hdr.getD HDR_M 0) < 2 ^ w := by
            have := hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 -- 48 * bk < 2 ^ w
            have hM24 := hhv.2.2.2.2.2.2.1
            have : 2 * dbs.hdr.getD HDR_M 0 ≤ 48 := by omega
            have hmul := Nat.mul_le_mul_left (dbs.hdr.getD HDR_BK 0) this
            linarith
          have hbp := bgStepPick_tape D (st := startState [buf] s11.mem s11.pos) (dbs := dbs)
            rfl hw_bp
            (by rw [startState, hs11_mem]; exact hhdr_slice)
            (by rw [startState, hs11_mem]; exact hpbuf_slice)
            (by rw [startState, hs11_mem]; exact hmubuf_slice)
            ⟨hwf.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩
            (by have := hhv.2.2.2.2.2.1; omega) hhv.2.2.2.2.2.2.1
            hhv.2.2.2.2.2.2.2.2.2.1 hhv.2.2.2.2.2.2.2.2.2.2.1
            hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbk2M
            hhv.2.2.2.2.2.2.2.1 hhv.2.2.2.2.2.2.2.2.1
            hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hhv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hfixed_w hb
          dsimp only [startState] at hbp
          rw [hs11_pos] at hbp
          exact ⟨ho, hbp.2.1, hbp.2.2.1, hbp.2.2.2⟩
        · exfalso
          obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc2
          rw [hcond_eq s11 2 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
          simp only [hws2, ↓reduceIte, one_ne_zero] at hbr
          obtain ⟨_, _, _, _, hret, _⟩ := runs_seq_of_noRet rfl hbr
          obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hret; cases hno
  · -- `ws ≠ 2`: every reachable branch executes ONLY deterministic procedures (`isDictDet = true`),
    -- so `st'.pos = s11.pos = st.pos`, and `o = .returned 0`.
    simp only [hws2, ↓reduceIte]
    -- Helper: `o = .returned 0` comes from `Meets.apply_runs D.hBgStep`!
    -- Even faster: step through the 6 `if`s directly — each taken branch returns `0` and has `isDictDet = true`!
    have hbranch_ret : ∀ {nm : String} {body : Stmt} {args : List Expr} {sa sb : State}
        {ou : Outcome} {c : ℕ},
        isDictDet (dictIdx nm) = true → dictProgram.procs[dictIdx nm]? = some body →
        Runs w dictProgram ω (.seq (.call 12 (dictIdx nm) args) (.ret (.const 0))) sa ou sb c →
        ou = .returned 0 ∧ sb.pos = sa.pos := by
      intro nm body args sa sb ou c hdet hproc hbr
      obtain ⟨sm, _, _, hcall, hret, _⟩ := runs_seq_of_noRet rfl hbr
      obtain ⟨_, _, _, sb0, _, _, hp, hb, _, rfl, _⟩ := runs_call_iff.mp hcall
      rw [hproc, Option.some.injEq] at hp; subst hp
      have hpos : sb0.pos = sa.pos := by
        simpa [startState] using dictProgram_det_pos_eq hdet hproc hb
      obtain ⟨vr, hvr, hor, rfl, _⟩ := runs_ret_iff.mp hret
      have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
      subst hvr0
      exact ⟨hor, hpos⟩
    have hif_step : ∀ {n : ℕ} {nm : String} {body : Stmt} {args : List Expr} {rest : Stmt}
        {sa sb : State} {ou : Outcome} {c : ℕ},
        sa.regs 1 = ws → n < 2 ^ w →
        isDictDet (dictIdx nm) = true → dictProgram.procs[dictIdx nm]? = some body →
        Runs w dictProgram ω (.seq (.cond (.bin .eq (.reg 1) (.const n))
          (.seq (.call 12 (dictIdx nm) args) (.ret (.const 0))) .nop) rest) sa ou sb c →
        (ou = .returned 0 ∧ sb.pos = sa.pos) ∨ ∃ c', Runs w dictProgram ω rest sa ou sb c' := by
      intro n nm body args rest sa sb ou c hr1 hn hdet hproc hr
      rcases runs_seq_iff.mp hr with ⟨u, _, hc, ho, _⟩ | ⟨sm, _, c', hc, hrest, _⟩
      · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc
        rw [hcond_eq sa n hr1 hn, Option.some.injEq] at hv; subst hv
        by_cases hwn : ws = n
        · simp only [hwn, ↓reduceIte, one_ne_zero] at hbr
          have ⟨h0, hp⟩ := hbranch_ret hdet hproc hbr
          left; rw [ho]; exact ⟨by cases h0; rfl, hp⟩
        · simp only [hwn, ↓reduceIte] at hbr
          obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
      · obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc
        rw [hcond_eq sa n hr1 hn, Option.some.injEq] at hv; subst hv
        by_cases hwn : ws = n
        · simp only [hwn, ↓reduceIte, one_ne_zero] at hbr
          exfalso
          have ⟨hno, _⟩ := hbranch_ret hdet hproc hbr; cases hno
        · simp only [hwn, ↓reduceIte] at hbr
          obtain ⟨_, hsm, _⟩ := runs_nop_iff.mp hbr; subst hsm
          right; exact ⟨c', hrest⟩
    rcases hif_step hs11_r1 (by omega) hdet0 hbi_proc r11 with ⟨h0, hp⟩ | ⟨_, r12⟩
    · exact ⟨h0, hp.trans hs11_pos⟩
    rcases hif_step hs11_r1 (by omega) hdet1 hbc_proc r12 with ⟨h0, hp⟩ | ⟨_, r13⟩
    · exact ⟨h0, hp.trans hs11_pos⟩
    -- Skip `if ws == 2` since `ws ≠ 2`
    rcases runs_seq_iff.mp r13 with ⟨_, _, hc2, _, _⟩ | ⟨sm2, _, _, hc2, r14, _⟩
    · exfalso
      obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc2
      rw [hcond_eq s11 2 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
      simp only [hws2, ↓reduceIte] at hbr
      obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    obtain ⟨v, _, hv, hbr, _⟩ := runs_cond_iff.mp hc2
    rw [hcond_eq s11 2 hs11_r1 (by omega), Option.some.injEq] at hv; subst hv
    simp only [hws2, ↓reduceIte] at hbr
    obtain ⟨_, hsm2, _⟩ := runs_nop_iff.mp hbr
    rw [hsm2] at r14
    rcases hif_step hs11_r1 (by omega) hdet3 hbins_proc r14 with ⟨h0, hp⟩ | ⟨_, r15⟩
    · exact ⟨h0, hp.trans hs11_pos⟩
    rcases hif_step hs11_r1 (by omega) hdet4 hbclr_proc r15 with ⟨h0, hp⟩ | ⟨_, r16⟩
    · exact ⟨h0, hp.trans hs11_pos⟩
    -- Final `if ws == 5 { u := bcom(...) }; ret 0`
    obtain ⟨sf, _, _, hc5, hret, _⟩ := runs_seq_of_noRet rfl r16
    obtain ⟨vr, hvr, ho, hsf_eq, _⟩ := runs_ret_iff.mp hret
    have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
    subst hvr0
    have hpos5 : sf.pos = s11.pos :=
      Runs.pos_eq_of_noRandIn dictProgram_det_closed (by simp [stmtNoRandIn, hdet5]) hc5
    exact ⟨ho, by rw [hsf_eq, hpos5, hs11_pos]⟩

/-- Exact-tape characterization of `samplePolyCoeff`. -/
theorem samplePolyCoeff_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost pp pdst ptmp M b logp trials : ℕ}
    (hregs : st.regs = argRegs [pp, pdst, ptmp, M, b, logp, trials])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hb1 : 1 ≤ b) (hbw : b < w) (hlp : logp + 1 ≤ b * M) (hbM : b * M < 2 ^ w)
    (h2w : 2 < 2 ^ w) (htr_w : trials < 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem pp M))
    (hdisj : (pp + M ≤ pdst ∨ pdst + M ≤ pp) ∧ (pp + M ≤ ptmp ∨ ptmp + M ≤ pp) ∧
      (pdst + M ≤ ptmp ∨ ptmp + M ≤ pdst))
    (haddr : pp + M ≤ 2 ^ w ∧ pdst + M ≤ 2 ^ w ∧ ptmp + M ≤ 2 ^ w)
    (hrun : Runs w dictProgram ω (samplePolyCoeff (dictIdx "randBits") (dictIdx "limbsCmp")
      (dictIdx "copy")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem pp M)
    let r := samplePolyCoeffPure ω st.pos w b logp M P trials
    o = .returned (if r.1 then 1 else 0) ∧ st'.pos = r.2.2 ∧
    (r.1 = true → Nat.ofDigits (2 ^ b) (memSlice st'.mem pdst M) = r.2.1) ∧
    (∀ a, (a < pdst ∨ pdst + M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → st'.mem a = st.mem a) := by
  have pRand : dictRandMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have pLim : limbsMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have pArr : arrayMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hrb_proc : dictProgram.procs[dictIdx "randBits"]? = some (randBits (dictIdx "randLimbs")) :=
    pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])
  have hcmp_proc : dictProgram.procs[dictIdx "limbsCmp"]? = some limbsCmp :=
    pLim.get (n := "limbsCmp") (b := fun _ => limbsCmp) (by simp [limbsMod])
  have hcp_proc : dictProgram.procs[dictIdx "copy"]? = some copy :=
    pArr.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod])
  have hcmp_det : isDictDet (dictIdx "limbsCmp") = true := isDictDet_limbsCmp
  have hcp_det : isDictDet (dictIdx "copy") = true := isDictDet_copy
  set ps0 := memSlice st.mem pp M
  set P := Nat.ofDigits (2 ^ b) ps0
  have hps0_len : ps0.length = M := memSlice_length ..
  have hb_w2 : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  have hlp1_w2 : logp + 1 < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  unfold samplePolyCoeff at hrun
  obtain ⟨s1, _, _, ha1, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v1, hv1, _, rfl, _⟩ := runs_assign_iff.mp ha1
  have hv1_0 : v1 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv1; exact hv1.symm
  subst hv1_0
  obtain ⟨s2, _, _, ha2, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨v2, hv2, _, rfl, _⟩ := runs_assign_iff.mp ha2
  have hv2_0 : v2 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv2; exact hv2.symm
  subst hv2_0
  obtain ⟨s3, _, _, hloop, hret, _⟩ := runs_seq_of_noRet rfl r2
  have hloop_inv : ∀ (rem t : ℕ) (sa sb : State) (c : ℕ),
      rem + t = trials → WordsOk w sa →
      sa.regs 0 = pp → sa.regs 1 = pdst → sa.regs 2 = ptmp → sa.regs 3 = M →
      sa.regs 4 = b → sa.regs 5 = logp → sa.regs 6 = trials →
      (sa.regs 7 = 0 ∨ sa.regs 7 = 1) → sa.regs 8 = t →
      memSlice sa.mem pp M = ps0 →
      Runs w dictProgram ω (.loop (.bin .lt (.reg 8) (.reg 6))
        (.seq (.call 9 (dictIdx "randBits") [.reg 2, .reg 3, .reg 4, .bin .add (.reg 5) (.const 1)])
          (.seq (.cond (.bin .eq (.reg 7) (.const 0))
            (.seq (.call 10 (dictIdx "limbsCmp") [.reg 2, .reg 0, .reg 3])
              (.cond (.bin .eq (.reg 10) (.const 0))
                (.seq (.call 9 (dictIdx "copy") [.reg 2, .reg 1, .reg 3]) (.assign 7 (.const 1)))
                .nop)) .nop)
            (.assign 8 (.bin .add (.reg 8) (.const 1)))))) sa .normal sb c →
      let r := samplePolyCoeffPure ω sa.pos w b logp M P rem
      sb.pos = r.2.2 ∧
      sb.regs 7 = (if sa.regs 7 = 0 then (if r.1 then 1 else 0) else 1) ∧
      (sa.regs 7 = 0 → r.1 = true → Nat.ofDigits (2 ^ b) (memSlice sb.mem pdst M) = r.2.1) ∧
      (sa.regs 7 = 1 → memSlice sb.mem pdst M = memSlice sa.mem pdst M) ∧
      (∀ a, (a < pdst ∨ pdst + M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → sb.mem a = sa.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro t sa sb c hrt _ _ _ _ _ _ _ r6 r7 r8 _ hlr
      rcases runs_loop_iff.mp hlr with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, _, _, _, hev, hv, _, _, _⟩
      · refine ⟨rfl, ?_, fun _ h => by simp [samplePolyCoeffPure] at h, fun _ => rfl, fun _ _ _ => rfl⟩
        rcases r7 with h7 | h7 <;> simp [samplePolyCoeffPure, h7]
      · cases hno
      · exfalso
        simp only [Expr.eval, BinOp.eval, r8, r6] at hev
        by_cases hlt : t < trials
        · omega
        · simp [hlt, Nat.two_pow_pos w] at hev; exact hv hev.symm
    | succ rem ih =>
      intro t sa sb c hrt hw_sa r0 r1 r2 r3 r4 r5 r6 r7 r8 hps_sa hlr
      rcases runs_loop_iff.mp hlr with ⟨hev, _, _, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨_, s1', _, _, _, _, hbody, htail, _⟩
      · exfalso
        simp only [Expr.eval, BinOp.eval, r8, r6] at hev
        have hlt : t < trials := by omega
        simp [hlt, h1w] at hev
      · cases hno
      · -- 1. `randBits(ptmp, M, b, logp + 1)`
        have hw_s1' : WordsOk w s1' := (Runs.wordsOk hbody hw_sa).1
        obtain ⟨sa1, _, _, hc1, hrest1, _⟩ := runs_seq_of_noRet rfl hbody
        obtain ⟨vs1, body1, o1, sb1, k1, ha1, hp1, hbod1, _, rfl, _⟩ := runs_call_iff.mp hc1
        rw [hrb_proc, Option.some.injEq] at hp1; subst hp1
        have hvs1 : vs1 = [ptmp, M, b, logp + 1] := by
          simp only [evalArgs, Expr.eval, BinOp.eval, r2, r3, r4, r5, h1w, hlp1_w2, ↓reduceIte,
            Option.some.injEq] at ha1
          exact ha1.symm
        subst hvs1
        have hrb := randBits_tape (st := startState [ptmp, M, b, logp + 1] sa.mem sa.pos)
          rfl hb1 hbw hlp hbod1
        dsimp only [startState] at hrb
        have hw_sb1 : WordsOk w sb1 := by
          have hw_st1 : WordsOk w (startState [ptmp, M, b, logp + 1] sa.mem sa.pos) :=
            ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | r <;> simp <;> omega,
             hw_sa.2⟩
          exact (Runs.wordsOk hbod1 hw_st1).1
        have hps_sb1 : memSlice sb1.mem pp M = ps0 := by
          rw [← hps_sa]
          exact memSlice_congr fun x hx1 hx2 => hrb.2.2.2 x (by rcases hdisj.2.1 with h | h <;> omega)
        have hdst_sb1 : memSlice sb1.mem pdst M = memSlice sa.mem pdst M :=
          memSlice_congr fun x hx1 hx2 => hrb.2.2.2 x (by rcases hdisj.2.2 with h | h <;> omega)
        -- 2. `if ok == 0 { ... }; t := t + 1`
        obtain ⟨sa2, _, _, hif, hinc, _⟩ := runs_seq_of_noRet rfl hrest1
        obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hif
        have hvc_eq : vc = if sa.regs 7 = 0 then 1 else 0 := by
          simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
            Nat.two_pow_pos w, ↓reduceIte] at hvc
          by_cases h0 : sa.regs 7 = 0 <;> simp [h0, h1w, Nat.two_pow_pos w] at hvc ⊢ <;> exact hvc.symm
        subst hvc_eq
        rcases r7 with h7z | h7o
        · -- Case `ok = 0`
          simp only [h7z, ↓reduceIte, one_ne_zero] at hbr
          obtain ⟨sb2_s, _, _, hcmp_c, hif_c, _⟩ := runs_seq_of_noRet rfl hbr
          obtain ⟨vs2, body2, o2, sb2, k2, ha2, hp2, hbod2, _, rfl, _⟩ := runs_call_iff.mp hcmp_c
          rw [hcmp_proc, Option.some.injEq] at hp2; subst hp2
          have hvs2 : vs2 = [ptmp, pp, M] := by
            simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (2 : ℕ) ≠ 9),
              Function.update_of_ne (by decide : (0 : ℕ) ≠ 9),
              Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), r2, r0, r3, Option.some.injEq] at ha2
            exact ha2.symm
          subst hvs2
          have hcmp_pos : sb2.pos = sb1.pos := by
            simpa [startState] using dictProgram_det_pos_eq hcmp_det hcmp_proc hbod2
          set xs := randBitsList ω sa.pos w b M (logp + 1)
          have hxs_len : xs.length = M := randBitsList_length ..
          have hd_cmp : (heapOfList ptmp xs).Disjoint (heapOfList pp ps0) :=
            heapOfList_disjoint (by simp [hxs_len, hps0_len]; exact hdisj.2.1.symm)
          have hcmp_in : ((heapOfList ptmp xs).union (heapOfList pp ps0)).In sb1.mem :=
            (Heap.in_union hd_cmp).mpr
              ⟨heapOfList_in_of_memSlice (by rw [hxs_len]; exact hrb.2.2.1),
               heapOfList_in_of_memSlice (by rw [hps0_len]; exact hps_sb1)⟩
          have hcmp_ok : ((heapOfList ptmp xs).union (heapOfList pp ps0)).AddrOk w :=
            Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by rw [hxs_len]; omega),
              heapOfList_addrOk (by rw [hps0_len]; omega)⟩
          have hcmp_pre : (limbsCmpSpec.withCost fun x _ => D.K_cmp * (x.2.1.length + 1)).pre
              (b, xs, ps0) [ptmp, pp, M] ((heapOfList ptmp xs).union (heapOfList pp ps0))
              ((D.K_cmp * (M + 1) : ℕ) : ℤ) := by
            simp only [Spec.withCost, limbsCmpSpec]
            refine ⟨_, Heap.empty, 0, ((D.K_cmp * (M + 1) : ℕ) : ℤ), Heap.disjoint_empty_right _,
              (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, by rw [hxs_len]⟩⟩
            simp only [Assn.iSup_apply]
            refine ⟨ptmp, pp, ?_⟩
            have hmul : (⌜[ptmp, pp, M] = [ptmp, pp, xs.length] ∧ ps0.length = xs.length ∧
                Limbs b xs ∧ Limbs b ps0 ∧ 1 ≤ b⌝ *
                (Assn.list ptmp xs * Assn.list pp ps0))
                ((heapOfList ptmp xs).union (heapOfList pp ps0)) 0 :=
              Assn.pure_mul_apply.mpr ⟨⟨by rw [hxs_len], by rw [hxs_len, hps0_len],
                randBitsList_limbs hb1, hps_lim, hb1⟩,
                ⟨_, _, 0, 0, hd_cmp, rfl, rfl, assn_list_heapOfList ptmp xs, assn_list_heapOfList pp ps0⟩⟩
            simpa only [mul_assoc] using hmul
          have hw_st2 : WordsOk w (startState [ptmp, pp, M] sb1.mem sb1.pos) :=
            ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | r <;> simp <;> omega,
             hw_sb1.2⟩
          obtain ⟨⟨hc', cc', hqc', hinc', _, _, hsame_c⟩, hw_sb2⟩ :=
            Meets.apply_runs D.hCmp hcmp_proc (st := startState [ptmp, pp, M] sb1.mem sb1.pos)
              rfl hcmp_pre hcmp_in hcmp_ok hw_st2 hbod2
          obtain ⟨hca, _, cca, _, _, rfl, _, hpostc, _⟩ := hqc'
          simp only [Spec.withCost, limbsCmpSpec, Assn.iSup_apply] at hpostc
          obtain ⟨cp1, cp2, hpostc⟩ := hpostc
          simp only [mul_assoc] at hpostc
          obtain ⟨⟨hargs_c, ho2_eq⟩, hlist_c⟩ := Assn.pure_mul_apply.mp hpostc
          simp only [List.cons.injEq, and_true] at hargs_c
          rw [← hargs_c.1, ← hargs_c.2.1] at hlist_c
          have hsb2_mem : sb2.mem = sb1.mem := by
            funext a
            by_cases ha_pt : ptmp ≤ a ∧ a < ptmp + M
            · have hs := memSlice_of_assn_list_mul hlist_c hinc'.of_union_left
              rw [hxs_len] at hs
              have h1 := congrArg (fun l => l.getD (a - ptmp) 0) (hs.trans hrb.2.2.1.symm)
              rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
                  List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
              simp only [memSlice, List.getElem_ofFn, show ptmp + (a - ptmp) = a by omega] at h1
              exact h1
            · by_cases ha_pp : pp ≤ a ∧ a < pp + M
              · have hmul : (Assn.list pp ps0 * Assn.list ptmp xs) hca cca := by
                  rw [mul_comm]; exact hlist_c
                have hs := memSlice_of_assn_list_mul hmul hinc'.of_union_left
                rw [hps0_len] at hs
                have h1 := congrArg (fun l => l.getD (a - pp) 0) (hs.trans hps_sb1.symm)
                rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
                    List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
                simp only [memSlice, List.getElem_ofFn, show pp + (a - pp) = a by omega] at h1
                exact h1
              · apply hsame_c a
                simp only [Heap.union_eq_none, heapOfList, hxs_len, hps0_len]
                exact ⟨by simp [ha_pt], by simp [ha_pp]⟩
          -- Evaluate `if c == 0`
          obtain ⟨vcc, _, hvcc, hbrc, _⟩ := runs_cond_iff.mp hif_c
          have hvcc_eq : vcc = if o2.value = 0 then 1 else 0 := by
            simp only [Expr.eval, BinOp.eval, Function.update_self, Nat.two_pow_pos w, ↓reduceIte] at hvcc
            by_cases h0 : o2.value = 0 <;> simp [h0, h1w, Nat.two_pow_pos w] at hvcc ⊢ <;> exact hvcc.symm
          subst hvcc_eq
          have hv_eq : Nat.ofDigits (2 ^ b) xs = randBitsVal ω sa.pos w b M (logp + 1) :=
            ofDigits_randBitsList hb1 hlp
          have ho2_iff : o2.value = 0 ↔ randBitsVal ω sa.pos w b M (logp + 1) < P := by
            rw [ho2_eq, hv_eq]; unfold cmpCode
            change (if randBitsVal ω sa.pos w b M (logp + 1) < P then 0
              else if randBitsVal ω sa.pos w b M (logp + 1) = P then 1 else 2) = 0 ↔ _
            by_cases hlt : randBitsVal ω sa.pos w b M (logp + 1) < P
            · simp [hlt]
            · simp only [hlt, ↓reduceIte, iff_false]; split_ifs <;> decide
          dsimp only [samplePolyCoeffPure]
          by_cases hvlt : randBitsVal ω sa.pos w b M (logp + 1) < P
          · have ho2z : o2.value = 0 := ho2_iff.mpr hvlt
            simp only [ho2z, ↓reduceIte, one_ne_zero] at hbrc
            obtain ⟨sa_cp, _, _, hcp_c, hset1, _⟩ := runs_seq_of_noRet rfl hbrc
            obtain ⟨vs3, body3, o3, sb3, k3, ha3, hp3, hbod3, _, rfl, _⟩ := runs_call_iff.mp hcp_c
            rw [hcp_proc, Option.some.injEq] at hp3; subst hp3
            have hvs3 : vs3 = [ptmp, pdst, M] := by
              simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (2 : ℕ) ≠ 10),
                Function.update_of_ne (by decide : (2 : ℕ) ≠ 9),
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 10),
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 9),
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 10),
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), r2, r1, r3, Option.some.injEq] at ha3
              exact ha3.symm
            subst hvs3
            have hcp_pos : sb3.pos = sb2.pos := by
              simpa [startState] using dictProgram_det_pos_eq hcp_det hcp_proc hbod3
            set ds0 := memSlice sb2.mem pdst M
            have hds0_len : ds0.length = M := memSlice_length ..
            have hd_cp : (heapOfList ptmp xs).Disjoint (heapOfList pdst ds0) :=
              heapOfList_disjoint (by simp [hxs_len, hds0_len]; exact hdisj.2.2.symm)
            have hcp_in : ((heapOfList ptmp xs).union (heapOfList pdst ds0)).In sb2.mem :=
              (Heap.in_union hd_cp).mpr
                ⟨heapOfList_in_of_memSlice (by rw [hxs_len, hsb2_mem]; exact hrb.2.2.1),
                 heapOfList_in_self sb2.mem pdst M⟩
            have hcp_ok : ((heapOfList ptmp xs).union (heapOfList pdst ds0)).AddrOk w :=
              Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by rw [hxs_len]; omega),
                heapOfList_addrOk (by rw [hds0_len]; omega)⟩
            have hcp_pre : ((copySpec w).withCost fun x _ => D.K_copy * (x.1.length + 1)).pre
                (xs, ds0) [ptmp, pdst, M] ((heapOfList ptmp xs).union (heapOfList pdst ds0))
                ((D.K_copy * (M + 1) : ℕ) : ℤ) := by
              simp only [Spec.withCost, copySpec]
              refine ⟨_, Heap.empty, 0, ((D.K_copy * (M + 1) : ℕ) : ℤ), Heap.disjoint_empty_right _,
                (Heap.union_empty _).symm, (zero_add _).symm, ?_, ⟨rfl, by rw [hxs_len]⟩⟩
              simp only [Assn.iSup_apply]
              refine ⟨ptmp, pdst, ?_⟩
              have hmul : (⌜[ptmp, pdst, M] = [ptmp, pdst, xs.length] ∧ ds0.length = xs.length ∧ 1 < 2 ^ w⌝ *
                  (Assn.list ptmp xs * Assn.list pdst ds0))
                  ((heapOfList ptmp xs).union (heapOfList pdst ds0)) 0 :=
                Assn.pure_mul_apply.mpr ⟨⟨by rw [hxs_len], by rw [hxs_len, hds0_len], h1w⟩,
                  ⟨_, _, 0, 0, hd_cp, rfl, rfl, assn_list_heapOfList ptmp xs, assn_list_heapOfList pdst ds0⟩⟩
              simpa only [mul_assoc] using hmul
            have hw_st3 : WordsOk w (startState [ptmp, pdst, M] sb2.mem sb2.pos) :=
              ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | r <;> simp <;> omega,
               hw_sb2.2⟩
            obtain ⟨⟨hp', cp', hqp', hinp', _, _, hsame_p⟩, hw_sb3⟩ :=
              Meets.apply_runs D.hCopy hcp_proc (st := startState [ptmp, pdst, M] sb2.mem sb2.pos)
                rfl hcp_pre hcp_in hcp_ok hw_st3 hbod3
            obtain ⟨hpa, _, cpa, _, _, rfl, _, hpostp, _⟩ := hqp'
            simp only [Spec.withCost, copySpec, Assn.iSup_apply] at hpostp
            obtain ⟨kp1, kp2, hpostp⟩ := hpostp
            simp only [mul_assoc] at hpostp
            obtain ⟨⟨hargs_p, _⟩, hlist_p⟩ := Assn.pure_mul_apply.mp hpostp
            simp only [List.cons.injEq, and_true] at hargs_p
            rw [← hargs_p.1, ← hargs_p.2.1] at hlist_p
            have hdst_sb3 : memSlice sb3.mem pdst M = xs := by
              have hmul : (Assn.list pdst xs * Assn.list ptmp xs) hpa cpa := by
                rw [mul_comm]; exact hlist_p
              have hs := memSlice_of_assn_list_mul hmul hinp'.of_union_left
              rwa [hxs_len] at hs
            have hcp_out : ∀ a, (a < pdst ∨ pdst + M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) →
                sb3.mem a = sb2.mem a := fun a ha1 ha2 => hsame_p a (by
              simp only [Heap.union_eq_none, heapOfList, hxs_len, hds0_len]
              exact ⟨by simp [show ¬ (ptmp ≤ a ∧ a < ptmp + M) by omega],
                     by simp [show ¬ (pdst ≤ a ∧ a < pdst + M) by omega]⟩)
            obtain ⟨v7, hv7, _, rfl, _⟩ := runs_assign_iff.mp hset1
            have hv7_1 : v7 = 1 := by simp [Expr.eval, h1w] at hv7; exact hv7.symm
            subst hv7_1
            obtain ⟨vt, hvt, _, rfl, _⟩ := runs_assign_iff.mp hinc
            have hvt_eq : vt = t + 1 := by
              have ht1 : t + 1 < 2 ^ w := by omega
              simp only [Expr.eval, BinOp.eval,
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 7),
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 9),
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
                r8, h1w, ht1, ↓reduceIte, Option.some.injEq] at hvt
              exact hvt.symm
            subst hvt_eq
            have hps_sb3 : memSlice sb3.mem pp M = ps0 := by
              rw [← hps_sb1, ← hsb2_mem]
              exact memSlice_congr fun x hx1 hx2 => hcp_out x
                (by rcases hdisj.1 with h | h <;> omega) (by rcases hdisj.2.1 with h | h <;> omega)
            have hih := ih (t + 1) _ sb _ (by omega) hw_s1'
              (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3])
              (by simp [r4]) (by simp [r5]) (by simp [r6]) (Or.inr (by simp)) (by simp) hps_sb3 htail
            simp only [hvlt, ↓reduceIte]
            have hpos_step : sb3.pos = sa.pos + M * w := by rw [hcp_pos, hcmp_pos, hrb.2.1]
            have hpos_pure : ∀ n p0, (samplePolyCoeffPure ω p0 w b logp M P n).2.2 = p0 + n * M * w := by
              intro n; induction n with
              | zero => intro p0; simp [samplePolyCoeffPure]
              | succ n ihn =>
                intro p0; simp only [samplePolyCoeffPure]
                split_ifs
                · rfl
                · rw [ihn]; ring
            refine ⟨by rw [hih.1, hpos_pure, hpos_step]; ring,
              by rw [hih.2.1]; simp,
              fun _ _ => by rw [hih.2.2.2.1 (by simp), hdst_sb3, hv_eq],
              fun h => by omega,
              fun a ha1 ha2 => by
                rw [hih.2.2.2.2 a ha1 ha2]
                dsimp only
                rw [hcp_out a ha1 ha2, hsb2_mem, hrb.2.2.2 a ha2]⟩
          · -- `¬ randBitsVal < P`: `o2.value ≠ 0`, skip copy
            have ho2nz : o2.value ≠ 0 := fun h => hvlt (ho2_iff.mp h)
            simp only [ho2nz, ↓reduceIte] at hbrc
            obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbrc
            obtain ⟨vt, hvt, _, rfl, _⟩ := runs_assign_iff.mp hinc
            have hvt_eq : vt = t + 1 := by
              have ht1 : t + 1 < 2 ^ w := by omega
              simp only [Expr.eval, BinOp.eval,
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 9),
                r8, h1w, ht1, ↓reduceIte, Option.some.injEq] at hvt
              exact hvt.symm
            subst hvt_eq
            have hps_sb2 : memSlice sb2.mem pp M = ps0 := by rw [hsb2_mem]; exact hps_sb1
            have hih := ih (t + 1) _ sb _ (by omega) hw_s1'
              (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3])
              (by simp [r4]) (by simp [r5]) (by simp [r6]) (Or.inl (by simp [h7z])) (by simp) hps_sb2 htail
            have hpos_step : sb2.pos = sa.pos + M * w := by rw [hcmp_pos, hrb.2.1]
            simp only [hvlt, ↓reduceIte]
            dsimp only at hih
            rw [hpos_step] at hih
            refine ⟨hih.1, by rw [hih.2.1]; simp [h7z],
              fun _ hok => hih.2.2.1 (by simp [h7z]) hok,
              fun h => by omega,
              fun a ha1 ha2 => by
                rw [hih.2.2.2.2 a ha1 ha2, hsb2_mem, hrb.2.2.2 a ha2]⟩
        · -- Case `ok = 1`: skip `if ok == 0`
          simp only [h7o, one_ne_zero, ↓reduceIte] at hbr
          obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr
          obtain ⟨vt, hvt, _, rfl, _⟩ := runs_assign_iff.mp hinc
          have hvt_eq : vt = t + 1 := by
            have ht1 : t + 1 < 2 ^ w := by omega
            simp only [Expr.eval, BinOp.eval,
              Function.update_of_ne (by decide : (8 : ℕ) ≠ 9),
              r8, h1w, ht1, ↓reduceIte, Option.some.injEq] at hvt
            exact hvt.symm
          subst hvt_eq
          have hih := ih (t + 1) _ sb _ (by omega) hw_s1'
            (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3])
            (by simp [r4]) (by simp [r5]) (by simp [r6]) (Or.inr (by simp [h7o])) (by simp) hps_sb1 htail
          have hpos_pure : ∀ n p0, (samplePolyCoeffPure ω p0 w b logp M P n).2.2 = p0 + n * M * w := by
            intro n; induction n with
            | zero => intro p0; simp [samplePolyCoeffPure]
            | succ n ihn =>
              intro p0; simp only [samplePolyCoeffPure]
              split_ifs
              · rfl
              · rw [ihn]; ring
          refine ⟨by rw [hih.1, hpos_pure, hpos_pure, hrb.2.1]; ring,
            by rw [hih.2.1]; simp [h7o],
            fun h => by omega,
            fun _ => by rw [hih.2.2.2.1 (by simp [h7o])]; exact hdst_sb1,
            fun a ha1 ha2 => by rw [hih.2.2.2.2 a ha1 ha2]; exact hrb.2.2.2 a ha2⟩
  have hw_s2 : WordsOk w { mem := st.mem, regs := Function.update (Function.update st.regs 7 0) 8 0, pos := st.pos } :=
    ⟨fun r => by
      dsimp only
      by_cases h8 : r = 8
      · subst h8; simp [Nat.two_pow_pos w]
      · rw [Function.update_of_ne h8]
        by_cases h7 : r = 7
        · subst h7; simp [Nat.two_pow_pos w]
        · rw [Function.update_of_ne h7]; exact hw.1 r,
     hw.2⟩
  have hl := hloop_inv trials 0 _ s3 _ (by omega) hw_s2
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (Or.inl (by simp)) (by simp) rfl hloop
  obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret
  have hvr_eq : vr = s3.regs 7 := by simp [Expr.eval] at hvr; exact hvr.symm
  subst hvr_eq
  dsimp only at hl
  simp only [Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), Function.update_self] at hl
  have hret7 : s3.regs 7 = if (samplePolyCoeffPure ω st.pos w b logp M P trials).1 then 1 else 0 := by
    simpa using hl.2.1
  rw [hst_eq]
  exact ⟨by rw [ho, hret7], hl.1, hl.2.2.1 trivial, hl.2.2.2.2⟩

/-- Exact-tape characterization of `samplePolyCoeffs`. -/
theorem samplePolyCoeffs_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost pp pcoeffs ptmp d M b logp trials : ℕ}
    (hregs : st.regs = argRegs [pp, pcoeffs, ptmp, d, M, b, logp, trials])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hb1 : 1 ≤ b) (hbw : b < w) (hlp : logp + 1 ≤ b * M) (hbM : b * M < 2 ^ w)
    (h2w : 2 < 2 ^ w) (htr_w : trials < 2 ^ w) (hd_w : d < 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem pp M))
    (hdisj : (pp + M ≤ pcoeffs ∨ pcoeffs + d * M ≤ pp) ∧
      (pp + M ≤ ptmp ∨ ptmp + M ≤ pp) ∧
      (pcoeffs + d * M ≤ ptmp ∨ ptmp + M ≤ pcoeffs))
    (haddr : pp + M ≤ 2 ^ w ∧ pcoeffs + d * M ≤ 2 ^ w ∧ ptmp + M ≤ 2 ^ w)
    (hrun : Runs w dictProgram ω (samplePolyCoeffs (dictIdx "samplePolyCoeff")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem pp M)
    let r := samplePolyCoeffsPure ω st.pos w b logp M P trials d
    o = .returned (if r.1 then 1 else 0) ∧ st'.pos = r.2.2 ∧
    (r.1 = true →
      (listChunks (memSlice st'.mem pcoeffs (d * M)) d M).map (Nat.ofDigits (2 ^ b)) = r.2.1) ∧
    (∀ a, (a < pcoeffs ∨ pcoeffs + d * M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → st'.mem a = st.mem a) := by
  have pCr : dictCreateMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by simp [dictModules])
  have hsc_proc : dictProgram.procs[dictIdx "samplePolyCoeff"]? =
      some (samplePolyCoeff (dictIdx "randBits") (dictIdx "limbsCmp") (dictIdx "copy")) :=
    pCr.get (n := "samplePolyCoeff") (b := fun idx => samplePolyCoeff (idx "randBits")
      (idx "limbsCmp") (idx "copy")) (by simp [dictCreateMod])
  set ps0 := memSlice st.mem pp M
  set P := Nat.ofDigits (2 ^ b) ps0
  have h1w : 1 < 2 ^ w := by omega
  have hb_w2 : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  unfold samplePolyCoeffs at hrun
  obtain ⟨s1, _, _, ha1, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v1, hv1, _, rfl, _⟩ := runs_assign_iff.mp ha1
  have hv1_1 : v1 = 1 := by simp [Expr.eval, h1w] at hv1; exact hv1.symm
  subst hv1_1
  obtain ⟨s2, _, _, ha2, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨v2, hv2, _, rfl, _⟩ := runs_assign_iff.mp ha2
  have hv2_0 : v2 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv2; exact hv2.symm
  subst hv2_0
  obtain ⟨s3, _, _, hloop, hret, _⟩ := runs_seq_of_noRet rfl r2
  have hloop_inv : ∀ (rem j : ℕ) (sa sb : State) (c : ℕ),
      rem + j = d → WordsOk w sa →
      sa.regs 0 = pp → sa.regs 1 = pcoeffs → sa.regs 2 = ptmp → sa.regs 3 = d →
      sa.regs 4 = M → sa.regs 5 = b → sa.regs 6 = logp → sa.regs 7 = trials →
      (sa.regs 8 = 0 ∨ sa.regs 8 = 1) → sa.regs 9 = j →
      memSlice sa.mem pp M = ps0 →
      Runs w dictProgram ω (.loop (.bin .lt (.reg 9) (.reg 3))
        (.seq (.call 10 (dictIdx "samplePolyCoeff")
          [.reg 0, .bin .add (.reg 1) (.bin .mul (.reg 9) (.reg 4)), .reg 2, .reg 4, .reg 5, .reg 6, .reg 7])
          (.seq (.cond (.bin .eq (.reg 10) (.const 0)) (.assign 8 (.const 0)) .nop)
            (.assign 9 (.bin .add (.reg 9) (.const 1)))))) sa .normal sb c →
      let r := samplePolyCoeffsPure ω sa.pos w b logp M P trials rem
      sb.pos = r.2.2 ∧
      sb.regs 8 = (if sa.regs 8 = 1 ∧ r.1 = true then 1 else 0) ∧
      (r.1 = true →
        (listChunks (memSlice sb.mem (pcoeffs + j * M) (rem * M)) rem M).map (Nat.ofDigits (2 ^ b)) = r.2.1) ∧
      (∀ a, (a < pcoeffs + j * M ∨ pcoeffs + d * M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → sb.mem a = sa.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro j sa sb c hjd _ _ _ _ r3 _ _ _ _ r8 r9 _ hlr
      rcases runs_loop_iff.mp hlr with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, _, _, _, hev, hv, _, _, _⟩
      · refine ⟨rfl, ?_, fun _ => rfl, fun _ _ _ => rfl⟩
        rcases r8 with h8 | h8 <;> simp [samplePolyCoeffsPure, h8]
      · cases hno
      · exfalso
        simp only [Expr.eval, BinOp.eval, r9, r3] at hev
        have hlt : ¬ j < d := by omega
        simp [hlt, Nat.two_pow_pos w] at hev; exact hv hev.symm
    | succ rem ih =>
      intro j sa sb c hjd hw_sa r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 hps_sa hlr
      rcases runs_loop_iff.mp hlr with ⟨hev, _, _, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨_, s1', _, _, _, _, hbody, htail, _⟩
      · exfalso
        simp only [Expr.eval, BinOp.eval, r9, r3] at hev
        have hlt : j < d := by omega
        simp [hlt, h1w] at hev
      · cases hno
      · have hw_s1' : WordsOk w s1' := (Runs.wordsOk hbody hw_sa).1
        obtain ⟨sa1, _, _, hc1, hb1_rest, _⟩ := runs_seq_of_noRet rfl hbody
        obtain ⟨vs1, body1, o1, sb1, k1, ha1, hp1, hbod1, _, rfl, _⟩ := runs_call_iff.mp hc1
        rw [hsc_proc, Option.some.injEq] at hp1; subst hp1
        have hjM_le : j * M + M ≤ d * M := by
          have := Nat.mul_le_mul_right M (show j + 1 ≤ d by omega)
          rwa [Nat.add_mul, one_mul] at this
        have hjM_lt : j * M < 2 ^ w := by omega
        have hpcj_lt : pcoeffs + j * M < 2 ^ w := by omega
        have hvs1 : vs1 = [pp, pcoeffs + j * M, ptmp, M, b, logp, trials] := by
          simp only [evalArgs, Expr.eval, BinOp.eval, r0, r1, r2, r4, r5, r6, r7, r9,
            hjM_lt, hpcj_lt, ↓reduceIte, Option.some.injEq] at ha1
          exact ha1.symm
        subst hvs1
        have hw_st1 : WordsOk w (startState [pp, pcoeffs + j * M, ptmp, M, b, logp, trials] sa.mem sa.pos) :=
          ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> omega,
           hw_sa.2⟩
        have hsc := samplePolyCoeff_tape D (st := startState [pp, pcoeffs + j * M, ptmp, M, b, logp, trials]
            sa.mem sa.pos) rfl hw_st1 hM1 hb1 hbw hlp hbM h2w htr_w
          (by simpa [startState, hps_sa] using hps_lim)
          ⟨by rcases hdisj.1 with h | h; exact Or.inl (by omega); exact Or.inr (by omega),
           hdisj.2.1,
           by rcases hdisj.2.2 with h | h; exact Or.inl (by omega); exact Or.inr (by omega)⟩
          ⟨haddr.1, by omega, haddr.2.2⟩ hbod1
        dsimp only [startState] at hsc
        rw [hps_sa] at hsc
        -- `if ok == 0 { allOk := 0 }; j := j + 1`
        obtain ⟨sa2, _, _, hif, hinc, _⟩ := runs_seq_of_noRet rfl hb1_rest
        obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hif
        have ho1_val : o1.value = if (samplePolyCoeffPure ω sa.pos w b logp M P trials).1 then 1 else 0 := by
          rw [hsc.1]; rfl
        have hvc_eq : vc = if o1.value = 0 then 1 else 0 := by
          simp only [Expr.eval, BinOp.eval, Function.update_self, Nat.two_pow_pos w, ↓reduceIte] at hvc
          by_cases h0 : o1.value = 0 <;> simp [h0, h1w, Nat.two_pow_pos w] at hvc ⊢ <;> exact hvc.symm
        subst hvc_eq
        have hps_sb1 : memSlice sb1.mem pp M = ps0 := by
          rw [← hps_sa]
          exact memSlice_congr fun x hx1 hx2 => hsc.2.2.2 x
            (by rcases hdisj.1 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
            (by rcases hdisj.2.1 with h | h <;> omega)
        have hstep_after : ∀ (okNext : ℕ) (hok_or : okNext = 0 ∨ okNext = 1)
            (hok_eq : okNext = if sa.regs 8 = 1 ∧ (samplePolyCoeffPure ω sa.pos w b logp M P trials).1 = true then 1 else 0),
            sa2.mem = sb1.mem → sa2.pos = sb1.pos →
            sa2.regs 0 = pp → sa2.regs 1 = pcoeffs → sa2.regs 2 = ptmp → sa2.regs 3 = d →
            sa2.regs 4 = M → sa2.regs 5 = b → sa2.regs 6 = logp → sa2.regs 7 = trials →
            sa2.regs 8 = okNext → sa2.regs 9 = j →
            let r := samplePolyCoeffsPure ω sa.pos w b logp M P trials (rem + 1)
            sb.pos = r.2.2 ∧
            sb.regs 8 = (if sa.regs 8 = 1 ∧ r.1 = true then 1 else 0) ∧
            (r.1 = true →
              (listChunks (memSlice sb.mem (pcoeffs + j * M) ((rem + 1) * M)) (rem + 1) M).map
                (Nat.ofDigits (2 ^ b)) = r.2.1) ∧
            (∀ a, (a < pcoeffs + j * M ∨ pcoeffs + d * M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) →
              sb.mem a = sa.mem a) := by
          intro okNext hok_or hok_eq hmem2 hpos2 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
          obtain ⟨vj, hvj, _, rfl, _⟩ := runs_assign_iff.mp hinc
          have hvj_eq : vj = j + 1 := by
            have hj1 : j + 1 < 2 ^ w := by omega
            simp only [Expr.eval, BinOp.eval, q9, h1w, hj1, ↓reduceIte, Option.some.injEq] at hvj
            exact hvj.symm
          subst hvj_eq
          have hih := ih (j + 1) _ sb _ (by omega) hw_s1'
            (by simp [q0]) (by simp [q1]) (by simp [q2]) (by simp [q3])
            (by simp [q4]) (by simp [q5]) (by simp [q6]) (by simp [q7])
            (by simp [q8]; exact hok_or) (by simp) (by rw [hmem2]; exact hps_sb1) htail
          dsimp only [samplePolyCoeffsPure]
          set c1 := samplePolyCoeffPure ω sa.pos w b logp M P trials
          have hpos_eq : sa2.pos = c1.2.2 := hpos2.trans hsc.2.1
          dsimp only at hih
          rw [hpos_eq] at hih
          refine ⟨hih.1, ?_, ?_, ?_⟩
          · rw [hih.2.1]
            simp only [Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), q8, hok_eq]
            cases hc1b : c1.1 <;> cases hrb : (samplePolyCoeffsPure ω c1.2.2 w b logp M P trials rem).1 <;>
              rcases r8 with h8 | h8 <;> simp [h8]
          · intro hall
            simp only [Bool.and_eq_true] at hall
            have haddM : (rem + 1) * M = M + rem * M := by ring
            have hsp := memSlice_append sb.mem (pcoeffs + j * M) M (rem * M)
            rw [← haddM] at hsp
            rw [hsp, show listChunks (memSlice sb.mem (pcoeffs + j * M) M ++
                memSlice sb.mem (pcoeffs + j * M + M) (rem * M)) (rem + 1) M =
              memSlice sb.mem (pcoeffs + j * M) M ::
                listChunks (memSlice sb.mem (pcoeffs + (j + 1) * M) (rem * M)) rem M by
              unfold listChunks
              rw [List.ofFn_succ]
              congr 1
              · simp [List.take_left' (memSlice_length ..)]
              · refine List.ofFn_inj.mpr (funext fun i => ?_)
                simp only [Fin.val_succ, Nat.add_mul, one_mul, Nat.add_comm (i.1 * M) M,
                  ← List.drop_drop, List.drop_left' (memSlice_length ..),
                  show pcoeffs + j * M + M = pcoeffs + (j + 1) * M by ring]]
            rw [List.map_cons, hih.2.2.1 hall.2]
            congr 1
            have hhead : memSlice sb.mem (pcoeffs + j * M) M = memSlice sb1.mem (pcoeffs + j * M) M := by
              rw [← hmem2]
              exact memSlice_congr fun x hx1 hx2 => hih.2.2.2 x
                (Or.inl (by rw [Nat.add_mul, one_mul]; omega))
                (by rcases hdisj.2.2 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
            rw [hhead]
            exact hsc.2.2.1 hall.1
          · intro a ha1 ha2
            rw [hih.2.2.2 a (by rcases ha1 with h | h; exact Or.inl (by rw [Nat.add_mul, one_mul]; omega); exact Or.inr h) ha2,
                hmem2]
            exact hsc.2.2.2 a (by rcases ha1 with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) ha2
        by_cases hc1ok : (samplePolyCoeffPure ω sa.pos w b logp M P trials).1 = true
        · have ho1_1 : o1.value = 1 := by simp [ho1_val, hc1ok]
          simp only [ho1_1, one_ne_zero, ↓reduceIte] at hbr
          obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr
          exact hstep_after (sa.regs 8) r8 (by rcases r8 with h8 | h8 <;> simp [h8, hc1ok])
            rfl rfl (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3])
            (by simp [r4]) (by simp [r5]) (by simp [r6]) (by simp [r7])
            (by simp) (by simp [r9])
        · have hc1f : (samplePolyCoeffPure ω sa.pos w b logp M P trials).1 = false :=
            Bool.eq_false_iff.mpr hc1ok
          have ho1_0 : o1.value = 0 := by simp [ho1_val, hc1f]
          simp only [ho1_0, ↓reduceIte, one_ne_zero] at hbr
          obtain ⟨v0, hv0, _, rfl, _⟩ := runs_assign_iff.mp hbr
          have hv0_0 : v0 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv0; exact hv0.symm
          subst hv0_0
          exact hstep_after 0 (Or.inl rfl) (by simp [hc1f])
            rfl rfl (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3])
            (by simp [r4]) (by simp [r5]) (by simp [r6]) (by simp [r7])
            (by simp) (by simp [r9])
  have hw_s2 : WordsOk w { mem := st.mem, regs := Function.update (Function.update st.regs 8 1) 9 0, pos := st.pos } :=
    ⟨fun r => by
      dsimp only
      by_cases h9 : r = 9
      · subst h9; simp [Nat.two_pow_pos w]
      · rw [Function.update_of_ne h9]
        by_cases h8 : r = 8
        · subst h8; simp [h1w]
        · rw [Function.update_of_ne h8]; exact hw.1 r,
     hw.2⟩
  have hl := hloop_inv d 0 _ s3 _ (by omega) hw_s2
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (Or.inr (by simp)) (by simp) rfl hloop
  obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret
  have hvr_eq : vr = s3.regs 8 := by simp [Expr.eval] at hvr; exact hvr.symm
  subst hvr_eq
  dsimp only at hl
  simp only [Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_self,
    zero_mul, add_zero, true_and] at hl
  rw [hst_eq]
  exact ⟨by rw [ho, hl.2.1], hl.1, hl.2.2.1, hl.2.2.2⟩

/-- Single-call helper for `mrWitnessTest` on the standard 421-word layout `[p0, p0 + 421)`. -/
private theorem mrWitnessTest_call_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {p0 M b : ℕ} {wit ps0 mus1 nm1s1 ds1 : List ℕ} {sb1' sb_m : State} {o_m : Outcome} {k_m : ℕ}
    (hwit_len : wit.length = M) (hps0_len : ps0.length = M) (hmus1_len : mus1.length = ps0.length + 1)
    (hnm1_len : nm1s1.length = ps0.length) (hds1_len : ds1.length = ps0.length)
    (hwit_lim : Limbs b wit) (hps_lim : Limbs b ps0) (hmus1_lim : Limbs b mus1)
    (hnm1_lim : Limbs b nm1s1) (hds1_lim : Limbs b ds1)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hbM_lt : b * M < 2 ^ w) (hp0 : p0 + 421 ≤ 2 ^ w)
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) ps0) (hPodd : Odd (Nat.ofDigits (2 ^ b) ps0))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) ps0)
    (hmus1_val : Nat.ofDigits (2 ^ b) mus1 = (2 ^ b) ^ (2 * ps0.length) / Nat.ofDigits (2 ^ b) ps0)
    (hnm1_val : Nat.ofDigits (2 ^ b) nm1s1 = Nat.ofDigits (2 ^ b) ps0 - 1)
    (hds1_val : Nat.ofDigits (2 ^ b) ds1 = mrD (Nat.ofDigits (2 ^ b) ps0))
    (hs_lt_w : mrS (Nat.ofDigits (2 ^ b) ps0) < 2 ^ w)
    (hw_sb1' : WordsOk w sb1')
    (hwit_sa : memSlice sb1'.mem (p0 + 72) M = wit)
    (hps_sa : memSlice sb1'.mem p0 M = ps0)
    (hmus_sa : memSlice sb1'.mem (p0 + 96) (M + 1) = mus1)
    (hnm1_sa : memSlice sb1'.mem (p0 + 24) M = nm1s1)
    (hds_sa : memSlice sb1'.mem (p0 + 48) M = ds1)
    (hbod_m : Runs w dictProgram ω
      (mrWitnessTest (dictIdx "limbsIsZero") (dictIdx "limbsCmp") (dictIdx "mrWitnessCore"))
      (startState [p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121, mrS (Nat.ofDigits (2 ^ b) ps0), M, b]
        sb1'.mem sb1'.pos) o_m sb_m k_m) :
    sb_m.pos = sb1'.pos ∧
    o_m.value = (if Nat.ofDigits (2 ^ b) wit = 0 ∨ Nat.ofDigits (2 ^ b) ps0 ≤ Nat.ofDigits (2 ^ b) wit ∨
        mrPass (Nat.ofDigits (2 ^ b) ps0) (Nat.ofDigits (2 ^ b) wit) then 1 else 0) ∧
    memSlice sb_m.mem p0 M = ps0 ∧
    memSlice sb_m.mem (p0 + 96) (M + 1) = mus1 ∧
    memSlice sb_m.mem (p0 + 24) M = nm1s1 ∧
    memSlice sb_m.mem (p0 + 48) M = ds1 ∧
    (∀ a, (a < p0 + 72 ∨ p0 + 421 ≤ a) → sb_m.mem a = sb1'.mem a) := by
  have pMR : dictMRMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hmrw_proc : dictProgram.procs[dictIdx "mrWitnessTest"]? =
      some (mrWitnessTest (dictIdx "limbsIsZero") (dictIdx "limbsCmp") (dictIdx "mrWitnessCore")) :=
    pMR.get (n := "mrWitnessTest") (b := fun idx => mrWitnessTest (idx "limbsIsZero")
      (idx "limbsCmp") (idx "mrWitnessCore")) (by simp [dictMRMod])
  have hpos_m : sb_m.pos = sb1'.pos := by
    simpa [startState] using dictProgram_det_pos_eq isDictDet_mrWitnessTest hmrw_proc hbod_m
  have hb_lt : b < 2 ^ w := lt_trans (by omega : b < w) Nat.lt_two_pow_self
  set tmps_m := memSlice sb1'.mem (p0 + 121) (12 * M + 4)
  have hdm1 : (heapOfList (p0 + 72) wit).Disjoint (heapOfList p0 ps0) :=
    heapOfList_disjoint (by simp [hwit_len, hps0_len]; omega)
  have hdm2 : ((heapOfList (p0 + 72) wit).union (heapOfList p0 ps0)).Disjoint
      (heapOfList (p0 + 96) mus1) := by
    rw [Heap.disjoint_union_left]
    exact ⟨heapOfList_disjoint (by simp [hwit_len, hmus1_len, hps0_len]; omega),
      heapOfList_disjoint (by simp [hps0_len, hmus1_len]; omega)⟩
  have hdm3 : (((heapOfList (p0 + 72) wit).union (heapOfList p0 ps0)).union
      (heapOfList (p0 + 96) mus1)).Disjoint (heapOfList (p0 + 24) nm1s1) := by
    rw [Heap.disjoint_union_left, Heap.disjoint_union_left]
    exact ⟨⟨heapOfList_disjoint (by simp [hwit_len, hnm1_len, hps0_len]; omega),
      heapOfList_disjoint (by simp [hps0_len, hnm1_len]; omega)⟩,
      heapOfList_disjoint (by simp [hmus1_len, hnm1_len, hps0_len]; omega)⟩
  have hdm4 : ((((heapOfList (p0 + 72) wit).union (heapOfList p0 ps0)).union
      (heapOfList (p0 + 96) mus1)).union (heapOfList (p0 + 24) nm1s1)).Disjoint
      (heapOfList (p0 + 48) ds1) := by
    rw [Heap.disjoint_union_left, Heap.disjoint_union_left, Heap.disjoint_union_left]
    exact ⟨⟨⟨heapOfList_disjoint (by simp [hwit_len, hds1_len, hps0_len]; omega),
      heapOfList_disjoint (by simp [hps0_len, hds1_len]; omega)⟩,
      heapOfList_disjoint (by simp [hmus1_len, hds1_len, hps0_len]; omega)⟩,
      heapOfList_disjoint (by simp [hnm1_len, hds1_len, hps0_len]; omega)⟩
  have hdm5 : (((((heapOfList (p0 + 72) wit).union (heapOfList p0 ps0)).union
      (heapOfList (p0 + 96) mus1)).union (heapOfList (p0 + 24) nm1s1)).union
      (heapOfList (p0 + 48) ds1)).Disjoint (heapOfList (p0 + 121) tmps_m) := by
    rw [Heap.disjoint_union_left, Heap.disjoint_union_left, Heap.disjoint_union_left,
      Heap.disjoint_union_left]
    exact ⟨⟨⟨⟨heapOfList_disjoint (by simp [hwit_len, tmps_m, memSlice_length]; omega),
      heapOfList_disjoint (by simp [hps0_len, tmps_m, memSlice_length]; omega)⟩,
      heapOfList_disjoint (by simp [hmus1_len, hps0_len, tmps_m, memSlice_length]; omega)⟩,
      heapOfList_disjoint (by simp [hnm1_len, hps0_len, tmps_m, memSlice_length]; omega)⟩,
      heapOfList_disjoint (by simp [hds1_len, hps0_len, tmps_m, memSlice_length]; omega)⟩
  let hMR : Heap := (((((heapOfList (p0 + 72) wit).union (heapOfList p0 ps0)).union
    (heapOfList (p0 + 96) mus1)).union (heapOfList (p0 + 24) nm1s1)).union
    (heapOfList (p0 + 48) ds1)).union (heapOfList (p0 + 121) tmps_m)
  have hMR_in : hMR.In sb1'.mem := by
    simp only [hMR]
    rw [Heap.in_union hdm5, Heap.in_union hdm4, Heap.in_union hdm3, Heap.in_union hdm2, Heap.in_union hdm1]
    exact ⟨⟨⟨⟨⟨heapOfList_in_of_memSlice (by rw [hwit_len]; exact hwit_sa),
      heapOfList_in_of_memSlice (by rw [hps0_len]; exact hps_sa)⟩,
      heapOfList_in_of_memSlice (by rw [hmus1_len, hps0_len]; exact hmus_sa)⟩,
      heapOfList_in_of_memSlice (by rw [hnm1_len, hps0_len]; exact hnm1_sa)⟩,
      heapOfList_in_of_memSlice (by rw [hds1_len, hps0_len]; exact hds_sa)⟩,
      heapOfList_in_self sb1'.mem (p0 + 121) (12 * M + 4)⟩
  have hMR_ok : hMR.AddrOk w := by
    simp only [hMR]
    rw [Heap.addrOk_union, Heap.addrOk_union, Heap.addrOk_union, Heap.addrOk_union, Heap.addrOk_union]
    exact ⟨⟨⟨⟨⟨heapOfList_addrOk (by rw [hwit_len]; omega),
      heapOfList_addrOk (by rw [hps0_len]; omega)⟩,
      heapOfList_addrOk (by rw [hmus1_len, hps0_len]; omega)⟩,
      heapOfList_addrOk (by rw [hnm1_len, hps0_len]; omega)⟩,
      heapOfList_addrOk (by rw [hds1_len, hps0_len]; omega)⟩,
      heapOfList_addrOk (by simp [tmps_m, memSlice_length]; omega)⟩
  have hMR_pre : ((mrWitnessTestSpec w).withCost fun x _ =>
      D.K_mrw * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))).pre
      (b, wit, ps0, mus1, nm1s1, ds1, tmps_m)
      [p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121, mrS (Nat.ofDigits (2 ^ b) ps0), M, b] hMR
      ((D.K_mrw * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) := by
    simp only [Spec.withCost, mrWitnessTestSpec, mrWitnessCoreSpec]
    refine ⟨hMR, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
      (zero_add _).symm, ?_, ⟨rfl, by rw [hps0_len]⟩⟩
    simp only [Assn.iSup_apply]
    refine ⟨p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121, ?_⟩
    have hmul : (⌜[p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121, mrS (Nat.ofDigits (2 ^ b) ps0), M, b] =
          [p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121, mrS (Nat.ofDigits (2 ^ b) ps0), ps0.length, b] ∧
        1 ≤ ps0.length ∧ wit.length = ps0.length ∧ mus1.length = ps0.length + 1 ∧
        nm1s1.length = ps0.length ∧ ds1.length = ps0.length ∧ tmps_m.length = 12 * ps0.length + 4 ∧
        Limbs b wit ∧ Limbs b ps0 ∧ Limbs b mus1 ∧ Limbs b nm1s1 ∧ Limbs b ds1 ∧
        1 ≤ b ∧ 2 * b ≤ w ∧ b * ps0.length < 2 ^ w ∧
        3 ≤ Nat.ofDigits (2 ^ b) ps0 ∧ Odd (Nat.ofDigits (2 ^ b) ps0) ∧
        (2 ^ b) ^ (ps0.length - 1) < Nat.ofDigits (2 ^ b) ps0 ∧
        Nat.ofDigits (2 ^ b) mus1 = (2 ^ b) ^ (2 * ps0.length) / Nat.ofDigits (2 ^ b) ps0 ∧
        Nat.ofDigits (2 ^ b) nm1s1 = Nat.ofDigits (2 ^ b) ps0 - 1 ∧
        Nat.ofDigits (2 ^ b) ds1 = mrD (Nat.ofDigits (2 ^ b) ps0)⌝ *
        (((((Assn.list (p0 + 72) wit * Assn.list p0 ps0) * Assn.list (p0 + 96) mus1) *
          Assn.list (p0 + 24) nm1s1) * Assn.list (p0 + 48) ds1) *
          Assn.list (p0 + 121) tmps_m)) hMR 0 :=
      Assn.pure_mul_apply.mpr ⟨⟨by rw [hps0_len], by rw [hps0_len]; exact hM1,
        by rw [hwit_len, hps0_len], hmus1_len, hnm1_len, hds1_len,
        by simp [tmps_m, memSlice_length, hps0_len],
        hwit_lim, hps_lim, hmus1_lim, hnm1_lim, hds1_lim,
        hb1, h2b, by rw [hps0_len]; exact hbM_lt, hP3, hPodd,
        by rw [hps0_len]; exact hPlo, hmus1_val, hnm1_val, hds1_val⟩,
        ⟨_, _, 0, 0, hdm5, rfl, rfl,
          ⟨_, _, 0, 0, hdm4, rfl, rfl,
            ⟨_, _, 0, 0, hdm3, rfl, rfl,
              ⟨_, _, 0, 0, hdm2, rfl, rfl,
                ⟨_, _, 0, 0, hdm1, rfl, rfl,
                  assn_list_heapOfList (p0 + 72) wit, assn_list_heapOfList p0 ps0⟩,
                assn_list_heapOfList (p0 + 96) mus1⟩,
              assn_list_heapOfList (p0 + 24) nm1s1⟩,
            assn_list_heapOfList (p0 + 48) ds1⟩,
          assn_list_heapOfList (p0 + 121) tmps_m⟩⟩
    simpa only [mul_assoc] using hmul
  have hw_stm : WordsOk w (startState [p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121,
      mrS (Nat.ofDigits (2 ^ b) ps0), M, b] sb1'.mem sb1'.pos) :=
    ⟨fun r => by
      simp only [startState]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> omega,
     hw_sb1'.2⟩
  obtain ⟨⟨hm', cm', hqm', hinm', _, _, hsame_m⟩, _⟩ :=
    Meets.apply_runs D.hMRTest hmrw_proc
      (st := startState [p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121,
        mrS (Nat.ofDigits (2 ^ b) ps0), M, b] sb1'.mem sb1'.pos)
      rfl hMR_pre hMR_in hMR_ok hw_stm hbod_m
  obtain ⟨hma, _, cma, _, _, rfl, _, hpostm, _⟩ := hqm'
  simp only [Spec.withCost, mrWitnessTestSpec, Assn.iSup_apply] at hpostm
  obtain ⟨m1, m2, m3, m4, m5, m6, tmps_m', hpostm⟩ := hpostm
  simp only [mul_assoc] at hpostm
  obtain ⟨⟨hargs_m, _, hom_val⟩, hlist_m⟩ := Assn.pure_mul_apply.mp hpostm
  simp only [List.cons.injEq, and_true] at hargs_m
  rw [← hargs_m.1, ← hargs_m.2.1, ← hargs_m.2.2.1, ← hargs_m.2.2.2.1, ← hargs_m.2.2.2.2.1,
      ← hargs_m.2.2.2.2.2.1] at hlist_m
  have hps_sbm : memSlice sb_m.mem p0 M = ps0 := by
    have hmul : (Assn.list p0 ps0 * (Assn.list (p0 + 72) wit * Assn.list (p0 + 96) mus1 *
        Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')) hma cma := by
      have heq : Assn.list (p0 + 72) wit * (Assn.list p0 ps0 * (Assn.list (p0 + 96) mus1 *
          (Assn.list (p0 + 24) nm1s1 * (Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')))) =
          Assn.list p0 ps0 * (Assn.list (p0 + 72) wit * Assn.list (p0 + 96) mus1 *
            Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m') := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hinm'.of_union_left; rwa [hps0_len] at hs
  have hmus_sbm : memSlice sb_m.mem (p0 + 96) (M + 1) = mus1 := by
    have hmul : (Assn.list (p0 + 96) mus1 * (Assn.list (p0 + 72) wit * Assn.list p0 ps0 *
        Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')) hma cma := by
      have heq : Assn.list (p0 + 72) wit * (Assn.list p0 ps0 * (Assn.list (p0 + 96) mus1 *
          (Assn.list (p0 + 24) nm1s1 * (Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')))) =
          Assn.list (p0 + 96) mus1 * (Assn.list (p0 + 72) wit * Assn.list p0 ps0 *
            Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m') := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hinm'.of_union_left; rwa [hmus1_len, hps0_len] at hs
  have hnm1_sbm : memSlice sb_m.mem (p0 + 24) M = nm1s1 := by
    have hmul : (Assn.list (p0 + 24) nm1s1 * (Assn.list (p0 + 72) wit * Assn.list p0 ps0 *
        Assn.list (p0 + 96) mus1 * Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')) hma cma := by
      have heq : Assn.list (p0 + 72) wit * (Assn.list p0 ps0 * (Assn.list (p0 + 96) mus1 *
          (Assn.list (p0 + 24) nm1s1 * (Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')))) =
          Assn.list (p0 + 24) nm1s1 * (Assn.list (p0 + 72) wit * Assn.list p0 ps0 *
            Assn.list (p0 + 96) mus1 * Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m') := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hinm'.of_union_left; rwa [hnm1_len, hps0_len] at hs
  have hds_sbm : memSlice sb_m.mem (p0 + 48) M = ds1 := by
    have hmul : (Assn.list (p0 + 48) ds1 * (Assn.list (p0 + 72) wit * Assn.list p0 ps0 *
        Assn.list (p0 + 96) mus1 * Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 121) tmps_m')) hma cma := by
      have heq : Assn.list (p0 + 72) wit * (Assn.list p0 ps0 * (Assn.list (p0 + 96) mus1 *
          (Assn.list (p0 + 24) nm1s1 * (Assn.list (p0 + 48) ds1 * Assn.list (p0 + 121) tmps_m')))) =
          Assn.list (p0 + 48) ds1 * (Assn.list (p0 + 72) wit * Assn.list p0 ps0 *
            Assn.list (p0 + 96) mus1 * Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 121) tmps_m') := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hinm'.of_union_left; rwa [hds1_len, hps0_len] at hs
  refine ⟨hpos_m, hom_val, hps_sbm, hmus_sbm, hnm1_sbm, hds_sbm, fun a ha => ?_⟩
  by_cases h1 : p0 ≤ a ∧ a < p0 + M
  · exact mem_eq_of_memSlice_eq (hps_sbm.trans hps_sa.symm) h1.1 h1.2
  · by_cases h2 : p0 + 24 ≤ a ∧ a < p0 + 24 + M
    · exact mem_eq_of_memSlice_eq (hnm1_sbm.trans hnm1_sa.symm) h2.1 h2.2
    · by_cases h3 : p0 + 48 ≤ a ∧ a < p0 + 48 + M
      · exact mem_eq_of_memSlice_eq (hds_sbm.trans hds_sa.symm) h3.1 h3.2
      · apply hsame_m a
        simp only [hMR, Heap.union_eq_none]
        exact ⟨⟨⟨⟨⟨heapOfList_apply_none (by rw [hwit_len]; omega),
          heapOfList_apply_none (by rw [hps0_len]; omega)⟩,
          heapOfList_apply_none (by rw [hmus1_len, hps0_len]; omega)⟩,
          heapOfList_apply_none (by rw [hnm1_len, hps0_len]; omega)⟩,
          heapOfList_apply_none (by rw [hds1_len, hps0_len]; omega)⟩,
          heapOfList_apply_none (by simp [tmps_m, memSlice_length]; omega)⟩

/-- Loop invariant helper for `testPrimeCand_tape`. -/
private theorem testPrimeCand_loop_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {p0 M b logp mrRounds : ℕ} {ps0 mus1 nm1s1 ds1 : List ℕ}
    (hps0_len : ps0.length = M) (hmus1_len : mus1.length = ps0.length + 1)
    (hnm1_len : nm1s1.length = ps0.length) (hds1_len : ds1.length = ps0.length)
    (hps_lim : Limbs b ps0) (hmus1_lim : Limbs b mus1) (hnm1_lim : Limbs b nm1s1) (hds1_lim : Limbs b ds1)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hbM_lt : b * M < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w) (hp0 : p0 + 421 ≤ 2 ^ w)
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) ps0) (hPodd : Odd (Nat.ofDigits (2 ^ b) ps0))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) ps0)
    (hmus1_val : Nat.ofDigits (2 ^ b) mus1 = (2 ^ b) ^ (2 * ps0.length) / Nat.ofDigits (2 ^ b) ps0)
    (hnm1_val : Nat.ofDigits (2 ^ b) nm1s1 = Nat.ofDigits (2 ^ b) ps0 - 1)
    (hds1_val : Nat.ofDigits (2 ^ b) ds1 = mrD (Nat.ofDigits (2 ^ b) ps0))
    (hs_lt_w : mrS (Nat.ofDigits (2 ^ b) ps0) < 2 ^ w)
    (rem : ℕ) : ∀ (r : ℕ) (sa sb : State) (c : ℕ),
    rem + r = mrRounds → WordsOk w sa →
    sa.regs 0 = p0 → sa.regs 1 = p0 + 96 → sa.regs 2 = p0 + 24 → sa.regs 3 = p0 + 48 →
    sa.regs 4 = p0 + 72 → sa.regs 5 = p0 + 121 → sa.regs 6 = M → sa.regs 7 = b →
    sa.regs 8 = logp → sa.regs 9 = mrRounds → sa.regs 11 = mrS (Nat.ofDigits (2 ^ b) ps0) →
    (sa.regs 12 = 0 ∨ sa.regs 12 = 1) → sa.regs 13 = r →
    memSlice sa.mem p0 M = ps0 →
    memSlice sa.mem (p0 + 96) (M + 1) = mus1 →
    memSlice sa.mem (p0 + 24) M = nm1s1 →
    memSlice sa.mem (p0 + 48) M = ds1 →
    Runs w dictProgram ω (.loop (.bin .lt (.reg 13) (.reg 9))
      (.seq (.call 10 (dictIdx "randBits") [.reg 4, .reg 6, .reg 7, .bin .add (.reg 8) (.const 1)])
        (.seq (.cond (.reg 12)
          (.seq (.call 14 (dictIdx "mrWitnessTest")
            [.reg 4, .reg 0, .reg 1, .reg 2, .reg 3, .reg 5, .reg 11, .reg 6, .reg 7])
            (.cond (.bin .eq (.reg 14) (.const 0)) (.assign 12 (.const 0)) .nop)) .nop)
          (.assign 13 (.bin .add (.reg 13) (.const 1)))))) sa .normal sb c →
    sb.pos = sa.pos + rem * M * w ∧
    sb.regs 12 = (if sa.regs 12 = 1 ∧ testPrimeCandPure ω sa.pos w b logp M (Nat.ofDigits (2 ^ b) ps0) rem = true then 1 else 0) ∧
    (∀ a, (a < p0 + 72 ∨ p0 + 421 ≤ a) → sb.mem a = sa.mem a) := by
  have pMR : dictMRMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pRand : dictRandMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hrb_proc : dictProgram.procs[dictIdx "randBits"]? = some (randBits (dictIdx "randLimbs")) :=
    pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])
  have hmrw_proc : dictProgram.procs[dictIdx "mrWitnessTest"]? =
      some (mrWitnessTest (dictIdx "limbsIsZero") (dictIdx "limbsCmp") (dictIdx "mrWitnessCore")) :=
    pMR.get (n := "mrWitnessTest") (b := fun idx => mrWitnessTest (idx "limbsIsZero")
      (idx "limbsCmp") (idx "mrWitnessCore")) (by simp [dictMRMod])
  set P := Nat.ofDigits (2 ^ b) ps0
  have hbw : b < w := by omega
  have hlp1_lt : logp + 1 < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  have hb_lt : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  induction rem with
  | zero =>
    intro r sa sb c hrr _ _ _ _ _ _ _ _ _ _ r9 _ r12 r13 _ _ _ _ hlr
    rcases runs_loop_iff.mp hlr with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, _, _, _, hev, hv, _, _, _⟩
    · refine ⟨by simp, ?_, fun _ _ => rfl⟩
      rcases r12 with h12 | h12 <;> simp [testPrimeCandPure, h12]
    · cases hno
    · exfalso
      simp only [Expr.eval, BinOp.eval, r13, r9] at hev
      have hlt : ¬ r < mrRounds := by omega
      simp [hlt, Nat.two_pow_pos w] at hev; exact hv hev.symm
  | succ rem ih =>
    intro r sa sb c hrr hw_sa r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r11 r12 r13
      hps_sa hmus_sa hnm1_sa hds_sa hlr
    rcases runs_loop_iff.mp hlr with ⟨hev, _, _, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨_, s1', _, _, _, _, hbody, htail, _⟩
    · exfalso
      simp only [Expr.eval, BinOp.eval, r13, r9] at hev
      have hlt : r < mrRounds := by omega
      simp [hlt, h1w] at hev
    · cases hno
    · have hw_s1' : WordsOk w s1' := (Runs.wordsOk hbody hw_sa).1
      obtain ⟨sa1, _, _, hc1, hrest1, _⟩ := runs_seq_of_noRet rfl hbody
      obtain ⟨vs1, body1, o1, sb1', k1, ha1, hp1, hbod1, _, rfl, _⟩ := runs_call_iff.mp hc1
      rw [hrb_proc, Option.some.injEq] at hp1; subst hp1
      have hvs1 : vs1 = [p0 + 72, M, b, logp + 1] := by
        simp only [evalArgs, Expr.eval, BinOp.eval, r4, r6, r7, r8, h1w, hlp1_lt, ↓reduceIte,
          Option.some.injEq] at ha1
        exact ha1.symm
      subst hvs1
      have hrb := randBits_tape (st := startState [p0 + 72, M, b, logp + 1] sa.mem sa.pos)
        rfl hb1 hbw hlp hbod1
      dsimp only [startState] at hrb
      have hw_sb1' : WordsOk w sb1' := by
        have hw_st : WordsOk w (startState [p0 + 72, M, b, logp + 1] sa.mem sa.pos) :=
          ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | r <;> simp <;> omega, hw_sa.2⟩
        exact (Runs.wordsOk hbod1 hw_st).1
      have hps_sb1' : memSlice sb1'.mem p0 M = ps0 := by
        rw [← hps_sa]; exact memSlice_congr fun x hx1 hx2 => hrb.2.2.2 x (Or.inl (by omega))
      have hmus_sb1' : memSlice sb1'.mem (p0 + 96) (M + 1) = mus1 := by
        rw [← hmus_sa]; exact memSlice_congr fun x hx1 hx2 => hrb.2.2.2 x (Or.inr (by omega))
      have hnm1_sb1' : memSlice sb1'.mem (p0 + 24) M = nm1s1 := by
        rw [← hnm1_sa]; exact memSlice_congr fun x hx1 hx2 => hrb.2.2.2 x (Or.inl (by omega))
      have hds_sb1' : memSlice sb1'.mem (p0 + 48) M = ds1 := by
        rw [← hds_sa]; exact memSlice_congr fun x hx1 hx2 => hrb.2.2.2 x (Or.inl (by omega))
      obtain ⟨sa2, _, _, hif, hinc, _⟩ := runs_seq_of_noRet rfl hrest1
      obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hif
      have hvc_eq : vc = sa.regs 12 := by
        simp only [Expr.eval, Function.update_of_ne (by decide : (12 : ℕ) ≠ 10), Option.some.injEq] at hvc
        exact hvc.symm
      subst hvc_eq
      have hpure_succ : testPrimeCandPure ω sa.pos w b logp M P (rem + 1) =
          (decide (let a := randBitsVal ω sa.pos w b M (logp + 1); a = 0 ∨ P ≤ a ∨ mrPass P a) &&
            testPrimeCandPure ω (sa.pos + M * w) w b logp M P rem) := by
        unfold testPrimeCandPure
        rw [List.range_succ_eq_map, List.all_cons, List.all_map]
        simp only [zero_mul, add_zero]
        congr 1; congr 1; funext j
        simp only [Function.comp_def, show sa.pos + (j + 1) * M * w = sa.pos + M * w + j * M * w by ring]
      rcases r12 with h12z | h12o
      · simp only [h12z] at hbr
        obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr
        obtain ⟨vr, hvr, _, rfl, _⟩ := runs_assign_iff.mp hinc
        have hvr_eq : vr = r + 1 := by
          have hr1 : r + 1 < 2 ^ w := by omega
          simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (13 : ℕ) ≠ 10),
            r13, h1w, hr1, ↓reduceIte, Option.some.injEq] at hvr
          exact hvr.symm
        subst hvr_eq
        have hih := ih (r + 1) _ sb _ (by omega) hw_s1'
          (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3]) (by simp [r4])
          (by simp [r5]) (by simp [r6]) (by simp [r7]) (by simp [r8]) (by simp [r9])
          (by simp [r11]) (Or.inl (by simp [h12z])) (by simp) hps_sb1' hmus_sb1' hnm1_sb1' hds_sb1' htail
        refine ⟨by rw [hih.1, hrb.2.1]; ring,
          by rw [hih.2.1]; simp [h12z],
          fun a ha => by rw [hih.2.2 a ha]; exact hrb.2.2.2 a (by rcases ha with h | h <;> omega)⟩
      · simp only [h12o, one_ne_zero, ↓reduceIte] at hbr
        obtain ⟨sa_mr, _, _, hmr_c, hif_res, _⟩ := runs_seq_of_noRet rfl hbr
        obtain ⟨vs_m, body_m, o_m, sb_m, k_m, ha_m, hp_m, hbod_m, _, rfl, _⟩ := runs_call_iff.mp hmr_c
        rw [hmrw_proc, Option.some.injEq] at hp_m; subst hp_m
        have hvs_m : vs_m = [p0 + 72, p0, p0 + 96, p0 + 24, p0 + 48, p0 + 121, mrS P, M, b] := by
          simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (4 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (0 : ℕ) ≠ 10), Function.update_of_ne (by decide : (1 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), Function.update_of_ne (by decide : (3 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (5 : ℕ) ≠ 10), Function.update_of_ne (by decide : (11 : ℕ) ≠ 10),
            Function.update_of_ne (by decide : (6 : ℕ) ≠ 10), Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
            r4, r0, r1, r2, r3, r5, r11, r6, r7, Option.some.injEq] at ha_m
          exact ha_m.symm
        subst hvs_m
        obtain ⟨hpos_m, hom_val, hps_sbm, hmus_sbm, hnm1_sbm, hds_sbm, hsbm_out⟩ :=
          mrWitnessTest_call_tape D (randBitsList_length ..) hps0_len hmus1_len hnm1_len hds1_len
            (randBitsList_limbs hb1) hps_lim hmus1_lim hnm1_lim hds1_lim
            hM1 hM24 hb1 h2b hbM_lt hp0 hP3 hPodd hPlo hmus1_val hnm1_val hds1_val hs_lt_w
            hw_sb1' hrb.2.2.1 hps_sb1' hmus_sb1' hnm1_sb1' hds_sb1' hbod_m
        rw [ofDigits_randBitsList hb1 hlp] at hom_val
        obtain ⟨vrc, _, hvrc, hbr_res, _⟩ := runs_cond_iff.mp hif_res
        have hvrc_eq : vrc = if o_m.value = 0 then 1 else 0 := by
          simp only [Expr.eval, BinOp.eval, Function.update_self, Nat.two_pow_pos w, ↓reduceIte] at hvrc
          by_cases h0 : o_m.value = 0 <;> simp [h0, h1w, Nat.two_pow_pos w] at hvrc ⊢ <;> exact hvrc.symm
        subst hvrc_eq
        by_cases hpass : randBitsVal ω sa.pos w b M (logp + 1) = 0 ∨
            P ≤ randBitsVal ω sa.pos w b M (logp + 1) ∨
            mrPass P (randBitsVal ω sa.pos w b M (logp + 1))
        · have hom1 : o_m.value = 1 := by
            have hp' : randBitsVal ω sa.pos w b M (logp + 1) = 0 ∨
                Nat.ofDigits (2 ^ b) ps0 ≤ randBitsVal ω sa.pos w b M (logp + 1) ∨
                mrPass (Nat.ofDigits (2 ^ b) ps0) (randBitsVal ω sa.pos w b M (logp + 1)) := hpass
            simp only [hom_val, hp', ↓reduceIte]
          simp only [hom1, one_ne_zero, ↓reduceIte] at hbr_res
          obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr_res
          obtain ⟨vr, hvr, _, rfl, _⟩ := runs_assign_iff.mp hinc
          have hvr_eq : vr = r + 1 := by
            have hr1 : r + 1 < 2 ^ w := by omega
            simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (13 : ℕ) ≠ 14),
              Function.update_of_ne (by decide : (13 : ℕ) ≠ 10), r13, h1w, hr1, ↓reduceIte,
              Option.some.injEq] at hvr
            exact hvr.symm
          subst hvr_eq
          have hih := ih (r + 1) _ sb _ (by omega) hw_s1'
            (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3]) (by simp [r4])
            (by simp [r5]) (by simp [r6]) (by simp [r7]) (by simp [r8]) (by simp [r9])
            (by simp [r11]) (Or.inr (by simp [h12o])) (by simp) hps_sbm hmus_sbm hnm1_sbm hds_sbm htail
          have hpos_step : sb_m.pos = sa.pos + M * w := hpos_m.trans hrb.2.1
          refine ⟨by rw [hih.1, hpos_step]; ring, ?_, fun a ha => ?_⟩
          · rw [hih.2.1, hpure_succ, hpos_step]
            simp [h12o, hpass]
          · rw [hih.2.2 a ha, hsbm_out a ha, hrb.2.2.2 a (by rcases ha with h | h <;> omega)]
        · have hom0 : o_m.value = 0 := by
            have hp' : ¬ (randBitsVal ω sa.pos w b M (logp + 1) = 0 ∨
                Nat.ofDigits (2 ^ b) ps0 ≤ randBitsVal ω sa.pos w b M (logp + 1) ∨
                mrPass (Nat.ofDigits (2 ^ b) ps0) (randBitsVal ω sa.pos w b M (logp + 1))) := hpass
            simp only [hom_val, hp', ↓reduceIte]
          simp only [hom0, ↓reduceIte, one_ne_zero] at hbr_res
          obtain ⟨vz, hvz, _, rfl, _⟩ := runs_assign_iff.mp hbr_res
          have hvz0 : vz = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvz; exact hvz.symm
          subst hvz0
          obtain ⟨vr, hvr, _, rfl, _⟩ := runs_assign_iff.mp hinc
          have hvr_eq : vr = r + 1 := by
            have hr1 : r + 1 < 2 ^ w := by omega
            simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (13 : ℕ) ≠ 12),
              Function.update_of_ne (by decide : (13 : ℕ) ≠ 14),
              Function.update_of_ne (by decide : (13 : ℕ) ≠ 10), r13, h1w, hr1, ↓reduceIte,
              Option.some.injEq] at hvr
            exact hvr.symm
          subst hvr_eq
          have hih := ih (r + 1) _ sb _ (by omega) hw_s1'
            (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3]) (by simp [r4])
            (by simp [r5]) (by simp [r6]) (by simp [r7]) (by simp [r8]) (by simp [r9])
            (by simp [r11]) (Or.inl (by simp)) (by simp) hps_sbm hmus_sbm hnm1_sbm hds_sbm htail
          have hpos_step : sb_m.pos = sa.pos + M * w := hpos_m.trans hrb.2.1
          refine ⟨by rw [hih.1, hpos_step]; ring, ?_, fun a ha => ?_⟩
          · rw [hih.2.1, hpure_succ]
            simp [h12o, hpass]
          · rw [hih.2.2 a ha, hsbm_out a ha, hrb.2.2.2 a (by rcases ha with h | h <;> omega)]

/-- Helper wrapping the `computeBarrettMu` call inside `testPrimeCand_tape`. -/
private theorem computeBarrettMu_call_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {st sb1 : State} {o1 : Outcome} {k1 p0 M b : ℕ}
    (hcmu_proc : dictProgram.procs[dictIdx "computeBarrettMu"]? =
      some (computeBarrettMu (dictIdx "fill") (dictIdx "copy") (dictIdx "limbsDivMod")))
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hp0 : p0 + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem p0 M))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hbod1 : Runs w dictProgram ω (computeBarrettMu (dictIdx "fill") (dictIdx "copy")
      (dictIdx "limbsDivMod")) (startState [p0, p0 + 96, p0 + 121, M, b] st.mem st.pos) o1 sb1 k1) :
    sb1.pos = st.pos ∧ WordsOk w sb1 ∧ o1.value < 2 ^ w ∧
    memSlice sb1.mem p0 M = memSlice st.mem p0 M ∧
    (∃ mus1, memSlice sb1.mem (p0 + 96) (M + 1) = mus1 ∧ mus1.length = M + 1 ∧ Limbs b mus1 ∧
      Nat.ofDigits (2 ^ b) mus1 =
        (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)) ∧
    (∀ a, (a < p0 + 24 ∨ p0 + 421 ≤ a) → sb1.mem a = st.mem a) := by
  set ps0 := memSlice st.mem p0 M
  have hps0_len : ps0.length = M := memSlice_length ..
  have hbw : b < w := by omega
  have hb_lt : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  have hpos1 : sb1.pos = st.pos := by
    simpa [startState] using dictProgram_det_pos_eq isDictDet_computeBarrettMu hcmu_proc hbod1
  set mus0 := memSlice st.mem (p0 + 96) (M + 1)
  set tmps0 := memSlice st.mem (p0 + 121) (10 * M + 5)
  have hd_mu1 : (heapOfList p0 ps0).Disjoint (heapOfList (p0 + 96) mus0) :=
    heapOfList_disjoint (by simp [hps0_len, mus0, memSlice_length]; omega)
  have hd_mu2 : ((heapOfList p0 ps0).union (heapOfList (p0 + 96) mus0)).Disjoint
      (heapOfList (p0 + 121) tmps0) := by
    rw [Heap.disjoint_union_left]
    exact ⟨heapOfList_disjoint (by simp [hps0_len, tmps0, memSlice_length]; omega),
      heapOfList_disjoint (by simp [mus0, tmps0, memSlice_length]; omega)⟩
  let hMu : Heap := ((heapOfList p0 ps0).union (heapOfList (p0 + 96) mus0)).union
    (heapOfList (p0 + 121) tmps0)
  have hMu_in : hMu.In st.mem := by
    simp only [hMu]; rw [Heap.in_union hd_mu2, Heap.in_union hd_mu1]
    exact ⟨⟨heapOfList_in_self st.mem p0 M, heapOfList_in_self st.mem (p0 + 96) (M + 1)⟩,
      heapOfList_in_self st.mem (p0 + 121) (10 * M + 5)⟩
  have hMu_ok : hMu.AddrOk w := by
    simp only [hMu]; rw [Heap.addrOk_union, Heap.addrOk_union]
    exact ⟨⟨heapOfList_addrOk (by rw [hps0_len]; omega),
      heapOfList_addrOk (by simp [mus0, memSlice_length]; omega)⟩,
      heapOfList_addrOk (by simp [tmps0, memSlice_length]; omega)⟩
  have hMu_pre : ((computeBarrettMuSpec w).withCost fun x _ =>
      D.K_mu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)).pre
      (b, ps0, mus0, tmps0) [p0, p0 + 96, p0 + 121, M, b] hMu
      ((D.K_mu * (b * M * (M + 1) + M + 1) : ℕ) : ℤ) := by
    simp only [Spec.withCost, computeBarrettMuSpec]
    refine ⟨hMu, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
      (zero_add _).symm, ?_, ⟨rfl, by rw [hps0_len]⟩⟩
    simp only [Assn.iSup_apply]
    refine ⟨p0, p0 + 96, p0 + 121, ?_⟩
    have hmul : (⌜[p0, p0 + 96, p0 + 121, M, b] = [p0, p0 + 96, p0 + 121, ps0.length, b] ∧
        1 ≤ ps0.length ∧ mus0.length = ps0.length + 1 ∧ tmps0.length = 10 * ps0.length + 5 ∧
        Limbs b ps0 ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * (2 * ps0.length + 1) < 2 ^ w ∧
        (2 ^ b) ^ (ps0.length - 1) < Nat.ofDigits (2 ^ b) ps0⌝ *
        ((Assn.list p0 ps0 * Assn.list (p0 + 96) mus0) * Assn.list (p0 + 121) tmps0)) hMu 0 :=
      Assn.pure_mul_apply.mpr ⟨⟨by rw [hps0_len], by rw [hps0_len]; exact hM1,
        by simp [mus0, memSlice_length, hps0_len], by simp [tmps0, memSlice_length, hps0_len],
        hps_lim, hb1, h2b, by rw [hps0_len]; exact hb2M, by rw [hps0_len]; exact hPlo⟩,
        ⟨_, _, 0, 0, hd_mu2, rfl, rfl,
          ⟨_, _, 0, 0, hd_mu1, rfl, rfl, assn_list_heapOfList p0 ps0, assn_list_heapOfList (p0 + 96) mus0⟩,
          assn_list_heapOfList (p0 + 121) tmps0⟩⟩
    simpa only [mul_assoc] using hmul
  have hw_st1 : WordsOk w (startState [p0, p0 + 96, p0 + 121, M, b] st.mem st.pos) :=
    ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | _ | r <;> simp <;> omega, hw.2⟩
  obtain ⟨⟨h1', c1', hq1', hin1', _, _, hsame1⟩, hw_sb1⟩ :=
    Meets.apply_runs D.hMu hcmu_proc (st := startState [p0, p0 + 96, p0 + 121, M, b] st.mem st.pos)
      rfl hMu_pre hMu_in hMu_ok hw_st1 hbod1
  have ho1_w : o1.value < 2 ^ w := (Runs.wordsOk hbod1 hw_st1).2
  obtain ⟨h1a, _, c1a, _, _, rfl, _, hpost1, _⟩ := hq1'
  simp only [Spec.withCost, computeBarrettMuSpec, Assn.iSup_apply] at hpost1
  obtain ⟨q1, q2, q3, mus1, tmps1, hpost1⟩ := hpost1
  simp only [mul_assoc] at hpost1
  obtain ⟨⟨hargs1, _, hmus1_len, _, hmus1_lim, hmus1_val⟩, hlist1⟩ := Assn.pure_mul_apply.mp hpost1
  simp only [List.cons.injEq, and_true] at hargs1
  rw [← hargs1.1, ← hargs1.2.1, ← hargs1.2.2.1] at hlist1
  have hps_sb1 : memSlice sb1.mem p0 M = ps0 := by
    have hs := memSlice_of_assn_list_mul hlist1 hin1'.of_union_left
    rwa [hps0_len] at hs
  have hmus_sb1 : memSlice sb1.mem (p0 + 96) (M + 1) = mus1 := by
    have hmul : (Assn.list (p0 + 96) mus1 * (Assn.list p0 ps0 * Assn.list (p0 + 121) tmps1)) h1a c1a := by
      have heq : Assn.list p0 ps0 * (Assn.list (p0 + 96) mus1 * Assn.list (p0 + 121) tmps1) =
          Assn.list (p0 + 96) mus1 * (Assn.list p0 ps0 * Assn.list (p0 + 121) tmps1) := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hin1'.of_union_left
    rwa [hmus1_len, hps0_len] at hs
  have hsb1_out : ∀ a, (a < p0 + 24 ∨ p0 + 421 ≤ a) → sb1.mem a = st.mem a := by
    intro a ha
    by_cases hap : p0 ≤ a ∧ a < p0 + M
    · have h1 := congrArg (fun l => l.getD (a - p0) 0) hps_sb1
      rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
          List.getD_eq_getElem _ 0 (by simp [ps0, memSlice]; omega)] at h1
      simp only [ps0, memSlice, List.getElem_ofFn, show p0 + (a - p0) = a by omega] at h1
      exact h1
    · apply hsame1 a
      simp only [hMu, Heap.union_eq_none]
      exact ⟨⟨heapOfList_apply_none (by rw [hps0_len]; omega),
        heapOfList_apply_none (by simp [mus0, memSlice_length]; omega)⟩,
        heapOfList_apply_none (by simp [tmps0, memSlice_length]; omega)⟩
  rw [hps0_len] at hmus1_len hmus1_val
  exact ⟨hpos1, hw_sb1, ho1_w, hps_sb1, ⟨mus1, hmus_sb1, hmus1_len, hmus1_lim, hmus1_val⟩, hsb1_out⟩

/-- Helper wrapping the `limbsDecompMR` call inside `testPrimeCand_tape`. -/
private theorem limbsDecompMR_call_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {sb1 sb2 : State} {o2 : Outcome} {k2 p0 M b : ℕ} {ps0 : List ℕ}
    (hdec_proc : dictProgram.procs[dictIdx "limbsDecompMR"]? =
      some (limbsDecompMR (dictIdx "copy") (dictIdx "limbsShr")))
    (hw_sb1 : WordsOk w sb1)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hbM_lt : b * M < 2 ^ w) (hp0 : p0 + 421 ≤ 2 ^ w)
    (hps0_len : ps0.length = M) (hps_sb1 : memSlice sb1.mem p0 M = ps0)
    (hps_lim : Limbs b ps0)
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) ps0) (hPodd : Odd (Nat.ofDigits (2 ^ b) ps0))
    (hbod2 : Runs w dictProgram ω (limbsDecompMR (dictIdx "copy") (dictIdx "limbsShr"))
      (startState [p0, p0 + 24, p0 + 48, M, b] sb1.mem sb1.pos) o2 sb2 k2) :
    sb2.pos = sb1.pos ∧ WordsOk w sb2 ∧ o2.value = mrS (Nat.ofDigits (2 ^ b) ps0) ∧
    o2.value < 2 ^ w ∧ memSlice sb2.mem p0 M = ps0 ∧
    (∃ nm1s1 ds1, memSlice sb2.mem (p0 + 24) M = nm1s1 ∧ memSlice sb2.mem (p0 + 48) M = ds1 ∧
      nm1s1.length = M ∧ ds1.length = M ∧ Limbs b nm1s1 ∧ Limbs b ds1 ∧
      Nat.ofDigits (2 ^ b) nm1s1 = Nat.ofDigits (2 ^ b) ps0 - 1 ∧
      Nat.ofDigits (2 ^ b) ds1 = mrD (Nat.ofDigits (2 ^ b) ps0)) ∧
    (∀ a, (a < p0 + 24 ∨ p0 + 72 ≤ a) → sb2.mem a = sb1.mem a) := by
  have hbw : b < w := by omega
  have hb_lt : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  have hpos2 : sb2.pos = sb1.pos := by
    simpa [startState] using dictProgram_det_pos_eq isDictDet_limbsDecompMR hdec_proc hbod2
  set nm1_0 := memSlice sb1.mem (p0 + 24) M
  set d_0 := memSlice sb1.mem (p0 + 48) M
  have hd_d1 : (heapOfList p0 ps0).Disjoint (heapOfList (p0 + 24) nm1_0) :=
    heapOfList_disjoint (by simp [hps0_len, nm1_0, memSlice_length]; omega)
  have hd_d2 : ((heapOfList p0 ps0).union (heapOfList (p0 + 24) nm1_0)).Disjoint
      (heapOfList (p0 + 48) d_0) := by
    rw [Heap.disjoint_union_left]
    exact ⟨heapOfList_disjoint (by simp [hps0_len, d_0, memSlice_length]; omega),
      heapOfList_disjoint (by simp [nm1_0, d_0, memSlice_length]; omega)⟩
  let hDec : Heap := ((heapOfList p0 ps0).union (heapOfList (p0 + 24) nm1_0)).union
    (heapOfList (p0 + 48) d_0)
  have hDec_in : hDec.In sb1.mem := by
    simp only [hDec]; rw [Heap.in_union hd_d2, Heap.in_union hd_d1]
    exact ⟨⟨heapOfList_in_of_memSlice (by rw [hps0_len]; exact hps_sb1),
      heapOfList_in_self sb1.mem (p0 + 24) M⟩, heapOfList_in_self sb1.mem (p0 + 48) M⟩
  have hDec_ok : hDec.AddrOk w := by
    simp only [hDec]; rw [Heap.addrOk_union, Heap.addrOk_union]
    exact ⟨⟨heapOfList_addrOk (by rw [hps0_len]; omega),
      heapOfList_addrOk (by simp [nm1_0, memSlice_length]; omega)⟩,
      heapOfList_addrOk (by simp [d_0, memSlice_length]; omega)⟩
  have hDec_pre : ((limbsDecompMRSpec w).withCost fun x _ =>
      D.K_dec * (x.1 * x.2.1.length + x.2.1.length + 1)).pre
      (b, ps0, nm1_0, d_0) [p0, p0 + 24, p0 + 48, M, b] hDec
      ((D.K_dec * (b * M + M + 1) : ℕ) : ℤ) := by
    simp only [Spec.withCost, limbsDecompMRSpec]
    refine ⟨hDec, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
      (zero_add _).symm, ?_, ⟨rfl, by rw [hps0_len]⟩⟩
    simp only [Assn.iSup_apply]
    refine ⟨p0, p0 + 24, p0 + 48, ?_⟩
    have hmul : (⌜[p0, p0 + 24, p0 + 48, M, b] = [p0, p0 + 24, p0 + 48, ps0.length, b] ∧
        1 ≤ ps0.length ∧ nm1_0.length = ps0.length ∧ d_0.length = ps0.length ∧
        Limbs b ps0 ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * ps0.length < 2 ^ w ∧
        3 ≤ Nat.ofDigits (2 ^ b) ps0 ∧ Odd (Nat.ofDigits (2 ^ b) ps0)⌝ *
        ((Assn.list p0 ps0 * Assn.list (p0 + 24) nm1_0) * Assn.list (p0 + 48) d_0)) hDec 0 :=
      Assn.pure_mul_apply.mpr ⟨⟨by rw [hps0_len], by rw [hps0_len]; exact hM1,
        by simp [nm1_0, memSlice_length, hps0_len], by simp [d_0, memSlice_length, hps0_len],
        hps_lim, hb1, h2b, by rw [hps0_len]; exact hbM_lt, hP3, hPodd⟩,
        ⟨_, _, 0, 0, hd_d2, rfl, rfl,
          ⟨_, _, 0, 0, hd_d1, rfl, rfl, assn_list_heapOfList p0 ps0, assn_list_heapOfList (p0 + 24) nm1_0⟩,
          assn_list_heapOfList (p0 + 48) d_0⟩⟩
    simpa only [mul_assoc] using hmul
  have hw_st2 : WordsOk w (startState [p0, p0 + 24, p0 + 48, M, b] sb1.mem sb1.pos) :=
    ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | _ | r <;> simp <;> omega, hw_sb1.2⟩
  obtain ⟨⟨h2', c2', hq2', hin2', _, _, hsame2⟩, hw_sb2⟩ :=
    Meets.apply_runs D.hDecomp hdec_proc (st := startState [p0, p0 + 24, p0 + 48, M, b] sb1.mem sb1.pos)
      rfl hDec_pre hDec_in hDec_ok hw_st2 hbod2
  have ho2_w : o2.value < 2 ^ w := (Runs.wordsOk hbod2 hw_st2).2
  obtain ⟨h2a, _, c2a, _, _, rfl, _, hpost2, _⟩ := hq2'
  simp only [Spec.withCost, limbsDecompMRSpec, Assn.iSup_apply] at hpost2
  obtain ⟨d1, d2, d3, nm1s1, ds1, hpost2⟩ := hpost2
  simp only [mul_assoc] at hpost2
  obtain ⟨⟨hargs2, hs_eq, hnm1_len, hds1_len, hnm1_lim, hds1_lim, hnm1_val, hds1_val⟩, hlist2⟩ :=
    Assn.pure_mul_apply.mp hpost2
  simp only [List.cons.injEq, and_true] at hargs2
  rw [← hargs2.1, ← hargs2.2.1, ← hargs2.2.2.1] at hlist2
  have hps_sb2 : memSlice sb2.mem p0 M = ps0 := by
    have hs := memSlice_of_assn_list_mul hlist2 hin2'.of_union_left
    rwa [hps0_len] at hs
  have hnm1_sb2 : memSlice sb2.mem (p0 + 24) M = nm1s1 := by
    have hmul : (Assn.list (p0 + 24) nm1s1 * (Assn.list p0 ps0 * Assn.list (p0 + 48) ds1)) h2a c2a := by
      have heq : Assn.list p0 ps0 * (Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 48) ds1) =
          Assn.list (p0 + 24) nm1s1 * (Assn.list p0 ps0 * Assn.list (p0 + 48) ds1) := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hin2'.of_union_left
    rwa [hnm1_len, hps0_len] at hs
  have hds_sb2 : memSlice sb2.mem (p0 + 48) M = ds1 := by
    have hmul : (Assn.list (p0 + 48) ds1 * (Assn.list p0 ps0 * Assn.list (p0 + 24) nm1s1)) h2a c2a := by
      have heq : Assn.list p0 ps0 * (Assn.list (p0 + 24) nm1s1 * Assn.list (p0 + 48) ds1) =
          Assn.list (p0 + 48) ds1 * (Assn.list p0 ps0 * Assn.list (p0 + 24) nm1s1) := by ac_rfl
      rwa [← heq]
    have hs := memSlice_of_assn_list_mul hmul hin2'.of_union_left
    rwa [hds1_len, hps0_len] at hs
  have hsb2_out_dec : ∀ a, (a < p0 + 24 ∨ p0 + 72 ≤ a) → sb2.mem a = sb1.mem a := by
    intro a ha
    by_cases hap : p0 ≤ a ∧ a < p0 + M
    · have h1 := congrArg (fun l => l.getD (a - p0) 0) (hps_sb2.trans hps_sb1.symm)
      rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
          List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
      simp only [memSlice, List.getElem_ofFn, show p0 + (a - p0) = a by omega] at h1
      exact h1
    · apply hsame2 a
      simp only [hDec, Heap.union_eq_none]
      exact ⟨⟨heapOfList_apply_none (by rw [hps0_len]; omega),
        heapOfList_apply_none (by simp [nm1_0, memSlice_length]; omega)⟩,
        heapOfList_apply_none (by simp [d_0, memSlice_length]; omega)⟩
  rw [hps0_len] at hnm1_len hds1_len
  exact ⟨hpos2, hw_sb2, hs_eq, ho2_w, hps_sb2,
    ⟨nm1s1, ds1, hnm1_sb2, hds_sb2, hnm1_len, hds1_len, hnm1_lim, hds1_lim, hnm1_val, hds1_val⟩,
    hsb2_out_dec⟩

/-- Exact-tape characterization of `testPrimeCand` on the standard 421-word layout
`[p0, p0 + 421)` used by `tryPrimeCand`. -/
theorem testPrimeCand_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost p0 M b logp mrRounds : ℕ}
    (hregs : st.regs = argRegs [p0, p0 + 96, p0 + 24, p0 + 48, p0 + 72, p0 + 121, M, b, logp, mrRounds])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w)
    (hp0 : p0 + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem p0 M))
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hPodd : Odd (Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hrun : Runs w dictProgram ω (testPrimeCand (dictIdx "computeBarrettMu")
      (dictIdx "limbsDecompMR") (dictIdx "randBits") (dictIdx "mrWitnessTest")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)
    let ok := testPrimeCandPure ω st.pos w b logp M P mrRounds
    o = .returned (if ok then 1 else 0) ∧ st'.pos = st.pos + mrRounds * M * w ∧
    memSlice st'.mem p0 M = memSlice st.mem p0 M ∧
    (∀ a, (a < p0 + 24 ∨ p0 + 421 ≤ a) → st'.mem a = st.mem a) := by
  have pUtil : dictUtilMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have pMR : dictMRMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hcmu_proc : dictProgram.procs[dictIdx "computeBarrettMu"]? =
      some (computeBarrettMu (dictIdx "fill") (dictIdx "copy") (dictIdx "limbsDivMod")) :=
    pUtil.get (n := "computeBarrettMu") (b := fun idx => computeBarrettMu (idx "fill")
      (idx "copy") (idx "limbsDivMod")) (by simp [dictUtilMod])
  have hdec_proc : dictProgram.procs[dictIdx "limbsDecompMR"]? =
      some (limbsDecompMR (dictIdx "copy") (dictIdx "limbsShr")) :=
    pMR.get (n := "limbsDecompMR") (b := fun idx => limbsDecompMR (idx "copy") (idx "limbsShr"))
      (by simp [dictMRMod])
  set ps0 := memSlice st.mem p0 M
  set P := Nat.ofDigits (2 ^ b) ps0
  have hps0_len : ps0.length = M := memSlice_length ..
  have hbM_lt : b * M < 2 ^ w := by
    have : b * M ≤ b * (2 * M + 1) := Nat.mul_le_mul_left b (by omega); omega
  have h1w : 1 < 2 ^ w := by omega
  unfold testPrimeCand at hrun
  -- 1. `u := cmu(p0, p0 + 96, p0 + 121, M, b)`
  obtain ⟨s1, _, _, hc1, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vs1, body1, o1, sb1, k1, ha1, hp1, hbod1, _, rfl, _⟩ := runs_call_iff.mp hc1
  rw [hcmu_proc, Option.some.injEq] at hp1; subst hp1
  have hvs1 : vs1 = [p0, p0 + 96, p0 + 121, M, b] := by
    simp only [evalArgs, Expr.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      Option.some.injEq] at ha1
    exact ha1.symm
  subst hvs1
  obtain ⟨hpos1, hw_sb1, ho1_w, hps_sb1, ⟨mus1, hmus_sb1, hmus1_len, hmus1_lim, hmus1_val⟩, hsb1_out⟩ :=
    computeBarrettMu_call_tape D hcmu_proc hw hM1 hM24 hb1 h2b hb2M hp0 hps_lim hPlo hbod1
  -- 2. `s := decomp(p0, p0 + 24, p0 + 48, M, b)`
  obtain ⟨s2, _, _, hc2, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨vs2, body2, o2, sb2, k2, ha2, hp2, hbod2, _, rfl, _⟩ := runs_call_iff.mp hc2
  rw [hdec_proc, Option.some.injEq] at hp2; subst hp2
  have hvs2 : vs2 = [p0, p0 + 24, p0 + 48, M, b] := by
    simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 10), Function.update_of_ne (by decide : (3 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 10), Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
      hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at ha2
    exact ha2.symm
  subst hvs2
  obtain ⟨hpos2, hw_sb2, hs_eq, ho2_w, hps_sb2,
      ⟨nm1s1, ds1, hnm1_sb2, hds_sb2, hnm1_len, hds1_len, hnm1_lim, hds1_lim, hnm1_val, hds1_val⟩,
      hsb2_out_dec⟩ :=
    limbsDecompMR_call_tape D hdec_proc hw_sb1 hM1 hM24 hb1 h2b hbM_lt hp0
      hps0_len hps_sb1 hps_lim hP3 hPodd hbod2
  have hmus_sb2 : memSlice sb2.mem (p0 + 96) (M + 1) = mus1 := by
    rw [← hmus_sb1]
    exact memSlice_congr fun x hx1 hx2 => hsb2_out_dec x (Or.inr (by omega))
  -- 3. `ok := 1; r := 0; while r < mrRounds { ... }; return ok`
  obtain ⟨s3, _, _, ha3, r3, _⟩ := runs_seq_of_noRet rfl r2
  obtain ⟨v3, hv3, _, rfl, _⟩ := runs_assign_iff.mp ha3
  have hv3_1 : v3 = 1 := by simp [Expr.eval, h1w] at hv3; exact hv3.symm
  subst hv3_1
  obtain ⟨s4, _, _, ha4, r4, _⟩ := runs_seq_of_noRet rfl r3
  obtain ⟨v4, hv4, _, rfl, _⟩ := runs_assign_iff.mp ha4
  have hv4_0 : v4 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv4; exact hv4.symm
  subst hv4_0
  obtain ⟨s5, _, _, hloop, hret, _⟩ := runs_seq_of_noRet rfl r4
  have hs_lt_w : mrS P < 2 ^ w := hs_eq ▸ ho2_w
  have hw_s4 : WordsOk w { mem := sb2.mem, regs := Function.update (Function.update
      (Function.update (Function.update st.regs 10 o1.value) 11 o2.value) 12 1) 13 0, pos := sb2.pos } :=
    ⟨fun r => by
      dsimp only
      by_cases h13 : r = 13
      · subst h13; simp [Nat.two_pow_pos w]
      · rw [Function.update_of_ne h13]
        by_cases h12 : r = 12
        · subst h12; simp [h1w]
        · rw [Function.update_of_ne h12]
          by_cases h11 : r = 11
          · subst h11; simp [ho2_w]
          · rw [Function.update_of_ne h11]
            by_cases h10 : r = 10
            · subst h10; simp [ho1_w]
            · rw [Function.update_of_ne h10]; exact hw.1 r,
     hw_sb2.2⟩
  have hl := testPrimeCand_loop_tape D hps0_len (by rw [hps0_len]; exact hmus1_len)
    (by rw [hps0_len]; exact hnm1_len) (by rw [hps0_len]; exact hds1_len) hps_lim hmus1_lim hnm1_lim hds1_lim
    hM1 hM24 hb1 h2b hbM_lt hlp hmr_w hp0 hP3 hPodd hPlo (by rw [hps0_len]; exact hmus1_val)
    hnm1_val hds1_val hs_lt_w
    mrRounds 0 _ s5 _ (by omega) hw_s4
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hs_eq]) (Or.inr (by simp)) (by simp)
    hps_sb2 hmus_sb2 hnm1_sb2 hds_sb2 hloop
  obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret
  have hvr_eq : vr = s5.regs 12 := by simp [Expr.eval] at hvr; exact hvr.symm
  subst hvr_eq
  have hpos_s4 : sb2.pos = st.pos := hpos2.trans hpos1
  dsimp only at hl
  rw [hpos_s4] at hl
  simp only [Function.update_of_ne (by decide : (12 : ℕ) ≠ 13), Function.update_self, true_and] at hl
  rw [hst_eq]
  refine ⟨by rw [ho, hl.2.1], hl.1, ?_, fun a ha => ?_⟩
  · rw [← hps_sb2]
    exact memSlice_congr fun x hx1 hx2 => hl.2.2 x (Or.inl (by omega))
  · rw [hl.2.2 a (by rcases ha with h | h <;> omega),
        hsb2_out_dec a (by rcases ha with h | h <;> omega), hsb1_out a ha]

/-- Exact-tape characterization of `tryPrimeCand`. -/
theorem tryPrimeCand_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost ptmp pp pmu M b logp mrRounds : ℕ}
    (hregs : st.regs = argRegs [ptmp, pp, pmu, M, b, logp, mrRounds])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem ptmp M))
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M))
    (hPodd : Odd (Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M))
    (hrun : Runs w dictProgram ω (tryPrimeCand (dictIdx "copy") (dictIdx "testPrimeCand")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)
    let ok := testPrimeCandPure ω st.pos w b logp M P mrRounds
    o = .returned (if ok then 1 else 0) ∧ st'.pos = st.pos + mrRounds * M * w ∧
    (ok = true → memSlice st'.mem pp M = memSlice st.mem ptmp M) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      st'.mem a = st.mem a) := by
  have pCr : dictCreateMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have pArr : arrayMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have htpc_proc : dictProgram.procs[dictIdx "testPrimeCand"]? =
      some (testPrimeCand (dictIdx "computeBarrettMu") (dictIdx "limbsDecompMR")
        (dictIdx "randBits") (dictIdx "mrWitnessTest")) :=
    pCr.get (n := "testPrimeCand") (b := fun idx => testPrimeCand (idx "computeBarrettMu")
      (idx "limbsDecompMR") (idx "randBits") (idx "mrWitnessTest")) (by simp [dictCreateMod])
  have hcp_proc : dictProgram.procs[dictIdx "copy"]? = some copy :=
    pArr.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod])
  have h1w : 1 < 2 ^ w := by omega
  have hbw : b < w := by omega
  have hb_lt : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  have hlp_lt : logp < 2 ^ w := by
    have : b * M ≤ b * (2 * M + 1) := Nat.mul_le_mul_left b (by omega); omega
  unfold tryPrimeCand at hrun
  obtain ⟨s1, _, _, hc1, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vs1, body1, o1, sb1, k1, ha1, hp1, hbod1, _, rfl, _⟩ := runs_call_iff.mp hc1
  rw [htpc_proc, Option.some.injEq] at hp1; subst hp1
  have hvs1 : vs1 = [ptmp, ptmp + 96, ptmp + 24, ptmp + 48, ptmp + 72, ptmp + 121, M, b, logp, mrRounds] := by
    have h96 : 96 < 2 ^ w := by omega
    have h24 : 24 < 2 ^ w := by omega
    have h48 : 48 < 2 ^ w := by omega
    have h72 : 72 < 2 ^ w := by omega
    have h121 : 121 < 2 ^ w := by omega
    have ha96 : ptmp + 96 < 2 ^ w := by omega
    have ha24 : ptmp + 24 < 2 ^ w := by omega
    have ha48 : ptmp + 48 < 2 ^ w := by omega
    have ha72 : ptmp + 72 < 2 ^ w := by omega
    have ha121 : ptmp + 121 < 2 ^ w := by omega
    simp only [evalArgs, Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h96, h24, h48, h72, h121, ha96, ha24, ha48, ha72, ha121, ↓reduceIte, Option.some.injEq] at ha1
    exact ha1.symm
  subst hvs1
  have hw_st1 : WordsOk w (startState [ptmp, ptmp + 96, ptmp + 24, ptmp + 48, ptmp + 72, ptmp + 121,
      M, b, logp, mrRounds] st.mem st.pos) :=
    ⟨fun r => by
      simp only [startState]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> omega,
     hw.2⟩
  have htpc := testPrimeCand_tape D (st := startState [ptmp, ptmp + 96, ptmp + 24, ptmp + 48, ptmp + 72,
      ptmp + 121, M, b, logp, mrRounds] st.mem st.pos) rfl hw_st1 hM1 hM24 hb1 h2b hb2M hlp hmr_w haddr.2.2
    hps_lim hP3 hPodd hPlo hbod1
  dsimp only [startState] at htpc
  have hw_sb1 : WordsOk w sb1 := (Runs.wordsOk hbod1 hw_st1).1
  obtain ⟨s2, _, _, hif, hret, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hif
  have hvc_eq : vc = o1.value := by
    simp only [Expr.eval, Function.update_self, Option.some.injEq] at hvc; exact hvc.symm
  subst hvc_eq
  set P := Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)
  have ho1_val : o1.value = if testPrimeCandPure ω st.pos w b logp M P mrRounds then 1 else 0 := by
    rw [htpc.1]; rfl
  obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret
  have hvr_eq : vr = s2.regs 7 := by simp [Expr.eval] at hvr; exact hvr.symm
  subst hvr_eq
  dsimp only
  cases hok : testPrimeCandPure ω st.pos w b logp M P mrRounds with
  | false =>
    have ho10 : o1.value = 0 := by simp [ho1_val, hok]
    simp only [ho10] at hbr
    obtain ⟨_, hs2_eq, _⟩ := runs_nop_iff.mp hbr
    rw [hst_eq]
    refine ⟨by rw [ho, hs2_eq]; simp,
      by rw [hs2_eq]; exact htpc.2.1,
      fun h => by simp at h, fun a _ _ ha3 => ?_⟩
    rw [hs2_eq]; exact htpc.2.2.2 a (by rcases ha3 with h | h <;> omega)
  | true =>
    have ho11 : o1.value = 1 := by simp [ho1_val, hok]
    simp only [ho11, one_ne_zero, ↓reduceIte] at hbr
    obtain ⟨sa1, _, _, hcp1, hcp2, _⟩ := runs_seq_of_noRet rfl hbr
    obtain ⟨vs2, body2, o2, sb2, k2, ha2, hp2, hbod2, _, rfl, _⟩ := runs_call_iff.mp hcp1
    rw [hcp_proc, Option.some.injEq] at hp2; subst hp2
    have hvs2 : vs2 = [ptmp, pp, M] := by
      simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 7),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 7), Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
        hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at ha2
      exact ha2.symm
    subst hvs2
    have hpos2 : sb2.pos = sb1.pos := by
      simpa [startState] using dictProgram_det_pos_eq isDictDet_copy hcp_proc hbod2
    set xs1 := memSlice sb1.mem ptmp M
    set ys1 := memSlice sb1.mem pp M
    have hd1 : (heapOfList ptmp xs1).Disjoint (heapOfList pp ys1) :=
      heapOfList_disjoint (by simp [xs1, ys1, memSlice_length]; rcases hdisj.2.1 with h | h <;> omega)
    have hcp1_pre : ((copySpec w).withCost fun x _ => D.K_copy * (x.1.length + 1)).pre
        (xs1, ys1) [ptmp, pp, M] ((heapOfList ptmp xs1).union (heapOfList pp ys1))
        ((D.K_copy * (M + 1) : ℕ) : ℤ) := by
      simp only [Spec.withCost, copySpec]
      refine ⟨_, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
        (zero_add _).symm, ?_, ⟨rfl, by simp [xs1, memSlice_length]⟩⟩
      simp only [Assn.iSup_apply]; refine ⟨ptmp, pp, ?_⟩
      have hmul : (⌜[ptmp, pp, M] = [ptmp, pp, xs1.length] ∧ ys1.length = xs1.length ∧ 1 < 2 ^ w⌝ *
          (Assn.list ptmp xs1 * Assn.list pp ys1)) ((heapOfList ptmp xs1).union (heapOfList pp ys1)) 0 :=
        Assn.pure_mul_apply.mpr ⟨⟨by simp [xs1, memSlice_length], by simp [xs1, ys1, memSlice_length], h1w⟩,
          ⟨_, _, 0, 0, hd1, rfl, rfl, assn_list_heapOfList ptmp xs1, assn_list_heapOfList pp ys1⟩⟩
      simpa only [mul_assoc] using hmul
    have hw_st2 : WordsOk w (startState [ptmp, pp, M] sb1.mem sb1.pos) :=
      ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | r <;> simp <;> omega, hw_sb1.2⟩
    obtain ⟨⟨h2', c2', hq2', hin2', _, _, hsame2⟩, hw_sb2⟩ :=
      Meets.apply_runs D.hCopy hcp_proc (st := startState [ptmp, pp, M] sb1.mem sb1.pos) rfl hcp1_pre
        ((Heap.in_union hd1).mpr ⟨heapOfList_in_self sb1.mem ptmp M, heapOfList_in_self sb1.mem pp M⟩)
        (Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by simp [xs1, memSlice_length]; omega),
          heapOfList_addrOk (by simp [ys1, memSlice_length]; omega)⟩) hw_st2 hbod2
    obtain ⟨h2a, _, c2a, _, _, rfl, _, hpost2, _⟩ := hq2'
    simp only [Spec.withCost, copySpec, Assn.iSup_apply] at hpost2
    obtain ⟨cp1, cp2, hpost2⟩ := hpost2
    simp only [mul_assoc] at hpost2
    obtain ⟨⟨hargs2, _⟩, hlist2⟩ := Assn.pure_mul_apply.mp hpost2
    simp only [List.cons.injEq] at hargs2
    rw [← hargs2.1, ← hargs2.2.1] at hlist2
    have hpp_sb2 : memSlice sb2.mem pp M = xs1 := by
      have hmul : (Assn.list pp xs1 * Assn.list ptmp xs1) h2a c2a := by rw [mul_comm]; exact hlist2
      have hs := memSlice_of_assn_list_mul hmul hin2'.of_union_left
      simpa [xs1, memSlice_length] using hs
    have hcp1_out : ∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) → sb2.mem a = sb1.mem a :=
      fun a ha1 ha2 => hsame2 a (by
        simp only [Heap.union_eq_none]
        exact ⟨heapOfList_apply_none (by simp [xs1, memSlice_length]; omega),
          heapOfList_apply_none (by simp [ys1, memSlice_length]; omega)⟩)
    -- Second copy: `cp(ptmp + 96, pmu, M + 1)`
    obtain ⟨vs3, body3, o3, sb3, k3, ha3, hp3, hbod3, _, hs2_eq, _⟩ := runs_call_iff.mp hcp2
    rw [hcp_proc, Option.some.injEq] at hp3; subst hp3
    have hvs3 : vs3 = [ptmp + 96, pmu, M + 1] := by
      have h96 : 96 < 2 ^ w := by omega
      have ha96 : ptmp + 96 < 2 ^ w := by omega
      have hM1w : M + 1 < 2 ^ w := by omega
      simp only [evalArgs, Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), Function.update_of_ne (by decide : (2 : ℕ) ≠ 8),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 7), Function.update_of_ne (by decide : (3 : ℕ) ≠ 8),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), hregs, argRegs, List.getD_cons_zero,
        List.getD_cons_succ, h96, ha96, h1w, hM1w, ↓reduceIte, Option.some.injEq] at ha3
      exact ha3.symm
    subst hvs3
    have hpos3 : sb3.pos = sb2.pos := by
      simpa [startState] using dictProgram_det_pos_eq isDictDet_copy hcp_proc hbod3
    set xs2 := memSlice sb2.mem (ptmp + 96) (M + 1)
    set ys2 := memSlice sb2.mem pmu (M + 1)
    have hd2 : (heapOfList (ptmp + 96) xs2).Disjoint (heapOfList pmu ys2) :=
      heapOfList_disjoint (by simp [xs2, ys2, memSlice_length]; rcases hdisj.2.2 with h | h <;> omega)
    have hcp2_pre : ((copySpec w).withCost fun x _ => D.K_copy * (x.1.length + 1)).pre
        (xs2, ys2) [ptmp + 96, pmu, M + 1] ((heapOfList (ptmp + 96) xs2).union (heapOfList pmu ys2))
        ((D.K_copy * (M + 2) : ℕ) : ℤ) := by
      simp only [Spec.withCost, copySpec]
      refine ⟨_, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
        (zero_add _).symm, ?_, ⟨rfl, by simp only [xs2, memSlice_length]⟩⟩
      simp only [Assn.iSup_apply]; refine ⟨ptmp + 96, pmu, ?_⟩
      have hmul : (⌜[ptmp + 96, pmu, M + 1] = [ptmp + 96, pmu, xs2.length] ∧ ys2.length = xs2.length ∧ 1 < 2 ^ w⌝ *
          (Assn.list (ptmp + 96) xs2 * Assn.list pmu ys2))
          ((heapOfList (ptmp + 96) xs2).union (heapOfList pmu ys2)) 0 :=
        Assn.pure_mul_apply.mpr ⟨⟨by simp [xs2, memSlice_length], by simp [xs2, ys2, memSlice_length], h1w⟩,
          ⟨_, _, 0, 0, hd2, rfl, rfl, assn_list_heapOfList (ptmp + 96) xs2, assn_list_heapOfList pmu ys2⟩⟩
      simpa only [mul_assoc] using hmul
    have hw_st3 : WordsOk w (startState [ptmp + 96, pmu, M + 1] sb2.mem sb2.pos) :=
      ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | r <;> simp <;> omega, hw_sb2.2⟩
    obtain ⟨⟨_, _, _, _, _, _, hsame3⟩, _⟩ :=
      Meets.apply_runs D.hCopy hcp_proc (st := startState [ptmp + 96, pmu, M + 1] sb2.mem sb2.pos) rfl hcp2_pre
        ((Heap.in_union hd2).mpr ⟨heapOfList_in_self sb2.mem (ptmp + 96) (M + 1),
          heapOfList_in_self sb2.mem pmu (M + 1)⟩)
        (Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by simp [xs2, memSlice_length]; omega),
          heapOfList_addrOk (by simp [ys2, memSlice_length]; omega)⟩) hw_st3 hbod3
    have hcp2_out : ∀ a, (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) → sb3.mem a = sb2.mem a :=
      fun a ha1 ha2 => hsame3 a (by
        simp only [Heap.union_eq_none]
        exact ⟨heapOfList_apply_none (by simp [xs2, memSlice_length]; omega),
          heapOfList_apply_none (by simp [ys2, memSlice_length]; omega)⟩)
    rw [hst_eq]
    refine ⟨by rw [ho, hs2_eq]; simp,
      by rw [hs2_eq]; exact hpos3.trans (hpos2.trans htpc.2.1),
      fun _ => ?_, fun a ha1 ha2 ha3 => ?_⟩
    · rw [hs2_eq]; dsimp only
      rw [memSlice_congr (mem₂ := sb2.mem) fun x hx1 hx2 =>
        hcp2_out x (by rcases hdisj.1 with h | h <;> omega) (by rcases hdisj.2.1 with h | h <;> omega),
        hpp_sb2]
      exact htpc.2.2.1
    · rw [hs2_eq]; dsimp only
      rw [hcp2_out a ha2 ha3, hcp1_out a ha1 ha3, htpc.2.2.2 a (by rcases ha3 with h | h <;> omega)]

private lemma ofDigits_set0_or1 {b : ℕ} {xs : List ℕ} (hb : 1 ≤ b) (hxs : Limbs b xs)
    (hlen : 1 ≤ xs.length) :
    let ys := xs.set 0 (xs[0]'(by omega) ||| 1)
    Limbs b ys ∧
    Nat.ofDigits (2 ^ b) ys = (Nat.ofDigits (2 ^ b) xs) ||| 1 ∧
    Odd (Nat.ofDigits (2 ^ b) ys) := by
  intro ys
  have hor_nat : ∀ n : ℕ, n ||| 1 = if n % 2 = 0 then n + 1 else n := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, decide_true, Bool.or_true]
      split_ifs with h <;> simp <;> omega
    | succ j =>
      simp only [Nat.testBit_succ, show (1 : ℕ) / 2 = 0 by omega, Nat.zero_testBit, Bool.or_false]
      split_ifs with h
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hdiv]
      · rfl
  have hx0 : xs[0]'(by omega) < 2 ^ b := hxs _ (List.getElem_mem (by omega))
  obtain ⟨c, hc⟩ := dvd_pow_self 2 (show b ≠ 0 by omega)
  have hor_lt : xs[0]'(by omega) ||| 1 < 2 ^ b := by
    rw [hor_nat]; split_ifs with h <;> omega
  have hys_lim : Limbs b ys := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hj0 : j = 0
    · subst hj0; rw [List.getElem_set_self]; exact hor_lt
    · rw [List.getElem_set_ne (Ne.symm hj0)]
      exact hxs _ (List.getElem_mem (by simp [ys] at hj; omega))
  cases xs with
  | nil => simp at hlen
  | cons x0 rest =>
    simp only [ys, List.getElem_cons_zero, List.set_cons_zero, Nat.ofDigits_cons] at hys_lim ⊢
    have hev : (2 ^ b * Nat.ofDigits (2 ^ b) rest) % 2 = 0 := by
      rw [hc, mul_assoc]; exact Nat.mul_mod_right 2 _
    refine ⟨hys_lim, ?_, ?_⟩
    · rw [hor_nat, hor_nat]; split_ifs <;> omega
    · rw [hor_nat]; split_ifs <;> rw [Nat.odd_iff] <;> omega

private lemma bit_extract_ofDigits {b t : ℕ} {ys : List ℕ} (hb : 1 ≤ b) (hys : Limbs b ys)
    (ht : t / b < ys.length) :
    (ys[t / b] >>> (t % b)) % 2 = (Nat.ofDigits (2 ^ b) ys / 2 ^ t) % 2 := by
  have h1 : t = b * (t / b) + t % b := (Nat.div_add_mod t b).symm
  have h2 : Nat.ofDigits (2 ^ b) ys / 2 ^ t =
      Nat.ofDigits (2 ^ b) (ys.drop (t / b)) / 2 ^ (t % b) := by
    conv_lhs => rw [h1, pow_add, pow_mul, ← Nat.div_div_eq_div_mul, ← ofDigits_drop_eq_div hys (t / b)]
  rw [h2, List.drop_eq_getElem_cons ht, Nat.ofDigits_cons]
  have hltm : t % b < b := Nat.mod_lt _ (by omega)
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show t % b + 1 ≤ b by omega)
  have hpow : 2 ^ b = 2 ^ (t % b) * (2 * c) := by rw [hc, pow_succ]; ring
  set R := Nat.ofDigits (2 ^ b) (ys.drop (t / b + 1))
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    show 2 * c * R = 2 * (c * R) by ring, Nat.add_mul_mod_self_left, Nat.shiftRight_eq_div_pow]

/-- Helper for drawing one odd candidate and determining its bit-band in `findPrime`. -/
private theorem findPrime_draw_cand_tape {w : ℕ} {ω : ℕ → Bool}
    {sa sb_sw : State} {c : ℕ} {pp pmu ptmp b q cands mrRounds t : ℕ}
    (hrb_proc : dictProgram.procs[dictIdx "randBits"]? = some (randBits (dictIdx "randLimbs")))
    (hw_sa : WordsOk w sa)
    (hb1 : 1 ≤ b) (hbw : b < w) (hq24 : q + 3 < 24 * b)
    (h1w : 1 < 2 ^ w) (h2w : 2 < 2 ^ w) (h3w : 3 < 2 ^ w) (h24w : 24 < 2 ^ w)
    (hq3_w : q + 3 < 2 ^ w) (hptmp_w : ptmp + 421 ≤ 2 ^ w)
    (r0 : sa.regs 0 = pp) (r1 : sa.regs 1 = pmu) (r2 : sa.regs 2 = ptmp) (r3 : sa.regs 3 = b)
    (r4 : sa.regs 4 = q) (r5 : sa.regs 5 = cands) (r6 : sa.regs 6 = mrRounds)
    (h7z : sa.regs 7 = 0) (r8 : sa.regs 8 = t)
    (hbr : Runs w dictProgram ω
      (.seq (.call 9 (dictIdx "randBits") [.reg 2, .const 24, .reg 3, .bin .add (.reg 4) (.const 3)])
        (.seq (.store (.reg 2) (.bin .or (.load (.reg 2)) (.const 1)))
          (.seq (.assign 10 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.bin .add (.reg 4) (.const 2)) (.reg 3))))
              (.bin .mod (.bin .add (.reg 4) (.const 2)) (.reg 3))) (.const 2)))
            (.seq (.assign 11 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.bin .add (.reg 4) (.const 1)) (.reg 3))))
                (.bin .mod (.bin .add (.reg 4) (.const 1)) (.reg 3))) (.const 2)))
              (.seq (.assign 12 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.reg 4) (.reg 3))))
                  (.bin .mod (.reg 4) (.reg 3))) (.const 2)))
                (.seq (.assign 13 (.const 0))
                  (.seq (.assign 14 (.reg 4))
                    (.cond (.reg 10) (.seq (.assign 13 (.const 1)) (.assign 14 (.bin .add (.reg 4) (.const 2))))
                      (.cond (.reg 11) (.seq (.assign 13 (.const 1)) (.assign 14 (.bin .add (.reg 4) (.const 1))))
                        (.cond (.reg 12) (.seq (.assign 13 (.const 1)) (.assign 14 (.reg 4))) .nop))))))))))
      sa .normal sb_sw c) :
    let cand := (randBitsVal ω sa.pos w b 24 (q + 3)) ||| 1
    let lpV := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
    let xs := randBitsList ω sa.pos w b 24 (q + 3)
    let ys := xs.set 0 (xs[0]'(by rw [randBitsList_length]; omega) ||| 1)
    sb_sw.pos = sa.pos + 24 * w ∧
    (∀ a, sb_sw.mem a < 2 ^ w) ∧
    memSlice sb_sw.mem ptmp 24 = ys ∧
    ys.length = 24 ∧ Limbs b ys ∧ Nat.ofDigits (2 ^ b) ys = cand ∧ Odd cand ∧ cand < 2 ^ (q + 3) ∧
    (∀ a, (a < ptmp ∨ ptmp + 421 ≤ a) → sb_sw.mem a = sa.mem a) ∧
    sb_sw.regs 0 = pp ∧ sb_sw.regs 1 = pmu ∧ sb_sw.regs 2 = ptmp ∧
    sb_sw.regs 3 = b ∧ sb_sw.regs 4 = q ∧ sb_sw.regs 5 = cands ∧
    sb_sw.regs 6 = mrRounds ∧ sb_sw.regs 7 = 0 ∧ sb_sw.regs 8 = t ∧
    sb_sw.regs 13 = (if 2 ^ q ≤ cand then 1 else 0) ∧
    sb_sw.regs 14 = lpV := by
  dsimp only
  obtain ⟨sb_rl, _, _, hc_rl, hbr_1, _⟩ := runs_seq_of_noRet rfl hbr
  obtain ⟨vs_rl, body_rl, o_rl, sb1, k_rl, ha_rl, hp_rl, hbod_rl, _, rfl, _⟩ := runs_call_iff.mp hc_rl
  rw [hrb_proc, Option.some.injEq] at hp_rl; subst hp_rl
  have hvs_rl : vs_rl = [ptmp, 24, b, q + 3] := by
    simp only [evalArgs, Expr.eval, BinOp.eval, r2, r3, r4, h24w, h3w, hq3_w, ↓reduceIte,
      Option.some.injEq] at ha_rl
    exact ha_rl.symm
  subst hvs_rl
  have hrb := randBits_tape (st := startState [ptmp, 24, b, q + 3] sa.mem sa.pos)
    rfl hb1 hbw (by omega) hbod_rl
  dsimp only [startState] at hrb
  obtain ⟨sb_st, _, _, hst_or, hb2, _⟩ := runs_seq_of_noRet rfl hbr_1
  obtain ⟨xst, vst, hxst, hvst, _, rfl, _⟩ := runs_store_iff.mp hst_or
  have hxst_eq : xst = ptmp := by
    simp only [Expr.eval, Function.update_of_ne (by decide : (2 : ℕ) ≠ 9), r2, Option.some.injEq] at hxst
    exact hxst.symm
  subst xst
  set xs := randBitsList ω sa.pos w b 24 (q + 3)
  have hxs_len : xs.length = 24 := randBitsList_length ..
  have hxs_lim : Limbs b xs := randBitsList_limbs hb1
  have hxs0_eq : sb1.mem ptmp = xs[0]'(by omega) := by
    have h1 := congrArg (fun l => l.getD 0 0) hrb.2.2.1
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]), List.getD_eq_getElem _ 0 (by omega)] at h1
    simp only [memSlice, List.getElem_ofFn, add_zero] at h1
    exact h1
  have hor_props := ofDigits_set0_or1 hb1 hxs_lim (by omega)
  have hxs0_or1_lt : (xs[0]'(by omega) ||| 1) < 2 ^ w := by
    have hlt_w : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hor := hor_props.1 (xs[0]'(by omega) ||| 1)
      (by rw [List.mem_iff_getElem]; exact ⟨0, by simp [hxs_len], by simp⟩)
    omega
  have hvst_eq : vst = xs[0]'(by omega) ||| 1 := by
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (2 : ℕ) ≠ 9),
      r2, h1w, ↓reduceIte, Option.map_some, hxs0_eq, hxs0_or1_lt, Option.some.injEq] at hvst
    exact hvst.symm
  subst hvst_eq
  set mem_or := Function.update sb1.mem ptmp (xs[0]'(by omega) ||| 1)
  set ys := xs.set 0 (xs[0]'(by omega) ||| 1)
  have hys_len : ys.length = 24 := by simp [ys, hxs_len]
  have hys_slice : memSlice mem_or ptmp 24 = ys := by
    refine List.ext_getElem (by simp [memSlice, hys_len]) fun i hi1 _ => ?_
    have hi : i < 24 := by simp [memSlice] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, mem_or, ys]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [Function.update_of_ne (by omega), List.getElem_set_ne (Ne.symm hi0)]
      have h1 := congrArg (fun l => l.getD i 0) hrb.2.2.1
      rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
          List.getD_eq_getElem _ 0 (by omega)] at h1
      simp only [memSlice, List.getElem_ofFn] at h1
      exact h1
  set cand := (randBitsVal ω sa.pos w b 24 (q + 3)) ||| 1
  have hys_val : Nat.ofDigits (2 ^ b) ys = cand := by
    rw [hor_props.2.1, ofDigits_randBitsList hb1 (by omega)]
  have hcand_odd : Odd cand := by rw [← hys_val]; exact hor_props.2.2
  have hcand_lt : cand < 2 ^ (q + 3) := by
    have hraw_lt : randBitsVal ω sa.pos w b 24 (q + 3) < 2 ^ (q + 3) := by
      unfold randBitsVal; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hor_nat : ∀ n : ℕ, n ||| 1 = if n % 2 = 0 then n + 1 else n := by
      intro n; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
      cases i with
      | zero => simp only [Nat.testBit_zero, decide_true, Bool.or_true]; split_ifs <;> simp <;> omega
      | succ j =>
        simp only [Nat.testBit_succ, show (1 : ℕ) / 2 = 0 by omega, Nat.zero_testBit, Bool.or_false]
        split_ifs with h
        · rw [show (n + 1) / 2 = n / 2 by omega]
        · rfl
    obtain ⟨d2, hd2⟩ := dvd_pow_self 2 (show q + 3 ≠ 0 by omega)
    dsimp only [cand]; rw [hor_nat]; split_ifs <;> omega
  have hb_lt_w : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
  have heval_bit : ∀ (k : ℕ) (hk : k ≤ 2) (regs0 : ℕ → ℕ),
      regs0 2 = ptmp → regs0 3 = b → regs0 4 = q →
      Expr.eval w { mem := mem_or, regs := regs0, pos := sb1.pos }
        (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2)
          (.bin .div (if k = 0 then .reg 4 else .bin .add (.reg 4) (.const k)) (.reg 3))))
          (.bin .mod (if k = 0 then .reg 4 else .bin .add (.reg 4) (.const k)) (.reg 3))) (.const 2)) =
      some ((cand / 2 ^ (q + k)) % 2) := by
    intro k hk regs0 hr2 hr3 hr4
    have hdiv_lt : (q + k) / b < 24 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega)
    have hmod_lt : (q + k) % b < b := Nat.mod_lt _ (by omega)
    have hqk_w : q + k < 2 ^ w := by omega
    have hdiv_w : (q + k) / b < 2 ^ w := by omega
    have hmod_w : (q + k) % b < 2 ^ w := by omega
    have haddr_w : ptmp + (q + k) / b < 2 ^ w := by omega
    have hget : mem_or (ptmp + (q + k) / b) = ys[(q + k) / b]'(by rw [hys_len]; exact hdiv_lt) := by
      have h1 := congrArg (fun l => l.getD ((q + k) / b) 0) hys_slice
      rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
          List.getD_eq_getElem _ 0 (by rw [hys_len]; exact hdiv_lt)] at h1
      simp only [memSlice, List.getElem_ofFn] at h1
      exact h1
    have hshr_w : (ys[(q + k) / b]'(by rw [hys_len]; exact hdiv_lt) >>> ((q + k) % b)) < 2 ^ w := by
      have hlt1 : ys[(q + k) / b]'(by rw [hys_len]; exact hdiv_lt) < 2 ^ b :=
        hor_props.1 _ (List.getElem_mem (by rw [hys_len]; exact hdiv_lt))
      have hlt2 : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod2_w : ((ys[(q + k) / b]'(by rw [hys_len]; exact hdiv_lt) >>> ((q + k) % b)) % 2) < 2 ^ w :=
      lt_trans (Nat.mod_lt _ (by norm_num)) h2w
    have hbit := bit_extract_ofDigits hb1 hor_props.1 (t := q + k) (by rw [hys_len]; exact hdiv_lt)
    rw [hys_val] at hbit
    have hkw : k < 2 ^ w := by omega
    rcases k with _ | k'
    · simp only [add_zero] at hdiv_w haddr_w hmod_w hget hshr_w hmod2_w hbit
      simp only [↓reduceIte, Expr.eval, BinOp.eval, hr2, hr3, hr4, hdiv_w, haddr_w,
        Option.map_some, hmod_w, hget, hshr_w, h2w, hmod2_w, Option.some.injEq]
      simpa using hbit
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Expr.eval, BinOp.eval, hr2, hr3, hr4, hkw, hqk_w,
        hdiv_w, haddr_w, Option.map_some, hmod_w, hget, hshr_w, h2w, hmod2_w, Option.some.injEq]
      exact hbit
  obtain ⟨sb_b2, _, _, ha_b2, hb3, _⟩ := runs_seq_of_noRet rfl hb2
  obtain ⟨vb2, hvb2, _, rfl, _⟩ := runs_assign_iff.mp ha_b2
  have hvb2_eq : vb2 = (cand / 2 ^ (q + 2)) % 2 := by
    have := heval_bit 2 (by omega) (Function.update sa.regs 9 o_rl.value)
      (by rw [Function.update_of_ne (by decide)]; exact r2)
      (by rw [Function.update_of_ne (by decide)]; exact r3)
      (by rw [Function.update_of_ne (by decide)]; exact r4)
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at this
    rw [this, Option.some.injEq] at hvb2; exact hvb2.symm
  subst hvb2_eq
  obtain ⟨sb_b1, _, _, ha_b1, hb4, _⟩ := runs_seq_of_noRet rfl hb3
  obtain ⟨vb1, hvb1, _, rfl, _⟩ := runs_assign_iff.mp ha_b1
  have hvb1_eq : vb1 = (cand / 2 ^ (q + 1)) % 2 := by
    have := heval_bit 1 (by omega) (Function.update (Function.update sa.regs 9 o_rl.value) 10
        ((cand / 2 ^ (q + 2)) % 2))
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact r2)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact r3)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact r4)
    simp only [one_ne_zero, ↓reduceIte] at this
    rw [this, Option.some.injEq] at hvb1; exact hvb1.symm
  subst hvb1_eq
  obtain ⟨sb_b0, _, _, ha_b0, hb5, _⟩ := runs_seq_of_noRet rfl hb4
  obtain ⟨vb0, hvb0, _, rfl, _⟩ := runs_assign_iff.mp ha_b0
  have hvb0_eq : vb0 = (cand / 2 ^ q) % 2 := by
    have := heval_bit 0 (by omega) (Function.update (Function.update (Function.update sa.regs 9 o_rl.value) 10
        ((cand / 2 ^ (q + 2)) % 2)) 11 ((cand / 2 ^ (q + 1)) % 2))
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r2)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r3)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r4)
    simp only [↓reduceIte, add_zero] at this
    rw [this, Option.some.injEq] at hvb0; exact hvb0.symm
  subst hvb0_eq
  obtain ⟨sb_ib, _, _, ha_ib, hb6, _⟩ := runs_seq_of_noRet rfl hb5
  obtain ⟨vib, hvib, _, rfl, _⟩ := runs_assign_iff.mp ha_ib
  have hvib0 : vib = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvib; exact hvib.symm
  subst hvib0
  obtain ⟨sb_lp, _, _, ha_lp, hsw, _⟩ := runs_seq_of_noRet rfl hb6
  obtain ⟨vlp, hvlp, _, rfl, _⟩ := runs_assign_iff.mp ha_lp
  have hvlp_q : vlp = q := by simp [Expr.eval, r4] at hvlp; exact hvlp.symm
  subst vlp
  set lpV : ℕ := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
  have hb2_iff : (cand / 2 ^ (q + 2)) % 2 = 1 ↔ 2 ^ (q + 2) ≤ cand := by
    have hlt2 : cand / 2 ^ (q + 2) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_succ']; exact hcand_lt
    have hle : 1 ≤ cand / 2 ^ (q + 2) ↔ 2 ^ (q + 2) ≤ cand := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul]
    rw [Nat.mod_eq_of_lt hlt2, ← hle]; constructor <;> intro h <;> omega
  have hb1_iff : cand < 2 ^ (q + 2) → ((cand / 2 ^ (q + 1)) % 2 = 1 ↔ 2 ^ (q + 1) ≤ cand) := by
    intro hlt
    have hlt2 : cand / 2 ^ (q + 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_succ']; exact hlt
    have hle : 1 ≤ cand / 2 ^ (q + 1) ↔ 2 ^ (q + 1) ≤ cand := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul]
    rw [Nat.mod_eq_of_lt hlt2, ← hle]; constructor <;> intro h <;> omega
  have hb0_iff : cand < 2 ^ (q + 1) → ((cand / 2 ^ q) % 2 = 1 ↔ 2 ^ q ≤ cand) := by
    intro hlt
    have hlt2 : cand / 2 ^ q < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_succ']; exact hlt
    have hle : 1 ≤ cand / 2 ^ q ↔ 2 ^ q ≤ cand := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), one_mul]
    rw [Nat.mod_eq_of_lt hlt2, ← hle]; constructor <;> intro h <;> omega
  have hsw_res : sb_sw.mem = mem_or ∧ sb_sw.pos = sb1.pos ∧
      sb_sw.regs 0 = pp ∧ sb_sw.regs 1 = pmu ∧ sb_sw.regs 2 = ptmp ∧
      sb_sw.regs 3 = b ∧ sb_sw.regs 4 = q ∧ sb_sw.regs 5 = cands ∧
      sb_sw.regs 6 = mrRounds ∧ sb_sw.regs 7 = 0 ∧ sb_sw.regs 8 = t ∧
      sb_sw.regs 13 = (if 2 ^ q ≤ cand then 1 else 0) ∧
      sb_sw.regs 14 = lpV := by
    obtain ⟨vc2, _, hvc2, hbr2, _⟩ := runs_cond_iff.mp hsw
    have hvc2_eq : vc2 = (cand / 2 ^ (q + 2)) % 2 := by simp [Expr.eval] at hvc2; exact hvc2.symm
    subst hvc2_eq
    by_cases h2ge : 2 ^ (q + 2) ≤ cand
    · have hb2_1 : (cand / 2 ^ (q + 2)) % 2 = 1 := hb2_iff.mpr h2ge
      simp only [hb2_1, one_ne_zero, ↓reduceIte] at hbr2
      obtain ⟨sm, _, _, ha_13, ha_14, _⟩ := runs_seq_of_noRet rfl hbr2
      obtain ⟨v13, hv13, _, rfl, _⟩ := runs_assign_iff.mp ha_13
      have hv13_1 : v13 = 1 := by simp [Expr.eval, h1w] at hv13; exact hv13.symm
      subst hv13_1
      obtain ⟨v14, hv14, _, rfl, _⟩ := runs_assign_iff.mp ha_14
      have hv14_eq : v14 = q + 2 := by
        have hq2w : q + 2 < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, r4, h2w, hq2w] at hv14; exact hv14.symm
      subst hv14_eq
      have hq_le : 2 ^ q ≤ cand := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2ge
      simp [r0, r1, r2, r3, r4, r5, r6, h7z, r8, hq_le, lpV, h2ge]
    · have hb2_0 : (cand / 2 ^ (q + 2)) % 2 = 0 := by
        have hlt := Nat.mod_lt (cand / 2 ^ (q + 2)) (by norm_num : 0 < 2)
        have hne : (cand / 2 ^ (q + 2)) % 2 ≠ 1 := fun h => h2ge (hb2_iff.mp h)
        omega
      simp only [hb2_0] at hbr2
      obtain ⟨vc1, _, hvc1, hbr1, _⟩ := runs_cond_iff.mp hbr2
      have hvc1_eq : vc1 = (cand / 2 ^ (q + 1)) % 2 := by simp [Expr.eval] at hvc1; exact hvc1.symm
      subst hvc1_eq
      by_cases h1ge : 2 ^ (q + 1) ≤ cand
      · have hb1_1 : (cand / 2 ^ (q + 1)) % 2 = 1 := (hb1_iff (by omega)).mpr h1ge
        simp only [hb1_1, one_ne_zero, ↓reduceIte] at hbr1
        obtain ⟨sm, _, _, ha_13, ha_14, _⟩ := runs_seq_of_noRet rfl hbr1
        obtain ⟨v13, hv13, _, rfl, _⟩ := runs_assign_iff.mp ha_13
        have hv13_1 : v13 = 1 := by simp [Expr.eval, h1w] at hv13; exact hv13.symm
        subst hv13_1
        obtain ⟨v14, hv14, _, rfl, _⟩ := runs_assign_iff.mp ha_14
        have hv14_eq : v14 = q + 1 := by
          have hq1w : q + 1 < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, r4, h1w, hq1w] at hv14; exact hv14.symm
        subst hv14_eq
        have hq_le : 2 ^ q ≤ cand := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h1ge
        simp [r0, r1, r2, r3, r4, r5, r6, h7z, r8, hq_le, lpV, h2ge, h1ge]
      · have hb1_0 : (cand / 2 ^ (q + 1)) % 2 = 0 := by
          have hlt := Nat.mod_lt (cand / 2 ^ (q + 1)) (by norm_num : 0 < 2)
          have hne : (cand / 2 ^ (q + 1)) % 2 ≠ 1 := fun h => h1ge ((hb1_iff (by omega)).mp h)
          omega
        simp only [hb1_0] at hbr1
        obtain ⟨vc0', _, hvc0', hbr0', _⟩ := runs_cond_iff.mp hbr1
        have hvc0'_eq : vc0' = (cand / 2 ^ q) % 2 := by simp [Expr.eval] at hvc0'; exact hvc0'.symm
        subst hvc0'_eq
        by_cases h0ge : 2 ^ q ≤ cand
        · have hb0_1 : (cand / 2 ^ q) % 2 = 1 := (hb0_iff (by omega)).mpr h0ge
          simp only [hb0_1, one_ne_zero, ↓reduceIte] at hbr0'
          obtain ⟨sm, _, _, ha_13, ha_14, _⟩ := runs_seq_of_noRet rfl hbr0'
          obtain ⟨v13, hv13, _, rfl, _⟩ := runs_assign_iff.mp ha_13
          have hv13_1 : v13 = 1 := by simp [Expr.eval, h1w] at hv13; exact hv13.symm
          subst hv13_1
          obtain ⟨v14, hv14, _, rfl, _⟩ := runs_assign_iff.mp ha_14
          have hv14_eq : v14 = q := by simp [Expr.eval, r4] at hv14; exact hv14.symm
          subst hv14_eq
          simp [r0, r1, r2, r3, r4, r5, r6, h7z, r8, h0ge, lpV, h2ge, h1ge]
        · have hb0_0 : (cand / 2 ^ q) % 2 = 0 := by
            have hlt := Nat.mod_lt (cand / 2 ^ q) (by norm_num : 0 < 2)
            have hne : (cand / 2 ^ q) % 2 ≠ 1 := fun h => h0ge ((hb0_iff (by omega)).mp h)
            omega
          simp only [hb0_0] at hbr0'
          obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr0'
          simp [r0, r1, r2, r3, r4, r5, r6, h7z, r8, h0ge, lpV, h2ge, h1ge]
  obtain ⟨hsw_m, hsw_p, sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw13, sw14⟩ := hsw_res
  have hw_sw_mem : ∀ a, sb_sw.mem a < 2 ^ w := by
    rw [hsw_m]
    intro a
    dsimp only [mem_or]
    by_cases ha : a = ptmp
    · subst ha; simpa using hxs0_or1_lt
    · rw [Function.update_of_ne ha]
      have hb_lt_w : b < 2 ^ w := lt_trans hbw Nat.lt_two_pow_self
      have hw_st_rl : WordsOk w (startState [ptmp, 24, b, q + 3] sa.mem sa.pos) :=
        ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | r <;> simp <;> omega, hw_sa.2⟩
      exact (Runs.wordsOk hbod_rl hw_st_rl).1.2 a
  have hmem_or_out : ∀ a, (a < ptmp ∨ ptmp + 421 ≤ a) → sb_sw.mem a = sa.mem a := fun a ha => by
    rw [hsw_m]; dsimp only [mem_or]
    rw [Function.update_of_ne (by omega)]
    exact hrb.2.2.2 a (by rcases ha with h | h <;> omega)
  exact ⟨hsw_p.trans hrb.2.1, hw_sw_mem, by rw [hsw_m]; exact hys_slice,
    hys_len, hor_props.1, hys_val, hcand_odd, hcand_lt, hmem_or_out,
    sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw13, sw14⟩

/-- Helper for the in-band `tryPrimeCand` step inside `findPrime`. -/
private theorem findPrime_inband_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {sb_sw sa1 : State} {c : ℕ} {pp pmu ptmp b q cands mrRounds t pos0 cand : ℕ}
    {ys : List ℕ}
    (htry_proc : dictProgram.procs[dictIdx "tryPrimeCand"]? =
      some (tryPrimeCand (dictIdx "copy") (dictIdx "testPrimeCand")))
    (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w) (hq2 : 2 ≤ q) (hq24 : q + 3 < 24 * b)
    (h49b : 49 * b < 2 ^ w) (hmr_w : mrRounds < 2 ^ w) (h1w : 1 < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hsw_pos : sb_sw.pos = pos0 + 24 * w)
    (hw_sw_mem : ∀ a, sb_sw.mem a < 2 ^ w)
    (hys_slice : memSlice sb_sw.mem ptmp 24 = ys)
    (hys_len : ys.length = 24) (hys_lim : Limbs b ys)
    (hys_val : Nat.ofDigits (2 ^ b) ys = cand) (hcand_odd : Odd cand)
    (hcand_lt : cand < 2 ^ (q + 3)) (hge : 2 ^ q ≤ cand)
    (sw0 : sb_sw.regs 0 = pp) (sw1 : sb_sw.regs 1 = pmu) (sw2 : sb_sw.regs 2 = ptmp)
    (sw3 : sb_sw.regs 3 = b) (sw4 : sb_sw.regs 4 = q) (sw5 : sb_sw.regs 5 = cands)
    (sw6 : sb_sw.regs 6 = mrRounds) (sw7 : sb_sw.regs 7 = 0) (sw8 : sb_sw.regs 8 = t)
    (sw14 : sb_sw.regs 14 = if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q)
    (hbr_in : Runs w dictProgram ω
      (.seq (.assign 15 (.bin .add (.bin .div (.reg 14) (.reg 3)) (.const 1)))
        (.seq (.call 16 (dictIdx "tryPrimeCand") [.reg 2, .reg 0, .reg 1, .reg 15, .reg 3, .reg 14, .reg 6])
          (.cond (.reg 16) (.assign 7 (.reg 14)) .nop)))
      sb_sw .normal sa1 c) :
    let lpV := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
    let Mv := lpV / b + 1
    let ok := testPrimeCandPure ω (pos0 + 24 * w) w b lpV Mv cand mrRounds
    sa1.pos = pos0 + 24 * w + mrRounds * Mv * w ∧
    sa1.regs 0 = pp ∧ sa1.regs 1 = pmu ∧ sa1.regs 2 = ptmp ∧ sa1.regs 3 = b ∧
    sa1.regs 4 = q ∧ sa1.regs 5 = cands ∧ sa1.regs 6 = mrRounds ∧ sa1.regs 8 = t ∧
    sa1.regs 7 = (if ok then lpV else 0) ∧
    (ok = true → Nat.ofDigits (2 ^ b) (memSlice sa1.mem pp Mv) = cand ∧
      Limbs b (memSlice sa1.mem pp Mv)) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      sa1.mem a = sb_sw.mem a) := by
  dsimp only
  set lpV : ℕ := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
  set Mv := lpV / b + 1
  obtain ⟨sa_M, _, _, ha_M, hrest_in, _⟩ := runs_seq_of_noRet rfl hbr_in
  obtain ⟨vM, hvM, _, rfl, _⟩ := runs_assign_iff.mp ha_M
  have hlp_le : lpV ≤ q + 2 := by dsimp only [lpV]; split_ifs <;> omega
  have hlp_ge : q ≤ lpV := by dsimp only [lpV]; split_ifs <;> omega
  have hMv_le24 : Mv ≤ 24 := by
    have : lpV / b < 24 := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega)
    omega
  have hMv_w : Mv < 2 ^ w := by omega
  have hdiv_w : lpV / b < 2 ^ w := by omega
  have hvM_eq : vM = Mv := by
    have hMv_w' : lpV / b + 1 < 2 ^ w := hMv_w
    simp only [Expr.eval, BinOp.eval, sw14, sw3, hdiv_w, h1w, hMv_w', ↓reduceIte,
      Option.some.injEq] at hvM
    exact hvM.symm
  subst hvM_eq
  obtain ⟨sa_try, _, _, hc_try, hif_ok, _⟩ := runs_seq_of_noRet rfl hrest_in
  obtain ⟨vs_t, body_t, o_t, sb_t, k_t, ha_t, hp_t, hbod_t, _, rfl, _⟩ := runs_call_iff.mp hc_try
  rw [htry_proc, Option.some.injEq] at hp_t; subst hp_t
  have hvs_t : vs_t = [ptmp, pp, pmu, Mv, b, lpV, mrRounds] := by
    simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (2 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), Function.update_of_ne (by decide : (1 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), Function.update_of_ne (by decide : (14 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 15), Function.update_self,
      sw2, sw0, sw1, sw3, sw14, sw6, Option.some.injEq] at ha_t
    exact ha_t.symm
  subst hvs_t
  have hcand_hi : cand < 2 ^ (lpV + 1) := by
    dsimp only [lpV]; split_ifs with h1 h2
    · exact hcand_lt
    · exact lt_of_not_ge h1
    · exact lt_of_not_ge h2
  have hcand_lo : 2 ^ lpV ≤ cand := by
    dsimp only [lpV]; split_ifs with h1 h2
    · exact h1
    · exact h2
    · exact hge
  have hlp1_le : lpV + 1 ≤ b * Mv := by
    have := Nat.lt_mul_div_succ lpV (show 0 < b by omega); dsimp only [Mv]; omega
  have hcand_pow : cand < (2 ^ b) ^ Mv := by
    calc cand < 2 ^ (lpV + 1) := hcand_hi
      _ ≤ 2 ^ (b * Mv) := Nat.pow_le_pow_right (by norm_num) hlp1_le
      _ = (2 ^ b) ^ Mv := by rw [pow_mul]
  have hslice_Mv : memSlice sb_sw.mem ptmp Mv = ys.take Mv := by
    rw [← hys_slice]
    refine List.ext_getElem (by simp [memSlice]; omega) fun i hi1 _ => ?_
    simp only [memSlice, List.getElem_take, List.getElem_ofFn]
  have hval_Mv : Nat.ofDigits (2 ^ b) (memSlice sb_sw.mem ptmp Mv) = cand := by
    rw [hslice_Mv, ofDigits_take_eq_of_lt (by omega) (by rw [hys_val]; exact hcand_pow), hys_val]
  have hlim_Mv : Limbs b (memSlice sb_sw.mem ptmp Mv) := by
    rw [hslice_Mv]; exact fun x hx => hys_lim x (List.mem_of_mem_take hx)
  have hP3_Mv : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice sb_sw.mem ptmp Mv) := by
    rw [hval_Mv]
    have : 4 ≤ 2 ^ lpV := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ lpV := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hPodd_Mv : Odd (Nat.ofDigits (2 ^ b) (memSlice sb_sw.mem ptmp Mv)) := by
    rw [hval_Mv]; exact hcand_odd
  have hPlo_Mv : (2 ^ b) ^ (Mv - 1) < Nat.ofDigits (2 ^ b) (memSlice sb_sw.mem ptmp Mv) := by
    rw [hval_Mv]
    have h1 : b * (Mv - 1) ≤ lpV := by
      dsimp only [Mv]; rw [Nat.add_sub_cancel]; exact Nat.mul_div_le lpV b
    have hle : (2 ^ b) ^ (Mv - 1) ≤ 2 ^ lpV := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) h1
    have hne : cand ≠ (2 ^ b) ^ (Mv - 1) := by
      intro heq
      by_cases hm1 : Mv - 1 = 0
      · rw [hm1, pow_zero] at heq
        have : 4 ≤ 2 ^ lpV := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ lpV := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · obtain ⟨j, hj⟩ := hcand_odd
        obtain ⟨c0, hc0⟩ := dvd_pow (dvd_pow_self 2 (show b ≠ 0 by omega)) hm1
        rw [heq] at hj; omega
    omega
  have hw_stt : WordsOk w (startState [ptmp, pp, pmu, Mv, b, lpV, mrRounds] sb_sw.mem sb_sw.pos) :=
    ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> omega,
     hw_sw_mem⟩
  have hb2M_v : b * (2 * Mv + 1) < 2 ^ w := by
    have hle : b * (2 * Mv + 1) ≤ 49 * b := by
      rw [mul_comm 49 b]; exact Nat.mul_le_mul_left b (by omega)
    omega
  have htry := tryPrimeCand_tape D (st := startState [ptmp, pp, pmu, Mv, b, lpV, mrRounds]
      sb_sw.mem sb_sw.pos) rfl hw_stt (Nat.succ_pos _) hMv_le24 hb1 h2b hb2M_v hlp1_le hmr_w
    hdisj haddr hlim_Mv hP3_Mv hPodd_Mv hPlo_Mv hbod_t
  dsimp only [startState] at htry
  rw [hval_Mv, hsw_pos] at htry
  obtain ⟨vok, _, hvok, hbr_ok, _⟩ := runs_cond_iff.mp hif_ok
  have hvok_eq : vok = o_t.value := by
    simp only [Expr.eval, Function.update_self, Option.some.injEq] at hvok; exact hvok.symm
  subst hvok_eq
  have hot_val : o_t.value = if testPrimeCandPure ω (pos0 + 24 * w) w b lpV Mv cand mrRounds then 1 else 0 := by
    rw [htry.1]; rfl
  cases hok_b : testPrimeCandPure ω (pos0 + 24 * w) w b lpV Mv cand mrRounds with
  | true =>
    simp only [hot_val, hok_b, ↓reduceIte, one_ne_zero] at hbr_ok
    obtain ⟨v7, hv7, _, rfl, _⟩ := runs_assign_iff.mp hbr_ok
    have hv7_eq : v7 = lpV := by
      simp only [Expr.eval, Function.update_of_ne (by decide : (14 : ℕ) ≠ 16),
        Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), sw14, Option.some.injEq] at hv7
      exact hv7.symm
    subst hv7_eq
    refine ⟨htry.2.1, by simp [sw0], by simp [sw1], by simp [sw2], by simp [sw3], by simp [sw4],
      by simp [sw5], by simp [sw6], by simp [sw8], by simp,
      fun _ => by dsimp only; rw [htry.2.2.1 hok_b]; exact ⟨hval_Mv, hlim_Mv⟩,
      htry.2.2.2⟩
  | false =>
    simp only [hot_val, hok_b] at hbr_ok
    obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr_ok
    refine ⟨htry.2.1, by simp [sw0], by simp [sw1], by simp [sw2], by simp [sw3], by simp [sw4],
      by simp [sw5], by simp [sw6], by simp [sw8], by simp [sw7],
      (fun h => by cases h), htry.2.2.2⟩

/-- Exact-tape characterization of `findPrime`. -/
theorem findPrime_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost pp pmu ptmp b q cands mrRounds : ℕ}
    (hregs : st.regs = argRegs [pp, pmu, ptmp, b, q, cands, mrRounds])
    (hw : WordsOk w st)
    (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w) (hq2 : 2 ≤ q) (hq24 : q + 3 < 24 * b)
    (h49b : 49 * b < 2 ^ w) (hcands_w : cands < 2 ^ w) (hmr_w : mrRounds < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hrun : Runs w dictProgram ω (findPrime (dictIdx "randBits") (dictIdx "tryPrimeCand")) st o st' cost) :
    let r := findPrimePure ω st.pos w b q cands mrRounds
    o = .returned r.1 ∧ st'.pos = r.2.2 ∧
    (r.1 ≠ 0 → Nat.ofDigits (2 ^ b) (memSlice st'.mem pp (r.1 / b + 1)) = r.2.1 ∧
      Limbs b (memSlice st'.mem pp (r.1 / b + 1))) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      st'.mem a = st.mem a) := by
  have pRand : dictRandMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have pCr : dictCreateMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hrb_proc : dictProgram.procs[dictIdx "randBits"]? = some (randBits (dictIdx "randLimbs")) :=
    pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])
  have htry_proc : dictProgram.procs[dictIdx "tryPrimeCand"]? =
      some (tryPrimeCand (dictIdx "copy") (dictIdx "testPrimeCand")) :=
    pCr.get (n := "tryPrimeCand") (b := fun idx => tryPrimeCand (idx "copy") (idx "testPrimeCand"))
      (by simp [dictCreateMod])
  have hbw : b < w := by omega
  have h1w : 1 < 2 ^ w := by omega
  have h2w : 2 < 2 ^ w := by omega
  have h3w : 3 < 2 ^ w := by omega
  have h24w : 24 < 2 ^ w := by omega
  have hq3_w : q + 3 < 2 ^ w := by omega
  unfold findPrime at hrun
  obtain ⟨s1, _, _, ha1, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨v1, hv1, _, rfl, _⟩ := runs_assign_iff.mp ha1
  have hv1_0 : v1 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv1; exact hv1.symm
  subst hv1_0
  obtain ⟨s2, _, _, ha2, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨v2, hv2, _, rfl, _⟩ := runs_assign_iff.mp ha2
  have hv2_0 : v2 = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hv2; exact hv2.symm
  subst hv2_0
  obtain ⟨s3, _, _, hloop, hret, _⟩ := runs_seq_of_noRet rfl r2
  have hloop_inv : ∀ (rem t : ℕ) (sa sb : State) (c : ℕ),
      rem + t = cands → WordsOk w sa →
      sa.regs 0 = pp → sa.regs 1 = pmu → sa.regs 2 = ptmp → sa.regs 3 = b →
      sa.regs 4 = q → sa.regs 5 = cands → sa.regs 6 = mrRounds →
      sa.regs 8 = t →
      Runs w dictProgram ω (.loop (.bin .lt (.reg 8) (.reg 5))
        (.seq (.cond (.bin .eq (.reg 7) (.const 0))
          (.seq (.call 9 (dictIdx "randBits") [.reg 2, .const 24, .reg 3, .bin .add (.reg 4) (.const 3)])
            (.seq (.store (.reg 2) (.bin .or (.load (.reg 2)) (.const 1)))
              (.seq (.assign 10 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.bin .add (.reg 4) (.const 2)) (.reg 3))))
                  (.bin .mod (.bin .add (.reg 4) (.const 2)) (.reg 3))) (.const 2)))
                (.seq (.assign 11 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.bin .add (.reg 4) (.const 1)) (.reg 3))))
                    (.bin .mod (.bin .add (.reg 4) (.const 1)) (.reg 3))) (.const 2)))
                  (.seq (.assign 12 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.reg 4) (.reg 3))))
                      (.bin .mod (.reg 4) (.reg 3))) (.const 2)))
                    (.seq (.assign 13 (.const 0))
                      (.seq (.assign 14 (.reg 4))
                        (.seq (.cond (.reg 10) (.seq (.assign 13 (.const 1)) (.assign 14 (.bin .add (.reg 4) (.const 2))))
                          (.cond (.reg 11) (.seq (.assign 13 (.const 1)) (.assign 14 (.bin .add (.reg 4) (.const 1))))
                            (.cond (.reg 12) (.seq (.assign 13 (.const 1)) (.assign 14 (.reg 4))) .nop)))
                          (.cond (.reg 13)
                            (.seq (.assign 15 (.bin .add (.bin .div (.reg 14) (.reg 3)) (.const 1)))
                              (.seq (.call 16 (dictIdx "tryPrimeCand") [.reg 2, .reg 0, .reg 1, .reg 15, .reg 3, .reg 14, .reg 6])
                                (.cond (.reg 16) (.assign 7 (.reg 14)) .nop))) .nop))))))))) .nop)
          (.assign 8 (.bin .add (.reg 8) (.const 1))))) sa .normal sb c →
      let r := findPrimePure ω sa.pos w b q rem mrRounds
      (sa.regs 7 ≠ 0 → sb.regs 7 = sa.regs 7 ∧ sb.pos = sa.pos ∧ sb.mem = sa.mem) ∧
      (sa.regs 7 = 0 →
        sb.regs 7 = r.1 ∧ sb.pos = r.2.2 ∧
        (r.1 ≠ 0 → Nat.ofDigits (2 ^ b) (memSlice sb.mem pp (r.1 / b + 1)) = r.2.1 ∧
          Limbs b (memSlice sb.mem pp (r.1 / b + 1))) ∧
        (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
          sb.mem a = sa.mem a)) := by
    intro rem
    induction rem with
    | zero =>
      intro t sa sb c htc _ _ _ _ _ _ r5 _ r8 hlr
      rcases runs_loop_iff.mp hlr with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨v, _, _, _, hev, hv, _, _, _⟩
      · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h0 => ⟨h0, rfl, fun h => absurd rfl h, fun _ _ _ _ => rfl⟩⟩
      · cases hno
      · exfalso
        simp only [Expr.eval, BinOp.eval, r8, r5] at hev
        have hlt : ¬ t < cands := by omega
        simp [hlt, Nat.two_pow_pos w] at hev; exact hv hev.symm
    | succ rem ih =>
      intro t sa sb c htc hw_sa r0 r1 r2 r3 r4 r5 r6 r8 hlr
      rcases runs_loop_iff.mp hlr with ⟨hev, _, _, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨_, s1', _, _, _, _, hbody, htail, _⟩
      · exfalso
        simp only [Expr.eval, BinOp.eval, r8, r5] at hev
        have hlt : t < cands := by omega
        simp [hlt, h1w] at hev
      · cases hno
      · have hw_s1' : WordsOk w s1' := (Runs.wordsOk hbody hw_sa).1
        obtain ⟨sa1, _, _, hif0, hinc, _⟩ := runs_seq_of_noRet rfl hbody
        obtain ⟨vc0, _, hvc0, hbr0, _⟩ := runs_cond_iff.mp hif0
        have hvc0_eq : vc0 = if sa.regs 7 = 0 then 1 else 0 := by
          simp only [Expr.eval, BinOp.eval, Nat.two_pow_pos w, ↓reduceIte] at hvc0
          by_cases h0 : sa.regs 7 = 0 <;> simp [h0, h1w, Nat.two_pow_pos w] at hvc0 ⊢ <;> exact hvc0.symm
        subst hvc0_eq
        by_cases h7z : sa.regs 7 = 0
        · simp only [h7z, ↓reduceIte, one_ne_zero] at hbr0
          -- Split `hbr0` into `draw_cand` prefix and `if inBand` suffix via right-nested seqs
          have hbr_split : ∃ sb_sw c_pre c_post,
              Runs w dictProgram ω
                (.seq (.call 9 (dictIdx "randBits") [.reg 2, .const 24, .reg 3, .bin .add (.reg 4) (.const 3)])
                  (.seq (.store (.reg 2) (.bin .or (.load (.reg 2)) (.const 1)))
                    (.seq (.assign 10 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.bin .add (.reg 4) (.const 2)) (.reg 3))))
                        (.bin .mod (.bin .add (.reg 4) (.const 2)) (.reg 3))) (.const 2)))
                      (.seq (.assign 11 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.bin .add (.reg 4) (.const 1)) (.reg 3))))
                          (.bin .mod (.bin .add (.reg 4) (.const 1)) (.reg 3))) (.const 2)))
                        (.seq (.assign 12 (.bin .mod (.bin .shiftRight (.load (.bin .add (.reg 2) (.bin .div (.reg 4) (.reg 3))))
                            (.bin .mod (.reg 4) (.reg 3))) (.const 2)))
                          (.seq (.assign 13 (.const 0))
                            (.seq (.assign 14 (.reg 4))
                              (.cond (.reg 10) (.seq (.assign 13 (.const 1)) (.assign 14 (.bin .add (.reg 4) (.const 2))))
                                (.cond (.reg 11) (.seq (.assign 13 (.const 1)) (.assign 14 (.bin .add (.reg 4) (.const 1))))
                                  (.cond (.reg 12) (.seq (.assign 13 (.const 1)) (.assign 14 (.reg 4))) .nop))))))))))
                sa .normal sb_sw c_pre ∧
              Runs w dictProgram ω
                (.cond (.reg 13)
                  (.seq (.assign 15 (.bin .add (.bin .div (.reg 14) (.reg 3)) (.const 1)))
                    (.seq (.call 16 (dictIdx "tryPrimeCand") [.reg 2, .reg 0, .reg 1, .reg 15, .reg 3, .reg 14, .reg 6])
                      (.cond (.reg 16) (.assign 7 (.reg 14)) .nop))) .nop)
                sb_sw .normal sa1 c_post := by
            obtain ⟨z1, _, _, u1, r1', _⟩ := runs_seq_of_noRet rfl hbr0
            obtain ⟨z2, _, _, u2, r2', _⟩ := runs_seq_of_noRet rfl r1'
            obtain ⟨z3, _, _, u3, r3', _⟩ := runs_seq_of_noRet rfl r2'
            obtain ⟨z4, _, _, u4, r4', _⟩ := runs_seq_of_noRet rfl r3'
            obtain ⟨z5, _, _, u5, r5', _⟩ := runs_seq_of_noRet rfl r4'
            obtain ⟨z6, _, _, u6, r6', _⟩ := runs_seq_of_noRet rfl r5'
            obtain ⟨z7, _, _, u7, r7', _⟩ := runs_seq_of_noRet rfl r6'
            obtain ⟨sb_sw, _, _, u8, hif_in, _⟩ := runs_seq_of_noRet rfl r7'
            exact ⟨sb_sw, _, _,
              runs_seq_iff.mpr (Or.inr ⟨_, _, _, u1,
                runs_seq_iff.mpr (Or.inr ⟨_, _, _, u2,
                  runs_seq_iff.mpr (Or.inr ⟨_, _, _, u3,
                    runs_seq_iff.mpr (Or.inr ⟨_, _, _, u4,
                      runs_seq_iff.mpr (Or.inr ⟨_, _, _, u5,
                        runs_seq_iff.mpr (Or.inr ⟨_, _, _, u6,
                          runs_seq_iff.mpr (Or.inr ⟨_, _, _, u7, u8, rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩),
              hif_in⟩
          obtain ⟨sb_sw, _, _, hdraw_run, hif_in⟩ := hbr_split
          obtain ⟨hsw_p, hw_sw_mem, hys_slice, hys_len, hys_lim, hys_val, hcand_odd, hcand_lt,
            hmem_or_out, sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw13, sw14⟩ :=
            findPrime_draw_cand_tape hrb_proc hw_sa hb1 hbw hq24 h1w h2w h3w h24w hq3_w haddr.2.2
              r0 r1 r2 r3 r4 r5 r6 h7z r8 hdraw_run
          set cand := (randBitsVal ω sa.pos w b 24 (q + 3)) ||| 1
          set lpV : ℕ := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
          obtain ⟨vib', _, hvib', hbr_in, _⟩ := runs_cond_iff.mp hif_in
          have hvib'_eq : vib' = if 2 ^ q ≤ cand then 1 else 0 := by
            simp only [Expr.eval, sw13, Option.some.injEq] at hvib'; exact hvib'.symm
          subst hvib'_eq
          have hfp_step : findPrimePure ω sa.pos w b q (rem + 1) mrRounds =
              if 2 ^ q ≤ cand then
                if testPrimeCandPure ω (sa.pos + 24 * w) w b lpV (lpV / b + 1) cand mrRounds then
                  (lpV, cand, sa.pos + 24 * w + mrRounds * (lpV / b + 1) * w)
                else
                  findPrimePure ω (sa.pos + 24 * w + mrRounds * (lpV / b + 1) * w) w b q rem mrRounds
              else findPrimePure ω (sa.pos + 24 * w) w b q rem mrRounds := rfl
          dsimp only
          rw [hfp_step]
          by_cases hge : 2 ^ q ≤ cand
          · simp only [hge, ↓reduceIte, one_ne_zero] at hbr_in ⊢
            obtain ⟨hsa1_p, sa1_0, sa1_1, sa1_2, sa1_3, sa1_4, sa1_5, sa1_6, sa1_8, sa1_7,
              hsa1_ok, hsa1_out⟩ :=
              findPrime_inband_tape D htry_proc hb1 h2b hq2 hq24 h49b hmr_w h1w hdisj haddr
                hsw_p hw_sw_mem hys_slice hys_len hys_lim hys_val hcand_odd hcand_lt hge
                sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw14 hbr_in
            obtain ⟨vt, hvt, _, rfl, _⟩ := runs_assign_iff.mp hinc
            have hvt_eq : vt = t + 1 := by
              have ht1 : t + 1 < 2 ^ w := by omega
              simp only [Expr.eval, BinOp.eval, sa1_8, h1w, ht1, ↓reduceIte, Option.some.injEq] at hvt
              exact hvt.symm
            subst hvt_eq
            have hih := ih (t + 1) _ sb _ (by omega) hw_s1'
              (by simp [sa1_0]) (by simp [sa1_1]) (by simp [sa1_2]) (by simp [sa1_3]) (by simp [sa1_4])
              (by simp [sa1_5]) (by simp [sa1_6]) (by simp) htail
            change sa1.regs 7 = if testPrimeCandPure ω (sa.pos + 24 * w) w b lpV (lpV / b + 1) cand mrRounds then lpV else 0 at sa1_7
            cases hok_b : testPrimeCandPure ω (sa.pos + 24 * w) w b lpV (lpV / b + 1) cand mrRounds with
            | true =>
              rw [hok_b] at sa1_7
              simp only [↓reduceIte] at sa1_7 ⊢
              have hlp_ne : lpV ≠ 0 := by dsimp only [lpV]; split_ifs <;> omega
              have hrest_eq := hih.1 (by simp [sa1_7, hlp_ne])
              refine ⟨fun h => absurd h7z h, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
              · rw [hrest_eq.1]; simp [sa1_7]
              · rw [hrest_eq.2.1]; exact hsa1_p
              · intro _; rw [hrest_eq.2.2]; exact hsa1_ok hok_b
              · intro a ha1 ha2 ha3
                rw [hrest_eq.2.2]; dsimp only
                rw [hsa1_out a ha1 ha2 ha3, hmem_or_out a ha3]
            | false =>
              rw [hok_b] at sa1_7
              simp only [Bool.false_eq_true, ↓reduceIte] at sa1_7 ⊢
              have hrest_eq := hih.2 (by simp [sa1_7])
              dsimp only at hrest_eq
              rw [hsa1_p] at hrest_eq
              refine ⟨fun h => absurd h7z h, fun _ => ⟨hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2.1, fun a ha1 ha2 ha3 => ?_⟩⟩
              rw [hrest_eq.2.2.2 a ha1 ha2 ha3, hsa1_out a ha1 ha2 ha3, hmem_or_out a ha3]
          · simp only [hge, ↓reduceIte] at hbr_in ⊢
            obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr_in
            obtain ⟨vt, hvt, _, rfl, _⟩ := runs_assign_iff.mp hinc
            have hvt_eq : vt = t + 1 := by
              have ht1 : t + 1 < 2 ^ w := by omega
              simp only [Expr.eval, BinOp.eval, sw8, h1w, ht1, ↓reduceIte, Option.some.injEq] at hvt
              exact hvt.symm
            subst hvt_eq
            have hih := ih (t + 1) _ sb _ (by omega) hw_s1'
              (by simp [sw0]) (by simp [sw1]) (by simp [sw2]) (by simp [sw3]) (by simp [sw4])
              (by simp [sw5]) (by simp [sw6]) (by simp) htail
            have hrest_eq := hih.2 (by simp [sw7])
            dsimp only at hrest_eq
            rw [hsw_p] at hrest_eq
            refine ⟨fun h => absurd h7z h, fun _ => ⟨hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2.1, fun a ha1 ha2 ha3 => ?_⟩⟩
            rw [hrest_eq.2.2.2 a ha1 ha2 ha3, hmem_or_out a ha3]
        · simp only [h7z, ↓reduceIte] at hbr0
          obtain ⟨_, rfl, _⟩ := runs_nop_iff.mp hbr0
          obtain ⟨vt, hvt, _, rfl, _⟩ := runs_assign_iff.mp hinc
          have hvt_eq : vt = t + 1 := by
            have ht1 : t + 1 < 2 ^ w := by omega
            simp only [Expr.eval, BinOp.eval, r8, h1w, ht1, ↓reduceIte, Option.some.injEq] at hvt
            exact hvt.symm
          subst hvt_eq
          have hih := ih (t + 1) _ sb _ (by omega) hw_s1'
            (by simp [r0]) (by simp [r1]) (by simp [r2]) (by simp [r3]) (by simp [r4])
            (by simp [r5]) (by simp [r6]) (by simp) htail
          have hrest_eq := hih.1 (by simp [h7z])
          refine ⟨fun _ => ⟨by simpa using hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2⟩, fun h => absurd h h7z⟩
  have hw_s2 : WordsOk w { mem := st.mem, regs := Function.update (Function.update st.regs 7 0) 8 0, pos := st.pos } :=
    ⟨fun r => by
      dsimp only
      by_cases h8 : r = 8
      · subst h8; simp [Nat.two_pow_pos w]
      · rw [Function.update_of_ne h8]
        by_cases h7 : r = 7
        · subst h7; simp [Nat.two_pow_pos w]
        · rw [Function.update_of_ne h7]; exact hw.1 r,
     hw.2⟩
  have hl := hloop_inv cands 0 _ s3 _ (by omega) hw_s2
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp [hregs, argRegs]) (by simp) hloop
  obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret
  have hvr_eq : vr = s3.regs 7 := by simp [Expr.eval] at hvr; exact hvr.symm
  subst hvr_eq
  have hl0 := hl.2 (by simp)
  rw [hst_eq]
  exact ⟨by rw [ho, hl0.1], hl0.2.1, hl0.2.2.1, hl0.2.2.2⟩

/-- Whenever `findPrimePure` succeeds (`logp ≠ 0`), `q ≤ logp ≤ q + 2` and `2 ^ q ≤ P`. -/
theorem findPrimePure_bounds (ω : ℕ → Bool) (pos w b q cands mrRounds : ℕ) :
    let r := findPrimePure ω pos w b q cands mrRounds
    r.1 ≠ 0 → q ≤ r.1 ∧ r.1 ≤ q + 2 ∧ 2 ^ q ≤ r.2.1 := by
  induction cands generalizing pos with
  | zero => simp [findPrimePure]
  | succ c ih =>
    dsimp only [findPrimePure]
    split_ifs <;> first | (intro _; dsimp only; refine ⟨by omega, by omega, by assumption⟩) | exact ih _

end Vizing.Dict
