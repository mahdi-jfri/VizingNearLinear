module

public import Mathlib.Data.Nat.Log
public import Vizing.Sec3Prog.Sec3ProbModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-drawn tape rejection-sampling model and multi-copy amplification (`Sec3Prob`)

Re-exports `Sec3ProbModel` (state-dependent while-loop Markov bound and `TriP.loop_retry`) and
provides the finite-tape rejection-sampling probability analysis for Lemma 3.2 (`bipartite.tex`):

* `tapeWords`, `countLt`, `tapeExtractSeq`, `coins_tapeEvent`, `card_tape_exhausted_le`,
  `card_tape_bad_le_of_mul`, `card_tape_bad_le_half`, `coins_singleCopy_fail_le_three_quarters`,
  `coins_multiCopy_fail_le_three_quarters_pow`, `three_quarters_pow_three_log_succ_le_inv`:
  models reading `cap = 8 * t` masked random words per parallel copy of Algorithm 1 from disjoint
  slices of `ω : ℕ → Bool`. Pairing the model's `singleWhileBudget` cutoff (Markov failure `≤ 1 / 2`)
  with `8 * t` masked draws per copy (rejection-sampling exhaustion `≤ 1 / 4` by Chebyshev's
  inequality) yields single-copy failure at most `3 / 4`, so `r = 3 * (Nat.log 2 (max n 2) + 1)`
  copies on disjoint slices fail simultaneously with probability at most
  `(3 / 4) ^ r ≤ (1 / 2) ^ (Nat.log 2 (max n 2) + 1) ≤ (max n 2)⁻¹`.
-/

@[expose] public section

namespace Vizing

namespace Sec3

open Vizing.Bipartite EdgeGraph WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### 2. Finite-tape rejection-sampling model and multi-copy amplification -/

/-- Read `cap` consecutive `b`-bit words (spaced `w` bits apart) from `ω` starting at bit `base`. -/
def tapeWords (w b base cap : ℕ) (ω : ℕ → Bool) : Fin cap → Fin (2 ^ b) :=
  fun i => ⟨readWord ω (base + i.1 * w) b, readWord_lt ω (base + i.1 * w) b⟩

/-- Exact probability of a specific tuple `f : Fin cap → Fin (2 ^ b)` appearing at `base`. -/
theorem coins_tapeWords_eq (w b base cap : ℕ) (hb : b ≤ w) (f : Fin cap → Fin (2 ^ b)) :
    coins {ω | tapeWords w b base cap ω = f} = ((2 ^ b : ENNReal) ^ cap)⁻¹ := by
  induction cap generalizing base with
  | zero =>
    have huniv : {ω | tapeWords w b base 0 ω = f} = Set.univ := by
      ext ω; simp [funext_iff]
    rw [huniv, measure_univ, pow_zero, inv_one]
  | succ cap ih =>
    let f0 : Fin (2 ^ b) := f 0
    let fTail : Fin cap → Fin (2 ^ b) := fun i => f i.succ
    have hsplit : {ω | tapeWords w b base (cap + 1) ω = f} =
        {ω | readWord ω base b = f0.1} ∩ {ω | tapeWords w b (base + w) cap ω = fTail} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, funext_iff, Fin.ext_iff, tapeWords, f0, fTail]
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun i => ?_⟩
        have hi := h i.succ
        simpa [show base + w + i.1 * w = base + (i.1 + 1) * w by ring] using hi
      · rintro ⟨h0, ht⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa using h0
        · intro j
          have hj := ht j
          simpa [show base + (j.1 + 1) * w = base + w + j.1 * w by ring] using hj
    have hdep1 : DependsOn (· ∈ {ω | readWord ω base b = f0.1}) {i | i < base + w} := by
      intro ω₁ ω₂ heq
      have hrw : readWord ω₁ base b = readWord ω₂ base b :=
        readWord_congr fun i _ hi => heq i (show i < base + w by omega)
      show (readWord ω₁ base b = f0.1) = (readWord ω₂ base b = f0.1)
      rw [hrw]
    have hdep2 : DependsOn (· ∈ {ω | tapeWords w b (base + w) cap ω = fTail}) {i | base + w ≤ i} := by
      intro ω₁ ω₂ heq
      have htw : tapeWords w b (base + w) cap ω₁ = tapeWords w b (base + w) cap ω₂ := by
        funext i; apply Fin.ext
        exact readWord_congr fun j hj _ => heq j (show base + w ≤ j by omega)
      show (tapeWords w b (base + w) cap ω₁ = fTail) =
        (tapeWords w b (base + w) cap ω₂ = fTail)
      rw [htw]
    rw [hsplit, coins_inter_eq_mul_lt_ge (base + w) hdep1 hdep2,
      coins_readWord_eq base b f0.1 f0.2, ih (base + w) fTail, pow_succ', ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]

/-- Any event determined by `tapeWords w b base cap ω` depends only on bits
`[base, base + cap * w)` and has exact measure `|filter P| / (2 ^ b) ^ cap`. -/
theorem coins_tapeEvent (w b base cap : ℕ) (hb : b ≤ w)
    (P : (Fin cap → Fin (2 ^ b)) → Prop) [DecidablePred P] :
    DependsOn (· ∈ {ω | P (tapeWords w b base cap ω)}) {j | base ≤ j ∧ j < base + cap * w} ∧
    coins {ω | P (tapeWords w b base cap ω)} =
      (((Finset.univ.filter P).card : ENNReal) / ((2 ^ b : ENNReal) ^ cap)) := by
  have hdep : DependsOn (· ∈ {ω | P (tapeWords w b base cap ω)}) {j | base ≤ j ∧ j < base + cap * w} := by
    intro ω₁ ω₂ heq
    have htw : tapeWords w b base cap ω₁ = tapeWords w b base cap ω₂ := by
      funext i; apply Fin.ext
      refine readWord_congr fun j hj₁ hj₂ => heq j ⟨by omega, ?_⟩
      have h1 : (i.1 + 1) * w ≤ cap * w := Nat.mul_le_mul_right w i.2
      rw [Nat.succ_mul] at h1
      omega
    show P (tapeWords w b base cap ω₁) = P (tapeWords w b base cap ω₂)
    rw [htw]
  refine ⟨hdep, ?_⟩
  have hunion : {ω | P (tapeWords w b base cap ω)} =
      ⋃ f ∈ Finset.univ.filter P, {ω | tapeWords w b base cap ω = f} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨tapeWords w b base cap ω, h, rfl⟩, fun ⟨_, hf, heq⟩ => heq ▸ hf⟩
  have hmeas : ∀ f : Fin cap → Fin (2 ^ b),
      MeasurableSet {ω | tapeWords w b base cap ω = f} := fun f => by
    refine measurableSet_of_dependsOn_finite
      (S := {j | base ≤ j ∧ j < base + cap * w})
      ((Set.finite_lt_nat (base + cap * w)).subset fun _ h => h.2) ?_
    intro ω₁ ω₂ heq
    have htw : tapeWords w b base cap ω₁ = tapeWords w b base cap ω₂ := by
      funext i; apply Fin.ext
      refine readWord_congr fun j hj₁ hj₂ => heq j ⟨by omega, ?_⟩
      have h1 : (i.1 + 1) * w ≤ cap * w := Nat.mul_le_mul_right w i.2
      rw [Nat.succ_mul] at h1
      omega
    show (tapeWords w b base cap ω₁ = f) = (tapeWords w b base cap ω₂ = f)
    rw [htw]
  rw [hunion, measure_biUnion_finset]
  · simp_rw [coins_tapeWords_eq w b base cap hb]
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro f₁ _ f₂ _ hne
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  · intro f _; exact hmeas f

/-- Indices in `Fin cap` where the masked word `f i` is accepted (`< k`). -/
def acceptedIndices {cap b : ℕ} (k : ℕ) (f : Fin cap → Fin (2 ^ b)) : Finset (Fin cap) :=
  Finset.univ.filter fun i => (f i).1 < k

/-- Number of accepted (`< k`) words in a finite tape `f : Fin cap → Fin (2 ^ b)`. -/
def countLt {cap b : ℕ} (k : ℕ) (f : Fin cap → Fin (2 ^ b)) : ℕ :=
  (acceptedIndices k f).card

/-- Extract the first `t` accepted (`< k`) values from `f : Fin cap → Fin (2 ^ b)` in increasing
index order, returning `none` if fewer than `t` entries are `< k`. -/
def tapeExtractSeq {cap b : ℕ} (k : ℕ) (f : Fin cap → Fin (2 ^ b)) (t : ℕ) :
    Option (Fin t → Fin k) :=
  let I := acceptedIndices k f
  if h : t ≤ I.card then
    some fun j : Fin t =>
      let idx : Fin cap := I.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 h⟩
      ⟨(f idx).1, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I rfl _)).2⟩
  else
    none

/-- Exact second-moment identity on `Fin cap → Fin (2 ^ b)` for the centered acceptance count
`(2 ^ b) * countLt k f - cap * k`. -/
private theorem sum_sq_centered_countLt {b : ℕ} (k : ℕ) (hkb : k ≤ 2 ^ b) (cap : ℕ) :
    ∑ f : Fin cap → Fin (2 ^ b),
      (((2 ^ b : ℤ) * (countLt k f : ℤ) - (cap : ℤ) * (k : ℤ)) ^ 2) =
    (cap : ℤ) * (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) * ((2 ^ b : ℤ) ^ cap) := by
  let Y : Fin (2 ^ b) → ℤ := fun x => if x.1 < k then (2 ^ b : ℤ) - (k : ℤ) else -(k : ℤ)
  have hY_sum : ∑ x : Fin (2 ^ b), Y x = 0 := by
    have hlt_card : (Finset.univ.filter fun x : Fin (2 ^ b) => x.1 < k).card = k := by
      have heq : (Finset.univ.filter fun x : Fin (2 ^ b) => x.1 < k) =
          (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hkb⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨x.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hax⟩ => hax ▸ ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hge_card : (Finset.univ.filter fun x : Fin (2 ^ b) => ¬ x.1 < k).card = 2 ^ b - k := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ b))))
        (p := fun x => x.1 < k)
      rw [hlt_card, Finset.card_univ, Fintype.card_fin] at h
      omega
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ b)))
      (fun x => x.1 < k) Y).symm
    rw [hsplit]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => x.1 < k), Y x =
        (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) := by
      have : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => x.1 < k), Y x = (2 ^ b : ℤ) - (k : ℤ) := by
        intro x hx; simp [Y, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hlt_card, nsmul_eq_mul]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => ¬ x.1 < k), Y x =
        ((2 ^ b - k : ℕ) : ℤ) * (-(k : ℤ)) := by
      have : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => ¬ x.1 < k), Y x = -(k : ℤ) := by
        intro x hx; simp [Y, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hge_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub hkb]
    push_cast; ring
  have hY_sq : ∑ x : Fin (2 ^ b), (Y x) ^ 2 = (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) * (2 ^ b : ℤ) := by
    have hlt_card : (Finset.univ.filter fun x : Fin (2 ^ b) => x.1 < k).card = k := by
      have heq : (Finset.univ.filter fun x : Fin (2 ^ b) => x.1 < k) =
          (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hkb⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨x.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hax⟩ => hax ▸ ha⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hge_card : (Finset.univ.filter fun x : Fin (2 ^ b) => ¬ x.1 < k).card = 2 ^ b - k := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ b))))
        (p := fun x => x.1 < k)
      rw [hlt_card, Finset.card_univ, Fintype.card_fin] at h
      omega
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ b)))
      (fun x => x.1 < k) (fun x => (Y x) ^ 2)).symm
    rw [hsplit]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => x.1 < k), (Y x) ^ 2 =
        (k : ℤ) * (((2 ^ b : ℤ) - (k : ℤ)) ^ 2) := by
      have : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => x.1 < k),
          (Y x) ^ 2 = ((2 ^ b : ℤ) - (k : ℤ)) ^ 2 := by
        intro x hx; simp [Y, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hlt_card, nsmul_eq_mul]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => ¬ x.1 < k), (Y x) ^ 2 =
        ((2 ^ b - k : ℕ) : ℤ) * ((-(k : ℤ)) ^ 2) := by
      have : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ b) => ¬ x.1 < k),
          (Y x) ^ 2 = (-(k : ℤ)) ^ 2 := by
        intro x hx; simp [Y, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hge_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub hkb]
    push_cast; ring
  -- Induct on `cap` using the sum of `Y (f i)`!
  have hsum_eq : ∀ n (f : Fin n → Fin (2 ^ b)),
      ∑ i : Fin n, Y (f i) = (2 ^ b : ℤ) * (countLt k f : ℤ) - (n : ℤ) * (k : ℤ) := by
    intro n f
    have h1 : ∑ i : Fin n, Y (f i) =
        ∑ i : Fin n, ((if (f i).1 < k then (2 ^ b : ℤ) else 0) - (k : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Y]; split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul]
    show (countLt k f : ℤ) * (2 ^ b : ℤ) - (n : ℤ) * (k : ℤ) = _
    ring
  have hind : ∀ n : ℕ,
      (∑ f : Fin n → Fin (2 ^ b), (∑ i : Fin n, Y (f i)) = 0) ∧
      (∑ f : Fin n → Fin (2 ^ b), (∑ i : Fin n, Y (f i)) ^ 2 =
        (n : ℤ) * (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) * ((2 ^ b : ℤ) ^ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq1 : ∑ f : Fin (n + 1) → Fin (2 ^ b), (∑ i : Fin (n + 1), Y (f i)) =
          ∑ p : Fin (2 ^ b) × (Fin n → Fin (2 ^ b)), (Y p.1 + ∑ i : Fin n, Y (p.2 i)) := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (2 ^ b))).symm _ _ fun f => ?_
        simp [Fin.sum_univ_succ, Fin.consEquiv, Fin.tail]
      have heq2 : ∑ f : Fin (n + 1) → Fin (2 ^ b), (∑ i : Fin (n + 1), Y (f i)) ^ 2 =
          ∑ p : Fin (2 ^ b) × (Fin n → Fin (2 ^ b)), (Y p.1 + ∑ i : Fin n, Y (p.2 i)) ^ 2 := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (2 ^ b))).symm _ _ fun f => ?_
        simp [Fin.sum_univ_succ, Fin.consEquiv, Fin.tail]
      constructor
      · rw [heq1, Fintype.sum_prod_type]
        simp_rw [Finset.sum_add_distrib, ih.1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, hY_sum]
        ring
      · rw [heq2, Fintype.sum_prod_type]
        have hexp : ∀ x : Fin (2 ^ b),
            ∑ g : Fin n → Fin (2 ^ b), (Y x + ∑ i : Fin n, Y (g i)) ^ 2 =
            ((2 ^ b : ℤ) ^ n) * (Y x) ^ 2 +
              (n : ℤ) * (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) * ((2 ^ b : ℤ) ^ n) := by
          intro x
          have hsq : ∀ g : Fin n → Fin (2 ^ b),
              (Y x + ∑ i : Fin n, Y (g i)) ^ 2 =
              (Y x) ^ 2 + (2 * Y x) * (∑ i : Fin n, Y (g i)) + (∑ i : Fin n, Y (g i)) ^ 2 := fun _ => by ring
          simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, mul_zero, add_zero, ih.2,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hY_sq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have h2 := (hind cap).2
  simp_rw [hsum_eq cap] at h2
  exact h2

/-- **Exhaustion bound for finite-tape rejection sampling**: when `k ≤ 2 ^ b < 2 * k`, `1 ≤ t`,
and `cap = 8 * t`, at most `1 / 4` of all tapes `f : Fin cap → Fin (2 ^ b)` have fewer than `t`
accepted (`< k`) entries. -/
theorem card_tape_exhausted_le {b k t : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b < 2 * k) (ht : 1 ≤ t) :
    4 * (Finset.univ.filter fun f : Fin (8 * t) → Fin (2 ^ b) => countLt k f < t).card ≤
      (2 ^ b) ^ (8 * t) := by
  set cap := 8 * t
  set E := Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) => countLt k f < t
  have h2b_pos : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
  have hpoint : ∀ f ∈ E,
      (9 * (t : ℤ) ^ 2 * ((2 ^ b : ℤ) ^ 2)) ≤
        ((2 ^ b : ℤ) * (countLt k f : ℤ) - (cap : ℤ) * (k : ℤ)) ^ 2 := by
    intro f hf
    have hlt : countLt k f < t := (Finset.mem_filter.mp hf).2
    have hdiff : 3 * (t : ℤ) * (2 ^ b : ℤ) ≤ (cap : ℤ) * (k : ℤ) - (2 ^ b : ℤ) * (countLt k f : ℤ) := by
      have hc1 : (countLt k f : ℤ) ≤ (t : ℤ) := by exact_mod_cast le_of_lt hlt
      have hc2 : (2 ^ b : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast le_of_lt h2k
      have hcap : (cap : ℤ) = 8 * (t : ℤ) := by simp [cap]
      rw [hcap]
      nlinarith
    have hnn : 0 ≤ 3 * (t : ℤ) * (2 ^ b : ℤ) := by positivity
    have hsq : (3 * (t : ℤ) * (2 ^ b : ℤ)) ^ 2 ≤
        ((cap : ℤ) * (k : ℤ) - (2 ^ b : ℤ) * (countLt k f : ℤ)) ^ 2 := by nlinarith
    have heq : ((2 ^ b : ℤ) * (countLt k f : ℤ) - (cap : ℤ) * (k : ℤ)) ^ 2 =
        ((cap : ℤ) * (k : ℤ) - (2 ^ b : ℤ) * (countLt k f : ℤ)) ^ 2 := by ring
    rw [heq]; linarith
  have hsum_lo : (E.card : ℤ) * (9 * (t : ℤ) ^ 2 * ((2 ^ b : ℤ) ^ 2)) ≤
      ∑ f : Fin cap → Fin (2 ^ b),
        (((2 ^ b : ℤ) * (countLt k f : ℤ) - (cap : ℤ) * (k : ℤ)) ^ 2) := by
    calc (E.card : ℤ) * (9 * (t : ℤ) ^ 2 * ((2 ^ b : ℤ) ^ 2))
        = ∑ _f ∈ E, (9 * (t : ℤ) ^ 2 * ((2 ^ b : ℤ) ^ 2)) := by simp
      _ ≤ ∑ f ∈ E, (((2 ^ b : ℤ) * (countLt k f : ℤ) - (cap : ℤ) * (k : ℤ)) ^ 2) :=
          Finset.sum_le_sum hpoint
      _ ≤ ∑ f : Fin cap → Fin (2 ^ b),
            (((2 ^ b : ℤ) * (countLt k f : ℤ) - (cap : ℤ) * (k : ℤ)) ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [sum_sq_centered_countLt k hkb cap] at hsum_lo
  have hamgm : 4 * (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) ≤ (2 ^ b : ℤ) ^ 2 := by
    have : 0 ≤ ((2 ^ b : ℤ) - 2 * (k : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hrhs : (cap : ℤ) * (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) * ((2 ^ b : ℤ) ^ cap) ≤
      2 * (t : ℤ) * ((2 ^ b : ℤ) ^ 2) * ((2 ^ b : ℤ) ^ cap) := by
    have hcap : (cap : ℤ) = 8 * (t : ℤ) := by simp [cap]
    rw [hcap]
    have hpow_nn : (0 : ℤ) ≤ (2 ^ b : ℤ) ^ cap := by positivity
    have ht_nn : (0 : ℤ) ≤ (t : ℤ) := by positivity
    have h1 : 8 * (t : ℤ) * (k : ℤ) * ((2 ^ b : ℤ) - (k : ℤ)) ≤ 2 * (t : ℤ) * ((2 ^ b : ℤ) ^ 2) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 hpow_nn
  have hcomb : (E.card : ℤ) * (9 * (t : ℤ) ^ 2 * ((2 ^ b : ℤ) ^ 2)) ≤
      2 * (t : ℤ) * ((2 ^ b : ℤ) ^ 2) * ((2 ^ b : ℤ) ^ cap) := le_trans hsum_lo hrhs
  have hfactor : (0 : ℤ) < (t : ℤ) * ((2 ^ b : ℤ) ^ 2) := by positivity
  have hcancel : (9 * (t : ℤ) * (E.card : ℤ)) * ((t : ℤ) * ((2 ^ b : ℤ) ^ 2)) ≤
      (2 * ((2 ^ b : ℤ) ^ cap)) * ((t : ℤ) * ((2 ^ b : ℤ) ^ 2)) := by linarith
  have h9 : 9 * (t : ℤ) * (E.card : ℤ) ≤ 2 * ((2 ^ b : ℤ) ^ cap) :=
    le_of_mul_le_mul_right hcancel hfactor
  have h4 : 4 * (E.card : ℤ) ≤ (2 ^ b : ℤ) ^ cap := by
    have ht1 : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hE_nn : (0 : ℤ) ≤ (E.card : ℤ) := by positivity
    nlinarith
  exact_mod_cast h4

/-- Fiber counting lemma: for a fixed subset `I ⊆ Fin cap` of size `t ≤ I.card`, the number of
tapes `f : Fin cap → Fin (2 ^ b)` with `acceptedIndices k f = I` whose extracted `t`-tuple lies in
`Bad` is `Bad.card * k ^ (I.card - t) * (2 ^ b - k) ^ (cap - I.card)`. -/
private theorem card_fiber_bad {cap b k t : ℕ} (hkb : k ≤ 2 ^ b)
    (Bad : Finset (Fin t → Fin k)) (I : Finset (Fin cap)) (hI : t ≤ I.card) :
    k ^ t * (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        acceptedIndices k f = I ∧
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad).card =
      Bad.card * (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        acceptedIndices k f = I).card := by
  classical
  -- Map `f` in the fiber `{acceptedIndices k f = I}` bijectively to `(I → Fin k) × (Iᶜ → Fin (2^b - k))`.
  let fiber := Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) => acceptedIndices k f = I
  let toProd : {f // f ∈ fiber} → (I → Fin k) × ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)) :=
    fun ⟨f, hf⟩ =>
      have hacc : acceptedIndices k f = I := (Finset.mem_filter.mp hf).2
      (fun i => ⟨(f i.1).1, (Finset.mem_filter.mp (show i.1 ∈ acceptedIndices k f by rw [hacc]; exact i.2)).2⟩,
       fun i => ⟨(f i.1).1 - k, by
         have hnot : ¬ (f i.1).1 < k := fun hlt => by
           have hm : i.1 ∈ acceptedIndices k f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
           rw [hacc] at hm
           exact i.2 hm
         have := (f i.1).2; omega⟩)
  let ofProd : (I → Fin k) × ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)) → {f // f ∈ fiber} :=
    fun ⟨g, h⟩ =>
      ⟨fun i => if hi : i ∈ I then ⟨(g ⟨i, hi⟩).1, lt_of_lt_of_le (g ⟨i, hi⟩).2 hkb⟩
                else ⟨(h ⟨i, hi⟩).1 + k, by have := (h ⟨i, hi⟩).2; omega⟩,
       by
         refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
         ext i; simp only [acceptedIndices, Finset.mem_filter, Finset.mem_univ, true_and]
         split_ifs with hi
         · exact ⟨fun _ => hi, fun _ => (g ⟨i, hi⟩).2⟩
         · exact ⟨fun hlt => by dsimp only at hlt; omega, fun hi' => absurd hi' hi⟩⟩
  have hbij : Function.Bijective toProd := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ofProd, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      have hacc : acceptedIndices k f = I := (Finset.mem_filter.mp hf).2
      apply Subtype.ext; funext i; apply Fin.ext
      simp only [ofProd, toProd]
      split_ifs with hi
      · rfl
      · have hnot : ¬ (f i).1 < k := fun hlt => hi (hacc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        dsimp only; omega
    · rintro ⟨g, h⟩
      apply Prod.ext
      · funext ⟨i, hi⟩; apply Fin.ext; simp [toProd, ofProd, hi]
      · funext ⟨i, hi⟩; apply Fin.ext; simp [toProd, ofProd, hi]
  -- Now express the extracted `t`-tuple purely in terms of `g : I → Fin k`!
  let emb : Fin t ↪ I :=
    ⟨fun j => ⟨I.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 hI⟩,
               Finset.orderEmbOfFin_mem I rfl _⟩,
     fun j₁ j₂ heq => by
       have hval : I.orderEmbOfFin rfl ⟨j₁.1, lt_of_lt_of_le j₁.2 hI⟩ =
                   I.orderEmbOfFin rfl ⟨j₂.1, lt_of_lt_of_le j₂.2 hI⟩ := congrArg Subtype.val heq
       have hinj := (I.orderEmbOfFin rfl).injective hval
       exact Fin.ext (by simpa using congrArg Fin.val hinj)⟩
  let extractG (g : I → Fin k) : Fin t → Fin k := fun j => g (emb j)
  have hcard_fiber : fiber.card =
      Fintype.card ((I → Fin k) × ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k))) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_of_bijective hbij
  have hcard_bad_fiber :
      (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        acceptedIndices k f = I ∧
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad).card =
      (Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad).card *
        Fintype.card ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)) := by
    let badSub := (Finset.univ : Finset {f // f ∈ fiber}).filter fun x => extractG (toProd x).1 ∈ Bad
    have h1 : (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        acceptedIndices k f = I ∧
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad).card = badSub.card := by
      refine Finset.card_bij (fun f hf => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩⟩)
        ?_ ?_ ?_
      · intro f hf
        obtain ⟨hacc, seq, hseq, hmem⟩ := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hseq_eq : seq = extractG (toProd ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩⟩).1 := by
          unfold tapeExtractSeq at hseq
          have hI' : t ≤ (acceptedIndices k f).card := hacc ▸ hI
          simp only [hI', ↓reduceDIte, Option.some.injEq] at hseq
          subst hseq
          funext j; apply Fin.ext
          simp only [extractG, toProd, emb]
          congr 2; subst hacc; rfl
        rwa [← hseq_eq]
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · rintro ⟨f, hf⟩ hbf
        have hacc : acceptedIndices k f = I := (Finset.mem_filter.mp hf).2
        have hmem : extractG (toProd ⟨f, hf⟩).1 ∈ Bad := (Finset.mem_filter.mp hbf).2
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc, extractG (toProd ⟨f, hf⟩).1, ?_, hmem⟩, rfl⟩
        unfold tapeExtractSeq
        have hI' : t ≤ (acceptedIndices k f).card := hacc ▸ hI
        simp only [hI', ↓reduceDIte, Option.some.injEq]
        funext j; apply Fin.ext
        simp only [extractG, toProd, emb]
        congr 2; subst hacc; rfl
    rw [h1]
    have h2 : badSub.card =
        ((Finset.univ : Finset ((I → Fin k) × ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)))).filter
          fun p => extractG p.1 ∈ Bad).card := by
      refine Finset.card_bij (fun x _ => toProd x) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro _ _ _ _ h; exact hbij.1 h
      · intro p hp
        obtain ⟨x, rfl⟩ := hbij.2 p
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
    rw [h2]
    have hprod : ((Finset.univ : Finset ((I → Fin k) × ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)))).filter
        fun p => extractG p.1 ∈ Bad) =
      (Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad) ×ˢ Finset.univ := by
      ext ⟨g, h⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ]
  -- Count `{g : I → Fin k | extractG g ∈ Bad}` by splitting `I` into `range emb` and its complement.
  have hcard_g : k ^ t * (Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad).card =
      Bad.card * Fintype.card (I → Fin k) := by
    let S_im : Finset I := Finset.univ.image emb
    have hS_card : S_im.card = t := by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
    let splitG : (I → Fin k) → (Fin t → Fin k) × ({x : I // x ∉ S_im} → Fin k) :=
      fun g => (extractG g, fun x => g x.1)
    have hsplit_bij : Function.Bijective splitG := by
      refine ⟨?_, ?_⟩
      · intro g₁ g₂ heq
        funext x
        by_cases hx : x ∈ S_im
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact congrFun (congrArg Prod.fst heq) j
        · exact congrFun (congrArg Prod.snd heq) ⟨x, hx⟩
      · rintro ⟨u, v⟩
        refine ⟨fun x => if hx : x ∈ S_im then u (Finset.mem_image.mp hx).choose else v ⟨x, hx⟩, ?_⟩
        apply Prod.ext
        · funext j
          have hj : emb j ∈ S_im := Finset.mem_image_of_mem _ (Finset.mem_univ j)
          simp only [splitG, extractG, hj, ↓reduceDIte]
          congr 1
          exact emb.injective (Finset.mem_image.mp hj).choose_spec.2
        · funext ⟨x, hx⟩
          simp [splitG, hx]
    have htot : Fintype.card (I → Fin k) = k ^ t * Fintype.card ({x : I // x ∉ S_im} → Fin k) := by
      rw [Fintype.card_of_bijective hsplit_bij, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hbad_g : (Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad).card =
        Bad.card * Fintype.card ({x : I // x ∉ S_im} → Fin k) := by
      have hbij2 : (Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad).card =
          (Bad ×ˢ (Finset.univ : Finset ({x : I // x ∉ S_im} → Fin k))).card := by
        refine Finset.card_bij (fun g _ => splitG g) ?_ ?_ ?_
        · intro g hg
          exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hg).2, Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact hsplit_bij.1 h
        · intro p hp
          obtain ⟨g, rfl⟩ := hsplit_bij.2 p
          exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hp).1⟩, rfl⟩
      rw [hbij2, Finset.card_product, Finset.card_univ]
    rw [hbad_g, htot]; ring
  rw [hcard_bad_fiber, hcard_fiber, Fintype.card_prod]
  calc k ^ t * ((Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad).card *
          Fintype.card ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)))
      = (k ^ t * (Finset.univ.filter fun g : I → Fin k => extractG g ∈ Bad).card) *
          Fintype.card ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)) := by ring
    _ = (Bad.card * Fintype.card (I → Fin k)) *
          Fintype.card ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k)) := by rw [hcard_g]
    _ = Bad.card * (Fintype.card (I → Fin k) *
          Fintype.card ({i : Fin cap // i ∉ I} → Fin (2 ^ b - k))) := by ring

/-- **General bad-sequence bound for finite-tape rejection sampling**: if `c * Bad.card ≤ k ^ t`,
then at most a `1 / c` fraction of all tapes `f : Fin cap → Fin (2 ^ b)` extract a `t`-tuple
belonging to `Bad`. -/
theorem card_tape_bad_le_of_mul {cap b k t c : ℕ} (hkb : k ≤ 2 ^ b) (hk1 : 1 ≤ k)
    (Bad : Finset (Fin t → Fin k)) (hBad : c * Bad.card ≤ k ^ t) :
    c * (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad).card ≤
      (2 ^ b) ^ cap := by
  classical
  set S := Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
    ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad
  have hfib : S.card = ∑ I ∈ (Finset.univ : Finset (Finset (Fin cap))),
      (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        acceptedIndices k f = I ∧
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f; simp [S]
    · intro I₁ _ I₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have htot : (2 ^ b) ^ cap = ∑ I ∈ (Finset.univ : Finset (Finset (Fin cap))),
      (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) => acceptedIndices k f = I).card := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun I : Finset (Fin cap) =>
          Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) => acceptedIndices k f = I) =
          Finset.univ := by ext f; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro I₁ _ I₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hkt_pos : 0 < k ^ t := pow_pos (by omega) t
  have hmul : k ^ t * S.card ≤ Bad.card * (2 ^ b) ^ cap := by
    rw [hfib, htot, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases hI : t ≤ I.card
    · exact le_of_eq (card_fiber_bad hkb Bad I hI)
    · have hempty : (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
          acceptedIndices k f = I ∧
          ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        obtain ⟨hacc, seq, hseq, _⟩ := (Finset.mem_filter.mp hf).2
        unfold tapeExtractSeq at hseq
        have : ¬ t ≤ (acceptedIndices k f).card := hacc ▸ hI
        simp [this] at hseq
      simp [hempty]
  have hc : k ^ t * (c * S.card) ≤ k ^ t * (2 ^ b) ^ cap := by
    calc k ^ t * (c * S.card) = c * (k ^ t * S.card) := by ring
      _ ≤ c * (Bad.card * (2 ^ b) ^ cap) := Nat.mul_le_mul_left c hmul
      _ = (c * Bad.card) * (2 ^ b) ^ cap := by ring
      _ ≤ k ^ t * (2 ^ b) ^ cap := Nat.mul_le_mul_right _ hBad
  exact Nat.le_of_mul_le_mul_left hc hkt_pos

/-- **Bad-sequence bound for finite-tape rejection sampling (`1 / 2` case)**. -/
theorem card_tape_bad_le_half {cap b k t : ℕ} (hkb : k ≤ 2 ^ b) (hk1 : 1 ≤ k)
    (Bad : Finset (Fin t → Fin k)) (hBad : 2 * Bad.card ≤ k ^ t) :
    2 * (Finset.univ.filter fun f : Fin cap → Fin (2 ^ b) =>
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad).card ≤
      (2 ^ b) ^ cap :=
  card_tape_bad_le_of_mul hkb hk1 Bad hBad

/-- Failure event for a single copy reading `8 * t` masked words starting at `base`: either fewer
than `t` words are `< k` or the extracted `t`-tuple lies in `Bad`. -/
def copyFailEvent (w b k base t : ℕ) (Bad : Finset (Fin t → Fin k)) : Set (ℕ → Bool) :=
  {ω | match tapeExtractSeq k (tapeWords w b base (8 * t) ω) t with
       | none => True
       | some seq => seq ∈ Bad}

/-- Choosing `r = Nat.log 2 (max n 2) + 1` copies gives `(1 / 2) ^ r ≤ (max n 2)⁻¹`. -/
theorem two_pow_neg_log_succ_le_inv (n : ℕ) :
    ((2 : ENNReal)⁻¹) ^ (Nat.log 2 (max n 2) + 1) ≤ ((max n 2 : ℕ) : ENNReal)⁻¹ := by
  rw [← ENNReal.inv_pow, ENNReal.inv_le_inv]
  have hlt : max n 2 ≤ 2 ^ (Nat.log 2 (max n 2) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) (max n 2)).le
  exact_mod_cast hlt

/-- **Single-copy failure bound `≤ 3 / 4`** at the model's `singleWhileBudget`: if
`1 ≤ k ≤ 2 ^ b < 2 * k`, `b ≤ w`, `1 ≤ t`, and `2 * Bad.card ≤ k ^ t`, then `copyFailEvent`
depends only on bits `[base, base + (8 * t) * w)` and has probability at most `3 / 4`
(`1 / 4` rejection exhaustion + `1 / 2` Markov failure). -/
theorem coins_singleCopy_fail_le_three_quarters {w b k base t : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b < 2 * k) (hb : b ≤ w) (ht : 1 ≤ t)
    (Bad : Finset (Fin t → Fin k)) (hBad : 2 * Bad.card ≤ k ^ t) :
    DependsOn (· ∈ copyFailEvent w b k base t Bad) {j | base ≤ j ∧ j < base + (8 * t) * w} ∧
    coins (copyFailEvent w b k base t Bad) ≤ (3 : ENNReal) / 4 := by
  classical
  let P : (Fin (8 * t) → Fin (2 ^ b)) → Prop := fun f =>
    match tapeExtractSeq k f t with
    | none => True
    | some seq => seq ∈ Bad
  have htape := coins_tapeEvent w b base (8 * t) hb P
  refine ⟨htape.1, ?_⟩
  rw [copyFailEvent, htape.2]
  have hsub : Finset.univ.filter P ⊆
      (Finset.univ.filter fun f : Fin (8 * t) → Fin (2 ^ b) => countLt k f < t) ∪
      (Finset.univ.filter fun f : Fin (8 * t) → Fin (2 ^ b) =>
        ∃ seq, tapeExtractSeq k f t = some seq ∧ seq ∈ Bad) := by
    intro f hf
    have hPf := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_union]
    cases h : tapeExtractSeq k f t with
    | none =>
      left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold tapeExtractSeq at h
      dsimp only at h
      split_ifs at h with hge
      exact Nat.lt_of_not_ge hge
    | some seq =>
      right
      simp only [P, h] at hPf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, seq, h, hPf⟩
  have hcard1 := card_tape_exhausted_le hk1 hkb h2k ht
  have hcard2 := card_tape_bad_le_half (cap := 8 * t) hkb hk1 Bad hBad
  have hcard_le : 4 * (Finset.univ.filter P).card ≤ 3 * (2 ^ b) ^ (8 * t) := by
    have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hpow_ne0 : ((2 ^ b : ENNReal) ^ (8 * t)) ≠ 0 := by positivity
  have hpow_top : ((2 ^ b : ENNReal) ^ (8 * t)) ≠ ⊤ := by simp
  rw [ENNReal.div_le_iff_le_mul (Or.inl hpow_ne0) (Or.inl hpow_top)]
  have hmul4 : (4 : ENNReal) * ((Finset.univ.filter P).card : ENNReal) ≤
      (3 : ENNReal) * ((2 ^ b : ENNReal) ^ (8 * t)) := by exact_mod_cast hcard_le
  calc ((Finset.univ.filter P).card : ENNReal)
      = (4 : ENNReal)⁻¹ * ((4 : ENNReal) * ((Finset.univ.filter P).card : ENNReal)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (4 : ENNReal)⁻¹ * ((3 : ENNReal) * ((2 ^ b : ENNReal) ^ (8 * t))) := by gcongr
    _ = ((3 : ENNReal) / 4) * ((2 ^ b : ENNReal) ^ (8 * t)) := by
        rw [div_eq_mul_inv]; ring

/-- **Multi-copy amplification (per-copy half-Markov bad sets)**: for `r` copies reading disjoint
blocks of `8 * t` masked words with `2 * (Bad j).card ≤ k ^ t`, the probability that all `r` copies
simultaneously fail is at most `(3 / 4) ^ r`. -/
theorem coins_multiCopy_fail_le_three_quarters_pow {w b k base t : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b < 2 * k) (hb : b ≤ w) (ht : 1 ≤ t)
    {r : ℕ} (Bad : Fin r → Finset (Fin t → Fin k))
    (hBad : ∀ j, 2 * (Bad j).card ≤ k ^ t) :
    coins (⋂ j : Fin r, copyFailEvent w b k (base + j.1 * (8 * t) * w) t (Bad j)) ≤
      ((3 : ENNReal) / 4) ^ r := by
  induction r generalizing base with
  | zero => simp
  | succ r ih =>
    let splitPt := base + (8 * t) * w
    have hinter : (⋂ j : Fin (r + 1), copyFailEvent w b k (base + j.1 * (8 * t) * w) t (Bad j)) =
        copyFailEvent w b k base t (Bad 0) ∩
          (⋂ j : Fin r, copyFailEvent w b k (splitPt + j.1 * (8 * t) * w) t (Bad j.succ)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun j => ?_⟩
        have hj := h j.succ
        simpa only [splitPt, Fin.val_succ, show base + (j.1 + 1) * (8 * t) * w =
          base + (8 * t) * w + j.1 * (8 * t) * w by ring] using hj
      · rintro ⟨h0, htail⟩ j
        refine Fin.cases ?_ ?_ j
        · simpa using h0
        · intro i
          have hi := htail i
          simpa only [splitPt, Fin.val_succ, show base + (8 * t) * w + i.1 * (8 * t) * w =
            base + (i.1 + 1) * (8 * t) * w by ring] using hi
    have hsingle := coins_singleCopy_fail_le_three_quarters (base := base) hk1 hkb h2k hb ht
      (Bad 0) (hBad 0)
    have hdep1 : DependsOn (· ∈ copyFailEvent w b k base t (Bad 0)) {i | i < splitPt} :=
      hsingle.1.mono fun _ hi => (Set.mem_ofPred_eq.mp hi).2
    have hdep2 : DependsOn (· ∈ ⋂ j : Fin r, copyFailEvent w b k (splitPt + j.1 * (8 * t) * w) t (Bad j.succ))
        {i | splitPt ≤ i} := by
      intro ω₁ ω₂ heq
      apply propext
      change ω₁ ∈ (⋂ j : Fin r, copyFailEvent w b k (splitPt + j.1 * (8 * t) * w) t (Bad j.succ)) ↔
        ω₂ ∈ (⋂ j : Fin r, copyFailEvent w b k (splitPt + j.1 * (8 * t) * w) t (Bad j.succ))
      simp only [Set.mem_iInter]
      refine forall_congr' fun j => ?_
      have hj := (coins_singleCopy_fail_le_three_quarters (base := splitPt + j.1 * (8 * t) * w)
        hk1 hkb h2k hb ht (Bad j.succ) (hBad j.succ)).1
      have hprop := hj (x := ω₁) (y := ω₂) fun i hi => heq i (show splitPt ≤ i by
        have := (Set.mem_ofPred_eq.mp hi).1; omega)
      exact hprop.to_iff
    rw [hinter, coins_inter_eq_mul_lt_ge splitPt hdep1 hdep2, pow_succ']
    exact mul_le_mul' hsingle.2 (ih (base := splitPt) (fun j => Bad j.succ) (fun j => hBad j.succ))

/-- Choosing `r = 3 * (Nat.log 2 (max n 2) + 1)` copies gives `(3 / 4) ^ r ≤ (max n 2)⁻¹`
(since `(3 / 4) ^ 3 = 27 / 64 ≤ 1 / 2`). -/
theorem three_quarters_pow_three_log_succ_le_inv (n : ℕ) :
    ((3 : ENNReal) / 4) ^ (3 * (Nat.log 2 (max n 2) + 1)) ≤ ((max n 2 : ℕ) : ENNReal)⁻¹ := by
  have hcube : ((3 : ENNReal) / 4) ^ 3 ≤ (2 : ENNReal)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    have h64 : ((4 : ENNReal) ^ 3) ≠ 0 := by norm_num
    have h64t : ((4 : ENNReal) ^ 3) ≠ ⊤ := by norm_num
    rw [ENNReal.div_le_iff_le_mul (Or.inl h64) (Or.inl h64t)]
    have h2 : (2 : ENNReal) * (3 : ENNReal) ^ 3 ≤ (4 : ENNReal) ^ 3 := by norm_num
    calc (3 : ENNReal) ^ 3
        = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * (3 : ENNReal) ^ 3) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ENNReal)⁻¹ * (4 : ENNReal) ^ 3 := by gcongr
  rw [pow_mul]
  exact le_trans (pow_le_pow_left' hcube _) (two_pow_neg_log_succ_le_inv n)


end Sec3

end Vizing
