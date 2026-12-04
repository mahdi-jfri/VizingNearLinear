module

public import Vizing.Dict.HashMath
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Falling-factorial bucket load bounds for `d`-wise independent hashing

This file proves the pure-`ℕ` falling-factorial bound `sum_descFactorial_load_le` for bucket loads
under `d`-wise independent polynomial hashing modulo `s`, and derives the two Markov bounds used
in Proposition 5.6:

1. `card_bucketLoad_ge_le`: bounds `#{a | M ≤ bucketLoad s K a c}` (`Bad_max`).
2. `card_bufferOverflow_le`: bounds `#{a | B ≤ bucketLoad s Q a c}` for a small buffer set `Q`
   of size `≤ W` (`Bad_Q`).
-/

@[expose] public section

namespace Vizing.Dict

open Finset

/-- Hash a key `z : ZMod p` into `[0, s)` via a degree-`< d` polynomial `a`. -/
def polyHash {p d : ℕ} (s : ℕ) (a : Fin d → ZMod p) (z : ZMod p) : ℕ :=
  (polyEval a z).val % s

/-- Number of keys in `K` mapped to bucket `c` by `polyHash s a`. -/
def bucketLoad {p d : ℕ} (s : ℕ) (K : Finset (ZMod p)) (a : Fin d → ZMod p) (c : ℕ) : ℕ :=
  (K.filter fun z => polyHash s a z = c).card

/-- For `t ≤ d` distinct points `zs : Fin t → ZMod p` and bucket `c`, the number of polynomials
`a : Fin d → ZMod p` mapping every `zs i` into bucket `c` is at most `(p / s + 1)^t * p^(d - t)`. -/
theorem card_polyHash_all_eq_le {p d t s : ℕ} [Fact p.Prime] (ht : t ≤ d)
    {zs : Fin t → ZMod p} (hinj : Function.Injective zs) (c : ℕ) :
    ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
      ∀ i : Fin t, polyHash s a (zs i) = c).card ≤ (p / s + 1) ^ t * p ^ (d - t) := by
  let B : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c
  let Targets : Finset (Fin t → ZMod p) := Fintype.piFinset fun (_ : Fin t) => B
  have hpart :
      ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        ∀ i : Fin t, polyHash s a (zs i) = c).card =
      ∑ ys ∈ Targets, ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        ∀ i : Fin t, polyEval a (zs i) = ys i).card := by
    have hmap : ∀ a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter
        (fun a => ∀ i : Fin t, polyHash s a (zs i) = c),
        (fun i : Fin t => polyEval a (zs i)) ∈ Targets := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      simp only [Targets, Fintype.mem_piFinset, B, mem_filter, mem_univ, true_and]
      exact ha
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun ys hys => ?_
    congr 1; ext a
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun i => ?_, h⟩
      have hi := (Fintype.mem_piFinset.mp hys) i
      simp only [B, mem_filter, mem_univ, true_and] at hi
      simpa only [polyHash, h i] using hi
  rw [hpart]
  have hterm : ∀ ys ∈ Targets,
      ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        ∀ i : Fin t, polyEval a (zs i) = ys i).card = p ^ (d - t) :=
    fun ys _ => card_polyEval_eq ht hinj ys
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  calc Targets.card
      = ∏ _i : Fin t, B.card := Fintype.card_piFinset _
    _ = B.card ^ t := by simp
    _ ≤ (p / s + 1) ^ t := Nat.pow_le_pow_left card_mod_eq_le t

/-- The `t`-th falling factorial of `S.card` equals the number of injective tuples `Fin t → S`. -/
private theorem descFactorial_eq_card_inj {α : Type*} [DecidableEq α] (S : Finset α) (t : ℕ) :
    S.card.descFactorial t =
      ((Fintype.piFinset fun (_ : Fin t) => S).filter Function.Injective).card := by
  induction t with
  | zero =>
    simp only [Nat.descFactorial_zero]
    have huniv : ((Fintype.piFinset fun (_ : Fin 0) => S).filter Function.Injective) =
        {Fin.elim0} := by
      ext f
      simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [huniv, Finset.card_singleton]
  | succ t ih =>
    rw [Nat.descFactorial_succ, ih]
    let T := (Fintype.piFinset fun (_ : Fin t) => S).filter Function.Injective
    let T' := (Fintype.piFinset fun (_ : Fin (t + 1)) => S).filter Function.Injective
    have hmap : ∀ f ∈ T', Fin.init f ∈ T := by
      intro f hf
      simp only [T, T', mem_filter, Fintype.mem_piFinset] at hf ⊢
      exact ⟨fun i => hf.1 i.castSucc, fun i j hij => Fin.castSucc_injective t (hf.2 hij)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfiber : ∀ g ∈ T, (T'.filter fun f => Fin.init f = g).card = S.card - t := by
      intro g hg
      simp only [T, mem_filter, Fintype.mem_piFinset] at hg
      let img := Finset.univ.image g
      have himg_sub : img ⊆ S := by
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hg.1 i
      have himg_card : img.card = t := by
        rw [Finset.card_image_of_injective _ hg.2, Finset.card_fin]
      have hbij : (T'.filter fun f => Fin.init f = g).card = (S \ img).card := by
        refine Finset.card_bij (fun f _ => f (Fin.last t)) ?_ ?_ ?_
        · intro f hf
          simp only [T', mem_filter, Fintype.mem_piFinset] at hf
          rw [mem_sdiff]
          refine ⟨hf.1.1 (Fin.last t), fun hmem => ?_⟩
          obtain ⟨i, _, hi⟩ := mem_image.mp hmem
          have hgi : f i.castSucc = f (Fin.last t) := by
            have := congrFun hf.2 i
            simpa [Fin.init] using this.trans hi
          exact Fin.castSucc_ne_last i (hf.1.2 hgi)
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [T', mem_filter] at hf₁ hf₂
          funext i
          refine Fin.lastCases heq (fun j => ?_) i
          have h1 : f₁ j.castSucc = g j := congrFun hf₁.2 j
          have h2 : f₂ j.castSucc = g j := congrFun hf₂.2 j
          exact h1.trans h2.symm
        · intro x hx
          rw [mem_sdiff] at hx
          refine ⟨Fin.snoc (α := fun _ => α) g x, ?_, by simp⟩
          simp only [T', mem_filter, Fintype.mem_piFinset]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa using hx.1
            · simpa using hg.1 j
          · intro i j
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd (mem_image.mpr ⟨j', mem_univ _, h.symm⟩) hx.2
            · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
              · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact absurd (mem_image.mpr ⟨i', mem_univ _, h⟩) hx.2
              · simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (hg.2 h)
          · funext i; simp [Fin.init]
      rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Falling-factorial moment of bucket load (pure `ℕ`)**:
for prime `p`, `0 < s ≤ p`, `t ≤ d`, `K : Finset (ZMod p)`, and any bucket `c`:
`s^t * ∑ a, (bucketLoad s K a c).descFactorial t ≤ K.card^t * 2^t * p^d`. -/
theorem sum_descFactorial_load_le {p d t s : ℕ} [Fact p.Prime] (hsp : s ≤ p)
    (ht : t ≤ d) (K : Finset (ZMod p)) (c : ℕ) :
    s ^ t * ∑ a : Fin d → ZMod p, (bucketLoad s K a c).descFactorial t ≤
      K.card ^ t * 2 ^ t * p ^ d := by
  let InjK := (Fintype.piFinset fun (_ : Fin t) => K).filter Function.Injective
  have hswap :
      ∑ a : Fin d → ZMod p, (bucketLoad s K a c).descFactorial t =
      ∑ zs ∈ InjK, ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        ∀ i : Fin t, polyHash s a (zs i) = c).card := by
    calc ∑ a : Fin d → ZMod p, (bucketLoad s K a c).descFactorial t
        = ∑ a : Fin d → ZMod p,
            ((Fintype.piFinset fun (_ : Fin t) => K.filter fun z => polyHash s a z = c).filter
              Function.Injective).card := by
            refine Finset.sum_congr rfl fun a _ => descFactorial_eq_card_inj _ t
      _ = ∑ a : Fin d → ZMod p,
            (InjK.filter fun zs => ∀ i : Fin t, polyHash s a (zs i) = c).card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; ext zs
            simp only [InjK, mem_filter, Fintype.mem_piFinset, forall_and]
            tauto
      _ = ∑ a : Fin d → ZMod p, ∑ zs ∈ InjK,
            if ∀ i : Fin t, polyHash s a (zs i) = c then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.card_filter _ _
      _ = ∑ zs ∈ InjK, ∑ a : Fin d → ZMod p,
            if ∀ i : Fin t, polyHash s a (zs i) = c then 1 else 0 := Finset.sum_comm
      _ = ∑ zs ∈ InjK, ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
            ∀ i : Fin t, polyHash s a (zs i) = c).card := by
            refine Finset.sum_congr rfl fun zs _ => (Finset.card_filter _ _).symm
  rw [hswap, Finset.mul_sum]
  have hInj_card : InjK.card ≤ K.card ^ t := by
    calc InjK.card
        ≤ (Fintype.piFinset fun (_ : Fin t) => K).card := Finset.card_filter_le _ _
      _ = ∏ _i : Fin t, K.card := Fintype.card_piFinset _
      _ = K.card ^ t := by simp
  have hterm : ∀ zs ∈ InjK,
      s ^ t * ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        ∀ i : Fin t, polyHash s a (zs i) = c).card ≤ 2 ^ t * p ^ d := by
    intro zs hzs
    have hinj : Function.Injective zs := (mem_filter.mp hzs).2
    have h1 := card_polyHash_all_eq_le (s := s) ht hinj c
    have h2 : ((p / s + 1) * s) ^ t ≤ (2 * p) ^ t :=
      Nat.pow_le_pow_left (bucket_count_mul_le hsp) t
    calc s ^ t * ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
            ∀ i : Fin t, polyHash s a (zs i) = c).card
        ≤ s ^ t * ((p / s + 1) ^ t * p ^ (d - t)) := Nat.mul_le_mul_left _ h1
      _ = ((p / s + 1) * s) ^ t * p ^ (d - t) := by rw [mul_pow]; ring
      _ ≤ (2 * p) ^ t * p ^ (d - t) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ t * (p ^ t * p ^ (d - t)) := by rw [mul_pow]; ring
      _ = 2 ^ t * p ^ d := by rw [← pow_add, Nat.add_sub_cancel' ht]
  calc ∑ zs ∈ InjK, s ^ t * ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
          ∀ i : Fin t, polyHash s a (zs i) = c).card
      ≤ ∑ _zs ∈ InjK, 2 ^ t * p ^ d := Finset.sum_le_sum hterm
    _ = InjK.card * (2 ^ t * p ^ d) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ K.card ^ t * (2 ^ t * p ^ d) := Nat.mul_le_mul_right _ hInj_card
    _ = K.card ^ t * 2 ^ t * p ^ d := by ring

/-- **Max-bucket Markov bound (pure `ℕ`)**:
if `K.card ≤ s`, `s ≤ p`, `t ≤ d`, and `t ≤ M`, then
`#{a | M ≤ bucketLoad s K a c} * (M - t)^t ≤ 2^t * p^d`. -/
theorem card_bucketLoad_ge_le {p d t s M : ℕ} [Fact p.Prime] (hs : 0 < s) (hsp : s ≤ p)
    (ht : t ≤ d) {K : Finset (ZMod p)} (hK : K.card ≤ s) (c : ℕ) :
    ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => M ≤ bucketLoad s K a c).card *
      (M - t) ^ t ≤ 2 ^ t * p ^ d := by
  have hmono : ∀ (a : Fin d → ZMod p),
      M ≤ bucketLoad s K a c → (M - t) ^ t ≤ (bucketLoad s K a c).descFactorial t := by
    intro a ha
    have h1 : ∀ m, (m - t) ^ t ≤ m.descFactorial t := by
      intro m
      rw [Nat.descFactorial_eq_prod_range]
      calc (m - t) ^ t = ∏ _i ∈ Finset.range t, (m - t) := by simp
        _ ≤ ∏ i ∈ Finset.range t, (m - i) :=
            Finset.prod_le_prod fun i hi => by have := mem_range.mp hi; omega
    exact le_trans (Nat.pow_le_pow_left (by omega) t) (h1 (bucketLoad s K a c))
  have hmarkov :
      ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => M ≤ bucketLoad s K a c).card *
        (M - t) ^ t ≤ ∑ a : Fin d → ZMod p, (bucketLoad s K a c).descFactorial t := by
    calc ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => M ≤ bucketLoad s K a c).card *
            (M - t) ^ t
        = ∑ _a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter (fun a => M ≤ bucketLoad s K a c),
            (M - t) ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter (fun a => M ≤ bucketLoad s K a c),
            (bucketLoad s K a c).descFactorial t :=
          Finset.sum_le_sum fun a ha => hmono a (mem_filter.mp ha).2
      _ ≤ ∑ a : Fin d → ZMod p, (bucketLoad s K a c).descFactorial t :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum := sum_descFactorial_load_le hsp ht K c
  have hst_pos : 0 < s ^ t := pow_pos hs t
  have hmul :
      s ^ t * (((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => M ≤ bucketLoad s K a c).card *
        (M - t) ^ t) ≤ s ^ t * (2 ^ t * p ^ d) := by
    calc s ^ t * (((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => M ≤ bucketLoad s K a c).card *
            (M - t) ^ t)
        ≤ s ^ t * ∑ a : Fin d → ZMod p, (bucketLoad s K a c).descFactorial t :=
            Nat.mul_le_mul_left _ hmarkov
      _ ≤ K.card ^ t * 2 ^ t * p ^ d := hsum
      _ ≤ s ^ t * 2 ^ t * p ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK t))
      _ = s ^ t * (2 ^ t * p ^ d) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hst_pos

/-- **Buffer-overflow Markov bound (pure `ℕ`)**:
for any set `Q` of size `|Q| ≤ W`, capacity `B ≤ d`, and bucket `c`:
`#{a | B ≤ bucketLoad s Q a c} * B.factorial * s^B ≤ W^B * 2^B * p^d`. -/
theorem card_bufferOverflow_le {p d B s W : ℕ} [Fact p.Prime] (hsp : s ≤ p)
    (hB : B ≤ d) {Q : Finset (ZMod p)} (hQ : Q.card ≤ W) (c : ℕ) :
    ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => B ≤ bucketLoad s Q a c).card *
      B.factorial * s ^ B ≤ W ^ B * 2 ^ B * p ^ d := by
  have hmarkov :
      ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => B ≤ bucketLoad s Q a c).card *
        B.factorial ≤ ∑ a : Fin d → ZMod p, (bucketLoad s Q a c).descFactorial B := by
    calc ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => B ≤ bucketLoad s Q a c).card *
            B.factorial
        = ∑ _a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter (fun a => B ≤ bucketLoad s Q a c),
            B.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter (fun a => B ≤ bucketLoad s Q a c),
            (bucketLoad s Q a c).descFactorial B :=
          Finset.sum_le_sum fun a ha => by
            have hle : B ≤ bucketLoad s Q a c := (mem_filter.mp ha).2
            rw [← Nat.descFactorial_self B, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
            exact Finset.prod_le_prod fun i _ => Nat.sub_le_sub_right hle i
      _ ≤ ∑ a : Fin d → ZMod p, (bucketLoad s Q a c).descFactorial B :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum := sum_descFactorial_load_le hsp hB Q c
  calc ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => B ≤ bucketLoad s Q a c).card *
          B.factorial * s ^ B
      = s ^ B * (((Finset.univ : Finset (Fin d → ZMod p)).filter fun a => B ≤ bucketLoad s Q a c).card *
          B.factorial) := by ring
    _ ≤ s ^ B * ∑ a : Fin d → ZMod p, (bucketLoad s Q a c).descFactorial B :=
          Nat.mul_le_mul_left _ hmarkov
    _ ≤ Q.card ^ B * 2 ^ B * p ^ d := hsum
    _ ≤ W ^ B * 2 ^ B * p ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ B))

end Vizing.Dict
