module

public import Vizing.Dict.BucketMoments
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Centered collision kernel and spanning-forest sum bound

Defines `bucketProb`, `collisionProb`, and `centeredKernel` for polynomial hashing modulo `s`,
and proves the spanning-forest ordering (`exists_spanning_forest_ordering`) and forest absolute-sum
bound (`sum_forest_abs_le`) used by `Vizing.Dict.MomentMath`.
-/

@[expose] public section

namespace Vizing.Dict

open Finset
/-! ### Centered collision kernel -/

/-- Exact marginal probability of bucket `c` under `x ↦ x.val % s` on `ZMod p`. -/
noncomputable def bucketProb (p s c : ℕ) [NeZero p] : ℝ :=
  (((Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c).card : ℝ) / (p : ℝ)

/-- Sum of squared bucket probabilities `∑_{c < s} bucketProb p s c ^ 2`. -/
noncomputable def collisionProb (p s : ℕ) [NeZero p] : ℝ :=
  ∑ c ∈ Finset.range s, bucketProb p s c ^ 2

/-- Centered collision kernel `Z(u, v)` on residues `u, v : ZMod p`. -/
noncomputable def centeredKernel (p s : ℕ) [NeZero p] (u v : ZMod p) : ℝ :=
  (if u.val % s = v.val % s then (1 : ℝ) else 0) -
    bucketProb p s (u.val % s) - bucketProb p s (v.val % s) + collisionProb p s

private theorem bucketProb_nonneg (p s c : ℕ) [NeZero p] : 0 ≤ bucketProb p s c := by
  unfold bucketProb; positivity

private theorem bucketProb_le_one (p s c : ℕ) [NeZero p] : bucketProb p s c ≤ 1 := by
  unfold bucketProb
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  rw [div_le_one hp]
  have hle : ((Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c).card ≤ p := by
    calc ((Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c).card
        ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_filter_le _ _
      _ = p := ZMod.card p
  exact_mod_cast hle

theorem bucketProb_le_two_div {p s : ℕ} [NeZero p] (hs : 0 < s) (hsp : s ≤ p) (c : ℕ) :
    bucketProb p s c ≤ 2 / (s : ℝ) := by
  unfold bucketProb
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [div_le_div_iff₀ hp hs_r]
  have h3 : ((Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c).card * s ≤ 2 * p :=
    le_trans (Nat.mul_le_mul_right s card_mod_eq_le) (bucket_count_mul_le hsp)
  exact_mod_cast h3

private theorem sum_bucketProb_eq_one {p s : ℕ} [NeZero p] (hs : 0 < s) :
    ∑ c ∈ Finset.range s, bucketProb p s c = 1 := by
  unfold bucketProb
  rw [← Finset.sum_div]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [div_eq_one_iff_eq hp]
  have hcard : ∑ c ∈ Finset.range s,
      ((Finset.univ : Finset (ZMod p)).filter fun x => x.val % s = c).card = p := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p => x.val % s)
      (fun x _ => mem_range.mpr (Nat.mod_lt x.val hs)), Finset.card_univ, ZMod.card]
  exact_mod_cast hcard

theorem collisionProb_nonneg (p s : ℕ) [NeZero p] : 0 ≤ collisionProb p s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem collisionProb_le_two_div {p s : ℕ} [NeZero p] (hs : 0 < s) (hsp : s ≤ p) :
    collisionProb p s ≤ 2 / (s : ℝ) := by
  unfold collisionProb
  calc ∑ c ∈ Finset.range s, bucketProb p s c ^ 2
      ≤ ∑ c ∈ Finset.range s, (2 / (s : ℝ)) * bucketProb p s c := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (bucketProb_le_two_div hs hsp c) (bucketProb_nonneg p s c)
    _ = (2 / (s : ℝ)) * ∑ c ∈ Finset.range s, bucketProb p s c := (Finset.mul_sum _ _ _).symm
    _ = 2 / (s : ℝ) := by rw [sum_bucketProb_eq_one hs, mul_one]

theorem abs_centeredKernel_le_two {p s : ℕ} [NeZero p] (hs : 0 < s) (u v : ZMod p) :
    |centeredKernel p s u v| ≤ 2 := by
  unfold centeredKernel
  have hu0 := bucketProb_nonneg p s (u.val % s)
  have hu1 := bucketProb_le_one p s (u.val % s)
  have hv0 := bucketProb_nonneg p s (v.val % s)
  have hv1 := bucketProb_le_one p s (v.val % s)
  have hc0 := collisionProb_nonneg p s
  have hc1 : collisionProb p s ≤ 1 := by
    unfold collisionProb
    calc ∑ c ∈ Finset.range s, bucketProb p s c ^ 2
        ≤ ∑ c ∈ Finset.range s, bucketProb p s c := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [sq]
            exact mul_le_of_le_one_left (bucketProb_nonneg p s c) (bucketProb_le_one p s c)
      _ = 1 := sum_bucketProb_eq_one hs
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem centeredKernel_symm (p s : ℕ) [NeZero p] (u v : ZMod p) :
    centeredKernel p s u v = centeredKernel p s v u := by
  unfold centeredKernel
  by_cases h : u.val % s = v.val % s
  · rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), ite_eq_left_iff.mpr (fun h' => absurd h.symm h')]; ring
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun h' => absurd h'.symm h)]; ring

private theorem sum_bucketProb_zmod {p s : ℕ} [NeZero p] (hs : 0 < s) :
    ∑ v : ZMod p, bucketProb p s (v.val % s) = (p : ℝ) * collisionProb p s := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p)))
    (t := Finset.range s) (g := fun v : ZMod p => v.val % s)
    (fun v _ => mem_range.mpr (Nat.mod_lt v.val hs))
    (f := fun v : ZMod p => bucketProb p s (v.val % s))
  rw [← hfib, collisionProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcongr : ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (fun v => v.val % s = c),
      bucketProb p s (v.val % s) =
      ∑ _v ∈ (Finset.univ : Finset (ZMod p)).filter (fun v => v.val % s = c),
      bucketProb p s c := Finset.sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, bucketProb, sq]
  field_simp

private theorem sum_indicator_zmod {p s : ℕ} [NeZero p] (u : ZMod p) :
    ∑ v : ZMod p, (if u.val % s = v.val % s then (1 : ℝ) else 0) =
      (p : ℝ) * bucketProb p s (u.val % s) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have heq : ∑ v : ZMod p, (if u.val % s = v.val % s then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (ZMod p)).filter fun v => v.val % s = u.val % s).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun v _ => by
      by_cases h : u.val % s = v.val % s <;> simp [h, eq_comm]
  rw [heq, bucketProb, mul_div_cancel₀ _ hp]

theorem sum_centeredKernel_right {p s : ℕ} [NeZero p] (hs : 0 < s) (u : ZMod p) :
    ∑ v : ZMod p, centeredKernel p s u v = 0 := by
  unfold centeredKernel
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_indicator_zmod,
    sum_bucketProb_zmod hs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

private theorem sum_abs_centeredKernel_right {p s : ℕ} [NeZero p] (hs : 0 < s) (hsp : s ≤ p)
    (u : ZMod p) :
    ∑ v : ZMod p, |centeredKernel p s u v| ≤ (p : ℝ) * (8 / (s : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hpt : ∀ v : ZMod p, |centeredKernel p s u v| ≤
      (if u.val % s = v.val % s then (1 : ℝ) else 0) +
        bucketProb p s (u.val % s) + bucketProb p s (v.val % s) + collisionProb p s := by
    intro v; unfold centeredKernel
    have hu0 := bucketProb_nonneg p s (u.val % s)
    have hv0 := bucketProb_nonneg p s (v.val % s)
    have hc0 := collisionProb_nonneg p s
    have h01 : (0 : ℝ) ≤ if u.val % s = v.val % s then 1 else 0 := by split_ifs <;> norm_num
    rw [abs_le]; constructor <;> linarith
  calc ∑ v : ZMod p, |centeredKernel p s u v|
      ≤ ∑ v : ZMod p, ((if u.val % s = v.val % s then (1 : ℝ) else 0) +
          bucketProb p s (u.val % s) + bucketProb p s (v.val % s) + collisionProb p s) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ = (p : ℝ) * bucketProb p s (u.val % s) + (p : ℝ) * bucketProb p s (u.val % s) +
        (p : ℝ) * collisionProb p s + (p : ℝ) * collisionProb p s := by
          simp only [Finset.sum_add_distrib, sum_indicator_zmod, sum_bucketProb_zmod hs,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ ≤ (p : ℝ) * (8 / (s : ℝ)) := by
          have hb := bucketProb_le_two_div hs hsp (u.val % s)
          have hc := collisionProb_le_two_div hs hsp
          have h8 : 2 / (s : ℝ) + 2 / (s : ℝ) + 2 / (s : ℝ) + 2 / (s : ℝ) = 8 / (s : ℝ) := by ring
          nlinarith

/-! ### Spanning forest peeling bound -/

theorem sum_forest_abs_le {p s : ℕ} [NeZero p] (hs : 0 < s) (hsp : s ≤ p) :
    ∀ (v : ℕ) (isRoot : Fin v → Bool) (par : Fin v → Fin v),
      (∀ i : Fin v, isRoot i = false → (par i : ℕ) < (i : ℕ)) →
      ∑ y : Fin v → ZMod p,
        ∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false),
          |centeredKernel p s (y (par i)) (y i)| ≤
        (p : ℝ) ^ v * (8 / (s : ℝ)) ^
          ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false)).card := by
  intro v
  induction v with
  | zero => intro _ _ _; simp
  | succ v ih =>
    intro isRoot par hpar
    let isRoot' : Fin v → Bool := fun i => isRoot i.castSucc
    let par' : Fin v → Fin v := fun i =>
      if h : isRoot i.castSucc = false then
        ⟨(par i.castSucc).1, lt_trans (hpar i.castSucc h) i.2⟩
      else i
    have hpar' : ∀ i : Fin v, isRoot' i = false → (par' i : ℕ) < (i : ℕ) := fun i hi => by
      simp only [par', isRoot'] at hi ⊢
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact hpar i.castSucc hi
    let splitEquiv : (Fin (v + 1) → ZMod p) ≃ (Fin v → ZMod p) × ZMod p :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last v))
        invFun := fun q => Fin.snoc (α := fun _ => ZMod p) q.1 q.2
        left_inv := fun y => by funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun ⟨y', yl⟩ => by ext i <;> simp }
    have hsum_split :
        ∑ y : Fin (v + 1) → ZMod p,
          ∏ i ∈ (Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false),
            |centeredKernel p s (y (par i)) (y i)| =
        ∑ y' : Fin v → ZMod p, ∑ yl : ZMod p,
          ∏ i ∈ (Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false),
            |centeredKernel p s (splitEquiv.symm (y', yl) (par i))
              (splitEquiv.symm (y', yl) i)| := by
      rw [Fintype.sum_equiv splitEquiv _ (fun q =>
          ∏ i ∈ (Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false),
            |centeredKernel p s (splitEquiv.symm q (par i)) (splitEquiv.symm q i)|)
          (fun y => by simp only [Equiv.symm_apply_apply]),
        Fintype.sum_prod_type]
    rw [hsum_split]
    have hprod_init : ∀ (y' : Fin v → ZMod p) (yl : ZMod p),
        ∏ i ∈ (Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false),
          |centeredKernel p s (splitEquiv.symm (y', yl) (par i))
            (splitEquiv.symm (y', yl) i)| =
        (∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false),
          |centeredKernel p s (y' (par' i)) (y' i)|) *
        (if h : isRoot (Fin.last v) = false then
          |centeredKernel p s (y' ⟨(par (Fin.last v)).1, hpar (Fin.last v) h⟩) yl|
        else 1) := by
      intro y' yl
      have hfilt :
          ((Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false)) =
          ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false)).map
            ⟨Fin.castSucc, Fin.castSucc_injective v⟩ ∪
          (if isRoot (Fin.last v) = false then {Fin.last v} else ∅) := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · by_cases h : isRoot (Fin.last v) = false <;> simp [h, Fin.castSucc_ne_last]
        · by_cases h : isRoot (Fin.last v) = false <;> simp [h, isRoot']
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false)).map
            ⟨Fin.castSucc, Fin.castSucc_injective v⟩)
          (if isRoot (Fin.last v) = false then {Fin.last v} else ∅) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        obtain ⟨j, _, rfl⟩ := mem_map.mp hi1
        split_ifs at hi2 with h
        · exact Fin.castSucc_ne_last j (mem_singleton.mp hi2)
        · exact absurd hi2 (Finset.notMem_empty _)
      rw [hfilt, Finset.prod_union hdisj, Finset.prod_map]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' : isRoot i.castSucc = false := (mem_filter.mp hi).2
        have hp_eq : par i.castSucc = (par' i).castSucc := by
          apply Fin.ext; simp only [par', Fin.val_castSucc]
          rw [dite_eq_left_of_eq_true (eq_true hi')]
        simp only [Function.Embedding.coeFn_mk]
        rw [hp_eq]; simp [splitEquiv]
      · split_ifs with h
        · rw [Finset.prod_singleton]
          let idx : Fin v := ⟨(par (Fin.last v)).1, hpar (Fin.last v) h⟩
          have hp_eq : par (Fin.last v) = idx.castSucc := Fin.ext rfl
          have hsnoc : splitEquiv.symm (y', yl) (par (Fin.last v)) = y' idx :=
            (congrArg (splitEquiv.symm (y', yl)) hp_eq).trans (by simp [splitEquiv])
          have hlast_eq : splitEquiv.symm (y', yl) (Fin.last v) = yl := by simp [splitEquiv]
          rw [hsnoc, hlast_eq]
        · simp
    have hcard_split :
        ((Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false)).card =
        ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false)).card +
          (if isRoot (Fin.last v) = false then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
    simp_rw [hprod_init]
    have hih := ih isRoot' par' hpar'
    by_cases hlast : isRoot (Fin.last v) = false
    · simp only [hlast, ↓reduceDIte, ↓reduceIte] at hcard_split ⊢
      calc ∑ y' : Fin v → ZMod p, ∑ yl : ZMod p,
              (∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false),
                |centeredKernel p s (y' (par' i)) (y' i)|) *
              |centeredKernel p s (y' ⟨(par (Fin.last v)).1, hpar (Fin.last v) hlast⟩) yl|
          = ∑ y' : Fin v → ZMod p,
              (∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false),
                |centeredKernel p s (y' (par' i)) (y' i)|) *
              ∑ yl : ZMod p,
                |centeredKernel p s (y' ⟨(par (Fin.last v)).1, hpar (Fin.last v) hlast⟩) yl| :=
              Finset.sum_congr rfl fun y' _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (∑ y' : Fin v → ZMod p,
              ∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false),
                |centeredKernel p s (y' (par' i)) (y' i)|) * ((p : ℝ) * (8 / (s : ℝ))) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun y' _ =>
                mul_le_mul_of_nonneg_left (sum_abs_centeredKernel_right hs hsp _)
                  (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        _ ≤ ((p : ℝ) ^ v * (8 / (s : ℝ)) ^
              ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false)).card) *
              ((p : ℝ) * (8 / (s : ℝ))) := mul_le_mul_of_nonneg_right hih (by positivity)
        _ = (p : ℝ) ^ (v + 1) * (8 / (s : ℝ)) ^
              ((Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false)).card := by
              rw [hcard_split, pow_succ, pow_succ]; ring
    · simp only [hlast] at hcard_split ⊢
      have hcard_eq :
          ((Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false)).card =
          ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false)).card := by
        simpa [hlast] using hcard_split
      calc ∑ y' : Fin v → ZMod p, ∑ _yl : ZMod p,
              (∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false),
                |centeredKernel p s (y' (par' i)) (y' i)|) * 1
          = (∑ y' : Fin v → ZMod p,
              ∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false),
                |centeredKernel p s (y' (par' i)) (y' i)|) * (p : ℝ) := by
              simp [Finset.sum_const, ZMod.card, mul_comm, Finset.mul_sum]
        _ ≤ ((p : ℝ) ^ v * (8 / (s : ℝ)) ^
              ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot' i = false)).card) * (p : ℝ) :=
              mul_le_mul_of_nonneg_right hih (by positivity)
        _ = (p : ℝ) ^ (v + 1) * (8 / (s : ℝ)) ^
              ((Finset.univ : Finset (Fin (v + 1))).filter (fun i => isRoot i = false)).card := by
              rw [hcard_eq, pow_succ]; ring

theorem exists_spanning_forest_ordering {m v : ℕ}
    (edges : Fin m → Fin v × Fin v)
    (hne : ∀ j : Fin m, (edges j).1 ≠ (edges j).2)
    (hcover : ∀ x : Fin v, ∃ j : Fin m, (edges j).1 = x ∨ (edges j).2 = x) :
    ∃ (perm : Equiv.Perm (Fin v)) (isRoot : Fin v → Bool) (par : Fin v → Fin v),
      (∀ i : Fin v, isRoot i = true → ∃ j : Fin m, (edges j).1 = perm i) ∧
      (∀ i : Fin v, isRoot i = false → (par i : ℕ) < (i : ℕ) ∧
        ∃ j : Fin m, ((edges j).1 = perm (par i) ∧ (edges j).2 = perm i) ∨
                     ((edges j).1 = perm i ∧ (edges j).2 = perm (par i))) ∧
      2 * ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true).card ≤ v := by
  classical
  let Inv (L : List (Fin v)) (isR : Fin v → Bool) (par : Fin v → Fin v) : Prop :=
    L.Nodup ∧
    (∀ x ∈ L, isR x = true → ∃ j : Fin m, (edges j).1 = x) ∧
    (∀ i : Fin L.length, isR L[i.1] = false →
      ∃ u : Fin L.length, u.1 < i.1 ∧ par L[i.1] = L[u.1] ∧
        ∃ j : Fin m, ((edges j).1 = L[u.1] ∧ (edges j).2 = L[i.1]) ∨
                     ((edges j).1 = L[i.1] ∧ (edges j).2 = L[u.1])) ∧
    2 * (L.toFinset.filter fun x => isR x = true).card ≤ L.length
  have hstep : ∀ k, k ≤ v →
      ∃ L isR par, Inv L isR par ∧ (k ≤ L.length ∧ L.length ≤ v) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], fun _ => false, id, ⟨List.nodup_nil, by simp, by simp, by simp⟩, ⟨le_rfl, Nat.zero_le _⟩⟩
    | succ k ih =>
      intro hkv
      obtain ⟨L, isR, par, hInv, hkL, hLv⟩ := ih (by omega)
      by_cases hdone : k + 1 ≤ L.length
      · exact ⟨L, isR, par, hInv, hdone, hLv⟩
      · have hLlt : L.length < v := by omega
        obtain ⟨hnodup, hroots, hpar, h2r⟩ := hInv
        by_cases hcross : ∃ j : Fin m, ((edges j).1 ∈ L ∧ (edges j).2 ∉ L) ∨
            ((edges j).2 ∈ L ∧ (edges j).1 ∉ L)
        · obtain ⟨j, hj⟩ := hcross
          have huw : ∃ u w : Fin v, u ∈ L ∧ w ∉ L ∧
              (((edges j).1 = u ∧ (edges j).2 = w) ∨ ((edges j).1 = w ∧ (edges j).2 = u)) := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨(edges j).1, (edges j).2, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨(edges j).2, (edges j).1, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
          obtain ⟨u, w, huL, hwL, hje⟩ := huw
          let L' := L ++ [w]
          let isR' := Function.update isR w false
          let par' := Function.update par w u
          have hnodup' : L'.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton w,
            fun x hx y hy => by rw [List.mem_singleton.mp hy]; rintro rfl; exact hwL hx⟩
          refine ⟨L', isR', par', ⟨hnodup', ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro x hx hrx
            rcases List.mem_append.mp hx with hxL | hxw
            · have hxw' : x ≠ w := fun h => hwL (h ▸ hxL)
              simp only [isR', Function.update_of_ne hxw'] at hrx
              exact hroots x hxL hrx
            · rw [List.mem_singleton.mp hxw] at hrx; simp [isR'] at hrx
          · intro ⟨i, hi⟩ hri
            have hlen' : L'.length = L.length + 1 := by simp [L']
            by_cases hil : i < L.length
            · have hget : L'[i] = L[i] := List.getElem_append_left hil
              have hne_w : L[i] ≠ w := fun h => hwL (h ▸ List.getElem_mem hil)
              rw [hget] at hri ⊢
              simp only [isR', Function.update_of_ne hne_w] at hri
              obtain ⟨⟨idx, hidx⟩, hlt, hpeq, hj'⟩ := hpar ⟨i, hil⟩ hri
              refine ⟨⟨idx, by omega⟩, hlt, ?_, ?_⟩
              · rw [List.getElem_append_left hidx]; simp only [par', Function.update_of_ne hne_w]; exact hpeq
              · rw [List.getElem_append_left hidx]; exact hj'
            · have hi_eq : i = L.length := by omega
              have hget : L'[i] = w := by simp [L', hi_eq]
              obtain ⟨idx, hidx, hLu⟩ := List.getElem_of_mem huL
              refine ⟨⟨idx, by omega⟩, by dsimp; omega, ?_, ?_⟩
              · rw [hget, List.getElem_append_left hidx, hLu]; simp [par']
              · rw [hget, List.getElem_append_left hidx, hLu]; exact ⟨j, hje⟩
          · have hfilt_eq : (L'.toFinset.filter fun x => isR' x = true) =
                (L.toFinset.filter fun x => isR x = true) := by
              ext x
              simp only [L', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                insert_empty_eq, mem_filter, mem_union, mem_singleton, List.mem_toFinset]
              by_cases hxw : x = w
              · subst hxw; simp [isR', hwL]
              · simp [isR', hxw]
            rw [hfilt_eq, show L'.length = L.length + 1 by simp [L']]; omega
          · simp [L']; omega
          · have : L'.toFinset.card ≤ Fintype.card (Fin v) := Finset.card_le_univ _
            rw [List.toFinset_card_of_nodup hnodup', Fintype.card_fin] at this; exact this
        · have hex_out : ∃ z : Fin v, z ∉ L := by
            have hlt : L.toFinset.card < Fintype.card (Fin v) := by
              rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin]; exact hLlt
            obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            exact ⟨z, by simpa using hz⟩
          obtain ⟨z, hzL⟩ := hex_out
          obtain ⟨j, hjz⟩ := hcover z
          have hu_not : (edges j).1 ∉ L := fun h1 => by
            rcases hjz with h | h
            · exact hzL (h ▸ h1)
            · exact hcross ⟨j, Or.inl ⟨h1, h ▸ hzL⟩⟩
          have hv_not : (edges j).2 ∉ L := fun h2 => by
            rcases hjz with h | h
            · exact hcross ⟨j, Or.inr ⟨h2, h ▸ hzL⟩⟩
            · exact hzL (h ▸ h2)
          set u := (edges j).1
          set w := (edges j).2
          have huw_ne : u ≠ w := hne j
          let L' := L ++ [u, w]
          let isR' := Function.update (Function.update isR u true) w false
          let par' := Function.update par w u
          have hnodup' : L'.Nodup := by
            refine List.nodup_append.mpr ⟨hnodup, by simp [huw_ne], fun x hx y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact fun h => hu_not (h ▸ hx)
            · rw [List.mem_singleton.mp hy']; exact fun h => hv_not (h ▸ hx)
          refine ⟨L', isR', par', ⟨hnodup', ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro x hx hrx
            rcases List.mem_append.mp hx with hxL | hxu
            · have hxu' : x ≠ u := fun h => hu_not (h ▸ hxL)
              have hxw' : x ≠ w := fun h => hv_not (h ▸ hxL)
              simp only [isR', Function.update_of_ne hxw', Function.update_of_ne hxu'] at hrx
              exact hroots x hxL hrx
            · rcases List.mem_cons.mp hxu with rfl | hxw
              · exact ⟨j, rfl⟩
              · rw [List.mem_singleton.mp hxw] at hrx; simp [isR'] at hrx
          · intro ⟨i, hi⟩ hri
            have hlen' : L'.length = L.length + 2 := by simp [L']
            by_cases hil : i < L.length
            · have hget : L'[i] = L[i] := List.getElem_append_left hil
              have hne_u : L[i] ≠ u := fun h => hu_not (h ▸ List.getElem_mem hil)
              have hne_w : L[i] ≠ w := fun h => hv_not (h ▸ List.getElem_mem hil)
              rw [hget] at hri ⊢
              simp only [isR', Function.update_of_ne hne_w, Function.update_of_ne hne_u] at hri
              obtain ⟨⟨idx, hidx⟩, hlt, hpeq, hj'⟩ := hpar ⟨i, hil⟩ hri
              refine ⟨⟨idx, by omega⟩, hlt, ?_, ?_⟩
              · rw [List.getElem_append_left hidx]; simp only [par', Function.update_of_ne hne_w]; exact hpeq
              · rw [List.getElem_append_left hidx]; exact hj'
            · by_cases hi_u : i = L.length
              · have hget : L'[i] = u := by simp [L', hi_u]
                rw [hget] at hri; simp [isR', Function.update_of_ne huw_ne] at hri
              · have hi_w : i = L.length + 1 := by omega
                have hget_w : L'[i] = w := by simp [L', hi_w]
                have hget_u : L'[L.length]'(by omega) = u := by simp [L']
                refine ⟨⟨L.length, by omega⟩, by dsimp; omega, ?_, ?_⟩
                · rw [hget_w, hget_u]; simp [par']
                · rw [hget_w, hget_u]; exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
          · have hfilt_sub : (L'.toFinset.filter fun x => isR' x = true) ⊆
                insert u (L.toFinset.filter fun x => isR x = true) := by
              intro x hx
              simp only [L', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                insert_empty_eq, mem_filter, mem_union, mem_insert, mem_singleton,
                List.mem_toFinset] at hx ⊢
              by_cases hxw : x = w
              · subst hxw; simp [isR'] at hx
              · by_cases hxu : x = u
                · exact Or.inl hxu
                · right
                  simp only [isR', Function.update_of_ne hxw, Function.update_of_ne hxu] at hx
                  exact ⟨by tauto, hx.2⟩
            have hcard_le := (Finset.card_le_card hfilt_sub).trans (Finset.card_insert_le _ _)
            rw [show L'.length = L.length + 2 by simp [L']]; omega
          · simp [L']; omega
          · have : L'.toFinset.card ≤ Fintype.card (Fin v) := Finset.card_le_univ _
            rw [List.toFinset_card_of_nodup hnodup', Fintype.card_fin] at this; exact this
  obtain ⟨L, isR, par, ⟨hnodup, hroots, hpar, h2r⟩, hvk, hLv⟩ := hstep v le_rfl
  have hLlen : L.length = v := le_antisymm hLv hvk
  let f : Fin v → Fin v := fun i => L[i.1]'(by omega)
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  let perm : Equiv.Perm (Fin v) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, rfl⟩)
  let isRoot : Fin v → Bool := fun i => isR (perm i)
  let parIdx : Fin v → Fin v := fun i => perm.symm (par (perm i))
  refine ⟨perm, isRoot, parIdx, ?_, ?_, ?_⟩
  · intro i hri; exact hroots (perm i) (List.getElem_mem _) hri
  · intro i hri
    obtain ⟨⟨u, hu⟩, hlt, hpeq, hj⟩ := hpar ⟨i.1, by omega⟩ hri
    have hpar_eq : parIdx i = ⟨u, by omega⟩ := by
      apply perm.injective; simp only [parIdx, Equiv.apply_symm_apply]; exact hpeq
    exact ⟨by rw [hpar_eq]; exact hlt, by rw [hpar_eq]; exact hj⟩
  · have hbij : ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true).card =
        (L.toFinset.filter fun x => isR x = true).card := by
      refine Finset.card_bij (fun i _ => perm i)
        (fun i hi => by
          simp only [mem_filter, mem_univ, true_and, List.mem_toFinset] at hi ⊢
          exact ⟨List.getElem_mem _, hi⟩)
        (fun _ _ _ _ h => perm.injective h)
        (fun x hx => by
          simp only [mem_filter, List.mem_toFinset] at hx
          exact ⟨perm.symm x, by simp [isRoot, hx.2], perm.apply_symm_apply x⟩)
    rw [hbij]; omega


end Vizing.Dict
