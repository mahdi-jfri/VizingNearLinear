module

public import Vizing.Dict.ForestBound
import Mathlib.Tactic

/-!
# Leaf-free `2r`-th moment bound for centered collisions

This file proves the `2r`-th moment bound `sum_centered_pair_pow_le` for the centered collision
sum `∑_{e ∈ E} centeredKernel p s (polyEval a e.1) (polyEval a e.2)` over `E = (I ×ˢ K).filter (·.1 ≠ ·.2)`,
and derives the Markov tail bound `card_blockLoad_ge_le` used for:

- `Bad_space` (`∑ B_i^2 > 10 * k`, taking `I = K` and `r = 8`), and
- `Bad_blocks` (`∑_{x ∈ J} B_{h(x)} > 7 * |J|`, taking `I = J` and `r = 17`).
-/

@[expose] public section

namespace Vizing.Dict

open Finset
/-! ### Standalone tuple helpers for `sum_centered_pair_pow_le` -/

private def tupleVerts {p m : ℕ} (f : Fin m → ZMod p × ZMod p) : Finset (ZMod p) :=
  (Finset.univ.image fun j => (f j).1) ∪ (Finset.univ.image fun j => (f j).2)

private theorem mem_tupleVerts_fst {p m : ℕ} (f : Fin m → ZMod p × ZMod p) (j : Fin m) :
    (f j).1 ∈ tupleVerts f :=
  mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)

private theorem mem_tupleVerts_snd {p m : ℕ} (f : Fin m → ZMod p × ZMod p) (j : Fin m) :
    (f j).2 ∈ tupleVerts f :=
  mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)

private def tupleOcc {p m : ℕ} (f : Fin m → ZMod p × ZMod p) (w : ZMod p) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun j => (f j).1 = w ∨ (f j).2 = w).card

private theorem tupleVerts_card_le {p m : ℕ} (f : Fin m → ZMod p × ZMod p) :
    (tupleVerts f).card ≤ 2 * m := by
  calc (tupleVerts f).card
      ≤ (Finset.univ.image fun j : Fin m => (f j).1).card +
        (Finset.univ.image fun j : Fin m => (f j).2).card := Finset.card_union_le _ _
    _ ≤ m + m := Nat.add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
    _ = 2 * m := by ring

private theorem tuple_eval_eq {p d s m : ℕ} [Fact p.Prime] (hd : 2 * m ≤ d)
    (f : Fin m → ZMod p × ZMod p) :
    ∑ a : Fin d → ZMod p,
      ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) =
    (p : ℝ) ^ (d - (tupleVerts f).card) *
      ∑ y : tupleVerts f → ZMod p,
        ∏ j : Fin m, centeredKernel p s
          (y ⟨(f j).1, mem_tupleVerts_fst f j⟩)
          (y ⟨(f j).2, mem_tupleVerts_snd f j⟩) := by
  let t := (tupleVerts f).card
  have ht : t ≤ d := le_trans (tupleVerts_card_le f) hd
  let eV : Fin t ≃ tupleVerts f := (Finset.equivFin (tupleVerts f)).symm
  let zs : Fin t → ZMod p := fun i => (eV i).1
  have hinj : Function.Injective zs := fun i₁ i₂ h => eV.injective (Subtype.ext h)
  have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin d → ZMod p)))
    (g := fun a (w : tupleVerts f) => polyEval a w.1)
    (f := fun a => ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hconst : ∀ a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter
      (fun a => (fun w : tupleVerts f => polyEval a w.1) = y),
      ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) =
      ∏ j : Fin m, centeredKernel p s
        (y ⟨(f j).1, mem_tupleVerts_fst f j⟩)
        (y ⟨(f j).2, mem_tupleVerts_snd f j⟩) := by
    intro a ha
    have hay := (mem_filter.mp ha).2
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [congrFun hay ⟨(f j).1, mem_tupleVerts_fst f j⟩,
        congrFun hay ⟨(f j).2, mem_tupleVerts_snd f j⟩]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_eq :
      ((Finset.univ : Finset (Fin d → ZMod p)).filter
        (fun a => (fun w : tupleVerts f => polyEval a w.1) = y)).card =
      ((Finset.univ : Finset (Fin d → ZMod p)).filter
        (fun a => ∀ i : Fin t, polyEval a (zs i) = y (eV i))).card := by
    congr 1; ext a
    simp only [mem_filter, mem_univ, true_and, funext_iff, zs]
    exact ⟨fun h i => h (eV i), fun h w => by simpa [Equiv.apply_symm_apply] using h (eV.symm w)⟩
  rw [hcard_eq, card_polyEval_eq ht hinj (fun i => y (eV i))]
  norm_cast

private theorem tuple_leaf_zero {p d s m : ℕ} [Fact p.Prime] (hs : 0 < s) (hd : 2 * m ≤ d)
    {f : Fin m → ZMod p × ZMod p} (hne : ∀ j : Fin m, (f j).1 ≠ (f j).2)
    {w : ZMod p} (hw : w ∈ tupleVerts f) (hocc : tupleOcc f w = 1) :
    ∑ a : Fin d → ZMod p,
      ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) = 0 := by
  rw [tuple_eval_eq hd f]
  suffices h0 : ∑ y : tupleVerts f → ZMod p,
      ∏ j : Fin m, centeredKernel p s
        (y ⟨(f j).1, mem_tupleVerts_fst f j⟩)
        (y ⟨(f j).2, mem_tupleVerts_snd f j⟩) = 0 by
    rw [h0, mul_zero]
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hocc
  have hj₀_mem : (f j₀).1 = w ∨ (f j₀).2 = w := by
    have : j₀ ∈ ((Finset.univ : Finset (Fin m)).filter fun j => (f j).1 = w ∨ (f j).2 = w) := by
      rw [hj₀_eq]; exact mem_singleton_self j₀
    exact (mem_filter.mp this).2
  have hother_ne : ∀ j : Fin m, j ≠ j₀ → (f j).1 ≠ w ∧ (f j).2 ≠ w := fun j hjne => by
    by_contra h; push Not at h
    have hmem : j ∈ ((Finset.univ : Finset (Fin m)).filter fun j => (f j).1 = w ∨ (f j).2 = w) := by
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      by_cases h1 : (f j).1 = w
      · exact Or.inl h1
      · exact Or.inr (h h1)
    rw [hj₀_eq, mem_singleton] at hmem; exact hjne hmem
  let wSub : tupleVerts f := ⟨w, hw⟩
  let splitY : (tupleVerts f → ZMod p) ≃ ({x : tupleVerts f // x ≠ wSub} → ZMod p) × ZMod p :=
    { toFun := fun y => (fun x => y x.1, y wSub)
      invFun := fun q x => if hx : x = wSub then q.2 else q.1 ⟨x, hx⟩
      left_inv := fun y => by funext x; by_cases hx : x = wSub <;> simp [hx]
      right_inv := fun ⟨yr, yw⟩ => by
        apply Prod.ext
        · funext ⟨x, hx⟩; simp [hx]
        · simp }
  rw [Fintype.sum_equiv splitY _ (fun q =>
      ∏ j : Fin m, centeredKernel p s
        (splitY.symm q ⟨(f j).1, mem_tupleVerts_fst f j⟩)
        (splitY.symm q ⟨(f j).2, mem_tupleVerts_snd f j⟩))
      (fun y => by simp only [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun yr _ => ?_
  have hfactor : ∀ yw : ZMod p,
      ∏ j : Fin m, centeredKernel p s
        (splitY.symm (yr, yw) ⟨(f j).1, mem_tupleVerts_fst f j⟩)
        (splitY.symm (yr, yw) ⟨(f j).2, mem_tupleVerts_snd f j⟩) =
      (∏ j ∈ Finset.univ.erase j₀, centeredKernel p s
        (splitY.symm (yr, 0) ⟨(f j).1, mem_tupleVerts_fst f j⟩)
        (splitY.symm (yr, 0) ⟨(f j).2, mem_tupleVerts_snd f j⟩)) *
      centeredKernel p s
        (splitY.symm (yr, yw) ⟨(f j₀).1, mem_tupleVerts_fst f j₀⟩)
        (splitY.symm (yr, yw) ⟨(f j₀).2, mem_tupleVerts_snd f j₀⟩) := by
    intro yw
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j₀), mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjne := (mem_erase.mp hj).1
    have hne1 : (⟨(f j).1, mem_tupleVerts_fst f j⟩ : tupleVerts f) ≠ wSub :=
      fun h => (hother_ne j hjne).1 (congrArg Subtype.val h)
    have hne2 : (⟨(f j).2, mem_tupleVerts_snd f j⟩ : tupleVerts f) ≠ wSub :=
      fun h => (hother_ne j hjne).2 (congrArg Subtype.val h)
    simp only [splitY, Equiv.coe_fn_symm_mk, dite_eq_right_of_eq_false (eq_false hne1),
      dite_eq_right_of_eq_false (eq_false hne2)]
  simp_rw [hfactor, ← Finset.mul_sum]
  suffices hsum0 : ∑ yw : ZMod p, centeredKernel p s
      (splitY.symm (yr, yw) ⟨(f j₀).1, mem_tupleVerts_fst f j₀⟩)
      (splitY.symm (yr, yw) ⟨(f j₀).2, mem_tupleVerts_snd f j₀⟩) = 0 by
    rw [hsum0, mul_zero]
  rcases hj₀_mem with h1 | h2
  · have he1 : (⟨(f j₀).1, mem_tupleVerts_fst f j₀⟩ : tupleVerts f) = wSub :=
      Subtype.ext h1
    have he2 : (⟨(f j₀).2, mem_tupleVerts_snd f j₀⟩ : tupleVerts f) ≠ wSub :=
      fun h => hne j₀ (h1.trans (congrArg Subtype.val h).symm)
    simp only [splitY, Equiv.coe_fn_symm_mk, dite_eq_left_of_eq_true (eq_true he1),
      dite_eq_right_of_eq_false (eq_false he2)]
    simp_rw [centeredKernel_symm p s _ (yr _)]
    exact sum_centeredKernel_right hs _
  · have he1 : (⟨(f j₀).1, mem_tupleVerts_fst f j₀⟩ : tupleVerts f) ≠ wSub :=
      fun h => hne j₀ ((congrArg Subtype.val h).trans h2.symm)
    have he2 : (⟨(f j₀).2, mem_tupleVerts_snd f j₀⟩ : tupleVerts f) = wSub :=
      Subtype.ext h2
    simp only [splitY, Equiv.coe_fn_symm_mk, dite_eq_right_of_eq_false (eq_false he1),
      dite_eq_left_of_eq_true (eq_true he2)]
    exact sum_centeredKernel_right hs _

/-- Bounding a single tuple given an explicit vertex indexing `ψ : Fin v → ZMod p` and rooted
spanning forest `(isRoot, par)`. -/
private theorem tuple_forest_bound {p d s m v : ℕ} [Fact p.Prime] (hs : 0 < s) (hsp : s ≤ p)
    (hd : 2 * m ≤ d) (hv : v ≤ m)
    {f : Fin m → ZMod p × ZMod p} {edges : Fin m → Fin v × Fin v} {ψ : Fin v → ZMod p}
    (hψ_inj : Function.Injective ψ)
    (hf_eq : ∀ j : Fin m, (f j).1 = ψ (edges j).1 ∧ (f j).2 = ψ (edges j).2)
    (hcov : ∀ i : Fin v, ∃ j : Fin m, (edges j).1 = i ∨ (edges j).2 = i)
    (isRoot : Fin v → Bool) (par : Fin v → Fin v)
    (hpar : ∀ i : Fin v, isRoot i = false → (par i : ℕ) < (i : ℕ) ∧
      ∃ j : Fin m, ((edges j).1 = par i ∧ (edges j).2 = i) ∨
                   ((edges j).1 = i ∧ (edges j).2 = par i)) :
    ∑ a : Fin d → ZMod p,
      ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) ≤
    (p : ℝ) ^ d * (2 : ℝ) ^ m *
      (8 / (s : ℝ)) ^ ((Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false)).card := by
  have hψ_mem : ∀ i : Fin v, ψ i ∈ tupleVerts f := fun i => by
    obtain ⟨j, hj | hj⟩ := hcov i
    · rw [← hj, ← (hf_eq j).1]; exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    · rw [← hj, ← (hf_eq j).2]; exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  let eFV : Fin v ≃ tupleVerts f :=
    Equiv.ofBijective (fun i => ⟨ψ i, hψ_mem i⟩)
      ⟨fun i₁ i₂ h => hψ_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
        rcases mem_union.mp hz with h1 | h2
        · obtain ⟨j, _, rfl⟩ := mem_image.mp h1
          exact ⟨(edges j).1, Subtype.ext (hf_eq j).1.symm⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.mp h2
          exact ⟨(edges j).2, Subtype.ext (hf_eq j).2.symm⟩⟩
  have hverts_card : (tupleVerts f).card = v := by
    simpa using (Fintype.card_congr eFV).symm
  rw [tuple_eval_eq hd f, hverts_card]
  -- Reindex `y : tupleVerts f → ZMod p` by `eFV`.
  let reidx : (tupleVerts f → ZMod p) ≃ (Fin v → ZMod p) :=
    { toFun := fun y i => y (eFV i)
      invFun := fun y w => y (eFV.symm w)
      left_inv := fun y => by funext w; simp
      right_inv := fun y => by funext i; simp }
  have hreidx_sum :
      ∑ y : tupleVerts f → ZMod p,
        ∏ j : Fin m, centeredKernel p s
          (y ⟨(f j).1, mem_tupleVerts_fst f j⟩)
          (y ⟨(f j).2, mem_tupleVerts_snd f j⟩) =
      ∑ y : Fin v → ZMod p,
        ∏ j : Fin m, centeredKernel p s (y (edges j).1) (y (edges j).2) := by
    refine Fintype.sum_equiv reidx _ _ fun y => Finset.prod_congr rfl fun j _ => ?_
    have he1 : eFV (edges j).1 = ⟨(f j).1, mem_tupleVerts_fst f j⟩ :=
      Subtype.ext (hf_eq j).1.symm
    have he2 : eFV (edges j).2 = ⟨(f j).2, mem_tupleVerts_snd f j⟩ :=
      Subtype.ext (hf_eq j).2.symm
    simp only [reidx, Equiv.coe_fn_mk, he1, he2]
  rw [hreidx_sum]
  -- Pick one distinct tree edge `edgeOf i` for each non-root `i`.
  choose hpar_lt hedgeOf_ex using hpar
  choose edgeOf hedgeOf using hedgeOf_ex
  let NR : Finset (Fin v) := (Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false
  have hedgeOf_inj : ∀ i₁ (h₁ : isRoot i₁ = false) i₂ (h₂ : isRoot i₂ = false),
      edgeOf i₁ h₁ = edgeOf i₂ h₂ → i₁ = i₂ := by
    intro i₁ h₁ i₂ h₂ heq
    have hp1 := hpar_lt i₁ h₁
    have hp2 := hpar_lt i₂ h₂
    have he1 := hedgeOf i₁ h₁
    have he2 := hedgeOf i₂ h₂
    rw [heq] at he1
    rcases he1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases he2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact b1.symm.trans b2
    · have ha : (par i₁ : ℕ) = (i₂ : ℕ) := congrArg Fin.val (a1.symm.trans a2)
      have hb : (i₁ : ℕ) = (par i₂ : ℕ) := congrArg Fin.val (b1.symm.trans b2)
      omega
    · have ha : (i₁ : ℕ) = (par i₂ : ℕ) := congrArg Fin.val (a1.symm.trans a2)
      have hb : (par i₁ : ℕ) = (i₂ : ℕ) := congrArg Fin.val (b1.symm.trans b2)
      omega
    · exact a1.symm.trans a2
  have hpt : ∀ y : Fin v → ZMod p,
      ∏ j : Fin m, centeredKernel p s (y (edges j).1) (y (edges j).2) ≤
      (2 : ℝ) ^ m * ∏ i ∈ NR, |centeredKernel p s (y (par i)) (y i)| := by
    intro y
    have habs :
        ∏ j : Fin m, centeredKernel p s (y (edges j).1) (y (edges j).2) ≤
        ∏ j : Fin m, |centeredKernel p s (y (edges j).1) (y (edges j).2)| := by
      rw [← Finset.abs_prod]; exact le_abs_self _
    refine habs.trans ?_
    let treeEdges : Finset (Fin m) :=
      NR.attach.image fun x =>
        edgeOf x.1 (mem_filter.mp (show x.1 ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false) from x.2)).2
    have htree_prod :
        ∏ j ∈ treeEdges, |centeredKernel p s (y (edges j).1) (y (edges j).2)| =
        ∏ i ∈ NR, |centeredKernel p s (y (par i)) (y i)| := by
      rw [Finset.prod_image]
      · rw [← Finset.prod_attach NR (fun i => |centeredKernel p s (y (par i)) (y i)|)]
        refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
        have hri : isRoot i = false :=
          (mem_filter.mp (show i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false) from hi)).2
        rcases hedgeOf i hri with ⟨a1, b1⟩ | ⟨a1, b1⟩
        · rw [a1, b1]
        · rw [a1, b1, centeredKernel_symm]
      · intro ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _ h
        exact Subtype.ext (hedgeOf_inj i₁
          (mem_filter.mp (show i₁ ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false) from hi₁)).2
          i₂
          (mem_filter.mp (show i₂ ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false) from hi₂)).2
          h)
    have hsplit_prod :
        ∏ j : Fin m, |centeredKernel p s (y (edges j).1) (y (edges j).2)| =
        (∏ j ∈ Finset.univ \ treeEdges, |centeredKernel p s (y (edges j).1) (y (edges j).2)|) *
        (∏ j ∈ treeEdges, |centeredKernel p s (y (edges j).1) (y (edges j).2)|) := by
      rw [← Finset.prod_union disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rw [hsplit_prod, htree_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    calc ∏ j ∈ Finset.univ \ treeEdges, |centeredKernel p s (y (edges j).1) (y (edges j).2)|
        ≤ ∏ _j ∈ Finset.univ \ treeEdges, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_centeredKernel_le_two hs _ _)
      _ = (2 : ℝ) ^ (Finset.univ \ treeEdges).card := by simp
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num)
            ((Finset.card_le_card Finset.sdiff_subset).trans (by simp))
  have hforest := sum_forest_abs_le hs hsp v isRoot par hpar_lt
  have hv_le_d : v ≤ d := le_trans hv (by omega)
  calc (p : ℝ) ^ (d - v) * ∑ y : Fin v → ZMod p,
          ∏ j : Fin m, centeredKernel p s (y (edges j).1) (y (edges j).2)
      ≤ (p : ℝ) ^ (d - v) * ∑ y : Fin v → ZMod p,
          ((2 : ℝ) ^ m * ∏ i ∈ NR, |centeredKernel p s (y (par i)) (y i)|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
    _ = (p : ℝ) ^ (d - v) * (2 : ℝ) ^ m *
          ∑ y : Fin v → ZMod p, ∏ i ∈ NR, |centeredKernel p s (y (par i)) (y i)| := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (p : ℝ) ^ (d - v) * (2 : ℝ) ^ m * ((p : ℝ) ^ v * (8 / (s : ℝ)) ^ NR.card) :=
        mul_le_mul_of_nonneg_left hforest (by positivity)
    _ = ((p : ℝ) ^ (d - v) * (p : ℝ) ^ v) * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ NR.card := by ring
    _ = (p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ NR.card := by
        rw [← pow_add, Nat.sub_add_cancel hv_le_d]

/-- A leaf-free `m`-tuple of distinct pairs has at most `m` distinct vertices. -/
private lemma lf_verts_le {p m : ℕ} {f : Fin m → ZMod p × ZMod p}
    (hne : ∀ j : Fin m, (f j).1 ≠ (f j).2)
    (hdeg2 : ∀ w ∈ tupleVerts f, 2 ≤ tupleOcc f w) :
    (tupleVerts f).card ≤ m := by
  have hsum_occ : ∑ w ∈ tupleVerts f, tupleOcc f w = 2 * m := by
    calc ∑ w ∈ tupleVerts f, tupleOcc f w
        = ∑ w ∈ tupleVerts f, ∑ j : Fin m, if (f j).1 = w ∨ (f j).2 = w then 1 else 0 :=
            Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
      _ = ∑ j : Fin m, ∑ w ∈ tupleVerts f, if (f j).1 = w ∨ (f j).2 = w then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _j : Fin m, 2 := Finset.sum_congr rfl fun j _ => by
            have hpair : (tupleVerts f).filter (fun w => (f j).1 = w ∨ (f j).2 = w) =
                {(f j).1, (f j).2} := by
              ext w; simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨_, rfl | rfl⟩ <;> tauto
              · rintro (rfl | rfl)
                · exact ⟨mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩), Or.inl rfl⟩
                · exact ⟨mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩), Or.inr rfl⟩
            rw [← Finset.card_filter, hpair, Finset.card_pair (hne j)]
      _ = 2 * m := by simp [mul_comm]
  have h2v : 2 * (tupleVerts f).card ≤ ∑ w ∈ tupleVerts f, tupleOcc f w := by
    calc 2 * (tupleVerts f).card = ∑ _w ∈ tupleVerts f, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ tupleVerts f, tupleOcc f w := Finset.sum_le_sum hdeg2
  omega

/-- Extract a canonical pattern `(P, v, hv, φ)` for a leaf-free `m`-tuple of distinct pairs. -/
private lemma lf_exists_pat {p m : ℕ} {f : Fin m → ZMod p × ZMod p}
    (hne : ∀ j : Fin m, (f j).1 ≠ (f j).2)
    (hdeg2 : ∀ w ∈ tupleVerts f, 2 ≤ tupleOcc f w) :
    ∃ (P : Fin m → Fin m × Fin m) (v : ℕ) (_ : v ≤ m) (φ : Fin v → ZMod p),
      Function.Injective φ ∧
      (∀ j : Fin m, (P j).1.1 < v ∧ (P j).2.1 < v ∧ (P j).1 ≠ (P j).2 ∧
        (∀ h1, (f j).1 = φ ⟨(P j).1.1, h1⟩) ∧ (∀ h2, (f j).2 = φ ⟨(P j).2.1, h2⟩)) ∧
      (∀ i : Fin v, ∃ j : Fin m, (P j).1.1 = i.1 ∨ (P j).2.1 = i.1) := by
  set v := (tupleVerts f).card
  have hv : v ≤ m := lf_verts_le hne hdeg2
  let eV : Fin v ≃ tupleVerts f := (Finset.equivFin (tupleVerts f)).symm
  let idx1 (j : Fin m) : Fin v :=
    eV.symm ⟨(f j).1, mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)⟩
  let idx2 (j : Fin m) : Fin v :=
    eV.symm ⟨(f j).2, mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)⟩
  let P : Fin m → Fin m × Fin m := fun j =>
    (⟨(idx1 j).1, lt_of_lt_of_le (idx1 j).2 hv⟩, ⟨(idx2 j).1, lt_of_lt_of_le (idx2 j).2 hv⟩)
  refine ⟨P, v, hv, fun i => (eV i).1, fun _ _ h => eV.injective (Subtype.ext h), fun j => ?_, fun i => ?_⟩
  · refine ⟨(idx1 j).2, (idx2 j).2,
      fun h => hne j (congrArg Subtype.val (eV.symm.injective (Fin.ext (congrArg (Fin.val (n := m)) h)))),
      fun _ => by simp only [P]; rw [Fin.eta]; simp [idx1],
      fun _ => by simp only [P]; rw [Fin.eta]; simp [idx2]⟩
  · rcases mem_union.mp (eV i).2 with h1 | h2
    · obtain ⟨j, _, hj⟩ := mem_image.mp h1
      have hidx : idx1 j = i := by
        apply eV.injective; simp only [idx1, Equiv.apply_symm_apply]; exact Subtype.ext hj
      exact ⟨j, Or.inl (congrArg Fin.val hidx)⟩
    · obtain ⟨j, _, hj⟩ := mem_image.mp h2
      have hidx : idx2 j = i := by
        apply eV.injective; simp only [idx2, Equiv.apply_symm_apply]; exact Subtype.ext hj
      exact ⟨j, Or.inr (congrArg Fin.val hidx)⟩

/-- Cardinality of the product set of root-in-`I`, non-root-in-`K` assignments. -/
private lemma card_root_nonroot_pi {p v s : ℕ} {I K : Finset (ZMod p)} (hK_le : K.card ≤ s)
    (isRoot : Fin v → Bool) :
    (Fintype.piFinset fun i : Fin v => if isRoot i = true then I else K).card ≤
      I.card ^ ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true).card *
      s ^ ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false).card := by
  rw [Fintype.card_piFinset]
  have hun : (Finset.univ : Finset (Fin v)) =
      ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true) ∪
      ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false) := by
    ext i; cases isRoot i <;> simp
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true)
      ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
  conv_lhs => rw [hun, Finset.prod_union hdisj]
  have hp1 : ∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = true),
      (if isRoot i = true then I else K).card =
      I.card ^ ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true).card := by
    rw [Finset.prod_congr rfl (g := fun _ => I.card) fun i hi => by
      simp [(mem_filter.mp hi).2], Finset.prod_const]
  have hp2 : ∏ i ∈ (Finset.univ : Finset (Fin v)).filter (fun i => isRoot i = false),
      (if isRoot i = true then I else K).card =
      K.card ^ ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false).card := by
    rw [Finset.prod_congr rfl (g := fun _ => K.card) fun i hi => by
      simp [(mem_filter.mp hi).2], Finset.prod_const]
  rw [hp1, hp2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK_le _)

/-- Cardinality of a single pattern fiber in `LF`. -/
private lemma lf_fiber_card_le {p m v s : ℕ} {I K : Finset (ZMod p)} (hIK : I ⊆ K)
    (hK_le : K.card ≤ s)
    (LF : Finset (Fin m → ZMod p × ZMod p))
    (hLF_in : ∀ f ∈ LF, ∀ j : Fin m, (f j).1 ∈ I ∧ (f j).2 ∈ K)
    (P : Fin m → Fin m × Fin m)
    (edgesP : Fin m → Fin v × Fin v)
    (hedgesP1 : ∀ j, (edgesP j).1.1 = (P j).1.1)
    (hedgesP2 : ∀ j, (edgesP j).2.1 = (P j).2.1)
    (hedges_cov : ∀ i : Fin v, ∃ j : Fin m, (edgesP j).1 = i ∨ (edgesP j).2 = i)
    (perm : Equiv.Perm (Fin v)) (isRoot : Fin v → Bool)
    (hroot_edge : ∀ i : Fin v, isRoot i = true → ∃ j : Fin m, (edgesP j).1 = perm i)
    (F : Finset (Fin m → ZMod p × ZMod p))
    (hF_sub : F ⊆ LF)
    (v_of : ∀ f, f ∈ LF → ℕ)
    (φ_of : ∀ f (hf : f ∈ LF), Fin (v_of f hf) → ZMod p)
    (hv_eq : ∀ f (hf : f ∈ F), v_of f (hF_sub hf) = v)
    (hP_rep : ∀ f (hf : f ∈ F) (j : Fin m),
      ∃ (h1 : (P j).1.1 < v_of f (hF_sub hf)) (h2 : (P j).2.1 < v_of f (hF_sub hf)),
        (f j).1 = φ_of f (hF_sub hf) ⟨(P j).1.1, h1⟩ ∧
        (f j).2 = φ_of f (hF_sub hf) ⟨(P j).2.1, h2⟩) :
    F.card ≤
      I.card ^ ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true).card *
      s ^ ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false).card := by
  let target : Finset (Fin v → ZMod p) :=
    Fintype.piFinset fun i : Fin v => if isRoot i = true then I else K
  have hcard_le := Finset.card_le_card_of_injOn
    (fun f (i : Fin v) =>
      if hf : f ∈ F then
        φ_of f (hF_sub hf) ⟨(perm i).1, (hv_eq f hf).symm ▸ (perm i).2⟩
      else 0)
    (s := F) (t := target)
    (fun f hf => by
      have hf' : f ∈ F := Finset.mem_coe.mp hf
      have hf_LF : f ∈ LF := hF_sub hf'
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hf')]
      by_cases hri : isRoot i = true
      · simp only [hri]
        obtain ⟨j, hj⟩ := hroot_edge i hri
        obtain ⟨h1, _, hf1, _⟩ := hP_rep f hf' j
        have heq : φ_of f hf_LF ⟨(perm i).1, (hv_eq f hf').symm ▸ (perm i).2⟩ = (f j).1 := by
          rw [hf1]; congr 1; apply Fin.ext
          have : (P j).1.1 = (perm i).1 := by rw [← hedgesP1 j]; exact congrArg Fin.val hj
          exact this.symm
        rw [heq]; exact (hLF_in f hf_LF j).1
      · simp only [hri]
        obtain ⟨j, hj | hj⟩ := hedges_cov (perm i)
        · obtain ⟨h1, _, hf1, _⟩ := hP_rep f hf' j
          have heq : φ_of f hf_LF ⟨(perm i).1, (hv_eq f hf').symm ▸ (perm i).2⟩ = (f j).1 := by
            rw [hf1]; congr 1; apply Fin.ext
            have : (P j).1.1 = (perm i).1 := by rw [← hedgesP1 j]; exact congrArg Fin.val hj
            exact this.symm
          rw [heq]; exact hIK (hLF_in f hf_LF j).1
        · obtain ⟨_, h2, _, hf2⟩ := hP_rep f hf' j
          have heq : φ_of f hf_LF ⟨(perm i).1, (hv_eq f hf').symm ▸ (perm i).2⟩ = (f j).2 := by
            rw [hf2]; congr 1; apply Fin.ext
            have : (P j).2.1 = (perm i).1 := by rw [← hedgesP2 j]; exact congrArg Fin.val hj
            exact this.symm
          rw [heq]; exact (hLF_in f hf_LF j).2)
    (fun f₁ hf₁ f₂ hf₂ heq => by
      have hf₁' : f₁ ∈ F := Finset.mem_coe.mp hf₁
      have hf₂' : f₂ ∈ F := Finset.mem_coe.mp hf₂
      have hφ_eq : ∀ i : Fin v,
          φ_of f₁ (hF_sub hf₁') ⟨(perm i).1, (hv_eq f₁ hf₁').symm ▸ (perm i).2⟩ =
          φ_of f₂ (hF_sub hf₂') ⟨(perm i).1, (hv_eq f₂ hf₂').symm ▸ (perm i).2⟩ := fun i => by
        have hi := congrFun heq i
        dsimp only at hi
        rwa [dite_eq_left_of_eq_true (eq_true hf₁'), dite_eq_left_of_eq_true (eq_true hf₂')] at hi
      funext j
      obtain ⟨h1a, h2a, hf1a, hf2a⟩ := hP_rep f₁ hf₁' j
      obtain ⟨h1b, h2b, hf1b, hf2b⟩ := hP_rep f₂ hf₂' j
      apply Prod.ext
      · rw [hf1a, hf1b]
        have harg := hφ_eq (perm.symm (edgesP j).1)
        have hidx1 : (⟨(P j).1.1, h1a⟩ : Fin (v_of f₁ (hF_sub hf₁'))) =
            ⟨(perm (perm.symm (edgesP j).1)).1,
              (hv_eq f₁ hf₁').symm ▸ (perm (perm.symm (edgesP j).1)).2⟩ := by
          apply Fin.ext; simp [Equiv.apply_symm_apply, hedgesP1]
        have hidx2 : (⟨(P j).1.1, h1b⟩ : Fin (v_of f₂ (hF_sub hf₂'))) =
            ⟨(perm (perm.symm (edgesP j).1)).1,
              (hv_eq f₂ hf₂').symm ▸ (perm (perm.symm (edgesP j).1)).2⟩ := by
          apply Fin.ext; simp [Equiv.apply_symm_apply, hedgesP1]
        rw [hidx1, hidx2]; exact harg
      · rw [hf2a, hf2b]
        have harg := hφ_eq (perm.symm (edgesP j).2)
        have hidx1 : (⟨(P j).2.1, h2a⟩ : Fin (v_of f₁ (hF_sub hf₁'))) =
            ⟨(perm (perm.symm (edgesP j).2)).1,
              (hv_eq f₁ hf₁').symm ▸ (perm (perm.symm (edgesP j).2)).2⟩ := by
          apply Fin.ext; simp [Equiv.apply_symm_apply, hedgesP2]
        have hidx2 : (⟨(P j).2.1, h2b⟩ : Fin (v_of f₂ (hF_sub hf₂'))) =
            ⟨(perm (perm.symm (edgesP j).2)).1,
              (hv_eq f₂ hf₂').symm ▸ (perm (perm.symm (edgesP j).2)).2⟩ := by
          apply Fin.ext; simp [Equiv.apply_symm_apply, hedgesP2]
        rw [hidx1, hidx2]; exact harg)
  exact hcard_le.trans (card_root_nonroot_pi hK_le isRoot)

/-- Combine the fiber cardinality bound and the per-tuple forest bound for one pattern fiber. -/
private lemma lf_fiber_sum_algebra {p d s r m c nr cardF : ℕ} (hs : 0 < s) (hI_pos : 1 ≤ cardF)
    (hnr_le_m : nr ≤ m) (hc_le_r : c ≤ r) (nF : ℕ) (hnF : nF ≤ cardF ^ c * s ^ nr) :
    (nF : ℝ) * ((p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ nr) ≤
      (p : ℝ) ^ d * (16 : ℝ) ^ m * (cardF : ℝ) ^ r := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hstep1 : (nF : ℝ) * ((p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ nr) ≤
      ((cardF : ℝ) ^ c * (s : ℝ) ^ nr) * ((p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ nr) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hnF) (by positivity)
  have hstep2 : ((cardF : ℝ) ^ c * (s : ℝ) ^ nr) * ((p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ nr) =
      (p : ℝ) ^ d * ((2 : ℝ) ^ m * (8 : ℝ) ^ nr) * (cardF : ℝ) ^ c := by
    rw [div_pow]; field_simp
  have h8 : (2 : ℝ) ^ m * (8 : ℝ) ^ nr ≤ (16 : ℝ) ^ m := by
    calc (2 : ℝ) ^ m * (8 : ℝ) ^ nr
        ≤ (2 : ℝ) ^ m * (8 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hnr_le_m) (by positivity)
      _ = (16 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hstep3 : (p : ℝ) ^ d * ((2 : ℝ) ^ m * (8 : ℝ) ^ nr) * (cardF : ℝ) ^ c ≤
      (p : ℝ) ^ d * (16 : ℝ) ^ m * (cardF : ℝ) ^ r :=
    mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity))
      (pow_le_pow_right₀ (by exact_mod_cast hI_pos) hc_le_r) (by positivity) (by positivity)
  exact hstep1.trans (hstep2 ▸ hstep3)

/-! ### Main `2r`-th moment theorem and Markov corollary -/

/-- **Leaf-free `2r`-th moment bound for centered collisions**:
for prime `p`, `0 < s ≤ p`, `1 ≤ r`, `4 * r ≤ d`, `I ⊆ K : Finset (ZMod p)` with
`1 ≤ I.card` and `K.card ≤ s`, letting `E = (I ×ˢ K).filter (fun e => e.1 ≠ e.2)`:
`∑ a : Fin d → ZMod p, (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ (2 * r)`
`≤ p ^ d * (2 * r : ℝ) ^ (4 * r) * (16 : ℝ) ^ (2 * r) * (I.card : ℝ) ^ r`. -/
theorem sum_centered_pair_pow_le {p d s r : ℕ} [Fact p.Prime] (hs : 0 < s) (hsp : s ≤ p)
    (hr : 1 ≤ r) (hd : 4 * r ≤ d) {I K : Finset (ZMod p)} (hIK : I ⊆ K)
    (hI_pos : 1 ≤ I.card) (hK_le : K.card ≤ s) :
    let E := (I ×ˢ K).filter fun e => e.1 ≠ e.2
    ∑ a : Fin d → ZMod p,
      (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ (2 * r) ≤
      (p : ℝ) ^ d * ((2 * r : ℕ) : ℝ) ^ (4 * r) * (16 : ℝ) ^ (2 * r) * (I.card : ℝ) ^ r := by
  intro E
  set m := 2 * r
  have hm_d : 2 * m ≤ d := by omega
  let Tuples := Fintype.piFinset fun (_ : Fin m) => E
  have hexpand :
      ∑ a : Fin d → ZMod p,
        (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ m =
      ∑ f ∈ Tuples, ∑ a : Fin d → ZMod p,
        ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) := by
    calc ∑ a : Fin d → ZMod p,
            (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ m
        = ∑ a : Fin d → ZMod p, ∑ f ∈ Tuples,
            ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_pow' E _ m
      _ = _ := Finset.sum_comm
  rw [hexpand]
  let LF := Tuples.filter fun f => ∀ w ∈ tupleVerts f, 2 ≤ tupleOcc f w
  have hrestrict :
      ∑ f ∈ Tuples, ∑ a : Fin d → ZMod p,
        ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) =
      ∑ f ∈ LF, ∑ a : Fin d → ZMod p,
        ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f hf hnotLF => ?_
    simp only [LF, mem_filter, hf, true_and, not_forall, not_le] at hnotLF
    obtain ⟨w, hw, hlt2⟩ := hnotLF
    have hpos : 1 ≤ tupleOcc f w := by
      rcases mem_union.mp hw with h1 | h2
      · obtain ⟨j, _, hj⟩ := mem_image.mp h1
        exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, Or.inl hj⟩⟩
      · obtain ⟨j, _, hj⟩ := mem_image.mp h2
        exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, Or.inr hj⟩⟩
    exact tuple_leaf_zero hs hm_d
      (fun j => (mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).2) hw (by omega)
  rw [hrestrict]
  have hLF_pat : ∀ f ∈ LF,
      ∃ (P : Fin m → Fin m × Fin m) (v : ℕ) (_ : v ≤ m) (φ : Fin v → ZMod p),
        Function.Injective φ ∧
        (∀ j : Fin m, (P j).1.1 < v ∧ (P j).2.1 < v ∧ (P j).1 ≠ (P j).2 ∧
          (∀ h1, (f j).1 = φ ⟨(P j).1.1, h1⟩) ∧ (∀ h2, (f j).2 = φ ⟨(P j).2.1, h2⟩)) ∧
        (∀ i : Fin v, ∃ j : Fin m, (P j).1.1 = i.1 ∨ (P j).2.1 = i.1) := fun f hf =>
    lf_exists_pat (fun j => (mem_filter.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hf).1) j)).2)
      (mem_filter.mp hf).2
  choose P_of v_of hv_of φ_of hφ_inj hP_of hP_cov using hLF_pat
  let patMap : (Fin m → ZMod p × ZMod p) → (Fin m → Fin m × Fin m) :=
    fun f => if hf : f ∈ LF then P_of f hf else fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m → Fin m × Fin m)))
    (g := patMap) (fun _ _ => mem_univ _)]
  have hfiber_bound : ∀ P : Fin m → Fin m × Fin m,
      ∑ f ∈ LF.filter (fun f => patMap f = P), ∑ a : Fin d → ZMod p,
        ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) ≤
      (p : ℝ) ^ d * (16 : ℝ) ^ m * (I.card : ℝ) ^ r := by
    intro P
    by_cases hne_fib : (LF.filter fun f => patMap f = P).Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne_fib
      have hf₀_LF : f₀ ∈ LF := (mem_filter.mp hf₀).1
      have hP_eq : P_of f₀ hf₀_LF = P := by
        have := (mem_filter.mp hf₀).2
        rwa [show patMap f₀ = P_of f₀ hf₀_LF from dite_eq_left_of_eq_true (eq_true hf₀_LF)] at this
      set v := v_of f₀ hf₀_LF
      have hv : v ≤ m := hv_of f₀ hf₀_LF
      let edgesP : Fin m → Fin v × Fin v := fun j =>
        (⟨(P j).1.1, hP_eq ▸ (hP_of f₀ hf₀_LF j).1⟩,
         ⟨(P j).2.1, hP_eq ▸ (hP_of f₀ hf₀_LF j).2.1⟩)
      have hedges_ne : ∀ j : Fin m, (edgesP j).1 ≠ (edgesP j).2 := fun j h =>
        (hP_eq ▸ (hP_of f₀ hf₀_LF j).2.2.1) (Fin.ext (congrArg (Fin.val (n := v)) h))
      have hedges_cov : ∀ i : Fin v, ∃ j : Fin m, (edgesP j).1 = i ∨ (edgesP j).2 = i := fun i => by
        obtain ⟨j, hj | hj⟩ := hP_cov f₀ hf₀_LF i
        · exact ⟨j, Or.inl (Fin.ext (by simp [edgesP, ← hP_eq, hj]))⟩
        · exact ⟨j, Or.inr (Fin.ext (by simp [edgesP, ← hP_eq, hj]))⟩
      obtain ⟨perm, isRoot, par, hroot_edge, hpar_edge, h2r⟩ :=
        exists_spanning_forest_ordering edgesP hedges_ne hedges_cov
      let edgesPerm : Fin m → Fin v × Fin v := fun j =>
        (perm.symm (edgesP j).1, perm.symm (edgesP j).2)
      set c := ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = true).card
      set nr := ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false).card
      have hc_add_nr : c + nr = v := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
          (p := fun i => isRoot i = true)
        have hneg : ((Finset.univ : Finset (Fin v)).filter fun i => ¬ isRoot i = true) =
            ((Finset.univ : Finset (Fin v)).filter fun i => isRoot i = false) := by
          ext i; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
        rw [hneg] at hpart; simpa [c, nr] using hpart
      have hv_same : ∀ f (hf : f ∈ LF), P_of f hf = P → v_of f hf = v := fun f hf hPf => by
        have h1 : v_of f hf ≤ v := by
          by_contra hgt
          obtain ⟨j, hj | hj⟩ := hP_cov f hf ⟨v, by omega⟩
          · have := hP_eq ▸ (hP_of f₀ hf₀_LF j).1; dsimp only at hj; rw [hPf] at hj; omega
          · have := hP_eq ▸ (hP_of f₀ hf₀_LF j).2.1; dsimp only at hj; rw [hPf] at hj; omega
        have h2 : v ≤ v_of f hf := by
          by_contra hgt
          obtain ⟨j, hj | hj⟩ := hP_cov f₀ hf₀_LF ⟨v_of f hf, by omega⟩
          · have := (hP_of f hf j).1; dsimp only at hj; rw [hPf, ← hP_eq] at this; omega
          · have := (hP_of f hf j).2.1; dsimp only at hj; rw [hPf, ← hP_eq] at this; omega
        omega
      have hterm_le : ∀ f ∈ LF.filter (fun f => patMap f = P),
          ∑ a : Fin d → ZMod p,
            ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) ≤
          (p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ nr := fun f hf => by
        have hf_LF : f ∈ LF := (mem_filter.mp hf).1
        have hPf : P_of f hf_LF = P := by
          have := (mem_filter.mp hf).2
          rwa [show patMap f = P_of f hf_LF from dite_eq_left_of_eq_true (eq_true hf_LF)] at this
        have hvf : v_of f hf_LF = v := hv_same f hf_LF hPf
        let ψ : Fin v → ZMod p := fun i => φ_of f hf_LF ⟨(perm i).1, hvf.symm ▸ (perm i).2⟩
        refine tuple_forest_bound hs hsp hm_d hv (edges := edgesPerm) (ψ := ψ)
          (fun i₁ i₂ h => perm.injective (Fin.ext (by
            have h1 := hφ_inj f hf_LF h
            exact congrArg (Fin.val (n := v_of f hf_LF)) h1)))
          (fun j => ⟨by
            simp only [ψ, edgesPerm, Equiv.apply_symm_apply, edgesP]
            have h1 := (hP_of f hf_LF j).2.2.2.1 (hP_of f hf_LF j).1
            rw [h1]; congr 1; apply Fin.ext; simp [hPf],
           by
            simp only [ψ, edgesPerm, Equiv.apply_symm_apply, edgesP]
            have h2 := (hP_of f hf_LF j).2.2.2.2 (hP_of f hf_LF j).2.1
            rw [h2]; congr 1; apply Fin.ext; simp [hPf]⟩)
          (fun i => by
            obtain ⟨j, hj | hj⟩ := hedges_cov (perm i)
            · exact ⟨j, Or.inl (by simp [edgesPerm, hj])⟩
            · exact ⟨j, Or.inr (by simp [edgesPerm, hj])⟩)
          isRoot par
          (fun i hri => by
            obtain ⟨hlt, j, hj⟩ := hpar_edge i hri
            refine ⟨hlt, j, ?_⟩
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by simp [edgesPerm, h1], by simp [edgesPerm, h2]⟩
            · exact Or.inr ⟨by simp [edgesPerm, h1], by simp [edgesPerm, h2]⟩)
      have hfib_card : (LF.filter fun f => patMap f = P).card ≤ I.card ^ c * s ^ nr :=
        lf_fiber_card_le hIK hK_le LF
          (fun f hf j => mem_product.mp (mem_filter.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hf).1) j)).1)
          P edgesP (fun _ => rfl) (fun _ => rfl) hedges_cov perm isRoot hroot_edge
          (LF.filter fun f => patMap f = P) (Finset.filter_subset _ _) v_of φ_of
          (fun f hf => by
            have hf_LF : f ∈ LF := (mem_filter.mp hf).1
            have hPf : P_of f hf_LF = P := by
              have := (mem_filter.mp hf).2
              rwa [show patMap f = P_of f hf_LF from dite_eq_left_of_eq_true (eq_true hf_LF)] at this
            exact hv_same f hf_LF hPf)
          (fun f hf j => by
            have hf_LF : f ∈ LF := (mem_filter.mp hf).1
            have hPf : P_of f hf_LF = P := by
              have := (mem_filter.mp hf).2
              rwa [show patMap f = P_of f hf_LF from dite_eq_left_of_eq_true (eq_true hf_LF)] at this
            have h1 : (P j).1.1 < v_of f hf_LF := hPf ▸ (hP_of f hf_LF j).1
            have h2 : (P j).2.1 < v_of f hf_LF := hPf ▸ (hP_of f hf_LF j).2.1
            refine ⟨h1, h2, ?_, ?_⟩
            · rw [(hP_of f hf_LF j).2.2.2.1 (hP_of f hf_LF j).1]; congr 1; apply Fin.ext; simp [hPf]
            · rw [(hP_of f hf_LF j).2.2.2.2 (hP_of f hf_LF j).2.1]; congr 1; apply Fin.ext; simp [hPf])
      have hsum_le : ∑ f ∈ LF.filter (fun f => patMap f = P), ∑ a : Fin d → ZMod p,
            ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2) ≤
          ((LF.filter fun f => patMap f = P).card : ℝ) *
            ((p : ℝ) ^ d * (2 : ℝ) ^ m * (8 / (s : ℝ)) ^ nr) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm_le
      exact hsum_le.trans (lf_fiber_sum_algebra hs hI_pos (by omega) (by omega) _ hfib_card)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_fib, Finset.sum_empty]; positivity
  calc ∑ P : Fin m → Fin m × Fin m,
          ∑ f ∈ LF.filter (fun f => patMap f = P), ∑ a : Fin d → ZMod p,
            ∏ j : Fin m, centeredKernel p s (polyEval a (f j).1) (polyEval a (f j).2)
      ≤ ((Fintype.card (Fin m → Fin m × Fin m) : ℕ) : ℝ) *
          ((p : ℝ) ^ d * (16 : ℝ) ^ m * (I.card : ℝ) ^ r) := by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_le_sum fun P _ => hfiber_bound P
    _ = (p : ℝ) ^ d * ((2 * r : ℕ) : ℝ) ^ (4 * r) * (16 : ℝ) ^ (2 * r) * (I.card : ℝ) ^ r := by
        have hcardP : Fintype.card (Fin m → Fin m × Fin m) = (2 * r) ^ (4 * r) := by
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]
          congr 1; simp [m]; ring
        rw [hcardP]; push_cast; simp [m]; ring

/-- **Markov tail bound for collision sums (pure `ℕ`)**:
under the hypotheses of `sum_centered_pair_pow_le`, the number of degree-`< d` polynomials `a` for
which `∑_{x ∈ I} bucketLoad s K a (polyHash s a x) ≥ 7 * I.card` satisfies
`#{a | 7 * I.card ≤ ∑_{x ∈ I} bucketLoad s K a (polyHash s a x)} * I.card ^ r`
`≤ p ^ d * (2 * r) ^ (4 * r) * 64 ^ r`. -/
theorem card_blockLoad_ge_le {p d s r : ℕ} [Fact p.Prime] (hs : 0 < s) (hsp : s ≤ p)
    (hr : 1 ≤ r) (hd : 4 * r ≤ d) {I K : Finset (ZMod p)} (hIK : I ⊆ K)
    (hI_pos : 1 ≤ I.card) (hK_le : K.card ≤ s) :
    ((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
      7 * I.card ≤ ∑ x ∈ I, bucketLoad s K a (polyHash s a x)).card * I.card ^ r ≤
      p ^ d * (2 * r) ^ (4 * r) * 64 ^ r := by
  let E := (I ×ˢ K).filter fun e => e.1 ≠ e.2
  have hload_eq : ∀ a : Fin d → ZMod p,
      ∑ x ∈ I, bucketLoad s K a (polyHash s a x) =
      I.card + (E.filter fun e => polyHash s a e.1 = polyHash s a e.2).card := by
    intro a
    have hsplit : ∀ x ∈ I,
        bucketLoad s K a (polyHash s a x) =
        1 + ((K.filter fun y => x ≠ y ∧ polyHash s a x = polyHash s a y).card) := by
      intro x hx
      unfold bucketLoad
      have hx_in : x ∈ K.filter (fun y => polyHash s a y = polyHash s a x) :=
        mem_filter.mpr ⟨hIK hx, rfl⟩
      rw [← Finset.card_erase_add_one hx_in, add_comm]
      congr 2
      ext y; simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hne, hyK, heq⟩; exact ⟨hyK, Ne.symm hne, heq.symm⟩
      · rintro ⟨hyK, hne, heq⟩; exact ⟨Ne.symm hne, hyK, heq.symm⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.card_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => by
      by_cases h1 : x ≠ y <;> by_cases h2 : polyHash s a x = polyHash s a y <;> simp [h1, h2]
  have hE_card : E.card ≤ I.card * s := by
    calc E.card ≤ (I ×ˢ K).card := Finset.card_filter_le _ _
      _ = I.card * K.card := Finset.card_product _ _
      _ ≤ I.card * s := Nat.mul_le_mul_left _ hK_le
  have hkernel_ge : ∀ a : Fin d → ZMod p,
      7 * I.card ≤ ∑ x ∈ I, bucketLoad s K a (polyHash s a x) →
      (2 * (I.card : ℝ)) ^ (2 * r) ≤
        (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ (2 * r) := by
    intro a ha
    rw [hload_eq a] at ha
    have hcol : 6 * I.card ≤ (E.filter fun e => polyHash s a e.1 = polyHash s a e.2).card := by omega
    have hpt : ∀ e ∈ E,
        (if polyHash s a e.1 = polyHash s a e.2 then (1 : ℝ) else 0) ≤
        centeredKernel p s (polyEval a e.1) (polyEval a e.2) + 4 / (s : ℝ) := by
      intro e _
      unfold centeredKernel polyHash
      have h1 := bucketProb_le_two_div hs hsp ((polyEval a e.1).val % s)
      have h2 := bucketProb_le_two_div hs hsp ((polyEval a e.2).val % s)
      have h3 := collisionProb_nonneg p s
      have h4 : 2 / (s : ℝ) + 2 / (s : ℝ) = 4 / (s : ℝ) := by ring
      linarith
    have hsum_le : ((E.filter fun e => polyHash s a e.1 = polyHash s a e.2).card : ℝ) ≤
        (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) + 4 * (I.card : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      calc ((E.filter fun e => polyHash s a e.1 = polyHash s a e.2).card : ℝ)
          = ∑ e ∈ E, if polyHash s a e.1 = polyHash s a e.2 then (1 : ℝ) else 0 := by
              rw [Finset.card_filter]; push_cast; rfl
        _ ≤ ∑ e ∈ E, (centeredKernel p s (polyEval a e.1) (polyEval a e.2) + 4 / (s : ℝ)) :=
              Finset.sum_le_sum hpt
        _ = (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) +
              (E.card : ℝ) * (4 / (s : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) +
              ((I.card : ℝ) * (s : ℝ)) * (4 / (s : ℝ)) := by
              have hEc : (E.card : ℝ) ≤ (I.card : ℝ) * (s : ℝ) := by exact_mod_cast hE_card
              gcongr
        _ = (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) + 4 * (I.card : ℝ) := by
              field_simp
    have hge2I : 2 * (I.card : ℝ) ≤ ∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2) := by
      have hcol_r : 6 * (I.card : ℝ) ≤ ((E.filter fun e => polyHash s a e.1 = polyHash s a e.2).card : ℝ) := by
        exact_mod_cast hcol
      linarith
    exact pow_le_pow_left₀ (by positivity) hge2I (2 * r)
  have hmom := sum_centered_pair_pow_le hs hsp hr hd hIK hI_pos hK_le
  have hreal :
      (((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
        7 * I.card ≤ ∑ x ∈ I, bucketLoad s K a (polyHash s a x)).card : ℝ) * (I.card : ℝ) ^ r ≤
      (p : ℝ) ^ d * ((2 * r : ℕ) : ℝ) ^ (4 * r) * (64 : ℝ) ^ r := by
    have hI_pos_r : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_pos
    have hmarkov :
        (((Finset.univ : Finset (Fin d → ZMod p)).filter fun a =>
          7 * I.card ≤ ∑ x ∈ I, bucketLoad s K a (polyHash s a x)).card : ℝ) *
          (2 * (I.card : ℝ)) ^ (2 * r) ≤
        ∑ a : Fin d → ZMod p, (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ (2 * r) := by
      calc _ = ∑ _a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter
                (fun a => 7 * I.card ≤ ∑ x ∈ I, bucketLoad s K a (polyHash s a x)),
                (2 * (I.card : ℝ)) ^ (2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin d → ZMod p)).filter
                (fun a => 7 * I.card ≤ ∑ x ∈ I, bucketLoad s K a (polyHash s a x)),
                (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ (2 * r) :=
              Finset.sum_le_sum fun a ha => hkernel_ge a (mem_filter.mp ha).2
        _ ≤ ∑ a : Fin d → ZMod p,
                (∑ e ∈ E, centeredKernel p s (polyEval a e.1) (polyEval a e.2)) ^ (2 * r) :=
              Finset.sum_le_univ_sum_of_nonneg fun a => by
                rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
    have hcomb := hmarkov.trans hmom
    have h4 : (2 * (I.card : ℝ)) ^ (2 * r) = (4 : ℝ) ^ r * (I.card : ℝ) ^ r * (I.card : ℝ) ^ r := by
      rw [mul_pow, pow_mul (2 : ℝ), pow_mul (I.card : ℝ), sq (I.card : ℝ), mul_pow]; norm_num; ring
    have h16 : (16 : ℝ) ^ (2 * r) = (64 : ℝ) ^ r * (4 : ℝ) ^ r := by
      rw [pow_mul (16 : ℝ), ← mul_pow]; norm_num
    rw [h4, h16] at hcomb
    have hfac : (0 : ℝ) < (4 : ℝ) ^ r * (I.card : ℝ) ^ r := by positivity
    nlinarith
  exact_mod_cast hreal

end Vizing.Dict
