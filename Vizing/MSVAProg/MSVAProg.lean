module

public import Vizing.MSVAProg.MSVAAttemptDet
public import WordRAM.Sep.ProbSpec
public import WordRAM.Wide.Pos

/-!
# Multi-Step Vizing Algorithm (MSVA): one randomized attempt with Markov cutoff

This file implements `msvaAttemptProg`, one randomized attempt of the Multi-Step Vizing Algorithm
of [BernshteynD23] (Proposition C.3, simple graphs) and [Dhawan24] (Proposition C.5, loopless
multigraphs) with the Markov iteration cutoff `T = msvaIterCutoff m λ` (`Vizing/MSVA/Pow2Param.lean`),
and proves both its deterministic worst-case specification (`msvaAttemptProg_meets`) and its
`≤ 1 / 2` failure-probability specification (`msvaAttemptProg_proposition_C_5` and
`msvaAttemptProg_proposition_C_3`).

## Structure

1. **Cylinder measure (`coins_readWords_pred`)**: for any fixed starting bit position `p0` and
   widths `bs : Fin k → ℕ` (`bs i ≤ w`), reading `k` consecutive `w`-bit words and masking each to
   `bs i` bits induces the uniform product distribution on `∀ i, Fin (2 ^ bs i)` under `coins`.
2. **Exact finite-counting bound (`card_msvaAttemptBad_le`)**: combining 2-round capped rejection
   sampling on `λ = |U|` (with power-of-2 ceiling `B = 2 ^ Nat.clog 2 λ`) with the Markov cutoff
   bound `runningInputs_card_msvaIterCutoff_le` (`4 * |ℐ^(T)| ≤ 2 * λ * ℓ ^ T`), at most `7 / 16`
   of the `(B * B * 2 * ℓ ^ T)` random tuples fail (`≤ 1 / 2`).
3. **Program `msvaAttemptProg`**:
   - Reads `lam := mem[uncolP]`, computes `maxIters := iterCutoffP(m, lam)`, draws `r1, r2, xBit`
     via `rand()` and fills `randBuf[0..maxIters)` via `fillRandShiftProg` (always consuming
     `(3 + maxIters) * w` bits at fixed offsets!), runs `msvaAttemptDetProg`, zeroes
     `randBuf[0..maxIters)`, and returns `res ∈ {0, 1}`.
   - `msvaAttemptProg_meets`: deterministic worst-case `Meets` (`msvaAttemptCost`).
   - `msvaAttemptProg_proposition_C_5`: `MeetsP` with failure bound `1 / 2` (Proposition C.5,
     loopless multigraphs).
   - `msvaAttemptProg_proposition_C_3`: `MeetsP` with failure bound `1 / 2` (Proposition C.3,
     simple graphs).
4. **Polynomial cost bound (`msvaAttemptCost_le_const_mul`)**:
   `msvaAttemptCost Δ κ (msvaPow2Param Δ) Δ (2 * msvaPow2Param Δ) m lam ≤
     msvaAttemptPolyConst * Δ ^ 16 * (Nat.size ((2 * m) / lam) + 2)` for `1 ≤ Δ`, `κ ≤ 2 * Δ`.
-/

@[expose] public section

namespace Vizing.MSVAProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.MSVA MeasureTheory
open scoped ENNReal BigOperators

/-! ### 1. Cylinder measure for consecutive masked `readWord` draws -/

/-- Exact measure of a single cylinder matching `k` consecutive `w`-bit words truncated to `bs i`
bits starting at bit position `p0`. -/
theorem coins_readWords_eq {k w : ℕ} (p0 : ℕ) (bs : Fin k → ℕ)
    (hbw : ∀ i, bs i ≤ w) (v : ∀ i : Fin k, Fin (2 ^ bs i)) :
    coins {ω | ∀ i : Fin k, readWord ω (p0 + i.val * w) (bs i) = (v i).val} =
      ((∏ i : Fin k, 2 ^ bs i : ℕ) : ENNReal)⁻¹ := by
  induction k generalizing p0 with
  | zero =>
    have huniv : {ω : ℕ → Bool | ∀ i : Fin 0, readWord ω (p0 + i.val * w) (bs i) = (v i).val} =
        Set.univ := by ext ω; simp
    rw [huniv, measure_univ]; simp
  | succ k ih =>
    let A : Set (ℕ → Bool) := {ω | readWord ω p0 (bs 0) = (v 0).val}
    let bs' : Fin k → ℕ := fun j => bs j.succ
    let v' : ∀ j : Fin k, Fin (2 ^ bs' j) := fun j => v j.succ
    let B : Set (ℕ → Bool) := {ω | ∀ j : Fin k, readWord ω ((p0 + w) + j.val * w) (bs' j) = (v' j).val}
    have hset : {ω | ∀ i : Fin (k + 1), readWord ω (p0 + i.val * w) (bs i) = (v i).val} = A ∩ B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B, bs', v']
      constructor
      · intro h
        refine ⟨by simpa using h 0, fun j => ?_⟩
        have hj := h j.succ
        have hpos : p0 + j.succ.val * w = (p0 + w) + j.val * w := by
          simp only [Fin.val_succ]; ring
        rwa [← hpos]
      · rintro ⟨h0, hB⟩ i
        refine Fin.cases (by simpa using h0) (fun j => ?_) i
        have hpos : p0 + j.succ.val * w = (p0 + w) + j.val * w := by
          simp only [Fin.val_succ]; ring
        rw [hpos]
        exact hB j
    have hA_dep : DependsOn (· ∈ A) {j | j < p0 + w} := by
      intro ω₁ ω₂ heq
      have hrw : readWord ω₁ p0 (bs 0) = readWord ω₂ p0 (bs 0) :=
        readWord_congr fun j hj1 hj2 => heq j (show j < p0 + w by have := hbw 0; omega)
      show (readWord ω₁ p0 (bs 0) = (v 0).val) = (readWord ω₂ p0 (bs 0) = (v 0).val)
      rw [hrw]
    have hB_dep : DependsOn (· ∈ B) {j | p0 + w ≤ j} := by
      intro ω₁ ω₂ heq
      have hrw : ∀ j : Fin k,
          readWord ω₁ ((p0 + w) + j.val * w) (bs' j) =
            readWord ω₂ ((p0 + w) + j.val * w) (bs' j) := fun j =>
        readWord_congr fun t ht1 _ => heq t (show p0 + w ≤ t by omega)
      show (∀ j : Fin k, readWord ω₁ ((p0 + w) + j.val * w) (bs' j) = (v' j).val) =
           (∀ j : Fin k, readWord ω₂ ((p0 + w) + j.val * w) (bs' j) = (v' j).val)
      exact propext (forall_congr' fun j => by rw [hrw j])
    rw [hset, coins_inter_eq_mul_lt_ge (p0 + w) hA_dep hB_dep]
    have hmA : coins A = ((2 ^ bs 0 : ℕ) : ENNReal)⁻¹ := by
      have := coins_readWord_eq p0 (bs 0) (v 0).val (v 0).isLt
      simpa [A] using this
    have hmB : coins B = ((∏ j : Fin k, 2 ^ bs' j : ℕ) : ENNReal)⁻¹ :=
      ih (p0 + w) bs' (fun j => hbw j.succ) v'
    rw [hmA, hmB, Fin.prod_univ_succ, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]

/-- Exact measure of any decidable predicate on `k` consecutive masked `readWord` draws starting at
bit position `p0`. -/
theorem coins_readWords_pred {k w : ℕ} (p0 : ℕ) (bs : Fin k → ℕ)
    (hbw : ∀ i, bs i ≤ w) (P : (∀ i : Fin k, Fin (2 ^ bs i)) → Prop) [DecidablePred P] :
    coins {ω | P fun i => ⟨readWord ω (p0 + i.val * w) (bs i), readWord_lt ..⟩} =
      ((Finset.univ.filter P).card : ENNReal) / ((∏ i : Fin k, 2 ^ bs i : ℕ) : ENNReal) := by
  let cell : (∀ i : Fin k, Fin (2 ^ bs i)) → Set (ℕ → Bool) := fun v =>
    {ω | ∀ i : Fin k, readWord ω (p0 + i.val * w) (bs i) = (v i).val}
  have hUnion : {ω | P fun i => ⟨readWord ω (p0 + i.val * w) (bs i), readWord_lt ..⟩} =
      ⋃ v ∈ Finset.univ.filter P, cell v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, cell]
    constructor
    · intro hP
      exact ⟨fun i => ⟨readWord ω (p0 + i.val * w) (bs i), readWord_lt ..⟩, hP, fun _ => rfl⟩
    · rintro ⟨v, hv, hEq⟩
      have hfun : (fun i : Fin k => (⟨readWord ω (p0 + i.val * w) (bs i), readWord_lt ..⟩ : Fin (2 ^ bs i))) = v := by
        funext i; exact Fin.ext (hEq i)
      rwa [hfun]
  have hDisj : Set.PairwiseDisjoint (Finset.univ.filter P : Set (∀ i : Fin k, Fin (2 ^ bs i))) cell := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext i
    exact Fin.ext ((h1 i).symm.trans (h2 i))
  have hMeas : ∀ v ∈ Finset.univ.filter P, MeasurableSet (cell v) := fun v _ => by
    refine measurableSet_of_dependsOn_finite (Set.finite_lt_nat (p0 + k * w)) ?_
    intro ω₁ ω₂ heq
    have hrw : ∀ i : Fin k,
        readWord ω₁ (p0 + i.val * w) (bs i) = readWord ω₂ (p0 + i.val * w) (bs i) := fun i =>
      readWord_congr fun t ht1 ht2 => heq t (show t < p0 + k * w by
        have hbi := hbw i
        have hi : i.val + 1 ≤ k := i.isLt
        have hmul : (i.val + 1) * w ≤ k * w := Nat.mul_le_mul_right w hi
        have hadd : i.val * w + w = (i.val + 1) * w := by ring
        omega)
    show (∀ i : Fin k, readWord ω₁ (p0 + i.val * w) (bs i) = (v i).val) =
         (∀ i : Fin k, readWord ω₂ (p0 + i.val * w) (bs i) = (v i).val)
    exact propext (forall_congr' fun i => by rw [hrw i])
  rw [hUnion, measure_biUnion_finset hDisj hMeas]
  have hsum : ∑ v ∈ Finset.univ.filter P, coins (cell v) =
      ∑ _v ∈ Finset.univ.filter P, ((∏ i : Fin k, 2 ^ bs i : ℕ) : ENNReal)⁻¹ :=
    Finset.sum_congr rfl fun v _ => coins_readWords_eq p0 bs hbw v
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-! ### 2. Exact finite-counting failure bound (`≤ 7 / 16 ≤ 1 / 2`) -/

/-- Bit widths for the `3 + T` random draws of one MSVA attempt: two `bLam`-bit draws for
2-round capped rejection sampling on `λ`, one 1-bit draw for the endpoint orientation, and `T`
`bEll`-bit draws for the chain lengths in `[ℓ, 2ℓ)`. -/
def msvaAttemptBitWidths (bLam bEll T : ℕ) : Fin (3 + T) → ℕ := fun i =>
  if i.val < 2 then bLam
  else if i.val = 2 then 1
  else bEll

theorem prod_two_pow_msvaAttemptBitWidths (bLam bEll T : ℕ) :
    ∏ i : Fin (3 + T), 2 ^ msvaAttemptBitWidths bLam bEll T i =
      2 ^ bLam * 2 ^ bLam * 2 * (2 ^ bEll) ^ T := by
  have hsplit : (∏ i : Fin (3 + T), 2 ^ msvaAttemptBitWidths bLam bEll T i) =
      (∏ i : Fin 3, 2 ^ msvaAttemptBitWidths bLam bEll T (Fin.castAdd T i)) *
      (∏ j : Fin T, 2 ^ msvaAttemptBitWidths bLam bEll T (Fin.natAdd 3 j)) :=
    Fin.prod_univ_add _
  rw [hsplit, Fin.prod_univ_three]
  have htail : (∏ j : Fin T, 2 ^ msvaAttemptBitWidths bLam bEll T (Fin.natAdd 3 j)) =
      (2 ^ bEll) ^ T := by
    have hcongr : ∀ j : Fin T,
        2 ^ msvaAttemptBitWidths bLam bEll T (Fin.natAdd 3 j) = 2 ^ bEll := fun j => by
      simp [msvaAttemptBitWidths, show ¬ (3 + j.val < 2) by omega, show ¬ (3 + j.val = 2) by omega]
    rw [Finset.prod_congr rfl fun j _ => hcongr j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [htail]
  simp only [msvaAttemptBitWidths, Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- Equivalence splitting `∀ i : Fin (3 + T), Fin (2 ^ bs i)` into
`(Fin B × Fin B × Fin 2 × (Fin T → Fin ℓ))`. -/
def msvaTupleEquiv (bLam bEll T : ℕ) :
    (∀ i : Fin (3 + T), Fin (2 ^ msvaAttemptBitWidths bLam bEll T i)) ≃
      (Fin (2 ^ bLam) × Fin (2 ^ bLam) × Fin 2 × (Fin T → Fin (2 ^ bEll))) where
  toFun v :=
    (⟨(v ⟨0, by omega⟩).val, by simpa [msvaAttemptBitWidths] using (v ⟨0, by omega⟩).isLt⟩,
     ⟨(v ⟨1, by omega⟩).val, by simpa [msvaAttemptBitWidths] using (v ⟨1, by omega⟩).isLt⟩,
     ⟨(v ⟨2, by omega⟩).val, by simpa [msvaAttemptBitWidths] using (v ⟨2, by omega⟩).isLt⟩,
     fun j => ⟨(v ⟨3 + j.val, by omega⟩).val, by
       have hlt := (v ⟨3 + j.val, by omega⟩).isLt
       simpa [msvaAttemptBitWidths, show ¬ (3 + j.val < 2) by omega,
         show ¬ (3 + j.val = 2) by omega] using hlt⟩)
  invFun t i :=
    if h0 : i.val = 0 then
      ⟨t.1.val, by simp only [msvaAttemptBitWidths, h0, show (0 : ℕ) < 2 by omega, ↓reduceIte]; exact t.1.isLt⟩
    else if h1 : i.val = 1 then
      ⟨t.2.1.val, by simp only [msvaAttemptBitWidths, h1, show (1 : ℕ) < 2 by omega, ↓reduceIte]; exact t.2.1.isLt⟩
    else if h2 : i.val = 2 then
      ⟨t.2.2.1.val, by
        simp only [msvaAttemptBitWidths, h2, show ¬ ((2 : ℕ) < 2) by omega, ↓reduceIte, pow_one]
        exact t.2.2.1.isLt⟩
    else
      ⟨(t.2.2.2 ⟨i.val - 3, by omega⟩).val, by
        have hge3 : ¬ i.val < 2 ∧ i.val ≠ 2 := by omega
        simp only [msvaAttemptBitWidths, hge3.1, hge3.2, ↓reduceIte]
        exact (t.2.2.2 ⟨i.val - 3, by omega⟩).isLt⟩
  left_inv v := by
    funext i
    apply Fin.ext
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp
    · by_cases h1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; simp
      · by_cases h2 : i.val = 2
        · have hi : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hi]; simp
        · have hi_eq : (⟨3 + (i.val - 3), by omega⟩ : Fin (3 + T)) = i := Fin.ext (by dsimp; omega)
          simp only [h0, h1, h2, ↓reduceDIte]
          rw [hi_eq]
  right_inv t := by
    rcases t with ⟨u1, u2, bx, f⟩
    refine Prod.ext (Fin.ext (by simp)) (Prod.ext (Fin.ext (by simp))
      (Prod.ext (Fin.ext (by simp)) (funext fun j => Fin.ext ?_)))
    dsimp only
    simp [show 3 + j.val ≠ 1 by omega, show 3 + j.val ≠ 2 by omega]

/-- **Exact finite-counting bound for one MSVA attempt with Markov cutoff**:
combining 2-round capped rejection sampling on `l` (length `λ = |U| ≥ 1`, ceiling
`B = 2 ^ Nat.clog 2 λ`) with `runningInputs_card_msvaIterCutoff_le` (`4 * |ℐ^(T)| ≤ 2 * λ * ℓ^T`),
at most `7 / 16` of the `(B * B * 2 * ℓ^T)` tuples fail (`16 * |Bad| ≤ 7 * total`). -/
theorem card_msvaAttemptBad_le {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    (hφ : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    (hκ : ∀ z, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hΔ : ∀ z, (EdgeGraph.ofEdgeList es hloop).deg z ≤ Δ)
    (hκ_le : κ ≤ 2 * Δ)
    {l : List ℕ} {lam : ℕ} (hl_len : l.length = lam) (hl_nd : l.Nodup)
    (hl_fin : l.toFinset = ((EdgeGraph.ofEdgeList es hloop).uncolored φ).image Fin.val)
    (hl_pos : 1 ≤ lam)
    (hl_sub : ∀ e ∈ l, e < es.length) :
    let bLam := Nat.clog 2 lam
    let bEll := msvaPow2Log Δ
    let ℓ := msvaPow2Param Δ
    let T := msvaIterCutoff es.length lam
    let bs := msvaAttemptBitWidths bLam bEll T
    let Bad : (∀ i : Fin (3 + T), Fin (2 ^ bs i)) → Prop := fun v =>
      let u1 := (v ⟨0, by omega⟩).val
      let u2 := (v ⟨1, by omega⟩).val
      let bx := (v ⟨2, by omega⟩).val
      let ls := List.ofFn fun j : Fin T => (v ⟨3 + j.val, by omega⟩).val + ℓ
      msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub (2 ^ bLam - 1) u1 u2 bx ls = false
    16 * (Finset.univ.filter Bad).card ≤ 7 * (∏ i : Fin (3 + T), 2 ^ bs i) := by
  classical
  subst hl_len
  set G := EdgeGraph.ofEdgeList es hloop
  set bLam := Nat.clog 2 l.length
  set B := 2 ^ bLam
  set bEll := msvaPow2Log Δ
  set ℓ := msvaPow2Param Δ
  set T := msvaIterCutoff es.length l.length
  set bs := msvaAttemptBitWidths bLam bEll T
  have hℓ_eq : ℓ = 2 ^ bEll := rfl
  have hℓ_ge : msvaParam Δ ≤ ℓ := msvaParam_le_msvaPow2Param Δ
  have hℓ3 : 3 ≤ ℓ := le_trans (three_le_msvaParam Δ) hℓ_ge
  have hlam_le_B : l.length ≤ B := le_two_pow_clog l.length
  have hB_lt_2lam : B < 2 * l.length := two_pow_clog_lt_two_mul hl_pos
  have hcard_U : (G.uncolored φ).card = l.length := by
    have h1 := Finset.card_image_of_injective (G.uncolored φ) Fin.val_injective
    rw [← hl_fin, List.toFinset_card_of_nodup hl_nd] at h1
    exact h1.symm
  have hcard_E : G.edges.card = es.length := by
    simp [G, EdgeGraph.ofEdgeList]
  have hmarkov : 4 * (runningInputs G κ φ ℓ T).card ≤ 2 * l.length * ℓ ^ T := by
    have h := runningInputs_card_msvaIterCutoff_le hφ hκ hμ hΔ hκ_le (by omega) hℓ_ge
    rwa [hcard_E, hcard_U] at h
  -- Push `Bad` across `msvaTupleEquiv bLam bEll T` to `Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll))`.
  let e := msvaTupleEquiv bLam bEll T
  let BadT : Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll)) → Prop := fun t =>
    let ls := List.ofFn fun j : Fin T => (t.2.2.2 j).val + ℓ
    msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub (B - 1) t.1.val t.2.1.val t.2.2.1.val ls = false
  have hcard_eq : (Finset.univ.filter fun v : ∀ i : Fin (3 + T), Fin (2 ^ bs i) =>
      let u1 := (v ⟨0, by omega⟩).val
      let u2 := (v ⟨1, by omega⟩).val
      let bx := (v ⟨2, by omega⟩).val
      let ls := List.ofFn fun j : Fin T => (v ⟨3 + j.val, by omega⟩).val + ℓ
      msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub (B - 1) u1 u2 bx ls = false).card =
      (Finset.univ.filter BadT).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      dsimp only [BadT, e, msvaTupleEquiv]
      exact hv
    · intro v₁ _ v₂ _ heq; exact e.injective heq
    · intro t ht
      refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have heq := e.apply_symm_apply t
      dsimp only [e, msvaTupleEquiv] at heq
      have h0 : (e.symm t ⟨0, by omega⟩).val = t.1.val := congrArg (fun x => x.1.val) heq
      have h1 : (e.symm t ⟨1, by omega⟩).val = t.2.1.val := congrArg (fun x => x.2.1.val) heq
      have h2 : (e.symm t ⟨2, by omega⟩).val = t.2.2.1.val := congrArg (fun x => x.2.2.1.val) heq
      have hf : ∀ j : Fin T, (e.symm t ⟨3 + j.val, by omega⟩).val = (t.2.2.2 j).val := fun j =>
        congrArg (fun x => (x.2.2.2 j).val) heq
      simpa only [h0, h1, h2, hf] using ht
  -- Helper: from `u < l.length`, `bx < 2`, `f : Fin T → Fin (2 ^ bEll)` with `msvaResultIsDone = false`,
  -- the corresponding tuple lies in `runningInputs G κ φ ℓ T`, and `(u, bx, f) ↦ I` is injective.
  let mkInput : Fin l.length × Fin 2 × (Fin T → Fin (2 ^ bEll)) →
      (Fin es.length × Fin n) × (Fin T → ℕ) := fun p =>
    let eFin : Fin es.length := ⟨l[p.1.val]'p.1.isLt, hl_sub _ (List.getElem_mem p.1.isLt)⟩
    let xFin : Fin n := if p.2.1.val = 0 then (es[eFin.val]'eFin.isLt).1 else (es[eFin.val]'eFin.isLt).2
    ((eFin, xFin), fun j => (p.2.2 j).val + ℓ)
  have hmk_inj : Function.Injective mkInput := by
    intro p₁ p₂ heq
    have he_eq : l[p₁.1.val]'p₁.1.isLt = l[p₂.1.val]'p₂.1.isLt :=
      congrArg (fun x => x.1.1.val) heq
    have hu_eq : p₁.1 = p₂.1 := Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp he_eq)
    have hx_eq : (if p₁.2.1.val = 0 then (es[l[p₁.1.val]'p₁.1.isLt]'(hl_sub _ (List.getElem_mem p₁.1.isLt))).1
        else (es[l[p₁.1.val]'p₁.1.isLt]'(hl_sub _ (List.getElem_mem p₁.1.isLt))).2) =
      (if p₂.2.1.val = 0 then (es[l[p₂.1.val]'p₂.1.isLt]'(hl_sub _ (List.getElem_mem p₂.1.isLt))).1
        else (es[l[p₂.1.val]'p₂.1.isLt]'(hl_sub _ (List.getElem_mem p₂.1.isLt))).2) :=
      congrArg (fun x => x.1.2) heq
    have hbx_eq : p₁.2.1 = p₂.2.1 := by
      rw [hu_eq] at hx_eq
      have hne := hloop _ (List.getElem_mem (hl_sub _ (List.getElem_mem p₂.1.isLt)))
      have hb1 := p₁.2.1.isLt
      have hb2 := p₂.2.1.isLt
      by_cases h1 : p₁.2.1.val = 0 <;> by_cases h2 : p₂.2.1.val = 0
      · exact Fin.ext (by omega)
      · simp [h1, h2] at hx_eq; exact absurd hx_eq hne
      · simp [h1, h2] at hx_eq; exact absurd hx_eq.symm hne
      · exact Fin.ext (by omega)
    have hf_eq : p₁.2.2 = p₂.2.2 := by
      funext j
      have hj : (p₁.2.2 j).val + ℓ = (p₂.2.2 j).val + ℓ := congrArg (fun x => x.2 j) heq
      exact Fin.ext (by omega)
    exact Prod.ext hu_eq (Prod.ext hbx_eq hf_eq)
  have hmk_mem : ∀ (u : Fin l.length) (bx : Fin 2) (f : Fin T → Fin (2 ^ bEll)),
      let eFin : Fin es.length := ⟨l[u.val]'u.isLt, hl_sub _ (List.getElem_mem u.isLt)⟩
      let xFin : Fin n := if bx.val = 0 then (es[eFin.val]'eFin.isLt).1 else (es[eFin.val]'eFin.isLt).2
      let hxFin : xFin ∈ G.ends eFin := by
        dsimp only [xFin, G, EdgeGraph.ofEdgeList]; split_ifs
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      msvaResultIsDone (msvaRun G κ φ eFin xFin hxFin ℓ (List.ofFn fun j => (f j).val + ℓ)) = false →
      mkInput (u, bx, f) ∈ runningInputs G κ φ ℓ T := by
    intro u bx f eFin xFin hxFin hfalse
    have heFin_unc : eFin ∈ G.uncolored φ := by
      have hm : eFin.val ∈ (G.uncolored φ).image Fin.val := by
        rw [← hl_fin]; exact List.mem_toFinset.mpr (List.getElem_mem u.isLt)
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hm
      rwa [show eFin = e' from Fin.ext heq.symm]
    obtain ⟨he_mem, hnone⟩ := EdgeGraph.mem_uncolored.mp heFin_unc
    have hls_rng : ∀ j : Fin T, ℓ ≤ (f j).val + ℓ ∧ (f j).val + ℓ < 2 * ℓ := fun j => by
      have hlt : (f j).val < ℓ := by rw [hℓ_eq]; exact (f j).isLt
      omega
    have hls_list : ∀ v ∈ List.ofFn (fun j : Fin T => (f j).val + ℓ), ℓ ≤ v ∧ v < 2 * ℓ := by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hls_rng j
    obtain ⟨st, ds, hrun⟩ := (msvaRun_not_isDone_iff_running hφ hκ hμ he_mem hnone hxFin hℓ3 hls_list).mp hfalse
    exact mem_runningInputs.mpr ⟨he_mem, hnone, hxFin, hls_rng, st, ds, hrun⟩
  -- Cover `Finset.univ.filter BadT` by three sets: `S_rej`, `S_acc1`, `S_acc2`.
  let S_rej : Finset (Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll))) :=
    Finset.univ.filter fun t => l.length ≤ t.1.val ∧ l.length ≤ t.2.1.val
  let S_acc1 : Finset (Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll))) :=
    Finset.univ.filter fun t => ∃ h1 : t.1.val < l.length,
      mkInput (⟨t.1.val, h1⟩, t.2.2.1, t.2.2.2) ∈ runningInputs G κ φ ℓ T
  let S_acc2 : Finset (Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll))) :=
    Finset.univ.filter fun t => l.length ≤ t.1.val ∧ ∃ h2 : t.2.1.val < l.length,
      mkInput (⟨t.2.1.val, h2⟩, t.2.2.1, t.2.2.2) ∈ runningInputs G κ φ ℓ T
  have hsub_union : Finset.univ.filter BadT ⊆ S_rej ∪ (S_acc1 ∪ S_acc2) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadT, msvaAttemptDetSucceeds] at ht
    have hu1_and : t.1.val &&& (B - 1) = t.1.val := by
      rw [nat_and_two_pow_sub_one, Nat.mod_eq_of_lt t.1.isLt]
    have hu2_and : t.2.1.val &&& (B - 1) = t.2.1.val := by
      rw [nat_and_two_pow_sub_one, Nat.mod_eq_of_lt t.2.1.isLt]
    have hbx_and : t.2.2.1.val &&& 1 = t.2.2.1.val := by
      have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
      rw [h1, nat_and_two_pow_sub_one, pow_one, Nat.mod_eq_of_lt t.2.2.1.isLt]
    by_cases h1 : t.1.val < l.length
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      simp only [S_acc1, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h1, ?_⟩
      have hpick : pickSample2 l.length (B - 1) t.1.val t.2.1.val = t.1.val := by
        simp [pickSample2, hu1_and, h1]
      simp only [hpick, h1, ↓reduceDIte, hbx_and] at ht
      exact hmk_mem ⟨t.1.val, h1⟩ t.2.2.1 t.2.2.2 ht
    · by_cases h2 : t.2.1.val < l.length
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        simp only [S_acc2, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by omega, h2, ?_⟩
        have hpick : pickSample2 l.length (B - 1) t.1.val t.2.1.val = t.2.1.val := by
          simp [pickSample2, hu1_and, hu2_and, h1, h2]
        simp only [hpick, h2, ↓reduceDIte, hbx_and] at ht
        exact hmk_mem ⟨t.2.1.val, h2⟩ t.2.2.1 t.2.2.2 ht
      · apply Finset.mem_union_left
        simp only [S_rej, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega⟩
  -- Bound the cardinalities of `S_rej`, `S_acc1`, `S_acc2`.
  have hcard_ge : (Finset.univ.filter fun u : Fin B => l.length ≤ u.val).card = B - l.length := by
    let Ult := Finset.univ.filter fun u : Fin B => u.val < l.length
    let Uge := Finset.univ.filter fun u : Fin B => l.length ≤ u.val
    have hcompl : Ult.card = l.length := by
      refine Finset.card_bij (fun u _ => u.val)
        (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hlam_le_B⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      |>.trans (Finset.card_range l.length)
    have hdisj : Disjoint Ult Uge := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2; omega
    have hunion : Ult ∪ Uge = Finset.univ := by
      ext u; simp only [Ult, Uge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcompl] at hsum
    dsimp only [Uge] at hsum
    omega
  have hcard_rej : S_rej.card = (B - l.length) * (B - l.length) * 2 * ℓ ^ T := by
    let Uge := Finset.univ.filter fun u : Fin B => l.length ≤ u.val
    have heq : S_rej = Uge ×ˢ (Uge ×ˢ ((Finset.univ : Finset (Fin 2)) ×ˢ
        (Finset.univ : Finset (Fin T → Fin (2 ^ bEll))))) := by
      ext t; simp [S_rej, Uge]
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_product, hcard_ge,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← hℓ_eq]
    ring
  have hcard_acc1 : S_acc1.card ≤ B * (runningInputs G κ φ ℓ T).card := by
    let g : Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll)) →
        Fin B × ((Fin es.length × Fin n) × (Fin T → ℕ)) := fun t =>
      if h1 : t.1.val < l.length then (t.2.1, mkInput (⟨t.1.val, h1⟩, t.2.2.1, t.2.2.2))
      else (t.2.1, mkInput (⟨0, by omega⟩, t.2.2.1, t.2.2.2))
    have hle : S_acc1.card ≤ ((Finset.univ : Finset (Fin B)) ×ˢ runningInputs G κ φ ℓ T).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro t ht
        obtain ⟨h1, hmem⟩ := (Finset.mem_filter.mp ht).2
        simp only [g, h1, ↓reduceDIte, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and]
        exact hmem
      · intro t₁ ht₁ t₂ ht₂ hgeq
        obtain ⟨h1, _⟩ := (Finset.mem_filter.mp ht₁).2
        obtain ⟨h2, _⟩ := (Finset.mem_filter.mp ht₂).2
        simp only [g, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hgeq
        have hp := hmk_inj hgeq.2
        have h1eq : t₁.1 = t₂.1 := Fin.ext (congrArg (fun x => x.1.val) hp)
        have hbx : t₁.2.2.1 = t₂.2.2.1 := congrArg (fun x => x.2.1) hp
        have hf : t₁.2.2.2 = t₂.2.2.2 := congrArg (fun x => x.2.2) hp
        exact Prod.ext h1eq (Prod.ext hgeq.1 (Prod.ext hbx hf))
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hcard_acc2 : S_acc2.card ≤ (B - l.length) * (runningInputs G κ φ ℓ T).card := by
    let Uge := Finset.univ.filter fun u : Fin B => l.length ≤ u.val
    let g : Fin B × Fin B × Fin 2 × (Fin T → Fin (2 ^ bEll)) →
        Fin B × ((Fin es.length × Fin n) × (Fin T → ℕ)) := fun t =>
      if h2 : t.2.1.val < l.length then (t.1, mkInput (⟨t.2.1.val, h2⟩, t.2.2.1, t.2.2.2))
      else (t.1, mkInput (⟨0, by omega⟩, t.2.2.1, t.2.2.2))
    have hle : S_acc2.card ≤ (Uge ×ˢ runningInputs G κ φ ℓ T).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro t ht
        obtain ⟨hge1, h2, hmem⟩ := (Finset.mem_filter.mp ht).2
        simp only [g, h2, ↓reduceDIte, Finset.mem_coe, Finset.mem_product, Uge, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hge1, hmem⟩
      · intro t₁ ht₁ t₂ ht₂ hgeq
        obtain ⟨_, h1, _⟩ := (Finset.mem_filter.mp ht₁).2
        obtain ⟨_, h2, _⟩ := (Finset.mem_filter.mp ht₂).2
        simp only [g, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hgeq
        have hp := hmk_inj hgeq.2
        have h2eq : t₁.2.1 = t₂.2.1 := Fin.ext (congrArg (fun x => x.1.val) hp)
        have hbx : t₁.2.2.1 = t₂.2.2.1 := congrArg (fun x => x.2.1) hp
        have hf : t₁.2.2.2 = t₂.2.2.2 := congrArg (fun x => x.2.2) hp
        exact Prod.ext hgeq.1 (Prod.ext h2eq (Prod.ext hbx hf))
    rw [Finset.card_product, hcard_ge] at hle
    exact hle
  -- Combine all three bounds and finish by `ℕ` algebra.
  have hbad_le : (Finset.univ.filter BadT).card ≤
      (B - l.length) * (B - l.length) * 2 * ℓ ^ T +
        (B + (B - l.length)) * (runningInputs G κ φ ℓ T).card := by
    calc (Finset.univ.filter BadT).card
        ≤ (S_rej ∪ (S_acc1 ∪ S_acc2)).card := Finset.card_le_card hsub_union
      _ ≤ S_rej.card + (S_acc1 ∪ S_acc2).card := Finset.card_union_le _ _
      _ ≤ S_rej.card + (S_acc1.card + S_acc2.card) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ (B - l.length) * (B - l.length) * 2 * ℓ ^ T +
            (B * (runningInputs G κ φ ℓ T).card + (B - l.length) * (runningInputs G κ φ ℓ T).card) := by
          rw [hcard_rej]; exact Nat.add_le_add_left (Nat.add_le_add hcard_acc1 hcard_acc2) _
      _ = (B - l.length) * (B - l.length) * 2 * ℓ ^ T +
            (B + (B - l.length)) * (runningInputs G κ φ ℓ T).card := by ring
  dsimp only
  rw [hcard_eq, prod_two_pow_msvaAttemptBitWidths]
  change 16 * (Finset.univ.filter BadT).card ≤ 7 * (B * B * 2 * ℓ ^ T)
  set d := B - l.length
  set R := (runningInputs G κ φ ℓ T).card
  set P := ℓ ^ T
  have hB_eq : B = d + l.length := by omega
  have h2d_le_B : 2 * d ≤ B := by omega
  have h4d2_le : 4 * (d * d) ≤ B * B := by nlinarith
  have hstep1 : 16 * ((B + d) * R) ≤ 4 * (B + d) * (2 * l.length * P) := by
    have hmul := Nat.mul_le_mul_left (4 * (B + d)) hmarkov
    calc 16 * ((B + d) * R) = 4 * (B + d) * (4 * R) := by ring
      _ ≤ 4 * (B + d) * (2 * l.length * P) := hmul
  have hid : 16 * (d * d * 2 * P) + 4 * (B + d) * (2 * l.length * P) =
      (12 * (d * d) + 4 * (B * B)) * (2 * P) := by
    rw [hB_eq]; ring
  calc 16 * (Finset.univ.filter BadT).card
      ≤ 16 * (d * d * 2 * P + (B + d) * R) := Nat.mul_le_mul_left 16 hbad_le
    _ = 16 * (d * d * 2 * P) + 16 * ((B + d) * R) := by ring
    _ ≤ 16 * (d * d * 2 * P) + 4 * (B + d) * (2 * l.length * P) :=
        Nat.add_le_add_left hstep1 _
    _ = (12 * (d * d) + 4 * (B * B)) * (2 * P) := hid
    _ ≤ (3 * (B * B) + 4 * (B * B)) * (2 * P) := by
        apply Nat.mul_le_mul_right
        omega
    _ = 7 * (B * B * 2 * P) := by ring

/-! ### 3. `msvaAttemptProg`: deterministic and probabilistic (Propositions C.5 & C.3) specs -/

/-- One randomized MSVA attempt with Markov iteration cutoff `T = msvaIterCutoff m lam`.
Takes the power-of-2 mask `maskU = 2 ^ Nat.clog 2 lam - 1` (maintained in `O(1)` time by the
caller across the `Lemma C.4` loop), always consumes `(3 + T) * w` random bits at fixed offsets,
and returns `1` on success (coloring one uncolored edge and deleting it from `uncolP`) or `0` on
timeout/rejection (leaving `colP` and `uncolP` unchanged). All scratch arrays (including `randBufP`)
are returned zeroed. -/
wram_def msvaAttemptProg (iterCutoffP fillRandP attemptDetP zeroP : ℕ)
    (eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
     stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
     candFP, candPP, state5P, tmp3P, out4P, kappa, delta, ell, randBufP, m, maskU) {
  lam := mem[uncolP]
  maxIters := iterCutoffP(m, lam)
  maskEll := ell - 1
  r1 := rand()
  r2 := rand()
  xBit := rand()
  z := fillRandP(randBufP, maxIters, maskEll, ell)
  res := attemptDetP(eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
           stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
           candFP, candPP, state5P, tmp3P, out4P, kappa, delta, ell,
           randBufP, maxIters, lam, maskU, r1, r2, xBit)
  z := zeroP(randBufP, 0, maxIters)
  return res
}

structure MSVAAttemptArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  μ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ

/-- Deterministic worst-case step budget for one randomized MSVA attempt with Markov cutoff
`T = msvaIterCutoff m lam`: `O((T + 1) * Δ * (Δ + κ + ℓ))`. -/
def msvaAttemptCost (Δ κ ℓ fanCap pathCap m lam : ℕ) : ℕ :=
  let T := msvaIterCutoff m lam
  msvaAttemptDetCost Δ κ ℓ fanCap pathCap T + 80 * T + 12 * Nat.size ((2 * m) / lam) + 340

/-- Core heap assertion shared by `msvaAttemptPre`, `msvaAttemptSpec.post`, and `msvaAttemptDetSpec`
(everything except `uncolP` and `randBufP`). -/
def msvaAttemptCore {n : ℕ} (es : List (Fin n × Fin n)) (head next : List ℕ)
    (κ fanCap pathCap maxCap : ℕ) (φ : Fin es.length → Option ℕ)
    (eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
     candFP candPP state5P tmp3P out4P : ℕ) : Assn :=
  Assn.list eP (edgeCells (toNatEdges es)) *
  Assn.list headP head *
  Assn.list nextP next *
  Assn.list colP (colList φ) *
  Assn.list usedP (List.replicate (κ + 1) 0) *
  Assn.list curP (List.replicate n 0) *
  Assn.list inFanP (List.replicate es.length 0) *
  Assn.list visVP (List.replicate n 0) *
  Assn.list visEP (List.replicate es.length 0) *
  msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap
    ([] : List (StepRecord (Fin n) (Fin es.length))) *
  Assn.list candFP (List.replicate fanCap 0) *
  Assn.list candPP (List.replicate pathCap 0) *
  (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
  (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
  (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0)

theorem msvaAttemptCore_eq {n : ℕ} (es : List (Fin n × Fin n)) (head next : List ℕ)
    (κ fanCap pathCap maxCap : ℕ) (φ : Fin es.length → Option ℕ)
    (eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
     candFP candPP state5P tmp3P out4P : ℕ) :
    msvaAttemptCore es head next κ fanCap pathCap maxCap φ eP headP nextP colP usedP curP inFanP
      visVP visEP stkMetaP stkFanP stkPathP candFP candPP state5P tmp3P out4P =
    Assn.list eP (edgeCells (toNatEdges es)) *
    Assn.list headP head * Assn.list nextP next *
    Assn.list colP (colList φ) *
    Assn.list usedP (List.replicate (κ + 1) 0) *
    Assn.list curP (List.replicate n 0) *
    Assn.list inFanP (List.replicate es.length 0) *
    Assn.list visVP (List.replicate n 0) *
    Assn.list visEP (List.replicate es.length 0) *
    msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap
      ([] : List (StepRecord (Fin n) (Fin es.length))) *
    Assn.list candFP (List.replicate fanCap 0) *
    Assn.list candPP (List.replicate pathCap 0) *
    (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
    (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
    (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) := rfl

private theorem msvaAttemptCore_mul_uncol_eq {n : ℕ} (es : List (Fin n × Fin n)) (head next : List ℕ)
    (κ fanCap pathCap maxCap : ℕ) (φ : Fin es.length → Option ℕ)
    (eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
     candFP candPP state5P tmp3P out4P : ℕ) (P : Prop) (U : Assn) :
    ⌜P⌝ * (msvaAttemptCore es head next κ fanCap pathCap maxCap φ eP headP nextP colP usedP curP
      inFanP visVP visEP stkMetaP stkFanP stkPathP candFP candPP state5P tmp3P out4P * U) =
    ⌜P⌝ * Assn.list eP (edgeCells (toNatEdges es)) *
    Assn.list headP head * Assn.list nextP next *
    Assn.list colP (colList φ) * U *
    Assn.list usedP (List.replicate (κ + 1) 0) *
    Assn.list curP (List.replicate n 0) *
    Assn.list inFanP (List.replicate es.length 0) *
    Assn.list visVP (List.replicate n 0) *
    Assn.list visEP (List.replicate es.length 0) *
    msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap
      ([] : List (StepRecord (Fin n) (Fin es.length))) *
    Assn.list candFP (List.replicate fanCap 0) *
    Assn.list candPP (List.replicate pathCap 0) *
    (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
    (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
    (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) := by
  unfold msvaAttemptCore; ac_rfl

/-- Deterministic specification of `msvaAttemptProg`: returns `r ∈ {0, 1}`, extends `φ` by one
uncolored edge when `r = 1`, leaves `φ` and `uncolP` unchanged when `r = 0`, and returns all
scratch arrays (including `randBufP`) zeroed. -/
def msvaAttemptSpec (w : ℕ) : Spec MSVAAttemptArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let lam := (G.uncolored a.φ).card
    let ℓ := msvaPow2Param a.Δ
    let maskU := 2 ^ Nat.clog 2 lam - 1
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (uncolP : ℕ)
      (usedP : ℕ) (curP : ℕ) (inFanP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ),
      (⌜args = [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, ℓ,
          randBufP, a.es.length, maskU] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        a.κ ≤ 2 * a.Δ ∧
        1 ≤ lam ∧
        msvaIterCutoff a.es.length lam ≤ a.maxCap ∧
        1 ≤ a.fanCap ∧ a.Δ ≤ a.fanCap ∧ 2 * ℓ ≤ a.pathCap ∧
        2 * a.es.length < 2 ^ w ∧
        a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ a.pathCap < 2 ^ w ∧
        a.maxCap < 2 ^ w ∧ 2 * ℓ ≤ 2 ^ w ∧ 6 < 2 ^ w ∧
        msvaPow2Log a.Δ ≤ w ∧ Nat.clog 2 lam ≤ w ∧
        randBufP + a.maxCap ≤ 2 ^ w⌝ *
      (msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap a.φ
          eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P *
        idxSet uncolP a.es.length ((G.uncolored a.φ).image Fin.val))) *
      Assn.list randBufP (List.replicate a.maxCap 0)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let lam := (G.uncolored a.φ).card
    let ℓ := msvaPow2Param a.Δ
    let maskU := 2 ^ Nat.clog 2 lam - 1
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (uncolP : ℕ)
      (usedP : ℕ) (curP : ℕ) (inFanP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ)
      (φ' : Fin a.es.length → Option ℕ),
      (⌜args = [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, ℓ,
          randBufP, a.es.length, maskU] ∧
        (r = 0 ∨ r = 1) ∧
        (r = 1 → ∃ e ∈ G.uncolored a.φ,
          G.IsPartialColoring a.κ φ' ∧
          G.ExtendsToEdge a.κ a.φ φ' e ∧
          G.uncolored φ' = (G.uncolored a.φ).erase e ∧
          (G.uncolored φ').card + 1 = (G.uncolored a.φ).card) ∧
        (r = 0 → φ' = a.φ)⌝ *
      (msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap φ'
          eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P *
        idxSet uncolP a.es.length ((G.uncolored φ').image Fin.val))) *
      Assn.list randBufP (List.replicate a.maxCap 0)

/-- Probabilistic success specification (Propositions C.5 and C.3): same as `msvaAttemptSpec`,
requiring `r = 1` (so one uncolored edge is colored and deleted from `uncolP`). -/
def msvaAttemptSuccSpec (w : ℕ) : Spec MSVAAttemptArg where
  pre := (msvaAttemptSpec w).pre
  post := fun a args r => ⌜r = 1⌝ * (msvaAttemptSpec w).post a args r

theorem zeroCredit_idxSetList (a N : ℕ) (l : List ℕ) : Assn.ZeroCredit (idxSetList a N l) :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
          (Assn.zeroCredit_pointsTo _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)

theorem zeroCredit_idxSet (a N : ℕ) (S : Finset ℕ) : Assn.ZeroCredit (idxSet a N S) :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_idxSetList _ _ _)

theorem zeroCredit_msvaStackAssn {n m : ℕ} (stkMetaP stkFanP stkPathP fanCap pathCap maxCap : ℕ)
    (steps : List (StepRecord (Fin n) (Fin m))) :
    Assn.ZeroCredit (msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps) := by
  unfold msvaStackAssn
  exact Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
    (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)

theorem zeroCredit_msvaAttemptCore {n : ℕ} {es : List (Fin n × Fin n)} {head next : List ℕ}
    {κ fanCap pathCap maxCap : ℕ} {φ : Fin es.length → Option ℕ}
    {eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
     candFP candPP state5P tmp3P out4P : ℕ} :
    Assn.ZeroCredit (msvaAttemptCore es head next κ fanCap pathCap maxCap φ eP headP nextP colP
      usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP candFP candPP state5P tmp3P out4P) := by
  unfold msvaAttemptCore msvaStackAssn
  repeat' apply Assn.zeroCredit_mul
  all_goals first
    | exact Assn.zeroCredit_list _ _
    | exact Assn.zeroCredit_pointsTo _ _

theorem zeroCredit_msvaAttemptPost (w : ℕ) (a : MSVAAttemptArg) (args : List ℕ) (r : ℕ) :
    Assn.ZeroCredit ((msvaAttemptSpec w).post a args r) := by
  unfold msvaAttemptSpec
  refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
  exact Assn.zeroCredit_mul
    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
      (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _)))
    (Assn.zeroCredit_list _ _)

private theorem execO_priv_to_exec {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fuel : ℕ} {s : Stmt} {st : State} {o : Outcome} {st' : State} {c : ℕ}
    (h : execO (Oracle.priv isPriv) w p ω fuel s st () = some (o, st', (), c)) :
    exec w p ω fuel s st = some (o, st', c) := by
  induction fuel generalizing s st o st' c with
  | zero => simp [execO] at h
  | succ fuel ih =>
    cases s with
    | nop => simpa [execO, exec] using h
    | assign r e =>
      simp only [execO, exec] at h ⊢
      cases he : e.evalOut w isPriv st with
      | none => simp [he] at h
      | some v =>
        rw [Expr.evalOut_eq_eval he]
        simpa [he] using h
    | store a e =>
      simp only [execO, exec, oracle_priv_isPriv] at h ⊢
      cases ha : a.evalOut w isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          rw [Expr.evalOut_eq_eval ha, Expr.evalOut_eq_eval he]
          simp only [ha, he] at h
          cases hp : isPriv x with
          | true => simp [hp] at h
          | false => simpa [hp] using h
    | rand r => simpa [execO, exec] using h
    | seq s₁ s₂ =>
      simp only [execO, exec] at h ⊢
      cases hs₁ : execO (Oracle.priv isPriv) w p ω fuel s₁ st () with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ⟨⟩, c₁⟩
        rw [ih hs₁]
        simp only [hs₁] at h
        cases o₁ with
        | returned v => simpa using h
        | normal =>
          dsimp only at h ⊢
          cases hs₂ : execO (Oracle.priv isPriv) w p ω fuel s₂ st₁ () with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ⟨⟩, c₂⟩
            rw [ih hs₂]
            simpa [hs₂] using h
    | cond e s₁ s₂ =>
      simp only [execO, exec, oracle_priv_isPriv] at h ⊢
      cases he : e.evalOut w isPriv st with
      | none => simp [he] at h
      | some v =>
        rw [Expr.evalOut_eq_eval he]
        simp only [he] at h
        dsimp only at h ⊢
        split_ifs at h ⊢
        · cases hs₂ : execO (Oracle.priv isPriv) w p ω fuel s₂ st () with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ⟨⟩, c₂⟩
            rw [ih hs₂]; simpa [hs₂] using h
        · cases hs₁ : execO (Oracle.priv isPriv) w p ω fuel s₁ st () with
          | none => simp [hs₁] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ⟨⟩, c₁⟩
            rw [ih hs₁]; simpa [hs₁] using h
    | loop e body =>
      simp only [execO, exec, oracle_priv_isPriv] at h ⊢
      cases he : e.evalOut w isPriv st with
      | none => simp [he] at h
      | some v =>
        rw [Expr.evalOut_eq_eval he]
        simp only [he] at h
        dsimp only at h ⊢
        split_ifs at h ⊢
        · simpa using h
        · cases hb : execO (Oracle.priv isPriv) w p ω fuel body st () with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ⟨⟩, c₁⟩
            rw [ih hb]
            simp only [hb] at h
            cases o₁ with
            | returned u => simpa using h
            | normal =>
              dsimp only at h ⊢
              cases hl : execO (Oracle.priv isPriv) w p ω fuel (.loop e body) st₁ () with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ⟨⟩, c₂⟩
                rw [ih hl]; simpa [hl] using h
    | call r f args =>
      simp only [execO, exec, oracle_priv_isPriv, oracle_priv_call] at h ⊢
      cases ha : WordRAM.evalArgsOut w isPriv st args with
      | none => simp [ha] at h
      | some vs =>
        rw [WordRAM.evalArgsOut_eq_evalArgs ha]
        simp only [ha] at h
        cases hp : p.procs[f]? with
        | none => simp [hp] at h
        | some body =>
          simp only [hp] at h
          dsimp only at h ⊢
          cases hb : execO (Oracle.priv isPriv) w p ω fuel body
              { mem := st.mem, regs := fun i => vs[i]?.getD 0, pos := st.pos } () with
          | none => simp [hb] at h
          | some res =>
            rcases res with ⟨o₁, st₁, ⟨⟩, c₁⟩
            have hb' : exec w p ω fuel body
                { mem := st.mem, regs := fun i => vs.getD i 0, pos := st.pos } = some (o₁, st₁, c₁) := by
              simpa [List.getD_eq_getElem?_getD] using ih hb
            rw [hb']
            cases o₁ <;> simpa [hb, Outcome.value, List.getD_eq_getElem?_getD] using h
    | ret e =>
      simp only [execO, exec, oracle_priv_isPriv] at h ⊢
      cases he : e.evalOut w isPriv st with
      | none => simp [he] at h
      | some v =>
        rw [Expr.evalOut_eq_eval he]
        simpa [he] using h

private theorem runsO_priv_to_runs {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {o : Outcome} {st' : State} {c : ℕ}
    (h : RunsO (Oracle.priv isPriv) w p ω s st () o st' () c) :
    Runs w p ω s st o st' c := by
  obtain ⟨fuel, hf⟩ := h
  exact ⟨fuel, execO_priv_to_exec hf⟩

private theorem msvaAttemptProg_omeets {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : OMeets (Oracle.priv isPriv) w p iterCutoffP
      (((msvaIterCutoffSpec w).withCost fun a _ =>
        12 * Nat.size ((2 * a.1) / a.2) + 60).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillRandP
      (((fillRandShiftSpec w).withCost fun a _ => 40 * a.1 + 35).toOSpec Unit))
    (hdet : OMeets (Oracle.priv isPriv) w p attemptDetP
      (((msvaAttemptDetSpec w).withCost fun a _ =>
        msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaAttemptSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, μ, κ, φ, fanCap, pathCap, maxCap⟩
    with hinc hφ hdeg hκ hμ hκ_le hlam1 hcut_le hfc1 hΔcap h2ℓcap hm2_lt hκ_lt hfc_lt hpc_lt
      hmax_lt h2ℓw hw hbell_w hblam_w hrb_end
  set G := EdgeGraph.ofEdgeList es hloop
  set lam := (G.uncolored φ).card
  set ℓ := msvaPow2Param Δ
  set T := msvaIterCutoff es.length lam
  have hℓ_eq : ℓ = 2 ^ msvaPow2Log Δ := rfl
  have hℓ3 : 3 ≤ ℓ := le_trans (three_le_msvaParam Δ) (msvaParam_le_msvaPow2Param Δ)
  -- Unpack `idxSet` into `idxSetList` and read `lam := mem[uncolP]`, then fold back to `idxSetList`.
  sep_apply idxSet_eq uncolP es.length ((G.uncolored φ).image Fin.val)
  sep_apply idxSetList_eq uncolP es.length l
  have hl_len : l.length = lam := by
    have h1 := Finset.card_image_of_injective (G.uncolored φ) Fin.val_injective
    rw [← h, List.toFinset_card_of_nodup h_1.nodup] at h1
    exact h1
  sep_step
  sep_apply (idxSetList_intro h_1)
  -- Call `iterCutoffP(m, lam)`
  sep_step from (es.length, lam)
  -- `maskEll := ℓ - 1`
  have hmaskEll_eq : ℓ - 1 = 2 ^ msvaPow2Log Δ - 1 := by rw [hℓ_eq]
  sep_step
  -- Three `rand()` draws: `r1`, `r2`, `xBit`
  refine OSE.rand_seq (by simp) rfl rfl fun r1 hr1 => ?_
  refine OSE.rand_seq (by simp) rfl rfl fun r2 hr2 => ?_
  refine OSE.rand_seq (by simp) rfl rfl fun xBit hxBit => ?_
  -- Split `randBufP` into `T` + `(maxCap - T)` zeroed cells and call `fillRandP`
  have hrb_split : List.replicate maxCap 0 = List.replicate T 0 ++ List.replicate (maxCap - T) 0 := by
    rw [← List.replicate_add, Nat.add_sub_of_le hcut_le]
  sep_apply (congrArg (Assn.list randBufP) hrb_split)
  sep_apply (Assn.list_append randBufP (List.replicate T 0) (List.replicate (maxCap - T) 0))
  sep_step from (⟨T, msvaPow2Log Δ, ℓ⟩ : FillRandShiftArg)
  -- Call `attemptDetP`
  have hr1m : r1 &&& (2 ^ Nat.clog 2 lam - 1) < 2 ^ w := by
    rw [nat_and_two_pow_sub_one]
    exact lt_of_lt_of_le (Nat.mod_lt r1 (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hblam_w)
  have hr2m : r2 &&& (2 ^ Nat.clog 2 lam - 1) < 2 ^ w := by
    rw [nat_and_two_pow_sub_one]
    exact lt_of_lt_of_le (Nat.mod_lt r2 (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hblam_w)
  have hls_rng : ∀ v ∈ ls, ℓ ≤ v ∧ v < 2 * ℓ := fun v hv => by
    have := h_8 v hv; omega
  sep_apply msvaAttemptCore_eq es head next κ fanCap pathCap maxCap φ eP headP nextP colP usedP curP
    inFanP visVP visEP stkMetaP stkFanP stkPathP candFP candPP state5P tmp3P out4P
  sep_step from ⟨n, es, hloop, head, next, Δ, μ, κ, φ, l, h_1.nodup, h, ℓ, fanCap, pathCap,
    maxCap, ls, 2 ^ Nat.clog 2 lam - 1, r1, r2, xBit⟩
  -- Call `zeroP(randBufP, 0, T)` and rejoin `randBufP`
  sep_step from (ls, 0, T)
  have hzero_eq : zeroSliceList ls 0 T = List.replicate T 0 := by
    refine List.ext_getElem (by rw [length_zeroSliceList, h_7, List.length_replicate]) fun j hj₁ hj₂ => ?_
    have hjT : j < T := by simpa using hj₂
    simp [zeroSliceList, hjT]
  sep_apply (congrArg (Assn.list randBufP) hzero_eq)
  sep_apply (Assn.list_append randBufP (List.replicate T 0) (List.replicate (maxCap - T) 0)).symm
  sep_apply (congrArg (Assn.list randBufP) hrb_split.symm)
  sep_apply (msvaAttemptCore_eq es head next κ fanCap pathCap maxCap φ' eP headP nextP colP usedP
    curP inFanP visVP visEP stkMetaP stkFanP stkPathP candFP candPP state5P tmp3P out4P).symm
  sep_run
  · unfold msvaAttemptCost; dsimp only [T] at h_7 ⊢; rw [h_7]; omega
  · rw [hres]; split_ifs <;> simp

/-- **Deterministic worst-case correctness and time bound of `msvaAttemptProg`** (private-region
parametric `MeetsPriv` form). -/
theorem msvaAttemptProg_meetsPriv {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : MeetsPriv w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hfill : MeetsPriv w p fillRandP ((fillRandShiftSpec w).withCost fun a _ => 40 * a.1 + 35))
    (hdet : MeetsPriv w p attemptDetP ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPriv w p f ((msvaAttemptSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card) :=
  fun isPriv => msvaAttemptProg_omeets isPriv hp (hcut isPriv) (hfill isPriv) (hdet isPriv)
    (hzero isPriv)

/-- **Deterministic worst-case correctness and time bound of `msvaAttemptProg`**:
for every coin tape `ω`, `msvaAttemptProg` terminates within `msvaAttemptCost` steps, returns `0`
or `1`, extends `φ` on `1`, leaves `φ` and `uncolP` intact on `0`, and returns all scratch
(including `randBufP`) zeroed. -/
theorem msvaAttemptProg_meets {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : Meets w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hfill : Meets w p fillRandP ((fillRandShiftSpec w).withCost fun a _ => 40 * a.1 + 35))
    (hdet : Meets w p attemptDetP ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    Meets w p f ((msvaAttemptSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card) :=
  meets_iff_omeets_none.mpr <|
    msvaAttemptProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcut)
      (meets_iff_omeets_none.mp hfill) (meets_iff_omeets_none.mp hdet)
      (meets_iff_omeets_none.mp hzero)

private theorem msvaAttemptProg_proposition_C_5_omeetsP {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : OMeets (Oracle.priv isPriv) w p iterCutoffP
      (((msvaIterCutoffSpec w).withCost fun a _ =>
        12 * Nat.size ((2 * a.1) / a.2) + 60).toOSpec Unit))
    (hcut_pos : WordRAM.Wide.KeepsPos w p iterCutoffP)
    (hfill : p.procs[fillRandP]? = some fillRandShiftProg)
    (hdet : OMeets (Oracle.priv isPriv) w p attemptDetP
      (((msvaAttemptDetSpec w).withCost fun a _ =>
        msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit)) :
    OMeetsP (Oracle.priv isPriv) w p f
      (((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit)
      (fun _ _ _ => (1 / 2 : ENNReal)) := by
  refine OMeetsP.of_body rfl hp fun a args ⟨⟩ => ?_
  rcases a with ⟨n, es, hloop, head, next, Δ, μ, κ, φ, fanCap, pathCap, maxCap⟩
  set G := EdgeGraph.ofEdgeList es hloop
  set lam := (G.uncolored φ).card
  set ℓ := msvaPow2Param Δ
  set bLam := Nat.clog 2 lam
  set bEll := msvaPow2Log Δ
  set T := msvaIterCutoff es.length lam
  set maskU := 2 ^ bLam - 1
  set C_att := msvaAttemptCost Δ κ ℓ fanCap pathCap es.length lam
  intro st ⟨⟩ h hf c hpre hd hin hok hw
  -- Unpack `⌜st.regs = argRegs args ∧ () = ()⌝ * (msvaAttemptSpec.pre * $ C_att)`
  obtain ⟨⟨hregs, _⟩, hcre⟩ := Assn.pure_mul_apply.mp hpre
  dsimp only [Spec.toOSpec, Spec.withCost, msvaAttemptSuccSpec] at hcre
  rw [mul_comm] at hcre
  have hpre0 : (msvaAttemptSpec w).pre ⟨n, es, hloop, head, next, Δ, μ, κ, φ, fanCap, pathCap, maxCap⟩ args
      h (c - (C_att : ℤ)) := Assn.credits_mul_apply.mp hcre
  -- Extract existential pointers and preconditions from `(msvaAttemptSpec w).pre`.
  dsimp only [msvaAttemptSpec] at hpre0
  simp only [Assn.iSup_apply] at hpre0
  obtain ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, hpre1⟩ := hpre0
  -- Peel off `randBufP`, pure facts, `msvaAttemptCore`, and `idxSet`.
  obtain ⟨hMain, h_rb, cMain, c_rb, hd18_rb, rfl, hcsum_rb, hpreMain, hrb_list⟩ := hpre1
  obtain ⟨hpure, hMainCU⟩ := Assn.pure_mul_apply.mp hpreMain
  obtain ⟨hargs, hinc, hφ, hdeg, hκ, hμ, hκ_le, hlam1, hcut_le, hfc1, hΔcap, h2ℓcap,
    hm2_lt, hκ_lt, hfc_lt, hpc_lt, hmax_lt, h2ℓw, hw3, hbell_w, hblam_w, hrb_end⟩ := hpure
  obtain ⟨hCore, hUncol, cCore, cUncol, hd_cu, rfl, hcsum_cu, hcore_assn, hun_set⟩ := hMainCU
  -- Extract `l` from `idxSet`
  rw [idxSet_eq, Assn.iSup_apply] at hun_set
  obtain ⟨l, hl⟩ := hun_set
  obtain ⟨hl_fin, hl_list⟩ := Assn.pure_mul_apply.mp hl
  rw [idxSetList_eq, Assn.iSup_apply] at hl_list
  obtain ⟨elems, hl1⟩ := hl_list
  rw [Assn.iSup_apply] at hl1
  obtain ⟨posArr, hl2⟩ := hl1
  rw [mul_assoc, mul_assoc, mul_assoc] at hl2
  obtain ⟨hI_idx, hun_rest⟩ := Assn.pure_mul_apply.mp hl2
  have hl_len : l.length = lam := by
    have h1 := Finset.card_image_of_injective (G.uncolored φ) Fin.val_injective
    rw [← hl_fin, List.toFinset_card_of_nodup hI_idx.nodup] at h1
    exact h1
  have hl_sub : ∀ e ∈ l, e < es.length := fun e he => by
    have hm : e ∈ (G.uncolored φ).image Fin.val := by rw [← hl_fin]; exact List.mem_toFinset.mpr he
    obtain ⟨eFin, _, rfl⟩ := Finset.mem_image.mp hm; exact eFin.isLt
  have hℓ_eq : ℓ = 2 ^ bEll := rfl
  have hℓ3 : 3 ≤ ℓ := le_trans (three_le_msvaParam Δ) (msvaParam_le_msvaPow2Param Δ)
  -- Zero-credit accounting on the 3 heap pieces.
  have hc_rb0 : c_rb = 0 := Assn.zeroCredit_list _ _ _ _ hrb_list
  have hc_core0 : cCore = 0 := zeroCredit_msvaAttemptCore _ _ hcore_assn
  have hc_un0 : cUncol = 0 := zeroCredit_idxSetList _ _ _ _ _ (by
    rw [idxSetList_eq, Assn.iSup_apply]; refine ⟨elems, ?_⟩
    rw [Assn.iSup_apply]; refine ⟨posArr, ?_⟩
    rw [mul_assoc, mul_assoc, mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hI_idx, hun_rest⟩)
  have hc_eq : c = (C_att : ℤ) := by omega
  -- Split `h_rb` at `T`.
  let hMain : Heap := hCore.union hUncol
  have hrb_split_eq : List.replicate maxCap 0 =
      List.replicate T 0 ++ List.replicate (maxCap - T) 0 := by
    rw [← List.replicate_add, Nat.add_sub_of_le hcut_le]
  have hrb_sp : (Assn.list randBufP (List.replicate T 0) *
      Assn.list (randBufP + T) (List.replicate (maxCap - T) 0)) h_rb 0 := by
    have hjoin : Assn.list randBufP (List.replicate T 0) *
        Assn.list (randBufP + T) (List.replicate (maxCap - T) 0) =
        Assn.list randBufP (List.replicate maxCap 0) := by
      simpa [List.length_replicate, ← hrb_split_eq] using
        (Assn.list_append randBufP (List.replicate T 0) (List.replicate (maxCap - T) 0)).symm
    rw [hjoin]
    exact hc_rb0 ▸ hrb_list
  obtain ⟨h_rbT, h_rbRest, c_rbT, c_rbR, hd_rbTR, rfl, hcs_rbTR, hrbT_list, hrbR_list⟩ := hrb_sp
  have hc_rbT0 : c_rbT = 0 := Assn.zeroCredit_list _ _ _ _ hrbT_list
  have hc_rbR0 : c_rbR = 0 := Assn.zeroCredit_list _ _ _ _ hrbR_list
  subst hc_rbT0; subst hc_rbR0
  -- Read `st.mem uncolP = lam` and `isPriv uncolP = false` from `hun_rest`.
  have huncol_mem_np : st.mem uncolP = lam ∧ isPriv uncolP = false := by
    obtain ⟨h_u0, h_urest, _, _, hd_u0, rfl, _, hu_0, _⟩ := hun_rest
    obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hu_0
    have hu0_in : (Heap.single uncolP l.length).In st.mem := by
      have h1 := (Heap.in_union hd).mp hin |>.1
      have h2 := (Heap.in_union hd18_rb).mp h1 |>.1
      have h3 := (Heap.in_union hd_cu).mp h2 |>.2
      exact (Heap.in_union hd_u0).mp h3 |>.1
    have hval := hu0_in uncolP l.length (by simp [Heap.single])
    have hok_u0 : (Heap.single uncolP l.length).AddrOkO isPriv w :=
      (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok).1).2).1
    have hnp := (hok_u0 uncolP l.length (by simp [Heap.single])).2
    exact ⟨by rw [← hl_len]; exact hval, hnp⟩
  have hmem_uncol : st.mem uncolP = lam := huncol_mem_np.1
  have huncol_np : isPriv uncolP = false := huncol_mem_np.2
  -- Define the good coin-tape event `Good` via the exact fixed offsets `st.pos + i * w`.
  let bs := msvaAttemptBitWidths bLam bEll T
  let Bad : (∀ i : Fin (3 + T), Fin (2 ^ bs i)) → Prop := fun v =>
    let u1 := (v ⟨0, by omega⟩).val
    let u2 := (v ⟨1, by omega⟩).val
    let bx := (v ⟨2, by omega⟩).val
    let ls := List.ofFn fun j : Fin T => (v ⟨3 + j.val, by omega⟩).val + ℓ
    msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub (2 ^ bLam - 1) u1 u2 bx ls = false
  let BadEvent : Set (ℕ → Bool) :=
    {ω | Bad fun i => ⟨readWord ω (st.pos + i.val * w) (bs i), readWord_lt ..⟩}
  have hbw_all : ∀ i : Fin (3 + T), bs i ≤ w := fun i => by
    dsimp only [bs, msvaAttemptBitWidths]
    split_ifs
    · exact hblam_w
    · have : 1 < 2 ^ w := by omega
      rcases Nat.eq_zero_or_pos w with rfl | hwpos
      · simp at this
      · omega
    · exact hbell_w
  -- Bound `coins BadEvent ≤ 1 / 2` using `coins_readWords_pred` and `card_msvaAttemptBad_le`.
  have hbad_prob : coins BadEvent ≤ (1 / 2 : ENNReal) := by
    rw [coins_readWords_pred st.pos bs hbw_all Bad]
    have hcnt := card_msvaAttemptBad_le hφ hκ hμ hdeg hκ_le hl_len hI_idx.nodup hl_fin hlam1 hl_sub
    set num := (Finset.univ.filter Bad).card
    set den := ∏ i : Fin (3 + T), 2 ^ bs i
    have hden_pos : 0 < den := Finset.prod_pos fun i _ => Nat.two_pow_pos _
    have hcnt' : 16 * num ≤ 7 * den := hcnt
    have h2num : 2 * num ≤ den := by omega
    rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top den))]
    have h1 : (2 : ENNReal) * (num : ENNReal) ≤ (den : ENNReal) := by exact_mod_cast h2num
    calc (num : ENNReal) = (1 / 2 : ENNReal) * ((2 : ENNReal) * (num : ENNReal)) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
      _ ≤ (1 / 2 : ENNReal) * (den : ENNReal) := by gcongr
  -- Show that every `ω ∉ BadEvent` satisfies `OEndsOk` for `msvaAttemptSuccSpec` within `C_att`.
  suffices hgood : ∀ ω, ω ∉ BadEvent →
      OEndsOk (Oracle.priv isPriv) w p ω (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP)
        (fun o _ ds' => ⌜ds' = ()⌝ * (msvaAttemptSuccSpec w).post
          ⟨n, es, hloop, head, next, Δ, μ, κ, φ, fanCap, pathCap, maxCap⟩ args o.value)
        st () hf c by
    refine le_trans (measure_mono fun ω hnot => ?_) hbad_prob
    by_contra hnbad
    exact hnot (hgood ω hnbad)
  intro ω hω_good
  -- Express `ω ∉ BadEvent` as `msvaAttemptDetSucceeds ... = true` at the drawn words!
  have hsucc_ω :
      let r1 := readWord ω st.pos w
      let r2 := readWord ω (st.pos + w) w
      let xBit := readWord ω (st.pos + 2 * w) w
      let ls := randShiftList ω (st.pos + 3 * w) w bEll ℓ T
      msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub maskU r1 r2 xBit ls = true := by
    dsimp only
    have hnot_false : ¬ Bad fun i => ⟨readWord ω (st.pos + i.val * w) (bs i), readWord_lt ..⟩ := hω_good
    have htrue : msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub maskU
        (readWord ω (st.pos + 0 * w) bLam) (readWord ω (st.pos + 1 * w) bLam)
        (readWord ω (st.pos + 2 * w) 1)
        (List.ofFn fun j : Fin T => readWord ω (st.pos + (3 + j.val) * w) bEll + ℓ) = true := by
      cases hval : msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub maskU
          (readWord ω (st.pos + 0 * w) bLam) (readWord ω (st.pos + 1 * w) bLam)
          (readWord ω (st.pos + 2 * w) 1)
          (List.ofFn fun j : Fin T => readWord ω (st.pos + (3 + j.val) * w) bEll + ℓ) with
      | true => rfl
      | false =>
        exfalso; apply hnot_false
        dsimp only [Bad]
        have h0 : bs ⟨0, by omega⟩ = bLam := by simp [bs, msvaAttemptBitWidths]
        have h1 : bs ⟨1, by omega⟩ = bLam := by simp [bs, msvaAttemptBitWidths]
        have h2 : bs ⟨2, by omega⟩ = 1 := by simp [bs, msvaAttemptBitWidths]
        have hj : ∀ j : Fin T, bs ⟨3 + j.val, by omega⟩ = bEll := fun j => by
          simp [bs, msvaAttemptBitWidths, show ¬ (3 + j.val < 2) by omega,
            show ¬ (3 + j.val = 2) by omega]
        simpa only [h0, h1, h2, hj] using hval
    have hr1_and : readWord ω st.pos w &&& maskU = readWord ω (st.pos + 0 * w) bLam := by
      simp only [Nat.zero_mul, Nat.add_zero, maskU]
      exact readWord_and_mask ω st.pos hblam_w
    have hr2_and : readWord ω (st.pos + w) w &&& maskU = readWord ω (st.pos + 1 * w) bLam := by
      simp only [one_mul, maskU]
      exact readWord_and_mask ω (st.pos + w) hblam_w
    have hxb_and : readWord ω (st.pos + 2 * w) w &&& 1 = readWord ω (st.pos + 2 * w) 1 := by
      have h1w : 1 ≤ w := by
        rcases Nat.eq_zero_or_pos w with rfl | hp
        · simp at hw3
        · omega
      exact readWord_and_mask ω (st.pos + 2 * w) h1w
    have hu1_and : readWord ω (st.pos + 0 * w) bLam &&& maskU = readWord ω (st.pos + 0 * w) bLam := by
      dsimp only [maskU]; rw [nat_and_two_pow_sub_one, Nat.mod_eq_of_lt (readWord_lt ..)]
    have hu2_and : readWord ω (st.pos + 1 * w) bLam &&& maskU = readWord ω (st.pos + 1 * w) bLam := by
      dsimp only [maskU]; rw [nat_and_two_pow_sub_one, Nat.mod_eq_of_lt (readWord_lt ..)]
    have hxb0_and : readWord ω (st.pos + 2 * w) 1 &&& 1 = readWord ω (st.pos + 2 * w) 1 := by
      have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
      rw [h1, nat_and_two_pow_sub_one, pow_one,
        Nat.mod_eq_of_lt (by simpa using readWord_lt ω (st.pos + 2 * w) 1)]
    have hpick_eq : pickSample2 l.length maskU (readWord ω st.pos w) (readWord ω (st.pos + w) w) =
        pickSample2 l.length maskU (readWord ω (st.pos + 0 * w) bLam) (readWord ω (st.pos + 1 * w) bLam) := by
      simp only [pickSample2, hr1_and, hr2_and, hu1_and, hu2_and]
    have hls_eq : randShiftList ω (st.pos + 3 * w) w bEll ℓ T =
        List.ofFn fun j : Fin T => readWord ω (st.pos + (3 + j.val) * w) bEll + ℓ := by
      unfold randShiftList
      congr 1; funext j
      have hpos : st.pos + 3 * w + j.val * w = st.pos + (3 + j.val) * w := by ring
      rw [hpos]
    rw [hls_eq]
    unfold msvaAttemptDetSucceeds at htrue ⊢
    dsimp only at htrue ⊢
    by_cases h1 : pickSample2 l.length maskU (readWord ω st.pos w) (readWord ω (st.pos + w) w) < l.length
    · have h2 : pickSample2 l.length maskU (readWord ω (st.pos + 0 * w) bLam)
          (readWord ω (st.pos + 1 * w) bLam) < l.length := hpick_eq ▸ h1
      rw [dite_eq_left_of_eq_true (eq_true h2)] at htrue
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simpa only [hpick_eq, hxb_and, hxb0_and] using htrue
    · have h2 : ¬ pickSample2 l.length maskU (readWord ω (st.pos + 0 * w) bLam)
          (readWord ω (st.pos + 1 * w) bLam) < l.length := by rw [← hpick_eq]; exact h1
      rw [dite_eq_right_of_eq_false (eq_false h2)] at htrue
      cases htrue
  -- Now trace the 10 statements of `msvaAttemptProg` directly on `ω` under `Oracle.priv isPriv`!
  have hr_eq : ∀ i (hi : i < args.length), st.regs i = args[i]'hi := fun i hi => by
    rw [hregs]; simp [argRegs, hi]
  have hr0 : st.regs 0 = eP := by rw [hr_eq 0 (by simp [hargs])]; simp [hargs]
  have hr1 : st.regs 1 = headP := by rw [hr_eq 1 (by simp [hargs])]; simp [hargs]
  have hr2 : st.regs 2 = nextP := by rw [hr_eq 2 (by simp [hargs])]; simp [hargs]
  have hr3 : st.regs 3 = colP := by rw [hr_eq 3 (by simp [hargs])]; simp [hargs]
  have hr4 : st.regs 4 = uncolP := by rw [hr_eq 4 (by simp [hargs])]; simp [hargs]
  have hr5 : st.regs 5 = usedP := by rw [hr_eq 5 (by simp [hargs])]; simp [hargs]
  have hr6 : st.regs 6 = curP := by rw [hr_eq 6 (by simp [hargs])]; simp [hargs]
  have hr7 : st.regs 7 = inFanP := by rw [hr_eq 7 (by simp [hargs])]; simp [hargs]
  have hr8 : st.regs 8 = visVP := by rw [hr_eq 8 (by simp [hargs])]; simp [hargs]
  have hr9 : st.regs 9 = visEP := by rw [hr_eq 9 (by simp [hargs])]; simp [hargs]
  have hr10 : st.regs 10 = stkMetaP := by rw [hr_eq 10 (by simp [hargs])]; simp [hargs]
  have hr11 : st.regs 11 = stkFanP := by rw [hr_eq 11 (by simp [hargs])]; simp [hargs]
  have hr12 : st.regs 12 = stkPathP := by rw [hr_eq 12 (by simp [hargs])]; simp [hargs]
  have hr13 : st.regs 13 = fanCap := by rw [hr_eq 13 (by simp [hargs])]; simp [hargs]
  have hr14 : st.regs 14 = pathCap := by rw [hr_eq 14 (by simp [hargs])]; simp [hargs]
  have hr15 : st.regs 15 = candFP := by rw [hr_eq 15 (by simp [hargs])]; simp [hargs]
  have hr16 : st.regs 16 = candPP := by rw [hr_eq 16 (by simp [hargs])]; simp [hargs]
  have hr17 : st.regs 17 = state5P := by rw [hr_eq 17 (by simp [hargs])]; simp [hargs]
  have hr18 : st.regs 18 = tmp3P := by rw [hr_eq 18 (by simp [hargs])]; simp [hargs]
  have hr19 : st.regs 19 = out4P := by rw [hr_eq 19 (by simp [hargs])]; simp [hargs]
  have hr20 : st.regs 20 = κ := by rw [hr_eq 20 (by simp [hargs])]; simp [hargs]
  have hr21 : st.regs 21 = Δ := by rw [hr_eq 21 (by simp [hargs])]; simp [hargs]
  have hr22 : st.regs 22 = ℓ := by rw [hr_eq 22 (by simp [hargs])]; simp [hargs, ℓ]
  have hr23 : st.regs 23 = randBufP := by rw [hr_eq 23 (by simp [hargs])]; simp [hargs]
  have hr24 : st.regs 24 = es.length := by rw [hr_eq 24 (by simp [hargs])]; simp [hargs]
  have hr25 : st.regs 25 = maskU := by rw [hr_eq 25 (by simp [hargs])]; simp [hargs, maskU, bLam, lam, G]
  -- Step 1: `lam := mem[uncolP]` (reg 26)
  let st1 : State := { st with regs := Function.update st.regs 26 lam }
  have hrun1 : RunsO (Oracle.priv isPriv) w p ω (.assign 26 (.load (.reg 4))) st () .normal st1 () 3 := by
    refine runsO_assign_iff.mpr ⟨lam, ?_, rfl, rfl, rfl, rfl⟩
    simp [Expr.evalOut, hr4, huncol_np, hmem_uncol]
  have hw1 : WordsOk w st1 := (RunsO.wordsOk hrun1 hw).1
  -- Step 2: `maxIters := iterCutoffP(m, lam)` (reg 27)
  have hT_le : T ≤ maxCap := hcut_le
  obtain ⟨cutBody, hcut_proc, hcut_tri⟩ := hcut
  have hcut_pre : (⌜(startState [es.length, lam] st1.mem st1.pos).regs = argRegs [es.length, lam] ∧ () = ()⌝ *
      (((msvaIterCutoffSpec w).withCost fun a _ => 12 * Nat.size ((2 * a.1) / a.2) + 60).toOSpec Unit).pre
        (es.length, lam) [es.length, lam] ()) Heap.empty (12 * Nat.size ((2 * es.length) / lam) + 60) := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    dsimp only [Spec.toOSpec, Spec.withCost, msvaIterCutoffSpec]
    rw [mul_comm]
    refine Assn.credits_mul_apply.mpr ?_
    simp only [Assn.pure_apply]
    exact ⟨⟨trivial, hlam1, hm2_lt, by omega, by omega⟩, trivial, by omega⟩
  have hcut_ok := hcut_tri (es.length, lam) [es.length, lam] ()
    (startState [es.length, lam] st1.mem st1.pos) () ω Heap.empty
    ((hMain.union (h_rbT.union h_rbRest)).union hf)
    (12 * Nat.size ((2 * es.length) / lam) + 60)
    hcut_pre
    (Heap.disjoint_empty_left _)
    (by
      have heu : Heap.empty.union ((hMain.union (h_rbT.union h_rbRest)).union hf) =
          (hMain.union (h_rbT.union h_rbRest)).union hf := by
        funext a; simp [Heap.union, Heap.empty]
      rw [heu]; exact hin)
    (Heap.addrOkO_empty isPriv w)
    (wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hr24 ▸ hw.1 24
      · exact hmem_uncol ▸ hw.2 uncolP) hw1.2)
  obtain ⟨o_cut, st_cut, ⟨⟩, k_cut, h_cut, c_cut, hrun_cut_body, hq_cut, hd_cut, hin_cut, _, hk_cut⟩ := hcut_ok
  obtain ⟨h_cut1, h_cut2, c_cut1, c_cut2, _, _, hcs_cut, hq_cut1, hc_cut2⟩ := hq_cut
  obtain ⟨_, hq_cut1'⟩ := Assn.pure_mul_apply.mp hq_cut1
  obtain ⟨⟨_, ho_cut_eq⟩, _, hcut_c1⟩ := Assn.pure_apply.mp hq_cut1'
  have hcut_pos_eq : st_cut.pos = st.pos := by
    obtain ⟨cb', hcp', hkp⟩ := hcut_pos
    rw [hcut_proc] at hcp'; cases hcp'
    exact hkp ω (startState [es.length, lam] st1.mem st1.pos) o_cut st_cut k_cut
      (runsO_priv_to_runs hrun_cut_body)
  have hcut_mem : ((hMain.union (h_rbT.union h_rbRest)).union hf).In st_cut.mem :=
    (Heap.in_union hd_cut).mp hin_cut |>.2
  let st2 : State := { st_cut with regs := Function.update st1.regs 27 T }
  have hrun2 : RunsO (Oracle.priv isPriv) w p ω (.call 27 iterCutoffP [.reg 24, .reg 26])
      st1 () .normal st2 () (2 + k_cut + 1) := by
    refine (runsO_call_proc_iff rfl).mpr ⟨[es.length, lam], cutBody, o_cut, st_cut, k_cut, ?_,
      hcut_proc, hrun_cut_body, rfl, ?_, rfl⟩
    · simp [WordRAM.evalArgsOut, Expr.evalOut, st1, hr24]
    · simp [st2, ho_cut_eq, T]
  have hw2 : WordsOk w st2 := (RunsO.wordsOk hrun2 hw1).1
  -- Step 3: `maskEll := ell - 1` (reg 28)
  have hmaskEll_w : ℓ - 1 < 2 ^ w := by omega
  let st3 : State := { st2 with regs := Function.update st2.regs 28 (ℓ - 1) }
  have hrun3 : RunsO (Oracle.priv isPriv) w p ω (.assign 28 (.bin .sub (.reg 22) (.const 1)))
      st2 () .normal st3 () 4 := by
    refine runsO_assign_iff.mpr ⟨ℓ - 1, ?_, rfl, rfl, rfl, rfl⟩
    simp [Expr.evalOut, BinOp.eval, st2, st1, hr22, hmaskEll_w, show 1 < 2 ^ w by omega]
  have hw3s : WordsOk w st3 := (RunsO.wordsOk hrun3 hw2).1
  -- Steps 4, 5, 6: `r1 := rand()` (29), `r2 := rand()` (30), `xBit := rand()` (31)
  let r1 := readWord ω st.pos w
  let r2 := readWord ω (st.pos + w) w
  let xBit := readWord ω (st.pos + 2 * w) w
  let st4 : State := { mem := st3.mem, regs := Function.update st3.regs 29 r1, pos := st.pos + w }
  have hrun4 : RunsO (Oracle.priv isPriv) w p ω (.rand 29) st3 () .normal st4 () 1 :=
    runsO_rand_iff.mpr ⟨rfl, by simp [st4, st3, st2, hcut_pos_eq, r1], rfl, rfl⟩
  let st5 : State := { mem := st4.mem, regs := Function.update st4.regs 30 r2, pos := st.pos + 2 * w }
  have hrun5 : RunsO (Oracle.priv isPriv) w p ω (.rand 30) st4 () .normal st5 () 1 :=
    runsO_rand_iff.mpr ⟨rfl, by simp [st5, st4, r2, show st.pos + w + w = st.pos + 2 * w by ring], rfl, rfl⟩
  let st6 : State := { mem := st5.mem, regs := Function.update st5.regs 31 xBit, pos := st.pos + 3 * w }
  have hrun6 : RunsO (Oracle.priv isPriv) w p ω (.rand 31) st5 () .normal st6 () 1 :=
    runsO_rand_iff.mpr ⟨rfl, by simp [st6, st5, xBit, show st.pos + 2 * w + w = st.pos + 3 * w by ring], rfl, rfl⟩
  have hw6 : WordsOk w st6 :=
    (RunsO.wordsOk hrun6 (RunsO.wordsOk hrun5 (RunsO.wordsOk hrun4 hw3s).1).1).1
  -- Step 7: `z := fillRandP(randBufP, maxIters, maskEll, ell)` (reg 32)
  have hd_rbT_rest : h_rbT.Disjoint (hMain.union (h_rbRest.union hf)) := by
    have hd_m := (Heap.disjoint_union_left.mp hd).1
    have hd_r := (Heap.disjoint_union_left.mp hd).2
    have hd_m_rbT := (Heap.disjoint_union_right.mp hd18_rb).1.symm
    have hd_rbT_f := (Heap.disjoint_union_left.mp hd_r).1
    exact Heap.disjoint_union_right.mpr ⟨hd_m_rbT, Heap.disjoint_union_right.mpr ⟨hd_rbTR, hd_rbT_f⟩⟩
  have hin_rbT_rest : (h_rbT.union (hMain.union (h_rbRest.union hf))).In st6.mem := by
    have heq_u : h_rbT.union (hMain.union (h_rbRest.union hf)) =
        (hMain.union (h_rbT.union h_rbRest)).union hf := by
      have hd_m_t : hMain.Disjoint h_rbT := (Heap.disjoint_union_right.mp hd18_rb).1
      funext a
      simp only [Heap.union]
      rcases hd_m_t a with h | h
      · cases h_rbT a <;> simp [h]
      · cases hMain a <;> simp [h]
    rw [heq_u]
    exact hcut_mem
  have hok_rbT : h_rbT.AddrOkO isPriv w :=
    (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok).2).1
  let stFill0 : State := startState [randBufP, T, 2 ^ bEll - 1, ℓ] st6.mem st6.pos
  have hwFill0 : WordsOk w stFill0 := wordsOk_startState (fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hr23 ▸ hw.1 23
    · omega
    · rw [← hℓ_eq]; exact hmaskEll_w
    · omega) hw6.2
  obtain ⟨st7_body, h_rbT', k_fill, hrun_fill_body, _, hpre_rbT', hd_rbT', hin_rbT', hok_rbT',
    _, hk_fill⟩ :=
    runsO_fillRandShiftProg isPriv (p := p) (ω := ω) (st := stFill0) hbell_w (by rw [← hℓ_eq]; omega)
      (by omega) rfl hrbT_list hd_rbT_rest hin_rbT_rest hok_rbT hwFill0
  let ls := randShiftList ω (st.pos + 3 * w) w bEll ℓ T
  let st7 : State := { st7_body with regs := Function.update st6.regs 32 0 }
  have hrun7 : RunsO (Oracle.priv isPriv) w p ω
      (.call 32 fillRandP [.reg 23, .reg 27, .reg 28, .reg 22]) st6 () .normal st7 ()
      (4 + k_fill + 1) := by
    refine (runsO_call_proc_iff rfl).mpr ⟨[randBufP, T, 2 ^ bEll - 1, ℓ], fillRandShiftProg,
      .returned 0, st7_body, k_fill, ?_, hfill, hrun_fill_body, rfl, rfl, rfl⟩
    simp [WordRAM.evalArgsOut, Expr.evalOut, st6, st5, st4, st3, st2, st1, hr23, hr22, hℓ_eq]
  have hw7 : WordsOk w st7 := (RunsO.wordsOk hrun7 hw6).1
  -- Step 8: `res := attemptDetP(...)` (reg 33)
  let detArg : MSVAAttemptDetArg :=
    ⟨n, es, hloop, head, next, Δ, μ, κ, φ, l, hI_idx.nodup, hl_fin, ℓ, fanCap, pathCap,
      maxCap, ls, maskU, r1, r2, xBit⟩
  let detArgs : List ℕ :=
    [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
     stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
     candFP, candPP, state5P, tmp3P, out4P, κ, Δ, ℓ,
     randBufP, T, lam, maskU, r1, r2, xBit]
  obtain ⟨detBody, hdet_proc, hdet_tri⟩ := hdet
  have hMain_det_pre : (msvaAttemptDetSpec w).pre detArg detArgs (hMain.union h_rbT') 0 := by
    dsimp only [msvaAttemptDetSpec]
    simp only [Assn.iSup_apply]
    refine ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, ?_⟩
    have hd_m_rbT' : hMain.Disjoint h_rbT' := (Heap.disjoint_union_right.mp hd_rbT').1.symm
    refine ⟨hMain, h_rbT', 0, 0, hd_m_rbT', rfl, rfl, ?_, hpre_rbT'⟩
    rw [← msvaAttemptCore_mul_uncol_eq]
    refine Assn.pure_mul_apply.mpr ⟨?_, ⟨hCore, hUncol, 0, 0, hd_cu, rfl, rfl,
      hc_core0 ▸ hcore_assn, ?_⟩⟩
    · have hls_len : ls.length = T := length_randShiftList ..
      refine ⟨by simp [detArgs, detArg, hls_len, hl_len], hinc, hφ, hdeg, hκ, hμ, hℓ3,
        ?_, by dsimp only [detArg]; rw [hls_len]; exact hT_le, hfc1, hΔcap, h2ℓcap,
        ?_, ?_, hm2_lt, hκ_lt, hfc_lt, hpc_lt, hmax_lt, hw3⟩
      · intro v hv
        have := randShiftList_mem ω (st.pos + 3 * w) w bEll ℓ T v hv
        dsimp only [detArg] at *; rw [← hℓ_eq] at this; omega
      · rw [show r1 &&& maskU = readWord ω st.pos bLam from readWord_and_mask ω st.pos hblam_w]
        exact lt_of_lt_of_le (readWord_lt ..) (Nat.pow_le_pow_right (by omega) hblam_w)
      · rw [show r2 &&& maskU = readWord ω (st.pos + w) bLam from readWord_and_mask ω (st.pos + w) hblam_w]
        exact lt_of_lt_of_le (readWord_lt ..) (Nat.pow_le_pow_right (by omega) hblam_w)
    · rw [idxSetList_eq, Assn.iSup_apply]; refine ⟨elems, ?_⟩
      rw [Assn.iSup_apply]; refine ⟨posArr, ?_⟩
      rw [mul_assoc, mul_assoc, mul_assoc]
      exact Assn.pure_mul_apply.mpr ⟨hI_idx, hc_un0 ▸ hun_rest⟩
  have hd_det_frame : (hMain.union h_rbT').Disjoint (h_rbRest.union hf) := by
    have hd_m_f := (Heap.disjoint_union_left.mp hd).1
    have hd_m_r := (Heap.disjoint_union_right.mp hd18_rb).2
    exact Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_union_right.mpr ⟨hd_m_r, hd_m_f⟩, (Heap.disjoint_union_right.mp hd_rbT').2⟩
  have hin_det : ((hMain.union h_rbT').union (h_rbRest.union hf)).In st7.mem := by
    have hd_m_t' : hMain.Disjoint h_rbT' := (Heap.disjoint_union_right.mp hd_rbT').1.symm
    have heq_u : (hMain.union h_rbT').union (h_rbRest.union hf) =
        h_rbT'.union (hMain.union (h_rbRest.union hf)) := by
      rw [Heap.union_comm hd_m_t', Heap.union_assoc]
    rw [heq_u]
    exact hin_rbT'
  have hok_det : (hMain.union h_rbT').AddrOkO isPriv w :=
    Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok).1, hok_rbT'⟩
  have hwDet0 : WordsOk w (startState detArgs st7.mem st7.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [detArgs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact hr0 ▸ hw.1 0
      · exact hr1 ▸ hw.1 1
      · exact hr2 ▸ hw.1 2
      · exact hr3 ▸ hw.1 3
      · exact hr4 ▸ hw.1 4
      · exact hr5 ▸ hw.1 5
      · exact hr6 ▸ hw.1 6
      · exact hr7 ▸ hw.1 7
      · exact hr8 ▸ hw.1 8
      · exact hr9 ▸ hw.1 9
      · exact hr10 ▸ hw.1 10
      · exact hr11 ▸ hw.1 11
      · exact hr12 ▸ hw.1 12
      · exact hr13 ▸ hw.1 13
      · exact hr14 ▸ hw.1 14
      · exact hr15 ▸ hw.1 15
      · exact hr16 ▸ hw.1 16
      · exact hr17 ▸ hw.1 17
      · exact hr18 ▸ hw.1 18
      · exact hr19 ▸ hw.1 19
      · exact hr20 ▸ hw.1 20
      · exact hr21 ▸ hw.1 21
      · exact hr22 ▸ hw.1 22
      · exact hr23 ▸ hw.1 23
      · omega
      · exact hmem_uncol ▸ hw.2 uncolP
      · exact hr25 ▸ hw.1 25
      · exact readWord_lt ..
      · exact readWord_lt ..
      · exact readWord_lt ..) hw7.2
  have hdet_pre : (⌜(startState detArgs st7.mem st7.pos).regs = argRegs detArgs ∧ () = ()⌝ *
      (((msvaAttemptDetSpec w).withCost fun a _ =>
        msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length).toOSpec Unit).pre detArg detArgs ())
      (hMain.union h_rbT') (msvaAttemptDetCost Δ κ ℓ fanCap pathCap ls.length) := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    dsimp only [Spec.toOSpec, Spec.withCost]
    rw [mul_comm]
    exact Assn.credits_mul_apply.mpr (by simpa [detArg] using hMain_det_pre)
  have hdet_ok := hdet_tri detArg detArgs () (startState detArgs st7.mem st7.pos) () ω
    (hMain.union h_rbT') (h_rbRest.union hf)
    (msvaAttemptDetCost Δ κ ℓ fanCap pathCap ls.length)
    hdet_pre hd_det_frame hin_det hok_det hwDet0
  obtain ⟨o_det, st8_body, ⟨⟩, k_det, h8, c8, hrun_det_body, hq_det, hd8, hin8, hok8, hk_det⟩ := hdet_ok
  obtain ⟨h8_post, h8_gc, c8_post, c8_gc, hd8_pg, rfl, hcs8, hq8_post, hc8_gc⟩ := hq_det
  obtain ⟨_, hq8_post⟩ := Assn.pure_mul_apply.mp hq8_post
  dsimp only [Spec.withCost, msvaAttemptDetSpec] at hq8_post
  simp only [Assn.iSup_apply] at hq8_post
  obtain ⟨eP', headP', nextP', colP', uncolP', usedP', curP', inFanP', visVP', visEP',
    stkMetaP', stkFanP', stkPathP', candFP', candPP', state5P', tmp3P', out4P', randBufP',
    φ', hq8_body⟩ := hq8_post
  obtain ⟨h8_main, h8_rbT, c8_m, c8_r, hd8_mr, rfl, hcs8_mr, hq8_main, h8_rbT_list⟩ := hq8_body
  have hc8_r0 : c8_r = 0 := Assn.zeroCredit_list _ _ _ _ h8_rbT_list
  rw [← msvaAttemptCore_mul_uncol_eq] at hq8_main
  obtain ⟨⟨hdet_args_eq, ho_det_val, hdet_succ, hdet_fail⟩, hq8_core_un⟩ :=
    Assn.pure_mul_apply.mp hq8_main
  have hc8_m0 : c8_m = 0 :=
    (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _)) _ _ hq8_core_un
  have hrbP_eq : randBufP' = randBufP := by
    simp only [detArgs, List.cons.injEq] at hdet_args_eq
    exact hdet_args_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have ho_det_1 : o_det.value = 1 := by
    dsimp only [detArg] at ho_det_val
    rw [ho_det_val, hsucc_ω]; rfl
  let st8 : State := { st8_body with regs := Function.update st7.regs 33 1 }
  have hrun8 : RunsO (Oracle.priv isPriv) w p ω
      (.call 33 attemptDetP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7,
        .reg 8, .reg 9, .reg 10, .reg 11, .reg 12, .reg 13, .reg 14, .reg 15, .reg 16, .reg 17,
        .reg 18, .reg 19, .reg 20, .reg 21, .reg 22, .reg 23, .reg 27, .reg 26, .reg 25,
        .reg 29, .reg 30, .reg 31])
      st7 () .normal st8 () (30 + k_det + 1) := by
    refine (runsO_call_proc_iff rfl).mpr ⟨detArgs, detBody, o_det, st8_body, k_det, ?_,
      hdet_proc, hrun_det_body, rfl, ?_, rfl⟩
    · simp [detArgs, WordRAM.evalArgsOut, Expr.evalOut, st7, st6, st5, st4, st3, st2, st1,
        hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14,
        hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr25]
    · simp [st8, ho_det_1]
  have hw8 : WordsOk w st8 := (RunsO.wordsOk hrun8 hw7).1
  -- Step 9: `z := zeroP(randBufP, 0, maxIters)` (reg 32)
  obtain ⟨zBody, hz_proc, hz_tri⟩ := hzero
  have hd8_r_frame : h8_rbT.Disjoint ((h8_main.union h8_gc).union (h_rbRest.union hf)) := by
    have hd_p := (Heap.disjoint_union_left.mp hd8).1
    have hd_g := (Heap.disjoint_union_left.mp hd8).2
    have hd_r_rf := (Heap.disjoint_union_left.mp hd_p).2
    have hd_r_g := (Heap.disjoint_union_left.mp hd8_pg).2
    exact Heap.disjoint_union_right.mpr ⟨Heap.disjoint_union_right.mpr ⟨hd8_mr.symm, hd_r_g⟩, hd_r_rf⟩
  have hin8_r : (h8_rbT.union ((h8_main.union h8_gc).union (h_rbRest.union hf))).In st8.mem := by
    have heq_u : h8_rbT.union ((h8_main.union h8_gc).union (h_rbRest.union hf)) =
        ((h8_main.union h8_rbT).union h8_gc).union (h_rbRest.union hf) := by
      have hd_r_g := (Heap.disjoint_union_left.mp hd8_pg).2
      funext a
      simp only [Heap.union]
      rcases hd8_mr a with h1 | h1
      · rcases hd_r_g a with h2 | h2
        · cases h8_gc a <;> simp [h1, h2]
        · cases h8_rbT a <;> simp [h1, h2]
      · cases h8_main a <;> cases h8_gc a <;> simp [h1]
    rw [heq_u]
    exact hin8
  have hok8_r : h8_rbT.AddrOkO isPriv w :=
    (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok8).1).2
  have hwZ0 : WordsOk w (startState [randBufP, 0, T] st8.mem st8.pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hr23 ▸ hw.1 23
      · omega
      · omega) hw8.2
  have hz_pre : (⌜(startState [randBufP, 0, T] st8.mem st8.pos).regs = argRegs [randBufP, 0, T] ∧ () = ()⌝ *
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit).pre
        (ls, 0, T) [randBufP, 0, T] ()) h8_rbT (35 * (T - 0) + 40) := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    dsimp only [Spec.toOSpec, Spec.withCost, zeroSliceSpec]
    rw [mul_comm]
    refine Assn.credits_mul_apply.mpr ?_
    simp only [Assn.iSup_apply]
    refine ⟨randBufP, Assn.pure_mul_apply.mpr ⟨⟨rfl, Nat.zero_le _, by simp [ls, length_randShiftList],
      by omega⟩, ?_⟩⟩
    have hc0 : (35 * ((T : ℤ) - 0) + 40 - ((35 * (T - 0) + 40 : ℕ) : ℤ)) = 0 := by omega
    rw [hc0, ← hrbP_eq]
    exact hc8_r0 ▸ h8_rbT_list
  have hz_ok := hz_tri (ls, 0, T) [randBufP, 0, T] () (startState [randBufP, 0, T] st8.mem st8.pos) () ω
    h8_rbT ((h8_main.union h8_gc).union (h_rbRest.union hf)) (35 * (T - 0) + 40)
    hz_pre hd8_r_frame hin8_r hok8_r hwZ0
  obtain ⟨o_z, st9_body, ⟨⟩, k_z, h9_rbT, c9_z, hrun_z_body, hq_z, hd9_z, hin9_z, hok9_z, hk_z⟩ := hz_ok
  obtain ⟨h9_zp, h9_zg, c9_zp, c9_zg, hd9_zpg, rfl, hcs9_z, hq9_zp, hc9_zg⟩ := hq_z
  obtain ⟨_, hq9_zp⟩ := Assn.pure_mul_apply.mp hq9_zp
  dsimp only [Spec.withCost, zeroSliceSpec] at hq9_zp
  simp only [Assn.iSup_apply] at hq9_zp
  obtain ⟨randBufP'', hq9_zbody⟩ := hq9_zp
  obtain ⟨⟨hzargs_eq, _⟩, h9_rbT_zero⟩ := Assn.pure_mul_apply.mp hq9_zbody
  have hrbP''_eq : randBufP'' = randBufP := by
    simp only [List.cons.injEq] at hzargs_eq; exact hzargs_eq.1.symm
  rw [hrbP''_eq] at h9_rbT_zero
  have hzero_list_eq : zeroSliceList ls 0 T = List.replicate T 0 := by
    refine List.ext_getElem (by rw [length_zeroSliceList, length_randShiftList, List.length_replicate])
      fun j hj₁ hj₂ => ?_
    have hjT : j < T := by simpa using hj₂
    simp [zeroSliceList, hjT]
  rw [hzero_list_eq] at h9_rbT_zero
  have hc9_zp0 : c9_zp = 0 := Assn.zeroCredit_list _ _ _ _ h9_rbT_zero
  let st9 : State := { st9_body with regs := Function.update st8.regs 32 o_z.value }
  have hrun9 : RunsO (Oracle.priv isPriv) w p ω (.call 32 zeroP [.reg 23, .const 0, .reg 27])
      st8 () .normal st9 () (3 + k_z + 1) := by
    refine (runsO_call_proc_iff rfl).mpr ⟨[randBufP, 0, T], zBody, o_z, st9_body, k_z, ?_,
      hz_proc, hrun_z_body, rfl, rfl, rfl⟩
    simp [WordRAM.evalArgsOut, Expr.evalOut, st8, st7, st6, st5, st4, st3, st2, st1, hr23,
      show 0 < 2 ^ w by omega]
  -- Step 10: `return res` (reg 33 = 1)
  have hrun10 : RunsO (Oracle.priv isPriv) w p ω (.ret (.reg 33)) st9 () (.returned 1) st9 () 2 := by
    refine runsO_ret_iff.mpr ⟨1, ?_, rfl, rfl, rfl, rfl⟩
    simp [Expr.evalOut, st9, st8]
  -- Chain all 10 `RunsO` into one `RunsO` of `msvaAttemptProg`.
  have h9_10 := runsO_seq_iff.mpr (Or.inr ⟨st9, (), _, _, hrun9, hrun10, rfl⟩)
  have h8_10 := runsO_seq_iff.mpr (Or.inr ⟨st8, (), _, _, hrun8, h9_10, rfl⟩)
  have h7_10 := runsO_seq_iff.mpr (Or.inr ⟨st7, (), _, _, hrun7, h8_10, rfl⟩)
  have h6_10 := runsO_seq_iff.mpr (Or.inr ⟨st6, (), _, _, hrun6, h7_10, rfl⟩)
  have h5_10 := runsO_seq_iff.mpr (Or.inr ⟨st5, (), _, _, hrun5, h6_10, rfl⟩)
  have h4_10 := runsO_seq_iff.mpr (Or.inr ⟨st4, (), _, _, hrun4, h5_10, rfl⟩)
  have h3_10 := runsO_seq_iff.mpr (Or.inr ⟨st3, (), _, _, hrun3, h4_10, rfl⟩)
  have h2_10 := runsO_seq_iff.mpr (Or.inr ⟨st2, (), _, _, hrun2, h3_10, rfl⟩)
  have hrun_full : RunsO (Oracle.priv isPriv) w p ω
      (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP)
      st () (.returned 1) st9 () _ :=
    runsO_seq_iff.mpr (Or.inr ⟨st1, (), _, _, hrun1, h2_10, rfl⟩)
  -- Reassemble final heap `(h8_main.union (h9_zp.union h_rbRest)).union (h8_gc.union h9_zg)`!
  have hd9_zp_all := (Heap.disjoint_union_left.mp hd9_z).1
  have hd9_zg_all := (Heap.disjoint_union_left.mp hd9_z).2
  have hd9_zp_m := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zp_all).1).1
  have hd9_zp_g8 := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zp_all).1).2
  have hd9_zp_r := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zp_all).2).1
  have hd9_zp_f := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zp_all).2).2
  have hd9_zg_m := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zg_all).1).1
  have hd9_zg_g8 := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zg_all).1).2
  have hd9_zg_r := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zg_all).2).1
  have hd9_zg_f := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hd9_zg_all).2).2
  have hd_m_g8 := (Heap.disjoint_union_left.mp hd8_pg).1
  have hd_m_r := (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd8).1).1).1
  have hd_m_f := (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd8).1).1).2
  have hd_g8_r := (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd8).2).1
  have hd_g8_f := (Heap.disjoint_union_right.mp (Heap.disjoint_union_left.mp hd8).2).2
  have hd_r_f := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd).2).2
  let h_rb_fin : Heap := h9_zp.union h_rbRest
  let h_post_fin : Heap := h8_main.union h_rb_fin
  let h_gc_fin : Heap := h8_gc.union h9_zg
  let h_fin : Heap := h_post_fin.union h_gc_fin
  have hrb_fin_list : Assn.list randBufP (List.replicate maxCap 0) h_rb_fin 0 := by
    rw [hrb_split_eq, Assn.list_append, List.length_replicate]
    exact ⟨h9_zp, h_rbRest, 0, 0, hd9_zp_r, rfl, rfl, hc9_zp0 ▸ h9_rbT_zero, hrbR_list⟩
  have hdet_ptrs_eq : eP' = eP ∧ headP' = headP ∧ nextP' = nextP ∧ colP' = colP ∧
      uncolP' = uncolP ∧ usedP' = usedP ∧ curP' = curP ∧ inFanP' = inFanP ∧
      visVP' = visVP ∧ visEP' = visEP ∧ stkMetaP' = stkMetaP ∧ stkFanP' = stkFanP ∧
      stkPathP' = stkPathP ∧ candFP' = candFP ∧ candPP' = candPP ∧ state5P' = state5P ∧
      tmp3P' = tmp3P ∧ out4P' = out4P := by
    simp only [detArgs, List.cons.injEq] at hdet_args_eq
    rcases hdet_args_eq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8', h9', h10, h11, h12, _, _,
      h15, h16, h17, h18', h19, _⟩
    exact ⟨h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8'.symm,
      h9'.symm, h10.symm, h11.symm, h12.symm, h15.symm, h16.symm, h17.symm, h18'.symm, h19.symm⟩
  -- Build final postcondition `(⌜() = ()⌝ * (msvaAttemptSuccSpec w).post ... 1) * Assn.gc` on `h_fin`.
  have hpost_fin : ((⌜(() : Unit) = ()⌝ * (msvaAttemptSuccSpec w).post
      ⟨n, es, hloop, head, next, Δ, μ, κ, φ, fanCap, pathCap, maxCap⟩ args 1) * Assn.gc)
      h_fin (c8_m + (c8_gc + c9_zg)) := by
    refine ⟨h_post_fin, h_gc_fin, c8_m, c8_gc + c9_zg, ?_, rfl, rfl, ?_, ?_⟩
    · exact Heap.disjoint_union_left.mpr
        ⟨Heap.disjoint_union_right.mpr ⟨hd_m_g8, hd9_zg_m.symm⟩,
         Heap.disjoint_union_left.mpr
           ⟨Heap.disjoint_union_right.mpr ⟨hd9_zp_g8, hd9_zpg⟩,
            Heap.disjoint_union_right.mpr ⟨hd_g8_r.symm, hd9_zg_r.symm⟩⟩⟩
    · refine Assn.pure_mul_apply.mpr ⟨rfl, Assn.pure_mul_apply.mpr ⟨rfl, ?_⟩⟩
      dsimp only [msvaAttemptSpec]
      simp only [Assn.iSup_apply]
      refine ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
        stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, φ', ?_⟩
      refine ⟨h8_main, h_rb_fin, c8_m, 0,
        Heap.disjoint_union_right.mpr ⟨hd9_zp_m.symm, hd_m_r⟩, rfl, by omega, ?_, hrb_fin_list⟩
      rcases hdet_ptrs_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩
      exact Assn.pure_mul_apply.mpr ⟨⟨hargs, by simp, fun _ => hdet_succ ho_det_1,
        fun h => by omega⟩, hq8_core_un⟩
    · show (0 : ℤ) ≤ c8_gc + c9_zg
      have : (0 : ℤ) ≤ c8_gc := hc8_gc
      have : (0 : ℤ) ≤ c9_zg := hc9_zg
      omega
  have hd_fin_f : h_fin.Disjoint hf :=
    Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_union_left.mpr ⟨hd_m_f, Heap.disjoint_union_left.mpr ⟨hd9_zp_f, hd_r_f⟩⟩,
       Heap.disjoint_union_left.mpr ⟨hd_g8_f, hd9_zg_f⟩⟩
  have hin_fin : (h_fin.union hf).In st9.mem := by
    have hmem9 : st9.mem = st9_body.mem := rfl
    rw [hmem9]
    intro a va hva
    apply hin9_z a va
    simp only [h_fin, h_post_fin, h_rb_fin, h_gc_fin, Heap.union] at hva ⊢
    cases h1 : h9_zp a with
    | some v =>
      have h_m : h8_main a = none := (hd9_zp_m a).resolve_left (by simp [h1])
      simp [h_m, h1] at hva ⊢; exact hva
    | none =>
      cases h2 : h9_zg a with
      | some v =>
        have h_m : h8_main a = none := (hd9_zg_m a).resolve_left (by simp [h2])
        have h_r : h_rbRest a = none := (hd9_zg_r a).resolve_left (by simp [h2])
        have h_g : h8_gc a = none := (hd9_zg_g8 a).resolve_left (by simp [h2])
        simp [h_m, h1, h_r, h_g, h2] at hva ⊢; exact hva
      | none =>
        cases h3 : h8_main a with
        | some v => simp [h3] at hva ⊢; exact hva
        | none =>
          cases h4 : h8_gc a with
          | some v =>
            have h_r : h_rbRest a = none := (hd_g8_r a).resolve_left (by simp [h4])
            simp [h3, h1, h_r, h4] at hva ⊢; exact hva
          | none =>
            simp [h3, h1, h2, h4] at hva ⊢; exact hva
  have hok_fin : h_fin.AddrOkO isPriv w :=
    Heap.addrOkO_union.mpr
      ⟨Heap.addrOkO_union.mpr
        ⟨(Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok8).1).1,
         Heap.addrOkO_union.mpr
           ⟨(Heap.addrOkO_union.mp hok9_z).1, (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok).2).2⟩⟩,
       Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok8).2, (Heap.addrOkO_union.mp hok9_z).2⟩⟩
  have hcost_fin : ((3 + (2 + k_cut + 1 + (4 + (1 + (1 + (1 + (4 + k_fill + 1 +
      (30 + k_det + 1 + (3 + k_z + 1 + 2 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 : ℕ) : ℤ) +
      (c8_m + (c8_gc + c9_zg)) ≤ c := by
    have hk_det' : (k_det : ℤ) + c8_gc ≤ (msvaAttemptDetCost Δ κ ℓ fanCap pathCap T : ℤ) := by
      have hlen_ls : ls.length = T := length_randShiftList ..
      rw [hlen_ls] at hk_det
      omega
    have hk_z' : (k_z : ℤ) + c9_zg ≤ (35 * T + 40 : ℤ) := by omega
    have hk_cut' : (k_cut : ℤ) ≤ (12 * Nat.size ((2 * es.length) / lam) + 60 : ℤ) := by
      have : (0 : ℤ) ≤ c_cut2 := hc_cut2
      omega
    have hC_def : C_att = msvaAttemptDetCost Δ κ ℓ fanCap pathCap T + 80 * T +
        12 * Nat.size ((2 * es.length) / lam) + 340 := rfl
    omega
  exact ⟨.returned 1, st9, (), _, h_fin, c8_m + (c8_gc + c9_zg), hrun_full, hpost_fin,
    hd_fin_f, hin_fin, hok_fin, hcost_fin⟩

/-- **Proposition C.5 ([Dhawan24, Theorem 1.6, part 1]) on WordRAM programs (private-region
parametric `MeetsPPriv` form, with Markov cutoff)**:
one randomized MSVA attempt on a loopless multigraph `(G, φ)` with `|U| = λ ≥ 1` succeeds
(`r = 1`, coloring one uncolored edge and deleting it from `uncolP`, with all scratch returned
zeroed) within `msvaAttemptCost` steps with probability at least `1 / 2` (failure probability
`≤ 7 / 16 ≤ 1 / 2`).
In `small-delta.tex:64-66`, the paper truncates at twice expected time (Markov failure `≤ 1/2`),
whereas our machine cuts at four times expected iterations (Markov failure `≤ 1/4`) so the
uncolored-edge sampling failure fits in the remaining `1/4` (not a paper error: the paper samples
exactly, whereas the machine uses 2-round power-of-2 rejection sampling). -/
theorem msvaAttemptProg_proposition_C_5_priv {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : MeetsPriv w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hcut_pos : WordRAM.Wide.KeepsPos w p iterCutoffP)
    (hfill : p.procs[fillRandP]? = some fillRandShiftProg)
    (hdet : MeetsPriv w p attemptDetP ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPPriv w p f ((msvaAttemptSuccSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  fun isPriv => msvaAttemptProg_proposition_C_5_omeetsP isPriv hp (hcut isPriv) hcut_pos hfill
    (hdet isPriv) (hzero isPriv)

/-- **Proposition C.5 ([Dhawan24, Theorem 1.6, part 1]) on WordRAM programs (with Markov cutoff)**:
one randomized MSVA attempt on a loopless multigraph `(G, φ)` with `|U| = λ ≥ 1` succeeds
(`r = 1`, coloring one uncolored edge and deleting it from `uncolP`, with all scratch returned
zeroed) within `msvaAttemptCost` steps with probability at least `1 / 2` (failure probability
`≤ 7 / 16 ≤ 1 / 2`).
In `small-delta.tex:64-66`, the paper truncates at twice expected time (Markov failure `≤ 1/2`),
whereas our machine cuts at four times expected iterations (Markov failure `≤ 1/4`) so the
uncolored-edge sampling failure fits in the remaining `1/4` (not a paper error: the paper samples
exactly, whereas the machine uses 2-round power-of-2 rejection sampling). -/
theorem msvaAttemptProg_proposition_C_5 {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : Meets w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hcut_pos : WordRAM.Wide.KeepsPos w p iterCutoffP)
    (hfill : p.procs[fillRandP]? = some fillRandShiftProg)
    (hdet : Meets w p attemptDetP ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsP w p f ((msvaAttemptSuccSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  meetsP_iff_omeetsP_none.mpr <|
    msvaAttemptProg_proposition_C_5_omeetsP (fun _ => false) hp (meets_iff_omeets_none.mp hcut)
      hcut_pos hfill (meets_iff_omeets_none.mp hdet) (meets_iff_omeets_none.mp hzero)

/-- **Proposition C.3 ([BernshteynD23]) on WordRAM programs (private-region parametric `MeetsPPriv`
form, simple-graph specialization of Proposition C.5 with `μ = 1` and `κ = Δ + 1`)**. -/
theorem msvaAttemptProg_proposition_C_3_priv {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : MeetsPriv w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hcut_pos : WordRAM.Wide.KeepsPos w p iterCutoffP)
    (hfill : p.procs[fillRandP]? = some fillRandShiftProg)
    (hdet : MeetsPriv w p attemptDetP ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsPPriv w p f ((msvaAttemptSuccSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaAttemptProg_proposition_C_5_priv hp hcut hcut_pos hfill hdet hzero

/-- **Proposition C.3 ([BernshteynD23]) on WordRAM programs (simple-graph specialization of
Proposition C.5 with `μ = 1` and `κ = Δ + 1`)**: one randomized MSVA attempt on a simple graph
`(G, φ)` with `|U| = λ ≥ 1` succeeds within `msvaAttemptCost` steps with probability at least `1 / 2`. -/
theorem msvaAttemptProg_proposition_C_3 {w : ℕ} {p : Program}
    {f iterCutoffP fillRandP attemptDetP zeroP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptProg iterCutoffP fillRandP attemptDetP zeroP))
    (hcut : Meets w p iterCutoffP ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60))
    (hcut_pos : WordRAM.Wide.KeepsPos w p iterCutoffP)
    (hfill : p.procs[fillRandP]? = some fillRandShiftProg)
    (hdet : Meets w p attemptDetP ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40)) :
    MeetsP w p f ((msvaAttemptSuccSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaAttemptProg_proposition_C_5 hp hcut hcut_pos hfill hdet hzero

/-! ### 4. Explicit polynomial bound on `msvaAttemptCost` -/

/-- Explicit polynomial constant for `msvaAttemptCost`:
`msvaAttemptCost Δ κ (msvaPow2Param Δ) Δ (2 * msvaPow2Param Δ) m lam ≤
  msvaAttemptPolyConst * Δ ^ 16 * (Nat.size ((2 * m) / lam) + 2)` for `1 ≤ Δ`, `κ ≤ 2 * Δ`. -/
def msvaAttemptPolyConst : ℕ := 2000000000

theorem msvaAttemptCost_le_const_mul {Δ κ m lam : ℕ} (hΔ : 1 ≤ Δ) (hκ : κ ≤ 2 * Δ) :
    msvaAttemptCost Δ κ (msvaPow2Param Δ) Δ (2 * msvaPow2Param Δ) m lam ≤
      msvaAttemptPolyConst * Δ ^ 16 * (Nat.size ((2 * m) / lam) + 2) := by
  set ℓ := msvaPow2Param Δ
  set S := Nat.size ((2 * m) / lam) + 2
  set P := Δ ^ 16
  set Q := Δ * ℓ
  have hS2 : 2 ≤ S := by omega
  have hT_eq : msvaIterCutoff m lam = 4 * S := rfl
  have hΔp : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ (by omega)
  have hP1 : 1 ≤ P := Nat.one_le_pow 16 Δ (by omega)
  have hΔ2 : Δ * Δ ≤ P := by
    have := Nat.pow_le_pow_right hΔ (by omega : 2 ≤ 16)
    simpa [P, pow_two] using this
  have hΔ1 : Δ ≤ P := by simpa [P] using Nat.pow_le_pow_right hΔ (by omega : 1 ≤ 16)
  have hΔ15_P : Δ ^ 15 ≤ P := Nat.pow_le_pow_right hΔ (by omega : 15 ≤ 16)
  have hℓ_le : ℓ ≤ 71680 * Δ ^ 15 := by
    have h1 := msvaPow2Param_lt_two_mul Δ
    have hpar : msvaParam Δ = 35840 * Δ ^ 15 := by
      unfold msvaParam; exact max_eq_right (by omega)
    rw [hpar] at h1; omega
  have hQ_le : Q ≤ 71680 * P := by
    calc Q = Δ * ℓ := rfl
      _ ≤ Δ * (71680 * Δ ^ 15) := Nat.mul_le_mul_left Δ hℓ_le
      _ = 71680 * P := by simp only [P]; ring
  have hℓ_le_Q : ℓ ≤ Q := Nat.le_mul_of_pos_left ℓ hΔ
  have hvfan : vizingFanCost Δ κ ≤ 4000 * P := by
    unfold vizingFanCost vizingFanIterCost
    have h1 : Δ * (140 * Δ + 35 * κ + 320) ≤ Δ * (600 * Δ) :=
      Nat.mul_le_mul_left Δ (by omega)
    have h2 : Δ * (600 * Δ) = 600 * (Δ * Δ) := by ring
    linarith [h1, h2, hΔ2, hΔ1, hP1]
  have hsel : selectFanPathCost Δ (2 * ℓ) ≤ 2000 * Q + 4000 * P := by
    unfold selectFanPathCost traceFanPathCost tracePathStepCost
    have h1 : (2 * ℓ + 1) * (40 * Δ + 120) = 80 * Q + 240 * ℓ + 40 * Δ + 120 := by
      simp only [Q]; ring
    rw [h1]
    omega
  have hfc : firstChainCost Δ κ ℓ ≤ 2000 * Q + 10000 * P := by
    unfold firstChainCost; omega
  have hnc : nextChainCost Δ κ ℓ ≤ 2000 * Q + 10000 * P := by
    unfold nextChainCost; omega
  have hstep : msvaIterStepCost Δ κ ℓ Δ (2 * ℓ) ≤ 4000 * Q + 20000 * P := by
    unfold msvaIterStepCost msvaStepAmortCost msvaCommitCost pushFrameCost
      scanIntersectionCost framePot frameRbCost
    omega
  have hpost : msvaPostBaseCost Δ κ Δ (2 * ℓ) ≤ 20000000 * P := by
    unfold msvaPostBaseCost msvaAugmentBaseCost
    omega
  have hstep_le : msvaIterStepCost Δ κ ℓ Δ (2 * ℓ) ≤ 300000000 * P := by omega
  have hfc_le : firstChainCost Δ κ ℓ ≤ 200000000 * P := by omega
  unfold msvaAttemptCost msvaAttemptDetCost msvaRunCutoffCost
  dsimp only
  rw [hT_eq]
  have hmul : 4 * S * msvaIterStepCost Δ κ ℓ Δ (2 * ℓ) ≤ 1200000000 * (P * S) := by
    calc 4 * S * msvaIterStepCost Δ κ ℓ Δ (2 * ℓ)
        ≤ 4 * S * (300000000 * P) := Nat.mul_le_mul_left (4 * S) hstep_le
      _ = 1200000000 * (P * S) := by ring
  have hP_le_PS : P ≤ P * S := Nat.le_mul_of_pos_right P (by omega)
  have hS_le_PS : S ≤ P * S := Nat.le_mul_of_pos_left S hP1
  have hsize : (2 * m / lam).size ≤ S := by omega
  have hrhs : msvaAttemptPolyConst * P * S = 2000000000 * (P * S) := by
    unfold msvaAttemptPolyConst; ring
  rw [hrhs]
  omega

end Vizing.MSVAProg
