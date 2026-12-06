module

public import Vizing.Dict.DictCreateTape
public import Vizing.Dict.ProbModel
public import WordRAM.CoinsFresh
import Mathlib.Tactic

/-!
# Tape-level probability bounds over `WordRAM.coins` (`DictProb`)

Lifts the combinatorial and supermartingale bounds of `ProbModel` to the exact-tape functions
of `DictTape` / `DictCreateTape` over `WordRAM.coins`:
1. Locality, shift equivariance, and pair-uniformity of `randBitsVal`, plus the
   measure-preserving block-swap involution `swapBlocks`.
2. `Bad_z` (`coins_drawA1A2_badZ_le`): multiply-shift universe reduction (`≤ 1 / k^8`).
3. `Bad_prime` (`coins_findPrime_bad_le`): prime finding + Miller–Rabin (`≤ 401 / k^8`).
4. Sub-uniformity of `samplePolyCoeffsPure` (`coins_samplePolyCoeffs_subuniform`) and
   `Bad_h` (`coins_h_bad_le`: `≤ (68 + C_badSpace + 2 + C_badBlocks) / k^8`).
-/

@[expose] public section

open WordRAM MeasureTheory Finset

namespace Vizing.Dict

/-! ### 1. `randBitsVal` locality, shift equivariance, pair uniformity, and `swapBlocks` -/

theorem randBitsVal_congr {ω₁ ω₂ : ℕ → Bool} {pos w b n bits : ℕ} (hbw : b ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + n * w → ω₁ i = ω₂ i) :
    randBitsVal ω₁ pos w b n bits = randBitsVal ω₂ pos w b n bits :=
  dependsOn_randBitsVal pos w b n bits hbw fun i hi => h i hi.1 hi.2

theorem randLimbsList_shift (ω : ℕ → Bool) (q pos w b n : ℕ) :
    randLimbsList (fun i => ω (q + i)) pos w b n = randLimbsList ω (q + pos) w b n := by
  refine List.ext_getElem (by simp [randLimbsList]) fun i _ _ => ?_
  simp only [randLimbsList, List.getElem_ofFn, readWord_shift, add_assoc]

theorem randBitsVal_shift (ω : ℕ → Bool) (q pos w b n bits : ℕ) :
    randBitsVal (fun i => ω (q + i)) pos w b n bits = randBitsVal ω (q + pos) w b n bits := by
  unfold randBitsVal randLimbsVal
  rw [randLimbsList_shift]

theorem randBitsVal_lt_two_pow (ω : ℕ → Bool) (pos w b n bits : ℕ) :
    randBitsVal ω pos w b n bits < 2 ^ bits :=
  Nat.mod_lt _ (Nat.two_pow_pos bits)

theorem ennreal_div_mul_div (a b c d : ENNReal) (hb : b ≠ 0 ∨ d ≠ ⊤) (hd : b ≠ ⊤ ∨ d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, ENNReal.mul_inv hb hd]

/-- Under `coins`, two `randBitsVal` draws on disjoint consecutive blocks `[pos, pos + n * w)` and
`[pos + n * w, pos + 2 * n * w)` are jointly uniform on `[0, 2^bits)^2`. -/
theorem coins_randBitsVal_pair_mem {pos w b n bits : ℕ} {S : Finset (ℕ × ℕ)}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hbits : bits ≤ n * b)
    (hS : ∀ p ∈ S, p.1 < 2 ^ bits ∧ p.2 < 2 ^ bits) :
    coins {ω | (randBitsVal ω pos w b n bits, randBitsVal ω (pos + n * w) w b n bits) ∈ S} =
      (S.card : ENNReal) / ((2 ^ bits : ENNReal) * (2 ^ bits : ENNReal)) := by
  have hunion : {ω | (randBitsVal ω pos w b n bits, randBitsVal ω (pos + n * w) w b n bits) ∈ S} =
      ⋃ p ∈ S, ({ω | randBitsVal ω pos w b n bits = p.1} ∩
                {ω | randBitsVal ω (pos + n * w) w b n bits = p.2}) := by
    ext ω; simp
  have hm_eq : ∀ p0 v, MeasurableSet {ω | randBitsVal ω p0 w b n bits = v} := fun p0 v => by
    have hset : {ω | randBitsVal ω p0 w b n bits = v} =
        subBits w b p0 ⁻¹' {ω' | readWord ω' 0 bits = v} := by
      ext ω; simp [randBitsVal_eq_readWord_subBits ω p0 w b n bits hbits]
    rw [hset]
    exact (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
      ((measurable_readWord 0 bits) (measurableSet_singleton v))
  rw [hunion, measure_biUnion_finset]
  · have hterm : ∀ p ∈ S,
        coins ({ω | randBitsVal ω pos w b n bits = p.1} ∩
               {ω | randBitsVal ω (pos + n * w) w b n bits = p.2}) =
          ((2 ^ bits : ENNReal) * (2 ^ bits : ENNReal))⁻¹ := by
      intro p hp
      have hdep1 : DependsOn (· ∈ {ω | randBitsVal ω pos w b n bits = p.1}) {i | i < pos + n * w} := by
        intro ω₁ ω₂ heq
        have h1 : randBitsVal ω₁ pos w b n bits = randBitsVal ω₂ pos w b n bits :=
          randBitsVal_congr hbw fun i _ hi2 => heq i hi2
        show (randBitsVal ω₁ pos w b n bits = p.1) = (randBitsVal ω₂ pos w b n bits = p.1)
        rw [h1]
      have hdep2 : DependsOn (· ∈ {ω | randBitsVal ω (pos + n * w) w b n bits = p.2})
          {i | pos + n * w ≤ i} := by
        intro ω₁ ω₂ heq
        have h2 : randBitsVal ω₁ (pos + n * w) w b n bits =
            randBitsVal ω₂ (pos + n * w) w b n bits :=
          randBitsVal_congr hbw fun i hi1 _ => heq i hi1
        show (randBitsVal ω₁ (pos + n * w) w b n bits = p.2) =
            (randBitsVal ω₂ (pos + n * w) w b n bits = p.2)
        rw [h2]
      rw [coins_inter_eq_mul_lt_ge (pos + n * w) hdep1 hdep2,
          coins_randBitsVal_eq hb hbw hbits (hS p hp).1,
          coins_randBitsVal_eq hb hbw hbits (hS p hp).2,
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    intro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  · intro p _; exact (hm_eq pos p.1).inter (hm_eq (pos + n * w) p.2)

/-- Index involution swapping the two adjacent blocks `[p1, p1 + L1)` and
`[p1 + L1, p1 + L1 + L2)` on `ℕ`, leaving all other indices fixed. -/
def swapBlocksIdx (p1 L1 L2 i : ℕ) : ℕ :=
  if p1 ≤ i ∧ i < p1 + L2 then i + L1
  else if p1 + L2 ≤ i ∧ i < p1 + L2 + L1 then i - L2
  else i

theorem swapBlocksIdx_injective (p1 L1 L2 : ℕ) : Function.Injective (swapBlocksIdx p1 L1 L2) := by
  intro i j hij
  unfold swapBlocksIdx at hij
  split_ifs at hij <;> omega

/-- Tape map swapping `[p1, p1 + L1)` and `[p1 + L1, p1 + L1 + L2)`. -/
def swapBlocks (p1 L1 L2 : ℕ) (ω : ℕ → Bool) : ℕ → Bool :=
  fun i => ω (swapBlocksIdx p1 L1 L2 i)

theorem coins_map_swapBlocks (p1 L1 L2 : ℕ) :
    coins.map (swapBlocks p1 L1 L2) = coins :=
  coins_map_of_injective (swapBlocksIdx_injective p1 L1 L2)

theorem measurable_swapBlocks (p1 L1 L2 : ℕ) : Measurable (swapBlocks p1 L1 L2) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (swapBlocksIdx p1 L1 L2 i)

theorem swapBlocks_lt {p1 L1 L2 : ℕ} (ω : ℕ → Bool) {i : ℕ} (hi : i < p1) :
    swapBlocks p1 L1 L2 ω i = ω i := by
  simp only [swapBlocks, swapBlocksIdx]; split_ifs <;> [omega; omega; rfl]

theorem swapBlocks_first {p1 L1 L2 : ℕ} (ω : ℕ → Bool) {i : ℕ} (hi : i < L2) :
    swapBlocks p1 L1 L2 ω (p1 + i) = ω (p1 + L1 + i) := by
  simp only [swapBlocks, swapBlocksIdx]
  split_ifs <;> [rw [show p1 + i + L1 = p1 + L1 + i by omega]; omega; omega]

theorem swapBlocks_second {p1 L1 L2 : ℕ} (ω : ℕ → Bool) {i : ℕ} (hi : i < L1) :
    swapBlocks p1 L1 L2 ω (p1 + L2 + i) = ω (p1 + i) := by
  simp only [swapBlocks, swapBlocksIdx]
  split_ifs <;> [omega; rw [show p1 + L2 + i - L2 = p1 + i by omega]; omega]

/-! ### 2. `Bad_z`: Universe-reduction collisions on `drawA1A2Pure` -/

/-- Auxiliary builder for `newInsKeys`. -/
def newInsKeysAux : List DictOp → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | .lookup _ _ :: rest, acc => newInsKeysAux rest acc
  | .delete _ _ :: rest, acc => newInsKeysAux rest acc
  | .insert k1 k2 _ :: rest, acc =>
    if (k1, k2) ∈ acc then newInsKeysAux rest acc
    else newInsKeysAux rest (acc ++ [(k1, k2)])

/-- Deduplicated list of distinct keys inserted by `ops`, in exact first-insertion order. -/
def newInsKeys (ops : List DictOp) : List (ℕ × ℕ) :=
  newInsKeysAux ops []

theorem newInsKeysAux_length_le (ops : List DictOp) (acc : List (ℕ × ℕ)) :
    (newInsKeysAux ops acc).length ≤ acc.length + ops.length := by
  induction ops generalizing acc with
  | nil => simp [newInsKeysAux]
  | cons op rest ih =>
    cases op with
    | lookup _ _ =>
      simp only [newInsKeysAux, List.length_cons]
      exact le_trans (ih acc) (by omega)
    | delete _ _ =>
      simp only [newInsKeysAux, List.length_cons]
      exact le_trans (ih acc) (by omega)
    | insert k1 k2 _ =>
      simp only [newInsKeysAux, List.length_cons]
      split_ifs
      · exact le_trans (ih acc) (by omega)
      · have h1 := ih (acc ++ [(k1, k2)])
        simp only [List.length_append, List.length_singleton] at h1
        omega

theorem newInsKeys_length_le (ops : List DictOp) : (newInsKeys ops).length ≤ ops.length := by
  have h := newInsKeysAux_length_le ops []
  simpa [newInsKeys] using h

theorem newInsKeysAux_nodup (ops : List DictOp) {acc : List (ℕ × ℕ)} (hacc : acc.Nodup) :
    (newInsKeysAux ops acc).Nodup := by
  induction ops generalizing acc with
  | nil => exact hacc
  | cons op rest ih =>
    cases op with
    | lookup _ _ => exact ih hacc
    | delete _ _ => exact ih hacc
    | insert k1 k2 _ =>
      simp only [newInsKeysAux]
      split_ifs with hmem
      · exact ih hacc
      · exact ih (List.nodup_append.mpr ⟨hacc, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hmem (heq ▸ hx)⟩)

theorem newInsKeys_nodup (ops : List DictOp) : (newInsKeys ops).Nodup :=
  newInsKeysAux_nodup ops List.nodup_nil

theorem newInsKeysAux_lt {w : ℕ} (ops : List DictOp) {acc : List (ℕ × ℕ)}
    (hacc : ∀ p ∈ acc, p.1 < 2 ^ w ∧ p.2 < 2 ^ w)
    (hops : ∀ op ∈ ops, match op with
      | .insert k1 k2 _ => k1 < 2 ^ w ∧ k2 < 2 ^ w
      | _ => True) :
    ∀ p ∈ newInsKeysAux ops acc, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := by
  induction ops generalizing acc with
  | nil => exact hacc
  | cons op rest ih =>
    have hrest : ∀ op' ∈ rest, match op' with
        | .insert k1 k2 _ => k1 < 2 ^ w ∧ k2 < 2 ^ w | _ => True :=
      fun op' h' => hops op' (List.mem_cons_of_mem _ h')
    cases op with
    | lookup _ _ => exact ih hacc hrest
    | delete _ _ => exact ih hacc hrest
    | insert k1 k2 v =>
      simp only [newInsKeysAux]
      split_ifs
      · exact ih hacc hrest
      · refine ih (fun p hp => ?_) hrest
        rcases List.mem_append.mp hp with h1 | h2
        · exact hacc p h1
        · simp only [List.mem_singleton] at h2; subst h2
          exact hops (.insert k1 k2 v) (List.mem_cons_self ..)

theorem newInsKeys_lt {w : ℕ} {ops : List DictOp} (hvalid : DictOpsValid w ops) :
    ∀ p ∈ newInsKeys ops, p.1 < 2 ^ w ∧ p.2 < 2 ^ w :=
  newInsKeysAux_lt ops (fun _ h => by simp at h) fun op hop => by
    cases op with
    | lookup _ _ => trivial
    | delete _ _ => trivial
    | insert k1 k2 v =>
      have hmem : ∀ x ∈ encodeDictOp (.insert k1 k2 v), x ∈ encodeDictOps ops := fun x hx =>
        List.mem_flatMap.mpr ⟨.insert k1 k2 v, hop, hx⟩
      exact ⟨hvalid k1 (hmem k1 (by simp [encodeDictOp])),
             hvalid k2 (hmem k2 (by simp [encodeDictOp]))⟩

/-- Helper: converting a Nat count inequality `C * k^p ≤ M * D` to `ENNReal`. -/
theorem ennreal_div_le_of_nat_mul {C D M k p : ℕ} (hD : 0 < D) (hk : 1 ≤ k)
    (h : C * k ^ p ≤ M * D) :
    (C : ENNReal) / (D : ENNReal) ≤ (M : ENNReal) / (k : ENNReal) ^ p := by
  have hD_ne : (D : ENNReal) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hD_top : (D : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top D
  have hkp_ne : (k : ENNReal) ^ p ≠ 0 := pow_ne_zero p (by exact_mod_cast (show k ≠ 0 by omega))
  have hkp_top : (k : ENNReal) ^ p ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hD_ne) (Or.inl hD_top),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hkp_ne) (Or.inl hkp_top)]
  exact_mod_cast h

/-- **`Bad_z` bound over `coins`**: for any key set `K ⊆ [0, 2^w)^2` of size `≤ k`, the
multiply-shift universe reduction sampled by `drawA1A2Pure` at `pos` collides on `K` with
probability at most `1 / k^8`. -/
theorem coins_drawA1A2_badZ_le {pos w k bWord : ℕ}
    (hk : K0 ≤ k) (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord)
    {K : Finset (ℕ × ℕ)} (hK_card : K.card ≤ k)
    (hK_lt : ∀ p ∈ K, p.1 < 2 ^ w ∧ p.2 < 2 ^ w) :
    coins {ω |
      let da := drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
      let ic := if 3 * bWord < dictQ k then 1 else 0
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2 =
        evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 y.1 y.2} ≤
      (1 : ENNReal) / (k : ENNReal) ^ 8 := by
  classical
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hq3 : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt hk
  by_cases hcase : 3 * bWord < dictQ k
  · set m := 24 * dictBk k
    have hqm : dictQ k ≤ m := by omega
    have hwm : w ≤ m := by omega
    have hK_lt_m : ∀ p ∈ K, p.1 < 2 ^ m ∧ p.2 < 2 ^ m := fun p hp =>
      ⟨lt_of_lt_of_le (hK_lt p hp).1 (Nat.pow_le_pow_right (by norm_num) hwm),
       lt_of_lt_of_le (hK_lt p hp).2 (Nat.pow_le_pow_right (by norm_num) hwm)⟩
    set S := ((Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))).filter fun a =>
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        mulShiftPair m (dictQ k) a.1 a.2 x.1 x.2 = mulShiftPair m (dictQ k) a.1 a.2 y.1 y.2
    have hcard := card_badZ_le hk1 hqm hK_card hK_lt_m
    have hsub : {ω |
        let da := drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
        let ic := if 3 * bWord < dictQ k then 1 else 0
        ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
          evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2 =
          evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 y.1 y.2} ⊆
        {ω | (randBitsVal ω pos w (dictBk k) 48 (2 * m),
              randBitsVal ω (pos + 48 * w) w (dictBk k) 48 (2 * m)) ∈ S} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, drawA1A2Pure, hcase, ↓reduceIte, evalKeyZVal, one_ne_zero] at hω
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have h2m : 2 * m = 48 * dictBk k := by omega
      refine ⟨⟨randBitsVal_lt_two_pow .., randBitsVal_lt_two_pow ..⟩, ?_⟩
      rw [ofDigits_randBitsList (by omega) (by omega),
          ofDigits_randBitsList (by omega) (by omega)] at hω
      simpa only [h2m] using hω
    calc coins _ ≤ coins {ω | (randBitsVal ω pos w (dictBk k) 48 (2 * m),
            randBitsVal ω (pos + 48 * w) w (dictBk k) 48 (2 * m)) ∈ S} := measure_mono hsub
      _ = (S.card : ENNReal) / ((2 ^ (2 * m) : ENNReal) * (2 ^ (2 * m) : ENNReal)) :=
          coins_randBitsVal_pair_mem (by omega) (by omega) (by omega) fun p hp => by
            have := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact ⟨Finset.mem_range.mp this.1, Finset.mem_range.mp this.2⟩
      _ = (S.card : ENNReal) / ((2 ^ (2 * m) * 2 ^ (2 * m) : ℕ) : ENNReal) := by push_cast; rfl
      _ ≤ (1 : ENNReal) / (k : ENNReal) ^ 8 := by
          have h1 := ennreal_div_le_of_nat_mul (C := S.card) (D := 2 ^ (2 * m) * 2 ^ (2 * m))
            (M := 1) (p := 8) (by positivity) hk1 (by rw [one_mul]; exact hcard)
          simpa using h1
  · set m := 3 * bWord
    have hqm : dictQ k ≤ m := by omega
    have hK_lt_m : ∀ p ∈ K, p.1 < 2 ^ m ∧ p.2 < 2 ^ m := fun p hp =>
      ⟨lt_of_lt_of_le (hK_lt p hp).1 (Nat.pow_le_pow_right (by norm_num) hw3bw),
       lt_of_lt_of_le (hK_lt p hp).2 (Nat.pow_le_pow_right (by norm_num) hw3bw)⟩
    set S := ((Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))).filter fun a =>
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        mulShiftPair m (dictQ k) a.1 a.2 x.1 x.2 = mulShiftPair m (dictQ k) a.1 a.2 y.1 y.2
    have hcard := card_badZ_le hk1 hqm hK_card hK_lt_m
    have hsub : {ω |
        let da := drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
        let ic := if 3 * bWord < dictQ k then 1 else 0
        ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
          evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2 =
          evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 y.1 y.2} ⊆
        {ω | (randBitsVal ω pos w bWord 6 (2 * m),
              randBitsVal ω (pos + 6 * w) w bWord 6 (2 * m)) ∈ S} := by
      intro ω hω
      have hcase' : ¬ 3 * bWord < dictQ k := hcase
      simp only [Set.mem_ofPred_eq, drawA1A2Pure, evalKeyZVal, hcase', ↓reduceIte] at hω
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have h2m : 2 * m = 6 * bWord := by omega
      have htk1 : (randBitsList ω pos w bWord 6 (6 * bWord) ++ (List.replicate 48 0).drop 6).take 6 =
          randBitsList ω pos w bWord 6 (6 * bWord) := by
        rw [List.take_left' (by simp [randBitsList])]
      have htk2 : (randBitsList ω (pos + 6 * w) w bWord 6 (6 * bWord) ++
          (List.replicate 48 0).drop 6).take 6 = randBitsList ω (pos + 6 * w) w bWord 6 (6 * bWord) := by
        rw [List.take_left' (by simp [randBitsList])]
      rw [htk1, htk2, ofDigits_randBitsList hbw1 (by omega),
          ofDigits_randBitsList hbw1 (by omega)] at hω
      refine ⟨⟨randBitsVal_lt_two_pow .., randBitsVal_lt_two_pow ..⟩, ?_⟩
      simpa only [h2m] using hω
    calc coins _ ≤ coins {ω | (randBitsVal ω pos w bWord 6 (2 * m),
            randBitsVal ω (pos + 6 * w) w bWord 6 (2 * m)) ∈ S} := measure_mono hsub
      _ = (S.card : ENNReal) / ((2 ^ (2 * m) : ENNReal) * (2 ^ (2 * m) : ENNReal)) :=
          coins_randBitsVal_pair_mem hbw1 (by omega) (by omega) fun p hp => by
            have := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact ⟨Finset.mem_range.mp this.1, Finset.mem_range.mp this.2⟩
      _ = (S.card : ENNReal) / ((2 ^ (2 * m) * 2 ^ (2 * m) : ℕ) : ENNReal) := by push_cast; rfl
      _ ≤ (1 : ENNReal) / (k : ENNReal) ^ 8 := by
          have h1 := ennreal_div_le_of_nat_mul (C := S.card) (D := 2 ^ (2 * m) * 2 ^ (2 * m))
            (M := 1) (p := 8) (by positivity) hk1 (by rw [one_mul]; exact hcard)
          simpa using h1

/-! ### 3. `Bad_prime`: Prime finding + Miller–Rabin over `coins` -/

theorem testPrimeCandPure_congr {ω₁ ω₂ : ℕ → Bool} {pos w b logp M P mrRounds : ℕ} (hbw : b ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + mrRounds * M * w → ω₁ i = ω₂ i) :
    testPrimeCandPure ω₁ pos w b logp M P mrRounds =
      testPrimeCandPure ω₂ pos w b logp M P mrRounds := by
  rw [Bool.eq_iff_iff]
  unfold testPrimeCandPure
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun r => imp_congr_right fun hr => ?_
  have hrv : randBitsVal ω₁ (pos + r * M * w) w b M (logp + 1) =
      randBitsVal ω₂ (pos + r * M * w) w b M (logp + 1) :=
    randBitsVal_congr hbw fun i hi1 hi2 =>
      h i (by omega) (by
        have : (r + 1) * M * w ≤ mrRounds * M * w :=
          Nat.mul_le_mul_right w (Nat.mul_le_mul_right M hr)
        nlinarith)
  rw [hrv]

theorem testPrimeCandPure_shift (ω : ℕ → Bool) (q pos w b logp M P mrRounds : ℕ) :
    testPrimeCandPure (fun i => ω (q + i)) pos w b logp M P mrRounds =
      testPrimeCandPure ω (q + pos) w b logp M P mrRounds := by
  rw [Bool.eq_iff_iff]
  unfold testPrimeCandPure
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  rw [randBitsVal_shift, add_assoc]

/-- Any odd prime `P` passes `testPrimeCandPure` deterministically for every tape `ω`. -/
theorem testPrimeCandPure_of_prime (ω : ℕ → Bool) (pos w b logp M P mrRounds : ℕ)
    (hP : P.Prime) (hPodd : Odd P) :
    testPrimeCandPure ω pos w b logp M P mrRounds = true := by
  unfold testPrimeCandPure
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro r _
  set a := randBitsVal ω (pos + r * M * w) w b M (logp + 1)
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · by_cases hap : P ≤ a
    · exact Or.inr (Or.inl hap)
    · exact Or.inr (Or.inr (mrPass_of_prime hP hPodd (by omega) (by omega)))

/-- Any odd composite `P ∈ [2^logp, 2^(logp+1))` with `2 ≤ logp` passes `mrRounds` independent
Miller–Rabin witnesses with `coins` probability at most `(31 / 32) ^ mrRounds`. -/
theorem coins_testPrimeCandPure_composite_le {pos w b logp M P mrRounds : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hlp2 : 2 ≤ logp) (hlp : logp + 1 ≤ M * b)
    (hPodd : Odd P) (hPcomp : ¬ P.Prime)
    (hPlo : 2 ^ logp ≤ P) (hPhi : P < 2 ^ (logp + 1)) :
    coins {ω | testPrimeCandPure ω pos w b logp M P mrRounds = true} ≤
      ((31 : ENNReal) / 32) ^ mrRounds := by
  induction mrRounds generalizing pos with
  | zero => simp [testPrimeCandPure]
  | succ mr ih =>
    have hsplit : {ω | testPrimeCandPure ω pos w b logp M P (mr + 1) = true} =
        {ω | let a := randBitsVal ω pos w b M (logp + 1); a = 0 ∨ P ≤ a ∨ mrPass P a} ∩
        {ω | testPrimeCandPure ω (pos + M * w) w b logp M P mr = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, testPrimeCandPure, List.all_eq_true,
        List.mem_range, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨by simpa using h 0 (Nat.zero_lt_succ mr), fun r hr => ?_⟩
        have hr' := h (r + 1) (Nat.succ_lt_succ hr)
        rwa [show pos + (r + 1) * M * w = pos + M * w + r * M * w by ring] at hr'
      · rintro ⟨h0, hrest⟩ r hr
        cases r with
        | zero => simpa using h0
        | succ r =>
          rw [show pos + (r + 1) * M * w = pos + M * w + r * M * w by ring]
          exact hrest r (Nat.lt_of_succ_lt_succ hr)
    rw [hsplit]
    have hdep1 : DependsOn (· ∈ {ω | let a := randBitsVal ω pos w b M (logp + 1);
        a = 0 ∨ P ≤ a ∨ mrPass P a}) {i | i < pos + M * w} := by
      intro ω₁ ω₂ heq
      have hrv := randBitsVal_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := b)
        (n := M) (bits := logp + 1) hbw fun i _ hi2 => heq i hi2
      show (let a := randBitsVal ω₁ pos w b M (logp + 1); a = 0 ∨ P ≤ a ∨ mrPass P a) =
           (let a := randBitsVal ω₂ pos w b M (logp + 1); a = 0 ∨ P ≤ a ∨ mrPass P a)
      rw [hrv]
    have hdep2 : DependsOn (· ∈ {ω | testPrimeCandPure ω (pos + M * w) w b logp M P mr = true})
        {i | pos + M * w ≤ i} := by
      intro ω₁ ω₂ heq
      have ht := testPrimeCandPure_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + M * w) (w := w)
        (b := b) (logp := logp) (M := M) (P := P) (mrRounds := mr) hbw fun i hi1 _ => heq i hi1
      show (testPrimeCandPure ω₁ (pos + M * w) w b logp M P mr = true) =
           (testPrimeCandPure ω₂ (pos + M * w) w b logp M P mr = true)
      rw [ht]
    rw [coins_inter_eq_mul_lt_ge (pos + M * w) hdep1 hdep2]
    set S := (Finset.range (2 ^ (logp + 1))).filter fun a => a = 0 ∨ P ≤ a ∨ mrPass P a
    have hfirst_sub : {ω | let a := randBitsVal ω pos w b M (logp + 1); a = 0 ∨ P ≤ a ∨ mrPass P a} ⊆
        {ω | randBitsVal ω pos w b M (logp + 1) ∈ S} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_range]
      exact ⟨randBitsVal_lt_two_pow .., hω⟩
    have hfirst_le : coins {ω | let a := randBitsVal ω pos w b M (logp + 1); a = 0 ∨ P ≤ a ∨ mrPass P a} ≤
        (31 : ENNReal) / 32 := by
      calc coins _ ≤ coins {ω | randBitsVal ω pos w b M (logp + 1) ∈ S} := measure_mono hfirst_sub
        _ = (S.card : ENNReal) * (2 ^ (logp + 1) : ENNReal)⁻¹ :=
            coins_randBitsVal_mem hb hbw hlp S fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        _ = (S.card : ENNReal) / (2 ^ (logp + 1) : ENNReal) := (div_eq_mul_inv _ _).symm
        _ ≤ (31 : ENNReal) / 32 := by
            have hcard := mrNonWitness_band_le hlp2 hPlo hPhi hPodd hPcomp
            rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
                  (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
                ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            exact_mod_cast (by simpa [mul_comm] using hcard)
    calc coins _ * coins _ ≤ ((31 : ENNReal) / 32) * ((31 : ENNReal) / 32) ^ mr :=
          mul_le_mul' hfirst_le (ih (pos := pos + M * w))
      _ = ((31 : ENNReal) / 32) ^ (mr + 1) := by rw [pow_succ']

theorem findPrimePure_pos_ge (ω : ℕ → Bool) (pos w b q cands mrRounds : ℕ) :
    pos ≤ (findPrimePure ω pos w b q cands mrRounds).2.2 := by
  induction cands generalizing pos with
  | zero => simp [findPrimePure]
  | succ c ih =>
    dsimp only [findPrimePure]
    split_ifs <;> first | (dsimp only; omega) | exact le_trans (by omega) (ih _)

/-- `findPrimePure` depends only on tape bits `< pos'` (its returned end position). -/
theorem findPrimePure_prefixDet (pos w b q cands mrRounds : ℕ) (hbw : b ≤ w) :
    PrefixDetermined (fun ω =>
      let r := findPrimePure ω pos w b q cands mrRounds
      some (r.2.2, (r.1, r.2.1))) := by
  induction cands generalizing pos with
  | zero =>
    intro ω₁ ω₂ q' x h1 _
    simp only [findPrimePure, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    exact h1
  | succ c ih =>
    intro ω₁ ω₂ q' x h1 heq
    have hq'_eq : (findPrimePure ω₁ pos w b q (c + 1) mrRounds).2.2 = q' := by
      simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact h1.1
    have hq'_ge1 : pos + 24 * w ≤ q' := by
      rw [← hq'_eq]; dsimp only [findPrimePure]
      split_ifs <;> first | (dsimp only; omega) | exact le_trans (by omega) (findPrimePure_pos_ge ..)
    have hraw : randBitsVal ω₁ pos w b 24 (q + 3) = randBitsVal ω₂ pos w b 24 (q + 3) :=
      randBitsVal_congr hbw fun i _ hi2 => (heq i (by omega)).symm
    dsimp only [findPrimePure] at h1 ⊢
    rw [← hraw]
    by_cases hge : 2 ^ q ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1
    · simp only [hge, ↓reduceIte] at h1 ⊢
      set lp := if 2 ^ (q + 2) ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1 then q + 2
                else if 2 ^ (q + 1) ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1 then q + 1 else q
      set M := lp / b + 1
      have hq'_ge2 : pos + 24 * w + mrRounds * M * w ≤ q' := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        split_ifs at h1
        · dsimp only at h1; omega
        · have := findPrimePure_pos_ge ω₁ (pos + 24 * w + mrRounds * M * w) w b q c mrRounds; omega
      have htpc : testPrimeCandPure ω₁ (pos + 24 * w) w b lp M
            (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds =
          testPrimeCandPure ω₂ (pos + 24 * w) w b lp M
            (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds :=
        testPrimeCandPure_congr hbw fun i _ hi2 => (heq i (by omega)).symm
      rw [← htpc]
      by_cases hok : testPrimeCandPure ω₁ (pos + 24 * w) w b lp M
          (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds = true
      · simp only [hok, ↓reduceIte] at h1 ⊢; exact h1
      · simp only [hok] at h1 ⊢
        exact ih (pos + 24 * w + mrRounds * M * w) h1 heq
    · simp only [hge, ↓reduceIte] at h1 ⊢
      exact ih (pos + 24 * w) h1 heq

/-- Shift equivariance of `findPrimePure`. -/
theorem findPrimePure_shift (ω : ℕ → Bool) (q0 pos w b q cands mrRounds : ℕ) :
    let r := findPrimePure ω (q0 + pos) w b q cands mrRounds
    findPrimePure (fun i => ω (q0 + i)) pos w b q cands mrRounds = (r.1, r.2.1, r.2.2 - q0) ∧
    q0 + pos ≤ r.2.2 := by
  induction cands generalizing pos with
  | zero => simp [findPrimePure]
  | succ c ih =>
    dsimp only [findPrimePure]
    rw [randBitsVal_shift]
    by_cases hge : 2 ^ q ≤ randBitsVal ω (q0 + pos) w b 24 (q + 3) ||| 1
    · simp only [hge, ↓reduceIte]
      rw [testPrimeCandPure_shift, ← add_assoc]
      set lp := if 2 ^ (q + 2) ≤ randBitsVal ω (q0 + pos) w b 24 (q + 3) ||| 1 then q + 2
                else if 2 ^ (q + 1) ≤ randBitsVal ω (q0 + pos) w b 24 (q + 3) ||| 1 then q + 1 else q
      by_cases hok : testPrimeCandPure ω (q0 + pos + 24 * w) w b lp (lp / b + 1)
          (randBitsVal ω (q0 + pos) w b 24 (q + 3) ||| 1) mrRounds = true
      · simp only [hok, ↓reduceIte]
        exact ⟨by congr 1; congr 1; omega, by omega⟩
      · simp only [hok]
        have hih := ih (pos + 24 * w + mrRounds * (lp / b + 1) * w)
        rw [show q0 + (pos + 24 * w + mrRounds * (lp / b + 1) * w) =
            q0 + pos + 24 * w + mrRounds * (lp / b + 1) * w by omega] at hih
        exact ⟨hih.1, le_trans (by omega) hih.2⟩
    · simp only [hge, ↓reduceIte]
      have hih := ih (pos + 24 * w)
      rw [show q0 + (pos + 24 * w) = q0 + pos + 24 * w by omega] at hih
      exact ⟨hih.1, le_trans (by omega) hih.2⟩

private theorem mem_primesInBand_iff {q p : ℕ} :
    p ∈ primesInBand q ↔ 2 ^ q ≤ p ∧ p < 2 ^ (q + 3) ∧ p.Prime := by
  simp [primesInBand, and_assoc]

private theorem two_mul_or_one (u : ℕ) : (2 * u) ||| 1 = 2 * u + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have h1 : (1 : ℕ).testBit (j + 1) = false := by rw [Nat.testBit_succ]; simp
    rw [h1, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv1 : 2 * u / 2 = u := by omega
    have hdiv2 : (2 * u + 1) / 2 = u := by omega
    rw [hdiv1, hdiv2]

private theorem odd_or_one {p : ℕ} (h : Odd p) : p ||| 1 = p := by
  rcases h with ⟨u, rfl⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have h1 : (1 : ℕ).testBit (j + 1) = false := by rw [Nat.testBit_succ]; simp
    rw [h1, Bool.or_false]

private theorem odd_of_or_one (x : ℕ) : Odd (x ||| 1) := by
  rw [Nat.odd_iff]
  have h0 : (x ||| 1).testBit 0 = true := by
    rw [Nat.testBit_or]; simp [Nat.testBit_zero]
  rw [Nat.testBit_zero, decide_eq_true_eq] at h0
  exact h0

/-- Probability that `findPrimePure` fails to find ANY candidate (`logp = 0`) after `c` tries. -/
theorem coins_findPrimePure_zero_le {pos w b q cands mrRounds : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hq12 : 12 ≤ q) (hq3 : q + 3 ≤ 24 * b) :
    coins {ω | (findPrimePure ω pos w b q cands mrRounds).1 = 0} ≤
      ((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) ^ cands /
        ((2 ^ (q + 2) : ENNReal) ^ cands) := by
  induction cands generalizing pos with
  | zero => simp [findPrimePure]
  | succ c ih =>
    set goodRaws := (Finset.range (2 ^ (q + 3))).filter fun raw => (raw ||| 1) ∈ primesInBand q
    set badRaws := (Finset.range (2 ^ (q + 3))).filter fun raw => (raw ||| 1) ∉ primesInBand q
    have h2q_gt2 : 2 < 2 ^ q := by
      have : 2 ^ 12 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq12; omega
    have hgood_card : 2 * (primesInBand q).card ≤ goodRaws.card := by
      let evImg := (primesInBand q).image (fun p => p - 1)
      let odImg := primesInBand q
      have hdisj : Disjoint evImg odImg := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨hp_ge, _, hp_pr⟩ := mem_primesInBand_iff.mp hp
        obtain ⟨hx_ge, _, hx_pr⟩ := mem_primesInBand_iff.mp hx2
        have hp_odd : Odd p := hp_pr.odd_of_ne_two (by omega)
        have hpm1_odd : Odd (p - 1) := hx_pr.odd_of_ne_two (by omega)
        rcases hp_odd with ⟨u, hu⟩; rcases hpm1_odd with ⟨v, hv⟩; omega
      have hsub : evImg ∪ odImg ⊆ goodRaws := by
        intro x hx
        simp only [goodRaws, Finset.mem_filter, Finset.mem_range]
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨hp_ge, hp_lt, hp_pr⟩ := mem_primesInBand_iff.mp hp
          have hp_odd : Odd p := hp_pr.odd_of_ne_two (by omega)
          have hor : (p - 1) ||| 1 = p := by
            rcases hp_odd with ⟨u, rfl⟩
            have h1 : 2 * u + 1 - 1 = 2 * u := by omega
            rw [h1, two_mul_or_one]
          exact ⟨by omega, by rw [hor]; exact hp⟩
        · obtain ⟨hx_ge, hx_lt, hx_pr⟩ := mem_primesInBand_iff.mp h2
          have hx_odd : Odd x := hx_pr.odd_of_ne_two (by omega)
          exact ⟨hx_lt, by rw [odd_or_one hx_odd]; exact h2⟩
      have hev_card : evImg.card = (primesInBand q).card :=
        Finset.card_image_of_injOn fun a ha b hb hab => by
          have ha1 := (mem_primesInBand_iff.mp ha).1
          have hb1 := (mem_primesInBand_iff.mp hb).1
          omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hev_card] at hle
      dsimp only [odImg] at hle
      omega
    have hbad_card : badRaws.card ≤ 2 * (2 ^ (q + 2) - (primesInBand q).card) := by
      have hsum : goodRaws.card + badRaws.card = 2 ^ (q + 3) := by
        have := Finset.card_filter_add_card_filter_not
          (s := Finset.range (2 ^ (q + 3))) (p := fun raw => (raw ||| 1) ∈ primesInBand q)
        simpa [goodRaws, badRaws] using this
      have hpow : 2 ^ (q + 3) = 2 * 2 ^ (q + 2) := by rw [pow_succ']
      omega
    let τ : (ℕ → Bool) → Option (ℕ × Unit) := fun ω =>
      let raw := randBitsVal ω pos w b 24 (q + 3)
      let cand := raw ||| 1
      let pos1 := pos + 24 * w
      if cand ∈ primesInBand q then none
      else if 2 ^ q ≤ cand then
        let lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
        let M := lp / b + 1
        if testPrimeCandPure ω pos1 w b lp M cand mrRounds then none
        else some (pos1 + mrRounds * M * w, ())
      else some (pos1, ())
    have hτ_det : PrefixDetermined τ := by
      intro ω₁ ω₂ q' _ h1 heq
      dsimp only [τ] at h1 ⊢
      have hq'_ge : pos + 24 * w ≤ q' := by
        split_ifs at h1 <;> cases h1 <;> omega
      have hraw : randBitsVal ω₁ pos w b 24 (q + 3) = randBitsVal ω₂ pos w b 24 (q + 3) :=
        randBitsVal_congr hbw fun i _ hi2 => (heq i (by omega)).symm
      rw [← hraw]
      by_cases hpr : (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) ∈ primesInBand q
      · simp only [hpr, ↓reduceIte] at h1 ⊢; exact h1
      · simp only [hpr, ↓reduceIte] at h1 ⊢
        by_cases hge : 2 ^ q ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1
        · simp only [hge, ↓reduceIte] at h1 ⊢
          set lp := if 2 ^ (q + 2) ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1 then q + 2
                    else if 2 ^ (q + 1) ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1 then q + 1 else q
          set M := lp / b + 1
          have hq'_ge2 : pos + 24 * w + mrRounds * M * w ≤ q' := by
            split_ifs at h1; cases h1; exact le_rfl
          have htpc : testPrimeCandPure ω₁ (pos + 24 * w) w b lp M
                (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds =
              testPrimeCandPure ω₂ (pos + 24 * w) w b lp M
                (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds :=
            testPrimeCandPure_congr hbw fun i _ hi2 => (heq i (by omega)).symm
          rw [← htpc]; exact h1
        · simp only [hge, ↓reduceIte] at h1 ⊢; exact h1
    have hsub_ev : {ω | (findPrimePure ω pos w b q (c + 1) mrRounds).1 = 0} ⊆
        {ω | ∃ q' u, τ ω = some (q', u) ∧
          (fun i => ω (q' + i)) ∈ {ω' | (findPrimePure ω' 0 w b q c mrRounds).1 = 0}} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, findPrimePure] at hω
      simp only [Set.mem_ofPred_eq, τ]
      set raw := randBitsVal ω pos w b 24 (q + 3)
      set cand := raw ||| 1
      by_cases hpr : cand ∈ primesInBand q
      · exfalso
        obtain ⟨hge, _, hprime⟩ := mem_primesInBand_iff.mp hpr
        have hodd : Odd cand := hprime.odd_of_ne_two (by omega)
        simp only [hge, ↓reduceIte] at hω
        rw [testPrimeCandPure_of_prime _ _ _ _ _ _ _ _ hprime hodd] at hω
        simp only [↓reduceIte] at hω
        split_ifs at hω; exact absurd hω (by omega)
      · simp only [hpr, ↓reduceIte]
        by_cases hge : 2 ^ q ≤ cand
        · simp only [hge, ↓reduceIte] at hω ⊢
          set lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
          set M := lp / b + 1
          by_cases hok : testPrimeCandPure ω (pos + 24 * w) w b lp M cand mrRounds = true
          · exfalso; simp only [hok, ↓reduceIte] at hω; unfold lp at hω
            split_ifs at hω; exact absurd hω (by omega)
          · simp only [hok] at hω ⊢
            refine ⟨pos + 24 * w + mrRounds * M * w, (), rfl, ?_⟩
            have hsh := (findPrimePure_shift ω (pos + 24 * w + mrRounds * M * w) 0 w b q c mrRounds).1
            rw [add_zero] at hsh
            rw [hsh]; exact hω
        · simp only [hge, ↓reduceIte] at hω ⊢
          refine ⟨pos + 24 * w, (), rfl, ?_⟩
          have hsh := (findPrimePure_shift ω (pos + 24 * w) 0 w b q c mrRounds).1
          rw [add_zero] at hsh
          rw [hsh]; exact hω
    have hτ_some : coins {ω | (τ ω).isSome} ≤
        ((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) / (2 ^ (q + 2) : ENNReal) := by
      have hsub_bad : {ω | (τ ω).isSome} ⊆ {ω | randBitsVal ω pos w b 24 (q + 3) ∈ badRaws} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, τ] at hω
        simp only [Set.mem_ofPred_eq, badRaws, Finset.mem_filter, Finset.mem_range]
        exact ⟨randBitsVal_lt_two_pow .., fun hmem => by simp [hmem] at hω⟩
      calc coins {ω | (τ ω).isSome}
          ≤ coins {ω | randBitsVal ω pos w b 24 (q + 3) ∈ badRaws} := measure_mono hsub_bad
        _ = (badRaws.card : ENNReal) * (2 ^ (q + 3) : ENNReal)⁻¹ :=
            coins_randBitsVal_mem hb hbw hq3 badRaws fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        _ = (badRaws.card : ENNReal) / (2 ^ (q + 3) : ENNReal) := (div_eq_mul_inv _ _).symm
        _ ≤ ((2 * (2 ^ (q + 2) - (primesInBand q).card) : ℕ) : ENNReal) /
              ((2 * 2 ^ (q + 2) : ℕ) : ENNReal) := by
            rw [show (2 ^ (q + 3) : ENNReal) = ((2 * 2 ^ (q + 2) : ℕ) : ENNReal) by
              push_cast; rw [pow_succ']]
            gcongr
        _ = ((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) / (2 ^ (q + 2) : ENNReal) := by
            push_cast
            exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
    have hstep := coins_fresh_bits_shift_mul τ hτ_det
      (fun _ _ => {ω' | (findPrimePure ω' 0 w b q c mrRounds).1 = 0})
      (fun _ _ _ _ => ih (pos := 0))
    calc coins {ω | (findPrimePure ω pos w b q (c + 1) mrRounds).1 = 0}
        ≤ coins {ω | ∃ q' u, τ ω = some (q', u) ∧
            (fun i => ω (q' + i)) ∈ {ω' | (findPrimePure ω' 0 w b q c mrRounds).1 = 0}} :=
          measure_mono hsub_ev
      _ ≤ coins {ω | (τ ω).isSome} *
            (((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) ^ c / (2 ^ (q + 2) : ENNReal) ^ c) :=
          hstep
      _ ≤ (((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) / (2 ^ (q + 2) : ENNReal)) *
            (((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) ^ c / (2 ^ (q + 2) : ENNReal) ^ c) :=
          mul_le_mul_of_nonneg_right hτ_some zero_le
      _ = ((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) ^ (c + 1) /
            (2 ^ (q + 2) : ENNReal) ^ (c + 1) := by
          have h2top : (2 ^ (q + 2) : ENNReal) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
          rw [ennreal_div_mul_div _ _ _ _ (Or.inl (by positivity)) (Or.inl h2top),
              ← pow_succ', ← pow_succ']

/-- Probability that `findPrimePure` outputs a composite number (`logp ≠ 0 ∧ ¬ P.Prime`):
at most `cands * (31 / 32) ^ mrRounds`. -/
theorem coins_findPrimePure_composite_le {pos w b q cands mrRounds : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hq12 : 12 ≤ q) :
    coins {ω | let r := findPrimePure ω pos w b q cands mrRounds; r.1 ≠ 0 ∧ ¬ r.2.1.Prime} ≤
      (cands : ENNReal) * ((31 : ENNReal) / 32) ^ mrRounds := by
  induction cands generalizing pos with
  | zero => simp [findPrimePure]
  | succ c ih =>
    let E1 : Set (ℕ → Bool) := {ω |
      let raw := randBitsVal ω pos w b 24 (q + 3)
      let cand := raw ||| 1
      2 ^ q ≤ cand ∧ ¬ cand.Prime ∧
      let lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
      testPrimeCandPure ω (pos + 24 * w) w b lp (lp / b + 1) cand mrRounds = true}
    let τ : (ℕ → Bool) → Option (ℕ × Unit) := fun ω =>
      let raw := randBitsVal ω pos w b 24 (q + 3)
      let cand := raw ||| 1
      let pos1 := pos + 24 * w
      if 2 ^ q ≤ cand then
        let lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
        let M := lp / b + 1
        if testPrimeCandPure ω pos1 w b lp M cand mrRounds then none
        else some (pos1 + mrRounds * M * w, ())
      else some (pos1, ())
    let E2 : Set (ℕ → Bool) := {ω | ∃ q' u, τ ω = some (q', u) ∧
      (fun i => ω (q' + i)) ∈
        {ω' | let r := findPrimePure ω' 0 w b q c mrRounds; r.1 ≠ 0 ∧ ¬ r.2.1.Prime}}
    have hsub : {ω | let r := findPrimePure ω pos w b q (c + 1) mrRounds; r.1 ≠ 0 ∧ ¬ r.2.1.Prime} ⊆
        E1 ∪ E2 := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, findPrimePure] at hω
      set raw := randBitsVal ω pos w b 24 (q + 3)
      set cand := raw ||| 1
      by_cases hge : 2 ^ q ≤ cand
      · simp only [hge, ↓reduceIte] at hω
        set lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
        set M := lp / b + 1
        by_cases hok : testPrimeCandPure ω (pos + 24 * w) w b lp M cand mrRounds = true
        · simp only [hok, ↓reduceIte] at hω
          exact Or.inl ⟨hge, hω.2, hok⟩
        · simp only [hok] at hω
          refine Or.inr ⟨pos + 24 * w + mrRounds * M * w, (), ?_, ?_⟩
          · dsimp only [τ]; rw [ite_eq_left hge, ite_eq_right hok]
          · have hsh := (findPrimePure_shift ω (pos + 24 * w + mrRounds * M * w) 0 w b q c mrRounds).1
            rw [add_zero] at hsh
            simp only [Set.mem_ofPred_eq, hsh]; exact hω
      · simp only [hge, ↓reduceIte] at hω
        refine Or.inr ⟨pos + 24 * w, (), ?_, ?_⟩
        · dsimp only [τ]; rw [ite_eq_right hge]
        · have hsh := (findPrimePure_shift ω (pos + 24 * w) 0 w b q c mrRounds).1
          rw [add_zero] at hsh
          simp only [Set.mem_ofPred_eq, hsh]; exact hω
    have hE1_le : coins E1 ≤ ((31 : ENNReal) / 32) ^ mrRounds := by
      let τ1 : (ℕ → Bool) → Option (ℕ × (ℕ × ℕ)) := fun ω =>
        let raw := randBitsVal ω pos w b 24 (q + 3)
        let cand := raw ||| 1
        if 2 ^ q ≤ cand ∧ ¬ cand.Prime then
          let lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
          some (pos + 24 * w, (lp, cand))
        else none
      have hτ1_det : PrefixDetermined τ1 := by
        intro ω₁ ω₂ q' x h1 heq
        dsimp only [τ1] at h1 ⊢
        have hq'_eq : pos + 24 * w = q' := by
          split_ifs at h1 <;> cases h1 <;> rfl
        have hraw : randBitsVal ω₁ pos w b 24 (q + 3) = randBitsVal ω₂ pos w b 24 (q + 3) :=
          randBitsVal_congr hbw fun i _ hi2 => (heq i (by omega)).symm
        rw [← hraw]; exact h1
      have hE1_sub : E1 ⊆ {ω | ∃ q' x, τ1 ω = some (q', x) ∧
          (fun i => ω (q' + i)) ∈
            {ω' | testPrimeCandPure ω' 0 w b x.1 (x.1 / b + 1) x.2 mrRounds = true}} := by
        intro ω ⟨hge, hcomp, hok⟩
        set raw := randBitsVal ω pos w b 24 (q + 3)
        set cand := raw ||| 1
        set lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
        refine ⟨pos + 24 * w, (lp, cand), ?_, ?_⟩
        · dsimp only [τ1]; rw [ite_eq_left ⟨hge, hcomp⟩]
        · simp only [Set.mem_ofPred_eq, testPrimeCandPure_shift, add_zero]; exact hok
      refine le_trans (measure_mono hE1_sub) (coins_fresh_bits_shift τ1 hτ1_det _ fun ω q' x hx => ?_)
      dsimp only [τ1] at hx
      by_cases hcond : 2 ^ q ≤ randBitsVal ω pos w b 24 (q + 3) ||| 1 ∧
          ¬ (randBitsVal ω pos w b 24 (q + 3) ||| 1).Prime
      · rw [ite_eq_left hcond] at hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        rcases hx with ⟨_, rfl⟩
        set raw := randBitsVal ω pos w b 24 (q + 3)
        set cand := raw ||| 1
        have hraw_lt : raw < 2 ^ (q + 3) := randBitsVal_lt_two_pow ..
        have hcand_lt : cand < 2 ^ (q + 3) :=
          Nat.or_lt_two_pow hraw_lt (by
            have : 1 < 2 ^ 12 := by norm_num
            have : 2 ^ 12 ≤ 2 ^ (q + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)
        have hcand_odd : Odd cand := odd_of_or_one raw
        set lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
        have hlp_ge : 2 ≤ lp := by dsimp only [lp]; split_ifs <;> omega
        have hlp_bounds : 2 ^ lp ≤ cand ∧ cand < 2 ^ (lp + 1) := by
          dsimp only [lp]; split_ifs with h1 h2
          · exact ⟨h1, hcand_lt⟩
          · exact ⟨h2, lt_of_not_ge h1⟩
          · exact ⟨hcond.1, lt_of_not_ge h2⟩
        have hlp_le : lp + 1 ≤ (lp / b + 1) * b := by
          have := Nat.lt_mul_div_succ lp (show 0 < b by omega); rw [mul_comm]; omega
        exact coins_testPrimeCandPure_composite_le hb hbw hlp_ge hlp_le hcand_odd hcond.2
          hlp_bounds.1 hlp_bounds.2
      · rw [ite_eq_right hcond] at hx; cases hx
    have hτ_det : PrefixDetermined τ := by
      intro ω₁ ω₂ q' _ h1 heq
      dsimp only [τ] at h1 ⊢
      have hq'_ge : pos + 24 * w ≤ q' := by
        split_ifs at h1 <;> cases h1 <;> omega
      have hraw : randBitsVal ω₁ pos w b 24 (q + 3) = randBitsVal ω₂ pos w b 24 (q + 3) :=
        randBitsVal_congr hbw fun i _ hi2 => (heq i (by omega)).symm
      rw [← hraw]
      by_cases hge : 2 ^ q ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1
      · simp only [hge, ↓reduceIte] at h1 ⊢
        set lp := if 2 ^ (q + 2) ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1 then q + 2
                  else if 2 ^ (q + 1) ≤ randBitsVal ω₁ pos w b 24 (q + 3) ||| 1 then q + 1 else q
        set M := lp / b + 1
        have hq'_ge2 : pos + 24 * w + mrRounds * M * w ≤ q' := by
          split_ifs at h1; cases h1; exact le_rfl
        have htpc : testPrimeCandPure ω₁ (pos + 24 * w) w b lp M
              (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds =
            testPrimeCandPure ω₂ (pos + 24 * w) w b lp M
              (randBitsVal ω₁ pos w b 24 (q + 3) ||| 1) mrRounds :=
          testPrimeCandPure_congr hbw fun i _ hi2 => (heq i (by omega)).symm
        rw [← htpc]; exact h1
      · simp only [hge, ↓reduceIte] at h1 ⊢; exact h1
    have hE2_le : coins E2 ≤ (c : ENNReal) * ((31 : ENNReal) / 32) ^ mrRounds :=
      coins_fresh_bits_shift τ hτ_det _ fun _ _ _ _ => ih (pos := 0)
    calc coins _ ≤ coins (E1 ∪ E2) := measure_mono hsub
      _ ≤ coins E1 + coins E2 := measure_union_le _ _
      _ ≤ ((31 : ENNReal) / 32) ^ mrRounds + (c : ENNReal) * ((31 : ENNReal) / 32) ^ mrRounds :=
          add_le_add hE1_le hE2_le
      _ = ((c + 1 : ℕ) : ENNReal) * ((31 : ENNReal) / 32) ^ mrRounds := by push_cast; ring

/-- **`Bad_prime` bound over `coins`**: for `k ≥ K0`, `findPrimePure` fails or outputs a
composite number with probability at most `401 / k^8`. -/
theorem coins_findPrime_bad_le {pos w k : ℕ}
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w) :
    coins {ω |
      let fp := findPrimePure ω pos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
      fp.1 = 0 ∨ ¬ fp.2.1.Prime} ≤ (401 : ENNReal) / (k : ENNReal) ^ 8 := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hq130 : 130 ≤ dictQ k := dictQ_ge hk
  have hq3 : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt hk
  set q := dictQ k
  have hsub : {ω | let fp := findPrimePure ω pos w (dictBk k) q (dictPrimeCands k) (dictMRRounds k)
        fp.1 = 0 ∨ ¬ fp.2.1.Prime} ⊆
      {ω | (findPrimePure ω pos w (dictBk k) q (dictPrimeCands k) (dictMRRounds k)).1 = 0} ∪
      {ω | let fp := findPrimePure ω pos w (dictBk k) q (dictPrimeCands k) (dictMRRounds k)
           fp.1 ≠ 0 ∧ ¬ fp.2.1.Prime} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases hω with h0 | hnp
    · exact Or.inl h0
    · by_cases h0 : (findPrimePure ω pos w (dictBk k) q (dictPrimeCands k) (dictMRRounds k)).1 = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, hnp⟩
  have h1 := coins_findPrimePure_zero_le (pos := pos) (w := w) (b := dictBk k) (q := q)
    (cands := dictPrimeCands k) (mrRounds := dictMRRounds k) (by omega) hbkw (by omega) (by omega)
  have h2 := coins_findPrimePure_composite_le (pos := pos) (w := w) (b := dictBk k) (q := q)
    (cands := dictPrimeCands k) (mrRounds := dictMRRounds k) (by omega) hbkw (by omega)
  have hcard_ge := card_primesInBand_ge (q := q) (by omega)
  have h5q_le : 5 * q ≤ 2 ^ q := by
    have haux : ∀ n ≥ 12, 5 * n ≤ 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ']; omega
    exact haux q (by omega)
  have h5q_card : 2 ^ (q + 2) ≤ 5 * q * (primesInBand q).card := by
    have hdiv : 2 ^ q ≤ q * (2 ^ q / q) + q := by
      have := Nat.div_add_mod (2 ^ q) q
      have := Nat.mod_lt (2 ^ q) (show 0 < q by omega)
      omega
    have hmul : 5 * q * (2 ^ q / q) ≤ 5 * q * (primesInBand q).card :=
      Nat.mul_le_mul_left (5 * q) hcard_ge
    have hpow : 2 ^ (q + 2) = 4 * 2 ^ q := by rw [pow_add]; ring
    nlinarith
  have hcard_le_pow : (primesInBand q).card ≤ 2 ^ (q + 2) := by
    have hsub_odd : primesInBand q ⊆ (Finset.range (2 ^ (q + 2))).image (fun m => 2 * m + 1) := by
      intro p hp
      obtain ⟨hp_ge, hp_lt, hp_pr⟩ := mem_primesInBand_iff.mp hp
      have hp_odd : Odd p := hp_pr.odd_of_ne_two (by
        have : 2 ^ 12 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega); omega)
      rcases hp_odd with ⟨u, rfl⟩
      rw [Finset.mem_image]
      refine ⟨u, Finset.mem_range.mpr ?_, rfl⟩
      have : 2 ^ (q + 3) = 2 * 2 ^ (q + 2) := by rw [pow_succ']
      omega
    calc (primesInBand q).card
        ≤ ((Finset.range (2 ^ (q + 2))).image (fun m => 2 * m + 1)).card := Finset.card_le_card hsub_odd
      _ ≤ (Finset.range (2 ^ (q + 2))).card := Finset.card_image_le
      _ = 2 ^ (q + 2) := Finset.card_range _
  have hreal_bound :
      (((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ℝ) / ((2 ^ (q + 2) : ℕ) : ℝ)) ^ dictPrimeCands k +
        (dictPrimeCands k : ℝ) * (31 / 32 : ℝ) ^ dictMRRounds k ≤
      (401 : ℝ) / ((k : ℝ) ^ 8) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hpow_pos : (0 : ℝ) < ((2 ^ (q + 2) : ℕ) : ℝ) := by positivity
    have hbase : ((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ℝ) / ((2 ^ (q + 2) : ℕ) : ℝ) ≤
        1 - 1 / (5 * (q : ℝ)) := by
      rw [Nat.cast_sub hcard_le_pow, sub_div, div_self hpow_pos.ne']
      have h5q_r : ((2 ^ (q + 2) : ℕ) : ℝ) ≤ 5 * (q : ℝ) * ((primesInBand q).card : ℝ) := by
        have h' : ((2 ^ (q + 2) : ℕ) : ℝ) ≤ ((5 * q * (primesInBand q).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr h5q_card
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
      have h1 : 1 / (5 * (q : ℝ)) ≤ ((primesInBand q).card : ℝ) / ((2 ^ (q + 2) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hpow_pos, one_mul]
        linarith
      linarith
    have hterm1 : (((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ℝ) / ((2 ^ (q + 2) : ℕ) : ℝ)) ^
        dictPrimeCands k ≤ 1 / ((k : ℝ) ^ 8) := by
      have hexp8 : Real.exp (-8 * ((dictLogK k + 1 : ℕ) : ℝ)) ≤ 1 / ((k : ℝ) ^ 8) := by
        have hk_lt : (k : ℝ) < (2 : ℝ) ^ (dictLogK k + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        have hk_le_e : (k : ℝ) ≤ Real.exp ((dictLogK k + 1 : ℕ) : ℝ) := by
          calc (k : ℝ) ≤ (2 : ℝ) ^ (dictLogK k + 1) := hk_lt.le
            _ ≤ (Real.exp 1) ^ (dictLogK k + 1) := pow_le_pow_left₀ (by norm_num) h2e _
            _ = Real.exp (((dictLogK k + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
            _ = Real.exp ((dictLogK k + 1 : ℕ) : ℝ) := by ring_nf
        have hk8_le : (k : ℝ) ^ 8 ≤ Real.exp (8 * ((dictLogK k + 1 : ℕ) : ℝ)) := by
          calc (k : ℝ) ^ 8 ≤ (Real.exp ((dictLogK k + 1 : ℕ) : ℝ)) ^ 8 :=
                pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_e 8
            _ = Real.exp (8 * ((dictLogK k + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_nat_mul]; push_cast; ring_nf
        rw [le_div_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < k)) 8)]
        calc Real.exp (-8 * ((dictLogK k + 1 : ℕ) : ℝ)) * (k : ℝ) ^ 8
            ≤ Real.exp (-8 * ((dictLogK k + 1 : ℕ) : ℝ)) * Real.exp (8 * ((dictLogK k + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hk8_le (Real.exp_pos _).le
          _ = Real.exp 0 := by rw [← Real.exp_add]; ring_nf
          _ = 1 := Real.exp_zero
      have harg : -(dictPrimeCands k : ℝ) * (1 / (5 * (q : ℝ))) = -8 * ((dictLogK k + 1 : ℕ) : ℝ) := by
        have hpc : (dictPrimeCands k : ℝ) = 40 * (q : ℝ) * ((dictLogK k + 1 : ℕ) : ℝ) := by
          unfold dictPrimeCands; push_cast; rfl
        rw [hpc]; field_simp; ring
      calc _ ≤ (1 - 1 / (5 * (q : ℝ))) ^ dictPrimeCands k :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ Real.exp (-(dictPrimeCands k : ℝ) * (1 / (5 * (q : ℝ)))) :=
            one_sub_pow_le_exp (by positivity) (by
              rw [div_le_one (by positivity)]; linarith [show (130 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq130]) _
        _ = Real.exp (-8 * ((dictLogK k + 1 : ℕ) : ℝ)) := by rw [harg]
        _ ≤ 1 / ((k : ℝ) ^ 8) := hexp8
    have hterm2 : (dictPrimeCands k : ℝ) * (31 / 32 : ℝ) ^ dictMRRounds k ≤ 400 / ((k : ℝ) ^ 8) := by
      have h10 : (31 / 32 : ℝ) ^ dictMRRounds k ≤ 1 / ((k : ℝ) ^ 10) := by
        calc (31 / 32 : ℝ) ^ dictMRRounds k = (1 - 1 / 32 : ℝ) ^ dictMRRounds k := by norm_num
          _ ≤ Real.exp (-(dictMRRounds k : ℝ) * (1 / 32 : ℝ)) :=
              one_sub_pow_le_exp (by norm_num) (by norm_num) _
          _ = Real.exp (-10 * ((dictLogK k + 1 : ℕ) : ℝ)) := by
              congr 1; simp only [dictMRRounds]; push_cast; ring
          _ ≤ 1 / ((k : ℝ) ^ 10) := exp_neg_ten_logk_le hk1
      have hlog_le : dictLogK k + 1 ≤ k := by
        have hpow : 2 ^ dictLogK k ≤ k := Nat.pow_log_le_self 2 (by omega)
        have hlin : ∀ n, n + 1 ≤ 2 ^ n := fun n => by
          induction n with | zero => norm_num | succ n ih => rw [pow_succ]; omega
        exact le_trans (hlin (dictLogK k)) hpow
      have htc_le : (dictPrimeCands k : ℝ) ≤ 400 * (k : ℝ) ^ 2 := by
        have hnat : dictPrimeCands k ≤ 400 * k ^ 2 := by
          have hsq : (dictLogK k + 1) * (dictLogK k + 1) ≤ k * k := Nat.mul_le_mul hlog_le hlog_le
          calc dictPrimeCands k = 400 * ((dictLogK k + 1) * (dictLogK k + 1)) := by
                unfold dictPrimeCands dictQ; ring
            _ ≤ 400 * (k * k) := Nat.mul_le_mul_left 400 hsq
            _ = 400 * k ^ 2 := by ring
        exact_mod_cast hnat
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      calc (dictPrimeCands k : ℝ) * (31 / 32 : ℝ) ^ dictMRRounds k
          ≤ (400 * (k : ℝ) ^ 2) * (1 / ((k : ℝ) ^ 10)) := by gcongr
        _ = 400 / ((k : ℝ) ^ 8) := by
            rw [show (k : ℝ) ^ 10 = (k : ℝ) ^ 2 * (k : ℝ) ^ 8 by ring]; field_simp
    calc _ ≤ 1 / ((k : ℝ) ^ 8) + 400 / ((k : ℝ) ^ 8) := add_le_add hterm1 hterm2
      _ = (401 : ℝ) / ((k : ℝ) ^ 8) := by ring
  have hlhs_eq :
      ((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ENNReal) ^ dictPrimeCands k /
        (2 ^ (q + 2) : ENNReal) ^ dictPrimeCands k +
      (dictPrimeCands k : ENNReal) * ((31 : ENNReal) / 32) ^ dictMRRounds k =
      ENNReal.ofReal ((((2 ^ (q + 2) - (primesInBand q).card : ℕ) : ℝ) / ((2 ^ (q + 2) : ℕ) : ℝ)) ^
        dictPrimeCands k + (dictPrimeCands k : ℝ) * (31 / 32 : ℝ) ^ dictMRRounds k) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; push_cast; rfl
    · norm_num
  have hrhs_eq : (401 : ENNReal) / (k : ENNReal) ^ 8 = ENNReal.ofReal ((401 : ℝ) / ((k : ℝ) ^ 8)) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos (by exact_mod_cast (by omega : 0 < k)) 8),
        ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    norm_num
  calc coins _ ≤ coins _ + coins _ := le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ _ := add_le_add h1 h2
    _ = ENNReal.ofReal _ := hlhs_eq
    _ ≤ ENNReal.ofReal ((401 : ℝ) / ((k : ℝ) ^ 8)) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = (401 : ENNReal) / (k : ENNReal) ^ 8 := hrhs_eq.symm

/-! ### 4. Sub-uniformity of `samplePolyCoeffsPure` and `Bad_h` -/

theorem samplePolyCoeffPure_pos (ω : ℕ → Bool) (pos w b logp M P trials : ℕ) :
    (samplePolyCoeffPure ω pos w b logp M P trials).2.2 = pos + trials * M * w := by
  induction trials generalizing pos with
  | zero => simp [samplePolyCoeffPure]
  | succ t ih =>
    simp only [samplePolyCoeffPure]
    split_ifs
    · rfl
    · rw [ih]; ring

theorem samplePolyCoeffPure_congr {ω₁ ω₂ : ℕ → Bool} {pos w b logp M P trials : ℕ} (hbw : b ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + trials * M * w → ω₁ i = ω₂ i) :
    samplePolyCoeffPure ω₁ pos w b logp M P trials =
      samplePolyCoeffPure ω₂ pos w b logp M P trials := by
  induction trials generalizing pos with
  | zero => rfl
  | succ t ih =>
    simp only [samplePolyCoeffPure]
    have h1 : randBitsVal ω₁ pos w b M (logp + 1) = randBitsVal ω₂ pos w b M (logp + 1) :=
      randBitsVal_congr hbw fun i hi1 hi2 => h i hi1 (by nlinarith)
    have h2 : samplePolyCoeffPure ω₁ (pos + M * w) w b logp M P t =
        samplePolyCoeffPure ω₂ (pos + M * w) w b logp M P t :=
      ih fun i hi1 hi2 => h i (by omega) (by nlinarith)
    rw [h1, h2]

theorem samplePolyCoeffsPure_pos (ω : ℕ → Bool) (pos w b logp M P trials d : ℕ) :
    (samplePolyCoeffsPure ω pos w b logp M P trials d).2.2 = pos + d * trials * M * w := by
  induction d generalizing pos with
  | zero => simp [samplePolyCoeffsPure]
  | succ d ih =>
    simp only [samplePolyCoeffsPure]
    rw [samplePolyCoeffPure_pos, ih]; ring

theorem samplePolyCoeffsPure_length (ω : ℕ → Bool) (pos w b logp M P trials d : ℕ) :
    (samplePolyCoeffsPure ω pos w b logp M P trials d).2.1.length = d := by
  induction d generalizing pos with
  | zero => simp [samplePolyCoeffsPure]
  | succ d ih =>
    simp only [samplePolyCoeffsPure, List.length_cons, ih]

theorem samplePolyCoeffsPure_congr {ω₁ ω₂ : ℕ → Bool} {pos w b logp M P trials d : ℕ} (hbw : b ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + d * trials * M * w → ω₁ i = ω₂ i) :
    samplePolyCoeffsPure ω₁ pos w b logp M P trials d =
      samplePolyCoeffsPure ω₂ pos w b logp M P trials d := by
  induction d generalizing pos with
  | zero => rfl
  | succ d ih =>
    simp only [samplePolyCoeffsPure]
    have h1 : samplePolyCoeffPure ω₁ pos w b logp M P trials =
        samplePolyCoeffPure ω₂ pos w b logp M P trials :=
      samplePolyCoeffPure_congr hbw fun i hi1 hi2 => h i hi1 (by nlinarith)
    rw [h1, samplePolyCoeffPure_pos]
    have h2 : samplePolyCoeffsPure ω₁ (pos + trials * M * w) w b logp M P trials d =
        samplePolyCoeffsPure ω₂ (pos + trials * M * w) w b logp M P trials d :=
      ih fun i hi1 hi2 => h i (by omega) (by nlinarith)
    rw [h2]

theorem samplePolyCoeffPure_shift (ω : ℕ → Bool) (q pos w b logp M P trials : ℕ) :
    let r := samplePolyCoeffPure ω (q + pos) w b logp M P trials
    samplePolyCoeffPure (fun i => ω (q + i)) pos w b logp M P trials = (r.1, r.2.1, r.2.2 - q) := by
  induction trials generalizing pos with
  | zero => simp [samplePolyCoeffPure]
  | succ t ih =>
    simp only [samplePolyCoeffPure, randBitsVal_shift]
    split_ifs
    · simp; omega
    · have hih := ih (pos + M * w)
      rw [show q + (pos + M * w) = q + pos + M * w by omega] at hih
      exact hih

theorem samplePolyCoeffsPure_shift (ω : ℕ → Bool) (q pos w b logp M P trials d : ℕ) :
    let r := samplePolyCoeffsPure ω (q + pos) w b logp M P trials d
    samplePolyCoeffsPure (fun i => ω (q + i)) pos w b logp M P trials d = (r.1, r.2.1, r.2.2 - q) := by
  induction d generalizing pos with
  | zero => simp [samplePolyCoeffsPure]
  | succ d ih =>
    simp only [samplePolyCoeffsPure]
    have h1 := samplePolyCoeffPure_shift ω q pos w b logp M P trials
    dsimp only at h1
    rw [h1, samplePolyCoeffPure_pos]
    have hpos : q + pos + trials * M * w - q = pos + trials * M * w := by omega
    rw [hpos]
    have h2 := ih (pos + trials * M * w)
    rw [show q + (pos + trials * M * w) = q + pos + trials * M * w by omega] at h2
    dsimp only at h2 ⊢
    rw [h2]

/-- Failure probability of one coefficient `samplePolyCoeffPure`: at most `(1 / 2) ^ trials`
when `2 ^ logp ≤ P`. -/
theorem coins_samplePolyCoeffPure_fail_le {pos w b logp M P trials : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hlp : logp + 1 ≤ M * b) (hPlo : 2 ^ logp ≤ P) :
    coins {ω | (samplePolyCoeffPure ω pos w b logp M P trials).1 = false} ≤
      ((1 : ENNReal) / 2) ^ trials := by
  induction trials generalizing pos with
  | zero => simp [samplePolyCoeffPure]
  | succ t ih =>
    have hsplit : {ω | (samplePolyCoeffPure ω pos w b logp M P (t + 1)).1 = false} =
        {ω | P ≤ randBitsVal ω pos w b M (logp + 1)} ∩
        {ω | (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).1 = false} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, samplePolyCoeffPure]
      split_ifs with hlt <;> simp <;> omega
    rw [hsplit]
    have hdep1 : DependsOn (· ∈ {ω | P ≤ randBitsVal ω pos w b M (logp + 1)}) {i | i < pos + M * w} := by
      intro ω₁ ω₂ heq
      have hrv := randBitsVal_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := b)
        (n := M) (bits := logp + 1) hbw fun i _ hi2 => heq i hi2
      show (P ≤ randBitsVal ω₁ pos w b M (logp + 1)) = (P ≤ randBitsVal ω₂ pos w b M (logp + 1))
      rw [hrv]
    have hdep2 : DependsOn (· ∈ {ω | (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).1 = false})
        {i | pos + M * w ≤ i} := by
      intro ω₁ ω₂ heq
      have hs := samplePolyCoeffPure_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + M * w) (w := w)
        (b := b) (logp := logp) (M := M) (P := P) (trials := t) hbw fun i hi1 _ => heq i hi1
      show ((samplePolyCoeffPure ω₁ (pos + M * w) w b logp M P t).1 = false) =
           ((samplePolyCoeffPure ω₂ (pos + M * w) w b logp M P t).1 = false)
      rw [hs]
    rw [coins_inter_eq_mul_lt_ge (pos + M * w) hdep1 hdep2]
    set S := (Finset.range (2 ^ (logp + 1))).filter fun v => P ≤ v
    have hsub : {ω | P ≤ randBitsVal ω pos w b M (logp + 1)} ⊆
        {ω | randBitsVal ω pos w b M (logp + 1) ∈ S} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_range]
      exact ⟨randBitsVal_lt_two_pow .., hω⟩
    have hS_le : 2 * S.card ≤ 2 ^ (logp + 1) := by
      have hsub2 : S ⊆ Finset.Ico (2 ^ logp) (2 ^ (logp + 1)) := by
        intro v hv
        simp only [S, Finset.mem_filter, Finset.mem_range] at hv
        simp only [Finset.mem_Ico]; omega
      have hc := Finset.card_le_card hsub2
      rw [Nat.card_Ico, pow_succ'] at hc; omega
    have hfirst : coins {ω | P ≤ randBitsVal ω pos w b M (logp + 1)} ≤ (1 : ENNReal) / 2 := by
      calc coins _ ≤ coins {ω | randBitsVal ω pos w b M (logp + 1) ∈ S} := measure_mono hsub
        _ = (S.card : ENNReal) * (2 ^ (logp + 1) : ENNReal)⁻¹ :=
            coins_randBitsVal_mem hb hbw hlp S fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        _ = (S.card : ENNReal) / (2 ^ (logp + 1) : ENNReal) := (div_eq_mul_inv _ _).symm
        _ ≤ (1 : ENNReal) / 2 := by
            rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
                  (Or.inl (ENNReal.pow_ne_top (by norm_num))),
                div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
                ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            exact_mod_cast (by simpa [one_mul, mul_comm] using hS_le)
    calc coins _ * coins _ ≤ ((1 : ENNReal) / 2) * ((1 : ENNReal) / 2) ^ t :=
          mul_le_mul' hfirst (ih (pos := pos + M * w))
      _ = ((1 : ENNReal) / 2) ^ (t + 1) := by rw [pow_succ']

/-- Sub-uniformity of one accepted coefficient `samplePolyCoeffPure`: for every `y < P`,
`coins {ω | ok = true ∧ val = y} ≤ 1 / P`. -/
theorem coins_samplePolyCoeffPure_val_le {pos w b logp M P trials y : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hlp : logp + 1 ≤ M * b)
    (hP_pos : 0 < P) (hPhi : P < 2 ^ (logp + 1)) (hy : y < P) :
    coins {ω | (samplePolyCoeffPure ω pos w b logp M P trials).1 = true ∧
               (samplePolyCoeffPure ω pos w b logp M P trials).2.1 = y} ≤
      (1 : ENNReal) / (P : ENNReal) := by
  induction trials generalizing pos with
  | zero => simp [samplePolyCoeffPure]
  | succ t ih =>
    have hsplit :
        {ω | (samplePolyCoeffPure ω pos w b logp M P (t + 1)).1 = true ∧
             (samplePolyCoeffPure ω pos w b logp M P (t + 1)).2.1 = y} ⊆
        {ω | randBitsVal ω pos w b M (logp + 1) = y} ∪
        ({ω | P ≤ randBitsVal ω pos w b M (logp + 1)} ∩
         {ω | (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).1 = true ∧
              (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).2.1 = y}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, samplePolyCoeffPure] at hω
      by_cases hlt : randBitsVal ω pos w b M (logp + 1) < P
      · simp only [hlt, ↓reduceIte] at hω; exact Or.inl hω.2
      · simp only [hlt, ↓reduceIte] at hω; exact Or.inr ⟨le_of_not_gt hlt, hω⟩
    have hdep1 : DependsOn (· ∈ {ω | P ≤ randBitsVal ω pos w b M (logp + 1)}) {i | i < pos + M * w} := by
      intro ω₁ ω₂ heq
      have hrv := randBitsVal_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := b)
        (n := M) (bits := logp + 1) hbw fun i _ hi2 => heq i hi2
      show (P ≤ randBitsVal ω₁ pos w b M (logp + 1)) = (P ≤ randBitsVal ω₂ pos w b M (logp + 1))
      rw [hrv]
    have hdep2 : DependsOn (· ∈ {ω | (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).1 = true ∧
        (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).2.1 = y}) {i | pos + M * w ≤ i} := by
      intro ω₁ ω₂ heq
      have hs := samplePolyCoeffPure_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + M * w) (w := w)
        (b := b) (logp := logp) (M := M) (P := P) (trials := t) hbw fun i hi1 _ => heq i hi1
      show ((samplePolyCoeffPure ω₁ (pos + M * w) w b logp M P t).1 = true ∧
            (samplePolyCoeffPure ω₁ (pos + M * w) w b logp M P t).2.1 = y) =
           ((samplePolyCoeffPure ω₂ (pos + M * w) w b logp M P t).1 = true ∧
            (samplePolyCoeffPure ω₂ (pos + M * w) w b logp M P t).2.1 = y)
      rw [hs]
    set B := 2 ^ (logp + 1)
    have hB_cast : (B : ENNReal) = (2 ^ (logp + 1) : ENNReal) := by
      unfold B; push_cast; rfl
    have hrej : coins {ω | P ≤ randBitsVal ω pos w b M (logp + 1)} =
        ((B - P : ℕ) : ENNReal) / (B : ENNReal) := by
      set S := Finset.Ico P B
      have hset : {ω | P ≤ randBitsVal ω pos w b M (logp + 1)} =
          {ω | randBitsVal ω pos w b M (logp + 1) ∈ S} := by
        ext ω
        have hlt : randBitsVal ω pos w b M (logp + 1) < B := randBitsVal_lt_two_pow ..
        simp [S, hlt]
      rw [hset, coins_randBitsVal_mem hb hbw hlp S fun v hv => (Finset.mem_Ico.mp hv).2, Nat.card_Ico,
          ← div_eq_mul_inv, hB_cast]
    have hhit : coins {ω | randBitsVal ω pos w b M (logp + 1) = y} = (1 : ENNReal) / (B : ENNReal) := by
      rw [coins_randBitsVal_eq hb hbw hlp (lt_trans hy hPhi), one_div, hB_cast]
    have hP_ne : (P : ENNReal) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
    have hB_ne : (B : ENNReal) ≠ 0 := by exact_mod_cast (show B ≠ 0 by positivity)
    calc coins _ ≤ coins {ω | randBitsVal ω pos w b M (logp + 1) = y} +
            coins ({ω | P ≤ randBitsVal ω pos w b M (logp + 1)} ∩
              {ω | (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).1 = true ∧
                   (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).2.1 = y}) :=
          le_trans (measure_mono hsplit) (measure_union_le _ _)
      _ = (1 : ENNReal) / (B : ENNReal) +
            (((B - P : ℕ) : ENNReal) / (B : ENNReal)) *
              coins {ω | (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).1 = true ∧
                         (samplePolyCoeffPure ω (pos + M * w) w b logp M P t).2.1 = y} := by
          rw [coins_inter_eq_mul_lt_ge (pos + M * w) hdep1 hdep2, hhit, hrej]
      _ ≤ (1 : ENNReal) / (B : ENNReal) +
            (((B - P : ℕ) : ENNReal) / (B : ENNReal)) * ((1 : ENNReal) / (P : ENNReal)) := by
          gcongr; exact ih (pos := pos + M * w)
      _ = (1 : ENNReal) / (P : ENNReal) := by
          rw [ennreal_div_mul_div _ _ _ _ (Or.inl hB_ne) (Or.inl (ENNReal.natCast_ne_top B)),
              mul_one,
              show (1 : ENNReal) / (B : ENNReal) = (P : ENNReal) / ((B : ENNReal) * (P : ENNReal)) by
                rw [← ENNReal.mul_div_mul_right 1 (B : ENNReal) hP_ne (ENNReal.natCast_ne_top P), one_mul],
              ← ENNReal.add_div,
              show (P : ENNReal) + ((B - P : ℕ) : ENNReal) = (B : ENNReal) by
                norm_cast; omega,
              show (B : ENNReal) / ((B : ENNReal) * (P : ENNReal)) = (1 : ENNReal) / (P : ENNReal) by
                rw [← ENNReal.mul_div_mul_left 1 (P : ENNReal) hB_ne (ENNReal.natCast_ne_top B), mul_one]]

/-- Sub-uniformity of `d` sequentially sampled coefficients `samplePolyCoeffsPure`. -/
theorem coins_samplePolyCoeffsPure_vec_le {pos w b logp M P trials d : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hlp : logp + 1 ≤ M * b)
    (hP_pos : 0 < P) (hPhi : P < 2 ^ (logp + 1)) (f : Fin d → ZMod P) :
    coins {ω | (samplePolyCoeffsPure ω pos w b logp M P trials d).1 = true ∧
               (fun i : Fin d => ((samplePolyCoeffsPure ω pos w b logp M P trials d).2.1.getD i.1 0 : ZMod P)) = f} ≤
      (1 : ENNReal) / (P : ENNReal) ^ d := by
  have : NeZero P := ⟨by omega⟩
  induction d generalizing pos with
  | zero => simp [samplePolyCoeffsPure]; exact prob_le_one
  | succ d ih =>
    set y0 : ℕ := (f 0).val
    have hy0 : y0 < P := ZMod.val_lt (f 0)
    let fTail : Fin d → ZMod P := fun i => f i.succ
    have hsub :
        {ω | (samplePolyCoeffsPure ω pos w b logp M P trials (d + 1)).1 = true ∧
             (fun i : Fin (d + 1) =>
               ((samplePolyCoeffsPure ω pos w b logp M P trials (d + 1)).2.1.getD i.1 0 : ZMod P)) = f} ⊆
        {ω | (samplePolyCoeffPure ω pos w b logp M P trials).1 = true ∧
             (samplePolyCoeffPure ω pos w b logp M P trials).2.1 = y0} ∩
        {ω | (samplePolyCoeffsPure ω (pos + trials * M * w) w b logp M P trials d).1 = true ∧
             (fun i : Fin d => ((samplePolyCoeffsPure ω (pos + trials * M * w) w b logp M P trials d).2.1.getD i.1 0 : ZMod P)) = fTail} := by
      intro ω ⟨hok, hvec⟩
      simp only [samplePolyCoeffsPure, Bool.and_eq_true, samplePolyCoeffPure_pos] at hok hvec
      have hlt_v : (samplePolyCoeffPure ω pos w b logp M P trials).2.1 < P := by
        have haux : ∀ t p, (samplePolyCoeffPure ω p w b logp M P t).1 = true →
            (samplePolyCoeffPure ω p w b logp M P t).2.1 < P := by
          intro t
          induction t with
          | zero => intro p h; simp [samplePolyCoeffPure] at h
          | succ t iht =>
            intro p h; simp only [samplePolyCoeffPure] at h ⊢
            split_ifs at h ⊢ with hlt
            · exact hlt
            · exact iht _ h
        exact haux trials pos hok.1
      have h0 : ((samplePolyCoeffPure ω pos w b logp M P trials).2.1 : ZMod P) = f 0 := by
        have := congrFun hvec 0; simpa using this
      have hv_eq : (samplePolyCoeffPure ω pos w b logp M P trials).2.1 = y0 := by
        have := congrArg ZMod.val h0
        rwa [ZMod.val_natCast_of_lt hlt_v] at this
      refine ⟨⟨hok.1, hv_eq⟩, hok.2, ?_⟩
      funext i
      have := congrFun hvec i.succ
      simpa [fTail] using this
    have hdep1 : DependsOn (· ∈ {ω | (samplePolyCoeffPure ω pos w b logp M P trials).1 = true ∧
        (samplePolyCoeffPure ω pos w b logp M P trials).2.1 = y0}) {i | i < pos + trials * M * w} := by
      intro ω₁ ω₂ heq
      have hs := samplePolyCoeffPure_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := b)
        (logp := logp) (M := M) (P := P) (trials := trials) hbw fun i _ hi2 => heq i hi2
      show ((samplePolyCoeffPure ω₁ pos w b logp M P trials).1 = true ∧
            (samplePolyCoeffPure ω₁ pos w b logp M P trials).2.1 = y0) =
           ((samplePolyCoeffPure ω₂ pos w b logp M P trials).1 = true ∧
            (samplePolyCoeffPure ω₂ pos w b logp M P trials).2.1 = y0)
      rw [hs]
    have hdep2 : DependsOn (· ∈ {ω |
        (samplePolyCoeffsPure ω (pos + trials * M * w) w b logp M P trials d).1 = true ∧
        (fun i : Fin d => ((samplePolyCoeffsPure ω (pos + trials * M * w) w b logp M P trials d).2.1.getD i.1 0 : ZMod P)) = fTail})
        {i | pos + trials * M * w ≤ i} := by
      intro ω₁ ω₂ heq
      have hs := samplePolyCoeffsPure_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + trials * M * w)
        (w := w) (b := b) (logp := logp) (M := M) (P := P) (trials := trials) (d := d)
        hbw fun i hi1 _ => heq i hi1
      show ((samplePolyCoeffsPure ω₁ (pos + trials * M * w) w b logp M P trials d).1 = true ∧ _) =
           ((samplePolyCoeffsPure ω₂ (pos + trials * M * w) w b logp M P trials d).1 = true ∧ _)
      rw [hs]
    have hP_ne : (P : ENNReal) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
    calc coins _ ≤ coins (_ ∩ _) := measure_mono hsub
      _ = coins _ * coins _ := coins_inter_eq_mul_lt_ge (pos + trials * M * w) hdep1 hdep2
      _ ≤ ((1 : ENNReal) / (P : ENNReal)) * ((1 : ENNReal) / (P : ENNReal) ^ d) :=
          mul_le_mul' (coins_samplePolyCoeffPure_val_le hb hbw hlp hP_pos hPhi hy0)
            (ih fTail (pos := pos + trials * M * w))
      _ = (1 : ENNReal) / (P : ENNReal) ^ (d + 1) := by
          rw [ennreal_div_mul_div _ _ _ _ (Or.inl hP_ne) (Or.inl (ENNReal.natCast_ne_top P)),
              one_mul, pow_succ']

/-- Failure probability of `samplePolyCoeffsPure`: at most `d * (1 / 2) ^ trials`. -/
theorem coins_samplePolyCoeffsPure_fail_le {pos w b logp M P trials d : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hlp : logp + 1 ≤ M * b) (hPlo : 2 ^ logp ≤ P) :
    coins {ω | (samplePolyCoeffsPure ω pos w b logp M P trials d).1 = false} ≤
      (d : ENNReal) * ((1 : ENNReal) / 2) ^ trials := by
  induction d generalizing pos with
  | zero => simp [samplePolyCoeffsPure]
  | succ d ih =>
    have hsub : {ω | (samplePolyCoeffsPure ω pos w b logp M P trials (d + 1)).1 = false} ⊆
        {ω | (samplePolyCoeffPure ω pos w b logp M P trials).1 = false} ∪
        {ω | (samplePolyCoeffsPure ω (pos + trials * M * w) w b logp M P trials d).1 = false} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, samplePolyCoeffsPure, Bool.and_eq_false_iff,
        samplePolyCoeffPure_pos] at hω
      exact hω
    calc coins _ ≤ coins _ + coins _ := le_trans (measure_mono hsub) (measure_union_le _ _)
      _ ≤ ((1 : ENNReal) / 2) ^ trials + (d : ENNReal) * ((1 : ENNReal) / 2) ^ trials :=
          add_le_add (coins_samplePolyCoeffPure_fail_le hb hbw hlp hPlo)
            (ih (pos := pos + trials * M * w))
      _ = ((d + 1 : ℕ) : ENNReal) * ((1 : ENNReal) / 2) ^ trials := by push_cast; ring

/-- **Master sub-uniformity bound for `samplePolyCoeffsPure`**: for any finite bad set
`Bad : Finset (Fin d → ZMod P)`,
`coins {ω | ok = false ∨ coeffVec ∈ Bad} ≤ d * (1/2)^trials + Bad.card / P^d`. -/
theorem coins_samplePolyCoeffs_subuniform {pos w b logp M P trials d : ℕ}
    (hb : 1 ≤ b) (hbw : b ≤ w) (hlp : logp + 1 ≤ M * b)
    (hPlo : 2 ^ logp ≤ P) (hPhi : P < 2 ^ (logp + 1))
    (Bad : Finset (Fin d → ZMod P)) :
    coins {ω |
      let r := samplePolyCoeffsPure ω pos w b logp M P trials d
      r.1 = false ∨ (fun i : Fin d => (r.2.1.getD i.1 0 : ZMod P)) ∈ Bad} ≤
      (d : ENNReal) * ((1 : ENNReal) / 2) ^ trials +
        (Bad.card : ENNReal) / (P : ENNReal) ^ d := by
  have hP_pos : 0 < P := lt_of_lt_of_le (Nat.two_pow_pos _) hPlo
  have hsub : {ω | let r := samplePolyCoeffsPure ω pos w b logp M P trials d
        r.1 = false ∨ (fun i : Fin d => (r.2.1.getD i.1 0 : ZMod P)) ∈ Bad} ⊆
      {ω | (samplePolyCoeffsPure ω pos w b logp M P trials d).1 = false} ∪
      ⋃ f ∈ Bad, {ω | (samplePolyCoeffsPure ω pos w b logp M P trials d).1 = true ∧
        (fun i : Fin d => ((samplePolyCoeffsPure ω pos w b logp M P trials d).2.1.getD i.1 0 : ZMod P)) = f} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    rcases hω with hf | hmem
    · exact Or.inl hf
    · cases hok : (samplePolyCoeffsPure ω pos w b logp M P trials d).1
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hmem, rfl, rfl⟩
  have hbad_le : coins (⋃ f ∈ Bad,
      {ω | (samplePolyCoeffsPure ω pos w b logp M P trials d).1 = true ∧
        (fun i : Fin d => ((samplePolyCoeffsPure ω pos w b logp M P trials d).2.1.getD i.1 0 : ZMod P)) = f}) ≤
      (Bad.card : ENNReal) / (P : ENNReal) ^ d := by
    calc coins _ ≤ ∑ f ∈ Bad, coins {ω |
            (samplePolyCoeffsPure ω pos w b logp M P trials d).1 = true ∧
            (fun i : Fin d => ((samplePolyCoeffsPure ω pos w b logp M P trials d).2.1.getD i.1 0 : ZMod P)) = f} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _f ∈ Bad, ((1 : ENNReal) / (P : ENNReal) ^ d) :=
          Finset.sum_le_sum fun f _ => coins_samplePolyCoeffsPure_vec_le hb hbw hlp hP_pos hPhi f
      _ = (Bad.card : ENNReal) / (P : ENNReal) ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  calc coins _ ≤ coins _ + coins _ := le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ (d : ENNReal) * ((1 : ENNReal) / 2) ^ trials +
          (Bad.card : ENNReal) / (P : ENNReal) ^ d :=
        add_le_add (coins_samplePolyCoeffsPure_fail_le hb hbw hlp hPlo) hbad_le

/-- Helper: `(d : ENNReal) * (1 / 2) ^ dictCoeffTrials k ≤ d / k ^ 8`. -/
theorem ennreal_coeffSample_fail_le {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (d : ENNReal) * ((1 : ENNReal) / 2) ^ dictCoeffTrials k ≤
      (d : ENNReal) / (k : ENNReal) ^ 8 := by
  have h12_78 : (1 / 2 : ℝ) ^ dictCoeffTrials k ≤ (7 / 8 : ℝ) ^ dictCoeffTrials k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcf := coeffSample_fail_prob_le hk d
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk8_le : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ 10 := by
    calc (k : ℝ) ^ 8 = (k : ℝ) ^ 8 * 1 := by ring
      _ ≤ (k : ℝ) ^ 8 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hk_r) (by positivity)
      _ = (k : ℝ) ^ 10 := by ring
  have hreal : (d : ℝ) * (1 / 2 : ℝ) ^ dictCoeffTrials k ≤ (d : ℝ) / ((k : ℝ) ^ 8) := by
    calc (d : ℝ) * (1 / 2 : ℝ) ^ dictCoeffTrials k
        ≤ (d : ℝ) * (7 / 8 : ℝ) ^ dictCoeffTrials k := by gcongr
      _ ≤ (d : ℝ) / ((k : ℝ) ^ 10) := hcf
      _ ≤ (d : ℝ) / ((k : ℝ) ^ 8) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) hk8_le
  have hlhs : (d : ENNReal) * ((1 : ENNReal) / 2) ^ dictCoeffTrials k =
      ENNReal.ofReal ((d : ℝ) * (1 / 2 : ℝ) ^ dictCoeffTrials k) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hrhs : (d : ENNReal) / (k : ENNReal) ^ 8 = ENNReal.ofReal ((d : ℝ) / ((k : ℝ) ^ 8)) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos (by exact_mod_cast (by omega : 0 < k)) 8),
        ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hlhs, hrhs]; exact ENNReal.ofReal_le_ofReal hreal

/-- Canonical family of `≤ 3 * √k` blocks of size `b = dictBlockLen k` covering any `zSeq`
of distinct keys of length `≤ k` (the aligned blocks `q * b .. (q + 1) * b` plus, when `b ≤ L`,
the final block `L - b .. L`). -/
noncomputable def zSeqBlocks {P : ℕ} (k : ℕ) (zSeq : List (ZMod P)) : Finset (Finset (ZMod P)) := by
  classical
  let b := dictBlockLen k
  let aligned := (Finset.range (zSeq.length / b)).image fun q =>
    ((zSeq.drop (q * b)).take b).toFinset
  exact if b ≤ zSeq.length then aligned ∪ {((zSeq.drop (zSeq.length - b)).take b).toFinset}
        else aligned

theorem zSeqBlocks_props {k P : ℕ} (hk : K0 ≤ k) (zSeq : List (ZMod P))
    (hznodup : zSeq.Nodup) (hzlen : zSeq.length ≤ k) :
    (zSeqBlocks k zSeq).card ≤ 3 * Nat.sqrt k ∧
    ∀ J ∈ zSeqBlocks k zSeq, J ⊆ zSeq.toFinset ∧ J.card = dictBlockLen k := by
  classical
  set b := dictBlockLen k
  have hsq_ge : 64 ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt]; unfold K0 at hk; omega
  have hb_ge : 32 ≤ b := by unfold b dictBlockLen; omega
  have hdiv_le : zSeq.length / b + 1 ≤ 3 * Nat.sqrt k := by
    have hmul : k + 1 ≤ (3 * Nat.sqrt k - 1) * b := by
      have hsq_lt : k < (Nat.sqrt k + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt k
      have h2b : Nat.sqrt k - 1 ≤ 2 * b := by unfold b dictBlockLen; omega
      zify [show 1 ≤ 3 * Nat.sqrt k by omega, show 1 ≤ Nat.sqrt k by omega] at hsq_ge hb_ge hsq_lt h2b ⊢
      nlinarith
    have hlt : zSeq.length / b < 3 * Nat.sqrt k - 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega)
    omega
  constructor
  · unfold zSeqBlocks
    dsimp only
    split_ifs
    · calc _ ≤ ((Finset.range (zSeq.length / b)).image _).card + 1 := Finset.card_union_le _ _
        _ ≤ (Finset.range (zSeq.length / b)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = zSeq.length / b + 1 := by rw [Finset.card_range]
        _ ≤ 3 * Nat.sqrt k := hdiv_le
    · calc _ ≤ (Finset.range (zSeq.length / b)).card := Finset.card_image_le
        _ = zSeq.length / b := Finset.card_range _
        _ ≤ 3 * Nat.sqrt k := by omega
  · intro J hJ
    unfold zSeqBlocks at hJ
    dsimp only at hJ
    have hslice : ∀ start, start + b ≤ zSeq.length →
        ((zSeq.drop start).take b).toFinset ⊆ zSeq.toFinset ∧
        ((zSeq.drop start).take b).toFinset.card = b := by
      intro start hst
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [List.mem_toFinset] at hx ⊢
        exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      · rw [List.toFinset_card_of_nodup (hznodup.drop.take), List.length_take,
            List.length_drop]
        omega
    split_ifs at hJ with hblen
    · rcases Finset.mem_union.mp hJ with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
        have hql : q < zSeq.length / b := Finset.mem_range.mp hq
        have hqb : (q + 1) * b ≤ zSeq.length := by
          have : q + 1 ≤ zSeq.length / b := hql
          exact le_trans (Nat.mul_le_mul_right b this) (Nat.div_mul_le_self zSeq.length b)
        exact hslice (q * b) (by nlinarith)
      · simp only [Finset.mem_singleton] at h2; subst h2
        exact hslice (zSeq.length - b) (by omega)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hJ
      have hql : q < zSeq.length / b := Finset.mem_range.mp hq
      have hqb : (q + 1) * b ≤ zSeq.length := by
        have : q + 1 ≤ zSeq.length / b := hql
        exact le_trans (Nat.mul_le_mul_right b this) (Nat.div_mul_le_self zSeq.length b)
      exact hslice (q * b) (by nlinarith)

/-- **`Bad_h` bound over `coins`**: for `k ≥ K0`, prime `P ∈ [2^logp, 2^(logp+1))` with
`dictQ k ≤ logp`, any `zSeq : List (ZMod P)` of distinct keys with `zSeq.length ≤ k`, the
top-level polynomial `h` sampled by `samplePolyCoeffsPure` fails or violates space, max-bucket,
or block-load bounds on `zSeqBlocks k zSeq` with probability at most
`(68 + C_badSpace + 2 + C_badBlocks) / k^8`. -/
theorem coins_h_bad_le {pos w k logp M P : ℕ} [Fact P.Prime]
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w)
    (hlp_lo : dictQ k ≤ logp) (hlp_le : logp + 1 ≤ M * dictBk k)
    (hPlo : 2 ^ logp ≤ P) (hPhi : P < 2 ^ (logp + 1))
    (zSeq : List (ZMod P)) (hznodup : zSeq.Nodup) (hzlen : zSeq.length ≤ k) :
    let K := zSeq.toFinset
    coins {ω |
      let hR := samplePolyCoeffsPure ω pos w (dictBk k) logp M P (dictCoeffTrials k) dictD
      let a : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
      hR.1 = false ∨
      10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) K a c) ^ 2 ∨
      (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) K a c) ∨
      (∃ J ∈ zSeqBlocks k zSeq,
        7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x))} ≤
      ((dictD + C_badSpace + 2 + C_badBlocks : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
  classical
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hp_q : 2 ^ dictQ k ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) hlp_lo) hPlo
  have hP_pos : 0 < P := lt_of_lt_of_le (Nat.two_pow_pos _) hPlo
  set K := zSeq.toFinset
  have hK_card : K.card ≤ k := by rw [List.toFinset_card_of_nodup hznodup]; exact hzlen
  obtain ⟨hbl_card, hbl_sub⟩ := zSeqBlocks_props hk zSeq hznodup hzlen
  set BadS := (Finset.univ : Finset (Fin dictD → ZMod P)).filter fun a =>
    10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) K a c) ^ 2
  set BadM := (Finset.univ : Finset (Fin dictD → ZMod P)).filter fun a =>
    ∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) K a c
  set BadB := (Finset.univ : Finset (Fin dictD → ZMod P)).filter fun a =>
    ∃ J ∈ zSeqBlocks k zSeq,
      7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)
  set BadAll := BadS ∪ BadM ∪ BadB
  have hS_card : BadS.card * k ^ 8 ≤ P ^ dictD * C_badSpace := card_badSpace_le hk hp_q K hK_card
  have hM_card : BadM.card * k ^ 8 ≤ 2 * P ^ dictD := by
    have hM9 := card_badMax_le hk hp_q K hK_card
    have hmul : BadM.card * k ^ 8 * k ≤ (2 * P ^ dictD) * k := by
      calc BadM.card * k ^ 8 * k = BadM.card * k ^ 9 := by ring
        _ ≤ 2 * P ^ dictD := hM9
        _ ≤ (2 * P ^ dictD) * k := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hB_card : BadB.card * k ^ 8 ≤ P ^ dictD * C_badBlocks :=
    card_badBlocks_le hk hp_q K hK_card (zSeqBlocks k zSeq) hbl_card hbl_sub
  have hall_card : BadAll.card * k ^ 8 ≤ (C_badSpace + 2 + C_badBlocks) * P ^ dictD := by
    have hle : BadAll.card ≤ BadS.card + BadM.card + BadB.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc BadAll.card * k ^ 8
        ≤ (BadS.card + BadM.card + BadB.card) * k ^ 8 := Nat.mul_le_mul_right _ hle
      _ = BadS.card * k ^ 8 + BadM.card * k ^ 8 + BadB.card * k ^ 8 := by ring
      _ ≤ P ^ dictD * C_badSpace + 2 * P ^ dictD + P ^ dictD * C_badBlocks := by gcongr
      _ = (C_badSpace + 2 + C_badBlocks) * P ^ dictD := by ring
  have hsub : {ω |
      let hR := samplePolyCoeffsPure ω pos w (dictBk k) logp M P (dictCoeffTrials k) dictD
      let a : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
      hR.1 = false ∨
      10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) K a c) ^ 2 ∨
      (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) K a c) ∨
      (∃ J ∈ zSeqBlocks k zSeq,
        7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x))} ⊆
      {ω | let hR := samplePolyCoeffsPure ω pos w (dictBk k) logp M P (dictCoeffTrials k) dictD
           hR.1 = false ∨ (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod P)) ∈ BadAll} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, BadAll, BadS, BadM, BadB, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases hω with hf | hs | hm | hb
    · exact Or.inl hf
    · exact Or.inr (Or.inl (Or.inl hs))
    · exact Or.inr (Or.inl (Or.inr hm))
    · exact Or.inr (Or.inr hb)
  have hsu := coins_samplePolyCoeffs_subuniform (pos := pos) (w := w) (b := dictBk k)
    (logp := logp) (M := M) (P := P) (trials := dictCoeffTrials k) (d := dictD)
    (by omega) hbkw hlp_le hPlo hPhi BadAll
  calc coins _ ≤ coins _ := measure_mono hsub
    _ ≤ (dictD : ENNReal) * ((1 : ENNReal) / 2) ^ dictCoeffTrials k +
          (BadAll.card : ENNReal) / (P : ENNReal) ^ dictD := hsu
    _ ≤ (dictD : ENNReal) / (k : ENNReal) ^ 8 +
          ((C_badSpace + 2 + C_badBlocks : ℕ) : ENNReal) / (k : ENNReal) ^ 8 :=
        add_le_add (ennreal_coeffSample_fail_le hk1 dictD)
          (by
            have := ennreal_div_le_of_nat_mul (D := P ^ dictD) (by positivity) hk1 hall_card
            simpa only [Nat.cast_pow] using this)
    _ = ((dictD + C_badSpace + 2 + C_badBlocks : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
        rw [← ENNReal.add_div]; push_cast; ring_nf

end Vizing.Dict
