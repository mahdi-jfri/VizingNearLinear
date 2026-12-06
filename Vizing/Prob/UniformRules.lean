module

public import Vizing.Prob.Uniform
public import WordRAM.Module

/-!
# Caller averaging rules and wrapper for uniform random choices

Builds on `Vizing/Prob/Uniform.lean`:

* `TriE.call_randBelowMask`: exact expected-cost averaging rule for
  `.seq (.call r f [ek, emask]) t` when `f` is `randBelowMask`.
* `TriE.call_randBelowMask_prob`: success-probability lower bound `Good.card / k` for
  `.seq (.call r f [ek, emask]) t` (plugs directly into `TriE.loop_geom`).
* `randBelow (m, rbm) (k)`: convenience wrapper calling `nextPow2Mask` then `randBelowMask`,
  with `randBelowSpec`, `randBelow_meetsE`, and `uniformMod`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

/-! ### Helper identities for `rbmRoundSet` -/

private theorem tsum_coins_rbmRoundSet {w k b : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos v : ℕ) (hv : v < k) :
    (∑' j : ℕ, coins (rbmRoundSet w k b pos j v)) = (k : ENNReal)⁻¹ := by
  simp_rw [coins_rbmRoundSet hkb hb pos _ v hv, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← one_sub_div_two_pow hkb]
  have hle1 : (k : ENNReal) / (2 ^ b : ENNReal) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hkb
  have hsub : (1 : ENNReal) - (1 - (k : ENNReal) / (2 ^ b : ENNReal)) =
      (k : ENNReal) / (2 ^ b : ENNReal) := by
    have h1 : (1 : ENNReal) - (k : ENNReal) / (2 ^ b : ENNReal) + (k : ENNReal) / (2 ^ b : ENNReal) = 1 :=
      tsub_add_cancel_of_le hle1
    exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1.symm
  have hk_ne0 : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)),
    div_eq_mul_inv, mul_comm (2 ^ b : ENNReal), mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private theorem tsum_succ_mul_pow_eq' (q : ENNReal) :
    (∑' r : ℕ, ((r + 1 : ℕ) : ENNReal) * q ^ r) = (1 - q)⁻¹ ^ 2 := by
  let e : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨r, a⟩ => (a.1, r - a.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨r, a⟩ => by
        have hr : a.1 + (r - a.1) = r := Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)
        exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg (· + 1) hr)).mpr rfl)
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (Nat.add_sub_cancel_left a b) }
  have h1 : (1 - q)⁻¹ ^ 2 = ∑' p : ℕ × ℕ, q ^ (p.1 + p.2) := by
    rw [sq, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left, ← pow_add]
    exact (tsum_prod' (f := fun p : ℕ × ℕ => q ^ (p.1 + p.2))).symm
  rw [h1, ← e.tsum_eq, tsum_sigma']
  refine tsum_congr fun r => ?_
  have hval : ∀ a : Fin (r + 1), q ^ ((e ⟨r, a⟩).1 + (e ⟨r, a⟩).2) = q ^ r := fun a => by
    dsimp [e]; rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)]
  simp_rw [hval, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem tsum_cost_coins_rbmRoundSet {w k b : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos v a : ℕ) (hv : v < k) :
    (∑' j : ℕ, (((a + (j + 1) * 10 : ℕ) : ENNReal)) * coins (rbmRoundSet w k b pos j v)) =
      (k : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal))) := by
  let q : ENNReal := ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)
  let pProb : ENNReal := (k : ENNReal) / (2 ^ b : ENNReal)
  have hle1 : pProb ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hkb
  have h1mq : (1 : ENNReal) - q = pProb := by
    rw [show q = 1 - pProb from (one_sub_div_two_pow hkb).symm]
    have h1 : (1 : ENNReal) - pProb + pProb = 1 := tsub_add_cancel_of_le hle1
    exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1.symm
  have hk_ne0 : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2b_inv : (2 ^ b : ENNReal)⁻¹ = (k : ENNReal)⁻¹ * pProb := by
    dsimp only [pProb]
    rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hk_ne0 (by simp), one_mul]
  have hp_ne0 : pProb ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hk_ne0, by simp⟩
  have hp_netop : pProb ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  simp_rw [coins_rbmRoundSet hkb hb pos _ v hv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    add_mul, tsum_add]
  have hterm1 : (∑' j : ℕ, (a : ENNReal) * (q ^ j * (2 ^ b : ENNReal)⁻¹)) =
      (k : ENNReal)⁻¹ * (a : ENNReal) := by
    have hmul : ∀ j : ℕ, (a : ENNReal) * (q ^ j * (2 ^ b : ENNReal)⁻¹) =
        ((a : ENNReal) * (2 ^ b : ENNReal)⁻¹) * q ^ j := fun j => by ring
    simp_rw [hmul, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h1mq, h2b_inv]
    calc (a : ENNReal) * ((k : ENNReal)⁻¹ * pProb) * pProb⁻¹
        = (k : ENNReal)⁻¹ * (a : ENNReal) * (pProb * pProb⁻¹) := by ring
      _ = (k : ENNReal)⁻¹ * (a : ENNReal) := by rw [ENNReal.mul_inv_cancel hp_ne0 hp_netop, mul_one]
  have hterm2 : (∑' j : ℕ, ((j + 1 : ℕ) : ENNReal) * 10 * (q ^ j * (2 ^ b : ENNReal)⁻¹)) =
      (k : ENNReal)⁻¹ * (10 * ((2 ^ b : ENNReal) / (k : ENNReal))) := by
    have hmul : ∀ j : ℕ, ((j + 1 : ℕ) : ENNReal) * 10 * (q ^ j * (2 ^ b : ENNReal)⁻¹) =
        (10 * (2 ^ b : ENNReal)⁻¹) * (((j + 1 : ℕ) : ENNReal) * q ^ j) := fun j => by ring
    simp_rw [hmul, ENNReal.tsum_mul_left, tsum_succ_mul_pow_eq', h1mq, sq, h2b_inv]
    calc (10 * ((k : ENNReal)⁻¹ * pProb)) * (pProb⁻¹ * pProb⁻¹)
        = (k : ENNReal)⁻¹ * (10 * pProb⁻¹) * (pProb * pProb⁻¹) := by ring
      _ = (k : ENNReal)⁻¹ * (10 * pProb⁻¹) := by rw [ENNReal.mul_inv_cancel hp_ne0 hp_netop, mul_one]
      _ = (k : ENNReal)⁻¹ * (10 * ((2 ^ b : ENNReal) / (k : ENNReal))) := by
          dsimp only [pProb]; rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp))]
  rw [hterm1, hterm2, ← mul_add]

private theorem coins_rbm_all_rounds_ae {w k b : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos : ℕ) :
    (⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b pos j v : Set (ℕ → Bool)) =ᵐ[coins]
      Set.univ := by
  have hm : MeasurableSet (⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b pos j v) :=
    MeasurableSet.biUnion (Set.to_countable _) fun v _ =>
      MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w k b pos j v hb
  have hmeas : coins (⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b pos j v) = 1 := by
    rw [measure_biUnion_finset]
    · have hinner : ∀ v ∈ Finset.range k,
          coins (⋃ j : ℕ, rbmRoundSet w k b pos j v) = (k : ENNReal)⁻¹ := fun v hv => by
        rw [measure_iUnion]
        · exact tsum_coins_rbmRoundSet hk1 hkb hb pos v (Finset.mem_range.mp hv)
        · intro j₁ j₂ hne
          exact rbmRoundSet_disjoint (Finset.mem_range.mp hv) (Finset.mem_range.mp hv)
            (fun h => hne (congrArg Prod.fst h))
        · intro j; exact measurableSet_rbmRoundSet w k b pos j v hb
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp)]
    · intro v₁ hv₁ v₂ hv₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      simp only [Set.mem_iUnion] at h₁ h₂
      obtain ⟨j₁, hm₁⟩ := h₁
      obtain ⟨j₂, hm₂⟩ := h₂
      exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp hv₁)
        (Finset.mem_range.mp hv₂) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
    · intro v _
      exact MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w k b pos j v hb
  rw [ae_eq_univ, prob_compl_eq_one_sub hm, hmeas, tsub_self]

/-! ### `OTriE` and `TriE` caller rules for `randBelowMask` -/

namespace OTriE

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Oracle-parametric expected-cost caller averaging rule for `randBelowMask`**:
calling `r := randBelowMask(ek, emask)` followed by `t` under oracle `O` (`O.call f = none`) costs
the call overhead plus the expected cost of `randBelowMask` plus the uniform average of `E v` over
`v ∈ {0, …, k - 1}`. -/
theorem call_randBelowMask {f r : ℕ} {ek emask : Expr} {t : Stmt}
    {ρ : Regs} {ds₀ : σ} {H : Assn} {Q : Outcome → Regs → σ → Assn}
    {k b : ℕ} {E : ℕ → ENNReal}
    (hOf : O.call f = none) (hp : p.procs[f]? = some randBelowMask)
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (hargs : EvalsArgsO O.isPriv w ρ H [ek, emask] [k, 2 ^ b - 1])
    (ht : ∀ v < k,
      OTriE O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r v ∧ ds' = ds₀⌝ * H) t Q (E v)) :
    OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.seq (.call r f [ek, emask]) t) Q
      (((argsSize [ek, emask] + 17 : ℕ) : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) +
        (k : ENNReal)⁻¹ * ∑ v ∈ Finset.range k, E v) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_mul_apply.mp hpre
  have hvs := hargs.eval rfl hH hok hin.of_union_left
  let a : ℕ := argsSize [ek, emask] + 17
  let stjv : ℕ → ℕ → State := fun j v =>
    { st with regs := Function.update st.regs r v, pos := st.pos + (j + 1) * w }
  have hstjv_w : ∀ j v, v < k → WordsOk w (stjv j v) := fun j v hv => by
    have hv_lt : v < 2 ^ w :=
      lt_of_lt_of_le (lt_of_lt_of_le hv hkb) (Nat.pow_le_pow_right (by norm_num) hb)
    exact ⟨fun i => by by_cases hi : i = r <;> simp [stjv, hi, hv_lt, hw.1], hw.2⟩
  have hpiece : ∀ v ∈ Finset.range k, ∀ j : ℕ,
      (∫⁻ ω in rbmRoundSet w k b st.pos j v,
          costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins) ≤
        coins (rbmRoundSet w k b st.pos j v) *
          (((a + (j + 1) * 10 : ℕ) : ENNReal) + E v) := by
    intro v hv j
    have hv_lt : v < k := Finset.mem_range.mp hv
    have hpt : ∀ ω ∈ rbmRoundSet w k b st.pos j v,
        costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ≤
          ((a + (j + 1) * 10 : ℕ) : ENNReal) + costOfO O w p t Q (stjv j v) ds hf ω := by
      intro ω ⟨hall, hlast⟩
      obtain ⟨st₁, hrun₁, hmem₁, hpos₁⟩ :=
        runsO_randBelowMask_of_round' (O := O) (ds := ds) hk1 hkb hb hw1 hv_lt hall hlast
      have hcall : RunsO O w p ω (.call r f [ek, emask]) st ds .normal (stjv j v) ds
          (argsSize [ek, emask] + (15 + (j + 1) * 10) + 1) := by
        refine (runsO_call_proc_iff hOf).mpr ⟨[k, 2 ^ b - 1], randBelowMask, .returned v, st₁,
          15 + (j + 1) * 10, hvs, hp, hrun₁, rfl, ?_, rfl⟩
        cases st₁; dsimp only [stjv] at hmem₁ hpos₁ ⊢; rw [hmem₁, hpos₁]; rfl
      by_cases h2 : ∃ k₂ : ℕ, OEndsAt O w p ω t Q (stjv j v) ds hf k₂
      · obtain ⟨k₂, hk₂⟩ := h2
        obtain ⟨o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂
        have hend : OEndsAt O w p ω (.seq (.call r f [ek, emask]) t) Q st ds hf
            ((argsSize [ek, emask] + (15 + (j + 1) * 10) + 1) + k₂ + 1) :=
          ⟨o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨stjv j v, ds, _, k₂, hcall, hrun₂, rfl⟩),
            hq₂, hd₂, hin₂, hok₂⟩
        rw [costOfO_eq_nat_iff.mpr hend,
          costOfO_eq_nat_iff.mpr ⟨o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩]
        have hnat : (argsSize [ek, emask] + (15 + (j + 1) * 10) + 1) + k₂ + 1 =
            (a + (j + 1) * 10) + k₂ := by dsimp only [a]; omega
        rw [hnat, Nat.cast_add]
      · rw [costOfO_eq_top_iff.mpr h2]; simp
    have hA_dep : DependsOn (· ∈ rbmRoundSet w k b st.pos j v) {i | i < st.pos + (j + 1) * w} :=
      (dependsOn_rbmRoundSet w k b st.pos j v hb).mono fun _ hi => (Set.mem_ofPred_eq.mp hi).2
    have hf_dep : DependsOn (fun ω => ((a + (j + 1) * 10 : ℕ) : ENNReal) +
        costOfO O w p t Q (stjv j v) ds hf ω) {i | st.pos + (j + 1) * w ≤ i} := by
      intro ω₁ ω₂ h
      have hcost := dependsOn_costOfO O w p t Q (stjv j v) ds hf
        (fun i hi => h i (by simpa [stjv] using hi))
      simp only [hcost]
    have hf_meas : Measurable (fun ω => ((a + (j + 1) * 10 : ℕ) : ENNReal) +
        costOfO O w p t Q (stjv j v) ds hf ω) :=
      measurable_const.add (measurable_costOfO O w p t Q (stjv j v) ds hf)
    calc (∫⁻ ω in rbmRoundSet w k b st.pos j v,
            costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins)
        ≤ ∫⁻ ω in rbmRoundSet w k b st.pos j v,
            (((a + (j + 1) * 10 : ℕ) : ENNReal) + costOfO O w p t Q (stjv j v) ds hf ω) ∂coins :=
          setLIntegral_mono_ae' (measurableSet_rbmRoundSet w k b st.pos j v hb)
            (Filter.Eventually.of_forall hpt)
      _ = coins (rbmRoundSet w k b st.pos j v) *
            ∫⁻ ω, (((a + (j + 1) * 10 : ℕ) : ENNReal) +
              costOfO O w p t Q (stjv j v) ds hf ω) ∂coins :=
          coins_setLIntegral_eq_mul_lt_ge (st.pos + (j + 1) * w) hA_dep hf_meas hf_dep
      _ = coins (rbmRoundSet w k b st.pos j v) *
            (((a + (j + 1) * 10 : ℕ) : ENNReal) +
              ∫⁻ ω, costOfO O w p t Q (stjv j v) ds hf ω ∂coins) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ coins (rbmRoundSet w k b st.pos j v) * (((a + (j + 1) * 10 : ℕ) : ENNReal) + E v) := by
          gcongr
          exact ht v hv_lt (stjv j v) ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩)
            hd hin hok (hstjv_w j v hv_lt)
  have hae := coins_rbm_all_rounds_ae hk1 hkb hb st.pos
  have hsum_v : ∀ v ∈ Finset.range k,
      (∫⁻ ω in ⋃ j : ℕ, rbmRoundSet w k b st.pos j v,
          costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins) ≤
        (k : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal))) +
          (k : ENNReal)⁻¹ * E v := fun v hv => by
    have hv_lt : v < k := Finset.mem_range.mp hv
    rw [lintegral_iUnion (fun j => measurableSet_rbmRoundSet w k b st.pos j v hb)
      (fun j₁ j₂ hne => rbmRoundSet_disjoint hv_lt hv_lt (fun h => hne (congrArg Prod.fst h)))]
    calc (∑' j : ℕ, ∫⁻ ω in rbmRoundSet w k b st.pos j v,
            costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins)
        ≤ ∑' j : ℕ, coins (rbmRoundSet w k b st.pos j v) *
            (((a + (j + 1) * 10 : ℕ) : ENNReal) + E v) :=
          tsum_le_tsum fun j => hpiece v hv j
      _ = (∑' j : ℕ, (((a + (j + 1) * 10 : ℕ) : ENNReal)) * coins (rbmRoundSet w k b st.pos j v)) +
            (∑' j : ℕ, coins (rbmRoundSet w k b st.pos j v)) * E v := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, mul_comm (coins _)]
      _ = (k : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal))) +
            (k : ENNReal)⁻¹ * E v := by
          rw [tsum_cost_coins_rbmRoundSet hk1 hkb hb st.pos v a hv_lt,
            tsum_coins_rbmRoundSet hk1 hkb hb st.pos v hv_lt]
  calc (∫⁻ ω, costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins)
      = ∫⁻ ω in Set.univ, costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins :=
        (setLIntegral_univ _).symm
    _ = ∫⁻ ω in ⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b st.pos j v,
          costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins :=
        (setLIntegral_congr hae).symm
    _ = ∑ v ∈ Finset.range k, ∫⁻ ω in ⋃ j : ℕ, rbmRoundSet w k b st.pos j v,
          costOfO O w p (.seq (.call r f [ek, emask]) t) Q st ds hf ω ∂coins := by
        rw [lintegral_biUnion_finset]
        · intro v₁ hv₁ v₂ hv₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h₁ h₂
          simp only [Set.mem_iUnion] at h₁ h₂
          obtain ⟨j₁, hm₁⟩ := h₁; obtain ⟨j₂, hm₂⟩ := h₂
          exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp hv₁)
            (Finset.mem_range.mp hv₂) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
        · intro v _
          exact MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w k b st.pos j v hb
    _ ≤ ∑ v ∈ Finset.range k,
          ((k : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal))) +
            (k : ENNReal)⁻¹ * E v) :=
        Finset.sum_le_sum hsum_v
    _ = (a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) +
          (k : ENNReal)⁻¹ * ∑ v ∈ Finset.range k, E v := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp), one_mul,
          Finset.mul_sum]

/-- **Oracle-parametric success probability lower bound after `randBelowMask`**. -/
theorem call_randBelowMask_prob {f r : ℕ} {ek emask : Expr} {t : Stmt}
    {ρ : Regs} {ds₀ : σ} {H : Assn} {Q_good : Outcome → Regs → σ → Assn}
    {k b : ℕ} {Good : Finset ℕ} {E_good : ℕ → ENNReal}
    (hOf : O.call f = none) (hp : p.procs[f]? = some randBelowMask)
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (hargs : EvalsArgsO O.isPriv w ρ H [ek, emask] [k, 2 ^ b - 1])
    (hGood : Good ⊆ Finset.range k)
    (ht : ∀ v ∈ Good,
      OTriE O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r v ∧ ds' = ds₀⌝ * H) t Q_good (E_good v))
    (hfin : ∀ v ∈ Good, E_good v ≠ ⊤)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hpre : (⌜st.regs = ρ⌝ * H) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) :
    (Good.card : ENNReal) / (k : ENNReal) ≤
      coins {ω | ∃ k', OEndsAt O w p ω (.seq (.call r f [ek, emask]) t) Q_good st ds₀ hf k'} := by
  obtain ⟨rfl, hH⟩ := Assn.pure_mul_apply.mp hpre
  have hvs := hargs.eval rfl hH hok hin.of_union_left
  let stjv : ℕ → ℕ → State := fun j v =>
    { st with regs := Function.update st.regs r v, pos := st.pos + (j + 1) * w }
  have hstjv_w : ∀ j v, v < k → WordsOk w (stjv j v) := fun j v hv => by
    have hv_lt : v < 2 ^ w :=
      lt_of_lt_of_le (lt_of_lt_of_le hv hkb) (Nat.pow_le_pow_right (by norm_num) hb)
    exact ⟨fun i => by by_cases hi : i = r <;> simp [stjv, hi, hv_lt, hw.1], hw.2⟩
  let S : Set (ℕ → Bool) :=
    {ω | ∃ k', OEndsAt O w p ω (.seq (.call r f [ek, emask]) t) Q_good st ds₀ hf k'}
  have hpiece : ∀ v ∈ Good, ∀ j : ℕ,
      coins (rbmRoundSet w k b st.pos j v ∩ S) = coins (rbmRoundSet w k b st.pos j v) := by
    intro v hv j
    have hv_lt : v < k := Finset.mem_range.mp (hGood hv)
    let T : Set (ℕ → Bool) := {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j v) ds₀ hf k₂}
    have hT_sub : rbmRoundSet w k b st.pos j v ∩ T ⊆ rbmRoundSet w k b st.pos j v ∩ S := by
      rintro ω ⟨⟨hall, hlast⟩, k₂, o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩
      refine ⟨⟨hall, hlast⟩, ?_⟩
      obtain ⟨st₁, hrun₁, hmem₁, hpos₁⟩ :=
        runsO_randBelowMask_of_round' (O := O) (ds := ds₀) hk1 hkb hb hw1 hv_lt hall hlast
      have hcall : RunsO O w p ω (.call r f [ek, emask]) st ds₀ .normal (stjv j v) ds₀
          (argsSize [ek, emask] + (15 + (j + 1) * 10) + 1) := by
        refine (runsO_call_proc_iff hOf).mpr ⟨[k, 2 ^ b - 1], randBelowMask, .returned v, st₁,
          15 + (j + 1) * 10, hvs, hp, hrun₁, rfl, ?_, rfl⟩
        cases st₁; dsimp only [stjv] at hmem₁ hpos₁ ⊢; rw [hmem₁, hpos₁]; rfl
      exact ⟨_, o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨stjv j v, ds₀, _, k₂, hcall, hrun₂, rfl⟩),
        hq₂, hd₂, hin₂, hok₂⟩
    have hT_one : coins T = 1 := by
      have hmT : MeasurableSet T := by
        rw [show T = ⋃ k₂, {ω | OEndsAt O w p ω t Q_good (stjv j v) ds₀ hf k₂} by ext ω; simp [T]]
        exact MeasurableSet.iUnion fun k₂ =>
          measurableSet_oEndsAt (O := O) (w := w) (p := p) t Q_good (stjv j v) ds₀ hf k₂
      have hTc : coins Tᶜ = 0 := by
        have hlt_top : (∫⁻ ω, costOfO O w p t Q_good (stjv j v) ds₀ hf ω ∂coins) < ⊤ :=
          lt_of_le_of_lt (ht v hv (stjv j v) ds₀ h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩)
            hd hin hok (hstjv_w j v hv_lt)) (lt_top_iff_ne_top.mpr (hfin v hv))
        have hae_lt : ∀ᵐ ω ∂coins, costOfO O w p t Q_good (stjv j v) ds₀ hf ω < ⊤ :=
          ae_lt_top (measurable_costOfO _ _ _ _ _ _ _ _) hlt_top.ne
        have hsub_top : Tᶜ ⊆ {ω | ¬ costOfO O w p t Q_good (stjv j v) ds₀ hf ω < ⊤} := by
          intro ω hω
          show ¬ costOfO O w p t Q_good (stjv j v) ds₀ hf ω < ⊤
          rw [not_lt, top_le_iff]
          exact costOfO_eq_top_iff.mpr hω
        exact measure_mono_null hsub_top (ae_iff.mp hae_lt)
      have := prob_compl_eq_one_sub (μ := coins) hmT
      rw [hTc] at this
      have hle : coins T ≤ 1 := prob_le_one
      exact le_antisymm hle (tsub_eq_zero_iff_le.mp this.symm)
    have hA_dep : DependsOn (· ∈ rbmRoundSet w k b st.pos j v) {i | i < st.pos + (j + 1) * w} :=
      (dependsOn_rbmRoundSet w k b st.pos j v hb).mono fun _ hi => (Set.mem_ofPred_eq.mp hi).2
    have hT_dep : DependsOn (· ∈ T) {i | st.pos + (j + 1) * w ≤ i} := by
      intro ω₁ ω₂ h
      have heq : ∀ k₂, OEndsAt O w p ω₁ t Q_good (stjv j v) ds₀ hf k₂ ↔
          OEndsAt O w p ω₂ t Q_good (stjv j v) ds₀ hf k₂ := fun k₂ =>
        ⟨fun he => he.congr_bits_ge (fun i hi => (h i (show st.pos + (j + 1) * w ≤ i by simpa [stjv] using hi)).symm),
         fun he => he.congr_bits_ge (fun i hi => h i (show st.pos + (j + 1) * w ≤ i by simpa [stjv] using hi))⟩
      show (∃ k₂, OEndsAt O w p ω₁ t Q_good (stjv j v) ds₀ hf k₂) =
        (∃ k₂, OEndsAt O w p ω₂ t Q_good (stjv j v) ds₀ hf k₂)
      exact propext (exists_congr heq)
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc coins (rbmRoundSet w k b st.pos j v)
        = coins (rbmRoundSet w k b st.pos j v) * coins T := by rw [hT_one, mul_one]
      _ = coins (rbmRoundSet w k b st.pos j v ∩ T) :=
          (coins_inter_eq_mul_lt_ge (st.pos + (j + 1) * w) hA_dep hT_dep).symm
      _ ≤ coins (rbmRoundSet w k b st.pos j v ∩ S) := measure_mono hT_sub
  have hmS : MeasurableSet S := by
    rw [show S = ⋃ k', {ω | OEndsAt O w p ω (.seq (.call r f [ek, emask]) t) Q_good st ds₀ hf k'} by ext ω; simp [S]]
    exact MeasurableSet.iUnion fun k' =>
      measurableSet_oEndsAt (O := O) (w := w) (p := p) (.seq (.call r f [ek, emask]) t) Q_good st ds₀ hf k'
  calc (Good.card : ENNReal) / (k : ENNReal)
      = ∑ v ∈ Good, (k : ENNReal)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = ∑ v ∈ Good, ∑' j : ℕ, coins (rbmRoundSet w k b st.pos j v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        exact (tsum_coins_rbmRoundSet hk1 hkb hb st.pos v (Finset.mem_range.mp (hGood hv))).symm
    _ = ∑ v ∈ Good, ∑' j : ℕ, coins (rbmRoundSet w k b st.pos j v ∩ S) :=
        Finset.sum_congr rfl fun v hv => tsum_congr fun j => (hpiece v hv j).symm
    _ = ∑ v ∈ Good, coins (⋃ j : ℕ, (rbmRoundSet w k b st.pos j v ∩ S)) := by
        refine Finset.sum_congr rfl fun v hv => (measure_iUnion ?_ ?_).symm
        · intro j₁ j₂ hne
          exact (rbmRoundSet_disjoint (Finset.mem_range.mp (hGood hv))
            (Finset.mem_range.mp (hGood hv)) (fun h => hne (congrArg Prod.fst h))).mono
            Set.inter_subset_left Set.inter_subset_left
        · intro j; exact (measurableSet_rbmRoundSet w k b st.pos j v hb).inter hmS
    _ = coins (⋃ v ∈ Good, ⋃ j : ℕ, (rbmRoundSet w k b st.pos j v ∩ S)) := by
        rw [measure_biUnion_finset]
        · intro v₁ hv₁ v₂ hv₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h₁ h₂
          simp only [Set.mem_iUnion] at h₁ h₂
          obtain ⟨j₁, hm₁, -⟩ := h₁; obtain ⟨j₂, hm₂, -⟩ := h₂
          exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp (hGood hv₁))
            (Finset.mem_range.mp (hGood hv₂)) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
        · intro v _
          exact MeasurableSet.iUnion fun j =>
            (measurableSet_rbmRoundSet w k b st.pos j v hb).inter hmS
    _ ≤ coins S := measure_mono fun ω hω => by
        simp only [Set.mem_iUnion] at hω
        obtain ⟨_, _, _, _, hS⟩ := hω
        exact hS

end OTriE

namespace TriE

variable {w : ℕ} {p : Program}

/-- **Expected-cost caller averaging rule for `randBelowMask`**:
calling `r := randBelowMask(ek, emask)` followed by `t` costs the call overhead plus the
expected cost of `randBelowMask` plus the uniform average of `E v` over `v ∈ {0, …, k - 1}`. -/
theorem call_randBelowMask {f r : ℕ} {ek emask : Expr} {t : Stmt}
    {ρ : Regs} {H : Assn} {Q : Outcome → Regs → Assn}
    {k b : ℕ} {E : ℕ → ENNReal}
    (hp : p.procs[f]? = some randBelowMask)
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (hargs : EvalsArgs w ρ H [ek, emask] [k, 2 ^ b - 1])
    (ht : ∀ v < k, TriE w p (fun ρ' => ⌜ρ' = Function.update ρ r v⌝ * H) t Q (E v)) :
    TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * H) (.seq (.call r f [ek, emask]) t) Q
      (((argsSize [ek, emask] + 17 : ℕ) : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) +
        (k : ENNReal)⁻¹ * ∑ v ∈ Finset.range k, E v) := by
  refine triE_iff_otriE_none.mpr ?_
  have h := OTriE.call_randBelowMask (O := Oracle.none) (r := r) (ρ := ρ) (ds₀ := ()) (H := H)
    rfl hp hk1 hkb hb hw1
    (fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, WordRAM.evalArgsOut_false]; exact hargs st h c hρ hH hin)
    fun v hv => (triE_iff_otriE_none.mp (ht v hv)).mono_pre fun ρ' ⟨⟩ h' c' H' => by
      obtain ⟨⟨hρ, _⟩, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨hρ, hH⟩
  exact h.mono_pre fun ρ' ⟨⟩ h' c' H' => by
    obtain ⟨hρ, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hH⟩

/-- **Success probability lower bound after `randBelowMask`**:
if for every `v ∈ Good ⊆ Finset.range k`, the continuation `t` achieves `Q_good` with finite
expected cost (hence almost surely), then `.seq (.call r f [ek, emask]) t` achieves `Q_good`
with probability at least `Good.card / k`. Plugs directly into `TriE.loop_geom`. -/
theorem call_randBelowMask_prob {f r : ℕ} {ek emask : Expr} {t : Stmt}
    {ρ : Regs} {H : Assn} {Q_good : Outcome → Regs → Assn}
    {k b : ℕ} {Good : Finset ℕ} {E_good : ℕ → ENNReal}
    (hp : p.procs[f]? = some randBelowMask)
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (hargs : EvalsArgs w ρ H [ek, emask] [k, 2 ^ b - 1])
    (hGood : Good ⊆ Finset.range k)
    (ht : ∀ v ∈ Good, TriE w p (fun ρ' => ⌜ρ' = Function.update ρ r v⌝ * H) t Q_good (E_good v))
    (hfin : ∀ v ∈ Good, E_good v ≠ ⊤)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hpre : (⌜st.regs = ρ⌝ * H) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    (Good.card : ENNReal) / (k : ENNReal) ≤
      coins {ω | ∃ k', EndsAt w p ω (.seq (.call r f [ek, emask]) t) Q_good st hf k'} := by
  have h := OTriE.call_randBelowMask_prob (O := Oracle.none) (r := r) (ρ := ρ) (ds₀ := ()) (H := H)
    (Q_good := fun o ρ' _ => Q_good o ρ') rfl hp hk1 hkb hb hw1
    (fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, WordRAM.evalArgsOut_false]; exact hargs st h c hρ hH hin)
    hGood
    (fun v hv => (triE_iff_otriE_none.mp (ht v hv)).mono_pre fun ρ' ⟨⟩ h' c' H' => by
      obtain ⟨⟨hρ, _⟩, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨hρ, hH⟩)
    hfin hc hpre hd hin (Heap.addrOkO_false_iff.mpr hok) hw
  simpa only [oEndsAt_none_iff] using h

end TriE

/-! ### Convenience wrapper `randBelow` and module `uniformMod` -/

/-- Sample a uniformly random number in `{0, …, k - 1}` for any `1 ≤ k < 2 ^ w` by first
computing the bit mask via `nextPow2Mask` and then calling `randBelowMask`. -/
wram_def randBelow (m rbm : ℕ) (k) {
  mask := m(k)
  v := rbm(k, mask)
  return v
}

/-- Specification of `randBelow`: given `1 ≤ k < 2 ^ w`, returns `v < k`. -/
def randBelowSpec (w : ℕ) : Spec ℕ where
  pre k args := ⌜args = [k] ∧ 1 ≤ k ∧ 1 < 2 ^ w⌝
  post k args v := ⌜args = [k] ∧ v < k⌝

/-- Expected cost of `randBelow`: `O(Nat.clog 2 k + 1)` (`≤ 13 * Nat.clog 2 k + 62`). -/
theorem randBelow_meetsE {w : ℕ} {p : Program} {f m rbm : ℕ}
    (hp : p.procs[f]? = some (randBelow m rbm))
    (hm : p.procs[m]? = some nextPow2Mask)
    (hrbm : p.procs[rbm]? = some randBelowMask) :
    MeetsE w p f (randBelowSpec w) (fun k _ => ((13 * Nat.clog 2 k + 62 : ℕ) : ENNReal)) := by
  refine ⟨randBelow m rbm, hp, fun k args => ?_⟩
  refine TriE.of_regs fun ρ hwords => ?_
  refine (TriE.pure_pre (φ := ρ = argRegs args ∧ args = [k] ∧ 1 ≤ k ∧ 1 < 2 ^ w)
    (P := fun ρ' => ⌜ρ' = ρ⌝ * 1) fun hpre => ?_).mono_pre
    (fun ρ' h' c' H => ?_)
  · obtain ⟨rfl, rfl, hk1, hw1⟩ := hpre
    have hk_lt : k < 2 ^ w := by
      have := hwords 0; simpa [argRegs] using this
    have hclog_le : Nat.clog 2 k ≤ w := clog_le_of_lt_two_pow hk_lt
    have hkb : k ≤ 2 ^ Nat.clog 2 k := le_two_pow_clog k
    have h2k : 2 ^ Nat.clog 2 k ≤ 2 * k := le_of_lt (two_pow_clog_lt_two_mul hk1)
    have hmE : MeetsE w p m (nextPow2MaskSpec w) (fun k' _ => ((13 * Nat.clog 2 k' + 16 : ℕ) : ENNReal)) :=
      MeetsE.of_meets_withCost (nextPow2Mask_meets hm) (nextPow2MaskSpec_post_zeroCredit w)
    have hcall1 : TriE w p (fun ρ' => ⌜ρ' = argRegs [k]⌝ * ((nextPow2MaskSpec w).pre k [k] * 1))
        (.call 1 m [.reg 0])
        (fun o ρ' => ⨆ mask, ⌜o = .normal ∧ ρ' = Function.update (argRegs [k]) 1 mask⌝ *
          ((nextPow2MaskSpec w).post k [k] mask * 1))
        ((argsSize [.reg 0] + 1 : ℕ) + ((13 * Nat.clog 2 k + 16 : ℕ) : ENNReal)) :=
      TriE.call hmE Assn.zeroCredit_one (fun st h c hρ' _ _ => by
        simp [evalArgs, Expr.eval, hρ', argRegs])
    have hcall2 : ∀ mask, mask = 2 ^ Nat.clog 2 k - 1 →
        TriE w p
          (fun ρ' => ⌜ρ' = Function.update (argRegs [k]) 1 mask⌝ *
            ((randBelowMaskSpec w).pre (k, Nat.clog 2 k) [k, 2 ^ Nat.clog 2 k - 1] * 1))
          (.call 2 rbm [.reg 0, .reg 1])
          (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update (Function.update (argRegs [k]) 1 mask) 2 v⌝ *
            ((randBelowMaskSpec w).post (k, Nat.clog 2 k) [k, 2 ^ Nat.clog 2 k - 1] v * 1))
          ((argsSize [.reg 0, .reg 1] + 1 : ℕ) + 35) := fun mask hmask => by
      have hrbmE : MeetsE w p rbm (randBelowMaskSpec w)
          (fun kb _ => 15 + 10 * ((2 ^ kb.2 : ENNReal) / (kb.1 : ENNReal))) :=
        randBelowMask_meetsE hrbm
      refine (TriE.call hrbmE Assn.zeroCredit_one (x := (k, Nat.clog 2 k))
        (vs := [k, 2 ^ Nat.clog 2 k - 1]) (fun st h c hρ' _ _ => by
          simp [evalArgs, Expr.eval, hρ', argRegs, hmask])).mono_bound ?_
      · gcongr
        have hdiv : (2 ^ Nat.clog 2 k : ENNReal) / (k : ENNReal) ≤ 2 := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (by simp))]
          exact_mod_cast h2k
        calc (15 : ENNReal) + 10 * ((2 ^ Nat.clog 2 k : ENNReal) / (k : ENNReal))
            ≤ 15 + 10 * 2 := by gcongr
          _ = 35 := by norm_num
    have hret : ∀ mask v, v < k →
        TriE w p
          (fun ρ' => ⌜ρ' = Function.update (Function.update (argRegs [k]) 1 mask) 2 v⌝ * 1)
          (.ret (.reg 2))
          (fun o _ => (randBelowSpec w).post k [k] o.value)
          (2 : ENNReal) := fun mask v hv => by
      refine TriE.of_tri (C := 2) ?_ (fun _ _ => Assn.zeroCredit_pure _)
      intro st ω h hf c hpre hd hin hok hw'
      obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, H2⟩ := hpre
      obtain ⟨hregs, h2e, hc2⟩ := Assn.pure_mul_apply.mp H2
      subst h1e; subst h2e
      refine ⟨.returned v, st, 2, Heap.empty, 0, ?_, ?_, Heap.disjoint_empty_left hf,
        by simpa [Heap.empty_union] using hin, Heap.addrOk_empty w, by omega⟩
      · exact runs_ret_iff.mpr ⟨v, by simp [Expr.eval, hregs], rfl, rfl, by simp [Expr.size]⟩
      · simp only [randBelowSpec, Outcome.value, Assn.mul_apply, Assn.pure_apply, Assn.gc_apply]
        exact ⟨Heap.empty, Heap.empty, 0, 0, Heap.disjoint_empty_left Heap.empty,
          by simp, by simp, ⟨⟨trivial, hv⟩, rfl, rfl⟩, le_rfl⟩
    have hbody : TriE w p (fun ρ' => ⌜ρ' = argRegs [k]⌝ * ((nextPow2MaskSpec w).pre k [k] * 1))
        (randBelow m rbm)
        (fun o _ => (randBelowSpec w).post k [k] o.value)
        ((((argsSize [.reg 0] + 1 : ℕ) + ((13 * Nat.clog 2 k + 16 : ℕ) : ENNReal)) + 1) +
          (((argsSize [.reg 0, .reg 1] + 1 : ℕ) + 35) + 1 + 2)) := by
      unfold randBelow
      refine TriE.seq hcall1 ?_ ?_
      · refine TriE.exists_pre fun mask => ?_
        refine (TriE.pure_pre (φ := mask = 2 ^ Nat.clog 2 k - 1)
          (P := fun ρ' => ⌜ρ' = Function.update (argRegs [k]) 1 mask⌝ *
            ((randBelowMaskSpec w).pre (k, Nat.clog 2 k) [k, 2 ^ Nat.clog 2 k - 1] * 1))
          fun hmask => ?_).mono_pre fun ρ' h' c' H => ?_
        · refine TriE.seq (hcall2 mask hmask) ?_ ?_
          · refine TriE.exists_pre fun v => ?_
            refine (TriE.pure_pre (φ := v < k)
              (P := fun ρ' => ⌜ρ' = Function.update (Function.update (argRegs [k]) 1 mask) 2 v⌝ * 1)
              fun hv => hret mask v hv).mono_pre fun ρ' h' c' H => ?_
            obtain ⟨⟨-, hρ''⟩, H2⟩ := Assn.pure_mul_apply.mp H
            obtain ⟨⟨-, hv⟩, h1e, hc1⟩ := Assn.pure_mul_apply.mp H2
            exact Assn.pure_mul_apply.mpr ⟨hv, Assn.pure_mul_apply.mpr ⟨hρ'', h1e, hc1⟩⟩
          · intro v ρ' h' c' hbot
            rw [Assn.iSup_apply] at hbot
            obtain ⟨_, hbot'⟩ := hbot
            exact Outcome.noConfusion (Assn.pure_mul_apply.mp hbot').1.1
        · obtain ⟨⟨-, hρ'⟩, H2⟩ := Assn.pure_mul_apply.mp H
          obtain ⟨⟨-, hmask⟩, h1e, hc1⟩ := Assn.pure_mul_apply.mp H2
          subst h1e; subst hc1
          refine Assn.pure_mul_apply.mpr ⟨hmask, Assn.pure_mul_apply.mpr ⟨hρ', ?_⟩⟩
          simp only [randBelowMaskSpec, Assn.mul_apply, Assn.pure_apply]
          exact ⟨Heap.empty, Heap.empty, 0, 0, Heap.disjoint_empty_left Heap.empty,
            by simp, by simp, ⟨⟨trivial, hk1, hkb, hclog_le, hw1⟩, rfl, rfl⟩, rfl, rfl⟩
      · intro v ρ' h' c' hbot
        rw [Assn.iSup_apply] at hbot
        obtain ⟨_, hbot'⟩ := hbot
        exact Outcome.noConfusion (Assn.pure_mul_apply.mp hbot').1.1
    refine (hbody.mono_pre fun ρ' h' c' h1 => ?_).mono_bound ?_
    · obtain ⟨hρ', h1e, hc1⟩ := Assn.pure_mul_apply.mp h1
      subst h1e; subst hc1
      refine Assn.pure_mul_apply.mpr ⟨hρ', ?_⟩
      simp only [nextPow2MaskSpec, Assn.mul_apply, Assn.pure_apply]
      exact ⟨Heap.empty, Heap.empty, 0, 0, Heap.disjoint_empty_left Heap.empty,
        by simp, by simp, ⟨⟨trivial, hk1, hw1⟩, rfl, rfl⟩, rfl, rfl⟩
    · simp only [argsSize, Expr.size]
      push_cast
      calc ((1 + 0 + 1 : ℕ) + (13 * (Nat.clog 2 k : ENNReal) + 16) + 1) +
            (((1 + (1 + 0) + 1 : ℕ) + 35) + 1 + 2)
          = 13 * (Nat.clog 2 k : ENNReal) + 60 := by push_cast; ring
        _ ≤ 13 * (Nat.clog 2 k : ENNReal) + 62 := by gcongr; norm_num
  · obtain ⟨rfl, H2⟩ := Assn.pure_mul_apply.mp H
    obtain ⟨hρ, H3⟩ := Assn.pure_mul_apply.mp H2
    simp only [randBelowSpec, Assn.pure_apply] at H3
    obtain ⟨⟨hargs, hk1, hw1⟩, rfl, rfl⟩ := H3
    exact Assn.pure_mul_apply.mpr ⟨⟨hρ, hargs, hk1, hw1⟩, Assn.pure_mul_apply.mpr ⟨rfl, rfl, rfl⟩⟩

/-- Module containing `nextPow2Mask`, `randBelowMask`, and `randBelow`. -/
def uniformMod : Module String :=
  ⟨[("nextPow2Mask", fun _ => nextPow2Mask),
    ("randBelowMask", fun _ => randBelowMask),
    ("randBelow", fun idx => randBelow (idx "nextPow2Mask") (idx "randBelowMask"))]⟩

/-- Every procedure of `uniformMod` meets its expected-cost specification in any program that
places the module. -/
theorem uniformMod_meetsE {w : ℕ} {p : Program} {idx : String → ℕ} (hp : uniformMod.Placed p idx) :
    MeetsO w p (idx "nextPow2Mask") (nextPow2MaskSpec w) (fun k _ => Nat.clog 2 k + 1) ∧
    MeetsE w p (idx "randBelowMask") (randBelowMaskSpec w)
      (fun kb _ => 15 + 10 * ((2 ^ kb.2 : ENNReal) / (kb.1 : ENNReal))) ∧
    MeetsE w p (idx "randBelow") (randBelowSpec w)
      (fun k _ => ((13 * Nat.clog 2 k + 62 : ℕ) : ENNReal)) := by
  have hm := hp.get (n := "nextPow2Mask") (b := fun _ => nextPow2Mask) (by simp [uniformMod])
  have hrbm := hp.get (n := "randBelowMask") (b := fun _ => randBelowMask) (by simp [uniformMod])
  have hrb := hp.get (n := "randBelow")
    (b := fun idx => randBelow (idx "nextPow2Mask") (idx "randBelowMask")) (by simp [uniformMod])
  exact ⟨nextPow2Mask_meetsO hm, randBelowMask_meetsE hrbm, randBelow_meetsE hrb hm hrbm⟩

/-! ### Private-region oracle specs for `randBelow` and `uniformMod` -/

/-- `randBelow` uses no memory operations. -/
theorem randBelow_noMem (m rbm : ℕ) : NoMemStmt (randBelow m rbm) := by
  simp [randBelow, NoMemStmt, NoMemExpr]

/-- Every procedure reachable from a `randBelow` slot (calling `nextPow2Mask` and `randBelowMask`)
is memory-free. -/
theorem randBelow_noMemReachable {p : Program} {f m rbm : ℕ}
    (hp : p.procs[f]? = some (randBelow m rbm))
    (hm : p.procs[m]? = some nextPow2Mask)
    (hrbm : p.procs[rbm]? = some randBelowMask) : NoMemReachable p f := by
  intro g hr
  have hmem : g = f ∨ g = m ∨ g = rbm := by
    induction hr with
    | refl => exact Or.inl rfl
    | step _ hproc hdir ih =>
      rcases ih with rfl | rfl | rfl
      · rw [hp, Option.some.injEq] at hproc; subst hproc
        simp only [randBelow, Stmt.DirectCalls] at hdir
        rcases hdir with rfl | rfl | hbot
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · cases hbot
      · rw [hm, Option.some.injEq] at hproc; subst hproc
        simp [nextPow2Mask, Stmt.DirectCalls] at hdir
      · rw [hrbm, Option.some.injEq] at hproc; subst hproc
        simp [randBelowMask, Stmt.DirectCalls] at hdir
  intro body hbody
  rcases hmem with rfl | rfl | rfl
  · rw [hp, Option.some.injEq] at hbody; subst hbody; exact randBelow_noMem m rbm
  · rw [hm, Option.some.injEq] at hbody; subst hbody; exact nextPow2Mask_noMem
  · rw [hrbm, Option.some.injEq] at hbody; subst hbody; exact randBelowMask_noMem

/-- Private-region `OMeetsE` spec for `randBelow` under `Oracle.priv isPriv`. -/
theorem randBelow_omeetsE_priv {w : ℕ} {p : Program} {f m rbm : ℕ}
    (hp : p.procs[f]? = some (randBelow m rbm))
    (hm : p.procs[m]? = some nextPow2Mask)
    (hrbm : p.procs[rbm]? = some randBelowMask) (isPriv : ℕ → Bool) :
    OMeetsE (Oracle.priv isPriv) w p f ((randBelowSpec w).toOSpec Unit)
      (fun k _ _ => ((13 * Nat.clog 2 k + 62 : ℕ) : ENNReal)) :=
  (randBelow_meetsE hp hm hrbm).toOracle_priv_of_noMem
    (randBelow_noMemReachable hp hm hrbm) isPriv

/-- Private-region oracle specifications for every procedure of `uniformMod`. -/
theorem uniformMod_omeets_priv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : uniformMod.Placed p idx) (isPriv : ℕ → Bool) :
    OMeetsO (Oracle.priv isPriv) w p (idx "nextPow2Mask")
      ((nextPow2MaskSpec w).toOSpec Unit) (fun k _ => Nat.clog 2 k + 1) ∧
    OMeetsE (Oracle.priv isPriv) w p (idx "randBelowMask")
      ((randBelowMaskSpec w).toOSpec Unit)
      (fun kb _ _ => 15 + 10 * ((2 ^ kb.2 : ENNReal) / (kb.1 : ENNReal))) ∧
    OMeetsTail (Oracle.priv isPriv) w p (idx "randBelowMask")
      ((randBelowMaskSpec w).toOSpec Unit)
      (fun kb _ _ => 25 * ((2 ^ kb.2 : ℝ) / (kb.1 : ℝ))) (fun _ _ _ => 1) ∧
    OMeetsE (Oracle.priv isPriv) w p (idx "randBelow")
      ((randBelowSpec w).toOSpec Unit)
      (fun k _ _ => ((13 * Nat.clog 2 k + 62 : ℕ) : ENNReal)) := by
  have hm := hp.get (n := "nextPow2Mask") (b := fun _ => nextPow2Mask) (by simp [uniformMod])
  have hrbm := hp.get (n := "randBelowMask") (b := fun _ => randBelowMask) (by simp [uniformMod])
  have hrb := hp.get (n := "randBelow")
    (b := fun idx => randBelow (idx "nextPow2Mask") (idx "randBelowMask")) (by simp [uniformMod])
  exact ⟨nextPow2Mask_omeetsO_priv hm isPriv,
    randBelowMask_omeetsE_priv hrbm isPriv,
    randBelowMask_omeetsTail_priv hrbm isPriv,
    randBelow_omeetsE_priv hrb hm hrbm isPriv⟩

end Vizing
