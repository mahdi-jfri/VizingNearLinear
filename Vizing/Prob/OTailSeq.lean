module

public import Vizing.Prob.OStages

/-!
# Oracle-parametric sequential, loop, and recursive Proposition 10.3 rules

Lifts `Vizing/Prob/TailSeq.lean` to an arbitrary `Oracle σ` (`WordRAM/Oracle.lean`):
* `OTriStages.seq`: sequential composition of prefix filtrations.
* `OTriStages.loop_nat`: bounded loop rule (Lemma C.4).
* `omeetsStages_of_rec`: recursive procedures in execution order (Lemma 10.4).
* `OMeetsStages.prop_10_3`: Proposition 10.3 on an `OMeetsStages` procedure.
* `OTriTail.seq_prop_10_3`, `OTriTail.loop_nat_prop_10_3`: direct `OTriTail` corollaries.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

namespace OTriStages

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-! ### Sequential composition of prefix filtrations (`OTriStages.seq`) -/

/-- **Oracle-parametric sequential composition of `OTriStages`**. -/
theorem seq {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {k₁ k₂ : ℕ} {α₁ β₁ : Fin k₁ → ℝ} {α₂ β₂ : Fin k₂ → ℝ} {D₁ D₂ : ℕ}
    (hα₂ : ∀ j, 0 < α₂ j)
    (hs : OTriStages O w p P s R k₁ α₁ β₁ D₁)
    (ht : OTriStages O w p (R .normal) t Q k₂ α₂ β₂ D₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriStages O w p P (.seq s t) Q (k₁ + k₂) (Fin.append α₁ α₂) (Fin.append β₁ β₂)
      (D₁ + D₂ + 1) := by
  classical
  intro st ds h hf c hc hPre hd hin hok hw
  obtain ⟨W₁⟩ := hs st ds h hf c hc hPre hd hin hok hw
  let τ₁ : (ℕ → Bool) → Option (ℕ × (Outcome × State × σ × ℕ)) := fun ω =>
    if hq : ∃ q, W₁.pos k₁ ω = some q then
      let q := hq.choose
      let hex := W₁.end_ok ω q hq.choose_spec
      some (q, (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose))
    else none
  have hτ₁_map : ∀ ω, (τ₁ ω).map Prod.fst = W₁.pos k₁ ω := fun ω => by
    dsimp only [τ₁]
    split_ifs with hq
    · rw [Option.map_some]; exact hq.choose_spec.symm
    · cases h1 : W₁.pos k₁ ω with
      | none => rfl
      | some q => exact absurd ⟨q, h1⟩ hq
  have hτ₁_some : ∀ ω q o st₁ ds₁ cost₁, τ₁ ω = some (q, (o, st₁, ds₁, cost₁)) →
      W₁.pos k₁ ω = some q ∧ RunsO O w p ω s st ds o st₁ ds₁ cost₁ ∧ st₁.pos = q ∧
      (∃ h₁, (R o st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧
        h₁.AddrOkO O.isPriv w) ∧
      (cost₁ : ℝ) ≤ (∑ i : Fin k₁, W₁.X i ω) + (D₁ : ℝ) := by
    intro ω q o st₁ ds₁ cost₁ hω
    dsimp only [τ₁] at hω
    split_ifs at hω with hq
    simp only [Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hω
    have hex :=
      (W₁.end_ok ω hq.choose hq.choose_spec).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨h₁, hr, hpos, hpost, hd₁, hin₁, hok₁, hle⟩ := hex
    exact ⟨hq.choose_spec, hr, hpos, ⟨h₁, hpost, hd₁, hin₁, hok₁⟩, hle⟩
  have hτ₁_prefix : PrefixDetermined τ₁ := by
    intro ω ω' q x hω heq
    rcases x with ⟨o, st₁, ds₁, cost₁⟩
    obtain ⟨hq, hr, hpos, -, -⟩ := hτ₁_some ω q o st₁ ds₁ cost₁ hω
    have hq' : W₁.pos k₁ ω' = some q := W₁.pos_prefix k₁ hq heq
    have hr' : RunsO O w p ω' s st ds o st₁ ds₁ cost₁ :=
      hr.congr_bits fun j _ hj => heq j (hpos ▸ hj)
    have hex' : ∃ q', W₁.pos k₁ ω' = some q' := ⟨q, hq'⟩
    dsimp only [τ₁]
    rw [dite_eq_left_of_eq_true (eq_true hex')]
    have hqq : hex'.choose = q := Option.some.inj (hex'.choose_spec.symm.trans hq')
    have hspec' :=
      (W₁.end_ok ω' hex'.choose hex'.choose_spec).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hdet := hspec'.det hr'
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨hqq, hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2⟩
  have hτ₁_dep : DependsOn τ₁ {j | st.pos ≤ j} := by
    intro ω₁ ω₂ heq
    have hpos_eq : W₁.pos k₁ ω₁ = W₁.pos k₁ ω₂ := W₁.pos_dep k₁ heq
    cases h1 : τ₁ ω₁ with
    | none =>
      cases h2 : τ₁ ω₂ with
      | none => rfl
      | some qx =>
        have hm := hτ₁_map ω₁; rw [h1] at hm
        have hm2 := hτ₁_map ω₂; rw [h2] at hm2
        rw [← hm, ← hm2] at hpos_eq; cases hpos_eq
    | some qx =>
      rcases qx with ⟨q, o, st₁, ds₁, cost₁⟩
      obtain ⟨hq₁, hr₁, -, -, -⟩ := hτ₁_some ω₁ q o st₁ ds₁ cost₁ h1
      have hq₂ : W₁.pos k₁ ω₂ = some q := hpos_eq.symm.trans hq₁
      have hr₂ : RunsO O w p ω₂ s st ds o st₁ ds₁ cost₁ :=
        hr₁.congr_bits_ge fun j hj => (heq j hj).symm
      have hex₂ : ∃ q', W₁.pos k₁ ω₂ = some q' := ⟨q, hq₂⟩
      symm
      dsimp only [τ₁]
      rw [dite_eq_left_of_eq_true (eq_true hex₂)]
      have hqq : hex₂.choose = q := Option.some.inj (hex₂.choose_spec.symm.trans hq₂)
      have hspec₂ :=
        (W₁.end_ok ω₂ hex₂.choose hex₂.choose_spec).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hdet := hspec₂.det hr₂
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨hqq, hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2⟩
  let GoodNorm (st₁ : State) (ds₁ : σ) : Prop :=
    WordsOk w st₁ ∧
    ∃ h₁, (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧
      h₁.AddrOkO O.isPriv w
  have hW₂_exists : ∀ st₁ ds₁, GoodNorm st₁ ds₁ →
      Nonempty (OStageWitness O w p t Q st₁ ds₁ hf k₂ α₂ β₂ D₂) := by
    intro st₁ ds₁ ⟨hw₁, h₁, hq₁, hd₁, hin₁, hok₁⟩
    obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hRr, hcg⟩ := hq₁
    have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
    rw [Heap.disjoint_union_left] at hd₁
    rw [Heap.union_assoc] at hin₁
    rw [Heap.addrOkO_union] at hok₁
    obtain ⟨W₂⟩ := ht st₁ ds₁ h_r (h_g.union hf) c_r hcr hRr
      (Heap.disjoint_union_right.mpr ⟨hd_rg, hd₁.1⟩) hin₁ hok₁.1 hw₁
    refine ⟨{ W₂ with end_ok := fun ω q hq => ?_ }⟩
    obtain ⟨o₂, st₂, ds₂, cost₂, h₂, hr₂, hpos₂, hpost₂, hd₂, hin₂, hok₂, hle₂⟩ := W₂.end_ok ω q hq
    have hend : OEndsAt O w p ω t Q st₁ ds₁ (h_g.union hf) cost₂ :=
      ⟨o₂, st₂, ds₂, h₂, hr₂, hpost₂, hd₂, hin₂, hok₂⟩
    obtain ⟨o₂', st₂', ds₂', h₂', hr₂', hpost₂', hd₂', hin₂', hok₂'⟩ :=
      (hend.frame_gc hok₁.2 hd₁.2).mono_post fun _ _ _ => le_rfl
    have hdet := hr₂'.det hr₂
    exact ⟨o₂', st₂', ds₂', cost₂, h₂', hr₂', hdet.2.1.symm ▸ hpos₂,
      hpost₂', hd₂', hin₂', hok₂', hle₂⟩
  let W₂Of (st₁ : State) (ds₁ : σ) (hg : GoodNorm st₁ ds₁) :
      OStageWitness O w p t Q st₁ ds₁ hf k₂ α₂ β₂ D₂ :=
    (hW₂_exists st₁ ds₁ hg).some
  let pos : ℕ → (ℕ → Bool) → Option ℕ := fun i ω =>
    if i < k₁ then W₁.pos i ω
    else match τ₁ ω with
      | none => none
      | some (q₁, .returned _, _, _, _) => some q₁
      | some (_, .normal, st₁, ds₁, _) =>
          if hg : GoodNorm st₁ ds₁ then (W₂Of st₁ ds₁ hg).pos (i - k₁) ω else none
  let X : Fin (k₁ + k₂) → (ℕ → Bool) → ℝ := fun i ω =>
    if hi : i.val < k₁ then W₁.X ⟨i.val, hi⟩ ω
    else match τ₁ ω with
      | some (_, .normal, st₁, ds₁, _) =>
          if hg : GoodNorm st₁ ds₁ then (W₂Of st₁ ds₁ hg).X ⟨i.val - k₁, by omega⟩ ω else 0
      | _ => 0
  have hτ₁_goodNorm : ∀ ω q₁ st₁ ds₁ cost₁,
      τ₁ ω = some (q₁, (.normal, st₁, ds₁, cost₁)) → GoodNorm st₁ ds₁ := by
    intro ω q₁ st₁ ds₁ cost₁ hω
    obtain ⟨_, hr, _, hgood, -⟩ := hτ₁_some ω q₁ .normal st₁ ds₁ cost₁ hω
    exact ⟨(RunsO.wordsOk hr hw).1, hgood⟩
  have hpos_ge_τ₁ : ∀ i ω q, k₁ ≤ i → pos i ω = some q →
      ∃ q₁ o st₁ ds₁ cost₁, τ₁ ω = some (q₁, (o, st₁, ds₁, cost₁)) ∧ q₁ ≤ q := by
    intro i ω q hi hq
    simp only [pos, show ¬ (i < k₁) by omega, ↓reduceIte] at hq
    cases hτ : τ₁ ω with
    | none => simp [hτ] at hq
    | some qx =>
      rcases qx with ⟨q₁, o, st₁, ds₁, cost₁⟩
      cases o with
      | returned v =>
        simp only [hτ, Option.some.injEq] at hq
        exact ⟨q₁, .returned v, st₁, ds₁, cost₁, rfl, by omega⟩
      | normal =>
        have hg := hτ₁_goodNorm ω q₁ st₁ ds₁ cost₁ hτ
        simp only [hτ, hg, ↓reduceDIte] at hq
        obtain ⟨_, _, hpos₁, -, -⟩ := hτ₁_some ω q₁ .normal st₁ ds₁ cost₁ hτ
        exact ⟨q₁, .normal, st₁, ds₁, cost₁, rfl, hpos₁ ▸ (W₂Of st₁ ds₁ hg).pos_ge (i - k₁) ω q hq⟩
  have hpos_ge : ∀ i ω q, pos i ω = some q → st.pos ≤ q := by
    intro i ω q hq
    by_cases hi : i < k₁
    · simp only [pos, hi, ↓reduceIte] at hq; exact W₁.pos_ge i ω q hq
    · obtain ⟨q₁, o, st₁, ds₁, cost₁, hτ, hq₁q⟩ := hpos_ge_τ₁ i ω q (not_lt.mp hi) hq
      obtain ⟨hq₁, -, -, -, -⟩ := hτ₁_some ω q₁ o st₁ ds₁ cost₁ hτ
      exact le_trans (W₁.pos_ge k₁ ω q₁ hq₁) hq₁q
  have hpos_dep : ∀ i, DependsOn (pos i) {j | st.pos ≤ j} := by
    intro i ω₁ ω₂ heq
    by_cases hi : i < k₁
    · simp only [pos, hi, ↓reduceIte]; exact W₁.pos_dep i heq
    · simp only [pos, hi, ↓reduceIte]
      have hτeq : τ₁ ω₁ = τ₁ ω₂ := hτ₁_dep heq
      rw [hτeq]
      cases hτ : τ₁ ω₂ with
      | none => rfl
      | some qx =>
        rcases qx with ⟨q₁, o, st₁, ds₁, cost₁⟩
        cases o with
        | returned v => rfl
        | normal =>
          have hg := hτ₁_goodNorm ω₂ q₁ st₁ ds₁ cost₁ hτ
          simp only [hg, ↓reduceDIte]
          obtain ⟨_, hr, -, -, -⟩ := hτ₁_some ω₂ q₁ .normal st₁ ds₁ cost₁ hτ
          exact (W₂Of st₁ ds₁ hg).pos_dep (i - k₁) fun j hj => heq j (le_trans hr.pos_le hj)
  have hpos_prefix : ∀ i, PrefixPos (pos i) := by
    intro i ω ω' q hq heq
    by_cases hi : i < k₁
    · simp only [pos, hi, ↓reduceIte] at hq ⊢; exact W₁.pos_prefix i hq heq
    · obtain ⟨q₁, o, st₁, ds₁, cost₁, hτ, hq₁q⟩ := hpos_ge_τ₁ i ω q (not_lt.mp hi) hq
      have hτ' : τ₁ ω' = some (q₁, (o, st₁, ds₁, cost₁)) :=
        hτ₁_prefix hτ fun j hj => heq j (lt_of_lt_of_le hj hq₁q)
      simp only [pos, hi, ↓reduceIte, hτ, hτ'] at hq ⊢
      cases o with
      | returned v => exact hq
      | normal =>
        have hg := hτ₁_goodNorm ω q₁ st₁ ds₁ cost₁ hτ
        simp only [hg, ↓reduceDIte] at hq ⊢
        exact (W₂Of st₁ ds₁ hg).pos_prefix (i - k₁) hq heq
  have hpos_mono : ∀ i ω q₂, pos (i + 1) ω = some q₂ → ∃ q₁ ≤ q₂, pos i ω = some q₁ := by
    intro i ω q₂ hq₂
    by_cases hi1 : i + 1 < k₁
    · have hi : i < k₁ := by omega
      simp only [pos, hi1, hi, ↓reduceIte] at hq₂ ⊢
      exact W₁.pos_mono i ω q₂ hq₂
    · by_cases hi : i < k₁
      · have hik : i + 1 = k₁ := by omega
        obtain ⟨q_mid, o, st₁, ds₁, cost₁, hτ, hmid_le⟩ := hpos_ge_τ₁ (i + 1) ω q₂ (by omega) hq₂
        obtain ⟨hq_mid, -, -, -, -⟩ := hτ₁_some ω q_mid o st₁ ds₁ cost₁ hτ
        obtain ⟨q₁, h1, hpos_i⟩ := W₁.pos_mono i ω q_mid (hik.symm ▸ hq_mid)
        refine ⟨q₁, le_trans h1 hmid_le, ?_⟩
        simp only [pos, hi, ↓reduceIte, hpos_i]
      · obtain ⟨q_mid, o, st₁, ds₁, cost₁, hτ, -⟩ := hpos_ge_τ₁ (i + 1) ω q₂ (by omega) hq₂
        simp only [pos, hi1, hi, ↓reduceIte, hτ] at hq₂ ⊢
        cases o with
        | returned v => exact ⟨q₂, le_rfl, hq₂⟩
        | normal =>
          have hg := hτ₁_goodNorm ω q_mid st₁ ds₁ cost₁ hτ
          simp only [hg, ↓reduceDIte] at hq₂ ⊢
          have heq : i + 1 - k₁ = (i - k₁) + 1 := by omega
          rw [heq] at hq₂
          exact (W₂Of st₁ ds₁ hg).pos_mono (i - k₁) ω q₂ hq₂
  refine ⟨{
    pos := pos
    X := X
    pos_ge := hpos_ge
    pos_dep := hpos_dep
    pos_prefix := hpos_prefix
    pos_mono := hpos_mono
    X_meas := fun i => by
      by_cases hi : i.val < k₁
      · have hXeq : X i = W₁.X ⟨i.val, hi⟩ := by ext ω; simp [X, hi]
        rw [hXeq]
        refine (W₁.X_meas ⟨i.val, hi⟩).mono ?_ le_rfl
        refine stoppedAlgebra_mono fun ω q₂ hq₂ => ?_
        by_cases hi1 : i.val + 1 < k₁
        · simp only [pos, hi1, ↓reduceIte] at hq₂; exact ⟨q₂, le_rfl, hq₂⟩
        · have hik : i.val + 1 = k₁ := by omega
          obtain ⟨q_mid, o, st₁, ds₁, cost₁, hτ, hmid_le⟩ :=
            hpos_ge_τ₁ (i.val + 1) ω q₂ (by omega) hq₂
          obtain ⟨hq_mid, -, -, -, -⟩ := hτ₁_some ω q_mid o st₁ ds₁ cost₁ hτ
          exact ⟨q_mid, hmid_le, hik.symm ▸ hq_mid⟩
      · have hm0 : Measurable (X i) := by
          let g : Outcome × State × σ × ℕ → (ℕ → Bool) → ℝ := fun x ω =>
            match x.1 with
            | .returned _ => 0
            | .normal => if hg : GoodNorm x.2.1 x.2.2.1 then
                (W₂Of x.2.1 x.2.2.1 hg).X ⟨i.val - k₁, by omega⟩ ω else 0
          have hm := measurable_match_prefixDetermined_fun τ₁ hτ₁_prefix (0 : ℝ) g fun ω q x hτ => by
            rcases x with ⟨o, st₁, ds₁, cost₁⟩
            cases o with
            | returned v => exact measurable_const
            | normal =>
              have hg := hτ₁_goodNorm ω q st₁ ds₁ cost₁ hτ
              dsimp only [g]
              simp only [hg, ↓reduceDIte]
              exact ((W₂Of st₁ ds₁ hg).X_meas ⟨i.val - k₁, by omega⟩).mono (stoppedAlgebra_le _) le_rfl
          refine Eq.mp (congrArg Measurable (funext fun ω => ?_)) hm
          simp only [X, hi, ↓reduceDIte]
          cases hτ : τ₁ ω with
          | none => rfl
          | some qx =>
            rcases qx with ⟨q₁, o, st₁, ds₁, cost₁⟩
            cases o <;> rfl
        refine measurable_stoppedAlgebra_of_prefix hm0 fun ω ω' q hq heq => ?_
        obtain ⟨q₁, o, st₁, ds₁, cost₁, hτ, hq₁q⟩ := hpos_ge_τ₁ (i.val + 1) ω q (by omega) hq
        have hτ' : τ₁ ω' = some (q₁, (o, st₁, ds₁, cost₁)) :=
          hτ₁_prefix hτ fun j hj => heq j (lt_of_lt_of_le hj hq₁q)
        simp only [X, hi, ↓reduceDIte, hτ, hτ']
        cases o with
        | returned v => rfl
        | normal =>
          have hg := hτ₁_goodNorm ω q₁ st₁ ds₁ cost₁ hτ
          simp only [hg, ↓reduceDIte]
          simp only [pos, show ¬ (i.val + 1 < k₁) by omega, ↓reduceIte, hτ, hg, ↓reduceDIte] at hq
          have heq' : i.val + 1 - k₁ = (i.val - k₁) + 1 := by omega
          rw [heq'] at hq
          exact eq_of_measurable_stoppedAlgebra ((W₂Of st₁ ds₁ hg).X_meas ⟨i.val - k₁, by omega⟩) hq heq
    X_nonneg := fun i ω => by
      dsimp only [X]; split_ifs with hi
      · exact W₁.X_nonneg ⟨i.val, hi⟩ ω
      · cases τ₁ ω with
        | none => exact le_rfl
        | some qx =>
          rcases qx with ⟨_, o, st₁, ds₁, _⟩
          cases o with
          | returned _ => exact le_rfl
          | normal =>
            dsimp only
            split_ifs with hg
            · exact (W₂Of st₁ ds₁ hg).X_nonneg ⟨i.val - k₁, by omega⟩ ω
            · exact le_rfl
    X_tail := fun i δ hδ A hA => by
      by_cases hi : i.val < k₁
      · let j : Fin k₁ := ⟨i.val, hi⟩
        have hpos_eq : pos i.val = W₁.pos j.val := by ext ω; simp [pos, hi, j]
        have hXeq : X i = W₁.X j := by ext ω; simp [X, hi, j]
        have hi_eq : i = Fin.castAdd k₂ j := by ext; rfl
        have hαj : Fin.append α₁ α₂ i = α₁ j := by rw [hi_eq, Fin.append_left]
        have hβj : Fin.append β₁ β₂ i = β₁ j := by rw [hi_eq, Fin.append_left]
        rw [hpos_eq] at hA
        rw [hXeq, hαj, hβj]
        exact W₁.X_tail j δ hδ A hA
      · let j : Fin k₂ := ⟨i.val - k₁, by omega⟩
        have hi_eq : i = Fin.natAdd k₁ j := by ext; dsimp [j]; omega
        have hαj_eq : Fin.append α₁ α₂ i = α₂ j := by rw [hi_eq, Fin.append_right]
        have hβj_eq : Fin.append β₁ β₂ i = β₂ j := by rw [hi_eq, Fin.append_right]
        rw [hαj_eq, hβj_eq]
        have hαj : 0 < α₂ j := hα₂ j
        have hle_enn : coins (A ∩ {ω | (1 + δ) * α₂ j ≤ X (Fin.natAdd k₁ j) ω}) ≤
            ENNReal.ofReal (Real.exp (-δ * β₂ j)) * coins A := by
          refine coins_inter_le_of_prefix_pieces τ₁ hτ₁_prefix hA.1 _ ?_ ?_
          · have hempty :
                A ∩ {ω | τ₁ ω = none} ∩ {ω | (1 + δ) * α₂ j ≤ X (Fin.natAdd k₁ j) ω} = ∅ := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨_, hnone⟩, hge⟩
              simp only [X, Fin.val_natAdd, show ¬ (k₁ + j.val < k₁) by omega, ↓reduceDIte, hnone] at hge
              have : 0 < (1 + δ) * α₂ j := by positivity
              linarith
            rw [hempty, measure_empty]; exact zero_le
          · intro q₁ b₁ x hx
            rcases x with ⟨o, st₁, ds₁, cost₁⟩
            have hτ_on : ∀ ω ∈ prefixCyl q₁ b₁, τ₁ ω = some (q₁, (o, st₁, ds₁, cost₁)) := fun ω hω =>
              hτ₁_prefix hx fun l hl => by simp [prefixExtend, hl, hω ⟨l, hl⟩]
            cases o with
            | returned v =>
              have hempty :
                  (A ∩ prefixCyl q₁ b₁) ∩ {ω | (1 + δ) * α₂ j ≤ X (Fin.natAdd k₁ j) ω} = ∅ := by
                ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨⟨_, hωc⟩, hge⟩
                simp only [X, Fin.val_natAdd, show ¬ (k₁ + j.val < k₁) by omega, ↓reduceDIte,
                  hτ_on ω hωc] at hge
                have : 0 < (1 + δ) * α₂ j := by positivity
                linarith
              rw [hempty, measure_empty]; exact zero_le
            | normal =>
              have hg := hτ₁_goodNorm (prefixExtend q₁ b₁) q₁ st₁ ds₁ cost₁ hx
              obtain ⟨_, _, hpos₁, -, -⟩ := hτ₁_some (prefixExtend q₁ b₁) q₁ .normal st₁ ds₁ cost₁ hx
              have hAp_meas :
                  MeasurableSet[stoppedAlgebra ((W₂Of st₁ ds₁ hg).pos j.val)] (A ∩ prefixCyl q₁ b₁) := by
                refine ⟨hA.1.inter (prefixCyl_measurable q₁ b₁), fun ω ω' q₂ hq₂ heq => ?_⟩
                have hq₁₂ : q₁ ≤ q₂ := hpos₁ ▸ (W₂Of st₁ ds₁ hg).pos_ge j.val ω q₂ hq₂
                have hcyl : ω ∈ prefixCyl q₁ b₁ ↔ ω' ∈ prefixCyl q₁ b₁ := by
                  constructor
                  · intro h l; rw [heq l.1 (lt_of_lt_of_le l.isLt hq₁₂), h l]
                  · intro h l; rw [← heq l.1 (lt_of_lt_of_le l.isLt hq₁₂), h l]
                by_cases hωc : ω ∈ prefixCyl q₁ b₁
                · have hω'c : ω' ∈ prefixCyl q₁ b₁ := hcyl.mp hωc
                  have hpos_comb : pos i.val ω = some q₂ := by
                    simp only [pos, hi, ↓reduceIte, hτ_on ω hωc, hg, ↓reduceDIte]
                    exact hq₂
                  have hAiff := hA.2 ω ω' q₂ hpos_comb heq
                  simp [hωc, hω'c, hAiff]
                · have hω'c : ω' ∉ prefixCyl q₁ b₁ := fun h => hωc (hcyl.mpr h)
                  simp [hωc, hω'c]
              have htail₂ := (W₂Of st₁ ds₁ hg).X_tail j δ hδ (A ∩ prefixCyl q₁ b₁) hAp_meas
              have hset_eq : (A ∩ prefixCyl q₁ b₁) ∩ {ω | (1 + δ) * α₂ j ≤ X (Fin.natAdd k₁ j) ω} =
                  (A ∩ prefixCyl q₁ b₁) ∩ {ω | (1 + δ) * α₂ j ≤ (W₂Of st₁ ds₁ hg).X j ω} := by
                ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨⟨hωA, hωc⟩, hge⟩
                  refine ⟨⟨hωA, hωc⟩, ?_⟩
                  simpa [X, Fin.val_natAdd, show ¬ (k₁ + j.val < k₁) by omega, hτ_on ω hωc, hg, j] using hge
                · rintro ⟨⟨hωA, hωc⟩, hge⟩
                  refine ⟨⟨hωA, hωc⟩, ?_⟩
                  simpa [X, Fin.val_natAdd, show ¬ (k₁ + j.val < k₁) by omega, hτ_on ω hωc, hg, j] using hge
              rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top coins _),
                ← ENNReal.ofReal_toReal (measure_ne_top coins (A ∩ prefixCyl q₁ b₁)),
                ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-δ * β₂ j))]
              exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using htail₂)
        have hfin : ENNReal.ofReal (Real.exp (-δ * β₂ j)) * coins A ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top coins A)
        have hr := ENNReal.toReal_mono hfin hle_enn
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          mul_comm (Real.exp (-δ * β₂ j))] at hr
        rw [hi_eq]
        simpa [measureReal_def] using hr
    end_ok := fun ω q hq => by
      obtain ⟨q₁, o₁, st₁, ds₁, cost₁, hτ, -⟩ := hpos_ge_τ₁ (k₁ + k₂) ω q (by omega) hq
      obtain ⟨_, hr₁, hpos₁, ⟨h₁, hpost₁, hd₁, hin₁, hok₁⟩, hle₁⟩ :=
        hτ₁_some ω q₁ o₁ st₁ ds₁ cost₁ hτ
      have hsum_X1 : ∑ i : Fin k₁, X (Fin.castAdd k₂ i) ω = ∑ i : Fin k₁, W₁.X i ω :=
        Finset.sum_congr rfl fun i _ => by simp [X, i.isLt]
      cases o₁ with
      | returned v =>
        simp only [pos, show ¬ (k₁ + k₂ < k₁) by omega, ↓reduceIte, hτ, Option.some.injEq] at hq
        refine ⟨.returned v, st₁, ds₁, cost₁ + 1, h₁,
          runsO_seq_iff.mpr (Or.inl ⟨v, cost₁, hr₁, rfl, rfl⟩), hpos₁.trans hq, ?_,
          hd₁, hin₁, hok₁, ?_⟩
        · rw [← Assn.mul_gc_mul_gc]
          exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hpost₁
        · rw [Fin.sum_univ_add, hsum_X1]
          have hsum_X2 : ∑ j : Fin k₂, X (Fin.natAdd k₁ j) ω = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [X, hτ]
          rw [hsum_X2, add_zero]
          push_cast; linarith
      | normal =>
        have hg := hτ₁_goodNorm ω q₁ st₁ ds₁ cost₁ hτ
        simp only [pos, show ¬ (k₁ + k₂ < k₁) by omega, ↓reduceIte, hτ, hg, ↓reduceDIte,
          Nat.add_sub_cancel_left] at hq
        obtain ⟨o₂, st₂, ds₂, cost₂, h₂, hr₂, hpos₂, hpost₂, hd₂, hin₂, hok₂, hle₂⟩ :=
          (W₂Of st₁ ds₁ hg).end_ok ω q hq
        refine ⟨o₂, st₂, ds₂, cost₁ + cost₂ + 1, h₂,
          runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, cost₁, cost₂, hr₁, hr₂, rfl⟩),
          hpos₂, hpost₂, hd₂, hin₂, hok₂, ?_⟩
        rw [Fin.sum_univ_add, hsum_X1]
        have hsum_X2 :
            ∑ j : Fin k₂, X (Fin.natAdd k₁ j) ω = ∑ j : Fin k₂, (W₂Of st₁ ds₁ hg).X j ω :=
          Finset.sum_congr rfl fun j _ => by simp [X, hτ, hg]
        rw [hsum_X2]
        push_cast; linarith
    end_ae := by
      have hsub : {ω | pos (k₁ + k₂) ω = none} ⊆
          {ω | W₁.pos k₁ ω = none} ∪ ({ω | (τ₁ ω).isSome} ∩ {ω | pos (k₁ + k₂) ω = none}) := by
        intro ω hnone
        cases hτ : τ₁ ω with
        | none => left; show W₁.pos k₁ ω = none; rw [← hτ₁_map ω, hτ]; rfl
        | some qx => right; exact ⟨by simp [hτ], hnone⟩
      have hnull₂ : coins ({ω | (τ₁ ω).isSome} ∩ {ω | pos (k₁ + k₂) ω = none}) = 0 := by
        refine coins_null_of_prefix_null τ₁ hτ₁_prefix fun ω q₁ x hτ => ?_
        rcases x with ⟨o₁, st₁, ds₁, cost₁⟩
        cases o₁ with
        | returned v =>
          refine ⟨∅, fun _ _ _ => rfl, measure_empty, fun ω' heq hnone => ?_⟩
          have hτ' := hτ₁_prefix hτ heq
          simp only [Set.mem_ofPred_eq, pos, show ¬ (k₁ + k₂ < k₁) by omega, ↓reduceIte, hτ'] at hnone
          cases hnone
        | normal =>
          have hg := hτ₁_goodNorm ω q₁ st₁ ds₁ cost₁ hτ
          obtain ⟨_, _, hpos₁, -, -⟩ := hτ₁_some ω q₁ .normal st₁ ds₁ cost₁ hτ
          refine ⟨{ω' | (W₂Of st₁ ds₁ hg).pos k₂ ω' = none}, ?_, (W₂Of st₁ ds₁ hg).end_ae,
            fun ω' heq hnone => ?_⟩
          · intro ω₁ ω₂ heq'
            show ((W₂Of st₁ ds₁ hg).pos k₂ ω₁ = none) = ((W₂Of st₁ ds₁ hg).pos k₂ ω₂ = none)
            rw [(W₂Of st₁ ds₁ hg).pos_dep k₂ fun j hj => heq' j (hpos₁ ▸ hj)]
          · have hτ' := hτ₁_prefix hτ heq
            simp only [Set.mem_ofPred_eq, pos, show ¬ (k₁ + k₂ < k₁) by omega, ↓reduceIte, hτ', hg,
              ↓reduceDIte, Nat.add_sub_cancel_left] at hnone ⊢
            exact hnone
      refine le_antisymm ?_ zero_le
      calc coins {ω | pos (k₁ + k₂) ω = none}
          ≤ coins {ω | W₁.pos k₁ ω = none} +
              coins ({ω | (τ₁ ω).isSome} ∩ {ω | pos (k₁ + k₂) ω = none}) :=
            le_trans (measure_mono hsub) (measure_union_le _ _)
        _ = 0 := by rw [W₁.end_ae, hnull₂, add_zero]
  }⟩

/-! ### Bounded loop rule (`OTriStages.loop_nat`) for Lemma C.4 -/

/-- **Oracle-parametric bounded loop rule for `OTriStages`**. -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {α β : ℕ → ℝ}
    (hα : ∀ m, 1 ≤ m → 0 < α m) (hβ : ∀ m, 1 ≤ m → 0 < β m)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ OTriTail O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I m ρ' ds') body
        (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds') fun u => Q (.returned u))
        (α m) (β m))) :
    ∀ n, OTriStages O w p (I n) (.loop e body) Q n
      (fun i : Fin n => α (n - i.val)) (fun i : Fin n => β (n - i.val))
      ((n + 1) * (e.size + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine of_regs fun ρ _ => of_oracle fun ds₀ => ?_
    obtain ⟨v, hev, hz, hnz⟩ := hI n ρ ds₀
    by_cases hv : v = 0
    · have h0 : OTriStages O w p
          (fun ρ' ds' => ⌜ds' = ds₀⌝ * (⌜ρ' = ρ⌝ * I n ρ' ds')) (.loop e body) Q
          0 Fin.elim0 Fin.elim0 ((n + 1) * (e.size + 1)) := by
        intro st ds h hf c hc hpre hd hin hok _
        obtain ⟨rfl, hpre'⟩ := Assn.pure_mul_apply.mp hpre
        obtain ⟨rfl, hIn⟩ := Assn.pure_mul_apply.mp hpre'
        have hval : e.evalOut w O.isPriv st = some 0 :=
          hv ▸ hev.eval rfl hIn hok hin.of_union_left
        have hq : (Q .normal st.regs ds * Assn.gc) h 0 := by
          obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, hcs, hQ1, hc2⟩ := hz hv h c hIn
          exact ⟨h₁, h₂, c₁, -c₁, hd12, rfl, by omega, hQ1,
            by show 0 ≤ -c₁; have : 0 ≤ c₂ := hc2; omega⟩
        refine ⟨{
          pos := fun _ _ => some st.pos
          X := Fin.elim0
          pos_ge := fun _ _ q hq' => by simp only [Option.some.injEq] at hq'; omega
          pos_dep := fun _ _ _ _ => rfl
          pos_prefix := fun _ => PrefixPos.const st.pos
          pos_mono := fun _ _ q hq' => ⟨q, le_rfl, hq'⟩
          X_meas := fun i => Fin.elim0 i
          X_nonneg := fun i => Fin.elim0 i
          X_tail := fun i => Fin.elim0 i
          end_ok := fun ω q hq' => by
            simp only [Option.some.injEq] at hq'
            refine ⟨.normal, st, ds, e.size + 1, h,
              runsO_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl, rfl⟩), hq', hq, hd, hin, hok, ?_⟩
            simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
            have hle : e.size + 1 ≤ (n + 1) * (e.size + 1) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
            exact_mod_cast hle
          end_ae := by simp
        }⟩
      have hpad := pad_left (α' := fun i : Fin n => α (n - i.val))
        (β' := fun i : Fin n => β (n - i.val))
        (fun i => hα (n - i.val) (by omega)) h0
      intro st ds h hf c hc hpre hd hin hok hw
      obtain ⟨W⟩ := hpad st ds h hf c hc hpre hd hin hok hw
      have hαeq : Fin.append (fun i : Fin n => α (n - i.val)) Fin.elim0 =
          fun i : Fin (n + 0) => α (n - i.val) := by
        ext i; have : i = Fin.castAdd 0 ⟨i.val, by omega⟩ := by ext; rfl
        rw [this, Fin.append_left]; rfl
      have hβeq : Fin.append (fun i : Fin n => β (n - i.val)) Fin.elim0 =
          fun i : Fin (n + 0) => β (n - i.val) := by
        ext i; have : i = Fin.castAdd 0 ⟨i.val, by omega⟩ := by ext; rfl
        rw [this, Fin.append_left]; rfl
      rw [hαeq, hβeq] at W
      exact ⟨W⟩
    · obtain ⟨hn0, hbody⟩ := hnz hv
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hbody' : OTriTail O w p
          (fun ρ' ds' => ⌜ds' = ds₀⌝ * (⌜ρ' = ρ⌝ * I (m + 1) ρ' ds')) body
          (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m + 1⌝ * I j ρ' ds') fun u => Q (.returned u))
          (α (m + 1)) (β (m + 1)) :=
        hbody.mono_pre fun ρ' ds' h' c' H => by
          obtain ⟨hds, H'⟩ := Assn.pure_mul_apply.mp H
          obtain ⟨hρ, hI'⟩ := Assn.pure_mul_apply.mp H'
          exact Assn.pure_mul_apply.mpr ⟨⟨hρ, hds⟩, hI'⟩
      have h1 : OTriStages O w p
          (fun ρ' ds' => ⌜ds' = ds₀⌝ * (⌜ρ' = ρ⌝ * I (m + 1) ρ' ds')) body
          (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m + 1⌝ * I j ρ' ds') fun u => Q (.returned u))
          1 (fun _ => α (m + 1)) (fun _ => β (m + 1)) 0 :=
        of_otriTail (hα (m + 1) (by omega)) (hβ (m + 1) (by omega)) hbody'
      have hcont : OTriStages O w p (fun ρ' ds' => ⨆ j, ⌜j < m + 1⌝ * I j ρ' ds') (.loop e body) Q
          m (fun i : Fin m => α (m - i.val)) (fun i : Fin m => β (m - i.val))
          ((m + 1) * (e.size + 1)) := by
        refine exists_pre fun j => pure_pre fun hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
        have hih_j := (ih j hj).mono_D (Nat.mul_le_mul_right _ (Nat.succ_le_succ hjm))
        have hpad := pad_left (m := m - j)
          (α' := fun i : Fin (m - j) => α (m - i.val))
          (β' := fun i : Fin (m - j) => β (m - i.val))
          (fun i => hα (m - i.val) (by omega)) hih_j
        have hlen : m - j + j = m := Nat.sub_add_cancel hjm
        intro st ds h hf c hc hpre hd hin hok hw
        obtain ⟨W⟩ := hpad st ds h hf c hc hpre hd hin hok hw
        have hαeq : Fin.append (fun i : Fin (m - j) => α (m - i.val))
            (fun i : Fin j => α (j - i.val)) =
            fun i : Fin (m - j + j) => α (m - i.val) := by
          ext i
          by_cases hi : i.val < m - j
          · have : i = Fin.castAdd j ⟨i.val, hi⟩ := by ext; rfl
            rw [this, Fin.append_left]; rfl
          · have : i = Fin.natAdd (m - j) ⟨i.val - (m - j), by omega⟩ := by ext; dsimp; omega
            rw [this, Fin.append_right]; congr 1; dsimp; omega
        have hβeq : Fin.append (fun i : Fin (m - j) => β (m - i.val))
            (fun i : Fin j => β (j - i.val)) =
            fun i : Fin (m - j + j) => β (m - i.val) := by
          ext i
          by_cases hi : i.val < m - j
          · have : i = Fin.castAdd j ⟨i.val, hi⟩ := by ext; rfl
            rw [this, Fin.append_left]; rfl
          · have : i = Fin.natAdd (m - j) ⟨i.val - (m - j), by omega⟩ := by ext; dsimp; omega
            rw [this, Fin.append_right]; congr 1; dsimp; omega
        rw [hαeq, hβeq] at W
        exact ⟨W.cast hlen (fun i => by simp [Fin.cast]) (fun i => by simp [Fin.cast]) rfl⟩
      have hseq := seq (fun i : Fin m => hα (m - i.val) (by omega)) h1 hcont
        (fun u ρ' ds' => Assn.le_mul_gc _)
      intro st ds h hf c hc hpre hd hin hok hw
      have hval : e.evalOut w O.isPriv st = some v := by
        obtain ⟨rfl, hpre'⟩ := Assn.pure_mul_apply.mp hpre
        obtain ⟨rfl, hIn⟩ := Assn.pure_mul_apply.mp hpre'
        exact hev.eval rfl hIn hok hin.of_union_left
      obtain ⟨W⟩ := hseq st ds h hf c hc hpre hd hin hok hw
      have hαeq : Fin.append (fun _ : Fin 1 => α (m + 1)) (fun i : Fin m => α (m - i.val)) =
          fun i : Fin (1 + m) => α (m + 1 - i.val) := by
        ext i
        by_cases hi : i.val = 0
        · have : i = Fin.castAdd m ⟨0, by omega⟩ := by ext; exact hi
          rw [this, Fin.append_left]; simp
        · have : i = Fin.natAdd 1 ⟨i.val - 1, by omega⟩ := by ext; dsimp; omega
          rw [this, Fin.append_right]; congr 1; dsimp; omega
      have hβeq : Fin.append (fun _ : Fin 1 => β (m + 1)) (fun i : Fin m => β (m - i.val)) =
          fun i : Fin (1 + m) => β (m + 1 - i.val) := by
        ext i
        by_cases hi : i.val = 0
        · have : i = Fin.castAdd m ⟨0, by omega⟩ := by ext; exact hi
          rw [this, Fin.append_left]; simp
        · have : i = Fin.natAdd 1 ⟨i.val - 1, by omega⟩ := by ext; dsimp; omega
          rw [this, Fin.append_right]; congr 1; dsimp; omega
      rw [hαeq, hβeq] at W
      have hW_loop : OStageWitness O w p (.loop e body) Q st ds hf (1 + m)
          (fun i : Fin (1 + m) => α (m + 1 - i.val))
          (fun i : Fin (1 + m) => β (m + 1 - i.val))
          ((m + 1 + 1) * (e.size + 1)) := {
        pos := W.pos
        X := W.X
        pos_ge := W.pos_ge
        pos_dep := W.pos_dep
        pos_prefix := W.pos_prefix
        pos_mono := W.pos_mono
        X_meas := W.X_meas
        X_nonneg := W.X_nonneg
        X_tail := W.X_tail
        end_ok := fun ω q hq => by
          obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
          rcases runsO_seq_iff.mp hr with
              ⟨u, k₁, hr₁, rfl, rfl⟩
            | ⟨st₁, ds₁, k₁, k₂, hr₁, hr₂, rfl⟩
          · refine ⟨.returned u, st', ds', e.size + k₁ + 1, h',
              runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hr₁, rfl, rfl⟩)),
              hpos, hpost, hd', hin', hok', ?_⟩
            have hD : (0 + (m + 1) * (e.size + 1) + 1) + e.size = (m + 1 + 1) * (e.size + 1) := by ring
            have hcost_eq : ((e.size + k₁ + 1 : ℕ) : ℝ) = ((k₁ + 1 : ℕ) : ℝ) + (e.size : ℝ) := by
              push_cast; ring
            have hDR : ((0 + (m + 1) * (e.size + 1) + 1 : ℕ) : ℝ) + (e.size : ℝ) =
                (((m + 1 + 1) * (e.size + 1) : ℕ) : ℝ) := by exact_mod_cast hD
            linarith
          · refine ⟨o, st', ds', e.size + k₁ + k₂ + 1, h',
              runsO_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k₂, hval, hv, hr₁, hr₂, rfl⟩)),
              hpos, hpost, hd', hin', hok', ?_⟩
            have hD : (0 + (m + 1) * (e.size + 1) + 1) + e.size = (m + 1 + 1) * (e.size + 1) := by ring
            have hcost_eq : ((e.size + k₁ + k₂ + 1 : ℕ) : ℝ) = ((k₁ + k₂ + 1 : ℕ) : ℝ) + (e.size : ℝ) := by
              push_cast; ring
            have hDR : ((0 + (m + 1) * (e.size + 1) + 1 : ℕ) : ℝ) + (e.size : ℝ) =
                (((m + 1 + 1) * (e.size + 1) : ℕ) : ℝ) := by exact_mod_cast hD
            linarith
        end_ae := W.end_ae
      }
      have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
      exact ⟨hW_loop.cast hcomm (fun i => by simp [Fin.cast]) (fun i => by simp [Fin.cast]) rfl⟩

end OTriStages

/-! ### Recursive procedures in execution order (`omeetsStages_of_rec`, Lemma 10.4) -/

/-- **Oracle-parametric recursive procedures for `OMeetsStages`** (Lemma 10.4). -/
theorem omeetsStages_of_rec {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program}
    {f : ℕ} {S : OSpec σ α} {k : α → List ℕ → σ → ℕ}
    {a b : (x : α) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : α → List ℕ → σ → ℕ}
    (μ : α → List ℕ → ℕ) {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hrec : ∀ n, OMeetsStages O w p f (S.below μ n) k a b D →
      ∀ x args ds₀, μ x args = n →
        OTriStages O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
          (fun o _ ds' => S.post x args ds₀ o.value ds')
          (k x args ds₀) (a x args ds₀) (b x args ds₀) (D x args ds₀)) :
    OMeetsStages O w p f S k a b D := by
  have hbelow : ∀ n, OMeetsStages O w p f (S.below μ n) k a b D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine OMeetsStages.of_body hO hproc fun x args ds₀ => ?_
      refine (OTriStages.pure_pre fun hlt =>
        hrec (μ x args) (ih (μ x args) hlt) x args ds₀ rfl).mono_pre fun ρ ds => by
        simp only [OSpec.below]; rw [mul_left_comm]
  exact OMeetsStages.of_body hO hproc fun x args ds₀ =>
    hrec (μ x args) (hbelow (μ x args)) x args ds₀ rfl

/-- **Proposition 10.3 on `OMeetsStages`** for a non-oracle procedure (`O.call f = none`). -/
theorem OMeetsStages.prop_10_3 {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program}
    {f : ℕ} {S : OSpec σ α} {k : α → List ℕ → σ → ℕ}
    {a b : (x : α) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : α → List ℕ → σ → ℕ}
    (hO : O.call f = none) (hS : OMeetsStages O w p f S k a b D)
    {x : α} {args : List ℕ} {ds₀ : σ} [NeZero (k x args ds₀)]
    (ha : ∀ i, 0 < a x args ds₀ i) (hb : ∀ i, 0 < b x args ds₀ i) :
    ∃ body, p.procs[f]? = some body ∧
      ∀ st h hf c, c ≤ 0 → (⌜st.regs = argRegs args⌝ * S.pre x args ds₀) h c →
        h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
        ∀ t : ℝ,
          coins {ω | ENNReal.ofReal ((∑ i, a x args ds₀ i) + (D x args ds₀ : ℝ) + t) ≤
            costOfO O w p body (fun o _ ds' => S.post x args ds₀ o.value ds') st ds₀ hf ω} ≤
          ENNReal.ofReal (Real.exp
            (-(Finset.univ.inf' Finset.univ_nonempty fun i => b x args ds₀ i / (2 * a x args ds₀ i)) *
              (t - 2 * ∑ i, a x args ds₀ i / b x args ds₀ i))) := by
  unfold OMeetsStages at hS; rw [hO] at hS
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun st h hf c hc hP hd hin hok hw t => ?_⟩
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hP
  exact (ht x args ds₀).prop_10_3 ha hb hc
    (Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩) hd hin hok hw t

/-! ### Direct `OTriTail` corollaries of Proposition 10.3 -/

namespace OTriTail

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-- **Oracle-parametric Proposition 10.3 for two sequential statements**. -/
theorem seq_prop_10_3 {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hs : OTriTail O w p P s R α₁ β₁) (ht : OTriTail O w p (R .normal) t Q α₂ β₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc)
    {st : State} {ds : σ} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : P st.regs ds h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) (t_ex : ℝ) :
    coins {ω | ENNReal.ofReal (α₁ + α₂ + 1 + t_ex) ≤ costOfO O w p (.seq s t) Q st ds hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-min (β₁ / (2 * α₁)) (β₂ / (2 * α₂)) * (t_ex - 2 * (α₁ / β₁ + α₂ / β₂)))) := by
  have h1 := OTriStages.of_otriTail hα₁ hβ₁ hs
  have h2 := OTriStages.of_otriTail hα₂ hβ₂ ht
  have hseq := OTriStages.seq (fun _ => hα₂) h1 h2 hret
  have hα0 : Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) 0 = α₁ :=
    Fin.append_left (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) (0 : Fin 1)
  have hα1' : Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) 1 = α₂ :=
    Fin.append_right (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) (0 : Fin 1)
  have hβ0 : Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) 0 = β₁ :=
    Fin.append_left (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) (0 : Fin 1)
  have hβ1' : Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) 1 = β₂ :=
    Fin.append_right (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) (0 : Fin 1)
  have hα : ∀ i : Fin (1 + 1), 0 < Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) i := by
    intro i; fin_cases i
    · simpa [hα0] using hα₁
    · simpa [hα1'] using hα₂
  have hβ : ∀ i : Fin (1 + 1), 0 < Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) i := by
    intro i; fin_cases i
    · simpa [hβ0] using hβ₁
    · simpa [hβ1'] using hβ₂
  have hp := hseq.prop_10_3 hα hβ hc hP hd hin hok hw t_ex
  have hsum_α : ∑ i : Fin (1 + 1), Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) i =
      α₁ + α₂ := by rw [Fin.sum_univ_two, hα0, hα1']
  have hsum_ratio : ∑ i : Fin (1 + 1),
      Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) i /
      Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) i = α₁ / β₁ + α₂ / β₂ := by
    rw [Fin.sum_univ_two, hα0, hα1', hβ0, hβ1']
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (1 + 1) =>
        Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) i /
        (2 * Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) i)) =
      min (β₁ / (2 * α₁)) (β₂ / (2 * α₂)) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · have h0 := Finset.inf'_le (f := fun i : Fin (1 + 1) =>
          Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) i /
          (2 * Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) i))
          (Finset.mem_univ (0 : Fin (1 + 1)))
        simp only [hα0, hβ0] at h0; exact h0
      · have h1' := Finset.inf'_le (f := fun i : Fin (1 + 1) =>
          Fin.append (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) i /
          (2 * Fin.append (fun _ : Fin 1 => α₁) (fun _ : Fin 1 => α₂) i))
          (Finset.mem_univ (1 : Fin (1 + 1)))
        simp only [hα1', hβ1'] at h1'; exact h1'
    · refine Finset.le_inf' _ _ fun i _ => ?_
      fin_cases i <;> simp [hα0, hβ0, hα1', hβ1']
  rw [hsum_α, hsum_ratio, hinf] at hp
  simpa using hp

/-- **Oracle-parametric Proposition 10.3 for a bounded `while` loop** (Lemma C.4). -/
theorem loop_nat_prop_10_3 {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {α β : ℕ → ℝ}
    (hα : ∀ m, 1 ≤ m → 0 < α m) (hβ : ∀ m, 1 ≤ m → 0 < β m)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ OTriTail O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I m ρ' ds') body
        (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds') fun u => Q (.returned u))
        (α m) (β m)))
    {n : ℕ} [NeZero n]
    {st : State} {ds : σ} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : I n st.regs ds h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) (t : ℝ) :
    coins {ω | ENNReal.ofReal ((∑ i : Fin n, α (n - i.val)) + (((n + 1) * (e.size + 1) : ℕ) : ℝ) + t) ≤
        costOfO O w p (.loop e body) Q st ds hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i : Fin n => β (n - i.val) / (2 * α (n - i.val))) *
          (t - 2 * ∑ i : Fin n, α (n - i.val) / β (n - i.val)))) :=
  (OTriStages.loop_nat I hα hβ hI n).prop_10_3
    (fun i => hα (n - i.val) (by omega)) (fun i => hβ (n - i.val) (by omega))
    hc hP hd hin hok hw t

end OTriTail

end Vizing
