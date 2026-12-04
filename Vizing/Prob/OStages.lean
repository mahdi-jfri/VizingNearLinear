module

public import Vizing.Prob.Filtration
public import Vizing.Prob.Tail
public import Vizing.Prob.Domination
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Oracle-parametric execution-order stage decompositions (`OStageWitness`, `OTriStages`, `OMeetsStages`)

Lifts `StageWitness`, `TriStages`, and `MeetsStages` to an arbitrary `Oracle σ`
(`WordRAM/Oracle.lean`), connecting directly to `Vizing.proposition_10_3_of_condTail`
(`Vizing/Prob/Domination.lean`).

Sequential composition (`OTriStages.seq`), bounded loops (`OTriStages.loop_nat`), and recursive
procedures (`omeetsStages_of_rec`) are in `Vizing/Prob/OTailSeq.lean`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

/-! ### `OStageWitness`, `OTriStages`, `OMeetsStages` -/

/-- Oracle-parametric execution-order decomposition of a WordRAM statement `s` from `(st, ds, hf)`
into `k` prefix-determined randomized stages with tail parameters `(α, β)` and deterministic
overhead `D`. -/
structure OStageWitness {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap)
    (k : ℕ) (α β : Fin k → ℝ) (D : ℕ) where
  pos : ℕ → (ℕ → Bool) → Option ℕ
  X : Fin k → (ℕ → Bool) → ℝ
  pos_ge : ∀ i ω q, pos i ω = some q → st.pos ≤ q
  pos_dep : ∀ i, DependsOn (pos i) {j | st.pos ≤ j}
  pos_prefix : ∀ i, PrefixPos (pos i)
  pos_mono : ∀ i ω q₂, pos (i + 1) ω = some q₂ → ∃ q₁ ≤ q₂, pos i ω = some q₁
  X_meas : ∀ i : Fin k, Measurable[stoppedAlgebra (pos (i.val + 1))] (X i)
  X_nonneg : ∀ i ω, 0 ≤ X i ω
  X_tail : ∀ i : Fin k, ∀ δ > 0, ∀ A, MeasurableSet[stoppedAlgebra (pos i.val)] A →
    coins.real (A ∩ {ω | (1 + δ) * α i ≤ X i ω}) ≤ coins.real A * Real.exp (-δ * β i)
  end_ok : ∀ ω q, pos k ω = some q →
    ∃ o st' ds' cost h', RunsO O w p ω s st ds o st' ds' cost ∧ st'.pos = q ∧
      (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
      h'.AddrOkO O.isPriv w ∧ (cost : ℝ) ≤ (∑ i : Fin k, X i ω) + (D : ℝ)
  end_ae : coins {ω | pos k ω = none} = 0

/-- Reindex the stage count `k` along `hk : k = k'` and rewrite `α, β, D`. -/
def OStageWitness.cast {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {k k' : ℕ} {α β : Fin k → ℝ} {α' β' : Fin k' → ℝ} {D D' : ℕ}
    (W : OStageWitness O w p s Q st ds hf k α β D) (hk : k = k')
    (hα : ∀ i : Fin k', α (i.cast hk.symm) = α' i)
    (hβ : ∀ i : Fin k', β (i.cast hk.symm) = β' i) (hD : D = D') :
    OStageWitness O w p s Q st ds hf k' α' β' D' where
  pos := W.pos
  X := fun i => W.X (i.cast hk.symm)
  pos_ge := W.pos_ge
  pos_dep := W.pos_dep
  pos_prefix := W.pos_prefix
  pos_mono := W.pos_mono
  X_meas := fun i => W.X_meas (i.cast hk.symm)
  X_nonneg := fun i => W.X_nonneg (i.cast hk.symm)
  X_tail := fun i δ hδ A hA => by
    rw [← hα i, ← hβ i]
    exact W.X_tail (i.cast hk.symm) δ hδ A hA
  end_ok := fun ω q hq => by
    subst hk; subst hD
    exact W.end_ok ω q hq
  end_ae := hk ▸ W.end_ae

/-- **Proposition 10.3 on an `OStageWitness`**: directly invokes
`Vizing.proposition_10_3_of_condTail` on `stoppedFiltration W.pos W.pos_mono`. -/
theorem OStageWitness.prop_10_3 {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {k : ℕ} [NeZero k] {α β : Fin k → ℝ} {D : ℕ}
    (W : OStageWitness O w p s Q st ds hf k α β D)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (t : ℝ) :
    coins {ω | ENNReal.ofReal ((∑ i, α i) + (D : ℝ) + t) ≤ costOfO O w p s Q st ds hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
          (t - 2 * ∑ i, α i / β i))) := by
  let ℱ := stoppedFiltration W.pos W.pos_mono
  have h10_3 := proposition_10_3_of_condTail (μ := coins) ℱ W.X_meas hα hβ W.X_tail t
  have hsub : {ω | ENNReal.ofReal ((∑ i, α i) + (D : ℝ) + t) ≤ costOfO O w p s Q st ds hf ω} ⊆
      {ω | W.pos k ω = none} ∪ {ω | (∑ i, α i) + t ≤ ∑ i, W.X i ω} := by
    intro ω hω
    cases hq : W.pos k ω with
    | none => exact Or.inl hq
    | some q =>
      right
      obtain ⟨o, st', ds', cost, h', hrun, -, hpost, hd', hin', hok', hcost_le⟩ := W.end_ok ω q hq
      have hend : OEndsAt O w p ω s Q st ds hf cost :=
        ⟨o, st', ds', h', hrun, hpost, hd', hin', hok'⟩
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast] at hω
      have hle : (∑ i, α i) + (D : ℝ) + t ≤ (cost : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg cost)).mp hω
      show (∑ i, α i) + t ≤ ∑ i, W.X i ω
      linarith
  have hreal_to_enn : coins {ω | (∑ i, α i) + t ≤ ∑ i, W.X i ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
          (t - 2 * ∑ i, α i / β i))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top coins _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using h10_3)
  calc coins {ω | ENNReal.ofReal ((∑ i, α i) + (D : ℝ) + t) ≤ costOfO O w p s Q st ds hf ω}
      ≤ coins {ω | W.pos k ω = none} + coins {ω | (∑ i, α i) + t ≤ ∑ i, W.X i ω} :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
    _ = coins {ω | (∑ i, α i) + t ≤ ∑ i, W.X i ω} := by rw [W.end_ae, zero_add]
    _ ≤ ENNReal.ofReal (Real.exp
          (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
            (t - 2 * ∑ i, α i / β i))) := hreal_to_enn

/-- **Oracle-parametric multi-stage separation-logic triple** for Proposition 10.3. -/
def OTriStages {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (P : Regs → σ → Assn)
    (s : Stmt) (Q : Outcome → Regs → σ → Assn)
    (k : ℕ) (α β : Fin k → ℝ) (D : ℕ) : Prop :=
  ∀ st ds h hf c, c ≤ 0 → P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
    h.AddrOkO O.isPriv w → WordsOk w st → Nonempty (OStageWitness O w p s Q st ds hf k α β D)

/-- **Oracle-parametric procedure-level multi-stage specification**: handles both oracle-intercepted
calls (`O.call f = some fn`) and normal procedures (`O.call f = none`). -/
def OMeetsStages {σ : Type} {α : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (S : OSpec σ α) (k : α → List ℕ → σ → ℕ)
    (a b : (x : α) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ)
    (D : α → List ℕ → σ → ℕ) : Prop :=
  match O.call f with
  | some fn =>
      ∀ x args ds h hf c, c ≤ 0 → S.pre x args ds h c → h.Disjoint hf → h.AddrOkO O.isPriv w →
        ∀ mem, (h.union hf).In mem → (∀ addr, mem addr < 2 ^ w) → (∀ v ∈ args, v < 2 ^ w) →
        (∀ i, 0 < a x args ds i) ∧
        ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
          ∃ h', (S.post x args ds u ds' * Assn.gc) h' 0 ∧
            h'.Disjoint hf ∧ (h'.union hf).In mem ∧ h'.AddrOkO O.isPriv w
  | none =>
      ∃ body, p.procs[f]? = some body ∧ ∀ x args ds₀,
        OTriStages O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
          (fun o _ ds' => S.post x args ds₀ o.value ds')
          (k x args ds₀) (a x args ds₀) (b x args ds₀) (D x args ds₀)

/-! ### Core rules for `OTriStages` -/

namespace OTriStages

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-- **Proposition 10.3 on `OTriStages`**. -/
theorem prop_10_3 {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ} [NeZero k]
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : OTriStages O w p P s Q k α β D)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    {st : State} {ds : σ} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : P st.regs ds h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) (t : ℝ) :
    coins {ω | ENNReal.ofReal ((∑ i, α i) + (D : ℝ) + t) ≤ costOfO O w p s Q st ds hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
          (t - 2 * ∑ i, α i / β i))) := by
  obtain ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
  exact W.prop_10_3 hα hβ t

/-- Lift a deterministic `OTri` of cost `≤ C` into `OTriStages` with `0` randomized stages and
deterministic overhead `C`. -/
theorem of_otri {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {C : ℕ}
    (ht : OTri O w p (fun ρ ds => $ (C : ℤ) * P ρ ds) s Q)
    (hQ : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds)) :
    OTriStages O w p P s Q 0 Fin.elim0 Fin.elim0 C := by
  classical
  intro st ds h hf c hc hPre hd hin hok hw
  have hpre' : ($ (C : ℤ) * P st.regs ds) h ((C : ℤ) + c) :=
    Assn.credits_mul_apply.mpr (by simpa using hPre)
  have hrun_all : ∀ ω, ∃ o st' ds' cost h', RunsO O w p ω s st ds o st' ds' cost ∧ cost ≤ C ∧
      (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
      h'.AddrOkO O.isPriv w := fun ω => by
    have he : OEndsOk O w p ω s Q st ds hf ((C : ℤ) + c) :=
      ht st ds ω h hf _ hpre' hd hin hok hw
    obtain ⟨cost, hcost, o, st', ds', h', hrun, hq, hd', hin', hok'⟩ :=
      OEndsAt.of_oEndsOk (he.mono_credits (c' := (C : ℤ)) (by omega)) hQ
    exact ⟨o, st', ds', cost, h', hrun, Int.ofNat_le.mp hcost, hq, hd', hin', hok'⟩
  let endP (ω : ℕ → Bool) : ℕ := (hrun_all ω).choose_spec.choose.pos
  have hendP_eq : ∀ ω o st' ds' cost, RunsO O w p ω s st ds o st' ds' cost → endP ω = st'.pos := by
    intro ω o st' ds' cost hr
    have hspec := (hrun_all ω).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    exact congrArg State.pos (hspec.det hr).2.1
  refine ⟨{
    pos := fun _ ω => some (endP ω)
    X := Fin.elim0
    pos_ge := fun _ ω q hq => by
      simp only [Option.some.injEq] at hq; subst hq
      exact (hrun_all ω).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.pos_le
    pos_dep := fun _ ω₁ ω₂ heq => by
      have hr₁ := (hrun_all ω₁).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hr₂ := hr₁.congr_bits_ge fun j hj => (heq j hj).symm
      exact congrArg some (hendP_eq ω₂ _ _ _ _ hr₂).symm
    pos_prefix := fun _ ω ω' q hq heq => by
      simp only [Option.some.injEq] at hq; subst hq
      have hr₁ := (hrun_all ω).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hr₂ := hr₁.congr_bits fun j _ hj => heq j hj
      exact congrArg some (hendP_eq ω' _ _ _ _ hr₂)
    pos_mono := fun _ _ q hq => ⟨q, le_rfl, hq⟩
    X_meas := fun i => Fin.elim0 i
    X_nonneg := fun i => Fin.elim0 i
    X_tail := fun i => Fin.elim0 i
    end_ok := fun ω q hq => by
      simp only [Option.some.injEq] at hq
      obtain ⟨o, st', ds', cost, h', hr, hle, hpost, hd', hin', hok'⟩ := hrun_all ω
      refine ⟨o, st', ds', cost, h', hr, (hendP_eq ω o st' ds' cost hr).symm.trans hq,
        hpost, hd', hin', hok', ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      exact_mod_cast hle
    end_ae := by simp
  }⟩

/-- Lift a single `OTriTail` (`α > 0`, `β > 0`) into a `1`-stage `OTriStages` with deterministic
overhead `0`. -/
theorem of_otriTail {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : OTriTail O w p P s Q α β) :
    OTriStages O w p P s Q 1 (fun _ => α) (fun _ => β) 0 := by
  classical
  intro st ds h hf c hc hPre hd hin hok hw
  let GoodEnd (o : Outcome) (st' : State) (ds' : σ) : Prop :=
    ∃ h', (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
      h'.AddrOkO O.isPriv w
  let τ : (ℕ → Bool) → Option (ℕ × (Outcome × State × σ × ℕ)) := fun ω =>
    if h : ∃ x : Outcome × State × σ × ℕ,
        RunsO O w p ω s st ds x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ GoodEnd x.1 x.2.1 x.2.2.1 then
      some (h.choose.2.1.pos, h.choose)
    else none
  have hτ_some : ∀ ω q x, τ ω = some (q, x) →
      q = x.2.1.pos ∧ RunsO O w p ω s st ds x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      GoodEnd x.1 x.2.1 x.2.2.1 := by
    intro ω q x hω
    dsimp only [τ] at hω; split_ifs at hω with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl⟩ := hω; exact ⟨rfl, h.choose_spec⟩
  have hτ_of : ∀ ω o st' ds' cost, RunsO O w p ω s st ds o st' ds' cost → GoodEnd o st' ds' →
      τ ω = some (st'.pos, (o, st', ds', cost)) := by
    intro ω o st' ds' cost hr hg
    have hex : ∃ x : Outcome × State × σ × ℕ,
        RunsO O w p ω s st ds x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ GoodEnd x.1 x.2.1 x.2.2.1 :=
      ⟨(o, st', ds', cost), hr, hg⟩
    dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hdet := hex.choose_spec.1.det hr
    have hxeq : hex.choose = (o, st', ds', cost) :=
      Prod.ext hdet.1 (Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2))
    rw [hxeq]
  have hτ_prefix : PrefixDetermined τ := by
    intro ω ω' q x hω heq
    obtain ⟨rfl, hr, hg⟩ := hτ_some ω q x hω
    exact hτ_of ω' x.1 x.2.1 x.2.2.1 x.2.2.2 (hr.congr_bits fun j _ hj => heq j hj) hg
  have hτ_dep : DependsOn τ {j | st.pos ≤ j} := by
    intro ω₁ ω₂ heq
    cases h1 : τ ω₁ with
    | none =>
      cases h2 : τ ω₂ with
      | none => rfl
      | some qx =>
        rcases qx with ⟨q, x⟩
        obtain ⟨rfl, hr₂, hg₂⟩ := hτ_some ω₂ q x h2
        have h1' := hτ_of ω₁ x.1 x.2.1 x.2.2.1 x.2.2.2 (hr₂.congr_bits_ge fun j hj => heq j hj) hg₂
        rw [h1] at h1'; cases h1'
    | some qx =>
      rcases qx with ⟨q, x⟩
      obtain ⟨rfl, hr₁, hg₁⟩ := hτ_some ω₁ q x h1
      exact (hτ_of ω₂ x.1 x.2.1 x.2.2.1 x.2.2.2
        (hr₁.congr_bits_ge fun j hj => (heq j hj).symm) hg₁).symm
  let pos : ℕ → (ℕ → Bool) → Option ℕ := fun i ω =>
    match i with
    | 0 => some st.pos
    | _ + 1 => (τ ω).map Prod.fst
  let X : Fin 1 → (ℕ → Bool) → ℝ := fun _ ω =>
    match τ ω with
    | none => 0
    | some (_, x) => (x.2.2.2 : ℝ)
  have hX_meas_m0 : Measurable (X 0) := by
    have hm := measurable_match_prefixDetermined_fun τ hτ_prefix (0 : ℝ)
      (fun x _ => (x.2.2.2 : ℝ)) (fun _ _ _ _ => measurable_const)
    refine Eq.mp (congrArg Measurable (funext fun ω => ?_)) hm
    cases h : τ ω <;> simp [X, h]
  have hpos_none_eq : {ω | pos 1 ω = none} = {ω | costOfO O w p s Q st ds hf ω = ⊤} := by
    ext ω
    simp only [pos, Set.mem_ofPred_eq, Option.map_eq_none_iff, costOfO_eq_top_iff]
    constructor
    · rintro hnone ⟨cost, o, st', ds', h', hr, hpost, hd', hin', hok'⟩
      have := hτ_of ω o st' ds' cost hr ⟨h', hpost, hd', hin', hok'⟩
      rw [hnone] at this; cases this
    · intro hnot
      cases h : τ ω with
      | none => rfl
      | some qx =>
        obtain ⟨_, hr, h', hpost, hd', hin', hok'⟩ := hτ_some ω qx.1 qx.2 h
        exact absurd ⟨qx.2.2.2.2, qx.2.1, qx.2.2.1, qx.2.2.2.1, h', hr, hpost, hd', hin', hok'⟩ hnot
  refine ⟨{
    pos := pos
    X := X
    pos_ge := fun i ω q hq => by
      cases i with
      | zero => simp only [pos, Option.some.injEq] at hq; omega
      | succ _ =>
        simp only [pos, Option.map_eq_some_iff] at hq
        obtain ⟨⟨q', x⟩, hτw, rfl⟩ := hq
        obtain ⟨rfl, hr, -⟩ := hτ_some ω q' x hτw
        exact hr.pos_le
    pos_dep := fun i => by
      cases i with
      | zero => intro _ _ _; rfl
      | succ _ => intro ω₁ ω₂ heq; simp only [pos, hτ_dep heq]
    pos_prefix := fun i => by
      cases i with
      | zero => exact PrefixPos.const st.pos
      | succ _ => exact PrefixPos.of_prefixDetermined hτ_prefix
    pos_mono := fun i ω q₂ hq₂ => by
      cases i with
      | zero =>
        simp only [pos, Option.map_eq_some_iff] at hq₂
        obtain ⟨⟨q', x⟩, hτw, rfl⟩ := hq₂
        obtain ⟨rfl, hr, -⟩ := hτ_some ω q' x hτw
        exact ⟨st.pos, hr.pos_le, rfl⟩
      | succ _ => exact ⟨q₂, le_rfl, hq₂⟩
    X_meas := fun i => by
      fin_cases i
      refine measurable_stoppedAlgebra_of_prefix hX_meas_m0 fun ω ω' q hq heq => ?_
      simp only [pos, Option.map_eq_some_iff] at hq
      obtain ⟨⟨q', x⟩, hτw, rfl⟩ := hq
      have hτw' := hτ_prefix hτw heq
      simp only [X, hτw, hτw']
    X_nonneg := fun i ω => by
      fin_cases i; dsimp only [X]; cases τ ω <;> positivity
    X_tail := fun i δ hδ A hA => by
      fin_cases i
      let τ₀ : (ℕ → Bool) → Option (ℕ × Unit) := fun _ => some (st.pos, ())
      have hτ₀ : PrefixDetermined τ₀ := fun _ _ _ _ h _ => h
      have hA' : MeasurableSet[stoppedAlgebra (fun ω => (τ₀ ω).map Prod.fst)] A := hA
      refine coins_real_inter_le_of_prefix τ₀ hτ₀ hA' (Real.exp_pos _).le ?_ ?_
      · have hempty : {ω | τ₀ ω = none} = ∅ := by ext ω; simp [τ₀]
        rw [hempty, Set.inter_empty, Set.empty_inter, measure_empty, mul_zero]
      · intro ω q _ hq
        simp only [τ₀, Option.some.injEq, Prod.mk.injEq] at hq
        obtain ⟨rfl, -⟩ := hq
        refine ⟨{ω' | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω'}, ?_,
          ht st ds h hf c hc hPre hd hin hok hw δ hδ, ?_⟩
        · intro ω₁ ω₂ heq
          show (ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω₁) =
            (ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω₂)
          rw [dependsOn_costOfO O w p s Q st ds hf heq]
        · intro ω' _ hω'
          rw [Set.mem_ofPred_eq] at hω' ⊢
          cases hτw : τ ω' with
          | none =>
            simp only [X, hτw] at hω'
            have : (0 : ℝ) < (1 + δ) * α := by positivity
            linarith
          | some qx =>
            obtain ⟨_, hr, h', hpost, hd', hin', hok'⟩ := hτ_some ω' qx.1 qx.2 hτw
            simp only [X, hτw] at hω'
            have hend : OEndsAt O w p ω' s Q st ds hf qx.2.2.2.2 :=
              ⟨qx.2.1, qx.2.2.1, qx.2.2.2.1, h', hr, hpost, hd', hin', hok'⟩
            rw [costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hω'
    end_ok := fun ω q hq => by
      simp only [pos, Option.map_eq_some_iff] at hq
      obtain ⟨⟨q', x⟩, hτw, rfl⟩ := hq
      obtain ⟨rfl, hr, h', hpost, hd', hin', hok'⟩ := hτ_some ω q' x hτw
      refine ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, h', hr, rfl, hpost, hd', hin', hok', ?_⟩
      simp [X, hτw]
    end_ae := by
      rw [hpos_none_eq]
      exact coins_eq_top_zero_of_tail hα hβ (ht st ds h hf c hc hPre hd hin hok hw)
  }⟩

theorem mono_pre {P P' : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : OTriStages O w p P s Q k α β D) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds) :
    OTriStages O w p P' s Q k α β D :=
  fun st ds h hf c hc hP' => ht st ds h hf c hc (hP _ _ _ _ hP')

theorem mono_post {P : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : OTriStages O w p P s Q k α β D) (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) :
    OTriStages O w p P s Q' k α β D := by
  intro st ds h hf c hc hP hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
  refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
  refine ⟨o, st', ds', cost, h', hr, hpos, ?_, hd', hin', hok', hle⟩
  rw [← Assn.mul_gc_mul_gc]
  exact Assn.mul_le_mul_of_le (hQ _ _ _) le_rfl _ _ hpost

theorem mono_D {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D D' : ℕ}
    (ht : OTriStages O w p P s Q k α β D) (hD : D ≤ D') :
    OTriStages O w p P s Q k α β D' := by
  intro st ds h hf c hc hP hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
  refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
  have hDR : (D : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD
  exact ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', by linarith⟩

/-- **Frame rule for `OTriStages`**, for any `ZeroCredit` frame `R`. -/
theorem frame {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : OTriStages O w p P s Q k α β D) {R : Assn} (hR : Assn.ZeroCredit R) :
    OTriStages O w p (fun ρ ds => P ρ ds * R) s (fun o ρ ds => Q o ρ ds * R) k α β D := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR₂⟩ := hpre
  have hc₂ : c₂ = 0 := hR h₂ c₂ hR₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  obtain ⟨W⟩ := ht st ds h₁ (h₂.union hf) c₁ hc₁ hP
    (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
  have hend : OEndsAt O w p ω s Q st ds (h₂.union hf) cost :=
    ⟨o, st', ds', h', hr, hpost, hd', hin', hok'⟩
  obtain ⟨o', st'', ds'', h'', hr', hpost', hd'', hin'', hok''⟩ :=
    hend.frame hR₂ (by omega) hok.2 hd.2
  have hdet := hr'.det hr
  exact ⟨o', st'', ds'', cost, h'', hr', hdet.2.1.symm ▸ hpos, hpost', hd'', hin'', hok'', hle⟩

theorem gc_pre {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : OTriStages O w p P s Q k α β D) :
    OTriStages O w p (fun ρ ds => P ρ ds * Assn.gc) s Q k α β D := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hc₂⟩ := hpre
  have h2 : 0 ≤ c₂ := hc₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  obtain ⟨W⟩ := ht st ds h₁ (h₂.union hf) c₁ hc₁ hP
    (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
  have hend : OEndsAt O w p ω s Q st ds (h₂.union hf) cost :=
    ⟨o, st', ds', h', hr, hpost, hd', hin', hok'⟩
  obtain ⟨o', st'', ds'', h'', hr', hpost', hd'', hin'', hok''⟩ :=
    (hend.frame_gc hok.2 hd.2).mono_post fun _ _ _ => le_rfl
  have hdet := hr'.det hr
  exact ⟨o', st'', ds'', cost, h'', hr', hdet.2.1.symm ▸ hpos, hpost', hd'', hin'', hok'', hle⟩

theorem conseq {P P' : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D D' : ℕ}
    (ht : OTriStages O w p P s Q k α β D)
    (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds * Assn.gc)
    (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) (hD : D ≤ D') :
    OTriStages O w p P' s Q' k α β D' :=
  ((ht.gc_pre.mono_pre hP).mono_post hQ).mono_D hD

theorem pure_pre {φ : Prop} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : φ → OTriStages O w p P s Q k α β D) :
    OTriStages O w p (fun ρ ds => ⌜φ⌝ * P ρ ds) s Q k α β D := by
  intro st ds h hf c hc hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st ds h hf c hc hP

theorem exists_pre {ι : Sort*} {P : ι → Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : ∀ x, OTriStages O w p (P x) s Q k α β D) :
    OTriStages O w p (fun ρ ds => ⨆ x, P x ρ ds) s Q k α β D := by
  intro st ds h hf c hc hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st ds h hf c hc hx

theorem of_regs {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) →
      OTriStages O w p (fun ρ ds => ⌜ρ = ρ₀⌝ * P ρ ds) s Q k α β D) :
    OTriStages O w p P s Q k α β D := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht st.regs hw.1 st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_oracle {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : ∀ ds₀, OTriStages O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ ds) s Q k α β D) :
    OTriStages O w p P s Q k α β D := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht ds st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

/-- Pad `m` zero-cost stages on the left (before `s`'s `k` stages), with any positive `α'`. -/
theorem pad_left {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {m k : ℕ}
    {α' β' : Fin m → ℝ} {α β : Fin k → ℝ} {D : ℕ}
    (hα' : ∀ i, 0 < α' i) (ht : OTriStages O w p P s Q k α β D) :
    OTriStages O w p P s Q (m + k) (Fin.append α' α) (Fin.append β' β) D := by
  intro st ds h hf c hc hP hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
  let pos' : ℕ → (ℕ → Bool) → Option ℕ := fun i ω =>
    if i < m then some st.pos else W.pos (i - m) ω
  let X' : Fin (m + k) → (ℕ → Bool) → ℝ := fun i ω =>
    if h : i.val < m then 0 else W.X ⟨i.val - m, by omega⟩ ω
  refine ⟨{
    pos := pos'
    X := X'
    pos_ge := fun i ω q hq => by
      dsimp only [pos'] at hq; split_ifs at hq with hi
      · simp only [Option.some.injEq] at hq; omega
      · exact W.pos_ge (i - m) ω q hq
    pos_dep := fun i => by
      dsimp only [pos']; split_ifs with hi
      · intro _ _ _; rfl
      · exact W.pos_dep (i - m)
    pos_prefix := fun i => by
      dsimp only [pos']; split_ifs with hi
      · exact PrefixPos.const st.pos
      · exact W.pos_prefix (i - m)
    pos_mono := fun i ω q₂ hq₂ => by
      dsimp only [pos'] at hq₂ ⊢
      split_ifs at hq₂ with h1
      · have hi : i < m := by omega
        simp only [hi, ↓reduceIte]; exact ⟨q₂, le_rfl, hq₂⟩
      · by_cases hi : i < m
        · simp only [hi, ↓reduceIte]; exact ⟨st.pos, W.pos_ge _ _ _ hq₂, rfl⟩
        · simp only [hi, ↓reduceIte]
          have heq : i + 1 - m = (i - m) + 1 := by omega
          rw [heq] at hq₂
          exact W.pos_mono (i - m) ω q₂ hq₂
    X_meas := fun i => by
      by_cases hi : i.val < m
      · have hzero : X' i = fun _ => (0 : ℝ) := by ext ω; simp [X', hi]
        rw [hzero]; exact measurable_const
      · have hge : ¬ (i.val + 1 < m) := by omega
        have heq_pos : pos' (i.val + 1) = W.pos (i.val - m + 1) := by
          ext ω; simp [pos', hge, show i.val + 1 - m = i.val - m + 1 by omega]
        have hXeq : X' i = W.X ⟨i.val - m, by omega⟩ := by ext ω; simp [X', hi]
        rw [heq_pos, hXeq]
        exact W.X_meas ⟨i.val - m, by omega⟩
    X_nonneg := fun i ω => by
      dsimp only [X']; split_ifs with hi
      · exact le_rfl
      · exact W.X_nonneg ⟨i.val - m, by omega⟩ ω
    X_tail := fun i δ hδ A hA => by
      by_cases hi : i.val < m
      · have hαi : 0 < Fin.append α' α i := by
          have : i = Fin.castAdd k ⟨i.val, hi⟩ := by ext; rfl
          rw [this, Fin.append_left]; exact hα' ⟨i.val, hi⟩
        have hempty : {ω | (1 + δ) * Fin.append α' α i ≤ X' i ω} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, X', hi, ↓reduceDIte]
          positivity
        rw [hempty, Set.inter_empty, measureReal_empty]
        exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
      · let j : Fin k := ⟨i.val - m, by omega⟩
        have hpos_eq : pos' i.val = W.pos j.val := by ext ω; simp [pos', hi, j]
        have hXeq : X' i = W.X j := by ext ω; simp [X', hi, j]
        have hi_eq : i = Fin.natAdd m j := by ext; dsimp [j]; omega
        have hαj : Fin.append α' α i = α j := by rw [hi_eq, Fin.append_right]
        have hβj : Fin.append β' β i = β j := by rw [hi_eq, Fin.append_right]
        rw [hpos_eq] at hA
        rw [hXeq, hαj, hβj]
        exact W.X_tail j δ hδ A hA
    end_ok := fun ω q hq => by
      have hposk : W.pos k ω = some q := by
        simpa [pos', show ¬ (m + k < m) by omega] using hq
      obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hposk
      refine ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', ?_⟩
      have hsum : ∑ i : Fin (m + k), X' i ω = ∑ j : Fin k, W.X j ω := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin m, X' (Fin.castAdd k i) ω = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [X', i.isLt]
        have h2 : ∑ j : Fin k, X' (Fin.natAdd m j) ω = ∑ j : Fin k, W.X j ω :=
          Finset.sum_congr rfl fun j _ => by simp [X']
        rw [h1, zero_add, h2]
      rwa [hsum]
    end_ae := by simpa [pos', show ¬ (m + k < m) by omega] using W.end_ae
  }⟩

/-- **Conditional rule for `OTriStages`**. -/
theorem cond {e : Expr} {s₁ s₂ : Stmt} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {v : ℕ} {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (hev : ∀ ρ ds, EvalsToO O.isPriv w ρ (P ρ ds) e v)
    (h1 : v ≠ 0 → OTriStages O w p P s₁ Q k α β D)
    (h2 : v = 0 → OTriStages O w p P s₂ Q k α β D) :
    OTriStages O w p P (.cond e s₁ s₂) Q k α β (D + e.size + 1) := by
  intro st ds h hf c hc hPre hd hin hok hw
  have hval : e.evalOut w O.isPriv st = some v :=
    (hev st.regs ds).eval rfl hPre hok hin.of_union_left
  by_cases hv : v = 0
  · obtain ⟨W⟩ := h2 hv st ds h hf c hc hPre hd hin hok hw
    refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
    obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
    refine ⟨o, st', ds', e.size + cost + 1, h',
      runsO_cond_iff.mpr ⟨v, cost, hval, by simpa [hv] using hr, rfl⟩,
      hpos, hpost, hd', hin', hok', ?_⟩
    push_cast; linarith
  · obtain ⟨W⟩ := h1 hv st ds h hf c hc hPre hd hin hok hw
    refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
    obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
    refine ⟨o, st', ds', e.size + cost + 1, h',
      runsO_cond_iff.mpr ⟨v, cost, hval, by simpa [hv] using hr, rfl⟩,
      hpos, hpost, hd', hin', hok', ?_⟩
    push_cast; linarith

/-- **Procedure call rule for `OTriStages`**: works uniformly for both oracle-intercepted calls
(`O.call f = some fn`) and normal procedures (`O.call f = none`). -/
theorem call {ι : Type u} {S : OSpec σ ι} {k : ι → List ℕ → σ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : ι → List ℕ → σ → ℕ}
    {f r : ℕ} {es : List Expr} {x : ι} {vs : List ℕ} {ρ : Regs} {ds₀ : σ} {F : Assn}
    (hS : OMeetsStages O w p f S k a b D) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgsO O.isPriv w ρ (S.pre x vs ds₀ * F) es vs) :
    OTriStages O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * (S.pre x vs ds₀ * F)) (.call r f es)
      (fun o ρ' ds' =>
        ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (S.post x vs ds₀ v ds' * F))
      (k x vs ds₀) (a x vs ds₀) (b x vs ds₀) (D x vs ds₀ + argsSize es + 1) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hSF⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hPre, hF₂⟩ := hSF
  have hc₂ : c₂ = 0 := hF h₂ c₂ hF₂
  have hc₁ : c₁ ≤ 0 := by omega
  have hvs := hev.eval rfl (Assn.mul_intro hd₁₂ hPre hF₂) hok hin.of_union_left
  have hvs_lt := evalArgsOut_lt hw.1 hw.2 hvs
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  unfold OMeetsStages at hS
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    obtain ⟨ha_pos, u, ds', hfn, hu_lt, h', hpost, hd', hin', hok'⟩ :=
      hS x vs ds h₁ (h₂.union hf) c₁ hc₁ hPre
        (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hok.1 st.mem hin hw.2 hvs_lt
    rw [Heap.disjoint_union_right] at hd'
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost', hcg⟩ := hpost
    have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
    have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
    have hrun : ∀ ω, RunsO O w p ω (.call r f es) st ds .normal
        { st with regs := Function.update st.regs r u } ds' (argsSize es + 1) := fun ω =>
      runsO_call_oracle_iff hOf |>.mpr ⟨vs, u, hvs, hfn, hu_lt, rfl, rfl, rfl⟩
    refine ⟨{
      pos := fun _ _ => some st.pos
      X := fun _ _ => 0
      pos_ge := fun _ _ q hq => by simp only [Option.some.injEq] at hq; omega
      pos_dep := fun _ _ _ _ => rfl
      pos_prefix := fun _ => PrefixPos.const st.pos
      pos_mono := fun _ _ q hq => ⟨q, le_rfl, hq⟩
      X_meas := fun _ => measurable_const
      X_nonneg := fun _ _ => le_rfl
      X_tail := fun i δ hδ A _ => by
        have hai := ha_pos i
        have hempty : {ω : ℕ → Bool | (1 + δ) * a x vs ds i ≤ (0 : ℝ)} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          positivity
        rw [hempty, Set.inter_empty, measureReal_empty]
        exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
      end_ok := fun ω q hq => by
        simp only [Option.some.injEq] at hq
        refine ⟨.normal, { st with regs := Function.update st.regs r u }, ds',
          argsSize es + 1, (hp.union h₂).union hg, hrun ω, hq, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
            Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega, ?_, ?_⟩
          · dsimp only; rw [Assn.iSup_apply]
            exact ⟨u, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hp.1 hpost' hF₂⟩⟩
          · show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
        · exact Heap.disjoint_union_left.mpr
            ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
        · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
            have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
              rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
            rw [hcomm, Heap.union_assoc]
          rwa [hunion]
        · rw [Heap.addrOkO_union] at hok' ⊢
          exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok.2⟩, hok'.2⟩
        · simp only [Finset.sum_const_zero, zero_add]
          push_cast; linarith
      end_ae := by simp
    }⟩
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, hspec⟩ := hS
    let st₀ : State := startState vs st.mem st.pos
    have hw₀ : WordsOk w st₀ := wordsOk_startState hvs_lt hw.2
    obtain ⟨W⟩ := hspec x vs ds st₀ ds h₁ (h₂.union hf) c₁ hc₁
      (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hPre⟩)
      (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw₀
    refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
    obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
    rw [Heap.disjoint_union_right] at hd'
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost', hcg⟩ := hpost
    have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
    have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
    have hcall : RunsO O w p ω (.call r f es) st ds .normal
        { mem := st'.mem, regs := Function.update st.regs r o.value, pos := st'.pos } ds'
        (argsSize es + cost + 1) :=
      runsO_call_proc_iff hOf |>.mpr ⟨vs, body, o, st', cost, hvs, hproc, hr, rfl, rfl, rfl⟩
    refine ⟨.normal, { mem := st'.mem, regs := Function.update st.regs r o.value, pos := st'.pos },
      ds', argsSize es + cost + 1, (hp.union h₂).union hg, hcall, hpos, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
        Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega, ?_, ?_⟩
      · dsimp only; rw [Assn.iSup_apply]
        exact ⟨o.value, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hp.1 hpost' hF₂⟩⟩
      · show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
    · exact Heap.disjoint_union_left.mpr
        ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
    · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
        have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
          rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
        rw [hcomm, Heap.union_assoc]
      rwa [hunion]
    · rw [Heap.addrOkO_union] at hok' ⊢
      exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok.2⟩, hok'.2⟩
    · push_cast; linarith

/-- Reindex the stage count `k` along `hk : k = k'` and rewrite `α, β, D`. -/
theorem cast {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k k' : ℕ}
    {α β : Fin k → ℝ} {α' β' : Fin k' → ℝ} {D D' : ℕ}
    (ht : OTriStages O w p P s Q k α β D) (hk : k = k')
    (hα : ∀ i : Fin k', α (i.cast hk.symm) = α' i)
    (hβ : ∀ i : Fin k', β (i.cast hk.symm) = β' i) (hD : D = D') :
    OTriStages O w p P s Q k' α' β' D' :=
  fun st ds h hf c hc hP hd hin hok hw =>
    let ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
    ⟨W.cast hk hα hβ hD⟩

/-- Weaken the per-stage tail bounds `α ≤ α'`, `β' ≤ β`, and the deterministic overhead `D ≤ D'`. -/
theorem mono_bound {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {k : ℕ}
    {α α' β β' : Fin k → ℝ} {D D' : ℕ}
    (ht : OTriStages O w p P s Q k α β D)
    (hα : ∀ i, α i ≤ α' i) (hβ : ∀ i, β' i ≤ β i) (hD : D ≤ D') :
    OTriStages O w p P s Q k α' β' D' := by
  intro st ds h hf c hc hP hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
  refine ⟨{ W with
    X_tail := fun i δ hδ A hA => by
      have hsub : A ∩ {ω | (1 + δ) * α' i ≤ W.X i ω} ⊆ A ∩ {ω | (1 + δ) * α i ≤ W.X i ω} :=
        fun ω ⟨hωA, hωX⟩ => ⟨hωA, le_trans (mul_le_mul_of_nonneg_left (hα i) (by linarith)) hωX⟩
      calc coins.real (A ∩ {ω | (1 + δ) * α' i ≤ W.X i ω})
          ≤ coins.real (A ∩ {ω | (1 + δ) * α i ≤ W.X i ω}) := measureReal_mono hsub
        _ ≤ coins.real A * Real.exp (-δ * β i) := W.X_tail i δ hδ A hA
        _ ≤ coins.real A * Real.exp (-δ * β' i) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hβ i])) measureReal_nonneg
    end_ok := fun ω q hq => by
      obtain ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
      have hDR : (D : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD
      exact ⟨o, st', ds', cost, h', hr, hpos, hpost, hd', hin', hok', by linarith⟩ }⟩

/-- Extract a word-size fact from the precondition `P`. -/
theorem of_wordFact {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {φ : Prop}
    {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (hφ : ∀ ρ ds, WordFact w (P ρ ds) φ) (ht : φ → OTriStages O w p P s Q k α β D) :
    OTriStages O w p P s Q k α β D :=
  fun st ds h hf c hc hP hd hin hok hw =>
    ht (hφ _ _ h c hP hok.addrOk st.mem hin.of_union_left hw.2) st ds h hf c hc hP hd hin hok hw

/-- Transfer `OTriStages` across oracles `O₁ → O₂` sharing `isPriv`, when `s` calls no oracle
procedure of either `O₁` or `O₂`. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (hpriv : O₁.isPriv = O₂.isPriv)
    (hall : s.AllCalls p fun g => O₁.call g = none ∧ O₂.call g = none)
    (ht : OTriStages O₁ w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) k α β D) :
    σ₁ → OTriStages O₂ w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) k α β D := by
  intro ds₁ st ds₂ h hf c hc hP hd hin hok hw
  obtain ⟨W⟩ := ht st ds₁ h hf c hc hP hd hin (hpriv ▸ hok) hw
  refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
  obtain ⟨o, st', _, cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
  exact ⟨o, st', ds₂, cost, h', (hr.transfer (ds₂ := ds₂) hpriv hall).2, hpos, hpost,
    hd', hin', hpriv ▸ hok', hle⟩

end OTriStages

namespace OMeetsStages

variable {σ : Type} {ι : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}

/-- Construct `OMeetsStages` for a non-oracle procedure (`O.call f = none`) from a body proof. -/
theorem of_body {S : OSpec σ ι} {k : ι → List ℕ → σ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : ι → List ℕ → σ → ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hbody : ∀ x args ds₀,
      OTriStages O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds')
        (k x args ds₀) (a x args ds₀) (b x args ds₀) (D x args ds₀)) :
    OMeetsStages O w p f S k a b D := by
  unfold OMeetsStages; rw [hO]; exact ⟨body, hproc, hbody⟩

/-- Reindex the stage count of an `OMeetsStages` specification. -/
theorem cast {S : OSpec σ ι} {k k' : ι → List ℕ → σ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {a' b' : (x : ι) → (args : List ℕ) → (ds : σ) → Fin (k' x args ds) → ℝ}
    {D D' : ι → List ℕ → σ → ℕ}
    (hS : OMeetsStages O w p f S k a b D)
    (hk : ∀ x args ds, k x args ds = k' x args ds)
    (ha : ∀ x args ds (i : Fin (k' x args ds)),
      a x args ds (i.cast (hk x args ds).symm) = a' x args ds i)
    (hb : ∀ x args ds (i : Fin (k' x args ds)),
      b x args ds (i.cast (hk x args ds).symm) = b' x args ds i)
    (hD : ∀ x args ds, D x args ds = D' x args ds) :
    OMeetsStages O w p f S k' a' b' D' := by
  unfold OMeetsStages at hS ⊢
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    intro x args ds h hf c hc hpre hd hok mem hin hmem hlt
    obtain ⟨ha_pos, hrest⟩ := hS x args ds h hf c hc hpre hd hok mem hin hmem hlt
    refine ⟨fun i => ?_, hrest⟩
    rw [← ha x args ds i]; exact ha_pos _
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    exact ⟨body, hproc, fun x args ds =>
      (ht x args ds).cast (hk x args ds) (ha x args ds) (hb x args ds) (hD x args ds)⟩

/-- Weaken the per-stage tail bounds and deterministic overhead of an `OMeetsStages` specification. -/
theorem mono_bound {S : OSpec σ ι} {k : ι → List ℕ → σ → ℕ}
    {a a' b b' : (x : ι) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D D' : ι → List ℕ → σ → ℕ}
    (hS : OMeetsStages O w p f S k a b D)
    (ha : ∀ x args ds i, a x args ds i ≤ a' x args ds i)
    (hb : ∀ x args ds i, b' x args ds i ≤ b x args ds i)
    (hD : ∀ x args ds, D x args ds ≤ D' x args ds) :
    OMeetsStages O w p f S k a' b' D' := by
  unfold OMeetsStages at hS ⊢
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    intro x args ds h hf c hc hpre hd hok mem hin hmem hlt
    obtain ⟨ha_pos, hrest⟩ := hS x args ds h hf c hc hpre hd hok mem hin hmem hlt
    exact ⟨fun i => lt_of_lt_of_le (ha_pos i) (ha x args ds i), hrest⟩
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    exact ⟨body, hproc, fun x args ds =>
      (ht x args ds).mono_bound (ha x args ds) (hb x args ds) (hD x args ds)⟩

/-- Transfer `OMeetsStages` across oracles `O₁ → O₂` sharing `isPriv`, when `f` reaches no oracle
procedure of either `O₁` or `O₂`. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    {S : Spec ι} {k : ι → List ℕ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → Fin (k x args) → ℝ} {D : ι → List ℕ → ℕ}
    (hpriv : O₁.isPriv = O₂.isPriv)
    (hreach : ∀ g, p.Reaches f g → O₁.call g = none ∧ O₂.call g = none)
    (hS : OMeetsStages O₁ w p f (S.toOSpec σ₁) (fun x args _ => k x args)
      (fun x args _ => a x args) (fun x args _ => b x args) (fun x args _ => D x args))
    (ds₁ : σ₁) :
    OMeetsStages O₂ w p f (S.toOSpec σ₂) (fun x args _ => k x args)
      (fun x args _ => a x args) (fun x args _ => b x args) (fun x args _ => D x args) := by
  have hf := hreach f .refl
  unfold OMeetsStages at hS ⊢
  rw [hf.1] at hS
  rw [hf.2]
  obtain ⟨body, hproc, hbody⟩ := hS
  refine ⟨body, hproc, fun x args ds₂ => ?_⟩
  have hall : body.AllCalls p fun g => O₁.call g = none ∧ O₂.call g = none :=
    fun g hdir m hr => hreach m ((Program.Reaches.step .refl hproc hdir).trans hr)
  have ht₁ : OTriStages O₁ w p (fun ρ _ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ _ => S.post x args o.value) (k x args) (a x args) (b x args) (D x args) := by
    intro st ds h hf c hc hP hd hin hok hw
    obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hP
    have h1 := (hbody x args ds).mono_post fun o _ _ h' c' H => by
      exact Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mp H).2
    exact h1 st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩) hd hin hok hw
  intro st ds' h hf c hc hP hd hin hok hw
  obtain ⟨⟨hρ, hds'⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
  subst hds'
  obtain ⟨W⟩ := ht₁.transfer hpriv hall ds₁ st ds' h hf c hc
    (Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩) hd hin hok hw
  refine ⟨{ W with end_ok := fun ω q hq => ?_ }⟩
  obtain ⟨o, st', ds_f, cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
  have hds_eq : ds_f = ds' :=
    (hr.transfer (O₂ := O₁) (ds₂ := ds₁) hpriv.symm
      (fun g hg m hm => ⟨(hall g hg m hm).2, (hall g hg m hm).1⟩)).1
  refine ⟨o, st', ds_f, cost, h', hr, hpos, ?_, hd', hin', hok', hle⟩
  refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => ?_) le_rfl _ _ hpost
  exact Assn.pure_mul_apply.mpr ⟨hds_eq, H⟩

/-- Private-region specialization: lift `∀ isPriv, OMeetsStages (Oracle.priv isPriv) ...` to any
oracle `O` when `f` reaches no oracle procedure of `O`. -/
theorem of_priv {S : Spec ι} {k : ι → List ℕ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → Fin (k x args) → ℝ} {D : ι → List ℕ → ℕ}
    (hpriv : ∀ isPriv, OMeetsStages (Oracle.priv isPriv) w p f (S.toOSpec Unit)
      (fun x args _ => k x args) (fun x args _ => a x args)
      (fun x args _ => b x args) (fun x args _ => D x args))
    (hno : ∀ g, p.Reaches f g → O.call g = none) :
    OMeetsStages O w p f (S.toOSpec σ) (fun x args _ => k x args)
      (fun x args _ => a x args) (fun x args _ => b x args) (fun x args _ => D x args) :=
  transfer (O₁ := Oracle.priv O.isPriv) (O₂ := O) rfl (fun g hr => ⟨rfl, hno g hr⟩)
    (hpriv O.isPriv) ()

end OMeetsStages

end Vizing
