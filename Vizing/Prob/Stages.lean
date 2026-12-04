module

public import Vizing.Prob.OStages
public import Vizing.Prob.Tail

/-!
# Execution-order stage decompositions (`StageWitness`, `TriStages`, `MeetsStages`)

Non-oracle specialization of `Vizing/Prob/OStages.lean` at `Oracle.none`. Every structure,
definition, and theorem keeps its exact signature and delegates directly to `OStageWitness`,
`OTriStages`, and `OMeetsStages`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

/-! ### Stage decomposition and `TriStages` / `MeetsStages` -/

/-- An execution-order decomposition of a WordRAM statement `s` from `(st, hf)` into `k`
prefix-determined randomized stages with tail parameters `(α, β)` and deterministic overhead `D`. -/
structure StageWitness (w : ℕ) (p : Program) (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) (k : ℕ) (α β : Fin k → ℝ) (D : ℕ) where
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
    ∃ o st' cost h', Runs w p ω s st o st' cost ∧ st'.pos = q ∧
      (Q o st'.regs * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧
      (cost : ℝ) ≤ (∑ i : Fin k, X i ω) + (D : ℝ)
  end_ae : coins {ω | pos k ω = none} = 0

/-- Convert a non-oracle `StageWitness` into `OStageWitness Oracle.none`. -/
def StageWitness.toO {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (W : StageWitness w p s Q st hf k α β D) :
    OStageWitness Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf k α β D where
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
    obtain ⟨o, st', cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
    exact ⟨o, st', (), cost, h', runsO_none_iff.mpr hr, hpos, hpost, hd', hin',
      Heap.addrOkO_false_iff.mpr hok', hle⟩
  end_ae := W.end_ae

/-- Convert an `OStageWitness Oracle.none` into a non-oracle `StageWitness`. -/
def OStageWitness.ofNone {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (W : OStageWitness Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf k α β D) :
    StageWitness w p s Q st hf k α β D where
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
    obtain ⟨o, st', _, cost, h', hr, hpos, hpost, hd', hin', hok', hle⟩ := W.end_ok ω q hq
    exact ⟨o, st', cost, h', runsO_none_iff.mp hr, hpos, hpost, hd', hin', hok'.addrOk, hle⟩
  end_ae := W.end_ae

/-- Reindex the stage count `k` along `hk : k = k'` and rewrite `α, β, D`. -/
def StageWitness.cast {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {k k' : ℕ} {α β : Fin k → ℝ} {α' β' : Fin k' → ℝ} {D D' : ℕ}
    (W : StageWitness w p s Q st hf k α β D) (hk : k = k')
    (hα : ∀ i : Fin k', α (i.cast hk.symm) = α' i)
    (hβ : ∀ i : Fin k', β (i.cast hk.symm) = β' i) (hD : D = D') :
    StageWitness w p s Q st hf k' α' β' D' :=
  (W.toO.cast hk hα hβ hD).ofNone

/-- **Proposition 10.3 on a `StageWitness`**: directly invokes `Vizing.proposition_10_3_of_condTail`
on the prefix stopping-time filtration `stoppedFiltration W.pos W.pos_mono`. -/
theorem StageWitness.prop_10_3 {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {k : ℕ} [NeZero k] {α β : Fin k → ℝ} {D : ℕ}
    (W : StageWitness w p s Q st hf k α β D)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (t : ℝ) :
    coins {ω | ENNReal.ofReal ((∑ i, α i) + (D : ℝ) + t) ≤ costOf w p s Q st hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
          (t - 2 * ∑ i, α i / β i))) := by
  simpa only [← costOfO_none] using W.toO.prop_10_3 hα hβ t

/-- **Multi-stage separation-logic triple** for Proposition 10.3: from every valid start state
`(st, h, hf, c)` with `c ≤ 0` and `P st.regs h c`, there exists a `StageWitness` decomposing `s`
into `k` sequential stages with tail parameters `(α, β)` and deterministic overhead `D`. -/
def TriStages (w : ℕ) (p : Program) (P : Regs → Assn) (s : Stmt) (Q : Outcome → Regs → Assn)
    (k : ℕ) (α β : Fin k → ℝ) (D : ℕ) : Prop :=
  ∀ st h hf c, c ≤ 0 → P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w →
    WordsOk w st → Nonempty (StageWitness w p s Q st hf k α β D)

/-- **Procedure-level multi-stage specification** (supports recursion in execution order via
`meetsStages_of_rec`). -/
def MeetsStages {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α)
    (k : α → List ℕ → ℕ)
    (a b : (x : α) → (args : List ℕ) → Fin (k x args) → ℝ)
    (D : α → List ℕ → ℕ) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    TriStages w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ => S.post x args o.value) (k x args) (a x args) (b x args) (D x args)

/-! ### Equivalence with `OTriStages` / `OMeetsStages` at `Oracle.none` -/

theorem triStages_iff_otriStages_none {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} {k : ℕ} {α β : Fin k → ℝ} {D : ℕ} :
    TriStages w p P s Q k α β D ↔
      OTriStages Oracle.none w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) k α β D := by
  constructor
  · intro ht st ⟨⟩ h hf c hc hP hd hin hok hw
    let ⟨W⟩ := ht st h hf c hc hP hd hin hok.addrOk hw
    exact ⟨W.toO⟩
  · intro ht st h hf c hc hP hd hin hok hw
    let ⟨W⟩ := ht st () h hf c hc hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw
    exact ⟨W.ofNone⟩

theorem meetsStages_iff_omeetsStages_none {α : Type u} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {k : α → List ℕ → ℕ}
    {a b : (x : α) → (args : List ℕ) → Fin (k x args) → ℝ} {D : α → List ℕ → ℕ} :
    MeetsStages w p f S k a b D ↔
      OMeetsStages Oracle.none w p f (S.toOSpec Unit) (fun x args _ => k x args)
        (fun x args _ => a x args) (fun x args _ => b x args) (fun x args _ => D x args) := by
  unfold MeetsStages OMeetsStages
  simp only [Oracle.none_call, Spec.toOSpec]
  constructor
  · rintro ⟨body, hproc, hbody⟩
    refine ⟨body, hproc, fun x args ⟨⟩ => ?_⟩
    exact ((triStages_iff_otriStages_none.mp (hbody x args)).mono_pre fun ρ ⟨⟩ h' c' H => by
      obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩).mono_post fun o _ ⟨⟩ h' c' H =>
        Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mpr ⟨trivial, H⟩)
  · rintro ⟨body, hproc, hbody⟩
    refine ⟨body, hproc, fun x args => triStages_iff_otriStages_none.mpr ?_⟩
    exact ((hbody x args ()).mono_pre fun ρ ⟨⟩ h' c' H => by
      obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨by simp [hρ], hpre⟩).mono_post fun o _ ⟨⟩ h' c' H =>
        Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mp H).2

/-! ### Core rules for `TriStages` -/

namespace TriStages

variable {w : ℕ} {p : Program} {s : Stmt}

/-- **Proposition 10.3 on `TriStages`**. -/
theorem prop_10_3 {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ} [NeZero k]
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : TriStages w p P s Q k α β D)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : P st.regs h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st)
    (t : ℝ) :
    coins {ω | ENNReal.ofReal ((∑ i, α i) + (D : ℝ) + t) ≤ costOf w p s Q st hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
          (t - 2 * ∑ i, α i / β i))) := by
  simpa only [← costOfO_none] using
    (triStages_iff_otriStages_none.mp ht).prop_10_3 hα hβ hc hP hd hin
      (Heap.addrOkO_false_iff.mpr hok) hw t

/-- Lift a deterministic `Tri` of cost `≤ C` into `TriStages` with `0` randomized stages and
deterministic overhead `C`. -/
theorem of_tri {P : Regs → Assn} {Q : Outcome → Regs → Assn} {C : ℕ}
    (ht : Tri w p (fun ρ => $ (C : ℤ) * P ρ) s Q)
    (hQ : ∀ o ρ, Assn.ZeroCredit (Q o ρ)) :
    TriStages w p P s Q 0 Fin.elim0 Fin.elim0 C :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.of_otri (tri_iff_otri_none.mp ht) fun o ρ _ => hQ o ρ)

/-- Lift a single `TriTail` (`α > 0`, `β > 0`) into a `1`-stage `TriStages` with deterministic
overhead `0`. -/
theorem of_triTail {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : TriTail w p P s Q α β) :
    TriStages w p P s Q 1 (fun _ => α) (fun _ => β) 0 :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.of_otriTail hα hβ (triTail_iff_otriTail_none.mp ht))

theorem mono_pre {P P' : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : TriStages w p P s Q k α β D) (hP : ∀ ρ, P' ρ ≤ P ρ) :
    TriStages w p P' s Q k α β D :=
  triStages_iff_otriStages_none.mpr
    ((triStages_iff_otriStages_none.mp ht).mono_pre fun ρ _ => hP ρ)

theorem mono_post {P : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : TriStages w p P s Q k α β D) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) :
    TriStages w p P s Q' k α β D :=
  triStages_iff_otriStages_none.mpr
    ((triStages_iff_otriStages_none.mp ht).mono_post fun o ρ _ => hQ o ρ)

theorem mono_D {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D D' : ℕ}
    (ht : TriStages w p P s Q k α β D) (hD : D ≤ D') :
    TriStages w p P s Q k α β D' :=
  triStages_iff_otriStages_none.mpr ((triStages_iff_otriStages_none.mp ht).mono_D hD)

/-- **Frame rule for `TriStages`**, for any `ZeroCredit` frame `R`. -/
theorem frame {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : TriStages w p P s Q k α β D) {R : Assn} (hR : Assn.ZeroCredit R) :
    TriStages w p (fun ρ => P ρ * R) s (fun o ρ => Q o ρ * R) k α β D :=
  triStages_iff_otriStages_none.mpr ((triStages_iff_otriStages_none.mp ht).frame hR)

theorem gc_pre {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : TriStages w p P s Q k α β D) :
    TriStages w p (fun ρ => P ρ * Assn.gc) s Q k α β D :=
  triStages_iff_otriStages_none.mpr (triStages_iff_otriStages_none.mp ht).gc_pre

theorem conseq {P P' : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D D' : ℕ}
    (ht : TriStages w p P s Q k α β D)
    (hP : ∀ ρ, P' ρ ≤ P ρ * Assn.gc)
    (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) (hD : D ≤ D') :
    TriStages w p P' s Q' k α β D' :=
  ((ht.gc_pre.mono_pre hP).mono_post hQ).mono_D hD

theorem pure_pre {φ : Prop} {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : φ → TriStages w p P s Q k α β D) :
    TriStages w p (fun ρ => ⌜φ⌝ * P ρ) s Q k α β D :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.pure_pre fun hφ => triStages_iff_otriStages_none.mp (ht hφ))

theorem exists_pre {ι : Sort*} {P : ι → Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : ∀ x, TriStages w p (P x) s Q k α β D) :
    TriStages w p (fun ρ => ⨆ x, P x ρ) s Q k α β D :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.exists_pre fun x => triStages_iff_otriStages_none.mp (ht x))

theorem of_regs {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α β : Fin k → ℝ} {D : ℕ}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → TriStages w p (fun ρ => ⌜ρ = ρ₀⌝ * P ρ) s Q k α β D) :
    TriStages w p P s Q k α β D :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.of_regs fun ρ₀ hρ₀ => triStages_iff_otriStages_none.mp (ht ρ₀ hρ₀))

/-- Pad `m` zero-cost stages on the left (before `s`'s `k` stages), with any positive `α'`. -/
theorem pad_left {P : Regs → Assn} {Q : Outcome → Regs → Assn} {m k : ℕ}
    {α' β' : Fin m → ℝ} {α β : Fin k → ℝ} {D : ℕ}
    (hα' : ∀ i, 0 < α' i) (ht : TriStages w p P s Q k α β D) :
    TriStages w p P s Q (m + k) (Fin.append α' α) (Fin.append β' β) D :=
  triStages_iff_otriStages_none.mpr
    ((triStages_iff_otriStages_none.mp ht).pad_left hα')

/-- **Conditional rule for `TriStages`**. -/
theorem cond {e : Expr} {s₁ s₂ : Stmt} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    {v : ℕ} {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (hev : ∀ ρ, EvalsTo w ρ (P ρ) e v)
    (h1 : v ≠ 0 → TriStages w p P s₁ Q k α β D)
    (h2 : v = 0 → TriStages w p P s₂ Q k α β D) :
    TriStages w p P (.cond e s₁ s₂) Q k α β (D + e.size + 1) :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.cond
      (fun ρ _ st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev ρ st h c hρ hH hin)
      (fun h => triStages_iff_otriStages_none.mp (h1 h))
      (fun h => triStages_iff_otriStages_none.mp (h2 h)))

/-- **Procedure call rule for `TriStages`**. -/
theorem call {ι : Type u} {S : Spec ι} {k : ι → List ℕ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → Fin (k x args) → ℝ} {D : ι → List ℕ → ℕ}
    {f r : ℕ} {es : List Expr} {x : ι} {vs : List ℕ} {ρ : Regs} {F : Assn}
    (hS : MeetsStages w p f S k a b D) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgs w ρ (S.pre x vs * F) es vs) :
    TriStages w p (fun ρ' => ⌜ρ' = ρ⌝ * (S.pre x vs * F)) (.call r f es)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (S.post x vs v * F))
      (k x vs) (a x vs) (b x vs) (D x vs + argsSize es + 1) := by
  refine triStages_iff_otriStages_none.mpr ?_
  have h := OTriStages.call (r := r) (ds₀ := ()) (meetsStages_iff_omeetsStages_none.mp hS) hF
    (fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, evalArgsOut_false]; exact hev st h c hρ hH hin)
  exact (h.mono_pre fun ρ' ⟨⟩ h' c' H => by
    obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp H
    exact Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩).mono_post fun o ρ' ⟨⟩ h' c' H => by
      obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨hcond, hSF⟩ := Assn.pure_mul_apply.mp hv
      obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hpost, hF2⟩ := hSF
      exact Assn.le_mul_gc _ _ _ ((Assn.iSup_apply _ _ _).mpr
        ⟨v, Assn.pure_mul_apply.mpr ⟨hcond, Assn.mul_intro hd12 (Assn.pure_mul_apply.mp hpost).2 hF2⟩⟩)

/-- Reindex the stage count `k` along `hk : k = k'` and rewrite `α, β, D`. -/
theorem cast {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k k' : ℕ}
    {α β : Fin k → ℝ} {α' β' : Fin k' → ℝ} {D D' : ℕ}
    (ht : TriStages w p P s Q k α β D) (hk : k = k')
    (hα : ∀ i : Fin k', α (i.cast hk.symm) = α' i)
    (hβ : ∀ i : Fin k', β (i.cast hk.symm) = β' i) (hD : D = D') :
    TriStages w p P s Q k' α' β' D' :=
  triStages_iff_otriStages_none.mpr ((triStages_iff_otriStages_none.mp ht).cast hk hα hβ hD)

/-- Weaken the per-stage tail bounds `α ≤ α'`, `β' ≤ β`, and the deterministic overhead `D ≤ D'`. -/
theorem mono_bound {P : Regs → Assn} {Q : Outcome → Regs → Assn} {k : ℕ}
    {α α' β β' : Fin k → ℝ} {D D' : ℕ}
    (ht : TriStages w p P s Q k α β D)
    (hα : ∀ i, α i ≤ α' i) (hβ : ∀ i, β' i ≤ β i) (hD : D ≤ D') :
    TriStages w p P s Q k α' β' D' :=
  triStages_iff_otriStages_none.mpr
    ((triStages_iff_otriStages_none.mp ht).mono_bound hα hβ hD)

/-- Extract a word-size fact from the precondition `P`. -/
theorem of_wordFact {P : Regs → Assn} {Q : Outcome → Regs → Assn} {φ : Prop}
    {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (hφ : ∀ ρ, WordFact w (P ρ) φ) (ht : φ → TriStages w p P s Q k α β D) :
    TriStages w p P s Q k α β D :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.of_wordFact (fun ρ _ => hφ ρ) fun h => triStages_iff_otriStages_none.mp (ht h))

/-- Lift a non-oracle `TriStages` into any oracle `O` with `O.isPriv = fun _ => false` when `s`
calls no oracle procedure of `O`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    {k : ℕ} {α β : Fin k → ℝ} {D : ℕ}
    (hpriv : O.isPriv = fun _ => false) (hall : s.AllCalls p fun g => O.call g = none)
    (ht : TriStages w p P s Q k α β D) :
    OTriStages O w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) k α β D :=
  (triStages_iff_otriStages_none.mp ht).transfer hpriv.symm
    (fun g hg m hm => ⟨rfl, hall g hg m hm⟩) ()

end TriStages

namespace MeetsStages

variable {ι : Type u} {w : ℕ} {p : Program} {f : ℕ}

/-- Reindex the stage count of a `MeetsStages` specification. -/
theorem cast {S : Spec ι} {k k' : ι → List ℕ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → Fin (k x args) → ℝ}
    {a' b' : (x : ι) → (args : List ℕ) → Fin (k' x args) → ℝ}
    {D D' : ι → List ℕ → ℕ}
    (hS : MeetsStages w p f S k a b D)
    (hk : ∀ x args, k x args = k' x args)
    (ha : ∀ x args (i : Fin (k' x args)), a x args (i.cast (hk x args).symm) = a' x args i)
    (hb : ∀ x args (i : Fin (k' x args)), b x args (i.cast (hk x args).symm) = b' x args i)
    (hD : ∀ x args, D x args = D' x args) :
    MeetsStages w p f S k' a' b' D' :=
  meetsStages_iff_omeetsStages_none.mpr
    ((meetsStages_iff_omeetsStages_none.mp hS).cast (fun x args _ => hk x args)
      (fun x args _ => ha x args) (fun x args _ => hb x args) (fun x args _ => hD x args))

/-- Weaken the per-stage tail bounds and deterministic overhead of a `MeetsStages` specification. -/
theorem mono_bound {S : Spec ι} {k : ι → List ℕ → ℕ}
    {a a' b b' : (x : ι) → (args : List ℕ) → Fin (k x args) → ℝ}
    {D D' : ι → List ℕ → ℕ}
    (hS : MeetsStages w p f S k a b D)
    (ha : ∀ x args i, a x args i ≤ a' x args i)
    (hb : ∀ x args i, b' x args i ≤ b x args i)
    (hD : ∀ x args, D x args ≤ D' x args) :
    MeetsStages w p f S k a' b' D' :=
  meetsStages_iff_omeetsStages_none.mpr
    ((meetsStages_iff_omeetsStages_none.mp hS).mono_bound (fun x args _ => ha x args)
      (fun x args _ => hb x args) (fun x args _ => hD x args))

/-- Lift a non-oracle `MeetsStages` into any oracle `O` with `O.isPriv = fun _ => false` when `f`
reaches no oracle procedure of `O`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {S : Spec ι} {k : ι → List ℕ → ℕ}
    {a b : (x : ι) → (args : List ℕ) → Fin (k x args) → ℝ} {D : ι → List ℕ → ℕ}
    (hpriv : O.isPriv = fun _ => false) (hreach : ∀ g, p.Reaches f g → O.call g = none)
    (hS : MeetsStages w p f S k a b D) :
    OMeetsStages O w p f (S.toOSpec σ) (fun x args _ => k x args)
      (fun x args _ => a x args) (fun x args _ => b x args) (fun x args _ => D x args) :=
  (meetsStages_iff_omeetsStages_none.mp hS).transfer hpriv.symm (fun g hg => ⟨rfl, hreach g hg⟩) ()

end MeetsStages

end Vizing
