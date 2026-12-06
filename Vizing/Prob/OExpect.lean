module

public import Vizing.Prob.FreshIntegral
public import Vizing.Prob.CostRV
public import WordRAM.Sep.OracleProbSpec

/-!
# Oracle-parametric expected running-time triples (`OTriE` and `OMeetsE`)

Lifts `Vizing/Prob/Expect.lean` to an arbitrary `Oracle σ` (`WordRAM/Oracle.lean`):

* `OTriE O w p P s Q E`: from every valid `(st, ds, h, hf, c)` with `c ≤ 0` and `P st.regs ds h c`,
  `∫⁻ ω, costOfO O w p s Q st ds hf ω ∂coins ≤ E`.
* `OMeetsE O w p f S E`: procedure-level form over `OSpec σ α`, handling both oracle calls
  (`O.call f = some fn`) and normal procedures (`O.call f = none`).
* Structural rules (`of_otri`, `mono_bound`, `mono_pre`, `mono_post`, `post_gc`, `frame`, `gc_pre`,
  `conseq`, `pure_pre`, `exists_pre`, `of_regs`, `of_oracle`, `of_wordFact`, `markov` to `OTriP`,
  `transfer`), control rules (`seq`, `seq_normal`, `cond`, `call`, `rand_seq`, `loop_wf`,
  `loop_nat`), and procedure rules (`of_body`, `of_oracle`, `of_omeets_withCost`, `of_omeetsO`,
  `mono_bound`, `conseq`, `transfer`, `of_priv`, `omeetsE_of_rec`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

universe u

/-- Adding nonnegative credits to `gc`: if `(A * gc) h c` holds with `c ≤ 0`, then `(A * gc) h 0`
holds for any assertion `A`. -/
theorem Assn.mul_gc_zero_of_le_zero {A : Assn} {h : Heap} {c : ℤ}
    (hx : (A * Assn.gc) h c) (hc : c ≤ 0) : (A * Assn.gc) h 0 := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hA, hc₂⟩ := hx
  have h2 : 0 ≤ c₂ := hc₂
  exact ⟨h₁, h₂, c₁, -c₁, hd, rfl, by omega, hA, by show 0 ≤ -c₁; omega⟩

/-! ### Definitions -/

/-- **Oracle-parametric expected-cost separation-logic triple.** -/
def OTriE {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (P : Regs → σ → Assn) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (E : ENNReal) : Prop :=
  ∀ st ds h hf c, c ≤ 0 → P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
    h.AddrOkO O.isPriv w → WordsOk w st → (∫⁻ ω, costOfO O w p s Q st ds hf ω ∂coins) ≤ E

/-- **Oracle-parametric procedure-level expected-cost specification.**
Handles both oracle-intercepted calls (`O.call f = some fn`) and normal procedures
(`O.call f = none`). -/
def OMeetsE {σ : Type} {α : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (S : OSpec σ α) (E : α → List ℕ → σ → ENNReal) : Prop :=
  match O.call f with
  | some fn =>
      ∀ x args ds h hf c, c ≤ 0 → S.pre x args ds h c → h.Disjoint hf → h.AddrOkO O.isPriv w →
        ∀ mem, (h.union hf).In mem → (∀ addr, mem addr < 2 ^ w) → (∀ v ∈ args, v < 2 ^ w) →
        ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
          ∃ h', (S.post x args ds u ds' * Assn.gc) h' 0 ∧
            h'.Disjoint hf ∧ (h'.union hf).In mem ∧ h'.AddrOkO O.isPriv w
  | none =>
      ∃ body, p.procs[f]? = some body ∧ ∀ x args ds₀,
        OTriE O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
          (fun o _ ds' => S.post x args ds₀ o.value ds') (E x args ds₀)

/-! ### Structural rules for `OTriE` -/

namespace OTriE

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-- Lift a deterministic `OTri` with cost `C` (and `ZeroCredit` post) into `OTriE`. -/
theorem of_otri {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {C : ℕ}
    (ht : OTri O w p (fun ρ ds => $ (C : ℤ) * P ρ ds) s Q)
    (hQ : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds)) :
    OTriE O w p P s Q (C : ENNReal) := by
  intro st ds h hf c hc hPre hd hin hok hw
  have hpre' : ($ (C : ℤ) * P st.regs ds) h ((C : ℤ) + c) :=
    Assn.credits_mul_apply.mpr (by simpa using hPre)
  have hle : ∀ ω, costOfO O w p s Q st ds hf ω ≤ (C : ENNReal) := fun ω => by
    have he : OEndsOk O w p ω s Q st ds hf ((C : ℤ) + c) :=
      ht st ds ω h hf _ hpre' hd hin hok hw
    exact costOfO_le_of_oEndsOk (he.mono_credits (by omega)) hQ
  calc (∫⁻ ω, costOfO O w p s Q st ds hf ω ∂coins)
      ≤ ∫⁻ _, (C : ENNReal) ∂coins := lintegral_mono hle
    _ = (C : ENNReal) := by simp

theorem mono_bound {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E E' : ENNReal}
    (ht : OTriE O w p P s Q E) (hE : E ≤ E') : OTriE O w p P s Q E' :=
  fun st ds h hf c hc hP hd hin hok hw => le_trans (ht st ds h hf c hc hP hd hin hok hw) hE

theorem mono_pre {P P' : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : OTriE O w p P s Q E) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds) : OTriE O w p P' s Q E :=
  fun st ds h hf c hc hP' => ht st ds h hf c hc (hP _ _ _ _ hP')

theorem mono_post {P : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : OTriE O w p P s Q E) (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) :
    OTriE O w p P s Q' E :=
  fun st ds h hf c hc hP hd hin hok hw =>
    le_trans (lintegral_mono fun _ => costOfO_mono_post hQ) (ht st ds h hf c hc hP hd hin hok hw)

theorem post_gc {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : OTriE O w p P s (fun o ρ ds => Q o ρ ds * Assn.gc) E) : OTriE O w p P s Q E :=
  ht.mono_post fun _ _ _ => le_rfl

/-- **Frame rule for `OTriE`**, for any `ZeroCredit` frame `R`. -/
theorem frame {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : OTriE O w p P s Q E) {R : Assn} (hR : Assn.ZeroCredit R) :
    OTriE O w p (fun ρ ds => P ρ ds * R) s (fun o ρ ds => Q o ρ ds * R) E := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR₂⟩ := hpre
  have hc₂ : c₂ = 0 := hR h₂ c₂ hR₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  have hcost := fun ω => costOfO_frame (O := O) (w := w) (p := p) (s := s) (Q := Q) (st := st)
    (ds := ds) (ω := ω) hR₂ (by omega) hok.2 hd.2
  exact le_trans (lintegral_mono hcost)
    (ht st ds h₁ (h₂.union hf) c₁ hc₁ hP
      (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw)

/-- Garbage in the precondition may be thrown away. -/
theorem gc_pre {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : OTriE O w p P s Q E) : OTriE O w p (fun ρ ds => P ρ ds * Assn.gc) s Q E := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hc₂⟩ := hpre
  have h2 : 0 ≤ c₂ := hc₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  have hcost : ∀ ω, costOfO O w p s Q st ds hf ω ≤ costOfO O w p s Q st ds (h₂.union hf) ω := fun ω => by
    calc costOfO O w p s Q st ds hf ω
        ≤ costOfO O w p s (fun o ρ ds' => Q o ρ ds' * Assn.gc) st ds hf ω :=
          costOfO_mono_post fun _ _ _ => le_rfl
      _ ≤ costOfO O w p s Q st ds (h₂.union hf) ω :=
          costOfO_frame (show Assn.gc h₂ 0 from le_rfl) le_rfl hok.2 hd.2
  exact le_trans (lintegral_mono hcost)
    (ht st ds h₁ (h₂.union hf) c₁ hc₁ hP
      (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw)

/-- **Consequence** with affine entailment on both sides and a larger bound. -/
theorem conseq {P P' : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {E E' : ENNReal}
    (ht : OTriE O w p P s Q E) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds * Assn.gc)
    (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) (hE : E ≤ E') : OTriE O w p P' s Q' E' :=
  ((ht.gc_pre.mono_pre hP).mono_post hQ).mono_bound hE

theorem pure_pre {φ : Prop} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : φ → OTriE O w p P s Q E) : OTriE O w p (fun ρ ds => ⌜φ⌝ * P ρ ds) s Q E := by
  intro st ds h hf c hc hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st ds h hf c hc hP

theorem exists_pre {α : Sort*} {P : α → Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {E : ENNReal} (ht : ∀ x, OTriE O w p (P x) s Q E) :
    OTriE O w p (fun ρ ds => ⨆ x, P x ρ ds) s Q E := by
  intro st ds h hf c hc hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st ds h hf c hc hx

theorem of_regs {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → OTriE O w p (fun ρ ds => ⌜ρ = ρ₀⌝ * P ρ ds) s Q E) :
    OTriE O w p P s Q E := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht st.regs hw.1 st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_oracle {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : ∀ ds₀, OTriE O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ ds) s Q E) :
    OTriE O w p P s Q E := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht ds st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_wordFact {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {φ : Prop} {E : ENNReal}
    (hφ : ∀ ρ ds, WordFact w (P ρ ds) φ) (ht : φ → OTriE O w p P s Q E) :
    OTriE O w p P s Q E := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht (hφ _ _ h c hP hok.addrOk st.mem hin.of_union_left hw.2) st ds h hf c hc hP hd hin hok hw

/-- **Markov's inequality for `OTriE`**: converts an expected-cost bound `E` into an `OTriP` at
fixed budget `T` with failure probability at most `E / (T + 1)`. -/
theorem markov {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {E : ENNReal}
    (ht : OTriE O w p P s Q E) (hP : ∀ ρ ds, Assn.ZeroCredit (P ρ ds)) (T : ℕ) :
    OTriP O w p (fun ρ ds => $ (T : ℤ) * P ρ ds) s Q (E / ((T + 1 : ℕ) : ENNReal)) := by
  intro st ds h hf c hpre hd hin hok hw
  have hP' : P st.regs ds h (c - (T : ℤ)) := Assn.credits_mul_apply.mp hpre
  have hcT : c - (T : ℤ) = 0 := hP st.regs ds h (c - (T : ℤ)) hP'
  have hsub : {ω | ¬ OEndsOk O w p ω s Q st ds hf c} ⊆
      {ω | ((T + 1 : ℕ) : ENNReal) ≤ costOfO O w p s Q st ds hf ω} := by
    intro ω hω
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have hfin : costOfO O w p s Q st ds hf ω < ⊤ := lt_trans hlt (ENNReal.natCast_lt_top _)
    obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp hfin
    rw [costOfO_eq_nat_iff.mpr hk, Nat.cast_lt] at hlt
    exact hω (hk.to_oEndsOk (by omega))
  have hne0 : ((T + 1 : ℕ) : ENNReal) ≠ 0 := by simp
  have hnetop : ((T + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc coins {ω | ¬ OEndsOk O w p ω s Q st ds hf c}
      ≤ coins {ω | ((T + 1 : ℕ) : ENNReal) ≤ costOfO O w p s Q st ds hf ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, costOfO O w p s Q st ds hf ω ∂coins) / ((T + 1 : ℕ) : ENNReal) :=
        coins_ge_le_div_lintegral (measurable_costOfO O w p s Q st ds hf) hne0 hnetop
    _ ≤ E / ((T + 1 : ℕ) : ENNReal) := by
        gcongr
        exact ht st ds h hf _ (by omega) hP' hd hin hok hw

/-- Transfer `OTriE` across oracles `O₁ → O₂` sharing `isPriv`, when `s` calls no oracle
procedure of either `O₁` or `O₂`. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (hpriv : O₁.isPriv = O₂.isPriv)
    (hall : s.AllCalls p fun g => O₁.call g = none ∧ O₂.call g = none)
    (ht : OTriE O₁ w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) E) :
    σ₁ → OTriE O₂ w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) E := by
  intro ds₁ st ds₂ h hf c hc hP hd hin hok hw
  have hce : ∀ ω, costOfO O₂ w p s (fun o ρ _ => Q o ρ) st ds₂ hf ω ≤
      costOfO O₁ w p s (fun o ρ _ => Q o ρ) st ds₁ hf ω := fun ω =>
    le_trans (costOfO_mono_post fun _ _ _ h' c' H => Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mp H).2)
      (costOfO_transfer (ds₁ := ds₁) (ds₂ := ds₂) hpriv hall)
  exact le_trans (lintegral_mono hce) (ht st ds₁ h hf c hc hP hd hin (hpriv ▸ hok) hw)

/-! ### Fresh-bits sequential composition helper -/

/-- General fresh-bits additive composition helper for `OTriE`. -/
theorem lintegral_bind_add {s : Stmt} {R : Outcome → Regs → σ → Assn} {st : State} {ds : σ}
    {hf : Heap} {E₁ E₂ : ENNReal} (hw : WordsOk w st)
    (hs : (∫⁻ ω, costOfO O w p s R st ds hf ω ∂coins) ≤ E₁)
    (F : (ℕ → Bool) → ENNReal) (a : ℕ)
    (hnext : State → σ → (ℕ → Bool) → ENNReal)
    (hnext_meas : ∀ st₁ ds₁, Measurable (hnext st₁ ds₁))
    (hnext_dep : ∀ st₁ ds₁, DependsOn (hnext st₁ ds₁) {i | st₁.pos ≤ i})
    (hnext_le : ∀ st₁ ds₁ h₁, (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 → h₁.Disjoint hf →
      (h₁.union hf).In st₁.mem → h₁.AddrOkO O.isPriv w → WordsOk w st₁ →
      (∫⁻ ω, hnext st₁ ds₁ ω ∂coins) ≤ E₂)
    (hret : ∀ ω v st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ →
      (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 → h₁.Disjoint hf → (h₁.union hf).In st₁.mem →
      h₁.AddrOkO O.isPriv w → F ω ≤ (k₁ : ENNReal) + (a : ENNReal))
    (hnorm : ∀ ω st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds .normal st₁ ds₁ k₁ →
      (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 → h₁.Disjoint hf → (h₁.union hf).In st₁.mem →
      h₁.AddrOkO O.isPriv w → F ω ≤ (k₁ : ENNReal) + (a : ENNReal) + hnext st₁ ds₁ ω) :
    (∫⁻ ω, F ω ∂coins) ≤ E₁ + (a : ENNReal) + E₂ := by
  classical
  by_cases hE₁ : E₁ = ⊤
  · subst hE₁; simp
  have htop_zero : coins {ω | costOfO O w p s R st ds hf ω = ⊤} = 0 := by
    by_contra hne
    have hinf : (∫⁻ ω, costOfO O w p s R st ds hf ω ∂coins) = ⊤ := by
      have hge : ⊤ * coins {ω | costOfO O w p s R st ds hf ω = ⊤} ≤
          ∫⁻ ω, costOfO O w p s R st ds hf ω ∂coins := by
        simpa using mul_meas_ge_le_lintegral₀ (measurable_costOfO O w p s R st ds hf).aemeasurable ⊤
      rw [ENNReal.top_mul hne] at hge
      exact top_unique hge
    exact hE₁ (top_unique (hinf ▸ hs))
  let GoodNorm (st₁ : State) (ds₁ : σ) : Prop :=
    ∃ h₁, (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧
      h₁.AddrOkO O.isPriv w
  let τ : (ℕ → Bool) → Option (ℕ × (State × σ × ℕ)) := fun ω =>
    if h : ∃ x : State × σ × ℕ, RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧ GoodNorm x.1 x.2.1 then
      some (h.choose.1.pos, h.choose)
    else none
  have hτ_some : ∀ ω q x, τ ω = some (q, x) →
      q = x.1.pos ∧ RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧ GoodNorm x.1 x.2.1 := by
    intro ω q x hω
    dsimp only [τ] at hω
    split_ifs at hω with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl⟩ := hω
    exact ⟨rfl, h.choose_spec⟩
  have hτ_of : ∀ ω st₁ ds₁ k₁, RunsO O w p ω s st ds .normal st₁ ds₁ k₁ → GoodNorm st₁ ds₁ →
      τ ω = some (st₁.pos, (st₁, ds₁, k₁)) := by
    intro ω st₁ ds₁ k₁ hr hg
    have h : ∃ x : State × σ × ℕ, RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧ GoodNorm x.1 x.2.1 :=
      ⟨(st₁, ds₁, k₁), hr, hg⟩
    dsimp only [τ]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have hdet := h.choose_spec.1.det hr
    have hpeq : h.choose = (st₁, ds₁, k₁) := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
    rw [hpeq]
  have hτ : PrefixDetermined τ := by
    intro ω ω' q x hω heq
    obtain ⟨rfl, hr, hg⟩ := hτ_some ω q x hω
    exact hτ_of ω' x.1 x.2.1 x.2.2 (hr.congr_bits fun i _ hi => heq i hi) hg
  let G_ret : (ℕ → Bool) → ENNReal := fun ω =>
    if h : ∃ v st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ ∧
        (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
        (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w then
      costOfO O w p s R st ds hf ω + (a : ENNReal)
    else 0
  have hF_ae : F ≤ᵐ[coins] fun ω =>
      G_ret ω + match τ ω with
        | none => 0
        | some (_, x) => ((x.2.2 : ENNReal) + (a : ENNReal)) + hnext x.1 x.2.1 ω := by
    have hfin_ae : ∀ᵐ ω ∂coins, costOfO O w p s R st ds hf ω ≠ ⊤ := by
      rw [ae_iff]; simpa using htop_zero
    filter_upwards [hfin_ae] with ω hfin
    obtain ⟨k₁, hk₁⟩ := costOfO_lt_top_iff.mp (lt_top_iff_ne_top.mpr hfin)
    have ⟨o, st₁, ds₁, h₁, hrun, hq, hd₁, hin₁, hok₁⟩ := hk₁
    cases o with
    | returned v =>
      have hcond : ∃ v st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ ∧
          (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
          (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w :=
        ⟨v, st₁, ds₁, k₁, h₁, hrun, hq, hd₁, hin₁, hok₁⟩
      have hG : G_ret ω = (k₁ : ENNReal) + (a : ENNReal) := by
        dsimp only [G_ret]
        rw [dite_eq_left_of_eq_true (eq_true hcond), costOfO_eq_nat_iff.mpr hk₁]
      calc F ω ≤ (k₁ : ENNReal) + (a : ENNReal) := hret ω v st₁ ds₁ k₁ h₁ hrun hq hd₁ hin₁ hok₁
        _ = G_ret ω := hG.symm
        _ ≤ G_ret ω + _ := le_self_add
    | normal =>
      have hτeq : τ ω = some (st₁.pos, (st₁, ds₁, k₁)) :=
        hτ_of ω st₁ ds₁ k₁ hrun ⟨h₁, hq, hd₁, hin₁, hok₁⟩
      rw [hτeq]
      calc F ω ≤ (k₁ : ENNReal) + (a : ENNReal) + hnext st₁ ds₁ ω :=
          hnorm ω st₁ ds₁ k₁ h₁ hrun hq hd₁ hin₁ hok₁
        _ ≤ G_ret ω + ((k₁ : ENNReal) + (a : ENNReal) + hnext st₁ ds₁ ω) := le_add_self
  have hbind := coins_lintegral_bind_add_le τ hτ
    (fun x : State × σ × ℕ => (x.2.2 : ENNReal) + (a : ENNReal))
    (fun x : State × σ × ℕ => hnext x.1 x.2.1) E₂
    (fun _ _ x _ => hnext_meas x.1 x.2.1)
    (fun ω q x hω => by obtain ⟨rfl, -⟩ := hτ_some ω q x hω; exact hnext_dep x.1 x.2.1)
    (fun ω q x hω => by
      obtain ⟨_, hrun, h₁, hq, hd₁, hin₁, hok₁⟩ := hτ_some ω q x hω
      exact hnext_le x.1 x.2.1 h₁ hq hd₁ hin₁ hok₁ (RunsO.wordsOk hrun hw).1)
  have hsum_le : ∀ ω,
      G_ret ω + (match τ ω with | none => 0 | some (_, x) => (x.2.2 : ENNReal) + (a : ENNReal)) ≤
      costOfO O w p s R st ds hf ω + (a : ENNReal) := by
    intro ω
    cases hτw : τ ω with
    | none =>
      simp only [add_zero]; dsimp only [G_ret]
      split_ifs
      · exact le_rfl
      · exact zero_le
    | some qx =>
      rcases qx with ⟨q, st₁, ds₁, k₁⟩
      obtain ⟨_, hrun, h₁, hq, hd₁, hin₁, hok₁⟩ := hτ_some ω q (st₁, ds₁, k₁) hτw
      have hG0 : G_ret ω = 0 := by
        dsimp only [G_ret]
        split_ifs with hc
        · obtain ⟨v, st₂, ds₂, k₂, _, hrun₂, -⟩ := hc
          have := (hrun.det hrun₂).1
          cases this
        · rfl
      rw [hG0, zero_add]
      have hk₁ : OEndsAt O w p ω s R st ds hf k₁ :=
        ⟨.normal, st₁, ds₁, h₁, hrun, hq, hd₁, hin₁, hok₁⟩
      rw [costOfO_eq_nat_iff.mpr hk₁]
  have hG_meas : Measurable G_ret := by
    let S_ret := {ω | ∃ v st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ ∧
        (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
        (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w}
    have hSm : MeasurableSet S_ret := by
      have heq : S_ret = {ω | ∃ o st₁ ds₁ k₁, RunsO O w p ω s st ds o st₁ ds₁ k₁ ∧
          ∃ v, o = .returned v ∧ ∃ h₁, (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 ∧
            h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w} := by
        ext ω
        constructor
        · rintro ⟨v, st₁, ds₁, k₁, h₁, hr, rest⟩; exact ⟨.returned v, st₁, ds₁, k₁, hr, v, rfl, h₁, rest⟩
        · rintro ⟨_, st₁, ds₁, k₁, hr, v, rfl, h₁, rest⟩; exact ⟨v, st₁, ds₁, k₁, h₁, hr, rest⟩
      rw [heq]
      exact measurableSet_exists_runsO O w p s st ds _
    have hGeq : G_ret = S_ret.indicator (fun ω => costOfO O w p s R st ds hf ω + (a : ENNReal)) := by
      funext ω
      by_cases h : ω ∈ S_ret
      · have h' : ∃ v st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ ∧
            (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
            (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w := h
        simp only [G_ret, dite_eq_left_of_eq_true (eq_true h'), Set.indicator_of_mem h]
      · have h' : ¬ ∃ v st₁ ds₁ k₁ h₁, RunsO O w p ω s st ds (.returned v) st₁ ds₁ k₁ ∧
            (R (.returned v) st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
            (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w := h
        simp only [G_ret, dite_eq_right_of_eq_false (eq_false h'), Set.indicator_of_notMem h]
    rw [hGeq]
    exact ((measurable_costOfO O w p s R st ds hf).add measurable_const).indicator hSm
  calc (∫⁻ ω, F ω ∂coins)
      ≤ ∫⁻ ω, (G_ret ω + match τ ω with
          | none => 0
          | some (_, x) => ((x.2.2 : ENNReal) + (a : ENNReal)) + hnext x.1 x.2.1 ω) ∂coins :=
        lintegral_mono_ae hF_ae
    _ = (∫⁻ ω, G_ret ω ∂coins) +
        (∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => ((x.2.2 : ENNReal) + (a : ENNReal)) + hnext x.1 x.2.1 ω) ∂coins) :=
        lintegral_add_left hG_meas _
    _ ≤ (∫⁻ ω, G_ret ω ∂coins) +
        ((∫⁻ ω, (match τ ω with | none => 0 | some (_, x) => (x.2.2 : ENNReal) + (a : ENNReal)) ∂coins) +
          coins {ω | (τ ω).isSome} * E₂) :=
        add_le_add le_rfl (by convert hbind using 2 <;> (congr 1; funext ω; cases τ ω <;> rfl))
    _ = (∫⁻ ω, (G_ret ω + match τ ω with | none => 0 | some (_, x) => (x.2.2 : ENNReal) + (a : ENNReal)) ∂coins) +
        coins {ω | (τ ω).isSome} * E₂ := by
        rw [← add_assoc, lintegral_add_left hG_meas]
    _ ≤ (∫⁻ ω, (costOfO O w p s R st ds hf ω + (a : ENNReal)) ∂coins) + 1 * E₂ :=
        add_le_add (lintegral_mono hsum_le) (mul_le_mul_left prob_le_one E₂)
    _ = (∫⁻ ω, costOfO O w p s R st ds hf ω ∂coins) + (a : ENNReal) + E₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, one_mul]
    _ ≤ E₁ + (a : ENNReal) + E₂ := by gcongr

/-! ### Control rules: sequence, conditional, call, random word -/

/-- **Sequence rule for `OTriE`**: expected costs add, plus `1` for the sequence step. -/
theorem seq {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn} {E₁ E₂ : ENNReal}
    (hs : OTriE O w p P s R E₁) (ht : OTriE O w p (R .normal) t Q E₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriE O w p P (.seq s t) Q (E₁ + 1 + E₂) := by
  intro st ds h hf c hc hP hd hin hok hw
  have h1 := hs st ds h hf c hc hP hd hin hok hw
  rw [← Nat.cast_one (R := ENNReal)]
  refine lintegral_bind_add hw h1 (costOfO O w p (.seq s t) Q st ds hf) 1
    (fun st₁ ds₁ => costOfO O w p t Q st₁ ds₁ hf)
    (fun st₁ ds₁ => measurable_costOfO O w p t Q st₁ ds₁ hf)
    (fun st₁ ds₁ => dependsOn_costOfO O w p t Q st₁ ds₁ hf)
    (fun st₁ ds₁ h₁ hq hd₁ hin₁ hok₁ hw₁ => ht.gc_pre st₁ ds₁ h₁ hf 0 le_rfl hq hd₁ hin₁ hok₁ hw₁)
    (fun ω v st₁ ds₁ k₁ h₁ hrun hq hd₁ hin₁ hok₁ => ?_)
    (fun ω st₁ ds₁ k₁ h₁ hrun hq hd₁ hin₁ hok₁ => ?_)
  · have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + 1) := by
      refine ⟨.returned v, st₁, ds₁, h₁, runsO_seq_iff.mpr (Or.inl ⟨v, k₁, hrun, rfl, rfl⟩),
        ?_, hd₁, hin₁, hok₁⟩
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq
    rw [costOfO_eq_nat_iff.mpr hend]; simp
  · by_cases h2 : ∃ k₂ : ℕ, OEndsAt O w p ω t Q st₁ ds₁ hf k₂
    · obtain ⟨k₂, hk₂⟩ := h2
      have ⟨o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂
      have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + k₂ + 1) :=
        ⟨o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, k₁, k₂, hrun, hrun₂, rfl⟩),
          hq₂, hd₂, hin₂, hok₂⟩
      rw [costOfO_eq_nat_iff.mpr hend, costOfO_eq_nat_iff.mpr hk₂]
      push_cast; ring_nf; exact le_rfl
    · rw [costOfO_eq_top_iff.mpr h2]; simp

/-- Sequence rule when the first statement terminates normally. -/
theorem seq_normal {t : Stmt} {P R : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {E₁ E₂ : ENNReal}
    (hs : OTriE O w p P s (fun o ρ ds => ⌜o = .normal⌝ * R ρ ds) E₁)
    (ht : OTriE O w p R t Q E₂) :
    OTriE O w p P (.seq s t) Q (E₁ + 1 + E₂) := by
  refine seq hs (ht.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun _ => le_rfl) fun v ρ ds => ?_
  exact Assn.pure_mul_le.mpr fun h => absurd h (by simp)

/-- **Conditional rule for `OTriE`**: only the active branch executes, paying `e.size + 1`. -/
theorem cond {ρ : Regs} {ds₀ : σ} {H : Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → Regs → σ → Assn} {E : ENNReal} (he : EvalsToO O.isPriv w ρ H e v)
    (hs : v ≠ 0 → OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) s Q E)
    (ht : v = 0 → OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) t Q E) :
    OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.cond e s t) Q
      ((e.size + 1 : ℕ) + E) := by
  have hbr : OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (if v = 0 then t else s) Q E := by
    by_cases hv : v = 0
    · rw [ite_eq_left hv]; exact ht hv
    · rw [ite_eq_right hv]; exact hs hv
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨⟨hρ, rfl⟩, hH⟩ := Assn.pure_mul_apply.mp hpre
  have hev := he.eval hρ hH hok hin.of_union_left
  have hpt : ∀ ω, costOfO O w p (.cond e s t) Q st ds hf ω ≤
      ((e.size + 1 : ℕ) : ENNReal) + costOfO O w p (if v = 0 then t else s) Q st ds hf ω := fun ω => by
    by_cases h2 : ∃ k : ℕ, OEndsAt O w p ω (if v = 0 then t else s) Q st ds hf k
    · obtain ⟨k, hk⟩ := h2
      have ⟨o, st', ds', h', hrun, rest⟩ := hk
      have hend : OEndsAt O w p ω (.cond e s t) Q st ds hf (e.size + k + 1) :=
        ⟨o, st', ds', h', runsO_cond_iff.mpr ⟨v, k, hev, hrun, rfl⟩, rest⟩
      rw [costOfO_eq_nat_iff.mpr hend, costOfO_eq_nat_iff.mpr hk]
      push_cast; ring_nf; exact le_rfl
    · rw [costOfO_eq_top_iff.mpr h2]; simp
  calc (∫⁻ ω, costOfO O w p (.cond e s t) Q st ds hf ω ∂coins)
      ≤ ∫⁻ ω, (((e.size + 1 : ℕ) : ENNReal) +
          costOfO O w p (if v = 0 then t else s) Q st ds hf ω) ∂coins := lintegral_mono hpt
    _ = ((e.size + 1 : ℕ) : ENNReal) +
          ∫⁻ ω, costOfO O w p (if v = 0 then t else s) Q st ds hf ω ∂coins := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ((e.size + 1 : ℕ) : ENNReal) + E := by
        gcongr; exact hbr st ds h hf c hc hpre hd hin hok hw

/-- **Call rule for `OTriE`**: works uniformly for both oracle-intercepted calls
(`O.call f = some fn`) and normal procedures (`O.call f = none`), adding `argsSize args + 1`. -/
theorem call {α : Type u} {f r : ℕ} {args : List Expr} {S : OSpec σ α}
    {E : α → List ℕ → σ → ENNReal} (hf : OMeetsE O w p f S E) {x : α} {vs : List ℕ}
    {ρ : Regs} {ds₀ : σ} {F : Assn} (hF : Assn.ZeroCredit F)
    (hargs : EvalsArgsO O.isPriv w ρ (S.pre x vs ds₀ * F) args vs) :
    OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * (S.pre x vs ds₀ * F)) (.call r f args)
      (fun o ρ' ds' =>
        ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (S.post x vs ds₀ v ds' * F))
      ((argsSize args + 1 : ℕ) + E x vs ds₀) := by
  intro st ds h hf' c hc hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_mul_apply.mp hpre
  have hvs := hargs.eval rfl hH hok hin.of_union_left
  have hvs_lt := evalArgsOut_lt hw.1 hw.2 hvs
  obtain ⟨hp, hFh, cp, cF, hdpF, rfl, hcsum, hP, hFF⟩ := hH
  have hcF : cF = 0 := hF hFh cF hFF
  have hcp : cp ≤ 0 := by omega
  have hd' := Heap.disjoint_union_left.mp hd
  rw [Heap.union_assoc] at hin
  have hok' := Heap.addrOkO_union.mp hok
  unfold OMeetsE at hf
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hf
    obtain ⟨u, ds', hfn, hu_lt, h₁, hq₁, hd₁, hin₁, hok₁⟩ :=
      hf x vs ds hp (hFh.union hf') cp hcp hP
        (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩) hok'.1 st.mem hin hw.2 hvs_lt
    have hpt : ∀ ω, costOfO O w p (.call r f args)
        (fun o ρ' ds'' =>
          ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ * (S.post x vs ds v ds'' * F))
        st ds hf' ω ≤ ((argsSize args + 1 : ℕ) : ENNReal) := fun ω => by
      have hrun : RunsO O w p ω (.call r f args) st ds .normal
          { st with regs := Function.update st.regs r u } ds' (argsSize args + 1) :=
        runsO_call_oracle_iff hOf |>.mpr ⟨vs, u, hvs, hfn, hu_lt, rfl, rfl, rfl⟩
      rw [Heap.disjoint_union_right] at hd₁
      obtain ⟨h_p, h_g, c_p, c_g, hdpg, rfl, hcs, hpost', hcg⟩ := hq₁
      have hd_hF : h_p.Disjoint hFh ∧ h_g.Disjoint hFh := Heap.disjoint_union_left.mp hd₁.1
      have hd_hf' : h_p.Disjoint hf' ∧ h_g.Disjoint hf' := Heap.disjoint_union_left.mp hd₁.2
      have hend : OEndsAt O w p ω (.call r f args)
          (fun o ρ' ds'' =>
            ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ * (S.post x vs ds v ds'' * F))
          st ds hf' (argsSize args + 1) := by
        refine ⟨.normal, { st with regs := Function.update st.regs r u }, ds',
          (h_p.union hFh).union h_g, hrun, ?_, ?_, ?_, ?_⟩
        · refine ⟨h_p.union hFh, h_g, c_p + cF, c_g - cF,
            Heap.disjoint_union_left.mpr ⟨hdpg, hd_hF.2.symm⟩, rfl, by omega, ?_, ?_⟩
          · dsimp only; rw [Assn.iSup_apply]
            exact ⟨u, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hF.1 hpost' hFF⟩⟩
          · show 0 ≤ c_g - cF; have : 0 ≤ c_g := hcg; omega
        · exact Heap.disjoint_union_left.mpr
            ⟨Heap.disjoint_union_left.mpr ⟨hd_hf'.1, hd'.2⟩, hd_hf'.2⟩
        · have hunion : ((h_p.union hFh).union h_g).union hf' =
              (h_p.union h_g).union (hFh.union hf') := by
            have hcomm : (h_p.union hFh).union h_g = (h_p.union h_g).union hFh := by
              rw [Heap.union_assoc, Heap.union_comm hd_hF.2.symm, ← Heap.union_assoc]
            rw [hcomm, Heap.union_assoc]
          rwa [hunion]
        · rw [Heap.addrOkO_union] at hok₁ ⊢
          exact ⟨Heap.addrOkO_union.mpr ⟨hok₁.1, hok'.2⟩, hok₁.2⟩
      rw [costOfO_eq_nat_iff.mpr hend]
    calc (∫⁻ ω, costOfO O w p (.call r f args) _ st ds hf' ω ∂coins)
        ≤ ∫⁻ _, ((argsSize args + 1 : ℕ) : ENNReal) ∂coins := lintegral_mono hpt
      _ = ((argsSize args + 1 : ℕ) : ENNReal) := by simp
      _ ≤ ((argsSize args + 1 : ℕ) : ENNReal) + E x vs ds := le_self_add
  | none =>
    rw [hOf] at hf
    obtain ⟨body, hproc, ht⟩ := hf
    have hst_w : WordsOk w (startState vs st.mem st.pos) := wordsOk_startState hvs_lt hw.2
    have hpt : ∀ ω, costOfO O w p (.call r f args)
        (fun o ρ' ds' =>
          ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ * (S.post x vs ds v ds' * F))
        st ds hf' ω ≤ ((argsSize args + 1 : ℕ) : ENNReal) +
        costOfO O w p body (fun o _ ds' => S.post x vs ds o.value ds')
          (startState vs st.mem st.pos) ds (hFh.union hf') ω := fun ω => by
      by_cases h2 : ∃ k₁ : ℕ, OEndsAt O w p ω body (fun o _ ds' => S.post x vs ds o.value ds')
          (startState vs st.mem st.pos) ds (hFh.union hf') k₁
      · obtain ⟨k₁, hk₁⟩ := h2
        have hfr := hk₁.frame hFF (by omega) hok'.2 hd'.2
        obtain ⟨o₁, st₁, ds₁, h₁, hrun₁, hq₁, hd₁, hin₁, hok₁⟩ := hfr
        have hend : OEndsAt O w p ω (.call r f args)
            (fun o ρ' ds' =>
              ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ * (S.post x vs ds v ds' * F))
            st ds hf' (argsSize args + k₁ + 1) := by
          refine ⟨.normal, { st₁ with regs := Function.update st.regs r o₁.value }, ds₁, h₁,
            runsO_call_proc_iff hOf |>.mpr ⟨vs, body, o₁, st₁, k₁, hvs, hproc, hrun₁, rfl, rfl, rfl⟩,
            ?_, hd₁, hin₁, hok₁⟩
          rw [Assn.iSup_mul, Assn.iSup_apply]
          refine ⟨o₁.value, ?_⟩
          rw [mul_assoc]
          exact Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hq₁⟩
        rw [costOfO_eq_nat_iff.mpr hend, costOfO_eq_nat_iff.mpr hk₁]
        push_cast; ring_nf; exact le_rfl
      · rw [costOfO_eq_top_iff.mpr h2]; simp
    calc (∫⁻ ω, costOfO O w p (.call r f args) _ st ds hf' ω ∂coins)
        ≤ ∫⁻ ω, (((argsSize args + 1 : ℕ) : ENNReal) +
            costOfO O w p body (fun o _ ds' => S.post x vs ds o.value ds')
              (startState vs st.mem st.pos) ds (hFh.union hf') ω) ∂coins := lintegral_mono hpt
      _ = ((argsSize args + 1 : ℕ) : ENNReal) +
            ∫⁻ ω, costOfO O w p body (fun o _ ds' => S.post x vs ds o.value ds')
              (startState vs st.mem st.pos) ds (hFh.union hf') ω ∂coins := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ((argsSize args + 1 : ℕ) : ENNReal) + E x vs ds := by
          gcongr
          exact ht x vs ds (startState vs st.mem st.pos) ds hp (hFh.union hf') cp hcp
            (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hP⟩)
            (Heap.disjoint_union_right.mpr ⟨hdpF, hd'.1⟩) hin hok'.1 hst_w

/-- **Averaging over a random word (`rand r; t`)** for `OTriE`. -/
theorem rand_seq {ρ : Regs} {ds₀ : σ} {H : Assn} {r : ℕ} {t : Stmt}
    {Q : Outcome → Regs → σ → Assn} {E : ℕ → ENNReal}
    (ht : ∀ u < 2 ^ w,
      OTriE O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r u ∧ ds' = ds₀⌝ * H) t Q (E u)) :
    OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.seq (.rand r) t) Q
      (2 + (2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), E u) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_mul_apply.mp hpre
  let stu : ℕ → State := fun u =>
    { st with regs := Function.update st.regs r u, pos := st.pos + w }
  let A : ℕ → Set (ℕ → Bool) := fun u => {ω | readWord ω st.pos w = u}
  have hA_dep : ∀ u, DependsOn (· ∈ A u) {i | i < st.pos + w} := fun u ω₁ ω₂ heq => by
    show (readWord ω₁ st.pos w = u) = (readWord ω₂ st.pos w = u)
    rw [readWord_congr fun i _ hi => heq i hi]
  have hA_meas : ∀ u, MeasurableSet (A u) := fun u =>
    measurableSet_of_dependsOn_finite (Set.finite_lt_nat _) (hA_dep u)
  have hA_disj : ((Finset.range (2 ^ w) : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hA_union : (⋃ u ∈ Finset.range (2 ^ w), A u) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨readWord ω st.pos w, readWord_lt _ _ _, rfl⟩
  have hpt : ∀ u < 2 ^ w, ∀ ω ∈ A u,
      costOfO O w p (.seq (.rand r) t) Q st ds hf ω ≤
        2 + costOfO O w p t Q (stu u) ds hf ω := by
    intro u _ ω hω
    by_cases h2 : ∃ k : ℕ, OEndsAt O w p ω t Q (stu u) ds hf k
    · obtain ⟨k, hk⟩ := h2
      have ⟨o, st', ds', h', hrun, rest⟩ := hk
      have hr : RunsO O w p ω (.rand r) st ds .normal (stu u) ds 1 :=
        runsO_rand_iff.mpr ⟨rfl, by simp [stu, show readWord ω st.pos w = u from hω], rfl, rfl⟩
      have hend : OEndsAt O w p ω (.seq (.rand r) t) Q st ds hf (1 + k + 1) :=
        ⟨o, st', ds', h', runsO_seq_iff.mpr (Or.inr ⟨stu u, ds, 1, k, hr, hrun, rfl⟩), rest⟩
      rw [costOfO_eq_nat_iff.mpr hend, costOfO_eq_nat_iff.mpr hk]
      have : (1 + k + 1 : ℕ) = 2 + k := by omega
      rw [this]; push_cast; exact le_rfl
    · rw [costOfO_eq_top_iff.mpr h2]; simp
  have hwords_u : ∀ u < 2 ^ w, WordsOk w (stu u) := fun u hu => by
    refine ⟨fun x => ?_, hw.2⟩
    by_cases hx : x = r
    · subst hx; simpa [stu] using hu
    · simpa [stu, Function.update_of_ne hx] using hw.1 x
  calc (∫⁻ ω, costOfO O w p (.seq (.rand r) t) Q st ds hf ω ∂coins)
      = ∫⁻ ω in (⋃ u ∈ Finset.range (2 ^ w), A u),
          costOfO O w p (.seq (.rand r) t) Q st ds hf ω ∂coins := by
        rw [hA_union, Measure.restrict_univ]
    _ = ∑ u ∈ Finset.range (2 ^ w),
          ∫⁻ ω in A u, costOfO O w p (.seq (.rand r) t) Q st ds hf ω ∂coins :=
        lintegral_biUnion_finset hA_disj (fun u _ => hA_meas u) _
    _ ≤ ∑ u ∈ Finset.range (2 ^ w),
          ∫⁻ ω in A u, (2 + costOfO O w p t Q (stu u) ds hf ω) ∂coins := by
        refine Finset.sum_le_sum fun u hu => ?_
        exact setLIntegral_mono' (hA_meas u) (hpt u (Finset.mem_range.mp hu))
    _ = ∑ u ∈ Finset.range (2 ^ w),
          coins (A u) * (2 + ∫⁻ ω, costOfO O w p t Q (stu u) ds hf ω ∂coins) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          coins_setLIntegral_eq_mul_lt_ge (st.pos + w) (hA_dep u)
            (measurable_costOfO O w p t Q (stu u) ds hf)
            (dependsOn_costOfO O w p t Q (stu u) ds hf),
          mul_add, mul_comm (2 : ENNReal)]
    _ ≤ ∑ u ∈ Finset.range (2 ^ w), (2 ^ w : ENNReal)⁻¹ * (2 + E u) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu' := Finset.mem_range.mp hu
        rw [coins_readWord_eq st.pos w u hu']
        gcongr
        exact ht u hu' (stu u) ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩)
          hd hin hok (hwords_u u hu')
    _ = (2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), (2 + E u) :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 ^ w : ENNReal)⁻¹ * ((2 ^ w : ENNReal) * 2 + ∑ u ∈ Finset.range (2 ^ w), E u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_cast
    _ = 2 + (2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), E u := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-! ### Bounded and well-founded loops -/

/-- **Well-founded loop rule for `OTriE`**. -/
theorem loop_wf {γ : Type*} {e : Expr} {body : Stmt} (I : γ → Regs → σ → Assn)
    (μ : γ → ℕ) (Φ : γ → ENNReal) {Q : Outcome → Regs → σ → Assn}
    (hI : ∀ g ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I g ρ ds) e v ∧
      (v = 0 → I g ρ ds ≤ Q .normal ρ ds * Assn.gc ∧ ((e.size + 1 : ℕ) : ENNReal) ≤ Φ g) ∧
      (v ≠ 0 → ∃ E_step B_next : ENNReal,
        E_step + ((e.size + 1 : ℕ) : ENNReal) + B_next ≤ Φ g ∧
        OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I g ρ' ds') body
          (outcomePostO (fun ρ' ds' => ⨆ g', ⌜μ g' < μ g ∧ Φ g' ≤ B_next⌝ * I g' ρ' ds')
            fun u => Q (.returned u)) E_step))
    (g : γ) : OTriE O w p (I g) (.loop e body) Q (Φ g) := by
  have hmain : ∀ n g, μ g = n → OTriE O w p (I g) (.loop e body) Q (Φ g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro g rfl st ds h hf c hc hIg hd hin hok hw
      obtain ⟨v, hev, hz, hnz⟩ := hI g st.regs ds
      have hval := hev.eval rfl hIg hok hin.of_union_left
      by_cases hv : v = 0
      · subst hv
        obtain ⟨hpost, hle⟩ := hz rfl
        have hcost : ∀ ω, costOfO O w p (.loop e body) Q st ds hf ω ≤
            ((e.size + 1 : ℕ) : ENNReal) := fun ω => by
          have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + 1) :=
            ⟨.normal, st, ds, h, runsO_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl, rfl⟩),
              Assn.mul_gc_zero_of_le_zero (hpost h c hIg) hc, hd, hin, hok⟩
          rw [costOfO_eq_nat_iff.mpr hend]
        calc (∫⁻ ω, costOfO O w p (.loop e body) Q st ds hf ω ∂coins)
            ≤ ∫⁻ _, ((e.size + 1 : ℕ) : ENNReal) ∂coins := lintegral_mono hcost
          _ = ((e.size + 1 : ℕ) : ENNReal) := by simp
          _ ≤ Φ g := hle
      · obtain ⟨E_step, B_next, hΦ, hbody⟩ := hnz hv
        have h1 := hbody st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hIg⟩) hd hin hok hw
        have hnext : OTriE O w p (fun ρ' ds' => ⨆ g', ⌜μ g' < μ g ∧ Φ g' ≤ B_next⌝ * I g' ρ' ds')
            (.loop e body) Q B_next :=
          exists_pre fun g' => pure_pre fun ⟨hlt, hle⟩ => (ih (μ g') hlt g' rfl).mono_bound hle
        refine le_trans (lintegral_bind_add hw h1 (costOfO O w p (.loop e body) Q st ds hf)
          (e.size + 1)
          (fun st₁ ds₁ => costOfO O w p (.loop e body) Q st₁ ds₁ hf)
          (fun st₁ ds₁ => measurable_costOfO O w p (.loop e body) Q st₁ ds₁ hf)
          (fun st₁ ds₁ => dependsOn_costOfO O w p (.loop e body) Q st₁ ds₁ hf)
          (fun st₁ ds₁ h₁ hq hd₁ hin₁ hok₁ hw₁ =>
            hnext.gc_pre st₁ ds₁ h₁ hf 0 le_rfl hq hd₁ hin₁ hok₁ hw₁)
          (fun ω u st₁ ds₁ k₁ h₁ hrun hq hd₁ hin₁ hok₁ => ?_)
          (fun ω st₁ ds₁ k₁ h₁ hrun hq hd₁ hin₁ hok₁ => ?_)) hΦ
        · have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + k₁ + 1) :=
            ⟨.returned u, st₁, ds₁, h₁,
              runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun, rfl, rfl⟩)),
              hq, hd₁, hin₁, hok₁⟩
          rw [costOfO_eq_nat_iff.mpr hend]
          push_cast; ring_nf; exact le_rfl
        · by_cases h2 : ∃ k₂ : ℕ, OEndsAt O w p ω (.loop e body) Q st₁ ds₁ hf k₂
          · obtain ⟨k₂, hk₂⟩ := h2
            have ⟨o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂
            have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + k₁ + k₂ + 1) :=
              ⟨o₂, st₂, ds₂, h₂,
                runsO_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k₂, hval, hv, hrun, hrun₂, rfl⟩)),
                hq₂, hd₂, hin₂, hok₂⟩
            rw [costOfO_eq_nat_iff.mpr hend, costOfO_eq_nat_iff.mpr hk₂]
            push_cast; ring_nf; exact le_rfl
          · rw [costOfO_eq_top_iff.mpr h2]; simp
  exact hmain (μ g) g rfl

/-- **Bounded loop rule for `OTriE`**. -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {E_step : ENNReal}
    (hI : ∀ n ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I n ρ ds) e v ∧
      (v = 0 → I n ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → n ≠ 0 ∧ OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I n ρ' ds') body
        (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < n⌝ * I m ρ' ds') fun u => Q (.returned u)) E_step))
    (n : ℕ) :
    OTriE O w p (I n) (.loop e body) Q
      (((e.size + 1 : ℕ) : ENNReal) + (n : ENNReal) * (E_step + ((e.size + 1 : ℕ) : ENNReal))) := by
  let Φ : ℕ → ENNReal := fun k =>
    ((e.size + 1 : ℕ) : ENNReal) + (k : ENNReal) * (E_step + ((e.size + 1 : ℕ) : ENNReal))
  refine loop_wf I id Φ (fun k ρ ds => ?_) n
  obtain ⟨v, hev, hz, hnz⟩ := hI k ρ ds
  refine ⟨v, hev, fun hv => ⟨hz hv, le_self_add⟩, fun hv => ?_⟩
  obtain ⟨hk, hbody⟩ := hnz hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨E_step, Φ m, ?_, hbody.mono_post fun o ρ' ds' => ?_⟩
  · dsimp only [Φ]; push_cast; ring_nf; exact le_rfl
  · cases o with
    | returned u => exact Assn.le_mul_gc _
    | normal =>
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine iSup_le fun j => Assn.pure_mul_le.mpr fun hj => ?_
      have hΦle : Φ j ≤ Φ m := by dsimp only [Φ]; gcongr; exact Nat.lt_succ_iff.mp hj
      exact le_trans (Assn.le_pure_mul ⟨hj, hΦle⟩ le_rfl)
        (le_iSup (fun j => ⌜j < m + 1 ∧ Φ j ≤ Φ m⌝ * I j ρ' ds') j)

end OTriE

/-! ### `OMeetsE` rules -/

namespace OMeetsE

variable {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}

/-- Construct `OMeetsE` for a non-oracle procedure (`O.call f = none`) from a body proof. -/
theorem of_body {S : OSpec σ α} {E : α → List ℕ → σ → ENNReal} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hbody : ∀ x args ds₀,
      OTriE O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds') (E x args ds₀)) :
    OMeetsE O w p f S E := by
  unfold OMeetsE; rw [hO]; exact ⟨body, hproc, hbody⟩

/-- Lift a deterministic `OMeets O w p f (S.withCost T)` (with `ZeroCredit` post) into `OMeetsE`. -/
theorem of_omeets_withCost {S : OSpec σ α} {T : α → List ℕ → ℕ}
    (hS : OMeets O w p f (S.withCost T))
    (hQ : ∀ x args ds v ds', Assn.ZeroCredit (S.post x args ds v ds')) :
    OMeetsE O w p f S (fun x args _ => (T x args : ENNReal)) := by
  unfold OMeets at hS
  unfold OMeetsE
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    intro x args ds h hf c hc hpre hd hok mem hin hmem hlt
    have hpre' : ((S.withCost T).pre x args ds) h (c + (T x args : ℤ)) := by
      simp only [OSpec.withCost]
      rw [mul_comm]
      exact Assn.credits_mul_apply.mpr (by simpa using hpre)
    obtain ⟨u, ds', hfn, hu, h', c', hpost, hd', hin', hok', hle⟩ :=
      hS x args ds h hf (c + (T x args : ℤ)) hpre' hd hok mem hin hmem hlt
    refine ⟨u, ds', hfn, hu, h', ?_, hd', hin', hok'⟩
    obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, hcs, hSpost, hc2⟩ := hpost
    have hc1 : c₁ = 0 := hQ x args ds u ds' h₁ c₁ hSpost
    exact ⟨h₁, h₂, 0, 0, hd12, rfl, by omega, hc1 ▸ hSpost, le_rfl⟩
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ =>
      OTriE.of_otri (C := T x args) ?_ (fun o _ ds' => hQ x args ds₀ o.value ds')⟩
    refine (ht x args ds₀).mono_pre fun ρ ds => ?_
    simp only [OSpec.withCost]
    rw [mul_left_comm, mul_comm (S.pre x args ds₀)]

/-- Lift a deterministic `OMeetsO O w p f S g` (with `ZeroCredit` post) into `∃ K, OMeetsE`. -/
theorem of_omeetsO {S : OSpec σ α} {g : α → List ℕ → ℕ}
    (hS : OMeetsO O w p f S g)
    (hQ : ∀ x args ds v ds', Assn.ZeroCredit (S.post x args ds v ds')) :
    ∃ K : ℕ, OMeetsE O w p f S (fun x args _ => ((K * g x args : ℕ) : ENNReal)) := by
  obtain ⟨K, hK⟩ := hS
  exact ⟨K, of_omeets_withCost hK hQ⟩

theorem mono_bound {S : OSpec σ α} {E E' : α → List ℕ → σ → ENNReal} (hS : OMeetsE O w p f S E)
    (hE : ∀ x args ds, E x args ds ≤ E' x args ds) : OMeetsE O w p f S E' := by
  unfold OMeetsE at hS ⊢
  cases hOf : O.call f with
  | some fn => rw [hOf] at hS; exact hS
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    exact ⟨body, hproc, fun x args ds => (ht x args ds).mono_bound (hE x args ds)⟩

theorem conseq {S S' : OSpec σ α} {E E' : α → List ℕ → σ → ENNReal} (hS : OMeetsE O w p f S E)
    (hpre : ∀ x args ds, S'.pre x args ds ≤ S.pre x args ds * Assn.gc)
    (hpost : ∀ x args ds v ds', S.post x args ds v ds' ≤ S'.post x args ds v ds' * Assn.gc)
    (hE : ∀ x args ds, E x args ds ≤ E' x args ds) : OMeetsE O w p f S' E' := by
  unfold OMeetsE at hS ⊢
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    intro x args ds h hf c hc hpre' hd hok mem hin hmem hlt
    obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hP, hc2⟩ := hpre x args ds h c hpre'
    have hc1 : c₁ ≤ 0 := by have : 0 ≤ c₂ := hc2; omega
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.union_assoc] at hin
    rw [Heap.addrOkO_union] at hok
    obtain ⟨u, ds', hfn, hu, h', hq', hd', hin', hok'⟩ :=
      hS x args ds h₁ (h₂.union hf) c₁ hc1 hP
        (Heap.disjoint_union_right.mpr ⟨hd12, hd.1⟩) hok.1 mem hin hmem hlt
    rw [Heap.disjoint_union_right] at hd'
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcs, hSp, hcg⟩ := hq'
    have hd_h2 : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
    have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
    have hSp' : (S'.post x args ds u ds' * Assn.gc) hp cp := hpost x args ds u ds' hp cp hSp
    obtain ⟨hp', hg', cp', cg', hdpg', rfl, hcs', hSp'', hcg'⟩ := hSp'
    have hd_p' : hp'.Disjoint hg ∧ hg'.Disjoint hg := Heap.disjoint_union_left.mp hdpg
    have hd_p'2 : hp'.Disjoint h₂ ∧ hg'.Disjoint h₂ := Heap.disjoint_union_left.mp hd_h2.1
    have hd_p'f : hp'.Disjoint hf ∧ hg'.Disjoint hf := Heap.disjoint_union_left.mp hd_hf.1
    refine ⟨u, ds', hfn, hu, hp'.union ((hg'.union hg).union h₂), ?_, ?_, ?_, ?_⟩
    · refine ⟨hp', (hg'.union hg).union h₂, cp', cg' + cg,
        Heap.disjoint_union_right.mpr
          ⟨Heap.disjoint_union_right.mpr ⟨hdpg', hd_p'.1⟩, hd_p'2.1⟩,
        rfl, by omega, hSp'', ?_⟩
      show 0 ≤ cg' + cg; have : 0 ≤ cg' := hcg'; have : 0 ≤ cg := hcg; omega
    · exact Heap.disjoint_union_left.mpr
        ⟨hd_p'f.1, Heap.disjoint_union_left.mpr
          ⟨Heap.disjoint_union_left.mpr ⟨hd_p'f.2, hd_hf.2⟩, hd.2⟩⟩
    · simp only [Heap.union_assoc] at hin' ⊢; exact hin'
    · rw [Heap.addrOkO_union] at hok' ⊢
      rw [Heap.addrOkO_union] at hok'
      exact ⟨hok'.1.1, Heap.addrOkO_union.mpr ⟨Heap.addrOkO_union.mpr ⟨hok'.1.2, hok'.2⟩, hok.2⟩⟩
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ =>
      (ht x args ds₀).conseq (fun ρ ds => ?_) (fun o _ ds' => hpost x args ds₀ _ ds') (hE x args ds₀)⟩
    rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl (hpre x args ds₀)

/-- Transfer `OMeetsE` across oracles `O₁ → O₂` sharing `isPriv`, when `f` reaches no oracle
procedure of either `O₁` or `O₂`. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    {S : Spec α} {E : α → List ℕ → ENNReal}
    (hpriv : O₁.isPriv = O₂.isPriv)
    (hreach : ∀ g, p.Reaches f g → O₁.call g = none ∧ O₂.call g = none)
    (hS : OMeetsE O₁ w p f (S.toOSpec σ₁) (fun x args _ => E x args))
    (ds₁ : σ₁) :
    OMeetsE O₂ w p f (S.toOSpec σ₂) (fun x args _ => E x args) := by
  have hf := hreach f .refl
  unfold OMeetsE at hS ⊢
  rw [hf.1] at hS
  rw [hf.2]
  obtain ⟨body, hproc, hbody⟩ := hS
  refine ⟨body, hproc, fun x args ds₂ => ?_⟩
  have hall : body.AllCalls p fun g => O₁.call g = none ∧ O₂.call g = none :=
    fun g hdir m hr => hreach m ((Program.Reaches.step .refl hproc hdir).trans hr)
  have ht₁ : OTriE O₁ w p (fun ρ _ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ _ => S.post x args o.value) (E x args) := by
    intro st ds h hf c hc hP hd hin hok hw
    obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hP
    have h1 := (hbody x args ds).mono_post fun o _ _ h' c' H =>
      Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mp H).2
    exact h1 st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩) hd hin hok hw
  intro st ds' h hf c hc hP hd hin hok hw
  obtain ⟨⟨hρ, hds'⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
  subst hds'
  have hle := ht₁.transfer hpriv hall ds₁ st ds' h hf c hc
    (Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩) hd hin hok hw
  refine le_trans (lintegral_mono fun ω => ?_) hle
  by_cases hfin : ∃ k, OEndsAt O₂ w p ω body (fun o _ _ => S.post x args o.value) st ds' hf k
  · obtain ⟨k, o, st', ds_f, h', hr, hq, hd', hin', hok'⟩ := hfin
    have hds_eq : ds_f = ds' :=
      (hr.transfer (O₂ := O₁) (ds₂ := ds₁) hpriv.symm
        (fun g hg m hm => ⟨(hall g hg m hm).2, (hall g hg m hm).1⟩)).1
    have hend₂ : OEndsAt O₂ w p ω body (fun o _ ds'' => (S.toOSpec σ₂).post x args ds' o.value ds'')
        st ds' hf k := by
      refine ⟨o, st', ds_f, h', hr, ?_, hd', hin', hok'⟩
      refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨hds_eq, H⟩) le_rfl _ _ hq
    rw [costOfO_eq_nat_iff.mpr hend₂, costOfO_eq_nat_iff.mpr ⟨o, st', ds_f, h', hr, hq, hd', hin', hok'⟩]
  · rw [costOfO_eq_top_iff.mpr hfin]; exact le_top

/-- Private-region specialization: lift `∀ isPriv, OMeetsE (Oracle.priv isPriv) ...` to any oracle
`O` when `f` reaches no oracle procedure of `O`. -/
theorem of_priv {S : Spec α} {E : α → List ℕ → ENNReal}
    (hpriv : ∀ isPriv, OMeetsE (Oracle.priv isPriv) w p f (S.toOSpec Unit) (fun x args _ => E x args))
    (hno : ∀ g, p.Reaches f g → O.call g = none) :
    OMeetsE O w p f (S.toOSpec σ) (fun x args _ => E x args) :=
  transfer (O₁ := Oracle.priv O.isPriv) (O₂ := O) rfl (fun g hr => ⟨rfl, hno g hr⟩)
    (hpriv O.isPriv) ()

end OMeetsE

/-- **Recursive procedures for `OMeetsE`**: prove the body on calls of measure `n` assuming
`OMeetsE` holds on all calls of measure `< n`. -/
theorem omeetsE_of_rec {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : OSpec σ α} {E : α → List ℕ → σ → ENNReal} (μ : α → List ℕ → ℕ) {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hrec : ∀ n, OMeetsE O w p f (S.below μ n) E →
      ∀ x args ds₀, μ x args = n →
        OTriE O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
          (fun o _ ds' => S.post x args ds₀ o.value ds') (E x args ds₀)) :
    OMeetsE O w p f S E := by
  have hbelow : ∀ n, OMeetsE O w p f (S.below μ n) E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine OMeetsE.of_body hO hproc fun x args ds₀ => ?_
      refine (OTriE.pure_pre fun hlt =>
        hrec (μ x args) (ih (μ x args) hlt) x args ds₀ rfl).mono_pre fun ρ ds => by
          simp only [OSpec.below]; rw [mul_left_comm]
  exact OMeetsE.of_body hO hproc fun x args ds₀ =>
    hrec (μ x args) (hbelow (μ x args)) x args ds₀ rfl

end Vizing
