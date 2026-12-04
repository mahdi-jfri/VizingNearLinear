module

public import Vizing.Prob.OExpect
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.ProbSpec

/-!
# Expected running-time triples (`TriE` and `MeetsE`)

Non-oracle specialization of `Vizing/Prob/OExpect.lean` at `Oracle.none`. Every definition and
theorem keeps its exact signature and delegates directly to `OTriE` / `OMeetsE`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

universe u

/-! ### Definitions -/

/-- **Expected-cost separation-logic triple.** From every valid start state `(st, h, hf, c)`
satisfying `P st.regs h c` with `c ≤ 0`, the expected running time
`∫⁻ ω, costOf w p s Q st hf ω ∂coins` (counting failure or non-termination as `⊤`) is at most `E`. -/
def TriE (w : ℕ) (p : Program) (P : Regs → Assn) (s : Stmt) (Q : Outcome → Regs → Assn)
    (E : ENNReal) : Prop :=
  ∀ st h hf c, c ≤ 0 → P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w →
    WordsOk w st → (∫⁻ ω, costOf w p s Q st hf ω ∂coins) ≤ E

/-- **Procedure-level expected-cost specification.** Procedure `f` meets `S` with expected cost
at most `E x args` for every named value `x` and arguments `args`. -/
def MeetsE {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α)
    (E : α → List ℕ → ENNReal) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    TriE w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ => S.post x args o.value) (E x args)

/-! ### Equivalence with `OTriE` / `OMeetsE` at `Oracle.none` -/

theorem triE_iff_otriE_none {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} {E : ENNReal} :
    TriE w p P s Q E ↔ OTriE Oracle.none w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) E := by
  constructor
  · intro ht st ⟨⟩ h hf c hc hP hd hin hok hw
    simpa only [costOfO_none] using ht st h hf c hc hP hd hin hok.addrOk hw
  · intro ht st h hf c hc hP hd hin hok hw
    simpa only [← costOfO_none] using
      ht st () h hf c hc hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw

theorem meetsE_iff_omeetsE_none {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {E : α → List ℕ → ENNReal} :
    MeetsE w p f S E ↔ OMeetsE Oracle.none w p f (S.toOSpec Unit) (fun x args _ => E x args) := by
  unfold MeetsE OMeetsE
  simp only [Oracle.none_call, Spec.toOSpec]
  constructor
  · rintro ⟨body, hproc, hbody⟩
    refine ⟨body, hproc, fun x args ⟨⟩ => ?_⟩
    exact ((triE_iff_otriE_none.mp (hbody x args)).mono_pre fun ρ ⟨⟩ h' c' H => by
      obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩).mono_post fun o _ ⟨⟩ h' c' H =>
        Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mpr ⟨trivial, H⟩)
  · rintro ⟨body, hproc, hbody⟩
    refine ⟨body, hproc, fun x args => triE_iff_otriE_none.mpr ?_⟩
    exact ((hbody x args ()).mono_pre fun ρ ⟨⟩ h' c' H => by
      obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨by simp [hρ], hpre⟩).mono_post fun o _ ⟨⟩ h' c' H =>
        Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mp H).2

/-! ### Structural and control rules for `TriE` -/

namespace TriE

variable {w : ℕ} {p : Program} {s : Stmt}

/-- Lift a deterministic `Tri` with cost `C` (and `ZeroCredit` post) into `TriE`. -/
theorem of_tri {P : Regs → Assn} {Q : Outcome → Regs → Assn} {C : ℕ}
    (ht : Tri w p (fun ρ => $ (C : ℤ) * P ρ) s Q)
    (hQ : ∀ o ρ, Assn.ZeroCredit (Q o ρ)) :
    TriE w p P s Q (C : ENNReal) :=
  triE_iff_otriE_none.mpr (OTriE.of_otri (tri_iff_otri_none.mp ht) fun o ρ _ => hQ o ρ)

theorem mono_bound {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E E' : ENNReal}
    (ht : TriE w p P s Q E) (hE : E ≤ E') : TriE w p P s Q E' :=
  triE_iff_otriE_none.mpr ((triE_iff_otriE_none.mp ht).mono_bound hE)

theorem mono_pre {P P' : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : TriE w p P s Q E) (hP : ∀ ρ, P' ρ ≤ P ρ) : TriE w p P' s Q E :=
  triE_iff_otriE_none.mpr ((triE_iff_otriE_none.mp ht).mono_pre fun ρ _ => hP ρ)

theorem mono_post {P : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {E : ENNReal}
    (ht : TriE w p P s Q E) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) : TriE w p P s Q' E :=
  triE_iff_otriE_none.mpr ((triE_iff_otriE_none.mp ht).mono_post fun o ρ _ => hQ o ρ)

theorem post_gc {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : TriE w p P s (fun o ρ => Q o ρ * Assn.gc) E) : TriE w p P s Q E :=
  ht.mono_post fun _ _ => le_rfl

/-- **Frame rule for `TriE`**, for any `ZeroCredit` frame `R` (e.g., any spatial/logical assertion). -/
theorem frame {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : TriE w p P s Q E) {R : Assn} (hR : Assn.ZeroCredit R) :
    TriE w p (fun ρ => P ρ * R) s (fun o ρ => Q o ρ * R) E :=
  triE_iff_otriE_none.mpr ((triE_iff_otriE_none.mp ht).frame hR)

/-- Garbage in the precondition may be thrown away. -/
theorem gc_pre {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : TriE w p P s Q E) : TriE w p (fun ρ => P ρ * Assn.gc) s Q E :=
  triE_iff_otriE_none.mpr (triE_iff_otriE_none.mp ht).gc_pre

/-- **Consequence** with affine entailment on both sides and a larger bound. -/
theorem conseq {P P' : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {E E' : ENNReal}
    (ht : TriE w p P s Q E) (hP : ∀ ρ, P' ρ ≤ P ρ * Assn.gc)
    (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) (hE : E ≤ E') : TriE w p P' s Q' E' :=
  ((ht.gc_pre.mono_pre hP).mono_post hQ).mono_bound hE

theorem pure_pre {φ : Prop} {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : φ → TriE w p P s Q E) : TriE w p (fun ρ => ⌜φ⌝ * P ρ) s Q E :=
  triE_iff_otriE_none.mpr (OTriE.pure_pre fun hφ => triE_iff_otriE_none.mp (ht hφ))

theorem exists_pre {α : Sort*} {P : α → Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : ∀ x, TriE w p (P x) s Q E) : TriE w p (fun ρ => ⨆ x, P x ρ) s Q E :=
  triE_iff_otriE_none.mpr (OTriE.exists_pre fun x => triE_iff_otriE_none.mp (ht x))

theorem of_regs {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → TriE w p (fun ρ => ⌜ρ = ρ₀⌝ * P ρ) s Q E) :
    TriE w p P s Q E :=
  triE_iff_otriE_none.mpr (OTriE.of_regs fun ρ₀ hρ₀ => triE_iff_otriE_none.mp (ht ρ₀ hρ₀))

theorem of_wordFact {P : Regs → Assn} {Q : Outcome → Regs → Assn} {φ : Prop} {E : ENNReal}
    (hφ : ∀ ρ, WordFact w (P ρ) φ) (ht : φ → TriE w p P s Q E) : TriE w p P s Q E :=
  triE_iff_otriE_none.mpr
    (OTriE.of_wordFact (fun ρ _ => hφ ρ) fun h => triE_iff_otriE_none.mp (ht h))

/-- **Markov's inequality for `TriE`**: converts an expected-cost bound `E` into a `TriP` at
fixed budget `T` with failure probability at most `E / (T + 1)`. -/
theorem markov {P : Regs → Assn} {Q : Outcome → Regs → Assn} {E : ENNReal}
    (ht : TriE w p P s Q E) (hP : ∀ ρ, Assn.ZeroCredit (P ρ)) (T : ℕ) :
    TriP w p (fun ρ => $ (T : ℤ) * P ρ) s Q (E / ((T + 1 : ℕ) : ENNReal)) :=
  triP_iff_otriP_none.mpr ((triE_iff_otriE_none.mp ht).markov (fun ρ _ => hP ρ) T)

/-- General fresh-bits additive composition helper for `TriE`. -/
theorem lintegral_bind_add {s : Stmt} {R : Outcome → Regs → Assn} {st : State} {hf : Heap}
    {E₁ E₂ : ENNReal} (hw : WordsOk w st)
    (hs : (∫⁻ ω, costOf w p s R st hf ω ∂coins) ≤ E₁)
    (F : (ℕ → Bool) → ENNReal) (a : ℕ)
    (hnext : State → (ℕ → Bool) → ENNReal)
    (hnext_meas : ∀ st₁, Measurable (hnext st₁))
    (hnext_dep : ∀ st₁, DependsOn (hnext st₁) {i | st₁.pos ≤ i})
    (hnext_le : ∀ st₁ h₁, (R .normal st₁.regs * Assn.gc) h₁ 0 → h₁.Disjoint hf →
      (h₁.union hf).In st₁.mem → h₁.AddrOk w → WordsOk w st₁ →
      (∫⁻ ω, hnext st₁ ω ∂coins) ≤ E₂)
    (hret : ∀ ω v st₁ k₁ h₁, Runs w p ω s st (.returned v) st₁ k₁ →
      (R (.returned v) st₁.regs * Assn.gc) h₁ 0 → h₁.Disjoint hf → (h₁.union hf).In st₁.mem →
      h₁.AddrOk w → F ω ≤ (k₁ : ENNReal) + (a : ENNReal))
    (hnorm : ∀ ω st₁ k₁ h₁, Runs w p ω s st .normal st₁ k₁ →
      (R .normal st₁.regs * Assn.gc) h₁ 0 → h₁.Disjoint hf → (h₁.union hf).In st₁.mem →
      h₁.AddrOk w → F ω ≤ (k₁ : ENNReal) + (a : ENNReal) + hnext st₁ ω) :
    (∫⁻ ω, F ω ∂coins) ≤ E₁ + (a : ENNReal) + E₂ :=
  OTriE.lintegral_bind_add (O := Oracle.none) (R := fun o ρ _ => R o ρ) (ds := ()) hw
    (by simpa only [costOfO_none] using hs) F a (fun st₁ _ => hnext st₁)
    (fun st₁ _ => hnext_meas st₁) (fun st₁ _ => hnext_dep st₁)
    (fun st₁ _ h₁ hq hd₁ hin₁ hok₁ hw₁ => hnext_le st₁ h₁ hq hd₁ hin₁ hok₁.addrOk hw₁)
    (fun ω v st₁ _ k₁ h₁ hr hq hd₁ hin₁ hok₁ =>
      hret ω v st₁ k₁ h₁ (runsO_none_iff.mp hr) hq hd₁ hin₁ hok₁.addrOk)
    (fun ω st₁ _ k₁ h₁ hr hq hd₁ hin₁ hok₁ =>
      hnorm ω st₁ k₁ h₁ (runsO_none_iff.mp hr) hq hd₁ hin₁ hok₁.addrOk)

/-- **Sequence rule for `TriE`**: expected costs add, plus `1` for the sequence step. -/
theorem seq {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn} {E₁ E₂ : ENNReal}
    (hs : TriE w p P s R E₁) (ht : TriE w p (R .normal) t Q E₂)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc) :
    TriE w p P (.seq s t) Q (E₁ + 1 + E₂) :=
  triE_iff_otriE_none.mpr
    (OTriE.seq (triE_iff_otriE_none.mp hs) (triE_iff_otriE_none.mp ht) (fun v ρ _ => hret v ρ))

/-- Sequence rule when the first statement terminates normally. -/
theorem seq_normal {t : Stmt} {P R : Regs → Assn} {Q : Outcome → Regs → Assn} {E₁ E₂ : ENNReal}
    (hs : TriE w p P s (fun o ρ => ⌜o = .normal⌝ * R ρ) E₁) (ht : TriE w p R t Q E₂) :
    TriE w p P (.seq s t) Q (E₁ + 1 + E₂) :=
  triE_iff_otriE_none.mpr
    (OTriE.seq_normal (R := fun ρ _ => R ρ) (triE_iff_otriE_none.mp hs) (triE_iff_otriE_none.mp ht))

/-- **Conditional rule for `TriE`**: only the active branch executes, paying `e.size + 1`. -/
theorem cond {ρ : Regs} {H : Assn} {e : Expr} {v : ℕ} {t : Stmt}
    {Q : Outcome → Regs → Assn} {E : ENNReal} (he : EvalsTo w ρ H e v)
    (hs : v ≠ 0 → TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * H) s Q E)
    (ht : v = 0 → TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * H) t Q E) :
    TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * H) (.cond e s t) Q ((e.size + 1 : ℕ) + E) := by
  refine triE_iff_otriE_none.mpr ?_
  have h := OTriE.cond (O := Oracle.none) (ρ := ρ) (ds₀ := ()) (H := H)
    (fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact he st h c hρ hH hin)
    (fun hv => (triE_iff_otriE_none.mp (hs hv)).mono_pre fun ρ' ⟨⟩ h' c' H' => by
      obtain ⟨⟨hρ, _⟩, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨hρ, hH⟩)
    (fun hv => (triE_iff_otriE_none.mp (ht hv)).mono_pre fun ρ' ⟨⟩ h' c' H' => by
      obtain ⟨⟨hρ, _⟩, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨hρ, hH⟩)
  exact h.mono_pre fun ρ' ⟨⟩ h' c' H' => by
    obtain ⟨hρ, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hH⟩

/-- **Call rule for `TriE`**: calling a `MeetsE` procedure adds `argsSize args + 1`. -/
theorem call {α : Type u} {f r : ℕ} {args : List Expr} {S : Spec α}
    {E : α → List ℕ → ENNReal} (hf : MeetsE w p f S E) {x : α} {vs : List ℕ} {ρ : Regs}
    {F : Assn} (hF : Assn.ZeroCredit F) (hargs : EvalsArgs w ρ (S.pre x vs * F) args vs) :
    TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * (S.pre x vs * F)) (.call r f args)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (S.post x vs v * F))
      ((argsSize args + 1 : ℕ) + E x vs) := by
  refine triE_iff_otriE_none.mpr ?_
  have h := OTriE.call (r := r) (ds₀ := ()) (meetsE_iff_omeetsE_none.mp hf) hF
    (fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, evalArgsOut_false]; exact hargs st h c hρ hH hin)
  exact (h.mono_pre fun ρ' ⟨⟩ h' c' H => by
    obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp H
    exact Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩).mono_post fun o ρ' ⟨⟩ h' c' H => by
      obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨hcond, hSF⟩ := Assn.pure_mul_apply.mp hv
      obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hpost, hF2⟩ := hSF
      exact Assn.le_mul_gc _ _ _ ((Assn.iSup_apply _ _ _).mpr
        ⟨v, Assn.pure_mul_apply.mpr ⟨hcond, Assn.mul_intro hd12 (Assn.pure_mul_apply.mp hpost).2 hF2⟩⟩)

/-- **Averaging over a random word (`rand r; t`)** for `TriE`. -/
theorem rand_seq {ρ : Regs} {H : Assn} {r : ℕ} {t : Stmt} {Q : Outcome → Regs → Assn}
    {E : ℕ → ENNReal}
    (ht : ∀ u < 2 ^ w, TriE w p (fun ρ' => ⌜ρ' = Function.update ρ r u⌝ * H) t Q (E u)) :
    TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * H) (.seq (.rand r) t) Q
      (2 + (2 ^ w : ENNReal)⁻¹ * ∑ u ∈ Finset.range (2 ^ w), E u) := by
  refine triE_iff_otriE_none.mpr ?_
  have h := OTriE.rand_seq (O := Oracle.none) (ρ := ρ) (ds₀ := ()) (H := H) (r := r)
    fun u hu => (triE_iff_otriE_none.mp (ht u hu)).mono_pre fun ρ' ⟨⟩ h' c' H' => by
      obtain ⟨⟨hρ, _⟩, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨hρ, hH⟩
  exact h.mono_pre fun ρ' ⟨⟩ h' c' H' => by
    obtain ⟨hρ, hH⟩ := Assn.pure_mul_apply.mp H'; exact Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hH⟩

/-- **Well-founded loop rule for `TriE`**: an invariant `I : γ → Regs → Assn` with decreasing
measure `μ : γ → ℕ` and potential `Φ : γ → ENNReal`. On exit, `e.size + 1 ≤ Φ g`; on a body
turn from `g`, the body costs at most `E_step g` in expectation and transitions to some `g'`
with `μ g' < μ g` and `E_step g + (e.size + 1) + Φ g' ≤ Φ g`. -/
theorem loop_wf {γ : Type*} {e : Expr} {body : Stmt} (I : γ → Regs → Assn)
    (μ : γ → ℕ) (Φ : γ → ENNReal) {Q : Outcome → Regs → Assn}
    (hI : ∀ g ρ, ∃ v, EvalsTo w ρ (I g ρ) e v ∧
      (v = 0 → I g ρ ≤ Q .normal ρ * Assn.gc ∧ ((e.size + 1 : ℕ) : ENNReal) ≤ Φ g) ∧
      (v ≠ 0 → ∃ E_step B_next : ENNReal,
        E_step + ((e.size + 1 : ℕ) : ENNReal) + B_next ≤ Φ g ∧
        TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * I g ρ') body
          (outcomePost (fun ρ' => ⨆ g', ⌜μ g' < μ g ∧ Φ g' ≤ B_next⌝ * I g' ρ')
            fun u => Q (.returned u)) E_step))
    (g : γ) : TriE w p (I g) (.loop e body) Q (Φ g) := by
  refine triE_iff_otriE_none.mpr ?_
  refine OTriE.loop_wf (O := Oracle.none) (fun g ρ _ => I g ρ) μ Φ (Q := fun o ρ _ => Q o ρ)
    (fun g ρ ⟨⟩ => ?_) g
  obtain ⟨v, hev, hz, hnz⟩ := hI g ρ
  refine ⟨v, fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hH hin,
    hz, fun hv => ?_⟩
  obtain ⟨E_step, B_next, hΦ, hb⟩ := hnz hv
  refine ⟨E_step, B_next, hΦ, ((triE_iff_otriE_none.mp hb).mono_pre fun ρ' _ h' c' H => ?_).mono_post
    fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _⟩
  obtain ⟨⟨hρ, _⟩, hI'⟩ := Assn.pure_mul_apply.mp H
  exact Assn.pure_mul_apply.mpr ⟨hρ, hI'⟩

/-- **Bounded loop rule for `TriE`**: a loop running at most `n` turns where each turn costs at most
`E_step` in expectation costs at most `(e.size + 1) + n * (E_step + (e.size + 1))`. -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    {E_step : ENNReal}
    (hI : ∀ n ρ, ∃ v, EvalsTo w ρ (I n ρ) e v ∧
      (v = 0 → I n ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → n ≠ 0 ∧ TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * I n ρ') body
        (outcomePost (fun ρ' => ⨆ m, ⌜m < n⌝ * I m ρ') fun u => Q (.returned u)) E_step))
    (n : ℕ) :
    TriE w p (I n) (.loop e body) Q
      (((e.size + 1 : ℕ) : ENNReal) + (n : ENNReal) * (E_step + ((e.size + 1 : ℕ) : ENNReal))) := by
  refine triE_iff_otriE_none.mpr ?_
  refine OTriE.loop_nat (O := Oracle.none) (fun m ρ _ => I m ρ) (Q := fun o ρ _ => Q o ρ)
    (fun m ρ ⟨⟩ => ?_) n
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hH hin,
    hz, fun hv => ?_⟩
  obtain ⟨hm0, hb⟩ := hnz hv
  refine ⟨hm0, ((triE_iff_otriE_none.mp hb).mono_pre fun ρ' _ h' c' H => ?_).mono_post
    fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _⟩
  obtain ⟨⟨hρ, _⟩, hI'⟩ := Assn.pure_mul_apply.mp H
  exact Assn.pure_mul_apply.mpr ⟨hρ, hI'⟩

/-- Lift a non-oracle `TriE` into any oracle `O` with `O.isPriv = fun _ => false` when `s` calls
no oracle procedure of `O`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    {E : ENNReal}
    (hpriv : O.isPriv = fun _ => false) (hall : s.AllCalls p fun g => O.call g = none)
    (ht : TriE w p P s Q E) :
    OTriE O w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) E :=
  (triE_iff_otriE_none.mp ht).transfer hpriv.symm (fun g hg m hm => ⟨rfl, hall g hg m hm⟩) ()

end TriE

/-! ### `MeetsE` rules -/

namespace MeetsE

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ}

/-- Lift a deterministic `Meets w p f (S.withCost T)` (with `ZeroCredit` post) into `MeetsE`. -/
theorem of_meets_withCost {S : Spec α} {T : α → List ℕ → ℕ}
    (hS : Meets w p f (S.withCost T))
    (hQ : ∀ x args v, Assn.ZeroCredit (S.post x args v)) :
    MeetsE w p f S (fun x args => (T x args : ENNReal)) := by
  refine meetsE_iff_omeetsE_none.mpr ?_
  have hO : OMeets Oracle.none w p f ((S.toOSpec Unit).withCost T) := by
    have := meets_iff_omeets_none.mp hS
    simpa [Spec.withCost, OSpec.withCost, Spec.toOSpec] using this
  exact OMeetsE.of_omeets_withCost hO fun x args ⟨⟩ v ⟨⟩ h' c' H =>
    hQ x args v h' c' (Assn.pure_mul_apply.mp H).2

/-- Lift a deterministic `MeetsO w p f S g` (with `ZeroCredit` post) into `∃ K, MeetsE ... (K * g)`. -/
theorem of_meetsO {S : Spec α} {g : α → List ℕ → ℕ}
    (hS : MeetsO w p f S g) (hQ : ∀ x args v, Assn.ZeroCredit (S.post x args v)) :
    ∃ K : ℕ, MeetsE w p f S (fun x args => ((K * g x args : ℕ) : ENNReal)) := by
  obtain ⟨K, hK⟩ := hS
  exact ⟨K, of_meets_withCost hK hQ⟩

theorem mono_bound {S : Spec α} {E E' : α → List ℕ → ENNReal} (hS : MeetsE w p f S E)
    (hE : ∀ x args, E x args ≤ E' x args) : MeetsE w p f S E' :=
  meetsE_iff_omeetsE_none.mpr ((meetsE_iff_omeetsE_none.mp hS).mono_bound fun x args _ => hE x args)

theorem conseq {S S' : Spec α} {E E' : α → List ℕ → ENNReal} (hS : MeetsE w p f S E)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc)
    (hE : ∀ x args, E x args ≤ E' x args) : MeetsE w p f S' E' := by
  refine meetsE_iff_omeetsE_none.mpr ?_
  refine (meetsE_iff_omeetsE_none.mp hS).conseq (fun x args _ => hpre x args)
    (fun x args ⟨⟩ v ⟨⟩ h' c' H => ?_) (fun x args _ => hE x args)
  obtain ⟨hds, hP⟩ := Assn.pure_mul_apply.mp H
  have h1 := hpost x args v h' c' hP
  obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hS', hc2⟩ := h1
  exact ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, Assn.pure_mul_apply.mpr ⟨hds, hS'⟩, hc2⟩

/-- Lift a non-oracle `MeetsE` into any oracle `O` with `O.isPriv = fun _ => false` when `f`
reaches no oracle procedure of `O`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {S : Spec α} {E : α → List ℕ → ENNReal}
    (hpriv : O.isPriv = fun _ => false) (hreach : ∀ g, p.Reaches f g → O.call g = none)
    (hS : MeetsE w p f S E) :
    OMeetsE O w p f (S.toOSpec σ) (fun x args _ => E x args) :=
  (meetsE_iff_omeetsE_none.mp hS).transfer hpriv.symm (fun g hg => ⟨rfl, hreach g hg⟩) ()

end MeetsE

/-- **Recursive procedures for `MeetsE`**: prove the body on calls of measure `n` assuming `MeetsE`
holds on all calls of measure `< n`. -/
theorem meetsE_of_rec {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {E : α → List ℕ → ENNReal} (μ : α → List ℕ → ℕ) {body : Stmt}
    (hproc : p.procs[f]? = some body)
    (hrec : ∀ n, MeetsE w p f (S.below μ n) E →
      ∀ x args, μ x args = n →
        TriE w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
          (fun o _ => S.post x args o.value) (E x args)) :
    MeetsE w p f S E := by
  refine meetsE_iff_omeetsE_none.mpr ?_
  refine omeetsE_of_rec (O := Oracle.none) (S := S.toOSpec Unit) μ rfl hproc
    fun n hbelow x args ⟨⟩ hμ => ?_
  have hbelow' : MeetsE w p f (S.below μ n) E :=
    meetsE_iff_omeetsE_none.mpr (by simpa [Spec.toOSpec, Spec.below, OSpec.below] using hbelow)
  exact ((triE_iff_otriE_none.mp (hrec n hbelow' x args hμ)).mono_pre fun ρ ⟨⟩ h' c' H => by
    obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
    exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩).mono_post fun o _ ⟨⟩ h' c' H =>
      Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mpr ⟨rfl, H⟩)

end Vizing
