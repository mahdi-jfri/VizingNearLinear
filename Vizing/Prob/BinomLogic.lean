module

public import Vizing.Prob.BinomWitness
public import Vizing.Prob.OBinomLogic
public import Vizing.Prob.Tail
import Vizing.Prob.BinomBind

/-!
# Compositional binomial-domination logic (`TriBinom`, `MeetsBinom`)

Non-oracle specialization of `Vizing/Prob/OBinomLogic.lean` at `Oracle.none`. Every statement and
procedure rule of `TriBinom` and `MeetsBinom` keeps its exact signature and is derived in a few
lines from the oracle-parametric rule in `OTriBinom` / `OMeetsBinom`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

/-! ### `TriBinom` and `MeetsBinom` separation-logic judgments -/

/-- **Compositional binomial-domination triple**: from every valid start state `(st, h, hf, c)`
with `c ≤ 0` and `P st.regs h c`, statement `s` admits a `BinomWitness` with per-attempt
randomized cost `C`, conditional success probability `pEff`, remaining success budget `m₀`, and
deterministic step budget `d₀`. -/
def TriBinom (w : ℕ) (p : Program) (C : ℕ) (pEff : unitInterval) (m₀ d₀ : ℕ)
    (P : Regs → Assn) (s : Stmt) (Q : ℕ → ℕ → Outcome → Regs → Assn) : Prop :=
  ∀ st h hf c, c ≤ 0 → P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w →
    WordsOk w st → Nonempty (BinomWitness w p s Q st hf C pEff m₀ d₀)

/-- **Procedure-level binomial-domination specification**: procedure `f` meets `(pre, post)` with
per-attempt cost `C`, conditional success probability `pEff`, and budgets `(m₀, d₀)`. -/
def MeetsBinom {ι : Type u} (w : ℕ) (p : Program) (f : ℕ) (C : ℕ) (pEff : unitInterval)
    (pre : ι → List ℕ → Assn) (post : ι → List ℕ → ℕ → ℕ → ℕ → Assn)
    (m₀ d₀ : ι → List ℕ → ℕ) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    TriBinom w p C pEff (m₀ x args) (d₀ x args)
      (fun ρ => ⌜ρ = argRegs args⌝ * pre x args) body
      (fun m' d' o _ => post x args m' d' o.value)

/-! ### Equivalence with `OTriBinom` / `OMeetsBinom` at `Oracle.none` -/

theorem triBinom_iff_otriBinom_none {w : ℕ} {p : Program} {C : ℕ} {pEff : unitInterval}
    {m₀ d₀ : ℕ} {P : Regs → Assn} {s : Stmt} {Q : ℕ → ℕ → Outcome → Regs → Assn} :
    TriBinom w p C pEff m₀ d₀ P s Q ↔
      OTriBinom Oracle.none w p C pEff m₀ d₀ (fun ρ _ => P ρ) s (fun m d o ρ _ => Q m d o ρ) := by
  constructor
  · intro ht st ⟨⟩ h hf c hc hP hd hin hok hw
    let ⟨W⟩ := ht st h hf c hc hP hd hin hok.addrOk hw
    exact ⟨W.toO⟩
  · intro ht st h hf c hc hP hd hin hok hw
    let ⟨W⟩ := ht st () h hf c hc hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw
    exact ⟨W.ofNone⟩

theorem meetsBinom_iff_omeetsBinom_none {ι : Type u} {w : ℕ} {p : Program} {f : ℕ}
    {C : ℕ} {pEff : unitInterval} {pre : ι → List ℕ → Assn}
    {post : ι → List ℕ → ℕ → ℕ → ℕ → Assn} {m₀ d₀ : ι → List ℕ → ℕ} :
    MeetsBinom w p f C pEff pre post m₀ d₀ ↔
      OMeetsBinom Oracle.none w p f C pEff
        (fun x args _ => pre x args) (fun x args _ m' d' v _ => post x args m' d' v)
        (fun x args _ => m₀ x args) (fun x args _ => d₀ x args) := by
  unfold MeetsBinom OMeetsBinom
  simp only [Oracle.none_call]
  constructor
  · rintro ⟨body, hproc, hbody⟩
    refine ⟨body, hproc, fun x args ⟨⟩ => ?_⟩
    have h := triBinom_iff_otriBinom_none.mp (hbody x args)
    exact h.mono_pre fun ρ ⟨⟩ h' c' H => by
      obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩
  · rintro ⟨body, hproc, hbody⟩
    refine ⟨body, hproc, fun x args => triBinom_iff_otriBinom_none.mpr ?_⟩
    exact (hbody x args ()).mono_pre fun ρ ⟨⟩ h' c' H => by
      obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨by simp [hρ], hpre⟩

private theorem evalsTo_to_evalsToO_false {w : ℕ} {ρ : Regs} {H : Assn} {e : Expr} {v : ℕ}
    (he : EvalsTo w ρ H e v) : EvalsToO (fun _ => false) w ρ H e v :=
  fun st h c hρ hH _ hin => by rw [Expr.evalOut_false]; exact he st h c hρ hH hin

private theorem evalsArgs_to_evalsArgsO_false {w : ℕ} {ρ : Regs} {H : Assn}
    {es : List Expr} {vs : List ℕ} (he : EvalsArgs w ρ H es vs) :
    EvalsArgsO (fun _ => false) w ρ H es vs :=
  fun st h c hρ hH _ hin => by rw [evalArgsOut_false]; exact he st h c hρ hH hin

/-! ### Structural, control, and tail-extraction rules for `TriBinom` -/

namespace TriBinom

variable {w : ℕ} {p : Program} {C : ℕ} {pEff : unitInterval} {s : Stmt}

/-- **Tail extraction from `TriBinom`** via `Vizing.binomial_domination_of_setIntegral` and
`Vizing.binomial_lower_tail_le`. -/
theorem to_triTail {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hp : 0 < (pEff : ℝ)) (ht : TriBinom w p C pEff m₀ d₀ P s Q) :
    TriTail w p P s (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ)
      ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ)) (m₀ : ℝ) :=
  triTail_iff_otriTail_none.mpr (triBinom_iff_otriBinom_none.mp ht |>.to_otriTail hp)

/-- **General-`pEff` Lemma 10.1 tail extraction from `TriBinom`**: works for any per-attempt
success probability `pEff > 0` (including rejection-sampling probabilities `< 1 / 4`). -/
theorem to_triTail_lemma_10_1_of_p {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hp : 0 < (pEff : ℝ)) {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) :
    TriTail w p P s (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ)
      ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ)) (lam / 100) :=
  triTail_iff_otriTail_none.mpr
    (triBinom_iff_otriBinom_none.mp ht |>.to_otriTail_lemma_10_1_of_p hp hlam)

/-- **Lemma 10.1 tail extraction from `TriBinom` at `pEff = 1 / 4`**, derived directly from
`TriBinom.to_triTail_lemma_10_1_of_p`. -/
theorem to_triTail_lemma_10_1 {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hm : 0 < m₀) {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (ht : TriBinom w p C ⟨1 / 4, by norm_num, by norm_num⟩ m₀ d₀ P s Q) :
    TriTail w p P s (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ)
      ((d₀ : ℝ) + (8 * (m₀ : ℝ)) * (C : ℝ)) (lam / 100) :=
  triTail_iff_otriTail_none.mpr
    (triBinom_iff_otriBinom_none.mp ht |>.to_otriTail_lemma_10_1 hm hlam)

/-- Lift any deterministic `Tri` of cost `≤ K` into `TriBinom`, paying `K` out of the
deterministic budget `d₀` and consuming zero randomized attempts. -/
theorem of_tri {m₀ d₀ K : ℕ} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    (hK : K ≤ d₀) (ht : Tri w p (fun ρ => $ (K : ℤ) * P ρ) s Q)
    (hQ : ∀ o ρ, Assn.ZeroCredit (Q o ρ)) :
    TriBinom w p C pEff m₀ d₀ P s (fun m' d' o ρ => ⌜m' = m₀ ∧ d' = d₀ - K⌝ * Q o ρ) :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.of_otri hK (tri_iff_otri_none.mp ht) fun o ρ _ => hQ o ρ)

theorem mono_pre {m₀ d₀ : ℕ} {P P' : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (hP : ∀ ρ, P' ρ ≤ P ρ) :
    TriBinom w p C pEff m₀ d₀ P' s Q :=
  triBinom_iff_otriBinom_none.mpr
    ((triBinom_iff_otriBinom_none.mp ht).mono_pre fun ρ _ => hP ρ)

theorem mono_post {m₀ d₀ : ℕ} {P : Regs → Assn} {Q Q' : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q)
    (hQ : ∀ m' d' o ρ, Q m' d' o ρ ≤ Q' m' d' o ρ * Assn.gc) :
    TriBinom w p C pEff m₀ d₀ P s Q' :=
  triBinom_iff_otriBinom_none.mpr
    ((triBinom_iff_otriBinom_none.mp ht).mono_post fun m' d' o ρ _ => hQ m' d' o ρ)

theorem mono_C {C' m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (hC : C ≤ C') :
    TriBinom w p C' pEff m₀ d₀ P s Q :=
  triBinom_iff_otriBinom_none.mpr ((triBinom_iff_otriBinom_none.mp ht).mono_C hC)

theorem mono_p {pEff' : unitInterval} {m₀ d₀ : ℕ} {P : Regs → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (hp : (pEff' : ℝ) ≤ (pEff : ℝ)) :
    TriBinom w p C pEff' m₀ d₀ P s Q :=
  triBinom_iff_otriBinom_none.mpr ((triBinom_iff_otriBinom_none.mp ht).mono_p hp)

theorem mono_m {m₀ m₀' d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (hm : m₀ ≤ m₀') :
    TriBinom w p C pEff m₀' d₀ P s Q :=
  triBinom_iff_otriBinom_none.mpr ((triBinom_iff_otriBinom_none.mp ht).mono_m hm)

theorem mono_d {m₀ d₀ d₀' : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (hd : d₀ ≤ d₀') :
    TriBinom w p C pEff m₀ d₀' P s Q :=
  triBinom_iff_otriBinom_none.mpr ((triBinom_iff_otriBinom_none.mp ht).mono_d hd)

/-- Shift both initial and final deterministic budgets by `Δd : ℕ`. -/
theorem add_d {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (Δd : ℕ) :
    TriBinom w p C pEff m₀ (d₀ + Δd) P s
      (fun m' d' o ρ => ⌜Δd ≤ d'⌝ * Q m' (d' - Δd) o ρ) :=
  triBinom_iff_otriBinom_none.mpr ((triBinom_iff_otriBinom_none.mp ht).add_d Δd)

/-- Frame rule for a credit-free frame assertion `R`. -/
theorem frame {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn} {R : Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) (hR : Assn.ZeroCredit R) :
    TriBinom w p C pEff m₀ d₀ (fun ρ => P ρ * R) s (fun m' d' o ρ => Q m' d' o ρ * R) :=
  triBinom_iff_otriBinom_none.mpr ((triBinom_iff_otriBinom_none.mp ht).frame hR)

theorem gc_pre {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) :
    TriBinom w p C pEff m₀ d₀ (fun ρ => P ρ * Assn.gc) s Q :=
  triBinom_iff_otriBinom_none.mpr (triBinom_iff_otriBinom_none.mp ht).gc_pre

theorem conseq {m₀ d₀ : ℕ} {P P' : Regs → Assn} {Q Q' : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : TriBinom w p C pEff m₀ d₀ P s Q)
    (hP : ∀ ρ, P' ρ ≤ P ρ * Assn.gc)
    (hQ : ∀ m' d' o ρ, Q m' d' o ρ ≤ Q' m' d' o ρ * Assn.gc) :
    TriBinom w p C pEff m₀ d₀ P' s Q' :=
  triBinom_iff_otriBinom_none.mpr
    ((triBinom_iff_otriBinom_none.mp ht).conseq (fun ρ _ => hP ρ) (fun m' d' o ρ _ => hQ m' d' o ρ))

theorem pure_pre {m₀ d₀ : ℕ} {φ : Prop} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : φ → TriBinom w p C pEff m₀ d₀ P s Q) :
    TriBinom w p C pEff m₀ d₀ (fun ρ => ⌜φ⌝ * P ρ) s Q :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.pure_pre fun hφ => triBinom_iff_otriBinom_none.mp (ht hφ))

theorem exists_pre {ι : Sort*} {m₀ d₀ : ℕ} {P : ι → Regs → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : ∀ x, TriBinom w p C pEff m₀ d₀ (P x) s Q) :
    TriBinom w p C pEff m₀ d₀ (fun ρ => ⨆ x, P x ρ) s Q :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.exists_pre fun x => triBinom_iff_otriBinom_none.mp (ht x))

theorem of_regs {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (ht : ∀ ρ, TriBinom w p C pEff m₀ d₀ (fun ρ' => ⌜ρ' = ρ⌝ * P ρ) s Q) :
    TriBinom w p C pEff m₀ d₀ P s Q :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.of_regs fun ρ => triBinom_iff_otriBinom_none.mp (ht ρ))

theorem of_wordFact {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn} {φ : Prop}
    (hφ : ∀ ρ, WordFact w (P ρ) φ) (ht : φ → TriBinom w p C pEff m₀ d₀ P s Q) :
    TriBinom w p C pEff m₀ d₀ P s Q :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.of_wordFact (fun ρ _ => hφ ρ) fun h => triBinom_iff_otriBinom_none.mp (ht h))

/-- **Conditional rule** (`if e { s₁ } else { s₂ }`): pays `e.size + 1` out of the deterministic
budget `d₀`. -/
theorem cond {e : Expr} {s₁ s₂ : Stmt} {m₀ d₀ v : ℕ} {P : Regs → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hev : ∀ ρ, EvalsTo w ρ (P ρ) e v)
    (h1 : v ≠ 0 → TriBinom w p C pEff m₀ d₀ P s₁ Q)
    (h2 : v = 0 → TriBinom w p C pEff m₀ d₀ P s₂ Q) :
    TriBinom w p C pEff m₀ (d₀ + (e.size + 1)) P (.cond e s₁ s₂) Q :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.cond (fun ρ _ => evalsTo_to_evalsToO_false (hev ρ))
      (fun h => triBinom_iff_otriBinom_none.mp (h1 h))
      (fun h => triBinom_iff_otriBinom_none.mp (h2 h)))

/-- **Sequential composition rule** (`s₁ ;; s₂`): composes two `TriBinom` statements sharing the
same per-attempt cost `C`, conditional success probability `pEff`, and running `(m, d)` budgets,
paying `1` step from the deterministic budget. -/
theorem seq {t : Stmt} {m₀ d₀ : ℕ} {P : Regs → Assn} {R Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hs : TriBinom w p C pEff m₀ d₀ P s R)
    (ht : ∀ m₁ d₁, TriBinom w p C pEff m₁ d₁ (R m₁ d₁ .normal) t Q)
    (hret : ∀ m₁ d₁ v ρ, R m₁ d₁ (.returned v) ρ ≤ Q m₁ d₁ (.returned v) ρ * Assn.gc) :
    TriBinom w p C pEff m₀ (d₀ + 1) P (.seq s t) Q :=
  triBinom_iff_otriBinom_none.mpr
    (OTriBinom.seq (triBinom_iff_otriBinom_none.mp hs)
      (fun m₁ d₁ => triBinom_iff_otriBinom_none.mp (ht m₁ d₁))
      (fun m₁ d₁ v ρ _ => hret m₁ d₁ v ρ))

/-- **Procedure call rule** for `TriBinom`: calls a `MeetsBinom` procedure (e.g., `Prime-U-Fans`),
paying `argsSize es + 1` out of the deterministic budget. -/
theorem call {ι : Type u} {pre : ι → List ℕ → Assn} {post : ι → List ℕ → ℕ → ℕ → ℕ → Assn}
    {m₀ d₀ : ι → List ℕ → ℕ} {f r : ℕ} {es : List Expr} {x : ι} {vs : List ℕ} {ρ : Regs} {F : Assn}
    (hS : MeetsBinom w p f C pEff pre post m₀ d₀) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgs w ρ (pre x vs * F) es vs) :
    TriBinom w p C pEff (m₀ x vs) (d₀ x vs + argsSize es + 1)
      (fun ρ' => ⌜ρ' = ρ⌝ * (pre x vs * F)) (.call r f es)
      (fun m' d' o ρ' =>
        ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (post x vs m' d' v * F)) := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  have h := OTriBinom.call (r := r) (ds₀ := ()) (meetsBinom_iff_omeetsBinom_none.mp hS) hF
    (evalsArgs_to_evalsArgsO_false hev)
  exact h.mono_pre fun ρ' ⟨⟩ h' c' H => by
    obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp H
    exact Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩

/-- **Outer bounded-round `while` loop rule for `TriBinom`** (directly drives Algorithm 6
`Color-U-Fans`'s outer `Δ / 2`-round loop): records remaining outer rounds `r : ℕ`, remaining
global successes `m : ℕ`, and remaining deterministic budget `d : ℕ` across rounds, charging
`e.size + 1` per round check out of `d` and composing inner randomized loops/calls without
flattening. -/
theorem loop_det {e : Expr} {body : Stmt}
    (I : ℕ → ℕ → ℕ → Regs → Assn) {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hI : ∀ r m d ρ, (∃ h c, c ≤ 0 ∧ I r m d ρ h c) →
      ∃ v, EvalsTo w ρ (I r m d ρ) e v ∧
        (v = 0 → e.size + 1 ≤ d ∧ I r m d ρ ≤ Q m (d - (e.size + 1)) .normal ρ * Assn.gc) ∧
        (v ≠ 0 → r ≠ 0 ∧ e.size + 1 ≤ d ∧
          TriBinom w p C pEff m (d - (e.size + 1)) (fun ρ' => ⌜ρ' = ρ⌝ * I r m d ρ') body
            (fun m' d' o ρ' => outcomePost (fun ρ'' => ⨆ r', ⌜r' < r⌝ * I r' m' d' ρ'')
              (fun u => Q m' d' (.returned u)) o ρ')))
    (r m d : ℕ) :
    TriBinom w p C pEff m d (I r m d) (.loop e body) Q := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  refine OTriBinom.loop_det (O := Oracle.none) (fun r m d ρ _ => I r m d ρ)
    (fun r m d ρ _ hne => ?_) r m d
  obtain ⟨v, hev, hz, hnz⟩ := hI r m d ρ hne
  refine ⟨v, evalsTo_to_evalsToO_false hev, hz, fun hv => ?_⟩
  obtain ⟨hr0, hde, hb⟩ := hnz hv
  refine ⟨hr0, hde, ?_⟩
  have hb' := triBinom_iff_otriBinom_none.mp hb
  refine (hb'.mono_pre fun ρ' _ h' c' H => ?_).mono_post fun m' d' o ρ' _ => ?_
  · obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
    exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩
  · cases o <;> exact Assn.le_mul_gc _

/-- **`forUp` rule for `TriBinom`** (`while r < hi { body; r := r + 1 }`): directly handles the
outer `for round in 0 .. Δ/2` loop of Algorithm 6 (`Color-U-Fans`). Here `d` is the remaining
deterministic budget for `body` across all remaining iterations; the loop-control overhead
`(n - i) * (hi.size + 8) + (hi.size + 3)` is added automatically. -/
theorem forUp {r : ℕ} {hi : Expr} {body : Stmt} (n : ℕ) (hw1 : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (I : ℕ → ℕ → ℕ → Regs → Assn) {Q_ret : ℕ → ℕ → ℕ → Regs → Assn}
    (hI_reg : ∀ i ≤ n, ∀ m d ρ, I i m d ρ ≤ ⌜ρ r = i⌝ * I i m d ρ)
    (hI_hi : ∀ i ≤ n, ∀ m d ρ, EvalsTo w ρ (I i m d ρ) hi n)
    (hI_zero : ∀ i ≤ n, ∀ m d ρ, Assn.ZeroCredit (I i m d ρ))
    (hstep : ∀ i < n, ∀ m d ρ,
      TriBinom w p C pEff m d (fun ρ' => ⌜ρ' = ρ⌝ * I i m d ρ') body
        (fun m' d' o ρ' => outcomePost
          (fun ρ'' => ⌜ρ'' r = i⌝ * I (i + 1) m' d' (Function.update ρ'' r (i + 1)))
          (fun u => Q_ret m' d' u) o ρ'))
    (i m d : ℕ) (hi_le : i ≤ n) :
    TriBinom w p C pEff m (d + (n - i) * (hi.size + 8) + (hi.size + 3)) (I i m d)
      (forUp r hi body)
      (fun m' d' o ρ => outcomePost (fun ρ' => I n m' d' ρ')
        (fun u ρ' => ⨆ d_r, ⌜d_r ≤ d'⌝ * Q_ret m' d_r u ρ') o ρ) := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  have h := OTriBinom.forUp (O := Oracle.none) (w := w) (p := p) (C := C) (pEff := pEff)
    n hw1 hn (fun i m d ρ _ => I i m d ρ) (Q_ret := fun m d u ρ _ => Q_ret m d u ρ)
    (fun i hi m d ρ _ => hI_reg i hi m d ρ)
    (fun i hi m d ρ _ => evalsTo_to_evalsToO_false (hI_hi i hi m d ρ))
    (fun i hi m d ρ _ => hI_zero i hi m d ρ)
    (fun i hi m d ρ _ => by
      have hs := triBinom_iff_otriBinom_none.mp (hstep i hi m d ρ)
      refine (hs.mono_pre fun ρ' _ h' c' H => ?_).mono_post fun m' d' o ρ' _ => ?_
      · obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
        exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩
      · cases o <;> exact Assn.le_mul_gc _)
    i m d hi_le
  exact h.mono_post fun m' d' o ρ _ => by cases o <;> exact Assn.le_mul_gc _

/-- **`forRange` rule for `TriBinom`** (`r := lo; while r < hi { body; r := r + 1 }`): directly
matches `wram_def`'s `for i in 0 .. n { body }` syntax. Adds `lo.size + 2` for initialization on
top of `forUp`'s control overhead. -/
theorem forRange {r : ℕ} {lo hi : Expr} {body : Stmt} (i₀ n m d : ℕ)
    (hw1 : 1 < 2 ^ w) (hi₀ : i₀ ≤ n) (hn : n < 2 ^ w)
    (P : Regs → Assn) (I : ℕ → ℕ → ℕ → Regs → Assn) {Q_ret : ℕ → ℕ → ℕ → Regs → Assn}
    (hlo : ∀ ρ, EvalsTo w ρ (P ρ) lo i₀)
    (hinit : ∀ ρ, P ρ ≤ I i₀ m d (Function.update ρ r i₀))
    (hI_reg : ∀ i ≤ n, ∀ m d ρ, I i m d ρ ≤ ⌜ρ r = i⌝ * I i m d ρ)
    (hI_hi : ∀ i ≤ n, ∀ m d ρ, EvalsTo w ρ (I i m d ρ) hi n)
    (hI_zero : ∀ i ≤ n, ∀ m d ρ, Assn.ZeroCredit (I i m d ρ))
    (hstep : ∀ i < n, ∀ m d ρ,
      TriBinom w p C pEff m d (fun ρ' => ⌜ρ' = ρ⌝ * I i m d ρ') body
        (fun m' d' o ρ' => outcomePost
          (fun ρ'' => ⌜ρ'' r = i⌝ * I (i + 1) m' d' (Function.update ρ'' r (i + 1)))
          (fun u => Q_ret m' d' u) o ρ')) :
    TriBinom w p C pEff m
      (d + (n - i₀) * (hi.size + 8) + (hi.size + 3) + (lo.size + 1) + 1) P
      (forRange r lo hi body)
      (fun m' d' o ρ => outcomePost (fun ρ' => I n m' d' ρ')
        (fun u ρ' => ⨆ d_r, ⌜d_r ≤ d'⌝ * Q_ret m' d_r u ρ') o ρ) := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  have h := OTriBinom.forRange (O := Oracle.none) (w := w) (p := p) (C := C) (pEff := pEff)
    i₀ n m d hw1 hi₀ hn (fun ρ _ => P ρ) (fun i m d ρ _ => I i m d ρ)
    (Q_ret := fun m d u ρ _ => Q_ret m d u ρ)
    (fun ρ _ => evalsTo_to_evalsToO_false (hlo ρ))
    (fun ρ _ => hinit ρ)
    (fun i hi m d ρ _ => hI_reg i hi m d ρ)
    (fun i hi m d ρ _ => evalsTo_to_evalsToO_false (hI_hi i hi m d ρ))
    (fun i hi m d ρ _ => hI_zero i hi m d ρ)
    (fun i hi m d ρ _ => by
      have hs := triBinom_iff_otriBinom_none.mp (hstep i hi m d ρ)
      refine (hs.mono_pre fun ρ' _ h' c' H => ?_).mono_post fun m' d' o ρ' _ => ?_
      · obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
        exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩
      · cases o <;> exact Assn.le_mul_gc _)
  exact h.mono_post fun m' d' o ρ _ => by cases o <;> exact Assn.le_mul_gc _

/-- Lift a non-oracle `TriBinom` into any oracle `O` with `O.isPriv = fun _ => false` when `s`
calls no oracle procedure of `O`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {m₀ d₀ : ℕ} {P : Regs → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hpriv : O.isPriv = fun _ => false) (hall : s.AllCalls p fun g => O.call g = none)
    (ht : TriBinom w p C pEff m₀ d₀ P s Q) :
    OTriBinom O w p C pEff m₀ d₀ (fun ρ _ => P ρ) s (fun m d o ρ _ => Q m d o ρ) :=
  (triBinom_iff_otriBinom_none.mp ht).transfer hpriv.symm (fun g hg k hk => ⟨rfl, hall g hg k hk⟩) ()

end TriBinom

namespace MeetsBinom

variable {ι : Type u} {w : ℕ} {p : Program} {f : ℕ} {C : ℕ} {pEff : unitInterval}

/-- Extract `MeetsTail` directly from `MeetsBinom` via `TriBinom.to_triTail`. -/
theorem to_meetsTail {pre : ι → List ℕ → Assn} {post : ι → List ℕ → ℕ → ℕ → ℕ → Assn}
    {m₀ d₀ : ι → List ℕ → ℕ} (hp : 0 < (pEff : ℝ))
    (hS : MeetsBinom w p f C pEff pre post m₀ d₀) :
    MeetsTail w p f ⟨pre, fun x args v => ⨆ m', ⨆ d', post x args m' d' v⟩
      (fun x args => (d₀ x args : ℝ) + (2 * (m₀ x args : ℝ) / (pEff : ℝ)) * (C : ℝ))
      (fun x args => (m₀ x args : ℝ)) := by
  refine meetsTail_iff_omeetsTail_none.mpr ?_
  simpa [Spec.toOSpec] using (meetsBinom_iff_omeetsBinom_none.mp hS).to_omeetsTail hp

/-- Lift a non-oracle `MeetsBinom` into any oracle `O` with `O.isPriv = fun _ => false` when `f`
reaches no oracle procedure of `O`, preserving `⌜ds' = ds₀⌝` in the postcondition. -/
theorem toOracle {σ : Type} {O : Oracle σ} {pre : ι → List ℕ → Assn}
    {post : ι → List ℕ → ℕ → ℕ → ℕ → Assn} {m₀ d₀ : ι → List ℕ → ℕ}
    (hpriv : O.isPriv = fun _ => false) (hreach : ∀ g, p.Reaches f g → O.call g = none)
    (hS : MeetsBinom w p f C pEff pre post m₀ d₀) :
    OMeetsBinom O w p f C pEff (fun x args _ => pre x args)
      (fun x args ds₀ m' d' v ds' => ⌜ds' = ds₀⌝ * post x args m' d' v)
      (fun x args _ => m₀ x args) (fun x args _ => d₀ x args) :=
  (meetsBinom_iff_omeetsBinom_none.mp hS).transfer hpriv.symm (fun g hg => ⟨rfl, hreach g hg⟩) ()

end MeetsBinom

end Vizing
