module

public import Vizing.Prob.BinomWitness
public import Vizing.Prob.OTail
import Vizing.Prob.BinomBind
import Mathlib.Tactic.Linarith

/-!
# Oracle-parametric compositional binomial-domination logic (`OTriBinom`, `OMeetsBinom`)

Oracle-parametric separation logic over `OBinomWitness` for WordRAM programs calling oracle
procedures (e.g., the randomized dictionary of Sections 7–10) whose running time splits into a
deterministic budget `d₀` plus `C` steps per raw randomized attempt with conditional success
probability at least `pEff`, terminating after `m₀` successes (Lemma 10.1's nested-loop structure).

## Main definitions and results

* `OTriBinom`, `OMeetsBinom`: oracle-parametric statement and procedure specifications.
* `OTriBinom.to_otriTail`, `OTriBinom.to_otriTail_lemma_10_1`, `OMeetsBinom.to_omeetsTail`: tail
  extraction via `OBinomWitness.to_tail` and `OBinomWitness.to_tail_lemma_10_1`.
* Structural & control rules: `of_otri`, `mono_pre`, `mono_post`, `mono_C`, `mono_p`, `mono_m`,
  `mono_d`, `add_d`, `frame`, `gc_pre`, `conseq`, `pure_pre`, `exists_pre`, `of_regs`, `of_oracle`,
  `of_wordFact`, `cond`, `seq`, `call`, `loop_det`, `forUp`, `forRange`, `transfer`, and
  `OMeetsBinom.of_priv`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

/-! ### `OTriBinom` and `OMeetsBinom` separation-logic judgments -/

/-- **Oracle-parametric compositional binomial-domination triple**: from every valid start state
`(st, ds, h, hf, c)` with `c ≤ 0` and `P st.regs ds h c`, statement `s` admits an `OBinomWitness`
under oracle `O` with per-attempt randomized cost `C`, conditional success probability `pEff`,
remaining success budget `m₀`, and deterministic step budget `d₀`. -/
def OTriBinom {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (C : ℕ) (pEff : unitInterval)
    (m₀ d₀ : ℕ) (P : Regs → σ → Assn) (s : Stmt)
    (Q : ℕ → ℕ → Outcome → Regs → σ → Assn) : Prop :=
  ∀ st ds h hf c, c ≤ 0 → P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
    h.AddrOkO O.isPriv w → WordsOk w st → Nonempty (OBinomWitness O w p s Q st ds hf C pEff m₀ d₀)

/-- **Oracle-parametric procedure-level binomial-domination specification**: procedure `f` meets
`(pre, post)` under oracle `O` with per-attempt cost `C`, conditional success probability `pEff`,
and budgets `(m₀, d₀)`. Like `OSpec`, `post` receives the initial oracle state `ds₀ : σ` so
procedures can relate the final oracle state `ds'` to `ds₀` (e.g., `ds' = ds₀` in `of_priv` or
log-extension invariants). Handles both oracle-intercepted calls (`O.call f = some fn`) and
normal procedures (`O.call f = none`). -/
def OMeetsBinom {σ : Type} {ι : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (C : ℕ) (pEff : unitInterval)
    (pre : ι → List ℕ → σ → Assn) (post : ι → List ℕ → σ → ℕ → ℕ → ℕ → σ → Assn)
    (m₀ d₀ : ι → List ℕ → σ → ℕ) : Prop :=
  match O.call f with
  | some fn =>
      ∀ x args ds h c, c ≤ 0 → pre x args ds h c → (∀ a ∈ args, a < 2 ^ w) →
        ∃ v ds', fn ds args = some (v, ds') ∧ v < 2 ^ w ∧
          (post x args ds (m₀ x args ds) (d₀ x args ds) v ds' * Assn.gc) h 0
  | none =>
      ∃ body, p.procs[f]? = some body ∧ ∀ x args ds,
        OTriBinom O w p C pEff (m₀ x args ds) (d₀ x args ds)
          (fun ρ ds' => ⌜ρ = argRegs args ∧ ds' = ds⌝ * pre x args ds) body
          (fun m' d' o _ ds' => post x args ds m' d' o.value ds')

/-! ### Structural, control, transfer, and tail-extraction rules for `OTriBinom` -/

namespace OTriBinom

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {C : ℕ} {pEff : unitInterval} {s : Stmt}

/-- **Tail extraction from `OTriBinom`** via `OBinomWitness.to_tail`. -/
theorem to_otriTail {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hp : 0 < (pEff : ℝ)) (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) :
    OTriTail O w p P s (fun o ρ ds => ⨆ m', ⨆ d', Q m' d' o ρ ds)
      ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ)) (m₀ : ℝ) :=
  fun st ds h hf c hc hP hd hin hok hw _ hδ =>
    let ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
    W.to_tail hp hδ

/-- **General-`pEff` Lemma 10.1 tail extraction from `OTriBinom`**: works for any per-attempt
success probability `pEff > 0` (including rejection-sampling probabilities `< 1 / 4` from
`randBelowMask`). -/
theorem to_otriTail_lemma_10_1_of_p {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hp : 0 < (pEff : ℝ)) {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) :
    OTriTail O w p P s (fun o ρ ds => ⨆ m', ⨆ d', Q m' d' o ρ ds)
      ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ)) (lam / 100) :=
  fun st ds h hf c hc hP hd hin hok hw _ hδ =>
    let ⟨W⟩ := ht st ds h hf c hc hP hd hin hok hw
    W.to_tail_lemma_10_1_of_p hp hlam hδ

/-- **Lemma 10.1 tail extraction from `OTriBinom` at `pEff = 1 / 4`**, derived directly from
`OTriBinom.to_otriTail_lemma_10_1_of_p`. -/
theorem to_otriTail_lemma_10_1 {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (_hm : 0 < m₀) {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (ht : OTriBinom O w p C ⟨1 / 4, by norm_num, by norm_num⟩ m₀ d₀ P s Q) :
    OTriTail O w p P s (fun o ρ ds => ⨆ m', ⨆ d', Q m' d' o ρ ds)
      ((d₀ : ℝ) + (8 * (m₀ : ℝ)) * (C : ℝ)) (lam / 100) := by
  have h := ht.to_otriTail_lemma_10_1_of_p (by norm_num) hlam
  have heq : 2 * (m₀ : ℝ) / ((⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) : ℝ) =
      8 * (m₀ : ℝ) := by
    norm_num; ring
  simpa only [heq] using h

/-- Lift any deterministic `OTri` of cost `≤ K` into `OTriBinom`, paying `K` out of the
deterministic budget `d₀` and consuming zero randomized attempts. -/
theorem of_otri {m₀ d₀ K : ℕ} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    (hK : K ≤ d₀) (ht : OTri O w p (fun ρ ds => $ (K : ℤ) * P ρ ds) s Q)
    (hQ : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds)) :
    OTriBinom O w p C pEff m₀ d₀ P s
      (fun m' d' o ρ ds => ⌜m' = m₀ ∧ d' = d₀ - K⌝ * Q o ρ ds) := by
  classical
  intro st ds h hf c hc hPre hd hin hok hw
  have hpre' : ($ (K : ℤ) * P st.regs ds) h ((K : ℤ) + c) :=
    Assn.credits_mul_apply.mpr (by simpa using hPre)
  have hrun_all : ∀ ω, ∃ o st' ds' cost h', RunsO O w p ω s st ds o st' ds' cost ∧ cost ≤ K ∧
      (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
      h'.AddrOkO O.isPriv w := fun ω => by
    have he : OEndsOk O w p ω s Q st ds hf ((K : ℤ) + c) :=
      ht st ds ω h hf _ hpre' hd hin hok hw
    obtain ⟨cost, hcost, o, st', ds', h', hrun, hq, hd', hin', hok'⟩ :=
      OEndsAt.of_oEndsOk (he.mono_credits (c' := (K : ℤ)) (by omega)) hQ
    exact ⟨o, st', ds', cost, h', hrun, Int.ofNat_le.mp hcost, hq, hd', hin', hok'⟩
  let endP (ω : ℕ → Bool) : ℕ := (hrun_all ω).choose_spec.choose.pos
  have hendP_eq : ∀ ω o st' ds' cost, RunsO O w p ω s st ds o st' ds' cost → endP ω = st'.pos :=
    fun ω o st' ds' cost hr =>
      congrArg State.pos
        ((hrun_all ω).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.det hr).2.1
  refine ⟨{
    pos := fun _ ω => endP ω
    done := fun _ _ => true
    X := fun _ _ => 1
    pos_ge := fun _ ω =>
      (hrun_all ω).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.pos_le
    pos_dep := fun _ ω₁ ω₂ heq => by
      have hr₁ := (hrun_all ω₁).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hr₂ := hr₁.congr_bits_ge fun j hj => (heq j hj).symm
      exact (hendP_eq ω₂ _ _ _ _ hr₂).symm
    pos_prefix := fun _ ω ω' q hq heq => by
      simp only [Option.some.injEq] at hq; subst hq
      have hr₁ := (hrun_all ω).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hr₂ := hr₁.congr_bits fun j _ hj => heq j hj
      exact congrArg some (hendP_eq ω' _ _ _ _ hr₂)
    pos_mono := fun _ _ => le_rfl
    done_mono := fun _ _ h => h
    done_prefix := fun _ _ _ _ => rfl
    done_dep := fun _ _ _ _ => rfl
    done_meas := fun _ => measurable_const
    X_meas := fun _ => measurable_const
    X_dep := fun _ _ _ _ => rfl
    X_bin := fun _ _ => Or.inr rfl
    X_cond := fun _ A _ => by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact mul_le_of_le_one_right measureReal_nonneg pEff.2.2
    end_ok := fun ω N _ => by
      obtain ⟨o, st', ds', cost, h', hr, hle, hpost, hd', hin', hok'⟩ := hrun_all ω
      have hused : usedSteps (fun _ _ => true) N ω = 0 := by simp [usedSteps]
      refine ⟨o, st', ds', cost, h', m₀, d₀ - K, hr, (hendP_eq ω o st' ds' cost hr).symm,
        ?_, hd', hin', hok', ?_, ?_⟩
      · refine Assn.mul_le_mul_of_le
          (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, H⟩) le_rfl _ _ hpost
      · rw [hused]; simp
      · rw [hused]; omega
    not_done_bound := fun _ _ h => by cases h
  }⟩

theorem mono_pre {m₀ d₀ : ℕ} {P P' : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds) :
    OTriBinom O w p C pEff m₀ d₀ P' s Q :=
  fun st ds h hf c hc hpre hd hin hok hw =>
    ht st ds h hf c hc (hP _ _ _ _ hpre) hd hin hok hw

theorem mono_post {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q Q' : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q)
    (hQ : ∀ m' d' o ρ ds, Q m' d' o ρ ds ≤ Q' m' d' o ρ ds * Assn.gc) :
    OTriBinom O w p C pEff m₀ d₀ P s Q' := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd hin hok hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm, hcost⟩ :=
    W.end_ok ω N hdN
  exact ⟨o, st', ds', cost, h', m', d', hr, hpos,
    (by rw [← Assn.mul_gc_mul_gc]; exact Assn.mul_le_mul_of_le (hQ m' d' o st'.regs ds') le_rfl _ _ hpost),
    hd', hin', hok', hm, hcost⟩

theorem mono_C {C' m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (hC : C ≤ C') :
    OTriBinom O w p C' pEff m₀ d₀ P s Q := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd hin hok hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm, hcost⟩ :=
    W.end_ok ω N hdN
  have := Nat.mul_le_mul_left (usedSteps W.done N ω) hC
  exact ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm, by omega⟩

theorem mono_p {pEff' : unitInterval} {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (hp : (pEff' : ℝ) ≤ (pEff : ℝ)) :
    OTriBinom O w p C pEff' m₀ d₀ P s Q := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd hin hok hw
  exact ⟨{ W with
    X_cond := fun i A hA =>
      le_trans (mul_le_mul_of_nonneg_left hp measureReal_nonneg) (W.X_cond i A hA) }⟩

theorem mono_m {m₀ m₀' d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (hm : m₀ ≤ m₀') :
    OTriBinom O w p C pEff m₀' d₀ P s Q := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd hin hok hw
  have hmR : (m₀ : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast hm
  exact ⟨{ W with
    end_ok := fun ω N hdN => by
      obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
        W.end_ok ω N hdN
      exact ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', le_trans hm' hmR, hcost⟩
    not_done_bound := fun ω N hdN => lt_of_lt_of_le (W.not_done_bound ω N hdN) hmR }⟩

theorem mono_d {m₀ d₀ d₀' : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (hd : d₀ ≤ d₀') :
    OTriBinom O w p C pEff m₀ d₀' P s Q := by
  intro st ds h hf c hc hpre hd' hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd' hin hok hw
  exact ⟨{ W with
    end_ok := fun ω N hdN => by
      obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd₁, hin₁, hok₁, hm', hcost⟩ :=
        W.end_ok ω N hdN
      exact ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd₁, hin₁, hok₁, hm', by omega⟩ }⟩

/-- Shift both initial and final deterministic budgets by `Δd : ℕ`. -/
theorem add_d {m₀ d₀ : ℕ} {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (Δd : ℕ) :
    OTriBinom O w p C pEff m₀ (d₀ + Δd) P s
      (fun m' d' o ρ ds => ⌜Δd ≤ d'⌝ * Q m' (d' - Δd) o ρ ds) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd hin hok hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
    W.end_ok ω N hdN
  refine ⟨o, st', ds', cost, h', m', d' + Δd, hr, hpos, ?_, hd', hin', hok', hm', by omega⟩
  refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => ?_) le_rfl _ _ hpost
  exact Assn.pure_mul_apply.mpr ⟨Nat.le_add_left Δd d', by simpa [Nat.add_sub_cancel] using H⟩

/-- Frame rule for a credit-free frame assertion `R`. -/
theorem frame {m₀ d₀ : ℕ} {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {R : Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (hR : Assn.ZeroCredit R) :
    OTriBinom O w p C pEff m₀ d₀ (fun ρ ds => P ρ ds * R) s
      (fun m' d' o ρ ds => Q m' d' o ρ ds * R) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR₂⟩ := hpre
  have hc₂ : c₂ = 0 := hR h₂ c₂ hR₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  obtain ⟨W⟩ := ht st ds h₁ (h₂.union hf) c₁ hc₁ hP
    (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
    W.end_ok ω N hdN
  rw [Heap.disjoint_union_right] at hd'
  obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost', hcg⟩ := hpost
  have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
  have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
  refine ⟨o, st', ds', cost, (hp.union h₂).union hg, m', d', hr, hpos, ?_, ?_, ?_, ?_, hm', hcost⟩
  · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
      Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega,
      Assn.mul_intro hd_hp.1 hpost' hR₂, ?_⟩
    show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
  · exact Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
  · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
      have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
        rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
      rw [hcomm, Heap.union_assoc]
    rwa [hunion]
  · rw [Heap.addrOkO_union] at hok' ⊢
    exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok.2⟩, hok'.2⟩

theorem gc_pre {m₀ d₀ : ℕ} {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) :
    OTriBinom O w p C pEff m₀ d₀ (fun ρ ds => P ρ ds * Assn.gc) s Q := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hc₂⟩ := hpre
  have hc₁ : c₁ ≤ 0 := by have : 0 ≤ c₂ := hc₂; omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  obtain ⟨W⟩ := ht st ds h₁ (h₂.union hf) c₁ hc₁ hP
    (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
    W.end_ok ω N hdN
  rw [Heap.disjoint_union_right] at hd'
  obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost', hcg⟩ := hpost
  have hd_h2 : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
  have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
  refine ⟨o, st', ds', cost, hp.union (hg.union h₂), m', d', hr, hpos,
    ⟨hp, hg.union h₂, cp, cg, Heap.disjoint_union_right.mpr ⟨hdpg, hd_h2.1⟩, rfl, hcsum, hpost', hcg⟩,
    Heap.disjoint_union_left.mpr ⟨hd_hf.1, Heap.disjoint_union_left.mpr ⟨hd_hf.2, hd.2⟩⟩,
    ?_, Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok').1,
      Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok').2, hok.2⟩⟩, hm', hcost⟩
  rw [Heap.union_assoc] at hin' ⊢; rw [Heap.union_assoc]; exact hin'

theorem conseq {m₀ d₀ : ℕ} {P P' : Regs → σ → Assn}
    {Q Q' : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q)
    (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds * Assn.gc)
    (hQ : ∀ m' d' o ρ ds, Q m' d' o ρ ds ≤ Q' m' d' o ρ ds * Assn.gc) :
    OTriBinom O w p C pEff m₀ d₀ P' s Q' :=
  ((ht.gc_pre).mono_pre hP).mono_post hQ

theorem pure_pre {m₀ d₀ : ℕ} {φ : Prop} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : φ → OTriBinom O w p C pEff m₀ d₀ P s Q) :
    OTriBinom O w p C pEff m₀ d₀ (fun ρ ds => ⌜φ⌝ * P ρ ds) s Q :=
  fun st ds h hf c hc hpre hd hin hok hw =>
    let ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hpre
    ht hφ st ds h hf c hc hP hd hin hok hw

theorem exists_pre {ι : Sort*} {m₀ d₀ : ℕ} {P : ι → Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : ∀ x, OTriBinom O w p C pEff m₀ d₀ (P x) s Q) :
    OTriBinom O w p C pEff m₀ d₀ (fun ρ ds => ⨆ x, P x ρ ds) s Q :=
  fun st ds h hf c hc hpre hd hin hok hw =>
    let ⟨x, hx⟩ := (Assn.iSup_apply _ _ _).mp hpre
    ht x st ds h hf c hc hx hd hin hok hw

theorem of_regs {m₀ d₀ : ℕ} {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : ∀ ρ, OTriBinom O w p C pEff m₀ d₀ (fun ρ' ds => ⌜ρ' = ρ⌝ * P ρ ds) s Q) :
    OTriBinom O w p C pEff m₀ d₀ P s Q :=
  fun st ds h hf c hc hpre hd hin hok hw =>
    ht st.regs st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hpre⟩) hd hin hok hw

theorem of_oracle {m₀ d₀ : ℕ} {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : ∀ ds, OTriBinom O w p C pEff m₀ d₀ (fun ρ ds' => ⌜ds' = ds⌝ * P ρ ds) s Q) :
    OTriBinom O w p C pEff m₀ d₀ P s Q :=
  fun st ds h hf c hc hpre hd hin hok hw =>
    ht ds st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hpre⟩) hd hin hok hw

theorem of_wordFact {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {φ : Prop}
    (hφ : ∀ ρ ds, WordFact w (P ρ ds) φ)
    (ht : φ → OTriBinom O w p C pEff m₀ d₀ P s Q) :
    OTriBinom O w p C pEff m₀ d₀ P s Q :=
  fun st ds h hf c hc hP hd hin hok hw =>
    ht (hφ _ _ h c hP hok.addrOk st.mem hin.of_union_left hw.2) st ds h hf c hc hP hd hin hok hw

/-- **Conditional rule** (`if e { s₁ } else { s₂ }`): pays `e.size + 1` out of the deterministic
budget `d₀`. -/
theorem cond {e : Expr} {s₁ s₂ : Stmt} {m₀ d₀ v : ℕ} {P : Regs → σ → Assn}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hev : ∀ ρ ds, EvalsToO O.isPriv w ρ (P ρ ds) e v)
    (h1 : v ≠ 0 → OTriBinom O w p C pEff m₀ d₀ P s₁ Q)
    (h2 : v = 0 → OTriBinom O w p C pEff m₀ d₀ P s₂ Q) :
    OTriBinom O w p C pEff m₀ (d₀ + (e.size + 1)) P (.cond e s₁ s₂) Q := by
  intro st ds h hf c hc hPre hd hin hok hw
  have hval : e.evalOut w O.isPriv st = some v :=
    (hev st.regs ds).eval rfl hPre hok hin.of_union_left
  by_cases hv : v = 0
  · obtain ⟨W⟩ := h2 hv st ds h hf c hc hPre hd hin hok hw
    refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
    obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
      W.end_ok ω N hdN
    exact ⟨o, st', ds', e.size + cost + 1, h', m', d',
      runsO_cond_iff.mpr ⟨v, cost, hval, by simpa [hv] using hr, rfl⟩,
      hpos, hpost, hd', hin', hok', hm', by omega⟩
  · obtain ⟨W⟩ := h1 hv st ds h hf c hc hPre hd hin hok hw
    refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
    obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
      W.end_ok ω N hdN
    exact ⟨o, st', ds', e.size + cost + 1, h', m', d',
      runsO_cond_iff.mpr ⟨v, cost, hval, by simpa [hv] using hr, rfl⟩,
      hpos, hpost, hd', hin', hok', hm', by omega⟩

/-- **Sequential composition rule** (`s₁ ;; s₂`): composes two `OTriBinom` statements sharing the
same per-attempt cost `C`, conditional success probability `pEff`, and running `(m, d)` budgets,
paying `1` step from the deterministic budget. -/
theorem seq {t : Stmt} {m₀ d₀ : ℕ} {P : Regs → σ → Assn}
    {R Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hs : OTriBinom O w p C pEff m₀ d₀ P s R)
    (ht : ∀ m₁ d₁, OTriBinom O w p C pEff m₁ d₁ (R m₁ d₁ .normal) t Q)
    (hret : ∀ m₁ d₁ v ρ ds, R m₁ d₁ (.returned v) ρ ds ≤ Q m₁ d₁ (.returned v) ρ ds * Assn.gc) :
    OTriBinom O w p C pEff m₀ (d₀ + 1) P (.seq s t) Q := by
  intro st ds h hf c hc hPre hd hin hok hw
  obtain ⟨W₁⟩ := hs st ds h hf c hc hPre hd hin hok hw
  refine ⟨W₁.bind (Q := Q) (addCost := 1) hret
    (fun ω v st₁ ds₁ cost₁ hr₁ => runsO_seq_iff.mpr (Or.inl ⟨v, cost₁, hr₁, rfl, by omega⟩))
    (fun ω st₁ ds₁ cost₁ o₂ st₂ ds₂ cost₂ hr₁ hr₂ =>
      runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, cost₁, cost₂, hr₁, hr₂, by omega⟩))
    (fun m₁ d₁ st₁ ds₁ h₁ hR₁ hd₁ hin₁ hok₁ hw₁ =>
      (ht m₁ d₁).gc_pre st₁ ds₁ h₁ hf 0 le_rfl hR₁ hd₁ hin₁ hok₁ hw₁) hw⟩

/-- **Procedure call rule** for `OTriBinom`: works uniformly for both oracle-intercepted calls
(`O.call f = some fn`) and normal procedures (`O.call f = none`), paying `argsSize es + 1` out of
the deterministic budget. -/
theorem call {ι : Type u} {pre : ι → List ℕ → σ → Assn}
    {post : ι → List ℕ → σ → ℕ → ℕ → ℕ → σ → Assn}
    {m₀ d₀ : ι → List ℕ → σ → ℕ} {f r : ℕ} {es : List Expr} {x : ι} {vs : List ℕ}
    {ρ : Regs} {ds₀ : σ} {F : Assn}
    (hS : OMeetsBinom O w p f C pEff pre post m₀ d₀) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgsO O.isPriv w ρ (pre x vs ds₀ * F) es vs) :
    OTriBinom O w p C pEff (m₀ x vs ds₀) (d₀ x vs ds₀ + argsSize es + 1)
      (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * (pre x vs ds₀ * F)) (.call r f es)
      (fun m' d' o ρ' ds' =>
        ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (post x vs ds₀ m' d' v ds' * F)) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hSF⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hPre, hF₂⟩ := hSF
  have hc₂ : c₂ = 0 := hF h₂ c₂ hF₂
  have hc₁ : c₁ ≤ 0 := by omega
  have hvs : evalArgsOut w O.isPriv st es = some vs :=
    hev.eval rfl (Assn.mul_intro hd₁₂ hPre hF₂) hok hin.of_union_left
  have hvs_lt : ∀ a ∈ vs, a < 2 ^ w := evalArgsOut_lt hw.1 hw.2 hvs
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  unfold OMeetsBinom at hS
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    obtain ⟨v, ds', hfn, hv_lt, hpost⟩ := hS x vs ds h₁ c₁ hc₁ hPre hvs_lt
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost', hcg⟩ := hpost
    have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd₁₂
    have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd.1
    have hrun : ∀ ω, RunsO O w p ω (.call r f es) st ds .normal
        { st with regs := Function.update st.regs r v } ds' (argsSize es + 1) := fun ω =>
      runsO_call_oracle_iff hOf |>.mpr ⟨vs, v, hvs, hfn, hv_lt, rfl, rfl, rfl⟩
    refine ⟨{
      pos := fun _ _ => st.pos
      done := fun _ _ => true
      X := fun _ _ => 1
      pos_ge := fun _ _ => le_rfl
      pos_dep := fun _ _ _ _ => rfl
      pos_prefix := fun _ _ _ _ h _ => h
      pos_mono := fun _ _ => le_rfl
      done_mono := fun _ _ h => h
      done_prefix := fun _ _ _ _ => rfl
      done_dep := fun _ _ _ _ => rfl
      done_meas := fun _ => measurable_const
      X_meas := fun _ => measurable_const
      X_dep := fun _ _ _ _ => rfl
      X_bin := fun _ _ => Or.inr rfl
      X_cond := fun _ A _ => by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        exact mul_le_of_le_one_right measureReal_nonneg pEff.2.2
      end_ok := fun ω N _ => by
        have hused : usedSteps (fun _ _ => true) N ω = 0 := by simp [usedSteps]
        refine ⟨.normal, { st with regs := Function.update st.regs r v }, ds',
          argsSize es + 1, (hp.union h₂).union hg, m₀ x vs ds, d₀ x vs ds, hrun ω, rfl,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
            Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega, ?_, ?_⟩
          · dsimp only; rw [Assn.iSup_apply]
            exact ⟨v, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hp.1 hpost' hF₂⟩⟩
          · show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
        · exact Heap.disjoint_union_left.mpr
            ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
        · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
            have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
              rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
            rw [hcomm, Heap.union_assoc]
          rwa [hunion]
        · rw [Heap.addrOkO_union] at hok ⊢
          exact ⟨Heap.addrOkO_union.mpr ⟨hok.1.1, hok.2⟩, hok.1.2⟩
        · rw [hused]; simp
        · rw [hused]; omega
      not_done_bound := fun _ _ h => by cases h
    }⟩
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, hspec⟩ := hS
    let st₀ : State := startState vs st.mem st.pos
    have hw₀ : WordsOk w st₀ := wordsOk_startState hvs_lt hw.2
    obtain ⟨W⟩ := hspec x vs ds st₀ ds h₁ (h₂.union hf) c₁ hc₁
      (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hPre⟩)
      (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw₀
    refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
    obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
      W.end_ok ω N hdN
    rw [Heap.disjoint_union_right] at hd'
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost', hcg⟩ := hpost
    have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
    have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
    have hcall : RunsO O w p ω (.call r f es) st ds .normal
        { mem := st'.mem, regs := Function.update st.regs r o.value, pos := st'.pos } ds'
        (argsSize es + cost + 1) :=
      runsO_call_proc_iff hOf |>.mpr ⟨vs, body, o, st', cost, hvs, hproc, hr, rfl, rfl, rfl⟩
    refine ⟨.normal, { mem := st'.mem, regs := Function.update st.regs r o.value, pos := st'.pos },
      ds', argsSize es + cost + 1, (hp.union h₂).union hg, m', d', hcall, hpos,
      ?_, ?_, ?_, ?_, hm', by omega⟩
    · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
        Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega, ?_, ?_⟩
      · dsimp only
        rw [Assn.iSup_apply]
        exact ⟨o.value, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hp.1 hpost' hF₂⟩⟩
      · show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
    · exact Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
    · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
        have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
          rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
        rw [hcomm, Heap.union_assoc]
      rwa [hunion]
    · rw [Heap.addrOkO_union] at hok' ⊢
      exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok.2⟩, hok'.2⟩

/-- **Outer bounded-round `while` loop rule for `OTriBinom`**. -/
theorem loop_det {e : Expr} {body : Stmt}
    (I : ℕ → ℕ → ℕ → Regs → σ → Assn) {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hI : ∀ r m d ρ ds, (∃ h c, c ≤ 0 ∧ I r m d ρ ds h c) →
      ∃ v, EvalsToO O.isPriv w ρ (I r m d ρ ds) e v ∧
        (v = 0 → e.size + 1 ≤ d ∧ I r m d ρ ds ≤ Q m (d - (e.size + 1)) .normal ρ ds * Assn.gc) ∧
        (v ≠ 0 → r ≠ 0 ∧ e.size + 1 ≤ d ∧
          OTriBinom O w p C pEff m (d - (e.size + 1))
            (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I r m d ρ' ds') body
            (fun m' d' o ρ' ds' => outcomePostO
              (fun ρ'' ds'' => ⨆ r', ⌜r' < r⌝ * I r' m' d' ρ'' ds'')
              (fun u => Q m' d' (.returned u)) o ρ' ds')))
    (r m d : ℕ) :
    OTriBinom O w p C pEff m d (I r m d) (.loop e body) Q := by
  induction r using Nat.strongRecOn generalizing m d with
  | ind r ih =>
    intro st ds h hf c hc hPre hd hin hok hw
    obtain ⟨v, hev, hz, hnz⟩ := hI r m d st.regs ds ⟨h, c, hc, hPre⟩
    have hval : e.evalOut w O.isPriv st = some v := hev.eval rfl hPre hok hin.of_union_left
    by_cases hv : v = 0
    · obtain ⟨hd_le, hq⟩ := hz hv
      have hrun : ∀ ω, RunsO O w p ω (.loop e body) st ds .normal st ds (e.size + 1) := fun ω =>
        runsO_loop_iff.mpr (Or.inl ⟨hv ▸ hval, rfl, rfl, rfl, rfl⟩)
      refine ⟨{
        pos := fun _ _ => st.pos
        done := fun _ _ => true
        X := fun _ _ => 1
        pos_ge := fun _ _ => le_rfl
        pos_dep := fun _ _ _ _ => rfl
        pos_prefix := fun _ _ _ _ h _ => h
        pos_mono := fun _ _ => le_rfl
        done_mono := fun _ _ h => h
        done_prefix := fun _ _ _ _ => rfl
        done_dep := fun _ _ _ _ => rfl
        done_meas := fun _ => measurable_const
        X_meas := fun _ => measurable_const
        X_dep := fun _ _ _ _ => rfl
        X_bin := fun _ _ => Or.inr rfl
        X_cond := fun _ A _ => by
          rw [setIntegral_const, smul_eq_mul, mul_one]
          exact mul_le_of_le_one_right measureReal_nonneg pEff.2.2
        end_ok := fun ω N _ => by
          have hused : usedSteps (fun _ _ => true) N ω = 0 := by simp [usedSteps]
          have hq' := hq h c hPre
          obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, hcs, hq1, hc2⟩ := hq'
          have hq0 : (Q m (d - (e.size + 1)) .normal st.regs ds * Assn.gc) (h₁.union h₂) 0 :=
            ⟨h₁, h₂, c₁, c₂ - c, hd12, rfl, by omega, hq1,
              by show 0 ≤ c₂ - c; have : 0 ≤ c₂ := hc2; omega⟩
          refine ⟨.normal, st, ds, e.size + 1, h₁.union h₂, m, d - (e.size + 1), hrun ω, rfl, hq0,
            hd, hin, hok, ?_, ?_⟩
          · rw [hused]; simp
          · rw [hused]; omega
        not_done_bound := fun _ _ h => by cases h
      }⟩
    · obtain ⟨_, hd_le, hbody⟩ := hnz hv
      obtain ⟨W₁⟩ := hbody st ds h hf c hc
        (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hPre⟩) hd hin hok hw
      have W_bound := W₁.bind (Q := Q) (addCost := e.size + 1)
        (fun _ _ _ _ _ => Assn.le_mul_gc _)
        (fun ω u st₁ ds₁ cost₁ hr₁ =>
          runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, cost₁, hval, hv, hr₁, rfl, by omega⟩)))
        (fun ω st₁ ds₁ cost₁ o₂ st₂ ds₂ cost₂ hr₁ hr₂ =>
          runsO_loop_iff.mpr
            (Or.inr (Or.inr ⟨v, st₁, ds₁, cost₁, cost₂, hval, hv, hr₁, hr₂, by omega⟩)))
        (fun m₁ d₁ st₁ ds₁ h₁ hR₁ hd₁ hin₁ hok₁ hw₁ => by
          have hstep : OTriBinom O w p C pEff m₁ d₁
              (fun ρ'' ds'' => (⨆ r', ⌜r' < r⌝ * I r' m₁ d₁ ρ'' ds'') * Assn.gc)
              (.loop e body) Q :=
            (exists_pre fun r' => pure_pre fun hr' => ih r' hr' m₁ d₁).gc_pre
          exact hstep st₁ ds₁ h₁ hf 0 le_rfl hR₁ hd₁ hin₁ hok₁ hw₁) hw
      have hd_eq : d - (e.size + 1) + (e.size + 1) = d := Nat.sub_add_cancel hd_le
      exact ⟨hd_eq ▸ W_bound⟩

/-- **`forUp` rule for `OTriBinom`** (`while r < hi { body; r := r + 1 }`). -/
theorem forUp {r : ℕ} {hi : Expr} {body : Stmt} (n : ℕ) (hw1 : 1 < 2 ^ w) (hn : n < 2 ^ w)
    (I : ℕ → ℕ → ℕ → Regs → σ → Assn) {Q_ret : ℕ → ℕ → ℕ → Regs → σ → Assn}
    (hI_reg : ∀ i ≤ n, ∀ m d ρ ds, I i m d ρ ds ≤ ⌜ρ r = i⌝ * I i m d ρ ds)
    (hI_hi : ∀ i ≤ n, ∀ m d ρ ds, EvalsToO O.isPriv w ρ (I i m d ρ ds) hi n)
    (hI_zero : ∀ i ≤ n, ∀ m d ρ ds, Assn.ZeroCredit (I i m d ρ ds))
    (hstep : ∀ i < n, ∀ m d ρ ds,
      OTriBinom O w p C pEff m d (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I i m d ρ' ds') body
        (fun m' d' o ρ' ds' => outcomePostO
          (fun ρ'' ds'' => ⌜ρ'' r = i⌝ * I (i + 1) m' d' (Function.update ρ'' r (i + 1)) ds'')
          (fun u => Q_ret m' d' u) o ρ' ds'))
    (i m d : ℕ) (hi_le : i ≤ n) :
    OTriBinom O w p C pEff m (d + (n - i) * (hi.size + 8) + (hi.size + 3)) (I i m d)
      (forUp r hi body)
      (fun m' d' o ρ ds => outcomePostO (fun ρ' ds' => I n m' d' ρ' ds')
        (fun u ρ' ds' => ⨆ d_r, ⌜d_r ≤ d'⌝ * Q_ret m' d_r u ρ' ds') o ρ ds) := by
  let ctrl (rem : ℕ) : ℕ := rem * (hi.size + 8) + (hi.size + 3)
  let J : ℕ → ℕ → ℕ → Regs → σ → Assn := fun rem m' d_tot ρ ds =>
    ⌜rem ≤ n ∧ ctrl rem ≤ d_tot⌝ * I (n - rem) m' (d_tot - ctrl rem) ρ ds
  let Q_out : ℕ → ℕ → Outcome → Regs → σ → Assn := fun m' d' o ρ ds =>
    outcomePostO (fun ρ' ds' => I n m' d' ρ' ds')
      (fun u ρ' ds' => ⨆ d_r, ⌜d_r ≤ d'⌝ * Q_ret m' d_r u ρ' ds') o ρ ds
  have hesize : (Expr.bin .lt (.reg r) hi).size + 1 = hi.size + 3 := by simp [Expr.size]; omega
  have hloop := loop_det (O := O) (w := w) (p := p) (C := C) (pEff := pEff)
    (e := .bin .lt (.reg r) hi) (body := .seq body (.assign r (.bin .add (.reg r) (.const 1))))
    J (Q := Q_out) (fun rem m' d_tot ρ ds hne => by
      obtain ⟨h_ne, c_ne, _, hJ_ne⟩ := hne
      obtain ⟨⟨hrem, hctrl⟩, _⟩ := Assn.pure_mul_apply.mp hJ_ne
      set idx := n - rem
      have hidx_le : idx ≤ n := Nat.sub_le n rem
      have hev : EvalsToO O.isPriv w ρ (J rem m' d_tot ρ ds)
          (.bin .lt (.reg r) hi) (if idx < n then 1 else 0) := by
        intro st h c hρ hJ hok hin
        obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hJ1, _⟩ := hJ
        obtain ⟨_, hI⟩ := Assn.pure_mul_apply.mp hJ1
        have hrr : ρ r = idx :=
          (Assn.pure_mul_apply.mp (hI_reg idx hidx_le m' (d_tot - ctrl rem) ρ ds h₁ c₁ hI)).1
        have hhi := (hI_hi idx hidx_le m' (d_tot - ctrl rem) ρ ds).eval hρ hI
          (Heap.addrOkO_union.mp hok).1 ((Heap.in_union hd12).mp hin).1
        by_cases hlt : idx < n <;>
          simp [Expr.evalOut, hρ, hrr, hhi, BinOp.eval, hlt, hw1, Nat.two_pow_pos w]
      refine ⟨if idx < n then 1 else 0, hev, ?_, ?_⟩
      · intro hv
        have hnot_lt : ¬ idx < n := fun hlt => by simp [hlt] at hv
        have hrem0 : rem = 0 := by omega
        have hctrl0 : ctrl rem = hi.size + 3 := by simp [ctrl, hrem0]
        rw [hesize]
        refine ⟨by omega, fun h c hJ => ?_⟩
        obtain ⟨_, hI⟩ := Assn.pure_mul_apply.mp hJ
        rw [hctrl0, hrem0, Nat.sub_zero] at hI
        exact Assn.le_mul_gc _ h c hI
      · intro hv
        have hlt : idx < n := by by_contra h; simp [h] at hv
        have hrem_pos : rem ≠ 0 := by omega
        have hctrl_succ : ctrl rem = ctrl (rem - 1) + (hi.size + 8) := by
          dsimp only [ctrl]
          have : rem = (rem - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        rw [hesize]
        refine ⟨hrem_pos, by omega, ?_⟩
        set d_b := d_tot - ctrl rem
        set rem' := rem - 1
        have hidx_succ : n - rem' = idx + 1 := by omega
        have hbody_shifted := (hstep idx hlt m' d_b ρ ds).add_d (ctrl rem' + 4)
        have hinc : ∀ m₁ d₁,
            OTriBinom O w p C pEff m₁ d₁
              (fun ρ'' ds'' => ⌜ctrl rem' + 4 ≤ d₁⌝ *
                (⌜ρ'' r = idx⌝ *
                  I (idx + 1) m₁ (d₁ - (ctrl rem' + 4)) (Function.update ρ'' r (idx + 1)) ds''))
              (.assign r (.bin .add (.reg r) (.const 1)))
              (fun m₂ d₂ o ρ''' ds''' => outcomePostO
                (fun ρ₄ ds₄ => ⨆ r', ⌜r' < rem⌝ * J r' m₂ d₂ ρ₄ ds₄)
                (fun u => Q_out m₂ d₂ (.returned u)) o ρ''' ds''') := fun m₁ d₁ => by
          refine pure_pre fun hd1 => ?_
          have htri : OTri O w p (fun ρ'' ds'' => $ (4 : ℤ) *
              (⌜ρ'' r = idx⌝ *
                I (idx + 1) m₁ (d₁ - (ctrl rem' + 4)) (Function.update ρ'' r (idx + 1)) ds''))
              (.assign r (.bin .add (.reg r) (.const 1)))
              (outcomePostO (fun ρ''' ds''' => I (idx + 1) m₁ (d₁ - (ctrl rem' + 4)) ρ''' ds''')
                fun _ _ _ => ⊥) := by
            intro st ds'' ω h hf c hpre hd hin hok_h hw
            obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, hmid⟩ := hpre
            subst h1e; rw [Heap.empty_union] at hd hin hok_h
            obtain ⟨hrr, hInext⟩ := Assn.pure_mul_apply.mp hmid
            have hadd : (Expr.bin .add (.reg r) (.const 1)).evalOut w O.isPriv st = some (idx + 1) := by
              simp [Expr.evalOut, hrr, BinOp.eval, hw1, show idx + 1 < 2 ^ w by omega]
            let st' : State := { st with regs := Function.update st.regs r (idx + 1) }
            have hrun : RunsO O w p ω (.assign r (.bin .add (.reg r) (.const 1))) st ds'' .normal st' ds'' 4 :=
              runsO_assign_iff.mpr ⟨idx + 1, hadd, rfl, rfl, rfl, by simp [Expr.size]⟩
            refine ⟨.normal, st', ds'', 4, h₂, c₂, hrun, Assn.le_mul_gc _ h₂ c₂ hInext,
              hd, hin, hok_h, by omega⟩
          have hzc : ∀ o ρ''' ds''', Assn.ZeroCredit
              (outcomePostO (fun ρ₄ ds₄ => I (idx + 1) m₁ (d₁ - (ctrl rem' + 4)) ρ₄ ds₄)
                (fun _ _ _ => ⊥) o ρ''' ds''') :=
            fun o ρ''' ds''' => by
              cases o with
              | normal => exact hI_zero (idx + 1) (by omega) m₁ _ ρ''' ds'''
              | returned _ => exact fun _ _ h => False.elim h
          refine (of_otri (C := C) (pEff := pEff) (m₀ := m₁) (d₀ := d₁) (K := 4)
            (by omega) htri hzc).mono_post fun m₂ d₂ o ρ''' ds''' => ?_
          cases o with
          | returned _ => intro _ _ h; obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp h; cases hbot
          | normal =>
            intro h c H
            obtain ⟨⟨rfl, rfl⟩, hI'⟩ := Assn.pure_mul_apply.mp H
            refine Assn.le_mul_gc _ h c
              ((Assn.iSup_apply _ _ _).mpr ⟨rem', Assn.pure_mul_apply.mpr ⟨by omega, ?_⟩⟩)
            refine Assn.pure_mul_apply.mpr ⟨⟨by omega, by omega⟩, ?_⟩
            rw [hidx_succ]
            have hd_eq : d₁ - 4 - ctrl rem' = d₁ - (ctrl rem' + 4) := by omega
            rwa [hd_eq]
        have hseq_step := seq hbody_shifted hinc fun m₁ d₁ u ρ' ds' => by
          intro h c H
          obtain ⟨hd1, hq⟩ := Assn.pure_mul_apply.mp H
          refine Assn.le_mul_gc _ h c ?_
          dsimp only [Q_out, outcomePostO]
          exact (Assn.iSup_apply _ _ _).mpr
            ⟨d₁ - (ctrl rem' + 4), Assn.pure_mul_apply.mpr ⟨by omega, hq⟩⟩
        have hd_tot_eq : d_b + (ctrl rem' + 4) + 1 = d_tot - (hi.size + 3) := by omega
        rw [hd_tot_eq] at hseq_step
        exact hseq_step.mono_pre fun ρ' ds' h c H => by
          obtain ⟨hρ', hJ⟩ := Assn.pure_mul_apply.mp H
          obtain ⟨_, hI⟩ := Assn.pure_mul_apply.mp hJ
          exact Assn.pure_mul_apply.mpr ⟨hρ', hI⟩) (n - i) m (d + ctrl (n - i))
  have hsub : n - (n - i) = i := Nat.sub_sub_self hi_le
  have hdt : d + ctrl (n - i) - ctrl (n - i) = d := Nat.add_sub_cancel d (ctrl (n - i))
  have hadd_eq : d + (n - i) * (hi.size + 8) + (hi.size + 3) = d + ctrl (n - i) := by
    dsimp only [ctrl]; omega
  rw [hadd_eq]
  exact hloop.mono_pre fun ρ ds h c hI =>
    Assn.pure_mul_apply.mpr ⟨⟨Nat.sub_le n i, Nat.le_add_left _ _⟩, by rwa [hsub, hdt]⟩

/-- **`forRange` rule for `OTriBinom`** (`r := lo; while r < hi { body; r := r + 1 }`). -/
theorem forRange {r : ℕ} {lo hi : Expr} {body : Stmt} (i₀ n m d : ℕ)
    (hw1 : 1 < 2 ^ w) (hi₀ : i₀ ≤ n) (hn : n < 2 ^ w)
    (P : Regs → σ → Assn) (I : ℕ → ℕ → ℕ → Regs → σ → Assn)
    {Q_ret : ℕ → ℕ → ℕ → Regs → σ → Assn}
    (hlo : ∀ ρ ds, EvalsToO O.isPriv w ρ (P ρ ds) lo i₀)
    (hinit : ∀ ρ ds, P ρ ds ≤ I i₀ m d (Function.update ρ r i₀) ds)
    (hI_reg : ∀ i ≤ n, ∀ m d ρ ds, I i m d ρ ds ≤ ⌜ρ r = i⌝ * I i m d ρ ds)
    (hI_hi : ∀ i ≤ n, ∀ m d ρ ds, EvalsToO O.isPriv w ρ (I i m d ρ ds) hi n)
    (hI_zero : ∀ i ≤ n, ∀ m d ρ ds, Assn.ZeroCredit (I i m d ρ ds))
    (hstep : ∀ i < n, ∀ m d ρ ds,
      OTriBinom O w p C pEff m d (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I i m d ρ' ds') body
        (fun m' d' o ρ' ds' => outcomePostO
          (fun ρ'' ds'' => ⌜ρ'' r = i⌝ * I (i + 1) m' d' (Function.update ρ'' r (i + 1)) ds'')
          (fun u => Q_ret m' d' u) o ρ' ds')) :
    OTriBinom O w p C pEff m
      (d + (n - i₀) * (hi.size + 8) + (hi.size + 3) + (lo.size + 1) + 1) P
      (forRange r lo hi body)
      (fun m' d' o ρ ds => outcomePostO (fun ρ' ds' => I n m' d' ρ' ds')
        (fun u ρ' ds' => ⨆ d_r, ⌜d_r ≤ d'⌝ * Q_ret m' d_r u ρ' ds') o ρ ds) := by
  let d_up : ℕ := d + (n - i₀) * (hi.size + 8) + (hi.size + 3)
  have hassign_tri : OTri O w p (fun ρ ds => ($ ((lo.size + 1 : ℕ) : ℤ)) * P ρ ds) (.assign r lo)
      (outcomePostO (fun ρ' ds' => I i₀ m d ρ' ds') fun _ _ _ => ⊥) := by
    intro st ds ω h hf c hpre hd hin hok hw
    obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, hP⟩ := hpre
    subst h1e; rw [Heap.empty_union] at hd hin hok
    have hval : lo.evalOut w O.isPriv st = some i₀ :=
      (hlo st.regs ds).eval rfl hP hok hin.of_union_left
    let st' : State := { st with regs := Function.update st.regs r i₀ }
    have hrun : RunsO O w p ω (.assign r lo) st ds .normal st' ds (lo.size + 1) :=
      runsO_assign_iff.mpr ⟨i₀, hval, rfl, rfl, rfl, rfl⟩
    refine ⟨.normal, st', ds, lo.size + 1, h₂, c₂, hrun,
      Assn.le_mul_gc _ h₂ c₂ (hinit st.regs ds h₂ c₂ hP), hd, hin, hok, by omega⟩
  have hassign_zc : ∀ o ρ ds,
      Assn.ZeroCredit (outcomePostO (fun ρ' ds' => I i₀ m d ρ' ds') (fun _ _ _ => ⊥) o ρ ds) :=
    fun o ρ ds => by cases o with
      | normal => exact hI_zero i₀ hi₀ m d ρ ds
      | returned _ => exact fun _ _ h => False.elim h
  have hassign := of_otri (C := C) (pEff := pEff) (m₀ := m) (d₀ := d_up + (lo.size + 1))
    (K := lo.size + 1) (Nat.le_add_left _ _) hassign_tri hassign_zc
  refine seq hassign (fun m₁ d₁ => ?_) (fun _ _ _ _ _ _ _ H => by
    obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H; cases hbot)
  refine pure_pre fun ⟨hm1, hd1⟩ => ?_
  rw [hm1, hd1]
  have hsub : d_up + (lo.size + 1) - (lo.size + 1) = d_up := Nat.add_sub_cancel _ _
  rw [hsub]
  exact forUp n hw1 hn I hI_reg hI_hi hI_zero hstep i₀ m d hi₀

/-- Transfer `OTriBinom` across oracles `O₁ → O₂` sharing `isPriv`, when `s` calls no oracle
procedure of either `O₁` or `O₂`. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    {m₀ d₀ : ℕ} {P : Regs → Assn} {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hpriv : O₁.isPriv = O₂.isPriv)
    (hall : s.AllCalls p fun g => O₁.call g = none ∧ O₂.call g = none)
    (ht : OTriBinom O₁ w p C pEff m₀ d₀ (fun ρ _ => P ρ) s (fun m d o ρ _ => Q m d o ρ)) :
    σ₁ → OTriBinom O₂ w p C pEff m₀ d₀ (fun ρ _ => P ρ) s (fun m d o ρ _ => Q m d o ρ) := by
  intro ds₁ st ds₂ h hf c hc hP hd hin hok hw
  obtain ⟨W⟩ := ht st ds₁ h hf c hc hP hd hin (hpriv ▸ hok) hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', _, cost, h', m', d', hr, hpos, hq, hd', hin', hok', hm, hcost⟩ := W.end_ok ω N hdN
  exact ⟨o, st', ds₂, cost, h', m', d', (hr.transfer (ds₂ := ds₂) hpriv hall).2,
    hpos, hq, hd', hin', hpriv ▸ hok', hm, hcost⟩

end OTriBinom

namespace OMeetsBinom

variable {σ : Type} {ι : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
variable {C : ℕ} {pEff : unitInterval}

/-- Construct `OMeetsBinom` for a non-oracle procedure (`O.call f = none`) from a body proof. -/
theorem of_body {pre : ι → List ℕ → σ → Assn}
    {post : ι → List ℕ → σ → ℕ → ℕ → ℕ → σ → Assn}
    {m₀ d₀ : ι → List ℕ → σ → ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hbody : ∀ x args ds,
      OTriBinom O w p C pEff (m₀ x args ds) (d₀ x args ds)
        (fun ρ ds' => ⌜ρ = argRegs args ∧ ds' = ds⌝ * pre x args ds) body
        (fun m' d' o _ ds' => post x args ds m' d' o.value ds')) :
    OMeetsBinom O w p f C pEff pre post m₀ d₀ := by
  unfold OMeetsBinom; rw [hO]; exact ⟨body, hproc, hbody⟩

/-- Construct `OMeetsBinom` for an oracle-intercepted procedure (`O.call f = some fn`). -/
theorem of_oracle {pre : ι → List ℕ → σ → Assn}
    {post : ι → List ℕ → σ → ℕ → ℕ → ℕ → σ → Assn}
    {m₀ d₀ : ι → List ℕ → σ → ℕ} {fn : σ → List ℕ → Option (ℕ × σ)}
    (hO : O.call f = some fn)
    (hfn : ∀ x args ds h c, c ≤ 0 → pre x args ds h c → (∀ a ∈ args, a < 2 ^ w) →
      ∃ v ds', fn ds args = some (v, ds') ∧ v < 2 ^ w ∧
        (post x args ds (m₀ x args ds) (d₀ x args ds) v ds' * Assn.gc) h 0) :
    OMeetsBinom O w p f C pEff pre post m₀ d₀ := by
  unfold OMeetsBinom; rw [hO]; exact hfn

/-- Extract `OMeetsTail` directly from `OMeetsBinom` via `OTriBinom.to_otriTail`. -/
theorem to_omeetsTail {pre : ι → List ℕ → σ → Assn}
    {post : ι → List ℕ → σ → ℕ → ℕ → ℕ → σ → Assn} {m₀ d₀ : ι → List ℕ → σ → ℕ}
    (hp : 0 < (pEff : ℝ))
    (hS : OMeetsBinom O w p f C pEff pre post m₀ d₀) :
    OMeetsTail O w p f ⟨pre, fun x args ds₀ v ds' => ⨆ m', ⨆ d', post x args ds₀ m' d' v ds'⟩
      (fun x args ds => (d₀ x args ds : ℝ) + (2 * (m₀ x args ds : ℝ) / (pEff : ℝ)) * (C : ℝ))
      (fun x args ds => (m₀ x args ds : ℝ)) := by
  unfold OMeetsBinom at hS
  unfold OMeetsTail
  cases hOf : O.call f with
  | some fn =>
    rw [hOf] at hS
    intro x args ds h hf c hc hpre hd hok mem hin _ hlt
    obtain ⟨v, ds', hfn, hv, hpost⟩ := hS x args ds h c hc hpre hlt
    refine ⟨by positivity, v, ds', hfn, hv, h, ?_, hd, hin, hok⟩
    refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => ?_) le_rfl _ _ hpost
    exact (Assn.iSup_apply _ _ _).mpr ⟨m₀ x args ds, (Assn.iSup_apply _ _ _).mpr ⟨d₀ x args ds, H⟩⟩
  | none =>
    rw [hOf] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    exact ⟨body, hproc, fun x args ds => (ht x args ds).to_otriTail hp⟩

/-- Extract a general-`pEff` Lemma 10.1 `OMeetsTail` directly from `OMeetsBinom`. -/
theorem to_omeetsTail_lemma_10_1_of_p {pre : ι → List ℕ → σ → Assn}
    {post : ι → List ℕ → σ → ℕ → ℕ → ℕ → σ → Assn} {m₀ d₀ : ι → List ℕ → σ → ℕ}
    {lam : ι → List ℕ → σ → ℝ} (hp : 0 < (pEff : ℝ))
    (hlam : ∀ x args ds, lam x args ds / 100 ≤ (m₀ x args ds : ℝ))
    (hS : OMeetsBinom O w p f C pEff pre post m₀ d₀) :
    OMeetsTail O w p f ⟨pre, fun x args ds₀ v ds' => ⨆ m', ⨆ d', post x args ds₀ m' d' v ds'⟩
      (fun x args ds => (d₀ x args ds : ℝ) + (2 * (m₀ x args ds : ℝ) / (pEff : ℝ)) * (C : ℝ))
      (fun x args ds => lam x args ds / 100) :=
  (hS.to_omeetsTail hp).conseq (fun _ _ _ => Assn.le_mul_gc _) (fun _ _ _ _ _ => Assn.le_mul_gc _)
    (fun _ _ _ => le_rfl) hlam

/-- Transfer `OMeetsBinom` across oracles `O₁ → O₂` sharing `isPriv`, when `f` reaches no oracle
procedure of either `O₁` or `O₂`. Preserves `⌜ds' = ds₀⌝` in the postcondition. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    {pre : ι → List ℕ → Assn} {post : ι → List ℕ → ℕ → ℕ → ℕ → Assn}
    {m₀ d₀ : ι → List ℕ → ℕ}
    (hpriv : O₁.isPriv = O₂.isPriv)
    (hreach : ∀ g, p.Reaches f g → O₁.call g = none ∧ O₂.call g = none)
    (hS : OMeetsBinom O₁ w p f C pEff (fun x args _ => pre x args)
      (fun x args _ m' d' v _ => post x args m' d' v)
      (fun x args _ => m₀ x args) (fun x args _ => d₀ x args))
    (ds₁ : σ₁) :
    OMeetsBinom O₂ w p f C pEff (fun x args _ => pre x args)
      (fun x args ds₀ m' d' v ds' => ⌜ds' = ds₀⌝ * post x args m' d' v)
      (fun x args _ => m₀ x args) (fun x args _ => d₀ x args) := by
  have hf := hreach f .refl
  unfold OMeetsBinom at hS ⊢
  rw [hf.1] at hS
  rw [hf.2]
  obtain ⟨body, hproc, hbody⟩ := hS
  refine ⟨body, hproc, fun x args ds₂ => ?_⟩
  have hall : body.AllCalls p fun g => O₁.call g = none ∧ O₂.call g = none :=
    fun g hdir k hr => hreach k ((Program.Reaches.step .refl hproc hdir).trans hr)
  intro st ds' h hf' c hc hP hd hin hok hw
  obtain ⟨⟨hρ, rfl⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨W⟩ := hbody x args ds₁ st ds₁ h hf' c hc
    (Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre⟩) hd hin (hpriv ▸ hok) hw
  refine ⟨{ W with end_ok := fun ω N hdN => ?_ }⟩
  obtain ⟨o, st', _, cost, h', m', d', hr, hpos, hq, hd', hin', hok', hm, hcost⟩ := W.end_ok ω N hdN
  refine ⟨o, st', ds', cost, h', m', d', (hr.transfer (ds₂ := ds') hpriv hall).2,
    hpos, ?_, hd', hin', hpriv ▸ hok', hm, hcost⟩
  exact Assn.mul_le_mul_of_le (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq

/-- Private-region specialization: lift a `∀ isPriv, OMeetsBinom (Oracle.priv isPriv) ...` spec to
any oracle `O` when `f` reaches no oracle procedure of `O`, preserving `⌜ds' = ds₀⌝` in `post`. -/
theorem of_priv {pre : ι → List ℕ → Assn} {post : ι → List ℕ → ℕ → ℕ → ℕ → Assn}
    {m₀ d₀ : ι → List ℕ → ℕ}
    (hpriv : ∀ isPriv, OMeetsBinom (Oracle.priv isPriv) w p f C pEff
      (fun x args _ => pre x args) (fun x args _ m' d' v _ => post x args m' d' v)
      (fun x args _ => m₀ x args) (fun x args _ => d₀ x args))
    (hno : ∀ g, p.Reaches f g → O.call g = none) :
    OMeetsBinom O w p f C pEff (fun x args _ => pre x args)
      (fun x args ds₀ m' d' v ds' => ⌜ds' = ds₀⌝ * post x args m' d' v)
      (fun x args _ => m₀ x args) (fun x args _ => d₀ x args) :=
  transfer (O₁ := Oracle.priv O.isPriv) (O₂ := O) rfl
    (fun g hr => ⟨rfl, hno g hr⟩) (hpriv O.isPriv) ()

end OMeetsBinom

end Vizing
