module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2
public import Vizing.MSVA.Properties

/-!
# MSVA Input Sequences, Records, Termini, and Weights (Definition 6.2)

This file formalizes **Definition 6.2 of [BernshteynD23]** (`arxiv.tex:2862-2890`, in the
loopless multigraph form of [Dhawan24, Definition 4.7] and Appendix A):

* `orientedEdges G` and `orientedUncolored G φ`: the sets of oriented edges `(e, x)` with
  `e ∈ G.edges` (resp. `e ∈ G.uncolored φ`) and `x ∈ G.ends e`, of cardinality `2 * m`
  (resp. `2 * λ`).
* `val Δ ℓ z` and `wt Δ ℓ D`: the multigraph weight functions
  `val(1) = 2 Δ⁴`, `val(0) = 26 Δ⁹`, `val(z) = 140 ℓ Δ¹¹` (`z < 0`), and `wt(D) = ∏ᵢ val(dᵢ)`.
* `terminus G st`: the terminus `(End(C), vEnd(C))` of a running MSVA state `st`, shown under
  `MSVAInv` to coincide with `(Start(candF), vStart(candF))`.
* `allInputs G φ ℓ t`, `runningInputs G κ φ ℓ t` (`ℐ^(t)`), `recordOf` (`D(I)`), `terminusOf`
  (`τ(I)`), `runningInputsWith` (`ℐ^(t)(D, f, u)`), and `recordsWithSum` (`𝒟_s^(t)`).
* Prefix-composition lemmas `msvaLoop_append_singleton` and `msvaRun_append_singleton`, plus
  structural invariants of records (`length = t`, `d ≤ 1`, `sum = st.steps.length ∈ [0, t]`).
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Oriented edges and uncolored oriented edges -/

/-- All oriented edges `(e, x)` of `G` (`e ∈ G.edges`, `x ∈ G.ends e`). -/
def orientedEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) : Finset (E × V) :=
  G.edges.biUnion fun e => (G.ends e).toFinset.image fun x => (e, x)

/-- All oriented uncolored edges `(e, x)` of `G` under `φ` (`e ∈ G.uncolored φ`, `x ∈ G.ends e`). -/
def orientedUncolored [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (φ : E → Option ℕ) :
    Finset (E × V) :=
  (G.uncolored φ).biUnion fun e => (G.ends e).toFinset.image fun x => (e, x)

theorem mem_orientedEdges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {p : E × V} :
    p ∈ orientedEdges G ↔ p.1 ∈ G.edges ∧ p.2 ∈ G.ends p.1 := by
  simp only [orientedEdges, Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset]
  constructor
  · rintro ⟨e, he, x, hx, hpe⟩
    cases hpe
    exact ⟨he, hx⟩
  · rintro ⟨he, hx⟩
    exact ⟨p.1, he, p.2, hx, Prod.mk.eta⟩

theorem mem_orientedUncolored [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {φ : E → Option ℕ} {p : E × V} :
    p ∈ orientedUncolored G φ ↔ p.1 ∈ G.edges ∧ φ p.1 = none ∧ p.2 ∈ G.ends p.1 := by
  simp only [orientedUncolored, Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset,
    EdgeGraph.mem_uncolored]
  constructor
  · rintro ⟨e, ⟨he, hnone⟩, x, hx, hpe⟩
    cases hpe
    exact ⟨he, hnone, hx⟩
  · rintro ⟨he, hnone, hx⟩
    exact ⟨p.1, ⟨he, hnone⟩, p.2, hx, Prod.mk.eta⟩

theorem orientedUncolored_subset_orientedEdges [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (φ : E → Option ℕ) :
    orientedUncolored G φ ⊆ orientedEdges G := by
  intro p hp
  rw [mem_orientedUncolored] at hp
  exact mem_orientedEdges.mpr ⟨hp.1, hp.2.2⟩

theorem card_orientedEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) :
    (orientedEdges G).card = 2 * G.edges.card := by
  unfold orientedEdges
  rw [Finset.card_biUnion]
  · have hterm : ∀ e ∈ G.edges, ((G.ends e).toFinset.image fun x => (e, x)).card = 2 := by
      intro e he
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      exact Sym2.card_toFinset_of_not_isDiag (G.ends e) (G.loopless e he)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).1.symm

theorem card_orientedUncolored [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (φ : E → Option ℕ) :
    (orientedUncolored G φ).card = 2 * (G.uncolored φ).card := by
  unfold orientedUncolored
  rw [Finset.card_biUnion]
  · have hterm : ∀ e ∈ G.uncolored φ, ((G.ends e).toFinset.image fun x => (e, x)).card = 2 := by
      intro e he
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      exact Sym2.card_toFinset_of_not_isDiag (G.ends e)
        (G.loopless e (EdgeGraph.mem_uncolored.mp he).1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).1.symm

/-! ### Weights `val` and `wt` (Definition 6.2, multigraph constants for `κ = Δ + μ ≤ 2 Δ`) -/

/-- Step weight `val(z)` for the multigraph entropy-compression bound (`κ ≤ 2 Δ`):
`val(1) = 2 Δ⁴`, `val(0) = 26 Δ⁹`, and `val(z) = 140 ℓ Δ¹¹` for `z < 0`. -/
def val (Δ ℓ : ℕ) (z : ℤ) : ℕ :=
  if z = 1 then 2 * Δ ^ 4
  else if z = 0 then 26 * Δ ^ 9
  else 140 * ℓ * Δ ^ 11

/-- Record weight `wt(D) = ∏ᵢ val(dᵢ)` (Definition 6.2 of [BernshteynD23]). -/
def wt (Δ ℓ : ℕ) (D : List ℤ) : ℕ :=
  (D.map (val Δ ℓ)).prod

@[simp] theorem wt_nil (Δ ℓ : ℕ) : wt Δ ℓ [] = 1 := rfl

@[simp] theorem wt_cons (Δ ℓ : ℕ) (d : ℤ) (D : List ℤ) :
    wt Δ ℓ (d :: D) = val Δ ℓ d * wt Δ ℓ D := by
  simp [wt]

theorem wt_append (Δ ℓ : ℕ) (D₁ D₂ : List ℤ) :
    wt Δ ℓ (D₁ ++ D₂) = wt Δ ℓ D₁ * wt Δ ℓ D₂ := by
  simp [wt, List.map_append, List.prod_append]

theorem wt_append_singleton (Δ ℓ : ℕ) (D : List ℤ) (d : ℤ) :
    wt Δ ℓ (D ++ [d]) = wt Δ ℓ D * val Δ ℓ d := by
  simp [wt]

/-! ### Terminus of an MSVA state -/

/-- The terminus `τ(st) = (End(C), vEnd(C))` of a running MSVA state `st`.
Under `MSVAInv`, `End(C) = Start(st.candF)` and `vEnd(C) = vStart(st.candF)` (the endpoint of
`Start(st.candF)` distinct from `st.candPivot`), covering both `st.steps = []` (`C = [e]`,
`vEnd(C) ≠ x`) and `st.steps ≠ []`. -/
def terminus [DecidableEq V] (G : EdgeGraph V E) (st : MSVAState V E) : E × V :=
  match st.candF with
  | [] => (st.startEdge, st.candPivot)
  | f :: _ =>
      if h : st.candPivot ∈ G.ends f then (f, G.otherEnd h)
      else (f, st.candPivot)

theorem terminus_eq_of_isFan [DecidableEq V] {G : EdgeGraph V E} {st : MSVAState V E}
    (hF : IsFan G st.candPivot st.candF) :
    terminus G st = (chainStart st.candF hF.1.nonempty, fanVStart G st.candPivot st.candF hF) := by
  rcases st with ⟨se, steps, candF, candPivot, candP, candA, candB, psi, visV, visE, sc⟩
  cases candF with
  | nil => exact absurd rfl hF.1.nonempty
  | cons f rest =>
    have hf : candPivot ∈ G.ends f := hF.2 f List.mem_cons_self
    simp only [terminus, hf, ↓reduceDIte, chainStart, fanVStart]
    rfl

theorem terminus_eq_of_inv [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) :
    let hF := hinv.hcand.hF
    terminus G st = (chainStart st.candF hF.1.nonempty, fanVStart G st.candPivot st.candF hF) ∧
      (terminus G st).1 = chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) ∧
      (terminus G st).1 ∈ G.edges ∧
      (terminus G st).2 ∈ G.ends (terminus G st).1 ∧
      G.ends (terminus G st).1 = s(st.candPivot, (terminus G st).2) := by
  intro hF
  have hteq := terminus_eq_of_isFan hF
  refine ⟨hteq, ?_, ?_, ?_, ?_⟩
  · rw [hteq]; exact hinv.hcand.hstart
  · rw [hteq]; exact hF.1.edges_mem _ (chainStart_mem hF.1.nonempty)
  · rw [hteq]; exact G.otherEnd_mem _
  · rw [hteq]; exact (G.otherEnd_spec _).symm

theorem terminus_mem_orientedEdges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) :
    terminus G st ∈ orientedEdges G := by
  obtain ⟨_, _, he, hv, _⟩ := terminus_eq_of_inv hinv
  exact mem_orientedEdges.mpr ⟨he, hv⟩

theorem terminus_msvaInit [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    terminus G (msvaInit G κ φ e x hx ℓ) = (e, G.otherEnd hx) := by
  have hinv := lemma_5_6_init hφ hκ hμ he hnone hx hℓ
  obtain ⟨hteq, h1, _, _, hends⟩ := terminus_eq_of_inv hinv
  have heq1 : (terminus G (msvaInit G κ φ e x hx ℓ)).1 = e := by
    simpa [msvaInit, chainOfSteps, chainEnd] using h1
  have hpiv : (msvaInit G κ φ e x hx ℓ).candPivot = x := rfl
  rw [heq1, hpiv] at hends
  have h2 : (terminus G (msvaInit G κ φ e x hx ℓ)).2 = G.otherEnd hx := by
    have hs := hends.symm.trans (G.otherEnd_spec hx).symm
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h⟩ | ⟨h1', h2'⟩
    · exact h
    · exact (G.loopless e he (by rw [(G.otherEnd_spec hx).symm, ← h1']; simp)).elim
  exact Prod.ext heq1 h2

/-! ### Prefix-composition lemmas for `msvaLoop` and `msvaRun` -/

theorem msvaLoop_acc_shift [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ ℓ : ℕ)
    (st : MSVAState V E) (ls : List ℕ) (acc : List ℤ) :
    match msvaLoop G κ ℓ st ls [] with
    | .done C ds steps => msvaLoop G κ ℓ st ls acc = .done C (acc.reverse ++ ds) steps
    | .running st' ds => msvaLoop G κ ℓ st ls acc = .running st' (acc.reverse ++ ds)
    | .fail ds steps => msvaLoop G κ ℓ st ls acc = .fail (acc.reverse ++ ds) steps := by
  induction ls generalizing st acc with
  | nil => simp [msvaLoop]
  | cons a rest ih =>
    simp only [msvaLoop]
    cases hstep : msvaStep G κ ℓ st a with
    | done C steps => simp
    | fail steps => simp
    | cont st' d hit =>
      dsimp only
      have h1 := ih st' [d]
      have h2 := ih st' (d :: acc)
      cases hres : msvaLoop G κ ℓ st' rest [] with
      | done C ds steps =>
        rw [hres] at h1 h2
        rw [h1, h2]
        simp [List.reverse_cons, List.append_assoc]
      | running st'' ds =>
        rw [hres] at h1 h2
        rw [h1, h2]
        simp [List.reverse_cons, List.append_assoc]
      | fail ds steps =>
        rw [hres] at h1 h2
        rw [h1, h2]
        simp [List.reverse_cons, List.append_assoc]

theorem msvaLoop_append [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ ℓ : ℕ)
    (st : MSVAState V E) (ls₁ ls₂ : List ℕ) :
    msvaLoop G κ ℓ st (ls₁ ++ ls₂) [] =
      match msvaLoop G κ ℓ st ls₁ [] with
      | .done C ds steps => .done C ds steps
      | .fail ds steps => .fail ds steps
      | .running st₁ ds₁ =>
          match msvaLoop G κ ℓ st₁ ls₂ [] with
          | .done C ds₂ steps => .done C (ds₁ ++ ds₂) steps
          | .running st₂ ds₂ => .running st₂ (ds₁ ++ ds₂)
          | .fail ds₂ steps => .fail (ds₁ ++ ds₂) steps := by
  induction ls₁ generalizing st with
  | nil =>
    simp only [List.nil_append, msvaLoop, List.reverse_nil]
    cases msvaLoop G κ ℓ st ls₂ [] <;> simp
  | cons a rest ih =>
    simp only [List.cons_append, msvaLoop]
    cases hstep : msvaStep G κ ℓ st a with
    | done C steps => simp
    | fail steps => simp
    | cont st' d hit =>
      have hshift_all := msvaLoop_acc_shift G κ ℓ st' (rest ++ ls₂) [d]
      have hshift_1 := msvaLoop_acc_shift G κ ℓ st' rest [d]
      rw [ih st'] at hshift_all
      cases h1 : msvaLoop G κ ℓ st' rest [] with
      | done C ds steps =>
        rw [h1] at hshift_all hshift_1
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hshift_all hshift_1
        dsimp only
        rw [hshift_all, hshift_1]
      | fail ds steps =>
        rw [h1] at hshift_all hshift_1
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hshift_all hshift_1
        dsimp only
        rw [hshift_all, hshift_1]
      | running st₁ ds₁ =>
        rw [h1] at hshift_all hshift_1
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hshift_all hshift_1
        dsimp only
        rw [hshift_1]
        dsimp only
        cases h2 : msvaLoop G κ ℓ st₁ ls₂ [] with
        | done C ds₂ steps =>
          rw [h2] at hshift_all
          simpa [List.append_assoc] using hshift_all
        | running st₂ ds₂ =>
          rw [h2] at hshift_all
          simpa [List.append_assoc] using hshift_all
        | fail ds₂ steps =>
          rw [h2] at hshift_all
          simpa [List.append_assoc] using hshift_all

theorem msvaRun_append_singleton_running_iff [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ)
    (e : E) (x : V) (hx : x ∈ G.ends e) (ℓ : ℕ) (ls : List ℕ) (a : ℕ)
    (st' : MSVAState V E) (ds' : List ℤ) :
    msvaRun G κ φ e x hx ℓ (ls ++ [a]) = .running st' ds' ↔
      ∃ st ds d hit,
        msvaRun G κ φ e x hx ℓ ls = .running st ds ∧
        msvaStep G κ ℓ st a = .cont st' d hit ∧
        ds' = ds ++ [d] := by
  unfold msvaRun
  rw [msvaLoop_append]
  cases h1 : msvaLoop G κ ℓ (msvaInit G κ φ e x hx ℓ) ls [] with
  | done C ds steps => simp
  | fail ds steps => simp
  | running st ds =>
    simp only [msvaLoop]
    cases hstep : msvaStep G κ ℓ st a with
    | done C steps => simp [hstep]
    | fail steps => simp [hstep]
    | cont st₁ d hit =>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        MSVARunResult.running.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨st, ds, d, hit, ⟨rfl, rfl⟩, hstep, rfl⟩
      · rintro ⟨st₂, ds₂, d₂, hit₂, ⟨rfl, rfl⟩, hst2, rfl⟩
        rw [hstep] at hst2
        injection hst2 with h1' h2' _
        exact ⟨h1', by rw [h2']⟩

theorem msvaStep_cont_delta_le_one [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ ℓ ℓ' : ℕ} {st st' : MSVAState V E} {d : ℤ}
    {hit : Option (Intersection V E)}
    (hstep : msvaStep G κ ℓ st ℓ' = .cont st' d hit) :
    d ≤ 1 ∧ (st'.steps.length : ℤ) = (st.steps.length : ℤ) + d := by
  unfold msvaStep at hstep
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep; simp at hstep
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hstep
    dsimp only at hstep
    by_cases hu : ((walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
        G.ends ((st.candP.take ℓ').getLastD st.startEdge)
    · rw [dite_eq_left_of_eq_true (eq_true hu)] at hstep
      set β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
      set α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
      cases hscan : scanIntersection G _ _ _ _ _ with
      | some h =>
        rw [hscan] at hstep; dsimp only at hstep
        by_cases hj : h.stepIdx < (st.steps ++ [StepRecord.mk st.candF st.candPivot (st.candP.take ℓ')
            st.candP ℓ' st.candAlpha st.candBeta]).length
        · rw [dite_eq_left_of_eq_true (eq_true hj)] at hstep
          injection hstep with hst_eq hd_eq _
          subst hst_eq; subst hd_eq
          have hjle : h.stepIdx ≤ st.steps.length := by
            simp only [List.length_append, List.length_singleton] at hj; omega
          refine ⟨by omega, ?_⟩
          simp only [List.length_take, List.length_append, List.length_singleton]
          omega
        · rw [dite_eq_right_of_eq_false (eq_false hj)] at hstep; simp at hstep
      | none =>
        rw [hscan] at hstep; dsimp only at hstep
        split_ifs at hstep
        injection hstep with hst_eq hd_eq _
        subst hst_eq; subst hd_eq
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        exact ⟨le_rfl, trivial⟩
    · rw [dite_eq_right_of_eq_false (eq_false hu)] at hstep; simp at hstep

theorem msvaRun_running_record_props [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    {e : E} {x : V} {hx : x ∈ G.ends e} {ℓ : ℕ} {ls : List ℕ}
    {st : MSVAState V E} {ds : List ℤ}
    (hrun : msvaRun G κ φ e x hx ℓ ls = .running st ds) :
    ds.length = ls.length ∧
      (∀ d ∈ ds, d ≤ 1) ∧
      ds.sum = (st.steps.length : ℤ) ∧
      st.steps.length ≤ ls.length := by
  induction ls using List.reverseRecOn generalizing st ds with
  | nil =>
    simp only [msvaRun, msvaLoop, List.reverse_nil, MSVARunResult.running.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp [msvaInit]
  | append_singleton ls a ih =>
    rw [msvaRun_append_singleton_running_iff] at hrun
    obtain ⟨st₀, ds₀, d, hit, hrun₀, hstep, rfl⟩ := hrun
    obtain ⟨hlen, hle1, hsum, hst_le⟩ := ih hrun₀
    obtain ⟨hd_le, hlen_step⟩ := msvaStep_cont_delta_le_one hstep
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · intro x' hx'
      rcases List.mem_append.mp hx' with h1 | h2
      · exact hle1 x' h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hd_le
    · rw [List.sum_append, List.sum_singleton, hsum, hlen_step]
    · simp only [List.length_append, List.length_singleton]; omega

/-! ### Input sequences `ℐ^(t)`, records `D(I)`, termini `τ(I)`, and `𝒟_s^(t)` (Definition 6.2) -/

/-- All valid length-`t` input sequences `(e, x, ℓ₁, …, ℓₜ)` with `e ∈ G.uncolored φ`,
`x ∈ G.ends e`, and each `ℓᵢ ∈ [ℓ, 2ℓ)`. Its cardinality is `2 * λ * ℓ ^ t`. -/
def allInputs [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (φ : E → Option ℕ)
    (ℓ t : ℕ) : Finset ((E × V) × (Fin t → ℕ)) :=
  (orientedUncolored G φ) ×ˢ Fintype.piFinset (fun _ : Fin t => Finset.Ico ℓ (2 * ℓ))

theorem mem_allInputs [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {φ : E → Option ℕ}
    {ℓ t : ℕ} {I : (E × V) × (Fin t → ℕ)} :
    I ∈ allInputs G φ ℓ t ↔
      I.1.1 ∈ G.edges ∧ φ I.1.1 = none ∧ I.1.2 ∈ G.ends I.1.1 ∧
      ∀ i : Fin t, ℓ ≤ I.2 i ∧ I.2 i < 2 * ℓ := by
  simp only [allInputs, Finset.mem_product, mem_orientedUncolored, Fintype.mem_piFinset,
    Finset.mem_Ico, and_assoc]

theorem card_allInputs [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (φ : E → Option ℕ)
    (ℓ t : ℕ) :
    (allInputs G φ ℓ t).card = 2 * (G.uncolored φ).card * ℓ ^ t := by
  rw [allInputs, Finset.card_product, card_orientedUncolored, Fintype.card_piFinset]
  simp only [Nat.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : 2 * ℓ - ℓ = ℓ := by omega
  rw [hsub]

/-- Helper executing `msvaRun` on an arbitrary tuple `I : (E × V) × (Fin t → ℕ)`.
Returns `none` if `I.1.2 ∉ G.ends I.1.1`, and `some (msvaRun ...)` otherwise. -/
noncomputable def runOnInput [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ)
    (I : (E × V) × (Fin t → ℕ)) : Option (MSVARunResult V E) :=
  if hx : I.1.2 ∈ G.ends I.1.1 then
    some (msvaRun G κ φ I.1.1 I.1.2 hx ℓ (List.ofFn I.2))
  else
    none

/-- **Definition 6.2 of [BernshteynD23] (`ℐ^(t)`)**: the set of all input sequences
`I = (e, x, ℓ₁, …, ℓₜ)` (`e ∈ G.uncolored φ`, `x ∈ G.ends e`, `ℓᵢ ∈ [ℓ, 2ℓ)`) on which MSVA
does not terminate within the first `t` iterations of its `while` loop. -/
noncomputable def runningInputs [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ) :
    Finset ((E × V) × (Fin t → ℕ)) :=
  @Finset.filter _ (fun I => ∃ st ds, runOnInput G κ φ ℓ t I = some (.running st ds))
    (Classical.decPred _) (allInputs G φ ℓ t)

theorem mem_runningInputs [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {ℓ t : ℕ} {I : (E × V) × (Fin t → ℕ)} :
    I ∈ runningInputs G κ φ ℓ t ↔
      I.1.1 ∈ G.edges ∧ φ I.1.1 = none ∧
      ∃ hx : I.1.2 ∈ G.ends I.1.1,
        (∀ i : Fin t, ℓ ≤ I.2 i ∧ I.2 i < 2 * ℓ) ∧
        ∃ st ds, msvaRun G κ φ I.1.1 I.1.2 hx ℓ (List.ofFn I.2) = .running st ds := by
  unfold runningInputs
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_allInputs]
  unfold runOnInput
  constructor
  · rintro ⟨⟨he, hnone, hx, hls⟩, st, ds, hrun⟩
    rw [dite_eq_left_of_eq_true (eq_true hx)] at hrun
    exact ⟨he, hnone, hx, hls, st, ds, Option.some.inj hrun⟩
  · rintro ⟨he, hnone, hx, hls, st, ds, hrun⟩
    refine ⟨⟨he, hnone, hx, hls⟩, st, ds, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hx), hrun]

/-- **Definition 6.2 of [BernshteynD23] (`D(I)`)**: the record `(d₁, …, dₜ) ∈ ℤᵗ` of an input
sequence `I`, equal to `[]` if `I ∉ ℐ^(t)`. -/
noncomputable def recordOf [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ)
    (I : (E × V) × (Fin t → ℕ)) : List ℤ :=
  match runOnInput G κ φ ℓ t I with
  | some (.running _ ds) => ds
  | _ => []

/-- **Definition 6.2 of [BernshteynD23] (`τ(I)`)**: the terminus `(End(C), vEnd(C))` of an input
sequence `I`, equal to `I.1` if `I ∉ ℐ^(t)`. -/
noncomputable def terminusOf [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ)
    (I : (E × V) × (Fin t → ℕ)) : E × V :=
  match runOnInput G κ φ ℓ t I with
  | some (.running st _) => terminus G st
  | _ => I.1

theorem recordOf_eq_of_running [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ t : ℕ}
    {I : (E × V) × (Fin t → ℕ)} {hx : I.1.2 ∈ G.ends I.1.1}
    {st : MSVAState V E} {ds : List ℤ}
    (hrun : msvaRun G κ φ I.1.1 I.1.2 hx ℓ (List.ofFn I.2) = .running st ds) :
    recordOf G κ φ ℓ t I = ds := by
  simp [recordOf, runOnInput, hx, hrun]

theorem terminusOf_eq_of_running [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ t : ℕ}
    {I : (E × V) × (Fin t → ℕ)} {hx : I.1.2 ∈ G.ends I.1.1}
    {st : MSVAState V E} {ds : List ℤ}
    (hrun : msvaRun G κ φ I.1.1 I.1.2 hx ℓ (List.ofFn I.2) = .running st ds) :
    terminusOf G κ φ ℓ t I = terminus G st := by
  simp [terminusOf, runOnInput, hx, hrun]

/-- **Definition 6.2 of [BernshteynD23] (`ℐ^(t)(D, f, u)`)**: the subset of `ℐ^(t)` consisting of
input sequences with record `D` and terminus `(f, u)`. -/
noncomputable def runningInputsWith [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ)
    (D : List ℤ) (f : E) (u : V) : Finset ((E × V) × (Fin t → ℕ)) :=
  (runningInputs G κ φ ℓ t).filter fun I =>
    recordOf G κ φ ℓ t I = D ∧ terminusOf G κ φ ℓ t I = (f, u)

/-- The set `𝒟^(t)` of all records arising from `ℐ^(t)`. -/
noncomputable def records [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t : ℕ) : Finset (List ℤ) :=
  (runningInputs G κ φ ℓ t).image (recordOf G κ φ ℓ t)

/-- The set `𝒟_s^(t)` of all records `D ∈ 𝒟^(t)` with `∑ dᵢ = s`. -/
noncomputable def recordsWithSum [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (ℓ t s : ℕ) : Finset (List ℤ) :=
  (records G κ φ ℓ t).filter fun D => D.sum = (s : ℤ)

theorem mem_recordsWithSum_props [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {ℓ t s : ℕ} {D : List ℤ}
    (hD : D ∈ recordsWithSum G κ φ ℓ t s) :
    D.length = t ∧ (∀ d ∈ D, d ≤ 1) ∧ D.sum = (s : ℤ) ∧ s ≤ t := by
  simp only [recordsWithSum, records, Finset.mem_filter, Finset.mem_image] at hD
  obtain ⟨⟨I, hI, rfl⟩, hsum⟩ := hD
  obtain ⟨_, _, hx, _, st, ds, hrun⟩ := mem_runningInputs.mp hI
  rw [recordOf_eq_of_running hrun] at hsum ⊢
  obtain ⟨hlen, hle1, hsum_st, hst_le⟩ := msvaRun_running_record_props hrun
  simp only [List.length_ofFn] at hlen hst_le
  refine ⟨hlen, hle1, hsum, ?_⟩
  omega

/-- For every `I ∈ ℐ^(t)`, its record sum lies in `{0, …, t}` and its terminus is in
`orientedEdges G`. -/
theorem runningInputs_record_and_terminus [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ) (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) {I : (E × V) × (Fin t → ℕ)}
    (hI : I ∈ runningInputs G κ φ ℓ t) :
    ∃ s ≤ t,
      recordOf G κ φ ℓ t I ∈ recordsWithSum G κ φ ℓ t s ∧
      terminusOf G κ φ ℓ t I ∈ orientedEdges G := by
  obtain ⟨he, hnone, hx, hls, st, ds, hrun⟩ := mem_runningInputs.mp hI
  have hinv_match := lemma_5_6_run hφ hκ hμ he hnone hx hℓ (ls := List.ofFn I.2) (by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hls i)
  rw [hrun] at hinv_match
  obtain ⟨hlen, _, hsum, hst_le⟩ := msvaRun_running_record_props hrun
  simp only [List.length_ofFn] at hlen hst_le
  refine ⟨st.steps.length, hst_le, ?_, ?_⟩
  · simp only [recordsWithSum, records, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨I, hI, rfl⟩, ?_⟩
    rw [recordOf_eq_of_running hrun, hsum]
  · rw [terminusOf_eq_of_running hrun]
    exact terminus_mem_orientedEdges hinv_match

end Vizing.MSVA
