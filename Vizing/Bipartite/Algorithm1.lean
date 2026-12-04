module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Vizing.Bipartite.Flip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`BipartiteExtension`) as a Lean model (Section 3)

This file formalizes Algorithm 1 (`BipartiteExtension`, `bipartite.tex` Lines 77–127) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), line by line as a Lean model:

* State `BipExtState` holding `χ`, `Φ`, `C`, and the two least common colors `α, β ∈ [Δ]`.
* Popular edges (`Popular`): an edge `e = (u, v)` with `α ∈ miss_χ(u)` and `β ∈ miss_χ(v)`.
* One iteration of the **while** loop (`whileStep`, Lines 85–107), taking the sampled edge `e ∈ U`
  as an argument, classifying `e` as Type I / Type II / Type III (Lemma 3.6), and counting its
  steps (`1` for Type I and Type II, `1 + |P_u| + |P_v|` for Type III).
* Multi-step execution of the **while** loop (`whileRun`) and its exact average step count over
  uniform draws from `U` (`whileExpCost`), together with the bridge `whileExpCost_eq_avg`.
* The **for** loop (`forLoopStep`, `forLoopRun`, Lines 109–125), tracking the newly colored subset
  of `Φ` and its data-structure step count.
* Full single-run execution `bipartiteExtensionRun`.
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-! ### State, popularity, and arbitrary-choice parameters -/

/-- State of the **while** loop of Algorithm 1 (`BipartiteExtension`, Section 3):
the current partial `Δ`-edge coloring `χ`, the set `Φ ⊆ U` of popular edges, the set `C ⊆ U` of
edges colored during the loop, and the two least common colors `α, β ∈ [Δ]`. -/
structure BipExtState (E : Type*) where
  χ : E → Option ℕ
  Φ : Finset E
  C : Finset E
  α : ℕ
  β : ℕ

/-- An edge `e` is **popular** under `χ` with respect to `(α, β)` (Section 3, Step 3) if its two
endpoints `u, v` satisfy `α ∈ miss_χ(u)` and `β ∈ miss_χ(v)` (in some order). -/
def Popular [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) (χ : E → Option ℕ) (α β : ℕ) (e : E) :
    Prop :=
  ∃ u v : V, G.ends e = s(u, v) ∧ α ∈ G.miss Δ χ u ∧ β ∈ G.miss Δ χ v

/-- Arbitrary deterministic choices made inside Algorithm 1:
* `orient` picks an ordering `(u, v)` of the endpoints of each edge `e ∈ G.edges`,
* `pickMiss` picks an arbitrary missing color `c ∈ miss_χ(u)` (Line 90) when `miss_χ(u)` is
  nonempty, and
* `pickPhi` picks the next edge from a nonempty `Φ'` in the **for** loop (Line 110). -/
structure BipExtChoices [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) where
  orient : E → V × V
  orient_spec : ∀ e ∈ G.edges, G.ends e = s((orient e).1, (orient e).2)
  pickMiss : (E → Option ℕ) → V → ℕ
  pickMiss_mem : ∀ χ u, (G.miss Δ χ u).Nonempty → pickMiss χ u ∈ G.miss Δ χ u
  pickPhi : (S : Finset E) → S.Nonempty → E
  pickPhi_mem : ∀ S hS, pickPhi S hS ∈ S

/-- For every graph `G` and `Δ`, a valid `BipExtChoices G Δ` exists. -/
theorem exists_bipExtChoices [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) :
    Nonempty (BipExtChoices G Δ) := by
  classical
  have horient : ∀ e : E, ∃ p : V × V, e ∈ G.edges → G.ends e = s(p.1, p.2) := by
    intro e
    refine Sym2.ind (fun u v => ⟨(u, v), fun _ => rfl⟩) (G.ends e)
  refine ⟨{
    orient := fun e => (horient e).choose
    orient_spec := fun e he => (horient e).choose_spec he
    pickMiss := fun χ u => if h : (G.miss Δ χ u).Nonempty then h.choose else 0
    pickMiss_mem := fun χ u h => by simp only [h, ↓reduceDIte]; exact h.choose_spec
    pickPhi := fun S hS => hS.choose
    pickPhi_mem := fun S hS => hS.choose_spec
  }⟩

/-! ### While-loop condition and target -/

/-- Exact integer form of the **while**-loop guard `|Φ| + |C| < λ / (10Δ)` (Line 84). -/
abbrev whileCond (U : Finset E) (Δ : ℕ) (st : BipExtState E) : Prop :=
  10 * Δ * (st.Φ.card + st.C.card) < U.card

/-- The exact integer number of successful iterations required before the **while** loop exits:
`⌈λ / (10Δ)⌉ = (λ + 10Δ - 1) / (10Δ)` (for `Δ ≥ 1`). -/
def whileTarget (lam Δ : ℕ) : ℕ :=
  (lam + 10 * Δ - 1) / (10 * Δ)

theorem lt_whileTarget_iff {lam Δ k : ℕ} (hΔ : 1 ≤ Δ) :
    k < whileTarget lam Δ ↔ 10 * Δ * k < lam := by
  unfold whileTarget
  have hpos : 0 < 10 * Δ := by omega
  by_cases hlam : lam = 0
  · subst hlam
    have h0 : (0 + 10 * Δ - 1) / (10 * Δ) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    omega
  · constructor
    · intro hk
      have h1 : k + 1 ≤ (lam + 10 * Δ - 1) / (10 * Δ) := hk
      have h2 := Nat.mul_le_mul_left (10 * Δ) h1
      have h3 := Nat.mul_div_le (lam + 10 * Δ - 1) (10 * Δ)
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    · intro hk
      have h1 : 10 * Δ * (k + 1) ≤ lam + 10 * Δ - 1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 := Nat.div_le_div_right (c := 10 * Δ) h1
      rw [Nat.mul_div_cancel_left (k + 1) hpos] at h2
      omega

theorem whileCond_iff_lt_whileTarget {U : Finset E} {Δ : ℕ} (hΔ : 1 ≤ Δ) (st : BipExtState E) :
    whileCond U Δ st ↔ st.Φ.card + st.C.card < whileTarget U.card Δ :=
  (lt_whileTarget_iff hΔ).symm

theorem whileTarget_pos {lam Δ : ℕ} (hΔ : 1 ≤ Δ) (hlam : 1 ≤ lam) :
    1 ≤ whileTarget lam Δ := by
  have h : 0 < whileTarget lam Δ := (lt_whileTarget_iff hΔ).mpr (by omega)
  omega

theorem whileTarget_eq_one_of_lt {lam Δ : ℕ} (hΔ : 1 ≤ Δ) (hlam : 1 ≤ lam) (hlt : lam ≤ 10 * Δ) :
    whileTarget lam Δ = 1 := by
  have hge : 1 ≤ whileTarget lam Δ := whileTarget_pos hΔ hlam
  have hnot : ¬ (1 < whileTarget lam Δ) := by
    rw [lt_whileTarget_iff hΔ]; omega
  omega

theorem mul_whileTarget_le {lam Δ : ℕ} (hΔ : 1 ≤ Δ) (hge : 10 * Δ ≤ lam) :
    5 * Δ * whileTarget lam Δ ≤ lam := by
  have hpos : 1 ≤ whileTarget lam Δ := whileTarget_pos hΔ (by omega : 1 ≤ lam)
  have hlt : 10 * Δ * (whileTarget lam Δ - 1) < lam :=
    (lt_whileTarget_iff hΔ).mp (by omega)
  have hmul : 10 * Δ * whileTarget lam Δ = 10 * Δ * (whileTarget lam Δ - 1) + 10 * Δ := by
    have : whileTarget lam Δ = (whileTarget lam Δ - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
  have h5 : 10 * Δ * whileTarget lam Δ = 2 * (5 * Δ * whileTarget lam Δ) := by ring
  omega

/-! ### One iteration of the while loop (Algorithm 1, Lines 85–107) -/

/-- The classification of edges `e ∈ U` in an iteration of the **while** loop (Lemma 3.6):
* `typeI`: `e ∈ Φ ∪ C` (exits at Line 88),
* `typeII`: `e ∉ Φ ∪ C` and `c_u = c_v` (colors `e` and exits at Line 93),
* `typeIII`: `e ∉ Φ ∪ C` and `c_u ≠ c_v` (constructs `P_u, P_v` at Lines 98–99). -/
inductive EdgeType
  | typeI
  | typeII
  | typeIII
  deriving DecidableEq, Repr

/-- Output of a single iteration of the **while** loop of Algorithm 1. -/
structure WhileStepOut (E : Type*) where
  state : BipExtState E
  succeeded : Bool
  edgeType : EdgeType
  steps : ℕ

/-- The orientation `(u, v)` and chosen missing colors `(c_u, c_v)` of edge `e` after the
conditional swap on Line 95–97 (`if c_u = β or c_v = α then swap (u, v)`). -/
def orientedAfterSwap [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ)
    (st : BipExtState E) (e : E) : V × V × ℕ × ℕ :=
  let u₀ := (ch.orient e).1
  let v₀ := (ch.orient e).2
  let cu₀ := ch.pickMiss st.χ u₀
  let cv₀ := ch.pickMiss st.χ v₀
  if cu₀ = st.β ∨ cv₀ = st.α then
    (v₀, u₀, cv₀, cu₀)
  else
    (u₀, v₀, cu₀, cv₀)

/-- Characteristic `{c_u, α}`-alternating path `P_u` starting at `u` (Line 98). -/
noncomputable def charPathU [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ)
    (st : BipExtState E) (e : E) : List E :=
  let x := orientedAfterSwap G Δ ch st e
  G.maxAltPath Δ st.χ x.2.2.1 st.α x.1

/-- Ending vertex of `P_u` (Line 98). -/
noncomputable def charEndU [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ)
    (st : BipExtState E) (e : E) : V :=
  let x := orientedAfterSwap G Δ ch st e
  G.maxAltPathEnd Δ st.χ x.2.2.1 st.α x.1

/-- Characteristic `{c_v, β}`-alternating path `P_v` starting at `v` (Line 99). -/
noncomputable def charPathV [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ)
    (st : BipExtState E) (e : E) : List E :=
  let x := orientedAfterSwap G Δ ch st e
  G.maxAltPath Δ st.χ x.2.2.2 st.β x.2.1

/-- Ending vertex of `P_v` (Line 99). -/
noncomputable def charEndV [DecidableEq V] (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ)
    (st : BipExtState E) (e : E) : V :=
  let x := orientedAfterSwap G Δ ch st e
  G.maxAltPathEnd Δ st.χ x.2.2.2 st.β x.2.1

/-- **One iteration of the while loop of Algorithm 1** (`bipartite.tex`, Lines 85–107), given the
sampled edge `e ∈ U`. -/
noncomputable def whileStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (st : BipExtState E) (e : E) : WhileStepOut E := by
  classical
  -- Lines 86–88: if `(u, v) ∈ Φ ∪ C`, the iteration FAILS (Type I).
  exact if e ∈ st.Φ ∪ st.C then
    ⟨st, false, .typeI, 1⟩
  else
    let u₀ := (ch.orient e).1
    let v₀ := (ch.orient e).2
    let cu₀ := ch.pickMiss st.χ u₀
    let cv₀ := ch.pickMiss st.χ v₀
    -- Lines 91–93: if `c_u = c_v`, color `e` with `c_u` and add `e` to `C` (Type II).
    if cu₀ = cv₀ then
      ⟨{ st with χ := Function.update st.χ e (some cu₀), C := insert e st.C }, true, .typeII, 1⟩
    else
      -- Lines 95–99: orient `(u, v)` so `c_u ≠ β, c_v ≠ α`, form `P_u` and `P_v` (Type III).
      let x := orientedAfterSwap G Δ ch st e
      let cu := x.2.2.1
      let cv := x.2.2.2
      let Pu := charPathU G Δ ch st e
      let endU := charEndU G Δ ch st e
      let Pv := charPathV G Δ ch st e
      let endV := charEndV G Δ ch st e
      let cost := 1 + Pu.length + Pv.length
      -- Lines 100–103: if `P_u` or `P_v` ends at a vertex incident on `Φ \ {e}`, FAIL.
      if (∃ e' ∈ st.Φ.erase e, endU ∈ G.ends e') ∨ (∃ e' ∈ st.Φ.erase e, endV ∈ G.ends e') then
        ⟨st, false, .typeIII, cost⟩
      else
        -- Lines 105–106: flip `P_u` and `P_v` and add `e` to `Φ`.
        let χ₁ := flipPath st.χ cu st.α Pu
        let χ₂ := flipPath χ₁ cv st.β Pv
        ⟨{ st with χ := χ₂, Φ := insert e st.Φ }, true, .typeIII, cost⟩

/-- Initial state after Lines 82–83 of Algorithm 1. -/
def initState (χ₀ : E → Option ℕ) (α β : ℕ) : BipExtState E :=
  { χ := χ₀, Φ := ∅, C := ∅, α := α, β := β }

/-- Good edges in `U` at state `st`: those for which `whileStep` succeeds (Lemma 3.5). -/
noncomputable def goodEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) (st : BipExtState E) : Finset E :=
  U.filter fun e => (whileStep G Δ ch st e).succeeded = true

/-- Bad edges in `U` at state `st`: those for which `whileStep` fails (Lemma 3.5). -/
noncomputable def badEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) (st : BipExtState E) : Finset E :=
  U.filter fun e => (whileStep G Δ ch st e).succeeded = false

/-- Edges of a given `EdgeType` in `U` at state `st` (Lemma 3.6). -/
noncomputable def edgesOfType [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) (st : BipExtState E) (ty : EdgeType) : Finset E :=
  U.filter fun e => (whileStep G Δ ch st e).edgeType = ty

theorem whileStep_steps_pos [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (st : BipExtState E) (e : E) :
    1 ≤ (whileStep G Δ ch st e).steps := by
  classical
  unfold whileStep
  dsimp only
  split_ifs <;> dsimp only <;> omega

theorem whileStep_failed_state [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (st : BipExtState E) (e : E)
    (hfail : (whileStep G Δ ch st e).succeeded = false) :
    (whileStep G Δ ch st e).state = st := by
  classical
  unfold whileStep at hfail ⊢
  dsimp only at hfail ⊢
  split_ifs at hfail ⊢ <;> simp_all

/-! ### Multi-step execution of the while loop and expected step count -/

/-- Run at most `t` iterations of the **while** loop of Algorithm 1 using the sequence of sampled
edges `seq : Fin t → E`, returning `(finalState, totalSteps, terminated)`. -/
noncomputable def whileRun [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) :
    (t : ℕ) → BipExtState E → (Fin t → E) → BipExtState E × ℕ × Bool
  | 0, st, _ => (st, 0, decide (¬ whileCond U Δ st))
  | t + 1, st, seq =>
    if whileCond U Δ st then
      let out := whileStep G Δ ch st (seq 0)
      let res := whileRun G Δ ch U t out.state (fun i => seq i.succ)
      (res.1, out.steps + res.2.1, res.2.2)
    else
      (st, 0, true)

/-- If a `t`-step run of the **while** loop does not terminate, its step count is at least `t`
(since every iteration costs at least `1` step). -/
theorem whileRun_steps_ge_of_not_terminated [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ : ℕ) (ch : BipExtChoices G Δ) (U : Finset E) :
    ∀ (t : ℕ) (st : BipExtState E) (seq : Fin t → E),
      (whileRun G Δ ch U t st seq).2.2 = false → t ≤ (whileRun G Δ ch U t st seq).2.1
  | 0, _, _, _ => Nat.zero_le _
  | t + 1, st, seq, hnt => by
    unfold whileRun at hnt ⊢
    by_cases hc : whileCond U Δ st
    · simp only [hc, ↓reduceIte] at hnt ⊢
      have h1 := whileStep_steps_pos G Δ ch st (seq 0)
      have h2 := whileRun_steps_ge_of_not_terminated G Δ ch U t
        (whileStep G Δ ch st (seq 0)).state (fun i => seq i.succ) hnt
      omega
    · simp only [hc, ↓reduceIte] at hnt
      exact absurd hnt (by decide)

/-- Exact expected step count of `t` iterations of the **while** loop starting from state `st`
when each draw is uniform over `U` (defined recursively; `whileExpCost_mul_pow_eq_sum` shows it
equals the average over `Fin t → U`). -/
noncomputable def whileExpCost [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) : ℕ → BipExtState E → ℝ
  | 0, _ => 0
  | t + 1, st =>
    if whileCond U Δ st then
      (1 / (U.card : ℝ)) *
        ∑ e ∈ U, (((whileStep G Δ ch st e).steps : ℝ) +
          whileExpCost G Δ ch U t (whileStep G Δ ch st e).state)
    else
      0

/-- Bridge between `whileExpCost` and the exact average of `(whileRun ...).2.1` over all
sequences `seq : Fin t → U`. -/
theorem whileExpCost_mul_pow_eq_sum [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) {U : Finset E} (hU : 0 < U.card) :
    ∀ (t : ℕ) (st : BipExtState E),
      whileExpCost G Δ ch U t st * (U.card : ℝ) ^ t =
        ∑ seq : Fin t → U, ((whileRun G Δ ch U t st (fun i => (seq i).1)).2.1 : ℝ)
  | 0, st => by
    simp [whileExpCost, whileRun]
  | t + 1, st => by
    have hUpos : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hU)
    unfold whileExpCost
    by_cases hc : whileCond U Δ st
    · simp only [hc, ↓reduceIte]
      have hsplit :
          ∑ seq : Fin (t + 1) → U,
              ((whileRun G Δ ch U (t + 1) st (fun i => (seq i).1)).2.1 : ℝ) =
          ∑ p : U × (Fin t → U),
              (((whileStep G Δ ch st p.1.1).steps : ℝ) +
                ((whileRun G Δ ch U t (whileStep G Δ ch st p.1.1).state
                  (fun i => (p.2 i).1)).2.1 : ℝ)) := by
        refine Fintype.sum_equiv (Fin.consEquiv fun _ => U).symm _ _ ?_
        intro seq
        change ((if whileCond U Δ st then
            let out := whileStep G Δ ch st (seq 0).1
            let res := whileRun G Δ ch U t out.state (fun i => (seq i.succ).1)
            (res.1, out.steps + res.2.1, res.2.2)
          else (st, 0, true)).2.1 : ℝ) = _
        simp only [hc, ↓reduceIte, Fin.consEquiv_symm_apply, Nat.cast_add]
        rfl
      rw [hsplit, Fintype.sum_prod_type]
      have hinner : ∀ x : U,
          ∑ tail : Fin t → U,
            (((whileStep G Δ ch st x.1).steps : ℝ) +
              ((whileRun G Δ ch U t (whileStep G Δ ch st x.1).state
                (fun i => (tail i).1)).2.1 : ℝ)) =
          (((whileStep G Δ ch st x.1).steps : ℝ) +
            whileExpCost G Δ ch U t (whileStep G Δ ch st x.1).state) * (U.card : ℝ) ^ t := by
        intro x
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
          ← whileExpCost_mul_pow_eq_sum G Δ ch hU t (whileStep G Δ ch st x.1).state]
        push_cast
        ring
      simp_rw [hinner]
      rw [← Finset.sum_mul, ← Finset.sum_coe_sort U
        (fun e => ((whileStep G Δ ch st e).steps : ℝ) +
          whileExpCost G Δ ch U t (whileStep G Δ ch st e).state)]
      rw [pow_succ']
      field_simp [hUpos]
    · simp only [hc, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun seq _ => ?_
      unfold whileRun
      simp [hc]

/-! ### The for loop (Algorithm 1, Lines 109–125) -/

/-- State of the **for** loop in Lines 109–125 of Algorithm 1. -/
structure ForLoopState (E : Type*) where
  χ : E → Option ℕ
  Φ' : Finset E
  colored : Finset E
  steps : ℕ

/-- One iteration of the **for** loop of Algorithm 1 (Lines 110–125) on edge `e ∈ st.Φ'`.
Each iteration removes `e` from `Φ'`, extends `χ` to `e` (Lines 115 or 120), removes any
remaining edge `e' ∈ Φ' \ {e}` incident to the other endpoint of `P*_u` (Line 123), and charges
`1` path-data-structure step. -/
noncomputable def forLoopStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ α β : ℕ)
    (st : ForLoopState E) (e : E) : ForLoopState E := by
  classical
  let Φ₁ := st.Φ'.erase e
  -- Line 112: orient `(u, v)` with `α ∈ miss_χ(u)` and `β ∈ miss_χ(v)` whenever `e` is popular.
  exact if hpop : Popular G Δ st.χ α β e then
    let u := hpop.choose
    let v := hpop.choose_spec.choose
    -- Lines 113–115: if `α` or `β` is missing at both `u` and `v`, color `e` directly.
    if α ∈ G.miss Δ st.χ u ∧ α ∈ G.miss Δ st.χ v then
      { χ := Function.update st.χ e (some α)
        Φ' := Φ₁
        colored := insert e st.colored
        steps := st.steps + 1 }
    else if β ∈ G.miss Δ st.χ u ∧ β ∈ G.miss Δ st.χ v then
      { χ := Function.update st.χ e (some β)
        Φ' := Φ₁
        colored := insert e st.colored
        steps := st.steps + 1 }
    else
      -- Lines 118–124: flip `P*_u`, set `χ(u, v) ← β`, and remove any blocked edge `e' ∈ Φ'`.
      let Pu := G.maxAltPath Δ st.χ α β u
      let z := G.maxAltPathEnd Δ st.χ α β u
      let χ' := Function.update (flipPath st.χ α β Pu) e (some β)
      let Φ₂ := Φ₁.filter fun e' => z ∉ G.ends e'
      { χ := χ'
        Φ' := Φ₂
        colored := insert e st.colored
        steps := st.steps + 1 }
  else
    { st with Φ' := Φ₁, steps := st.steps + 1 }

theorem forLoopStep_card_lt [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ α β : ℕ)
    (st : ForLoopState E) {e : E} (he : e ∈ st.Φ') :
    (forLoopStep G Δ α β st e).Φ'.card < st.Φ'.card := by
  classical
  unfold forLoopStep
  dsimp only
  have herase : (st.Φ'.erase e).card < st.Φ'.card := Finset.card_erase_lt_of_mem he
  split_ifs
  · exact herase
  · exact herase
  · exact lt_of_le_of_lt (Finset.card_filter_le _ _) herase
  · exact herase

/-- Execute the **for** loop (Lines 109–125) from state `st` until `Φ' = ∅`, picking the next
edge via `ch.pickPhi`. -/
noncomputable def forLoopRun [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (α β : ℕ) (st : ForLoopState E) : ForLoopState E :=
  if hne : st.Φ'.Nonempty then
    let e := ch.pickPhi st.Φ' hne
    have _hlt : (forLoopStep G Δ α β st e).Φ'.card < st.Φ'.card :=
      forLoopStep_card_lt G Δ α β st (ch.pickPhi_mem st.Φ' hne)
    forLoopRun G Δ ch α β (forLoopStep G Δ α β st e)
  else
    st
termination_by st.Φ'.card

/-- Initial **for**-loop state at Line 109 from the end state of the **while** loop. -/
def initForLoopState (st : BipExtState E) : ForLoopState E :=
  { χ := st.χ, Φ' := st.Φ, colored := ∅, steps := 0 }

/-! ### Complete single-run model of Algorithm 1 -/

/-- Output of a single run of Algorithm 1 (`BipartiteExtension`) given `t` edge draws. -/
structure BipExtRunOut (E : Type*) where
  χ : E → Option ℕ
  newlyColored : Finset E
  terminated : Bool
  whileSteps : ℕ
  forSteps : ℕ
  totalSteps : ℕ

/-- Complete single-run model of Algorithm 1 (`BipartiteExtension`, Lines 82–125) given the two
least common colors `(α, β)` and a sequence `seq : Fin t → E` of edge draws for the **while**
loop. The total step count includes:
* `1` auxiliary-DS query for `(α, β)` (Line 82),
* `whileSteps` steps in the **while** loop (Lines 84–108),
* `colorCount α + colorCount β` steps to initialize/read out the `{α, β}`-path data structure,
* `forSteps` iterations (`1` path-DS step each) in the **for** loop (Lines 109–125). -/
noncomputable def bipartiteExtensionRun [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) (χ₀ : E → Option ℕ) (α β : ℕ)
    (t : ℕ) (seq : Fin t → E) : BipExtRunOut E :=
  let st₀ := initState χ₀ α β
  let wRes := whileRun G Δ ch U t st₀ seq
  let stMid := wRes.1
  let wSteps := wRes.2.1
  let term := wRes.2.2
  let fRes := forLoopRun G Δ ch α β (initForLoopState stMid)
  let abSetup := G.colorCount stMid.χ α + G.colorCount stMid.χ β
  { χ := fRes.χ
    newlyColored := stMid.C ∪ fRes.colored
    terminated := term
    whileSteps := wSteps
    forSteps := abSetup + fRes.steps
    totalSteps := 1 + wSteps + abSetup + fRes.steps }

end Bipartite

end Vizing
