module

public import Mathlib.Data.Finset.Sort
public import Vizing.Coloring.VizingFan
public import Vizing.Multi.MultiVizingFan
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Constructing a multigraph Vizing fan (Appendix A.1, Lemma A.3)

This file formalizes Lemma A.3 (`vizing-for-multi.tex`, lines 41–46) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `multiVizingFan`: Lean model implementing the inductive construction in the proof of Lemma A.3
  using a worklist queue of `(color, parentIdx)` pairs from `C₁ ∪ … ∪ C_i` so that each color in
  `C₁ ∪ … ∪ C_{k-1}` is queried at `φ'_u` at most once.
* `multiVizingFan_spec`: proves that `multiVizingFan` returns a valid `α`-primed multigraph
  Vizing fan `F` (Definition A.2) with center `u`, first leaf `v` (along `e`), and leaf color sets
  `l.colors = clrs l.vertex`, in at most `6 * G.deg u + 2 * μ` model steps, and verifies the
  inductive step count `(F.leaves.length - 1) * μ ≤ G.deg u - 1` (hence at most `⌊(Δ - 1) / μ⌋ ≤
  Δ / μ` inductive extension steps, matching the proof's "within at most `Δ / μ` steps"; note that
  the total leaf count `k` can be `⌈Δ / μ⌉`, e.g., `k = 2 > 3/2` when `Δ = 3, μ = 2`).
* `exists_missingColors_fn`: non-vacuity of the `clrs` oracle whenever `∀ x, G.deg x + μ ≤ κ`.
* **`lemma_A_3`** (Lemma A.3): existence of an `α`-primed multigraph Vizing fan and `O(Δ)`
  construction (`≤ 8 * G.maxDeg` steps when `μ = G.maxMult`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- The queue-driven loop implementing the proof of Lemma A.3 (Appendix A.1): pops `(c, p)` from
`queue`, queries `φ'_u(c)` (`edgeOfColor`), skips edges whose other endpoint is already in `acc`,
and otherwise extends `acc` with `(v', e', clrs v', p)`, stopping once condition 5 of
Definition A.2 holds. Each data-structure operation counts as one step. -/
noncomputable def multiVizingFanLoop [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ)
    (χ : E → Option ℕ) (clrs : V → Finset ℕ) (u : V) :
    ℕ → List (MultiFanLeaf V E) → List (ℕ × ℕ) → ℕ → List (MultiFanLeaf V E) × ℕ
  | 0, acc, _, steps => (acc, steps)
  | _ + 1, acc, [], steps => (acc, steps)
  | fuel + 1, acc, (c, p) :: rest, steps =>
    match G.edgeOfColor χ u c with
    | none => (acc, steps + 1)
    | some e' =>
      if hu : u ∈ G.ends e' then
        let v' := G.otherEnd hu
        if v' ∈ acc.map (·.vertex) then
          multiVizingFanLoop G κ μ χ clrs u fuel acc rest (steps + 2)
        else
          let C' := clrs v'
          let leaf' : MultiFanLeaf V E := ⟨v', e', C', p⟩
          if (C' ∩ G.miss κ χ u).Nonempty ∨ ∃ l ∈ acc, (C' ∩ l.colors).Nonempty then
            (acc ++ [leaf'], steps + 2 + 3 * μ)
          else
            let newQ := (C'.sort (· ≤ ·)).map (·, acc.length)
            multiVizingFanLoop G κ μ χ clrs u fuel (acc ++ [leaf']) (rest ++ newQ)
              (steps + 2 + 4 * μ)
      else (acc, steps + 1)

/-- **Construction of Lemma A.3 (Appendix A.1).**
Given a missing-color-set oracle `clrs : V → Finset ℕ` (returning `μ` missing colors at each
vertex), an uncolored edge `e` between `u` and `v`, and `α ∈ miss_χ(u)`, returns `(F, steps)`
where `F` is an `α`-primed multigraph Vizing fan with center `u` and first leaf `v` (via `e`),
and `steps` counts the model steps (`O(Δ)`). -/
noncomputable def multiVizingFan [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ)
    (χ : E → Option ℕ) (clrs : V → Finset ℕ) (u v : V) (e : E) (α : ℕ) :
    MultiVizingFan V E × ℕ :=
  let C₀ := clrs v
  let leaf₀ : MultiFanLeaf V E := ⟨v, e, C₀, 0⟩
  if (C₀ ∩ G.miss κ χ u).Nonempty then
    (⟨u, α, [leaf₀]⟩, 2 * μ + 1)
  else
    let q₀ := (C₀.sort (· ≤ ·)).map (·, 0)
    let res := multiVizingFanLoop G κ μ χ clrs u (G.deg u) [leaf₀] q₀ (3 * μ + 1)
    (⟨u, α, res.1⟩, res.2)

/-! ### Invariant and pigeonhole lemma for `multiVizingFanLoop` -/

/-- Partial-fan and queue invariant maintained by `multiVizingFanLoop`. -/
private structure PartialMultiFanInv [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ)
    (χ : E → Option ℕ) (clrs : V → Finset ℕ) (u v : V) (e : E)
    (acc : List (MultiFanLeaf V E)) (queue : List (ℕ × ℕ)) : Prop where
  nonempty : acc ≠ []
  head_eq : acc.head nonempty = ⟨v, e, clrs v, 0⟩
  center_not_mem : u ∉ acc.map (·.vertex)
  leaves_nodup : (acc.map (·.vertex)).Nodup
  colors_eq : ∀ l ∈ acc, l.colors = clrs l.vertex
  leaf_edges_mem : ∀ l ∈ acc, l.edge ∈ G.edges ∧ G.ends l.edge = s(u, l.vertex)
  parent_spec : ∀ (i : ℕ) (hi : i < acc.length), 0 < i →
    ∃ hp : acc[i].parent < i,
      ∃ c ∈ (acc[acc[i].parent]'(by omega)).colors,
        χ acc[i].edge = some c
  all_disjoint_miss : ∀ l ∈ acc, Disjoint l.colors (G.miss κ χ u)
  pairwise_disjoint : ∀ (i j : ℕ) (hi : i < acc.length) (hj : j < acc.length), i ≠ j →
    Disjoint acc[i].colors acc[j].colors
  queue_nodup : (queue.map Prod.fst).Nodup
  queue_valid : ∀ cp ∈ queue, ∃ hp : cp.2 < acc.length, cp.1 ∈ (acc[cp.2]'hp).colors
  not_in_queue_seen : ∀ (i : ℕ) (hi : i < acc.length), ∀ c ∈ acc[i].colors,
    c ∉ queue.map Prod.fst →
    ∀ e' ∈ G.edges, u ∈ G.ends e' → χ e' = some c →
      ∃ w ∈ acc.map (·.vertex), G.ends e' = s(u, w)

/-- The union `C_0 ∪ … ∪ C_{i-1}` of all colors in `acc` has cardinality `acc.length * μ` and is
contained in `usedColors χ u`, so `acc.length * μ ≤ deg(u) - 1`. -/
private theorem partialMultiFanInv_mul_le_deg_sub_one [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {clrs : V → Finset ℕ} (hclrs : ∀ x, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = μ)
    {u v : V} {e : E} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {acc : List (MultiFanLeaf V E)} {queue : List (ℕ × ℕ)}
    (hinv : PartialMultiFanInv G κ μ χ clrs u v e acc queue) :
    acc.length * μ ≤ G.deg u - 1 := by
  let S : Finset ℕ :=
    (Finset.range acc.length).biUnion fun i =>
      if hi : i < acc.length then acc[i].colors else ∅
  have hS_sub : S ⊆ G.usedColors χ u := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨i, hi_mem, hci⟩ := hc
    have hi : i < acc.length := Finset.mem_range.mp hi_mem
    simp only [hi, ↓reduceDIte] at hci
    have hcmiss_v : c ∈ G.miss κ χ acc[i].vertex := by
      have heq := hinv.colors_eq acc[i] (List.getElem_mem hi)
      exact (hclrs acc[i].vertex).1 (heq ▸ hci)
    have hc_Icc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hcmiss_v).1
    have hnot : c ∉ G.miss κ χ u :=
      Finset.disjoint_left.mp (hinv.all_disjoint_miss acc[i] (List.getElem_mem hi)) hci
    rw [miss_eq_sdiff_usedColors, Finset.mem_sdiff] at hnot
    push Not at hnot
    exact hnot hc_Icc
  have hS_card : S.card = acc.length * μ := by
    rw [Finset.card_biUnion]
    · calc ∑ i ∈ Finset.range acc.length,
              (if hi : i < acc.length then acc[i].colors else ∅).card
          = ∑ _i ∈ Finset.range acc.length, μ := by
            refine Finset.sum_congr rfl fun i hi_mem => ?_
            have hi : i < acc.length := Finset.mem_range.mp hi_mem
            simp only [hi, ↓reduceDIte]
            rw [hinv.colors_eq acc[i] (List.getElem_mem hi)]
            exact (hclrs acc[i].vertex).2
        _ = acc.length * μ := by simp
    · intro i hi j hj hij
      have hi' : i < acc.length := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' : j < acc.length := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      simp only [Function.onFun, hi', hj', ↓reduceDIte]
      exact hinv.pairwise_disjoint i j hi' hj' hij
  have h1 : acc.length * μ ≤ (G.coloredIncident χ u).card := by
    calc acc.length * μ
        = S.card := hS_card.symm
      _ ≤ (G.usedColors χ u).card := Finset.card_le_card hS_sub
      _ = (G.coloredIncident χ u).card := card_usedColors hχ u
  have h2 := card_coloredIncident_add_uncoloredIncident G χ u
  have hu0 : e ∈ G.uncoloredIncident χ u :=
    mem_uncoloredIncident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _, hnone⟩
  have hunc : 1 ≤ (G.uncoloredIncident χ u).card := Finset.card_pos.mpr ⟨_, hu0⟩
  omega

/-- **Pigeonhole step of Lemma A.3**: under `PartialMultiFanInv`, the queue `queue` cannot be empty,
because `|C_1 ∪ … ∪ C_i| = i μ` while at most `i μ - 1` colored edges join `u` to `{v_1, …, v_i}`. -/
private theorem partialMultiFanInv_queue_ne_nil [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ)
    {clrs : V → Finset ℕ} (hclrs : ∀ x, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = μ)
    {u v : V} {e : E} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {acc : List (MultiFanLeaf V E)} {queue : List (ℕ × ℕ)}
    (hinv : PartialMultiFanInv G κ μ χ clrs u v e acc queue) :
    queue ≠ [] := by
  intro hnil
  have hμ_pos : 1 ≤ μ := by
    have h1 : 1 ≤ G.mult u v := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hends⟩⟩
    exact le_trans h1 (hμ u v)
  let S : Finset ℕ :=
    (Finset.range acc.length).biUnion fun i =>
      if hi : i < acc.length then acc[i].colors else ∅
  let T : Finset E :=
    (G.coloredIncident χ u).filter fun e' =>
      ∃ w ∈ acc.map (fun l : MultiFanLeaf V E => l.vertex), G.ends e' = s(u, w)
  have hS_card : S.card = acc.length * μ := by
    rw [Finset.card_biUnion]
    · calc ∑ i ∈ Finset.range acc.length,
              (if hi : i < acc.length then acc[i].colors else ∅).card
          = ∑ _i ∈ Finset.range acc.length, μ := by
            refine Finset.sum_congr rfl fun i hi_mem => ?_
            have hi : i < acc.length := Finset.mem_range.mp hi_mem
            simp only [hi, ↓reduceDIte]
            rw [hinv.colors_eq acc[i] (List.getElem_mem hi)]
            exact (hclrs acc[i].vertex).2
        _ = acc.length * μ := by simp
    · intro i hi j hj hij
      have hi' : i < acc.length := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' : j < acc.length := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      simp only [Function.onFun, hi', hj', ↓reduceDIte]
      exact hinv.pairwise_disjoint i j hi' hj' hij
  -- Every `c ∈ S` corresponds to a unique colored edge in `T` incident to `u`.
  have hex : ∀ c ∈ S, ∃ e' ∈ T, χ e' = some c := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨i, hi_mem, hci⟩ := hc
    have hi : i < acc.length := Finset.mem_range.mp hi_mem
    simp only [hi, ↓reduceDIte] at hci
    have hcmiss_v : c ∈ G.miss κ χ acc[i].vertex := by
      have heq := hinv.colors_eq acc[i] (List.getElem_mem hi)
      exact (hclrs acc[i].vertex).1 (heq ▸ hci)
    have hc_Icc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hcmiss_v).1
    have hnot : c ∉ G.miss κ χ u :=
      Finset.disjoint_left.mp (hinv.all_disjoint_miss acc[i] (List.getElem_mem hi)) hci
    obtain ⟨e', he'_mem, hu_e', hce'⟩ := exists_edge_of_not_mem_miss hc_Icc hnot
    have hseen := hinv.not_in_queue_seen i hi c hci (by simp [hnil]) e' he'_mem hu_e' hce'
    refine ⟨e', Finset.mem_filter.mpr ⟨mem_coloredIncident.mpr ⟨he'_mem, hu_e', by simp [hce']⟩,
      hseen⟩, hce'⟩
  -- Inject `S` into `T` via `c ↦ e_c`.
  have hS_le_T : S.card ≤ T.card := by
    classical
    let f : ℕ → E := fun c => if hc : c ∈ S then (hex c hc).choose else e
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro c hc
      simp only [Finset.mem_coe] at hc ⊢
      simp only [f, hc, ↓reduceDIte]
      exact (hex c hc).choose_spec.1
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe] at hc₁ hc₂
      simp only [f, hc₁, hc₂, ↓reduceDIte] at heq
      have h1 := (hex c₁ hc₁).choose_spec.2
      have h2 := (hex c₂ hc₂).choose_spec.2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
  -- Bound `T.card ≤ acc.length * μ - 1` by summing over `w ∈ (acc.map (·.vertex)).toFinset`.
  let Vs : Finset V := (acc.map (·.vertex)).toFinset
  have hv_mem_Vs : v ∈ Vs := by
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨acc.head hinv.nonempty, List.head_mem hinv.nonempty, ?_⟩
    rw [hinv.head_eq]
  have hVs_card : Vs.card = acc.length := by
    rw [List.toFinset_card_of_nodup hinv.leaves_nodup, List.length_map]
  have hT_sub : T ⊆ Vs.biUnion (fun w => (G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)) := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    obtain ⟨w, hw, hend⟩ := he'.2
    rw [Finset.mem_biUnion]
    exact ⟨w, List.mem_toFinset.mpr hw, Finset.mem_filter.mpr ⟨he'.1, hend⟩⟩
  have hcard_w : ∀ w : V,
      ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)).card ≤ μ := by
    intro w
    have hsub : ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)) ⊆
        G.edges.filter (fun e' => G.ends e' = s(u, w)) := by
      intro e' he'
      rw [Finset.mem_filter] at he' ⊢
      exact ⟨(mem_coloredIncident.mp he'.1).1, he'.2⟩
    exact le_trans (Finset.card_le_card hsub) (hμ u w)
  have hcard_v : ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, v)).card ≤ μ - 1 := by
    have hsub : ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, v)) ⊆
        (G.edges.filter (fun e' => G.ends e' = s(u, v))).erase e := by
      intro e' he'
      rw [Finset.mem_filter] at he'
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, (mem_coloredIncident.mp he'.1).1, he'.2⟩
      intro heq; subst heq
      exact (mem_coloredIncident.mp he'.1).2.2 hnone
    have he_mem : e ∈ G.edges.filter (fun e' => G.ends e' = s(u, v)) :=
      Finset.mem_filter.mpr ⟨he, hends⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he_mem] at h1
    have h2 : G.mult u v ≤ μ := hμ u v
    change ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, v)).card ≤ G.mult u v - 1 at h1
    omega
  have hT_le : T.card ≤ acc.length * μ - 1 := by
    have h1 : T.card ≤ ∑ w ∈ Vs, ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)).card :=
      le_trans (Finset.card_le_card hT_sub) Finset.card_biUnion_le
    rw [← Finset.add_sum_erase _ _ hv_mem_Vs] at h1
    have hrest : ∑ w ∈ Vs.erase v, ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)).card ≤
        (Vs.erase v).card * μ := by
      calc ∑ w ∈ Vs.erase v, ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)).card
          ≤ ∑ _w ∈ Vs.erase v, μ := Finset.sum_le_sum fun w _ => hcard_w w
        _ = (Vs.erase v).card * μ := by simp
    have herase : (Vs.erase v).card = acc.length - 1 := by
      rw [Finset.card_erase_of_mem hv_mem_Vs, hVs_card]
    rw [herase] at hrest
    have hpos : 1 ≤ acc.length := List.length_pos_iff.mpr hinv.nonempty
    have hmul : (acc.length - 1) * μ + μ = acc.length * μ := by
      have : acc.length = (acc.length - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    omega
  have hpos : 1 ≤ acc.length := List.length_pos_iff.mpr hinv.nonempty
  have hmul_pos : 1 ≤ acc.length * μ := Nat.mul_pos hpos hμ_pos
  omega

/-- Correctness and exact step bound of `multiVizingFanLoop`. -/
private theorem multiVizingFanLoop_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    (hμ : ∀ x y : V, G.mult x y ≤ μ)
    {clrs : V → Finset ℕ} (hclrs : ∀ x, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = μ)
    {u v : V} {e : E} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {α : ℕ} (hα : α ∈ G.miss κ χ u) :
    ∀ (fuel : ℕ) (acc : List (MultiFanLeaf V E)) (queue : List (ℕ × ℕ)) (steps : ℕ),
      PartialMultiFanInv G κ μ χ clrs u v e acc queue →
      G.deg u + queue.length ≤ acc.length * μ + fuel →
      steps + 2 * queue.length + μ = 6 * (acc.length * μ) + 1 →
      let res := multiVizingFanLoop G κ μ χ clrs u fuel acc queue steps
      G.IsMultiVizingFan κ μ χ ⟨u, α, res.1⟩ ∧
      (∀ h, (⟨u, α, res.1⟩ : MultiVizingFan V E).firstVertex h = v ∧
            (⟨u, α, res.1⟩ : MultiVizingFan V E).firstEdge h = e) ∧
      (∀ l ∈ res.1, l.colors = clrs l.vertex) ∧
      res.2 ≤ 6 * G.deg u + 2 * μ := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc queue steps hinv hfuel _
    have hle := partialMultiFanInv_mul_le_deg_sub_one hχ hclrs he hends hnone hinv
    have hdeg_pos : 1 ≤ G.deg u :=
      Finset.card_pos.mpr ⟨e, mem_incident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩⟩
    omega
  | succ fuel ih =>
    intro acc queue steps hinv hfuel hsteps
    have hq_ne : queue ≠ [] := partialMultiFanInv_queue_ne_nil hμ hclrs he hends hnone hinv
    cases queue with
    | nil => exact absurd rfl hq_ne
    | cons cp rest =>
      rcases cp with ⟨c, p⟩
      obtain ⟨hp_lt, hc_mem⟩ := hinv.queue_valid (c, p) (List.mem_cons_self ..)
      have hcmiss_p : c ∈ G.miss κ χ acc[p].vertex :=
        (hclrs acc[p].vertex).1 (hinv.colors_eq acc[p] (List.getElem_mem hp_lt) ▸ hc_mem)
      have hc_Icc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hcmiss_p).1
      have hc_not_u : c ∉ G.miss κ χ u :=
        Finset.disjoint_left.mp (hinv.all_disjoint_miss acc[p] (List.getElem_mem hp_lt)) hc_mem
      obtain ⟨e', he'_eq, he'_mem, hu_e', hce'⟩ := edgeOfColor_eq_some hc_Icc hc_not_u
      let v' := G.otherEnd hu_e'
      have hends_e' : G.ends e' = s(u, v') := (G.otherEnd_spec hu_e').symm
      have hv'_ne_u : v' ≠ u := G.otherEnd_ne he'_mem hu_e'
      have hq_nd_cons : c ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa [List.nodup_cons] using hinv.queue_nodup
      by_cases hseen : v' ∈ acc.map (·.vertex)
      · -- Discard `(c, p)` since `v'` is already a leaf in `acc`.
        have hunf : multiVizingFanLoop G κ μ χ clrs u (fuel + 1) acc ((c, p) :: rest) steps =
            multiVizingFanLoop G κ μ χ clrs u fuel acc rest (steps + 2) := by
          simp only [multiVizingFanLoop, he'_eq, hu_e', ↓reduceDIte, v', hseen, ↓reduceIte]
        dsimp only
        rw [hunf]
        have hinv' : PartialMultiFanInv G κ μ χ clrs u v e acc rest :=
          { nonempty := hinv.nonempty
            head_eq := hinv.head_eq
            center_not_mem := hinv.center_not_mem
            leaves_nodup := hinv.leaves_nodup
            colors_eq := hinv.colors_eq
            leaf_edges_mem := hinv.leaf_edges_mem
            parent_spec := hinv.parent_spec
            all_disjoint_miss := hinv.all_disjoint_miss
            pairwise_disjoint := hinv.pairwise_disjoint
            queue_nodup := hq_nd_cons.2
            queue_valid := fun cp' hcp' => hinv.queue_valid cp' (List.mem_cons_of_mem _ hcp')
            not_in_queue_seen := fun i hi c₀ hc₀ hnot_r e₀ he₀ hu₀ hce₀ => by
              by_cases hc_eq : c₀ = c
              · subst hc_eq
                have heq : e₀ = e' := hχ.eq_of_mem_ends_color he₀ he'_mem hu₀ hu_e' hce₀ hce'
                exact ⟨v', hseen, heq ▸ hends_e'⟩
              · have hnot_all : c₀ ∉ ((c, p) :: rest).map Prod.fst := by
                  simp [hc_eq, hnot_r]
                exact hinv.not_in_queue_seen i hi c₀ hc₀ hnot_all e₀ he₀ hu₀ hce₀ }
        simp only [List.length_cons] at hfuel hsteps
        exact ih acc rest (steps + 2) hinv' (by omega) (by omega)
      · -- `v' ∉ acc.map (·.vertex)`: add new leaf `⟨v', e', clrs v', p⟩`.
        let C' := clrs v'
        let leaf' : MultiFanLeaf V E := ⟨v', e', C', p⟩
        by_cases hstop : (C' ∩ G.miss κ χ u).Nonempty ∨ ∃ l ∈ acc, (C' ∩ l.colors).Nonempty
        · -- Condition 5 holds: terminate with `acc ++ [leaf']`!
          have hunf : multiVizingFanLoop G κ μ χ clrs u (fuel + 1) acc ((c, p) :: rest) steps =
              (acc ++ [leaf'], steps + 2 + 3 * μ) := by
            simp only [multiVizingFanLoop, he'_eq, hu_e', ↓reduceDIte, v', hseen, ↓reduceIte,
              C', leaf', hstop]
          dsimp only
          rw [hunf]
          have hne' : acc ++ [leaf'] ≠ [] := by simp
          have hlen' : (acc ++ [leaf']).length = acc.length + 1 := by simp
          have hlast_eq : (⟨u, α, acc ++ [leaf']⟩ : MultiVizingFan V E).lastColors = C' := by
            simp [MultiVizingFan.lastColors, leaf']
          have hF : G.IsMultiVizingFan κ μ χ ⟨u, α, acc ++ [leaf']⟩ := by
            refine ⟨hne', ?_, ?_, hα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [MultiVizingFan.leafVertices, hinv.center_not_mem, leaf', hv'_ne_u.symm]
            · rw [MultiVizingFan.leafVertices, List.map_append, List.map_singleton]
              exact List.nodup_append.mpr ⟨hinv.leaves_nodup, List.nodup_singleton v',
                fun a ha b hb hab => by simp [leaf'] at hb; subst hb; subst hab; exact hseen ha⟩
            · intro l hl
              rw [List.mem_append, List.mem_singleton] at hl
              rcases hl with hl | rfl
              · rw [hinv.colors_eq l hl]; exact (hclrs l.vertex).1
              · exact (hclrs v').1
            · intro l hl
              rw [List.mem_append, List.mem_singleton] at hl
              rcases hl with hl | rfl
              · rw [hinv.colors_eq l hl]; exact (hclrs l.vertex).2
              · exact (hclrs v').2
            · intro l hl
              rw [List.mem_append, List.mem_singleton] at hl
              rcases hl with hl | rfl
              · exact hinv.leaf_edges_mem l hl
              · exact ⟨he'_mem, hends_e'⟩
            · change χ ((acc ++ [leaf'])[0]'(by simp)).edge = none
              rw [List.getElem_append_left (List.length_pos_iff.mpr hinv.nonempty),
                ← List.head_eq_getElem_zero hinv.nonempty, hinv.head_eq]
              exact hnone
            · intro i hi hpos
              by_cases hlt : i < acc.length
              · have hget : (acc ++ [leaf'])[i]'hi = acc[i]'hlt := List.getElem_append_left hlt
                obtain ⟨hp', c₀, hc₀_mem, hc₀_eq⟩ := hinv.parent_spec i hlt hpos
                refine ⟨by simpa [hget] using hp', c₀, ?_, by simpa [hget] using hc₀_eq⟩
                have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by
                    simp only [hget]; omega) = acc[acc[i].parent]'(by omega) := by
                  simp only [hget]
                  exact List.getElem_append_left (by omega)
                rw [hgetp]; exact hc₀_mem
              · have hi_eq : i = acc.length := by rw [hlen'] at hi; omega
                have hget : (acc ++ [leaf'])[i]'hi = leaf' := by
                  simp [hi_eq]
                refine ⟨by simpa [hget, leaf', hi_eq] using hp_lt, c, ?_,
                  by simpa [hget, leaf'] using hce'⟩
                have hp_le' : p < (acc ++ [leaf']).length := by simp; omega
                have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by
                    simp only [hget, leaf']; exact hp_le') = acc[p]'hp_lt := by
                  simp only [hget, leaf']
                  exact List.getElem_append_left hp_lt
                rw [hgetp]; exact hc_mem
            · intro i hi
              rw [hlen'] at hi
              have hi_acc : i < acc.length := by omega
              rw [List.getElem_append_left hi_acc]
              exact hinv.all_disjoint_miss acc[i] (List.getElem_mem hi_acc)
            · intro i j hi hj hij
              rw [hlen'] at hi hj
              have hi_acc : i < acc.length := by omega
              have hj_acc : j < acc.length := by omega
              rw [List.getElem_append_left hi_acc, List.getElem_append_left hj_acc]
              exact hinv.pairwise_disjoint i j hi_acc hj_acc hij
            · rw [hlast_eq]
              rcases hstop with htriv | ⟨l, hl, hne_inter⟩
              · exact Or.inl htriv
              · right
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
                refine ⟨i, by rw [hlen']; omega, ?_⟩
                rw [List.getElem_append_left hi]
                exact hne_inter
          refine ⟨hF, ?_, ?_, ?_⟩
          · intro h
            simp [MultiVizingFan.firstVertex, MultiVizingFan.firstEdge,
              List.head_append_of_ne_nil hinv.nonempty, hinv.head_eq]
          · intro l hl
            rw [List.mem_append, List.mem_singleton] at hl
            rcases hl with hl | rfl
            · exact hinv.colors_eq l hl
            · rfl
          · have hmul_le := partialMultiFanInv_mul_le_deg_sub_one hχ hclrs he hends hnone hinv
            simp only [List.length_cons] at hsteps
            omega
        · -- Neither condition 5 branch holds: continue with `acc ++ [leaf']` and `rest ++ newQ`.
          have hcond : ¬ ((C' ∩ G.miss κ χ u).Nonempty ∨ ∃ l ∈ acc, (C' ∩ l.colors).Nonempty) :=
            hstop
          push Not at hstop
          have hdisj_u : Disjoint C' (G.miss κ χ u) :=
            Finset.disjoint_iff_inter_eq_empty.mpr hstop.1
          have hdisj_acc : ∀ l ∈ acc, Disjoint C' l.colors := fun l hl =>
            Finset.disjoint_iff_inter_eq_empty.mpr (hstop.2 l hl)
          let newQ := (C'.sort (· ≤ ·)).map (·, acc.length)
          have hunf : multiVizingFanLoop G κ μ χ clrs u (fuel + 1) acc ((c, p) :: rest) steps =
              multiVizingFanLoop G κ μ χ clrs u fuel (acc ++ [leaf']) (rest ++ newQ)
                (steps + 2 + 4 * μ) := by
            simp only [multiVizingFanLoop, he'_eq, hu_e', ↓reduceDIte, v', hseen, ↓reduceIte,
              C', leaf', hcond, newQ]
          dsimp only
          rw [hunf]
          have hnewQ_len : newQ.length = μ := by
            simp only [newQ, List.length_map, Finset.length_sort]
            exact (hclrs v').2
          have hnewQ_fst : newQ.map Prod.fst = C'.sort (· ≤ ·) := by
            simp [newQ, List.map_map, Function.comp_def]
          have hinv' : PartialMultiFanInv G κ μ χ clrs u v e (acc ++ [leaf']) (rest ++ newQ) := by
            refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_eq
            · simp [hinv.center_not_mem, leaf', hv'_ne_u.symm]
            · rw [List.map_append, List.map_singleton]
              exact List.nodup_append.mpr ⟨hinv.leaves_nodup, List.nodup_singleton v',
                fun a ha b hb hab => by simp [leaf'] at hb; subst hb; subst hab; exact hseen ha⟩
            · intro l hl
              rw [List.mem_append, List.mem_singleton] at hl
              rcases hl with hl | rfl
              · exact hinv.colors_eq l hl
              · rfl
            · intro l hl
              rw [List.mem_append, List.mem_singleton] at hl
              rcases hl with hl | rfl
              · exact hinv.leaf_edges_mem l hl
              · exact ⟨he'_mem, hends_e'⟩
            · intro i hi hpos
              by_cases hlt : i < acc.length
              · have hget : (acc ++ [leaf'])[i]'hi = acc[i]'hlt := List.getElem_append_left hlt
                obtain ⟨hp', c₀, hc₀_mem, hc₀_eq⟩ := hinv.parent_spec i hlt hpos
                refine ⟨by simpa [hget] using hp', c₀, ?_, by simpa [hget] using hc₀_eq⟩
                have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by
                    simp only [hget]; omega) = acc[acc[i].parent]'(by omega) := by
                  simp only [hget]
                  exact List.getElem_append_left (by omega)
                rw [hgetp]; exact hc₀_mem
              · have hi_eq : i = acc.length := by simp at hi; omega
                have hget : (acc ++ [leaf'])[i]'hi = leaf' := by simp [hi_eq]
                refine ⟨by simpa [hget, leaf', hi_eq] using hp_lt, c, ?_,
                  by simpa [hget, leaf'] using hce'⟩
                have hp_le' : p < (acc ++ [leaf']).length := by simp; omega
                have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by
                    simp only [hget, leaf']; exact hp_le') = acc[p]'hp_lt := by
                  simp only [hget, leaf']
                  exact List.getElem_append_left hp_lt
                rw [hgetp]; exact hc_mem
            · intro l hl
              rw [List.mem_append, List.mem_singleton] at hl
              rcases hl with hl | rfl
              · exact hinv.all_disjoint_miss l hl
              · exact hdisj_u
            · intro i j hi hj hij
              simp only [List.length_append, List.length_singleton] at hi hj
              by_cases hi_lt : i < acc.length <;> by_cases hj_lt : j < acc.length
              · rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
                exact hinv.pairwise_disjoint i j hi_lt hj_lt hij
              · have hj_eq : j = acc.length := by omega
                rw [List.getElem_append_left hi_lt]
                have hgj : (acc ++ [leaf'])[j]'(by simp; omega) = leaf' := by simp [hj_eq]
                rw [hgj]
                exact (hdisj_acc acc[i] (List.getElem_mem hi_lt)).symm
              · have hi_eq : i = acc.length := by omega
                rw [List.getElem_append_left hj_lt]
                have hgi : (acc ++ [leaf'])[i]'(by simp; omega) = leaf' := by simp [hi_eq]
                rw [hgi]
                exact hdisj_acc acc[j] (List.getElem_mem hj_lt)
              · omega
            · rw [List.map_append, hnewQ_fst]
              refine List.nodup_append.mpr ⟨hq_nd_cons.2, Finset.sort_nodup .., ?_⟩
              intro a ha b hb hab
              subst hab
              rw [List.mem_map] at ha
              obtain ⟨⟨a', r⟩, hmem_r, rfl⟩ := ha
              obtain ⟨hr_lt, ha_col⟩ := hinv.queue_valid (a', r) (List.mem_cons_of_mem _ hmem_r)
              have ha_C' : a' ∈ C' := (Finset.mem_sort _).mp hb
              exact Finset.disjoint_left.mp (hdisj_acc acc[r] (List.getElem_mem hr_lt)) ha_C' ha_col
            · intro cp' hcp'
              rw [List.mem_append] at hcp'
              rcases hcp' with hcp' | hcp'
              · obtain ⟨hr_lt, hmem_r⟩ := hinv.queue_valid cp' (List.mem_cons_of_mem _ hcp')
                refine ⟨by simp; omega, ?_⟩
                rw [List.getElem_append_left hr_lt]; exact hmem_r
              · simp only [newQ, List.mem_map] at hcp'
                obtain ⟨c', hc'_s, rfl⟩ := hcp'
                refine ⟨by simp, ?_⟩
                have hget : (acc ++ [leaf'])[acc.length]'(by simp) = leaf' := by simp
                rw [hget]
                exact (Finset.mem_sort _).mp hc'_s
            · intro i hi c₀ hc₀ hnot_q' e₀ he₀ hu₀ hce₀
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi_lt : i < acc.length
              · rw [List.getElem_append_left hi_lt] at hc₀
                have hnot_r : c₀ ∉ rest.map Prod.fst := fun h =>
                  hnot_q' (by rw [List.map_append]; exact List.mem_append_left _ h)
                by_cases hc_eq : c₀ = c
                · subst hc_eq
                  have heq : e₀ = e' := hχ.eq_of_mem_ends_color he₀ he'_mem hu₀ hu_e' hce₀ hce'
                  exact ⟨v', by simp [leaf'], heq ▸ hends_e'⟩
                · have hnot_all : c₀ ∉ ((c, p) :: rest).map Prod.fst := by simp [hc_eq, hnot_r]
                  obtain ⟨w, hw, hwend⟩ := hinv.not_in_queue_seen i hi_lt c₀ hc₀ hnot_all e₀ he₀ hu₀ hce₀
                  exact ⟨w, by rw [List.map_append]; exact List.mem_append_left _ hw, hwend⟩
              · have hi_eq : i = acc.length := by omega
                have hget : (acc ++ [leaf'])[i]'(by simp; omega) = leaf' := by simp [hi_eq]
                rw [hget] at hc₀
                have hmem_new : c₀ ∈ newQ.map Prod.fst := by
                  rw [hnewQ_fst]; exact (Finset.mem_sort _).mpr hc₀
                exact absurd (by rw [List.map_append]; exact List.mem_append_right _ hmem_new) hnot_q'
          have hfuel' : G.deg u + (rest ++ newQ).length ≤ (acc ++ [leaf']).length * μ + fuel := by
            simp only [List.length_append, List.length_singleton, hnewQ_len]
            simp only [List.length_cons] at hfuel
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hsteps' :
              (steps + 2 + 4 * μ) + 2 * (rest ++ newQ).length + μ =
              6 * ((acc ++ [leaf']).length * μ) + 1 := by
            simp only [List.length_append, List.length_singleton, hnewQ_len]
            simp only [List.length_cons] at hsteps
            rw [Nat.add_mul, Nat.one_mul]
            omega
          exact ih (acc ++ [leaf']) (rest ++ newQ) (steps + 2 + 4 * μ) hinv' hfuel' hsteps'

/-! ### Main specification and Lemma A.3 -/

/-- Full specification of `multiVizingFan`: given a proper partial `κ`-edge coloring `χ`, a
multiplicity bound `μ` (`∀ x y, G.mult x y ≤ μ`), a missing-color-set oracle `clrs` returning `μ`
missing colors at every vertex, an uncolored edge `e = (u, v)`, and `α ∈ miss_χ(u)`,
`multiVizingFan` returns an `α`-primed multigraph Vizing fan `F` with center `u`, first leaf `v`
(via `e`), every leaf `l` carrying `clrs l.vertex`, in at most `6 * G.deg u + 2 * μ` model steps,
and using at most `(G.deg u - 1) / μ` inductive extension steps. -/
theorem multiVizingFan_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hμ : ∀ x y : V, G.mult x y ≤ μ)
    {clrs : V → Finset ℕ} (hclrs : ∀ x, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = μ)
    {u v : V} {e : E} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {α : ℕ} (hα : α ∈ G.miss κ χ u) :
    let res := G.multiVizingFan κ μ χ clrs u v e α
    G.IsMultiVizingFan κ μ χ res.1 ∧
    res.1.center = u ∧
    res.1.prime = α ∧
    (∀ h, res.1.firstVertex h = v ∧ res.1.firstEdge h = e) ∧
    (∀ l ∈ res.1.leaves, l.colors = clrs l.vertex) ∧
    res.1.leaves.length - 1 ≤ (G.deg u - 1) / μ ∧
    res.2 ≤ 6 * G.deg u + 2 * μ := by
  have huv : u ≠ v := ne_of_ends_eq he hends
  have hdeg_pos : 1 ≤ G.deg u :=
    Finset.card_pos.mpr ⟨e, mem_incident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩⟩
  let C₀ := clrs v
  let leaf₀ : MultiFanLeaf V E := ⟨v, e, C₀, 0⟩
  by_cases htriv : (C₀ ∩ G.miss κ χ u).Nonempty
  · have hunf : G.multiVizingFan κ μ χ clrs u v e α = (⟨u, α, [leaf₀]⟩, 2 * μ + 1) := by
      simp only [multiVizingFan, C₀, leaf₀, htriv, ↓reduceIte]
    dsimp only
    rw [hunf]
    have hF : G.IsMultiVizingFan κ μ χ ⟨u, α, [leaf₀]⟩ := by
      refine ⟨by simp, by simp [MultiVizingFan.leafVertices, leaf₀, huv],
        by simp [MultiVizingFan.leafVertices, leaf₀], hα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl; simp at hl; subst hl; exact (hclrs v).1
      · intro l hl; simp at hl; subst hl; exact (hclrs v).2
      · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
      · exact hnone
      · intro i hi hpos; simp at hi; omega
      · intro i hi; simp at hi
      · intro i j hi hj; simp at hi
      · left; simpa [MultiVizingFan.lastColors, leaf₀] using htriv
    refine ⟨hF, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun l hl => by simp at hl; subst hl; rfl, by simp, by omega⟩
  · let q₀ := (C₀.sort (· ≤ ·)).map (·, 0)
    have hunf : G.multiVizingFan κ μ χ clrs u v e α =
        (⟨u, α, (multiVizingFanLoop G κ μ χ clrs u (G.deg u) [leaf₀] q₀ (3 * μ + 1)).1⟩,
          (multiVizingFanLoop G κ μ χ clrs u (G.deg u) [leaf₀] q₀ (3 * μ + 1)).2) := by
      simp only [multiVizingFan, C₀, leaf₀, htriv, ↓reduceIte, q₀]
    dsimp only
    rw [hunf]
    have hq₀_len : q₀.length = μ := by
      simp only [q₀, List.length_map, Finset.length_sort]
      exact (hclrs v).2
    have hq₀_fst : q₀.map Prod.fst = C₀.sort (· ≤ ·) := by
      simp [q₀, List.map_map, Function.comp_def]
    have hdisj₀ : Disjoint C₀ (G.miss κ χ u) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp htriv)
    have hinit : PartialMultiFanInv G κ μ χ clrs u v e [leaf₀] q₀ := by
      refine ⟨by simp, rfl, by simp [leaf₀, huv], by simp [leaf₀], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl; simp at hl; subst hl; rfl
      · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
      · intro i hi hpos; simp at hi; omega
      · intro l hl; simp at hl; subst hl; exact hdisj₀
      · intro i j hi hj hij; simp at hi hj; omega
      · rw [hq₀_fst]; exact Finset.sort_nodup ..
      · intro cp hcp
        simp only [q₀, List.mem_map] at hcp
        obtain ⟨c', hc', rfl⟩ := hcp
        exact ⟨by simp, (Finset.mem_sort _).mp hc'⟩
      · intro i hi c₀ hc₀ hnot
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        have hmem : c₀ ∈ q₀.map Prod.fst := by
          rw [hq₀_fst]; exact (Finset.mem_sort _).mpr hc₀
        exact absurd hmem hnot
    obtain ⟨hF, hfirst, hcols, hsteps⟩ :=
      multiVizingFanLoop_spec hχ hμ hclrs he hends hnone hα
        (G.deg u) [leaf₀] q₀ (3 * μ + 1) hinit
        (by simp [hq₀_len]; omega) (by simp [hq₀_len]; omega)
    exact ⟨hF, rfl, rfl, hfirst, hcols, hF.length_sub_one_le_div hχ, hsteps⟩

/-- Non-vacuity of the missing-color-set oracle: whenever `deg(x) + μ ≤ κ` for every vertex `x`
(in particular for `κ = Δ + μ`, `μ = G.maxMult`), every vertex has at least `μ` missing colors, so
an oracle `clrs : V → Finset ℕ` always exists. -/
theorem exists_missingColors_fn [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hκ : ∀ x : V, G.deg x + μ ≤ κ) :
    ∃ clrs : V → Finset ℕ, ∀ x : V, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = μ := by
  have hall : ∀ x : V, ∃ C : Finset ℕ, C ⊆ G.miss κ χ x ∧ C.card = μ := by
    intro x
    have hcard := card_miss_add_deg hχ x
    have hle : μ ≤ (G.miss κ χ x).card := by have := hκ x; omega
    exact Finset.exists_subset_card_eq hle
  exact ⟨fun x => (hall x).choose, fun x => (hall x).choose_spec⟩

/-- **Lemma A.3** (Appendix A.1, `[Vizing]`):
Given a multigraph `G` with maximum degree `Δ` and maximum multiplicity `μ = G.maxMult`, a partial
`(Δ + μ)`-edge coloring `χ` (more generally any `κ ≥ Δ + μ`), an uncolored edge `e = (u, v)`, and
`α ∈ miss_χ(u)`:
1. There exists an `α`-primed multigraph Vizing fan `F` with center `u` and first leaf `v` (via
   `e`).
2. Given any missing-color-set oracle `clrs` returning `μ` missing colors at each vertex,
   `multiVizingFan` constructs such a Vizing fan in `≤ 8 * Δ` model steps (`O(Δ)` time) and at
   most `(Δ - 1) / μ ≤ Δ / μ` inductive extension steps. -/
theorem lemma_A_3 [Fintype V] [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hκ : G.maxDeg + G.maxMult ≤ κ)
    {u v : V} {e : E} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {α : ℕ} (hα : α ∈ G.miss κ χ u) :
    (∃ F, G.IsMultiVizingFan κ G.maxMult χ F ∧ F.center = u ∧ F.prime = α ∧
      ∀ h, F.firstVertex h = v ∧ F.firstEdge h = e) ∧
    (∀ clrs : V → Finset ℕ, (∀ x, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = G.maxMult) →
      let res := G.multiVizingFan κ G.maxMult χ clrs u v e α
      G.IsMultiVizingFan κ G.maxMult χ res.1 ∧
      res.1.center = u ∧ res.1.prime = α ∧
      (∀ h, res.1.firstVertex h = v ∧ res.1.firstEdge h = e) ∧
      res.1.leaves.length - 1 ≤ G.maxDeg / G.maxMult ∧
      res.2 ≤ 8 * G.maxDeg) := by
  have hκx : ∀ x : V, G.deg x + G.maxMult ≤ κ := fun x =>
    le_trans (Nat.add_le_add_right (G.deg_le_maxDeg x) _) hκ
  have hμ : ∀ x y : V, G.mult x y ≤ G.maxMult := fun x y => G.mult_le_maxMult x y
  have hdeg_le : G.deg u ≤ G.maxDeg := G.deg_le_maxDeg u
  have hmult_le : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  refine ⟨?_, ?_⟩
  · obtain ⟨clrs, hclrs⟩ := exists_missingColors_fn hχ hκx
    have h := multiVizingFan_spec hχ hμ hclrs he hends hnone hα
    exact ⟨(G.multiVizingFan κ G.maxMult χ clrs u v e α).1, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro clrs hclrs
    have h := multiVizingFan_spec hχ hμ hclrs he hends hnone hα
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · exact le_trans h.2.2.2.2.2.1 (Nat.div_le_div_right (by omega))
    · have hsteps := h.2.2.2.2.2.2; omega

end EdgeGraph

end Vizing
