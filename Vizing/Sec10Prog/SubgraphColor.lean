module

public import Vizing.Coloring.Graph
public import Vizing.Graph.EulerModel
public import Vizing.Final.EulerColorArith
public import WordRAM.Sep.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgraph coloring representation, Euler recursion tree, and linear pool sizing

Shared mathematical and separation-logic infrastructure for the Section 10 and Appendix A
`Euler-Color` WordRAM programs (`Vizing/Sec10Prog/`):

* **Subgraph & coloring bridges** (`subFinset`, `subEdgeGraph`, `colOfList`, `AgreeOutsideSub`):
  connect a subgraph index list `sub : List ℕ` (duplicate-free, entries `< es.length`) and a global
  edge-color array `col : List ℕ` (`0` = uncolored, `1..κ` = colored) to the `EdgeGraph`
  representation `(EdgeGraph.ofEdgeList es hloop).restrict (subFinset es sub) _` used by
  `Vizing/Final/`.
* **Deterministic recursion tree** (`eulerTreeNodes`, `eulerTreeNodes_spec`):
  records the post-order sequence of `(m_H, Δ_H)` pairs across all internal nodes (`Δ_H ≥ 3`) of
  the deterministic Euler-partition recursion (`eulerPartitionModel`), and proves the exact
  `S_α`, `S_ratio`, and `min β_H / (2 α_H)` bounds required by `lemma_10_4_tail_ennreal` and
  `lemma_A_10_tail_ennreal`.
* **Linear-space pool sizing** (`eulerPoolSize`, `eulerPoolSize_rec_le`, `eulerPoolSize_linear_le`):
  proves that a single contiguous zeroed scratch arena of size `2 * B * m + C₀ + B * depth ≤ O(m)`
  holds the live `sub₁, sub₂` stack frames plus the active `eulerPartition`, combine, and
  `Extend-To` workspace across the entire recursion.
-/

@[expose] public section

open WordRAM WordRAM.Sep Finset
open scoped BigOperators

namespace Vizing

/-! ### Subgraph `EdgeGraph` and global coloring-array bridges -/

section SubgraphBridge

variable {n : ℕ}

/-- The finset of edge indices in `Fin es.length` named by `sub : List ℕ`. -/
def subFinset (es : List (Fin n × Fin n)) (sub : List ℕ) : Finset (Fin es.length) :=
  (sub.filterMap fun i => if h : i < es.length then some (⟨i, h⟩ : Fin es.length) else none).toFinset

theorem mem_subFinset_iff (es : List (Fin n × Fin n)) (sub : List ℕ) (e : Fin es.length) :
    e ∈ subFinset es sub ↔ e.val ∈ sub := by
  simp only [subFinset, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, he⟩
    split_ifs at he with hlt
    simp only [Option.some.injEq] at he
    cases he
    exact hi
  · intro he
    exact ⟨e.val, he, by simp [e.isLt]⟩

/-- The `EdgeGraph` of the subgraph `(es, sub)` as a restriction of `EdgeGraph.ofEdgeList es hloop`. -/
def subEdgeGraph (es : List (Fin n × Fin n)) (hloop : IsLoopless es) (sub : List ℕ) :
    EdgeGraph (Fin n) (Fin es.length) :=
  (EdgeGraph.ofEdgeList es hloop).restrict (subFinset es sub) (Finset.subset_univ _)

theorem subEdgeGraph_edges (es : List (Fin n × Fin n)) (hloop : IsLoopless es) (sub : List ℕ) :
    (subEdgeGraph es hloop sub).edges = subFinset es sub := rfl

theorem subEdgeGraph_ends (es : List (Fin n × Fin n)) (hloop : IsLoopless es) (sub : List ℕ)
    (e : Fin es.length) :
    (subEdgeGraph es hloop sub).ends e = s((es.get e).1, (es.get e).2) := rfl

theorem subEdgeGraph_isSimple {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (hsimp : (EdgeGraph.ofEdgeList es hloop).IsSimple) (sub : List ℕ) :
    (subEdgeGraph es hloop sub).IsSimple :=
  hsimp.restrict (subFinset es sub) (Finset.subset_univ _)

theorem subFinset_card {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length) :
    (subFinset es sub).card = sub.length := by
  have hfm : (sub.filterMap fun i =>
      if h : i < es.length then some (⟨i, h⟩ : Fin es.length) else none) =
      sub.pmap (fun i hi => (⟨i, hi⟩ : Fin es.length)) hsub := by
    induction sub with
    | nil => rfl
    | cons i t ih =>
      have hi : i < es.length := hsub i (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < es.length := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.filterMap_cons, hi, ↓reduceDIte, List.pmap]
      exact congrArg _ (ih hndt ht)
  have hnd_pmap : (sub.pmap (fun i hi => (⟨i, hi⟩ : Fin es.length)) hsub).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [List.getElem_pmap, Fin.mk.injEq] at hab
    have ha : a.val < sub.length := by simpa [List.length_pmap] using a.isLt
    have hb : b.val < sub.length := by simpa [List.length_pmap] using b.isLt
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  unfold subFinset
  rw [hfm, List.toFinset_card_of_nodup hnd_pmap, List.length_pmap]

theorem subEdgeGraph_edges_card {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length) :
    (subEdgeGraph es hloop sub).edges.card = sub.length :=
  subFinset_card hnd hsub

private theorem subFinset_filter_card_eq_countP {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length)
    (pE : Fin es.length → Bool) (pP : Fin n × Fin n → Bool)
    (hcompat : ∀ (e : Fin es.length), pE e = pP (es[e.val]'e.isLt)) :
    ((subFinset es sub).filter fun e => pE e = true).card =
      (subgraphEdges es sub).countP pP := by
  let mapped : List (Fin es.length) := sub.pmap (fun i hi => (⟨i, hi⟩ : Fin es.length)) hsub
  have hnd_m : mapped.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [mapped, List.getElem_pmap, Fin.mk.injEq] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  have hset : subFinset es sub = mapped.toFinset := by
    ext e
    rw [mem_subFinset_iff, List.mem_toFinset]
    simp only [mapped, List.mem_pmap]
    constructor
    · intro he; exact ⟨e.val, he, Fin.ext rfl⟩
    · rintro ⟨i, hi, heq⟩; cases heq; exact hi
  have h1 : ((subFinset es sub).filter fun e => pE e = true).card = mapped.countP pE := by
    rw [hset, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_m.filter pE)]
    congr 1; ext e; simp [List.mem_toFinset]
  rw [h1]
  have hlen : mapped.length = (subgraphEdges es sub).length := by
    rw [List.length_pmap, subgraphEdges_length hsub]
  have haux : ∀ (l₁ : List (Fin es.length)) (l₂ : List (Fin n × Fin n)) (hl : l₁.length = l₂.length),
      (∀ (k : ℕ) (hk : k < l₁.length), pE (l₁[k]'hk) = pP (l₂[k]'(hl ▸ hk))) →
      l₁.countP pE = l₂.countP pP := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl _
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons a t ih =>
      intro l₂ hl hc
      cases l₂ with
      | nil => simp at hl
      | cons b s =>
        have h0 : pE a = pP b := hc 0 (Nat.zero_lt_succ _)
        rw [List.countP_cons, List.countP_cons, h0,
          ih s (by simpa using hl) (fun k hk => hc (k + 1) (Nat.succ_lt_succ hk))]
  refine haux mapped (subgraphEdges es sub) hlen fun k hk => ?_
  have hk' : k < sub.length := by simpa [mapped, List.length_pmap] using hk
  rw [subgraphEdges_getElem hsub hk']
  simpa [mapped] using hcompat ⟨sub[k]'hk', hsub _ (List.getElem_mem hk')⟩

theorem subEdgeGraph_deg {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length) (v : Fin n) :
    (subEdgeGraph es hloop sub).deg v = multiDegree (subgraphEdges es sub) v := by
  unfold EdgeGraph.deg EdgeGraph.incident subEdgeGraph EdgeGraph.restrict EdgeGraph.ofEdgeList
    multiDegree
  dsimp only
  have hfilt : ((subFinset es sub).filter fun e => v ∈ s((es.get e).1, (es.get e).2)) =
      ((subFinset es sub).filter fun e => decide (v ∈ s((es.get e).1, (es.get e).2)) = true) := by
    ext e; simp
  rw [hfilt]
  refine subFinset_filter_card_eq_countP hnd hsub
    (fun e => decide (v ∈ s((es.get e).1, (es.get e).2)))
    (fun p => decide (p.1 = v ∨ p.2 = v)) fun e => ?_
  simp only [decide_eq_decide, Sym2.mem_iff, List.get_eq_getElem]
  tauto

theorem subEdgeGraph_maxDeg {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length) :
    (subEdgeGraph es hloop sub).maxDeg = multiMaxDegree (subgraphEdges es sub) := by
  apply Nat.le_antisymm
  · rw [EdgeGraph.maxDeg, Finset.sup_le_iff]
    intro v _
    rw [subEdgeGraph_deg hnd hsub v]
    exact multiDegree_le_multiMaxDegree _ v
  · rw [multiMaxDegree_le_iff]
    intro v
    rw [← subEdgeGraph_deg hnd hsub v]
    exact (subEdgeGraph es hloop sub).deg_le_maxDeg v

theorem subEdgeGraph_mult {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length) (u v : Fin n) :
    (subEdgeGraph es hloop sub).mult u v = edgeMultiplicity (subgraphEdges es sub) u v := by
  unfold EdgeGraph.mult subEdgeGraph EdgeGraph.restrict EdgeGraph.ofEdgeList edgeMultiplicity
  dsimp only
  have hfilt : ((subFinset es sub).filter fun e => s((es.get e).1, (es.get e).2) = s(u, v)) =
      ((subFinset es sub).filter fun e =>
        decide (s((es.get e).1, (es.get e).2) = s(u, v)) = true) := by
    ext e; simp
  rw [hfilt]
  refine subFinset_filter_card_eq_countP hnd hsub
    (fun e => decide (s((es.get e).1, (es.get e).2) = s(u, v)))
    (fun p => decide (s(p.1, p.2) = s(u, v))) fun e => by simp [List.get_eq_getElem]

theorem subEdgeGraph_maxMult {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {sub : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length) :
    (subEdgeGraph es hloop sub).maxMult = maxEdgeMultiplicity (subgraphEdges es sub) := by
  apply Nat.le_antisymm
  · rw [EdgeGraph.maxMult, Finset.sup_le_iff]
    intro e _
    have h1 : (subEdgeGraph es hloop sub).mult (es.get e).1 (es.get e).2 =
        edgeMultiplicity (subgraphEdges es sub) (es.get e).1 (es.get e).2 :=
      subEdgeGraph_mult hnd hsub _ _
    change (subEdgeGraph es hloop sub).mult (es.get e).1 (es.get e).2 ≤ _
    rw [h1]
    exact edgeMultiplicity_le_maxEdgeMultiplicity _ _ _
  · rw [maxEdgeMultiplicity_le_iff]
    intro u v
    rw [← subEdgeGraph_mult hnd hsub u v]
    exact (subEdgeGraph es hloop sub).mult_le_maxMult u v

theorem subFinset_partition_of_perm {es : List (Fin n × Fin n)} {sub sub₁ sub₂ : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x < es.length)
    (hperm : (sub₁ ++ sub₂).Perm sub) :
    sub₁.Nodup ∧ sub₂.Nodup ∧
    (∀ x ∈ sub₁, x < es.length) ∧ (∀ x ∈ sub₂, x < es.length) ∧
    Disjoint (subFinset es sub₁) (subFinset es sub₂) ∧
    subFinset es sub₁ ∪ subFinset es sub₂ = subFinset es sub := by
  have hnd12 : (sub₁ ++ sub₂).Nodup := hperm.nodup_iff.mpr hnd
  rw [List.nodup_append] at hnd12
  refine ⟨hnd12.1, hnd12.2.1, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hsub x (hperm.mem_iff.mp (List.mem_append_left sub₂ hx))
  · intro x hx; exact hsub x (hperm.mem_iff.mp (List.mem_append_right sub₁ hx))
  · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rw [mem_subFinset_iff] at h1 h2
    exact hnd12.2.2 e.val h1 e.val h2 rfl
  · ext e
    simp only [Finset.mem_union, mem_subFinset_iff, ← List.mem_append]
    exact hperm.mem_iff

theorem subEdgeGraph_restrict_eq {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub sub₁ : List ℕ} (h1 : subFinset es sub₁ ⊆ (subEdgeGraph es hloop sub).edges) :
    (subEdgeGraph es hloop sub).restrict (subFinset es sub₁) h1 =
      subEdgeGraph es hloop sub₁ := rfl

/-! ### Global coloring-array interpretation -/

/-- Interpret a flat color array `col : List ℕ` (indexed by global edge ID `0..m-1`, with `0` =
uncolored and `c ≥ 1` = color `c`) as a partial coloring `Fin m → Option ℕ`. -/
def colOfList (m : ℕ) (col : List ℕ) (e : Fin m) : Option ℕ :=
  if col.getD e.val 0 = 0 then none else some (col.getD e.val 0)

theorem colOfList_eq_none_iff {m : ℕ} {col : List ℕ} {e : Fin m} :
    colOfList m col e = none ↔ col.getD e.val 0 = 0 := by
  unfold colOfList
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => (by cases h1), fun h1 => absurd h1 h⟩

theorem colOfList_eq_some_iff {m : ℕ} {col : List ℕ} {e : Fin m} {c : ℕ} :
    colOfList m col e = some c ↔ col.getD e.val 0 = c ∧ c ≠ 0 := by
  unfold colOfList
  split_ifs with h
  · exact ⟨fun h1 => (by cases h1), fun ⟨h1, h2⟩ => absurd (h1.symm.trans h) h2⟩
  · simp only [Option.some.injEq]
    exact ⟨fun he => ⟨he, he ▸ h⟩, fun ⟨he, _⟩ => he⟩

/-- Two global color arrays agree on every edge index outside `sub`. -/
def AgreeOutsideSub (sub : List ℕ) (col₁ col₂ : List ℕ) : Prop :=
  col₁.length = col₂.length ∧ ∀ i < col₁.length, i ∉ sub → col₁.getD i 0 = col₂.getD i 0

theorem AgreeOutsideSub.refl (sub col : List ℕ) : AgreeOutsideSub sub col col :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem AgreeOutsideSub.trans {sub col₁ col₂ col₃ : List ℕ}
    (h12 : AgreeOutsideSub sub col₁ col₂) (h23 : AgreeOutsideSub sub col₂ col₃) :
    AgreeOutsideSub sub col₁ col₃ :=
  ⟨h12.1.trans h23.1, fun i hi hnot =>
    (h12.2 i hi hnot).trans (h23.2 i (h12.1 ▸ hi) hnot)⟩

theorem AgreeOutsideSub.mono {sub₁ sub₂ col₁ col₂ : List ℕ}
    (hsub : ∀ x ∈ sub₁, x ∈ sub₂) (h : AgreeOutsideSub sub₁ col₁ col₂) :
    AgreeOutsideSub sub₂ col₁ col₂ :=
  ⟨h.1, fun i hi hnot => h.2 i hi fun hmem => hnot (hsub i hmem)⟩

theorem colOfList_eq_on_sub_of_agreeOutside {es : List (Fin n × Fin n)} {sub₁ sub₂ : List ℕ}
    {col₁ col₂ : List ℕ} (hlen : col₁.length = es.length)
    (hdisj : ∀ x ∈ sub₁, x ∉ sub₂)
    (hagree : AgreeOutsideSub sub₂ col₁ col₂) :
    ∀ e ∈ subFinset es sub₁, colOfList es.length col₁ e = colOfList es.length col₂ e := by
  intro e he
  rw [mem_subFinset_iff] at he
  have hval := hagree.2 e.val (hlen.symm ▸ e.isLt) (hdisj e.val he)
  simp only [colOfList, hval]

theorem isPartialColoring_congr_on_edges {V E : Type*} [DecidableEq E]
    {H : EdgeGraph V E} {κ : ℕ} {χ₁ χ₂ : E → Option ℕ}
    (hagree : ∀ e ∈ H.edges, χ₁ e = χ₂ e) :
    H.IsPartialColoring κ χ₁ ↔ H.IsPartialColoring κ χ₂ := by
  constructor <;> intro h
  · exact ⟨fun e he c hc => h.1 e he c ((hagree e he).trans hc),
      fun e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂ =>
        h.2 e₁ he₁ e₂ he₂ hne hadj c ((hagree e₁ he₁).trans hc₁) ((hagree e₂ he₂).trans hc₂)⟩
  · exact ⟨fun e he c hc => h.1 e he c ((hagree e he).symm.trans hc),
      fun e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂ =>
        h.2 e₁ he₁ e₂ he₂ hne hadj c ((hagree e₁ he₁).symm.trans hc₁) ((hagree e₂ he₂).symm.trans hc₂)⟩

theorem uncolored_congr_on_edges {V E : Type*} [DecidableEq E]
    {H : EdgeGraph V E} {χ₁ χ₂ : E → Option ℕ}
    (hagree : ∀ e ∈ H.edges, χ₁ e = χ₂ e) :
    H.uncolored χ₁ = H.uncolored χ₂ := by
  ext e
  simp only [EdgeGraph.mem_uncolored]
  exact ⟨fun ⟨he, h1⟩ => ⟨he, (hagree e he).symm.trans h1⟩,
    fun ⟨he, h2⟩ => ⟨he, (hagree e he).trans h2⟩⟩

end SubgraphBridge

/-! ### Deterministic Euler-partition recursion tree (`eulerTreeNodes`) -/

section RecursionTree

/-- Post-order list of `(m_H, Δ_H)` pairs for all internal nodes (`Δ_H ≥ 3`) in the deterministic
Euler-partition recursion tree rooted at `(es, sub)`.

Because `eulerPartitionModel` is completely deterministic, the recursion tree — and hence the
stage count `k` and per-stage tail parameters `(α_i, β_i)` for `OMeetsStages` — depends only on
`(es, sub)`, not on any random coloring choices. -/
def eulerTreeNodes {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (sub : List ℕ) : List (ℕ × ℕ) :=
  if h : multiMaxDegree (subgraphEdges es sub) ≤ 2 ∨ ¬ (∀ x ∈ sub, x < es.length) then
    []
  else
    let ΔH := multiMaxDegree (subgraphEdges es sub)
    let sp := eulerPartitionModel es sub
    have hsub : ∀ x ∈ sub, x < es.length := by
      push Not at h; exact h.2
    have hΔ3 : 3 ≤ ΔH := by
      push Not at h; omega
    have hspec := eulerPartitionModel_spec hloop hsub
    have _hdec₁ : multiMaxDegree (subgraphEdges es sp.1) < ΔH := by
      have hle : multiMaxDegree (subgraphEdges es sp.1) ≤
          (if ΔH = 0 then 0 else ΔH / 2 + 1) := hspec.2.2.2.2.2.2.2.1
      have hne : ΔH ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hle
      omega
    have _hdec₂ : multiMaxDegree (subgraphEdges es sp.2) < ΔH := by
      have hle : multiMaxDegree (subgraphEdges es sp.2) ≤
          (if ΔH = 0 then 0 else ΔH / 2 + 1) := hspec.2.2.2.2.2.2.2.2.1
      have hne : ΔH ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hle
      omega
    eulerTreeNodes es hloop sp.1 ++ eulerTreeNodes es hloop sp.2 ++ [(sub.length, ΔH)]
termination_by multiMaxDegree (subgraphEdges es sub)

theorem eulerTreeNodes_base {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {sub : List ℕ} (hle : multiMaxDegree (subgraphEdges es sub) ≤ 2) :
    eulerTreeNodes es hloop sub = [] := by
  unfold eulerTreeNodes
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl hle))]

theorem eulerTreeNodes_step {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {sub : List ℕ} (hsub : ∀ x ∈ sub, x < es.length)
    (hΔ3 : 3 ≤ multiMaxDegree (subgraphEdges es sub)) :
    eulerTreeNodes es hloop sub =
      eulerTreeNodes es hloop (eulerPartitionModel es sub).1 ++
      eulerTreeNodes es hloop (eulerPartitionModel es sub).2 ++
      [(sub.length, multiMaxDegree (subgraphEdges es sub))] := by
  have hcond : ¬ (multiMaxDegree (subgraphEdges es sub) ≤ 2 ∨ ¬ (∀ x ∈ sub, x < es.length)) := by
    push Not; exact ⟨by omega, hsub⟩
  conv_lhs => unfold eulerTreeNodes
  rw [dite_eq_right_of_eq_false (eq_false hcond)]

theorem eulerTreeNodes_ne_nil {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {sub : List ℕ} (hsub : ∀ x ∈ sub, x < es.length)
    (hΔ3 : 3 ≤ multiMaxDegree (subgraphEdges es sub)) :
    eulerTreeNodes es hloop sub ≠ [] := by
  rw [eulerTreeNodes_step es hloop hsub hΔ3]
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- Per-stage `α` vector for `eulerTreeNodes es hloop sub`. -/
def eulerTreeAlpha (C4 : ℕ) (nodes : List (ℕ × ℕ)) (i : Fin nodes.length) : ℝ :=
  eulerAlpha C4 (nodes[i.val]'i.isLt).1

/-- Per-stage `β` vector for `eulerTreeNodes es hloop sub`. -/
noncomputable def eulerTreeBeta (nodes : List (ℕ × ℕ)) (i : Fin nodes.length) : ℝ :=
  eulerBeta (nodes[i.val]'i.isLt).1 (nodes[i.val]'i.isLt).2

/-- Deterministic overhead upper bound for a subproblem of `m'` edges and degree bound `B`,
matching `eulerColorRec_spec` (`Vizing/Final/EulerColor.lean`). -/
def eulerDetBound (Cnode m' B : ℕ) : ℕ :=
  Cnode * ((eulerExactDepth B + 1) * m' + (2 ^ (eulerExactDepth B + 1) - 1))

theorem eulerDetBound_base (Cnode m' B : ℕ) :
    Cnode * (m' + 1) ≤ eulerDetBound Cnode m' B := by
  unfold eulerDetBound
  apply Nat.mul_le_mul_left Cnode
  have h2pow : 2 ≤ 2 ^ (eulerExactDepth B + 1) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ eulerExactDepth B + 1)
    simpa using this
  have hm : m' ≤ (eulerExactDepth B + 1) * m' := by
    simpa using Nat.mul_le_mul_right m' (by omega : 1 ≤ eulerExactDepth B + 1)
  omega

theorem eulerDetBound_step {Cnode m' m₁ m₂ B : ℕ} (hB3 : 3 ≤ B) (hm : m₁ + m₂ = m') :
    Cnode * (m' + 1) + eulerDetBound Cnode m₁ (B / 2 + 1) + eulerDetBound Cnode m₂ (B / 2 + 1) =
      eulerDetBound Cnode m' B := by
  unfold eulerDetBound
  have hk : eulerExactDepth (B / 2 + 1) + 1 = eulerExactDepth B := eulerExactDepth_step hB3
  set k := eulerExactDepth B
  set k' := eulerExactDepth (B / 2 + 1)
  have hpow_ge : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
  have hinner : (k + 1) * m' + (2 ^ (k + 1) - 1) =
      (m' + 1) + ((k' + 1) * m₁ + (2 ^ (k' + 1) - 1)) +
        ((k' + 1) * m₂ + (2 ^ (k' + 1) - 1)) := by
    have hk1 : k + 1 = (k' + 1) + 1 := by omega
    rw [hk1, pow_succ]
    have h1' : ((k' + 1) + 1) * m' = m' + (k' + 1) * m₁ + (k' + 1) * m₂ := by
      rw [← hm]; ring
    omega
  rw [hinner]
  ring

theorem eulerDetBound_top {Cnode m Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hΔm : Δ ≤ m) :
    eulerDetBound Cnode m Δ ≤ 6 * Cnode * eulerExactDepth Δ * m := by
  unfold eulerDetBound
  set D := eulerExactDepth Δ
  have hD_pos : 1 ≤ D := eulerExactDepth_pos hΔ3
  have h2pow : 2 ^ (D + 1) - 1 ≤ 4 * m := by
    have h2D : 2 ^ D ≤ 2 * (Δ - 2) := two_pow_eulerExactDepth_le hΔ3
    rw [pow_succ]
    omega
  have hinner : (D + 1) * m + (2 ^ (D + 1) - 1) ≤ 6 * D * m := by
    have h1 : (D + 1) * m = D * m + m := Nat.succ_mul D m
    have h2 : m ≤ D * m := by simpa using Nat.mul_le_mul_right m hD_pos
    have h3 : 4 * m ≤ 4 * (D * m) := Nat.mul_le_mul_left 4 h2
    have h4 : 6 * D * m = D * m + D * m + 4 * (D * m) := by ring
    omega
  calc Cnode * ((D + 1) * m + (2 ^ (D + 1) - 1))
      ≤ Cnode * (6 * D * m) := Nat.mul_le_mul_left Cnode hinner
    _ = 6 * Cnode * D * m := by ring

private theorem fin_sum_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l[i.val]'i.isLt)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), f ((a :: t)[i.val]'i.isLt)) = f a + (t.map f).sum
    rw [Fin.sum_univ_succ]
    congr 1

/-- Strong-induction invariant for the deterministic recursion tree `eulerTreeNodes`:
bounds every node's `(m_i, Δ_i)`, the total `S_α`, and the total `S_ratio` matching
`eulerColorRec_spec` and `multiEulerColorRec_spec`. -/
theorem eulerTreeNodes_spec {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {C4 : ℕ} (hC4 : 1 ≤ C4) :
    ∀ (B : ℕ) (sub : List ℕ),
      (∀ x ∈ sub, x < es.length) →
      multiMaxDegree (subgraphEdges es sub) ≤ B →
      let nodes := eulerTreeNodes es hloop sub
      let k := eulerExactDepth B
      (∀ p ∈ nodes, 3 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≤ B) ∧
      (nodes.map fun p => eulerAlpha C4 p.1).sum ≤ (C4 : ℝ) * (k : ℝ) * (sub.length : ℝ) ∧
      2 * (nodes.map fun p => eulerAlpha C4 p.1 / eulerBeta p.1 p.2).sum ≤
        400 * (C4 : ℝ) * ((∑ j ∈ Finset.range k, 2 ^ j * deltaHat B j : ℕ) : ℝ) := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro sub hsub hB
    set ΔH := multiMaxDegree (subgraphEdges es sub)
    by_cases hbase : ΔH ≤ 2
    · rw [eulerTreeNodes_base es hloop hbase]
      refine ⟨fun _ h => by simp at h, ?_, ?_⟩
      · simp only [List.map_nil, List.sum_nil]; positivity
      · simp only [List.map_nil, List.sum_nil, mul_zero]; positivity
    · have hΔ3 : 3 ≤ ΔH := by omega
      have hB3 : 3 ≤ B := by omega
      have hΔm : ΔH ≤ sub.length := by
        rw [← subgraphEdges_length hsub]
        exact (multiMaxDegree_le_iff _ _).mpr fun v => by
          unfold multiDegree
          exact List.countP_le_length
      have hm_pos : 1 ≤ sub.length := by omega
      set B' := B / 2 + 1
      have hB'_lt : B' < B := by omega
      have hstep := eulerTreeNodes_step es hloop hsub hΔ3
      set sp := eulerPartitionModel es sub
      set sub₁ := sp.1
      set sub₂ := sp.2
      have hsp := eulerPartitionModel_spec hloop hsub
      have hperm : (sub₁ ++ sub₂).Perm sub := hsp.1
      have hsub₁ : ∀ x ∈ sub₁, x < es.length := fun x hx =>
        hsub x (hperm.mem_iff.mp (List.mem_append_left sub₂ hx))
      have hsub₂ : ∀ x ∈ sub₂, x < es.length := fun x hx =>
        hsub x (hperm.mem_iff.mp (List.mem_append_right sub₁ hx))
      have hm_sum : sub₁.length + sub₂.length = sub.length := by
        have := hperm.length_eq
        simpa [List.length_append] using this
      have hΔ₁_H : multiMaxDegree (subgraphEdges es sub₁) ≤ ΔH / 2 + 1 := by
        have h := hsp.2.2.2.2.2.2.2.1
        have hne : ΔH ≠ 0 := by omega
        simp only [ΔH, hne, ↓reduceIte] at h
        exact h
      have hΔ₂_H : multiMaxDegree (subgraphEdges es sub₂) ≤ ΔH / 2 + 1 := by
        have h := hsp.2.2.2.2.2.2.2.2.1
        have hne : ΔH ≠ 0 := by omega
        simp only [ΔH, hne, ↓reduceIte] at h
        exact h
      have hB₁ : multiMaxDegree (subgraphEdges es sub₁) ≤ B' :=
        le_trans hΔ₁_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hB₂ : multiMaxDegree (subgraphEdges es sub₂) ≤ B' :=
        le_trans hΔ₂_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hih₁ := ih B' hB'_lt sub₁ hsub₁ hB₁
      have hih₂ := ih B' hB'_lt sub₂ hsub₂ hB₂
      set k := eulerExactDepth B
      set k' := eulerExactDepth B'
      have hk_eq : k' + 1 = k := eulerExactDepth_step hB3
      dsimp only at hstep hih₁ hih₂ ⊢
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (h1 | h2) | rfl
        · have hp1 := hih₁.1 p h1
          exact ⟨hp1.1, hp1.2.1, le_trans hp1.2.2 hB'_lt.le⟩
        · have hp2 := hih₂.1 p h2
          exact ⟨hp2.1, hp2.2.1, le_trans hp2.2.2 hB'_lt.le⟩
        · exact ⟨hΔ3, hΔm, hB⟩
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hkR : (k : ℝ) = (k' : ℝ) + 1 := by exact_mod_cast hk_eq.symm
        have hmR : (sub₁.length : ℝ) + (sub₂.length : ℝ) = (sub.length : ℝ) := by
          exact_mod_cast hm_sum
        have heq : (C4 : ℝ) * (k : ℝ) * (sub.length : ℝ) =
            (C4 : ℝ) * (k' : ℝ) * (sub₁.length : ℝ) +
            (C4 : ℝ) * (k' : ℝ) * (sub₂.length : ℝ) + eulerAlpha C4 sub.length := by
          unfold eulerAlpha; rw [hkR, ← hmR]; ring
        have h1 := hih₁.2.1
        have h2 := hih₂.2.1
        linarith
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hrange_shift : (∑ j ∈ Finset.range k, 2 ^ j * deltaHat B j) =
            B + 2 * (∑ j ∈ Finset.range k', 2 ^ j * deltaHat B' j) := by
          rw [← hk_eq, Finset.sum_range_succ']
          simp only [pow_zero, one_mul, deltaHat_zero]
          rw [add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← deltaHat_shift B j, pow_succ']
          ring
        rw [hrange_shift, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        have hroot := (euler_ratio_bounds hC4 hm_pos (by omega : 1 ≤ ΔH) hB).2
        have hBR : (ΔH : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have hC4_nn : (0 : ℝ) ≤ (C4 : ℝ) := Nat.cast_nonneg _
        nlinarith [hih₁.2.2, hih₂.2.2]

/-- Top-level summary of `eulerTreeNodes` when `3 ≤ Δ`: every `Fin`-indexed property required by
`lemma_10_4_tail_ennreal` / `lemma_A_10_tail_ennreal` and `eulerT0_le`. -/
theorem eulerTreeNodes_top_bounds {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    {sub : List ℕ} (hsub : ∀ x ∈ sub, x < es.length)
    {C4 : ℕ} (hC4 : 1 ≤ C4) (hΔ3 : 3 ≤ multiMaxDegree (subgraphEdges es sub)) :
    let Δ := multiMaxDegree (subgraphEdges es sub)
    let m := sub.length
    let D := eulerExactDepth Δ
    let nodes := eulerTreeNodes es hloop sub
    1 ≤ nodes.length ∧
    (∀ i : Fin nodes.length, 0 < eulerTreeAlpha C4 nodes i) ∧
    (∀ i : Fin nodes.length, 0 < eulerTreeBeta nodes i) ∧
    (∀ i : Fin nodes.length,
      1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤
        eulerTreeBeta nodes i / (2 * eulerTreeAlpha C4 nodes i)) ∧
    (∑ i : Fin nodes.length, eulerTreeAlpha C4 nodes i) ≤ (C4 : ℝ) * (D : ℝ) * (m : ℝ) ∧
    2 * (∑ i : Fin nodes.length, eulerTreeAlpha C4 nodes i / eulerTreeBeta nodes i) ≤
      1200 * (C4 : ℝ) * (D : ℝ) * (m : ℝ) := by
  intro Δ m D nodes
  have hspec := eulerTreeNodes_spec es hloop hC4 Δ sub hsub le_rfl
  dsimp only at hspec
  have hne : nodes ≠ [] := eulerTreeNodes_ne_nil es hloop hsub hΔ3
  have hlen_pos : 1 ≤ nodes.length := by
    cases h : nodes with
    | nil => exact absurd h hne
    | cons _ _ => simp
  have hΔm : Δ ≤ m := by
    have : (subgraphEdges es sub).length = m := subgraphEdges_length hsub
    rw [← this]
    exact (multiMaxDegree_le_iff _ _).mpr fun v => List.countP_le_length
  have hC4_pos : (0 : ℝ) < (C4 : ℝ) := by exact_mod_cast (by omega : 0 < C4)
  refine ⟨hlen_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hp := hspec.1 (nodes[i.val]'i.isLt) (List.getElem_mem i.isLt)
    unfold eulerTreeAlpha eulerAlpha
    have hm_pos : (0 : ℝ) < ((nodes[i.val]'i.isLt).1 : ℝ) := by exact_mod_cast (by omega : 0 < (nodes[i.val]'i.isLt).1)
    positivity
  · intro i
    have hp := hspec.1 (nodes[i.val]'i.isLt) (List.getElem_mem i.isLt)
    unfold eulerTreeBeta eulerBeta
    have hceil : (0 : ℝ) < (ceilDiv (nodes[i.val]'i.isLt).1 (nodes[i.val]'i.isLt).2 : ℝ) := by
      exact_mod_cast ceilDiv_pos (by omega : 1 ≤ (nodes[i.val]'i.isLt).1) (by omega : 1 ≤ (nodes[i.val]'i.isLt).2)
    positivity
  · intro i
    have hp := hspec.1 (nodes[i.val]'i.isLt) (List.getElem_mem i.isLt)
    exact (euler_ratio_bounds hC4 (by omega) (by omega) hp.2.2).1
  · rw [show (∑ i : Fin nodes.length, eulerTreeAlpha C4 nodes i) =
        (nodes.map fun p => eulerAlpha C4 p.1).sum from
      fin_sum_eq_list_map_sum nodes (fun p => eulerAlpha C4 p.1)]
    exact hspec.2.1
  · rw [show (∑ i : Fin nodes.length, eulerTreeAlpha C4 nodes i / eulerTreeBeta nodes i) =
        (nodes.map fun p => eulerAlpha C4 p.1 / eulerBeta p.1 p.2).sum from
      fin_sum_eq_list_map_sum nodes (fun p => eulerAlpha C4 p.1 / eulerBeta p.1 p.2)]
    have hsum_lvl : ∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j ≤ 3 * D * Δ :=
      sum_level_deltaHat_le hΔ3
    have hsum_lvl_m : ∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j ≤ 3 * D * m :=
      le_trans hsum_lvl (Nat.mul_le_mul_left (3 * D) hΔm)
    have h2 : ((∑ j ∈ Finset.range D, 2 ^ j * deltaHat Δ j : ℕ) : ℝ) ≤
        3 * (D : ℝ) * (m : ℝ) := by exact_mod_cast hsum_lvl_m
    nlinarith [hspec.2.2]

end RecursionTree

/-! ### Linear-space pool sizing and `Assn.list` split helpers -/

section PoolSizing

/-- Contiguous zeroed scratch pool size for `Euler-Color` on a subproblem of `m'` edges with
recursion depth bound `depth`, given slope `B` and base constant `C0`.

For any `B ≥ 2` and `m₁ ≤ (m' + 1) / 2`, reserving `m'` cells for `(sub₁, sub₂)` leaves at least
`eulerPoolSize B C0 m₁ depth` cells for both children (which reuse the same slice sequentially). -/
def eulerPoolSize (B C0 m' depth : ℕ) : ℕ :=
  2 * B * m' + C0 + B * depth

theorem eulerPoolSize_rec_le {B C0 m' m₁ depth : ℕ} (hB : 1 ≤ B) (hm₁ : 2 * m₁ ≤ m' + 1) :
    m' + eulerPoolSize B C0 m₁ depth ≤ eulerPoolSize B C0 m' (depth + 1) := by
  unfold eulerPoolSize
  have h1 : 2 * B * m₁ ≤ B * (m' + 1) := by
    calc 2 * B * m₁ = B * (2 * m₁) := by ring
      _ ≤ B * (m' + 1) := Nat.mul_le_mul_left B hm₁
  have h2 : B * (m' + 1) = B * m' + B := Nat.mul_succ B m'
  have h3 : B * (depth + 1) = B * depth + B := Nat.mul_succ B depth
  have h4 : m' ≤ B * m' := by simpa using Nat.mul_le_mul_right m' hB
  have h5 : 2 * B * m' = B * m' + B * m' := by ring
  omega

theorem eulerPoolSize_mono_m {B C0 m₁ m₂ depth : ℕ} (hm : m₁ ≤ m₂) :
    eulerPoolSize B C0 m₁ depth ≤ eulerPoolSize B C0 m₂ depth := by
  unfold eulerPoolSize
  have := Nat.mul_le_mul_left (2 * B) hm
  omega

theorem eulerPoolSize_mono_depth {B C0 m' d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    eulerPoolSize B C0 m' d₁ ≤ eulerPoolSize B C0 m' d₂ := by
  unfold eulerPoolSize
  have := Nat.mul_le_mul_left B hd
  omega

theorem eulerPoolSize_linear_le {B C0 m' depth : ℕ} (hd : depth ≤ m') :
    eulerPoolSize B C0 m' depth ≤ 3 * B * m' + C0 := by
  unfold eulerPoolSize
  have h1 := Nat.mul_le_mul_left B hd
  have h2 : 3 * B * m' = 2 * B * m' + B * m' := by ring
  omega

theorem list_replicate_split_add (p a b : ℕ) :
    Assn.list p (List.replicate (a + b) 0) =
      Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate b 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem list_replicate_split_le_eq {a b : ℕ} (p : ℕ) (h : a ≤ b) :
    Assn.list p (List.replicate b 0) =
      Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate (b - a) 0) := by
  have heq : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [heq]
  exact list_replicate_split_add p a (b - a)

end PoolSizing

end Vizing
