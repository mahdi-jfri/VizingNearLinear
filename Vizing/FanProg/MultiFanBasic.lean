module

public import Vizing.FanProg.MultiChainBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pure loop invariant and pigeonhole lemmas for multigraph Vizing fan construction (Lemmas A.3 & A.5)

Provides the queue-driven loop invariant `MultiFanBuildInv` shared by `multiVizingFanProg`
(Lemma A.3) and `uAvoidingMultiVizingFanProg` (Lemma A.5):

* `MultiFanBuildInv`: tracks the partial leaf list `acc`, the append-only worklist arrays
  `(qColL, qParL)` with cursor `qHead ≤ qTail`, the vertex-membership array `seenVL`, and the
  color-membership array `seenCL`.
* `MultiFanBuildInv.mul_le_deg_sub_one`: `(if done = 0 then acc.length else acc.length - 1) * μ ≤
  G.deg u - 1`.
* `MultiFanBuildInv.qHead_lt_qTail`: pigeonhole lemma of Lemma A.3 showing the worklist never
  empties while `done = 0`.
* `MultiFanBuildInv.init_stop`, `init_continue`, `step_skip`, `step_stop`, `step_continue`:
  clean state transitions preserving `MultiFanBuildInv`.
* `MultiFanBuildInv.isMultiVizingFan`: extracts `G.IsMultiVizingFan cCfg.κ μ χ ⟨u, α, acc⟩`
  immediately upon loop exit (`done = 1`).
-/

@[expose] public section

namespace Vizing.FanProg

open Vizing.DS9

/-- Loop invariant for queue-driven multigraph Vizing fan construction (`multiVizingFanProg` and
`uAvoidingMultiVizingFanProg`). -/
structure MultiFanBuildInv (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (μ : ℕ)
    (χ : ℕ → Option ℕ) (u v e : ℕ) (acc : List (MultiFanLeaf ℕ ℕ))
    (qHead qTail : ℕ) (qColL qParL seenVL seenCL : List ℕ) (done : ℕ) : Prop where
  nonempty : acc ≠ []
  head_v : (acc.head nonempty).vertex = v
  head_e : (acc.head nonempty).edge = e
  head_p : (acc.head nonempty).parent = 0
  center_not_mem : u ∉ acc.map (·.vertex)
  leaves_nodup : (acc.map (·.vertex)).Nodup
  colors_miss : ∀ l ∈ acc, l.colors ⊆ G.miss cCfg.κ χ l.vertex
  colors_card : ∀ l ∈ acc, l.colors.card = μ
  leaf_edges_mem : ∀ l ∈ acc, l.edge ∈ G.edges ∧ G.ends l.edge = s(u, l.vertex)
  parent_spec : ∀ (i : ℕ) (hi : i < acc.length), 0 < i →
    ∃ hp : acc[i].parent < i,
      ∃ c ∈ (acc[acc[i].parent]'(by omega)).colors, χ acc[i].edge = some c
  done_le : done ≤ 1
  qTail_eq : qTail = (if done = 0 then acc.length else acc.length - 1) * μ
  qHead_le : qHead ≤ qTail
  init_disjoint_miss : ∀ (i : ℕ) (hi : i < if done = 0 then acc.length else acc.length - 1),
    Disjoint (acc[i]'(by split_ifs at hi <;> omega)).colors (G.miss cCfg.κ χ u)
  init_pairwise_disjoint : ∀ (i j : ℕ)
    (hi : i < if done = 0 then acc.length else acc.length - 1)
    (hj : j < if done = 0 then acc.length else acc.length - 1), i ≠ j →
    Disjoint (acc[i]'(by split_ifs at hi <;> omega)).colors
      (acc[j]'(by split_ifs at hj <;> omega)).colors
  done_term : done = 1 →
    ((acc.getLast nonempty).colors ∩ G.miss cCfg.κ χ u).Nonempty ∨
    ∃ (i : ℕ) (hi : i + 1 < acc.length),
      ((acc.getLast nonempty).colors ∩ (acc[i]'(by omega)).colors).Nonempty
  qCol_len : qColL.length = qTail
  qPar_len : qParL.length = qTail
  q_valid : ∀ (idx : ℕ), idx < qTail →
    ∃ hp : qParL.getD idx 0 < (if done = 0 then acc.length else acc.length - 1),
      qColL.getD idx 0 ∈ (acc[qParL.getD idx 0]'(by split_ifs at hp <;> omega)).colors
  q_nodup : qColL.Nodup
  q_mem_iff : ∀ c, c ∈ qColL ↔
    ∃ (i : ℕ) (hi : i < if done = 0 then acc.length else acc.length - 1),
      c ∈ (acc[i]'(by split_ifs at hi <;> omega)).colors
  popped_seen : ∀ (idx : ℕ), idx < qHead →
    ∀ e' ∈ G.edges, u ∈ G.ends e' → χ e' = some (qColL.getD idx 0) →
      ∃ w ∈ acc.map (·.vertex), G.ends e' = s(u, w)
  seenVL_len : seenVL.length = cCfg.n
  seenVL_pos_iff : ∀ x < cCfg.n, 0 < seenVL.getD x 0 ↔ x ∈ acc.map (·.vertex)
  seenCL_len : seenCL.length = cCfg.κ + 1
  seenCL_pos_iff : ∀ c ≤ cCfg.κ, 0 < seenCL.getD c 0 ↔ c ∈ qColL

theorem MultiFanBuildInv.mul_le_deg_sub_one {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {acc : List (MultiFanLeaf ℕ ℕ)} {qHead qTail done : ℕ} {qColL qParL seenVL seenCL : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL done) :
    qTail ≤ G.deg u - 1 := by
  have hS_sub : qColL.toFinset ⊆ G.usedColors χ u := by
    intro c hc
    rw [List.mem_toFinset, hinv.q_mem_iff] at hc
    obtain ⟨i, hi, hci⟩ := hc
    have hi_acc : i < acc.length := by split_ifs at hi <;> omega
    have hcmiss_v : c ∈ G.miss cCfg.κ χ acc[i].vertex :=
      hinv.colors_miss acc[i] (List.getElem_mem hi_acc) hci
    have hc_Icc : c ∈ Finset.Icc 1 cCfg.κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hcmiss_v).1
    have hnot : c ∉ G.miss cCfg.κ χ u :=
      Finset.disjoint_left.mp (hinv.init_disjoint_miss i hi) hci
    rw [EdgeGraph.miss_eq_sdiff_usedColors, Finset.mem_sdiff] at hnot
    push Not at hnot
    exact hnot hc_Icc
  have h1 : qTail ≤ (G.coloredIncident χ u).card := by
    calc qTail = qColL.length := hinv.qCol_len.symm
      _ = qColL.toFinset.card := (List.toFinset_card_of_nodup hinv.q_nodup).symm
      _ ≤ (G.usedColors χ u).card := Finset.card_le_card hS_sub
      _ = (G.coloredIncident χ u).card := EdgeGraph.card_usedColors hχ u
  have h2 := EdgeGraph.card_coloredIncident_add_uncoloredIncident G χ u
  have hu0 : e ∈ G.uncoloredIncident χ u :=
    EdgeGraph.mem_uncoloredIncident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _, hnone⟩
  have hunc : 1 ≤ (G.uncoloredIncident χ u).card := Finset.card_pos.mpr ⟨_, hu0⟩
  omega

/-- **Pigeonhole lemma of Lemma A.3**: while `done = 0`, the queue still has at least one
unpopped entry (`qHead < qTail`). -/
theorem MultiFanBuildInv.qHead_lt_qTail {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hμ : ∀ x y : ℕ, G.mult x y ≤ μ)
    {u v e : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {acc : List (MultiFanLeaf ℕ ℕ)} {qHead qTail : ℕ} {qColL qParL seenVL seenCL : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL 0) :
    qHead < qTail := by
  by_contra hge
  have hhq : qHead = qTail := by have := hinv.qHead_le; omega
  have hμ_pos : 1 ≤ μ :=
    le_trans (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hends⟩⟩) (hμ u v)
  let S : Finset ℕ := qColL.toFinset
  let T : Finset ℕ :=
    (G.coloredIncident χ u).filter fun e' =>
      ∃ w ∈ acc.map (fun l : MultiFanLeaf ℕ ℕ => l.vertex), G.ends e' = s(u, w)
  have hS_card : S.card = acc.length * μ := by
    rw [List.toFinset_card_of_nodup hinv.q_nodup, hinv.qCol_len, hinv.qTail_eq]; simp
  have hex : ∀ c ∈ S, ∃ e' ∈ T, χ e' = some c := by
    intro c hc
    have hcmem : c ∈ qColL := List.mem_toFinset.mp hc
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcmem
    have hidx_t : idx < qTail := by rwa [← hinv.qCol_len]
    have hidx_h : idx < qHead := by omega
    obtain ⟨i, hi, hci⟩ := (hinv.q_mem_iff c).mp hcmem
    simp only [↓reduceIte] at hi
    have hcmiss_v : c ∈ G.miss cCfg.κ χ acc[i].vertex :=
      hinv.colors_miss acc[i] (List.getElem_mem hi) hci
    have hc_Icc : c ∈ Finset.Icc 1 cCfg.κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hcmiss_v).1
    have hnot : c ∉ G.miss cCfg.κ χ u :=
      Finset.disjoint_left.mp (hinv.init_disjoint_miss i (by simp [hi])) hci
    obtain ⟨e', he'_mem, hu_e', hce'⟩ := EdgeGraph.exists_edge_of_not_mem_miss hc_Icc hnot
    have hgetD : qColL.getD idx 0 = c := by rw [List.getD_eq_getElem qColL 0 hidx]; exact hget
    have hseen := hinv.popped_seen idx hidx_h e' he'_mem hu_e' (hgetD.symm ▸ hce')
    refine ⟨e', Finset.mem_filter.mpr
      ⟨EdgeGraph.mem_coloredIncident.mpr ⟨he'_mem, hu_e', by simp [hce']⟩, hseen⟩, hce'⟩
  have hS_le_T : S.card ≤ T.card := by
    classical
    let f : ℕ → ℕ := fun c => if hc : c ∈ S then (hex c hc).choose else e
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
  let Vs : Finset ℕ := (acc.map (·.vertex)).toFinset
  have hv_mem_Vs : v ∈ Vs := by
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨acc.head hinv.nonempty, List.head_mem hinv.nonempty, hinv.head_v⟩
  have hVs_card : Vs.card = acc.length := by
    rw [List.toFinset_card_of_nodup hinv.leaves_nodup, List.length_map]
  have hT_sub : T ⊆ Vs.biUnion (fun w => (G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)) := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    obtain ⟨w, hw, hend⟩ := he'.2
    rw [Finset.mem_biUnion]
    exact ⟨w, List.mem_toFinset.mpr hw, Finset.mem_filter.mpr ⟨he'.1, hend⟩⟩
  have hcard_w : ∀ w : ℕ, ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)).card ≤ μ := by
    intro w
    have hsub : ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, w)) ⊆
        G.edges.filter (fun e' => G.ends e' = s(u, w)) := fun e' he' => by
      rw [Finset.mem_filter] at he' ⊢; exact ⟨(EdgeGraph.mem_coloredIncident.mp he'.1).1, he'.2⟩
    exact le_trans (Finset.card_le_card hsub) (hμ u w)
  have hcard_v : ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, v)).card ≤ μ - 1 := by
    have hsub : ((G.coloredIncident χ u).filter fun e' => G.ends e' = s(u, v)) ⊆
        (G.edges.filter (fun e' => G.ends e' = s(u, v))).erase e := fun e' he' => by
      rw [Finset.mem_filter] at he'
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, (EdgeGraph.mem_coloredIncident.mp he'.1).1, he'.2⟩
      intro heq; subst heq; exact (EdgeGraph.mem_coloredIncident.mp he'.1).2.2 hnone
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

/-- Completed `MultiFanBuildInv` (`done = 1`) yields a valid `G.IsMultiVizingFan cCfg.κ μ χ`. -/
theorem MultiFanBuildInv.isMultiVizingFan {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} {u v e α : ℕ} (hnone : χ e = none) (hα : α ∈ G.miss cCfg.κ χ u)
    {acc : List (MultiFanLeaf ℕ ℕ)} {qHead qTail : ℕ} {qColL qParL seenVL seenCL : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL 1) :
    G.IsMultiVizingFan cCfg.κ μ χ ⟨u, α, acc⟩ := by
  refine ⟨hinv.nonempty, hinv.center_not_mem, hinv.leaves_nodup, hα, hinv.colors_miss,
    hinv.colors_card, hinv.leaf_edges_mem, ?_, hinv.parent_spec, ?_, ?_, ?_⟩
  · rw [← List.head_eq_getElem_zero hinv.nonempty, hinv.head_e]; exact hnone
  · intro i hi; dsimp only at hi; exact hinv.init_disjoint_miss i (by simp; omega)
  · intro i j hi hj hij; dsimp only at hi hj
    exact hinv.init_pairwise_disjoint i j (by simp; omega) (by simp; omega) hij
  · have hterm := hinv.done_term rfl
    have hlast : (⟨u, α, acc⟩ : MultiVizingFan ℕ ℕ).lastColors = (acc.getLast hinv.nonempty).colors := by
      simp [MultiVizingFan.lastColors, List.getLast?_eq_some_getLast hinv.nonempty]
    rw [hlast]; exact hterm

/-- Initial `MultiFanBuildInv` when leaf 0 already terminates (`C₀ ∩ miss_χ(u) ≠ ∅`). -/
theorem MultiFanBuildInv.init_stop {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} {u v e : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v))
    (hv_lt : v < cCfg.n) {cs0 : List ℕ} (hcs0_len : cs0.length = μ) (hcs0_nd : cs0.Nodup)
    (hcs0_miss : cs0.toFinset ⊆ G.miss cCfg.κ χ v)
    (htriv : (cs0.toFinset ∩ G.miss cCfg.κ χ u).Nonempty) :
    MultiFanBuildInv cCfg G μ χ u v e [⟨v, e, cs0.toFinset, 0⟩] 0 0 [] []
      ((List.replicate cCfg.n 0).set v 1) (List.replicate (cCfg.κ + 1) 0) 1 := by
  have huv : u ≠ v := G.ne_of_ends_eq he hends
  refine ⟨by simp, rfl, rfl, rfl, by simp [huv], List.nodup_singleton v, ?_, ?_, ?_, ?_,
    le_rfl, by simp, le_rfl, ?_, ?_, ?_, rfl, rfl, ?_, List.nodup_nil, ?_, ?_, by simp, ?_, by simp, ?_⟩
  · intro l hl; simp at hl; subst hl; exact hcs0_miss
  · intro l hl; simp at hl; subst hl; rw [List.toFinset_card_of_nodup hcs0_nd, hcs0_len]
  · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
  · intro i hi hpos; simp at hi; omega
  · intro i hi; simp at hi
  · intro i j hi hj; simp at hi
  · intro _; left; simpa using htriv
  · intro idx hidx; omega
  · intro c; simp
  · intro idx hidx; omega
  · intro x hx
    rw [List.getD_eq_getElem _ _ (by simp; exact hx)]
    by_cases hxv : x = v
    · subst hxv; simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hxv), hxv]
  · intro c hc
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]; simp

/-- Initial `MultiFanBuildInv` when leaf 0 does not terminate (`C₀` disjoint from `miss_χ(u)`). -/
theorem MultiFanBuildInv.init_continue {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} {u v e : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v))
    (hv_lt : v < cCfg.n) {cs0 : List ℕ} (hcs0_len : cs0.length = μ) (hcs0_nd : cs0.Nodup)
    (hcs0_miss : cs0.toFinset ⊆ G.miss cCfg.κ χ v)
    (hdisj0 : Disjoint cs0.toFinset (G.miss cCfg.κ χ u))
    {seenCL : List ℕ} (hseenCL_len : seenCL.length = cCfg.κ + 1)
    (hseenCL_iff : ∀ c ≤ cCfg.κ, 0 < seenCL.getD c 0 ↔ c ∈ cs0) :
    MultiFanBuildInv cCfg G μ χ u v e [⟨v, e, cs0.toFinset, 0⟩] 0 μ cs0 (List.replicate μ 0)
      ((List.replicate cCfg.n 0).set v 1) seenCL 0 := by
  have huv : u ≠ v := G.ne_of_ends_eq he hends
  refine ⟨by simp, rfl, rfl, rfl, by simp [huv], List.nodup_singleton v, ?_, ?_, ?_, ?_,
    Nat.zero_le 1, by simp, Nat.zero_le μ, ?_, ?_, (fun h => by cases h), hcs0_len,
    List.length_replicate, ?_, hcs0_nd, ?_, ?_, by simp, ?_, hseenCL_len, hseenCL_iff⟩
  · intro l hl; simp at hl; subst hl; exact hcs0_miss
  · intro l hl; simp at hl; subst hl; rw [List.toFinset_card_of_nodup hcs0_nd, hcs0_len]
  · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
  · intro i hi hpos; simp at hi; omega
  · intro i hi; simp at hi; subst hi; exact hdisj0
  · intro i j hi hj hij; simp at hi hj; omega
  · intro idx hidx
    have hrep0 : (List.replicate μ 0).getD idx 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    refine ⟨by rw [hrep0]; simp, ?_⟩
    simp only [hrep0]
    rw [List.getD_eq_getElem cs0 0 (by omega)]
    exact List.mem_toFinset.mpr (List.getElem_mem (by omega))
  · intro c
    constructor
    · intro hc; exact ⟨0, by simp, List.mem_toFinset.mpr hc⟩
    · rintro ⟨i, hi, hci⟩; simp at hi; subst hi; exact List.mem_toFinset.mp hci
  · intro idx hidx; omega
  · intro x hx
    rw [List.getD_eq_getElem _ _ (by simp; exact hx)]
    by_cases hxv : x = v
    · subst hxv; simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hxv), hxv]

/-- Skip step of `MultiFanBuildInv`: popped `(c, p)` leads to `vNext` already in `acc`. -/
theorem MultiFanBuildInv.step_skip {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e : ℕ} {acc : List (MultiFanLeaf ℕ ℕ)} {qHead qTail : ℕ}
    {qColL qParL seenVL seenCL : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL 0)
    (hq_lt : qHead < qTail) {eNext vNext : ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (qColL.getD qHead 0))
    (hvN_seen : vNext ∈ acc.map (·.vertex)) :
    MultiFanBuildInv cCfg G μ χ u v e acc (qHead + 1) qTail qColL qParL seenVL seenCL 0 := by
  refine { hinv with
    qHead_le := by omega
    popped_seen := fun idx hidx e' he' hu' hce' => ?_ }
  by_cases hlt : idx < qHead
  · exact hinv.popped_seen idx hlt e' he' hu' hce'
  · have heq : idx = qHead := by omega
    subst heq
    have huN : u ∈ G.ends eNext := by rw [heN_ends]; exact Sym2.mem_mk_left _ _
    have hee : e' = eNext := hχ.eq_of_mem_ends_color he' heN_mem hu' huN hce' hceN
    exact ⟨vNext, hvN_seen, hee ▸ heN_ends⟩

/-- Stop step of `MultiFanBuildInv`: new leaf `⟨vNext, eNext, outL.toFinset, p⟩` satisfies
condition 5 of Definition A.2, setting `done = 1`. -/
theorem MultiFanBuildInv.step_stop {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e : ℕ} {acc : List (MultiFanLeaf ℕ ℕ)} {qHead qTail : ℕ}
    {qColL qParL seenVL seenCL : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL 0)
    (hq_lt : qHead < qTail) {eNext vNext : ℕ} (hvN_lt : vNext < cCfg.n)
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (qColL.getD qHead 0))
    (hvN_not_seen : vNext ∉ acc.map (·.vertex))
    {outL : List ℕ} (hout_len : outL.length = μ) (hout_nd : outL.Nodup)
    (hout_miss : outL.toFinset ⊆ G.miss cCfg.κ χ vNext)
    (hstop : (outL.toFinset ∩ G.miss cCfg.κ χ u).Nonempty ∨
      ∃ c ∈ outL.toFinset, c ∈ qColL) :
    MultiFanBuildInv cCfg G μ χ u v e
      (acc ++ [⟨vNext, eNext, outL.toFinset, qParL.getD qHead 0⟩])
      (qHead + 1) qTail qColL qParL (seenVL.set vNext 1) seenCL 1 := by
  set p := qParL.getD qHead 0
  set leaf' : MultiFanLeaf ℕ ℕ := ⟨vNext, eNext, outL.toFinset, p⟩
  have huvN : vNext ≠ u := (G.ne_of_ends_eq heN_mem heN_ends).symm
  obtain ⟨hp_lt, hc_in_p⟩ := hinv.q_valid qHead hq_lt
  simp only [↓reduceIte] at hp_lt
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, by omega, ?_, ?_, ?_,
    hinv.qCol_len, hinv.qPar_len, ?_, hinv.q_nodup, ?_, ?_, by simp [hinv.seenVL_len], ?_,
    hinv.seenCL_len, hinv.seenCL_pos_iff⟩
  · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_v
  · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_e
  · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_p
  · simp [hinv.center_not_mem, leaf', huvN.symm]
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨hinv.leaves_nodup, List.nodup_singleton vNext,
      fun a ha b hb hab => by simp [leaf'] at hb; subst hb; subst hab; exact hvN_not_seen ha⟩
  · intro l hl; rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.colors_miss l hl
    · exact hout_miss
  · intro l hl; rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.colors_card l hl
    · rw [List.toFinset_card_of_nodup hout_nd, hout_len]
  · intro l hl; rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.leaf_edges_mem l hl
    · exact ⟨heN_mem, heN_ends⟩
  · intro i hi hpos
    by_cases hlt : i < acc.length
    · have hget : (acc ++ [leaf'])[i]'hi = acc[i]'hlt := List.getElem_append_left hlt
      obtain ⟨hp', c₀, hc₀_mem, hc₀_eq⟩ := hinv.parent_spec i hlt hpos
      refine ⟨by simpa [hget] using hp', c₀, ?_, by simpa [hget] using hc₀_eq⟩
      have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by simp only [hget]; omega) =
          acc[acc[i].parent]'(by omega) := by
        simp only [hget]; exact List.getElem_append_left (by omega)
      rw [hgetp]; exact hc₀_mem
    · have hi_eq : i = acc.length := by simp at hi; omega
      have hget : (acc ++ [leaf'])[i]'hi = leaf' := by simp [hi_eq]
      refine ⟨by simp only [hi_eq, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]; exact hp_lt, qColL.getD qHead 0, ?_,
        by simp only [hget, leaf']; exact hceN⟩
      have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by simp [hget, leaf']; omega) =
          acc[p]'hp_lt := by
        simp only [hget, leaf']; exact List.getElem_append_left hp_lt
      rw [hgetp]; exact hc_in_p
  · have hqt := hinv.qTail_eq; simp at hqt ⊢; exact hqt
  · intro i hi; simp at hi
    rw [List.getElem_append_left hi]
    exact hinv.init_disjoint_miss i (by simp [hi])
  · intro i j hi hj hij; simp at hi hj
    rw [List.getElem_append_left hi, List.getElem_append_left hj]
    exact hinv.init_pairwise_disjoint i j (by simp [hi]) (by simp [hj]) hij
  · intro _
    have hlast : (acc ++ [leaf']).getLast (by simp) = leaf' := by simp
    rw [hlast]
    rcases hstop with htriv | ⟨c, hc_out, hc_q⟩
    · exact Or.inl htriv
    · obtain ⟨i, hi, hci⟩ := (hinv.q_mem_iff c).mp hc_q
      simp only [↓reduceIte] at hi
      right
      refine ⟨i, by simp; omega, c, Finset.mem_inter.mpr ⟨hc_out, ?_⟩⟩
      rw [List.getElem_append_left hi]; exact hci
  · intro idx hidx
    obtain ⟨hr, hmem⟩ := hinv.q_valid idx hidx
    simp only [↓reduceIte] at hr
    refine ⟨by simp only [one_ne_zero, ↓reduceIte, List.length_append, List.length_singleton,
      Nat.add_sub_cancel]; exact hr, ?_⟩
    rw [List.getElem_append_left hr]; exact hmem
  · intro c
    rw [hinv.q_mem_iff c]
    simp only [one_ne_zero, ↓reduceIte, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    constructor
    · rintro ⟨i, hi, hci⟩; exact ⟨i, hi, by rw [List.getElem_append_left hi]; exact hci⟩
    · rintro ⟨i, hi, hci⟩; exact ⟨i, hi, by rw [List.getElem_append_left hi] at hci; exact hci⟩
  · intro idx hidx e' he' hu' hce'
    by_cases hlt : idx < qHead
    · obtain ⟨w, hw, hwend⟩ := hinv.popped_seen idx hlt e' he' hu' hce'
      exact ⟨w, by rw [List.map_append]; exact List.mem_append_left _ hw, hwend⟩
    · have heq : idx = qHead := by omega
      subst heq
      have huN : u ∈ G.ends eNext := by rw [heN_ends]; exact Sym2.mem_mk_left _ _
      have hee : e' = eNext := hχ.eq_of_mem_ends_color he' heN_mem hu' huN hce' hceN
      exact ⟨vNext, by simp [leaf'], hee ▸ heN_ends⟩
  · intro x hx
    have hx_len : x < seenVL.length := by rw [hinv.seenVL_len]; exact hx
    rw [List.getD_eq_getElem _ _ (by simp; exact hx_len), List.map_append, List.map_singleton,
      List.mem_append, List.mem_singleton]
    by_cases hxv : x = vNext
    · subst hxv
      rw [List.getElem_set_self (by simp; exact hx_len)]
      simp [leaf']
    · rw [List.getElem_set_ne (Ne.symm hxv), ← List.getD_eq_getElem seenVL 0 hx_len,
        hinv.seenVL_pos_iff x hx]
      simp [leaf', hxv]

/-- Continue step of `MultiFanBuildInv`: new leaf `⟨vNext, eNext, outL.toFinset, p⟩` is disjoint
from `miss_χ(u)` and `qColL`, so its `μ` colors are appended to `(qColL, qParL)` and marked in
`seenCL`. -/
theorem MultiFanBuildInv.step_continue {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e : ℕ} {acc : List (MultiFanLeaf ℕ ℕ)} {qHead qTail : ℕ}
    {qColL qParL seenVL seenCL seenCL' : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL 0)
    (hq_lt : qHead < qTail) {eNext vNext : ℕ} (hvN_lt : vNext < cCfg.n)
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (qColL.getD qHead 0))
    (hvN_not_seen : vNext ∉ acc.map (·.vertex))
    {outL : List ℕ} (hout_len : outL.length = μ) (hout_nd : outL.Nodup)
    (hout_miss : outL.toFinset ⊆ G.miss cCfg.κ χ vNext)
    (hdisj_u : Disjoint outL.toFinset (G.miss cCfg.κ χ u))
    (hdisj_q : ∀ c ∈ outL, c ∉ qColL)
    (hseenCL'_len : seenCL'.length = cCfg.κ + 1)
    (hseenCL'_iff : ∀ c ≤ cCfg.κ, 0 < seenCL'.getD c 0 ↔ c ∈ qColL ++ outL) :
    MultiFanBuildInv cCfg G μ χ u v e
      (acc ++ [⟨vNext, eNext, outL.toFinset, qParL.getD qHead 0⟩])
      (qHead + 1) (qTail + μ) (qColL ++ outL) (qParL ++ List.replicate μ acc.length)
      (seenVL.set vNext 1) seenCL' 0 := by
  set p := qParL.getD qHead 0
  set leaf' : MultiFanLeaf ℕ ℕ := ⟨vNext, eNext, outL.toFinset, p⟩
  have huvN : vNext ≠ u := (G.ne_of_ends_eq heN_mem heN_ends).symm
  obtain ⟨hp_lt, hc_in_p⟩ := hinv.q_valid qHead hq_lt
  simp only [↓reduceIte] at hp_lt
  have hdisj_acc : ∀ (i : ℕ) (hi : i < acc.length), Disjoint outL.toFinset acc[i].colors := by
    intro i hi
    rw [Finset.disjoint_left]
    intro c hc_out hc_i
    have hc_q : c ∈ qColL := (hinv.q_mem_iff c).mpr ⟨i, by simp [hi], hc_i⟩
    exact hdisj_q c (List.mem_toFinset.mp hc_out) hc_q
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le 1, ?_, by omega, ?_, ?_,
    (fun h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, by simp [hinv.seenVL_len], ?_,
    hseenCL'_len, hseenCL'_iff⟩
  · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_v
  · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_e
  · rw [List.head_append_of_ne_nil hinv.nonempty]; exact hinv.head_p
  · simp [hinv.center_not_mem, leaf', huvN.symm]
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨hinv.leaves_nodup, List.nodup_singleton vNext,
      fun a ha b hb hab => by simp [leaf'] at hb; subst hb; subst hab; exact hvN_not_seen ha⟩
  · intro l hl; rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.colors_miss l hl
    · exact hout_miss
  · intro l hl; rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.colors_card l hl
    · rw [List.toFinset_card_of_nodup hout_nd, hout_len]
  · intro l hl; rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.leaf_edges_mem l hl
    · exact ⟨heN_mem, heN_ends⟩
  · intro i hi hpos
    by_cases hlt : i < acc.length
    · have hget : (acc ++ [leaf'])[i]'hi = acc[i]'hlt := List.getElem_append_left hlt
      obtain ⟨hp', c₀, hc₀_mem, hc₀_eq⟩ := hinv.parent_spec i hlt hpos
      refine ⟨by simpa [hget] using hp', c₀, ?_, by simpa [hget] using hc₀_eq⟩
      have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by simp only [hget]; omega) =
          acc[acc[i].parent]'(by omega) := by
        simp only [hget]; exact List.getElem_append_left (by omega)
      rw [hgetp]; exact hc₀_mem
    · have hi_eq : i = acc.length := by simp at hi; omega
      have hget : (acc ++ [leaf'])[i]'hi = leaf' := by simp [hi_eq]
      refine ⟨by simp only [hi_eq, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]; exact hp_lt, qColL.getD qHead 0, ?_,
        by simp only [hget, leaf']; exact hceN⟩
      have hgetp : (acc ++ [leaf'])[((acc ++ [leaf'])[i]'hi).parent]'(by simp [hget, leaf']; omega) =
          acc[p]'hp_lt := by
        simp only [hget, leaf']; exact List.getElem_append_left hp_lt
      rw [hgetp]; exact hc_in_p
  · have hqt := hinv.qTail_eq; simp at hqt ⊢
    rw [Nat.add_mul, Nat.one_mul, hqt]
  · intro i hi; simp at hi
    by_cases hlt : i < acc.length
    · rw [List.getElem_append_left hlt]; exact hinv.init_disjoint_miss i (by simp [hlt])
    · have hi_eq : i = acc.length := by omega
      have hget : (acc ++ [leaf'])[i]'(by simp; omega) = leaf' := by simp [hi_eq]
      rw [hget]; exact hdisj_u
  · intro i j hi hj hij; simp at hi hj
    by_cases hi_lt : i < acc.length <;> by_cases hj_lt : j < acc.length
    · rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
      exact hinv.init_pairwise_disjoint i j (by simp [hi_lt]) (by simp [hj_lt]) hij
    · have hj_eq : j = acc.length := by omega
      rw [List.getElem_append_left hi_lt]
      have hgj : (acc ++ [leaf'])[j]'(by simp; omega) = leaf' := by simp [hj_eq]
      rw [hgj]; exact (hdisj_acc i hi_lt).symm
    · have hi_eq : i = acc.length := by omega
      rw [List.getElem_append_left hj_lt]
      have hgi : (acc ++ [leaf'])[i]'(by simp; omega) = leaf' := by simp [hi_eq]
      rw [hgi]; exact hdisj_acc j hj_lt
    · omega
  · simp [hinv.qCol_len, hout_len]
  · simp [hinv.qPar_len]
  · intro idx hidx
    have hqlen := hinv.qCol_len
    have hplen := hinv.qPar_len
    by_cases hlt : idx < qTail
    · have hp_eq : (qParL ++ List.replicate μ acc.length).getD idx 0 = qParL.getD idx 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hplen]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem qParL 0 (by omega)]
      have hc_eq : (qColL ++ outL).getD idx 0 = qColL.getD idx 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hqlen, hout_len]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem qColL 0 (by omega)]
      obtain ⟨hr, hmem⟩ := hinv.q_valid idx hlt
      simp only [↓reduceIte] at hr
      refine ⟨by rw [hp_eq]; simp only [↓reduceIte, List.length_append, List.length_singleton]; omega, ?_⟩
      simp only [hp_eq, hc_eq]
      rw [List.getElem_append_left hr]; exact hmem
    · have hp_eq : (qParL ++ List.replicate μ acc.length).getD idx 0 = acc.length := by
        rw [List.getD_eq_getElem _ _ (by simp [hinv.qPar_len]; omega),
          List.getElem_append_right (by rw [hinv.qPar_len]; omega), List.getElem_replicate]
      have hc_eq : (qColL ++ outL).getD idx 0 = outL[idx - qTail]'(by omega) := by
        rw [List.getD_eq_getElem _ _ (by simp [hinv.qCol_len, hout_len]; omega),
          List.getElem_append_right (by rw [hinv.qCol_len]; omega)]
        simp [hinv.qCol_len]
      refine ⟨by rw [hp_eq]; simp, ?_⟩
      simp only [hp_eq, hc_eq]
      have hget : (acc ++ [leaf'])[acc.length]'(by simp) = leaf' := by simp
      rw [hget]
      exact List.mem_toFinset.mpr (List.getElem_mem (by omega))
  · exact List.nodup_append.mpr ⟨hinv.q_nodup, hout_nd, fun a ha b hb hab => by
      subst hab; exact hdisj_q a hb ha⟩
  · intro c
    rw [List.mem_append, hinv.q_mem_iff c]
    simp only [↓reduceIte, List.length_append, List.length_singleton]
    constructor
    · rintro (⟨i, hi, hci⟩ | hc_out)
      · exact ⟨i, by omega, by rw [List.getElem_append_left hi]; exact hci⟩
      · refine ⟨acc.length, by omega, ?_⟩
        have hget : (acc ++ [leaf'])[acc.length]'(by simp) = leaf' := by simp
        rw [hget]; exact List.mem_toFinset.mpr hc_out
    · rintro ⟨i, hi, hci⟩
      by_cases hlt : i < acc.length
      · left; exact ⟨i, hlt, by rw [List.getElem_append_left hlt] at hci; exact hci⟩
      · right
        have hi_eq : i = acc.length := by omega
        have hget : (acc ++ [leaf'])[i]'(by simp; omega) = leaf' := by simp [hi_eq]
        rw [hget] at hci
        exact List.mem_toFinset.mp hci
  · intro idx hidx e' he' hu' hce'
    have hidx_qt : idx < qTail := by omega
    have hqlen := hinv.qCol_len
    have hc_eq : (qColL ++ outL).getD idx 0 = qColL.getD idx 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hqlen, hout_len]; omega),
        List.getElem_append_left (by omega), ← List.getD_eq_getElem qColL 0 (by omega)]
    rw [hc_eq] at hce'
    by_cases hlt : idx < qHead
    · obtain ⟨w, hw, hwend⟩ := hinv.popped_seen idx hlt e' he' hu' hce'
      exact ⟨w, by rw [List.map_append]; exact List.mem_append_left _ hw, hwend⟩
    · have heq : idx = qHead := by omega
      subst heq
      have huN : u ∈ G.ends eNext := by rw [heN_ends]; exact Sym2.mem_mk_left _ _
      have hee : e' = eNext := hχ.eq_of_mem_ends_color he' heN_mem hu' huN hce' hceN
      exact ⟨vNext, by simp [leaf'], hee ▸ heN_ends⟩
  · intro x hx
    have hx_len : x < seenVL.length := by rw [hinv.seenVL_len]; exact hx
    rw [List.getD_eq_getElem _ _ (by simp; exact hx_len), List.map_append, List.map_singleton,
      List.mem_append, List.mem_singleton]
    by_cases hxv : x = vNext
    · subst hxv; rw [List.getElem_set_self (by simp; exact hx_len)]; simp [leaf']
    · rw [List.getElem_set_ne (Ne.symm hxv), ← List.getD_eq_getElem seenVL 0 hx_len,
        hinv.seenVL_pos_iff x hx]
      simp [leaf', hxv]

/-- Helper connecting flat color buffer `csUsed ++ replicate (cCap - acc.length * μ) 0` and
leaf arrays `acc.map ... ++ replicate (vCap - acc.length) 0` to `MultiFanBufs`. -/
theorem multiFanBufs_of_flat {u α μ vCap cCap : ℕ} {acc : List (MultiFanLeaf ℕ ℕ)}
    {csUsed : List ℕ}
    (hv_cap : acc.length ≤ vCap) (hc_cap : acc.length * μ ≤ cCap)
    (hcs_len : csUsed.length = acc.length * μ)
    (hcs_eq : ∀ (i : ℕ) (hi : i < acc.length),
      ((csUsed.drop (i * μ)).take μ).toFinset = acc[i].colors) :
    MultiFanBufs ⟨u, α, acc⟩ μ
      (acc.map (·.vertex) ++ List.replicate (vCap - acc.length) 0)
      (acc.map (·.edge) ++ List.replicate (vCap - acc.length) 0)
      (acc.map (·.parent) ++ List.replicate (vCap - acc.length) 0)
      (csUsed ++ List.replicate (cCap - acc.length * μ) 0) := by
  refine ⟨by simp [hv_cap], by simp [hv_cap], by simp [hv_cap], by simp [hcs_len, hc_cap],
    ?_, ?_, ?_, ?_⟩
  · intro i hi; dsimp only at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_map]
  · intro i hi; dsimp only at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_map]
  · intro i hi; dsimp only at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_map]
  · intro i hi; dsimp only at hi
    have hmul_le : (i + 1) * μ ≤ acc.length * μ := Nat.mul_le_mul_right μ (by omega)
    have hmul_add : i * μ + μ = (i + 1) * μ := by rw [Nat.add_mul, Nat.one_mul]
    have hdrop : (csUsed ++ List.replicate (cCap - acc.length * μ) 0).drop (i * μ) =
        csUsed.drop (i * μ) ++ List.replicate (cCap - acc.length * μ) 0 :=
      List.drop_append_of_le_length (by omega)
    have htake : (csUsed.drop (i * μ) ++ List.replicate (cCap - acc.length * μ) 0).take μ =
        (csUsed.drop (i * μ)).take μ :=
      List.take_append_of_le_length (by simp [hcs_len]; omega)
    rw [hdrop, htake]
    exact hcs_eq i hi

end Vizing.FanProg
