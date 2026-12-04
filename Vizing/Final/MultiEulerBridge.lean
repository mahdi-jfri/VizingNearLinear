module

public import Vizing.Final.MultiInterfaces
public import Vizing.Graph.EulerModel

/-!
# Multigraph Euler partition bridge (`eulerPartitionModel_spec`)

This file plugs the verified multigraph Euler partition (`Vizing.eulerPartitionModel` and
`Vizing.eulerPartitionModel_spec` in `Vizing/Graph/EulerModel.lean`) into the multigraph Section 10
interface `MultiEulerPartitionAlgo` (`Vizing/Final/MultiInterfaces.lean`):

* `multiEulerPartitionAlgoOfModel`: constructs `MultiEulerPartitionAlgo V E` for any finite
  loopless multigraph, achieving `m(Hᵢ) ≤ ⌈m/2⌉`, `Δ(Hᵢ) ≤ ⌊Δ/2⌋ + 1`, and `μ(Hᵢ) ≤ ⌈μ/2⌉`.
* `eulerPartitionAlgoOfModel`: the induced `EulerPartitionAlgo V E`.
-/

@[expose] public section

open Finset

namespace Vizing

section EulerBridge

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Convert a list of valid edge positions `sub` into the corresponding subset of `H.edges`
via `edgeList = H.edges.toList`. -/
def edgesOfSub (edgeList : List E) (sub : List ℕ) : Finset E :=
  (sub.filterMap fun i => edgeList[i]?).toFinset

/-- Build the `Fin n × Fin n` edge list of `H` along `eV : V ≃ Fin n` and `edgeList`. -/
noncomputable def natEdgeListOf {n : ℕ} (H : EdgeGraph V E) (eV : V ≃ Fin n)
    (edgeList : List E) : List (Fin n × Fin n) :=
  edgeList.map fun e => (eV (H.ends e).out.1, eV (H.ends e).out.2)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem natEdgeListOf_length {n : ℕ} (H : EdgeGraph V E) (eV : V ≃ Fin n)
    (edgeList : List E) : (natEdgeListOf H eV edgeList).length = edgeList.length := by
  simp [natEdgeListOf]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem isLoopless_natEdgeListOf {n : ℕ} (H : EdgeGraph V E) (eV : V ≃ Fin n)
    (edgeList : List E) (hmem : ∀ e ∈ edgeList, e ∈ H.edges) :
    IsLoopless (natEdgeListOf H eV edgeList) := by
  intro p hp
  simp only [natEdgeListOf, List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ := hp
  intro heq
  have h1 : (H.ends e).out.1 = (H.ends e).out.2 := eV.injective heq
  have huv : H.ends e = s((H.ends e).out.1, (H.ends e).out.2) := (Quot.out_eq (H.ends e)).symm
  exact H.ne_of_ends_eq (hmem e he) huv h1

/-- Transfer cardinality, degrees, maximum degree, multiplicities, and maximum multiplicity
between `H.restrict (edgesOfSub edgeList sub) _` and `subgraphEdges (natEdgeListOf H eV edgeList) sub`. -/
private theorem edgesOfSub_transfer {n : ℕ} (H : EdgeGraph V E) (eV : V ≃ Fin n)
    (edgeList : List E) (hnd_e : edgeList.Nodup) (hmem_e : ∀ e ∈ edgeList, e ∈ H.edges)
    {sub : List ℕ} (hnd_s : sub.Nodup) (hlt_s : ∀ i ∈ sub, i < edgeList.length) :
    let E' := edgesOfSub edgeList sub
    let es := natEdgeListOf H eV edgeList
    ∃ hE' : E' ⊆ H.edges,
      E'.card = sub.length ∧
      (∀ v : V, (H.restrict E' hE').deg v = multiDegree (subgraphEdges es sub) (eV v)) ∧
      (H.restrict E' hE').maxDeg = multiMaxDegree (subgraphEdges es sub) ∧
      (∀ u v : V, (H.restrict E' hE').mult u v =
        edgeMultiplicity (subgraphEdges es sub) (eV u) (eV v)) ∧
      (H.restrict E' hE').maxMult = maxEdgeMultiplicity (subgraphEdges es sub) := by
  set es := natEdgeListOf H eV edgeList
  have hes_len : es.length = edgeList.length := natEdgeListOf_length H eV edgeList
  have hsub_es : ∀ i ∈ sub, i < es.length := fun i hi => by rw [hes_len]; exact hlt_s i hi
  set mapped := sub.filterMap fun i => edgeList[i]?
  have hmapped_eq : mapped = sub.pmap (fun i hi => edgeList[i]'hi) hlt_s := by
    clear es hes_len hsub_es
    induction sub with
    | nil => rfl
    | cons i t ih =>
      have hi : i < edgeList.length := hlt_s i (List.mem_cons_self ..)
      have ht : ∀ j ∈ t, j < edgeList.length := fun j hj => hlt_s j (List.mem_cons_of_mem _ hj)
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd_s).2
      simp only [mapped, List.filterMap_cons, List.getElem?_eq_getElem hi, List.pmap]
      exact congrArg (edgeList[i] :: ·) (ih hnd_t ht)
  have hmapped_len : mapped.length = sub.length := by
    rw [hmapped_eq, List.length_pmap]
  have hmapped_get : ∀ (k : ℕ) (hk : k < sub.length),
      mapped[k]'(by rw [hmapped_len]; exact hk) = edgeList[sub[k]]'(hlt_s _ (List.getElem_mem hk)) := by
    intro k hk
    have h1 : mapped[k]'(by rw [hmapped_len]; exact hk) =
        (sub.pmap (fun i hi => edgeList[i]'hi) hlt_s)[k]'(by rw [List.length_pmap]; exact hk) := by
      congr 1
    rw [h1, List.getElem_pmap]
  have hmapped_nd : mapped.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi' : i.val < sub.length := by omega
    have hj' : j.val < sub.length := by omega
    have heq' : mapped[i.val]'i.isLt = mapped[j.val]'j.isLt := heq
    rw [hmapped_get i.val hi', hmapped_get j.val hj'] at heq'
    have hidx : sub[i.val]'hi' = sub[j.val]'hj' := (List.Nodup.getElem_inj_iff hnd_e).mp heq'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_s).mp hidx)
  have hE'_sub : edgesOfSub edgeList sub ⊆ H.edges := by
    intro e he
    simp only [edgesOfSub, List.mem_toFinset, List.mem_filterMap] at he
    obtain ⟨i, _, hi⟩ := he
    exact hmem_e e (List.mem_of_getElem? hi)
  have hE'_card : (edgesOfSub edgeList sub).card = sub.length := by
    change mapped.toFinset.card = sub.length
    rw [List.toFinset_card_of_nodup hmapped_nd, hmapped_len]
  -- Helper comparing `List.countP` on `subgraphEdges es sub` to filtered `Finset.card` on `mapped.toFinset`.
  have hcount : ∀ (pE : E → Bool) (pP : Fin n × Fin n → Bool),
      (∀ (k : ℕ) (hk : k < sub.length),
        pE (mapped[k]'(by rw [hmapped_len]; exact hk)) =
          pP ((subgraphEdges es sub)[k]'(by rw [subgraphEdges_length hsub_es]; exact hk))) →
      ((edgesOfSub edgeList sub).filter fun e => pE e = true).card =
        (subgraphEdges es sub).countP pP := by
    intro pE pP hcompat
    have hsg_len : (subgraphEdges es sub).length = sub.length := subgraphEdges_length hsub_es
    have hcnt_mapped : ((edgesOfSub edgeList sub).filter fun e => pE e = true).card =
        mapped.countP pE := by
      change (mapped.toFinset.filter fun e => pE e = true).card = mapped.countP pE
      rw [List.countP_eq_length_filter]
      have hfilt_nd : (mapped.filter pE).Nodup := hmapped_nd.filter pE
      rw [← List.toFinset_card_of_nodup hfilt_nd]
      congr 1
      ext e
      simp [List.mem_toFinset]
    rw [hcnt_mapped]
    -- Compare `countP` of two lists of equal length with matching predicates at every index.
    have haux : ∀ (l₁ : List E) (l₂ : List (Fin n × Fin n)) (hlen : l₁.length = l₂.length),
        (∀ (k : ℕ) (hk : k < l₁.length), pE (l₁[k]'hk) = pP (l₂[k]'(hlen ▸ hk))) →
        l₁.countP pE = l₂.countP pP := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hlen _
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons a t ih =>
        intro l₂ hlen hcomp
        cases l₂ with
        | nil => simp at hlen
        | cons b s =>
          rw [List.countP_cons, List.countP_cons]
          have h0 : pE a = pP b := hcomp 0 (Nat.zero_lt_succ _)
          have hlen' : t.length = s.length := by simpa using hlen
          have hrest := ih s hlen' fun k hk => hcomp (k + 1) (Nat.succ_lt_succ hk)
          rw [h0, hrest]
    exact haux mapped (subgraphEdges es sub) (by omega) fun k hk => hcompat k (by omega)
  have hsg_elem : ∀ (k : ℕ) (hk : k < sub.length),
      (subgraphEdges es sub)[k]'(by rw [subgraphEdges_length hsub_es]; exact hk) =
        (eV (H.ends (mapped[k]'(by rw [hmapped_len]; exact hk))).out.1,
         eV (H.ends (mapped[k]'(by rw [hmapped_len]; exact hk))).out.2) := by
    intro k hk
    rw [subgraphEdges_getElem hsub_es hk, hmapped_get k hk]
    simp [es, natEdgeListOf]
  have hdeg : ∀ v : V, (H.restrict (edgesOfSub edgeList sub) hE'_sub).deg v =
      multiDegree (subgraphEdges es sub) (eV v) := by
    intro v
    unfold EdgeGraph.deg EdgeGraph.incident EdgeGraph.restrict multiDegree
    dsimp only
    have hfilt_eq : ((edgesOfSub edgeList sub).filter fun e => v ∈ H.ends e) =
        ((edgesOfSub edgeList sub).filter fun e => decide (v ∈ H.ends e) = true) := by
      ext e; simp
    rw [hfilt_eq]
    refine hcount (fun e => decide (v ∈ H.ends e)) (fun p => decide (p.1 = eV v ∨ p.2 = eV v)) ?_
    intro k hk
    rw [hsg_elem k hk]
    set e := mapped[k]'(by rw [hmapped_len]; exact hk)
    set a := (H.ends e).out.1
    set b := (H.ends e).out.2
    have huv : H.ends e = s(a, b) := (Quot.out_eq (H.ends e)).symm
    simp only [decide_eq_decide]
    rw [huv, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (eV.injective h).symm
      · exact Or.inr (eV.injective h).symm
  have hmaxDeg : (H.restrict (edgesOfSub edgeList sub) hE'_sub).maxDeg =
      multiMaxDegree (subgraphEdges es sub) := by
    apply Nat.le_antisymm
    · unfold EdgeGraph.maxDeg
      refine Finset.sup_le fun v _ => ?_
      rw [hdeg v]
      exact multiDegree_le_multiMaxDegree _ _
    · rw [multiMaxDegree_le_iff]
      intro w
      have hvw : eV (eV.symm w) = w := eV.apply_symm_apply w
      rw [← hvw, ← hdeg (eV.symm w)]
      exact EdgeGraph.deg_le_maxDeg _ _
  have hmult : ∀ u v : V, (H.restrict (edgesOfSub edgeList sub) hE'_sub).mult u v =
      edgeMultiplicity (subgraphEdges es sub) (eV u) (eV v) := by
    intro u v
    unfold EdgeGraph.mult EdgeGraph.restrict edgeMultiplicity
    dsimp only
    have hfilt_eq : ((edgesOfSub edgeList sub).filter fun e => H.ends e = s(u, v)) =
        ((edgesOfSub edgeList sub).filter fun e => decide (H.ends e = s(u, v)) = true) := by
      ext e; simp
    rw [hfilt_eq]
    refine hcount (fun e => decide (H.ends e = s(u, v)))
      (fun p => decide (s(p.1, p.2) = s(eV u, eV v))) ?_
    intro k hk
    rw [hsg_elem k hk]
    set e := mapped[k]'(by rw [hmapped_len]; exact hk)
    set a := (H.ends e).out.1
    set b := (H.ends e).out.2
    have huv : H.ends e = s(a, b) := (Quot.out_eq (H.ends e)).symm
    simp only [decide_eq_decide]
    rw [huv, Sym2.eq_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨congrArg eV h1, congrArg eV h2⟩
      · exact Or.inr ⟨congrArg eV h1, congrArg eV h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨eV.injective h1, eV.injective h2⟩
      · exact Or.inr ⟨eV.injective h1, eV.injective h2⟩
  have hmaxMult : (H.restrict (edgesOfSub edgeList sub) hE'_sub).maxMult =
      maxEdgeMultiplicity (subgraphEdges es sub) := by
    apply Nat.le_antisymm
    · unfold EdgeGraph.maxMult EdgeGraph.restrict
      dsimp only
      refine Finset.sup_le fun e _ => ?_
      set a := (H.ends e).out.1
      set b := (H.ends e).out.2
      have huv : H.ends e = s(a, b) := (Quot.out_eq (H.ends e)).symm
      have hm_eq : ((edgesOfSub edgeList sub).filter fun e' => H.ends e' = H.ends e).card =
          (H.restrict (edgesOfSub edgeList sub) hE'_sub).mult a b := by
        unfold EdgeGraph.mult EdgeGraph.restrict
        dsimp only
        rw [huv]
      rw [hm_eq, hmult]
      exact edgeMultiplicity_le_maxEdgeMultiplicity _ _ _
    · rw [maxEdgeMultiplicity_le_iff]
      intro a b
      rw [← eV.apply_symm_apply a, ← eV.apply_symm_apply b, ← hmult]
      exact EdgeGraph.mult_le_maxMult _ _ _
  exact ⟨hE'_sub, hE'_card, hdeg, hmaxDeg, hmult, hmaxMult⟩

/-- **Universal `MultiEulerPartitionAlgo V E` from `Vizing.eulerPartitionModel` and
`Vizing.eulerPartitionModel_spec` (`Vizing/Graph/EulerModel.lean`).**

Splits any finite loopless multigraph `H` by running Stage A (`parallelPairModel`) followed by
Stage B (`simpleEulerModel`) on its indexed edge list, achieving `m(Hᵢ) ≤ ⌈m(H)/2⌉`,
`Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1`, and `μ(Hᵢ) ≤ ⌈μ(H)/2⌉`. -/
noncomputable def multiEulerPartitionAlgoOfModel : MultiEulerPartitionAlgo V E where
  constEuler := 1
  constEuler_pos := le_rfl
  split H :=
    let eV := Fintype.equivFin V
    let edgeList := H.edges.toList
    let es := natEdgeListOf H eV edgeList
    let (sub₁, sub₂) := eulerPartitionModel es (List.range edgeList.length)
    (edgesOfSub edgeList sub₁, edgesOfSub edgeList sub₂, H.edges.card + 1)
  spec H := by
    dsimp only
    set eV := Fintype.equivFin V
    set edgeList := H.edges.toList
    set es := natEdgeListOf H eV edgeList
    have hnd_e : edgeList.Nodup := Finset.nodup_toList H.edges
    have hmem_e : ∀ e ∈ edgeList, e ∈ H.edges := fun e he => Finset.mem_toList.mp he
    have hlen_e : edgeList.length = H.edges.card := Finset.length_toList H.edges
    have hes_len : es.length = edgeList.length := natEdgeListOf_length H eV edgeList
    have hloop : IsLoopless es := isLoopless_natEdgeListOf H eV edgeList hmem_e
    have hrange_lt : ∀ i ∈ List.range edgeList.length, i < es.length := fun i hi => by
      rw [hes_len]; exact List.mem_range.mp hi
    have hspec := eulerPartitionModel_spec hloop hrange_lt
    rcases heq : eulerPartitionModel es (List.range edgeList.length) with ⟨sub₁, sub₂⟩
    rw [heq] at hspec
    dsimp only at hspec ⊢
    obtain ⟨hperm, hlen₁, hlen₂, _, hmaxM₁, hmaxM₂, _, hmaxD₁, hmaxD₂, _⟩ := hspec
    have hnd_app : (sub₁ ++ sub₂).Nodup := hperm.nodup_iff.mpr List.nodup_range
    have hnd₁ : sub₁.Nodup := (List.nodup_append.mp hnd_app).1
    have hnd₂ : sub₂.Nodup := (List.nodup_append.mp hnd_app).2.1
    have hdisj_idx : ∀ i ∈ sub₁, i ∉ sub₂ := fun i hi₁ hi₂ =>
      (List.nodup_append.mp hnd_app).2.2 i hi₁ i hi₂ rfl
    have hlt₁ : ∀ i ∈ sub₁, i < edgeList.length := fun i hi =>
      List.mem_range.mp (hperm.subset (List.mem_append_left _ hi))
    have hlt₂ : ∀ i ∈ sub₂, i < edgeList.length := fun i hi =>
      List.mem_range.mp (hperm.subset (List.mem_append_right _ hi))
    have htr₁ := edgesOfSub_transfer H eV edgeList hnd_e hmem_e hnd₁ hlt₁
    have htr₂ := edgesOfSub_transfer H eV edgeList hnd_e hmem_e hnd₂ hlt₂
    have htr0 := edgesOfSub_transfer H eV edgeList hnd_e hmem_e List.nodup_range
      (fun i hi => List.mem_range.mp hi)
    obtain ⟨hsub₁, hcard₁, _, hdeg₁, _, hmult₁⟩ := htr₁
    obtain ⟨hsub₂, hcard₂, _, hdeg₂, _, hmult₂⟩ := htr₂
    obtain ⟨hsub0, _, _, hdeg0, _, hmult0⟩ := htr0
    have hE0_eq : edgesOfSub edgeList (List.range edgeList.length) = H.edges := by
      ext e
      simp only [edgesOfSub, List.mem_toFinset, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨i, _, hi⟩
        exact hmem_e e (List.mem_of_getElem? hi)
      · intro he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr he)
        exact ⟨i, hi, List.getElem?_eq_getElem hi⟩
    have hH_eq : H.restrict (edgesOfSub edgeList (List.range edgeList.length)) hsub0 = H := by
      cases H; simp [EdgeGraph.restrict, hE0_eq]
    rw [hH_eq] at hdeg0 hmult0
    have hdisj_E : Disjoint (edgesOfSub edgeList sub₁) (edgesOfSub edgeList sub₂) := by
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      simp only [edgesOfSub, List.mem_toFinset, List.mem_filterMap] at h1 h2
      obtain ⟨i₁, hi₁, hget₁⟩ := h1
      obtain ⟨i₂, hi₂, hget₂⟩ := h2
      have hi₁_lt : i₁ < edgeList.length := hlt₁ i₁ hi₁
      have hi₂_lt : i₂ < edgeList.length := hlt₂ i₂ hi₂
      rw [List.getElem?_eq_getElem hi₁_lt, Option.some.injEq] at hget₁
      rw [List.getElem?_eq_getElem hi₂_lt, Option.some.injEq] at hget₂
      have heq_i : i₁ = i₂ := (List.Nodup.getElem_inj_iff hnd_e).mp (hget₁.trans hget₂.symm)
      exact hdisj_idx i₁ hi₁ (heq_i ▸ hi₂)
    have hunion_E : edgesOfSub edgeList sub₁ ∪ edgesOfSub edgeList sub₂ = H.edges := by
      ext e
      simp only [Finset.mem_union, edgesOfSub, List.mem_toFinset, List.mem_filterMap]
      constructor
      · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact hmem_e e (List.mem_of_getElem? hi)
      · intro he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr he)
        have hmem_app : i ∈ sub₁ ++ sub₂ := hperm.symm.subset (List.mem_range.mpr hi)
        rcases List.mem_append.mp hmem_app with h1 | h2
        · exact Or.inl ⟨i, h1, List.getElem?_eq_getElem hi⟩
        · exact Or.inr ⟨i, h2, List.getElem?_eq_getElem hi⟩
    rw [List.length_range, hlen_e] at hlen₁ hlen₂
    dsimp only [es] at hmaxD₁ hmaxD₂ hmaxM₁ hmaxM₂
    refine ⟨hdisj_E, hunion_E, by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩
    · intro h₁
      rw [hdeg₁, hdeg0]
      split_ifs at hmaxD₁ <;> omega
    · intro h₂
      rw [hdeg₂, hdeg0]
      split_ifs at hmaxD₂ <;> omega
    · intro h₁
      rw [hmult₁, hmult0]
      exact hmaxM₁
    · intro h₂
      rw [hmult₂, hmult0]
      exact hmaxM₂

/-- Universal `EulerPartitionAlgo V E` induced by `multiEulerPartitionAlgoOfModel`. -/
noncomputable def eulerPartitionAlgoOfModel : EulerPartitionAlgo V E :=
  multiEulerPartitionAlgoOfModel.toEulerPartitionAlgo

end EulerBridge

end Vizing
