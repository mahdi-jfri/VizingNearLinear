module

public import Vizing.DS.Bundle
public import Vizing.Bipartite.Lemma32
public import Vizing.Sec3Prog.PathUFForLoop

/-!
# Base bipartite coloring data structure: definitions, invariants, and freezing

Defines the base coloring data structure `bipBase` for Section 3 (Lemma 3.2), supporting:
* `O(1)` edge color query (`basePhi[e]`),
* `O(1)` edge-of-color query at a vertex (`baseInc[u * Δ + (c - 1)]`),
* `O(1)` missing color query at a vertex (via `vsets` storing `miss_χ(u) ∩ [deg(u)]`),
* `O(1)` two least common colors query (via `colorCount` with `M = Δ, maxC = m`),
* `O(|χ⁻¹(c)| + 1)` color class enumeration (via an intrusive doubly-linked list `ccHead, ccPrev, ccNext`),
* `O(1)` edge color update, and
* `O(m + Δ + 1)` initialization from `Assn.free` and teardown back to `Assn.free` (never scanning `n`
  or `n * Δ`).

Also defines `bipBaseFrozen` (obtained from `bipBase` by zero-cost separation-logic entailment
`bipBase_freeze`), which pins the per-vertex missing-color list `missL u` inside `vsets` so that
`r` parallel views (`Vizing/Sec3Prog/BipColorViewDef.lean`) can read from a single frozen base
coloring without copying it.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Graph endpoint representation and basic coloring facts -/

/-- Endpoint arrays `uArr, vArr` representing a graph `G : EdgeGraph (Fin n) (Fin m)` whose edge
set is `Finset.univ`. -/
structure BipGraphRep {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (uArr vArr : List ℕ) : Prop where
  edges_univ : G.edges = Finset.univ
  uArr_len : uArr.length = m
  vArr_len : vArr.length = m
  ends_eq : ∀ e : Fin m, ∃ hu : uArr.getD e.1 0 < n, ∃ hv : vArr.getD e.1 0 < n,
    G.ends e = s(⟨uArr.getD e.1 0, hu⟩, ⟨vArr.getD e.1 0, hv⟩)

/-- Specification of the 1-based `baseInc` slot value for `(u, c)`: `0` if no edge incident to
`u` has color `c`, or `e + 1` if edge `e < m` incident to `u` has color `c`. -/
def EdgeOfColorSpec {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (χ : Fin m → Option ℕ)
    (u : Fin n) (c val : ℕ) : Prop :=
  (val = 0 → ∀ e : Fin m, u ∈ G.ends e → χ e ≠ some c) ∧
  (∀ e, val = e + 1 → ∃ he : e < m, u ∈ G.ends ⟨e, he⟩ ∧ χ ⟨e, he⟩ = some c)

theorem EdgeOfColorSpec.eq_zero_iff_miss {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} {u : Fin n} {c val : ℕ}
    (huniv : G.edges = Finset.univ) (hc : c ∈ Finset.Icc 1 Δ)
    (hspec : EdgeOfColorSpec G χ u c val) :
    val = 0 ↔ c ∈ G.miss Δ χ u := by
  rw [mem_miss]
  constructor
  · intro h0
    exact ⟨Finset.mem_Icc.mp hc, fun e _ hu hec => hspec.1 h0 e hu hec⟩
  · rintro ⟨_, hno⟩
    by_contra hne
    obtain ⟨he, hu, hce⟩ := hspec.2 (val - 1) (by omega)
    exact hno ⟨val - 1, he⟩ (by rw [huniv]; exact Finset.mem_univ _) hu hce

theorem EdgeOfColorSpec.unique {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} {u : Fin n} {c v₁ v₂ : ℕ}
    (huniv : G.edges = Finset.univ) (hpart : G.IsPartialColoring Δ χ)
    (h1 : EdgeOfColorSpec G χ u c v₁) (h2 : EdgeOfColorSpec G χ u c v₂) :
    v₁ = v₂ := by
  by_cases hv1 : v₁ = 0
  · subst hv1
    by_contra hne
    obtain ⟨he, hu, hce⟩ := h2.2 (v₂ - 1) (by omega)
    exact h1.1 rfl ⟨v₂ - 1, he⟩ hu hce
  · by_cases hv2 : v₂ = 0
    · subst hv2
      obtain ⟨he, hu, hce⟩ := h1.2 (v₁ - 1) (by omega)
      exact absurd hce (h2.1 rfl ⟨v₁ - 1, he⟩ hu)
    · obtain ⟨he1, hu1, hc1⟩ := h1.2 (v₁ - 1) (by omega)
      obtain ⟨he2, hu2, hc2⟩ := h2.2 (v₂ - 1) (by omega)
      by_contra hne
      have hne_fin : (⟨v₁ - 1, he1⟩ : Fin m) ≠ ⟨v₂ - 1, he2⟩ := fun h =>
        hne (by have := congrArg Fin.val h; dsimp at this; omega)
      exact hpart.2 _ (by rw [huniv]; exact Finset.mem_univ _)
        _ (by rw [huniv]; exact Finset.mem_univ _) hne_fin ⟨u, hu1, hu2⟩ c hc1 hc2

/-- Pigeonhole lemma: if `u` has an uncolored incident edge and `G.maxDeg ≤ Δ`, then `u` has at
least one missing color in `{1, …, G.deg u}`. -/
theorem exists_miss_le_deg_of_uncolored {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (_hpart : G.IsPartialColoring Δ χ) (hΔ : G.maxDeg ≤ Δ)
    {e : Fin m} (he : e ∈ G.edges) {u : Fin n} (hu : u ∈ G.ends e) (huncol : χ e = none) :
    (G.miss Δ χ u ∩ Finset.Icc 1 (G.deg u)).Nonempty := by
  classical
  set used := ((G.incident u).erase e).biUnion fun f =>
    match χ f with | none => ∅ | some c => {c}
  have hcard_used : used.card < (Finset.Icc 1 (G.deg u)).card := by
    have h1 : used.card ≤ ((G.incident u).erase e).card := by
      calc used.card ≤ ∑ f ∈ (G.incident u).erase e,
            (match χ f with | none => (∅ : Finset ℕ) | some c => {c}).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ (G.incident u).erase e, 1 := by
              refine Finset.sum_le_sum fun f _ => ?_
              cases χ f <;> simp
        _ = ((G.incident u).erase e).card := by simp
    have he_inc : e ∈ G.incident u := mem_incident.mpr ⟨he, hu⟩
    have h2 : ((G.incident u).erase e).card < (G.incident u).card :=
      Finset.card_erase_lt_of_mem he_inc
    rw [Nat.card_Icc]; change used.card < G.deg u + 1 - 1; unfold EdgeGraph.deg at *; omega
  obtain ⟨c, hcIcc, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_used
  refine ⟨c, Finset.mem_inter.mpr ⟨?_, hcIcc⟩⟩
  have hdeg_le : G.deg u ≤ Δ := le_trans (G.deg_le_maxDeg u) hΔ
  rw [mem_miss]
  refine ⟨⟨(Finset.mem_Icc.mp hcIcc).1, le_trans (Finset.mem_Icc.mp hcIcc).2 hdeg_le⟩,
    fun f hfE hfu hfc => ?_⟩
  have hfe : f ≠ e := fun h => by subst h; rw [huncol] at hfc; simp at hfc
  apply hcnot
  rw [Finset.mem_biUnion]
  exact ⟨f, Finset.mem_erase.mpr ⟨hfe, mem_incident.mpr ⟨hfE, hfu⟩⟩, by simp [hfc]⟩

/-! ### Color-class intrusive doubly-linked list (`ColorClassDLLInv`) -/

/-- Invariant for the color-class doubly-linked list (`ccHead[0..Δ]`, `ccPrev[0..m-1]`,
`ccNext[0..m-1]`) representing the exact color classes `{e < m | χ e = some c}` for `c ∈ [1..Δ]`.
All pointers are 1-based (`0` = null, `e + 1` = edge `e`). Uncolored edges have `ccPrev = ccNext = 0`. -/
structure ColorClassDLLInv (m Δ : ℕ) (χ : Fin m → Option ℕ)
    (ccHead ccPrev ccNext : List ℕ) (ccL : ℕ → List ℕ) : Prop where
  head_len : ccHead.length = Δ + 1
  prev_len : ccPrev.length = m
  next_len : ccNext.length = m
  head_zero : ccHead.getD 0 0 = 0
  nodup : ∀ c ∈ Finset.Icc 1 Δ, (ccL c).Nodup
  mem_iff : ∀ c ∈ Finset.Icc 1 Δ, ∀ e : Fin m, e.1 ∈ ccL c ↔ χ e = some c
  lt_m : ∀ c ∈ Finset.Icc 1 Δ, ∀ e ∈ ccL c, e < m
  head_eq : ∀ c ∈ Finset.Icc 1 Δ,
    ccHead.getD c 0 = match ccL c with | [] => 0 | e :: _ => e + 1
  prev_eq : ∀ c ∈ Finset.Icc 1 Δ, ∀ i (hi : i < (ccL c).length),
    ccPrev.getD ((ccL c)[i]) 0 =
      if h0 : i = 0 then 0 else (ccL c)[i - 1]'(by omega) + 1
  next_eq : ∀ c ∈ Finset.Icc 1 Δ, ∀ i (hi : i < (ccL c).length),
    ccNext.getD ((ccL c)[i]) 0 =
      if h1 : i + 1 < (ccL c).length then (ccL c)[i + 1] + 1 else 0
  uncol_zero : ∀ e : Fin m, χ e = none → ccPrev.getD e.1 0 = 0 ∧ ccNext.getD e.1 0 = 0

theorem ColorClassDLLInv.empty (m Δ : ℕ) :
    ColorClassDLLInv m Δ (fun _ => none)
      (List.replicate (Δ + 1) 0) (List.replicate m 0) (List.replicate m 0) (fun _ => []) where
  head_len := List.length_replicate
  prev_len := List.length_replicate
  next_len := List.length_replicate
  head_zero := by simp [List.getD_eq_getElem?_getD]
  nodup _ _ := List.nodup_nil
  mem_iff _ _ _ := by simp
  lt_m _ _ _ h := nomatch h
  head_eq c hc := by
    have hc' := (Finset.mem_Icc.mp hc).2
    simp [List.getD_eq_getElem?_getD, show c < Δ + 1 by omega]
  prev_eq _ _ _ hi := nomatch hi
  next_eq _ _ _ hi := nomatch hi
  uncol_zero e _ := by simp [List.getD_eq_getElem?_getD, e.2]

theorem ColorClassDLLInv.insertHead {m Δ : ℕ} {χ : Fin m → Option ℕ}
    {ccHead ccPrev ccNext : List ℕ} {ccL : ℕ → List ℕ}
    (hI : ColorClassDLLInv m Δ χ ccHead ccPrev ccNext ccL)
    {e : Fin m} {c : ℕ} (hc : c ∈ Finset.Icc 1 Δ) (huncol : χ e = none) :
    let oldH := ccHead.getD c 0
    let ccHead' := ccHead.set c (e.1 + 1)
    let ccNext' := ccNext.set e.1 oldH
    let ccPrev' := if 0 < oldH then ccPrev.set (oldH - 1) (e.1 + 1) else ccPrev
    ColorClassDLLInv m Δ (Function.update χ e (some c)) ccHead' ccPrev' ccNext'
      (Function.update ccL c (e.1 :: ccL c)) := by
  dsimp only
  have hc_lt : c < Δ + 1 := by have := (Finset.mem_Icc.mp hc).2; omega
  have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have he_not : e.1 ∉ ccL c := fun hm => by
    have := (hI.mem_iff c hc e).mp hm; rw [huncol] at this; simp at this
  have hhead_c := hI.head_eq c hc
  have hprev_e : ccPrev.getD e.1 0 = 0 := (hI.uncol_zero e huncol).1
  refine {
    head_len := by simp [hI.head_len]
    prev_len := by split_ifs <;> simp [hI.prev_len]
    next_len := by simp [hI.next_len]
    head_zero := by
      rw [puf_getD_set, hI.head_len]
      simp only [show 0 ≠ c by omega, false_and, ↓reduceIte, hI.head_zero]
    nodup := fun c' hc' => by
      by_cases hcc : c' = c
      · subst c'; rw [Function.update_self]; exact List.nodup_cons.mpr ⟨he_not, hI.nodup c hc⟩
      · rw [Function.update_of_ne hcc]; exact hI.nodup c' hc'
    mem_iff := fun c' hc' f => by
      by_cases hcc : c' = c
      · subst c'; rw [Function.update_self]
        by_cases hfe : f = e
        · subst f; simp [Function.update_self]
        · have hne : f.1 ≠ e.1 := fun h => hfe (Fin.ext h)
          rw [Function.update_of_ne hfe, List.mem_cons]
          simp [hne, hI.mem_iff c hc f]
      · rw [Function.update_of_ne hcc]
        by_cases hfe : f = e
        · subst f; rw [Function.update_self]
          constructor
          · intro hm; have := (hI.mem_iff c' hc' e).mp hm; rw [huncol] at this; simp at this
          · intro h; exact absurd (Option.some.inj h).symm hcc
        · rw [Function.update_of_ne hfe]; exact hI.mem_iff c' hc' f
    lt_m := fun c' hc' f hf => by
      by_cases hcc : c' = c
      · subst c'; rw [Function.update_self, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact e.2
        · exact hI.lt_m c hc f hf
      · rw [Function.update_of_ne hcc] at hf; exact hI.lt_m c' hc' f hf
    head_eq := fun c' hc' => by
      rw [puf_getD_set, hI.head_len]
      by_cases hcc : c' = c
      · subst c'; simp [hc_lt, Function.update_self]
      · simp only [hcc, false_and, ↓reduceIte, Function.update_of_ne hcc]; exact hI.head_eq c' hc'
    prev_eq := fun c' hc' i hi => by
      by_cases hcc : c' = c
      · subst c'
        simp only [Function.update_self] at hi ⊢
        have hcases : ccL c = [] ∨ ∃ h0 tl, ccL c = h0 :: tl := by
          cases ccL c with
          | nil => exact Or.inl rfl
          | cons a as => exact Or.inr ⟨a, as, rfl⟩
        rcases hcases with hL | ⟨h0, tl, hL⟩
        · have h0 : ccHead.getD c 0 = 0 := by rw [hhead_c, hL]
          have hi0 : i = 0 := by simp [hL] at hi; omega
          subst hi0
          simp only [h0, Nat.not_lt_zero, ↓reduceIte, List.getElem_cons_zero, ↓reduceDIte, hprev_e]
        · have hhd : ccHead.getD c 0 = h0 + 1 := by rw [hhead_c, hL]
          have hh0_lt : h0 < m := hI.lt_m c hc h0 (by rw [hL]; exact List.mem_cons_self ..)
          have hpos : 0 < ccHead.getD c 0 := by omega
          simp only [hpos, ↓reduceIte]
          rw [hhd, Nat.add_sub_cancel, puf_getD_set, hI.prev_len]
          cases i with
          | zero =>
            have hne : e.1 ≠ h0 := fun h => he_not (by rw [hL, h]; exact List.mem_cons_self ..)
            simp only [List.getElem_cons_zero, hne, false_and, ↓reduceIte, ↓reduceDIte, hprev_e]
          | succ j =>
            simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel]
            cases j with
            | zero =>
              have hget0 : (ccL c)[0]'(by simp at hi; omega) = h0 := by simp [hL]
              simp only [hget0, hh0_lt, and_self, ↓reduceIte, List.getElem_cons_zero]
            | succ k =>
              have hnd : (h0 :: tl).Nodup := hL ▸ hI.nodup c hc
              have hk1 : k + 1 < (ccL c).length := by simp at hi; omega
              have hk1' : k + 1 < (h0 :: tl).length := by rwa [← hL]
              have hne : (h0 :: tl)[k + 1]'hk1' ≠ h0 := by
                intro heq
                have h0eq : (h0 :: tl)[0]'(by simp) = h0 := rfl
                have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans h0eq.symm)
                omega
              have hne' : (ccL c)[k + 1]'hk1 ≠ h0 := by
                have hge : (ccL c)[k + 1]'hk1 = (h0 :: tl)[k + 1]'hk1' := by simp [hL]
                rwa [hge]
              simp only [List.getElem_cons_succ, hne', false_and, ↓reduceIte]
              have hp := hI.prev_eq c hc (k + 1) hk1
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hp
              exact hp
      · simp only [Function.update_of_ne hcc] at hi ⊢
        have hf_ne_h0 : ∀ h0 tl, ccL c = h0 :: tl → (ccL c')[i] ≠ h0 := fun h0 tl hL heq => by
          have hf_lt : (ccL c')[i] < m := hI.lt_m c' hc' _ (List.getElem_mem hi)
          have h1 := (hI.mem_iff c' hc' ⟨(ccL c')[i], hf_lt⟩).mp (List.getElem_mem hi)
          have h2 := (hI.mem_iff c hc ⟨(ccL c')[i], hf_lt⟩).mp (by rw [hL]; simp [heq])
          exact hcc (Option.some.inj (h1.symm.trans h2))
        by_cases hpos : 0 < ccHead.getD c 0
        · simp only [hpos, ↓reduceIte]
          have hcases : ccL c = [] ∨ ∃ h0 tl, ccL c = h0 :: tl := by
            cases ccL c with
            | nil => exact Or.inl rfl
            | cons a as => exact Or.inr ⟨a, as, rfl⟩
          rcases hcases with hL | ⟨h0, tl, hL⟩
          · rw [hL] at hhead_c; simp only at hhead_c; omega
          · have hhd : ccHead.getD c 0 = h0 + 1 := by rw [hhead_c, hL]
            rw [puf_getD_set, hI.prev_len, hhd, Nat.add_sub_cancel]
            simp only [hf_ne_h0 h0 tl hL, false_and, ↓reduceIte]
            exact hI.prev_eq c' hc' i hi
        · simp only [hpos, ↓reduceIte]; exact hI.prev_eq c' hc' i hi
    next_eq := fun c' hc' i hi => by
      rw [puf_getD_set, hI.next_len]
      by_cases hcc : c' = c
      · subst c'
        simp only [Function.update_self] at hi ⊢
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, e.2, and_self, ↓reduceIte, zero_add]
          cases hL : ccL c with
          | nil => rw [hhead_c, hL]; simp
          | cons h0 tl => rw [hhead_c, hL]; simp
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hne : (ccL c)[j]'(by simp at hi; omega) ≠ e.1 := fun h =>
            he_not (h ▸ List.getElem_mem (by simp at hi; omega))
          simp only [hne, false_and, ↓reduceIte]
          have hn := hI.next_eq c hc j (by simp at hi; omega)
          simpa [List.length_cons] using hn
      · simp only [Function.update_of_ne hcc] at hi ⊢
        have hne : (ccL c')[i] ≠ e.1 := fun h => by
          have := (hI.mem_iff c' hc' e).mp (h ▸ List.getElem_mem hi)
          rw [huncol] at this; simp at this
        simp only [hne, false_and, ↓reduceIte]
        exact hI.next_eq c' hc' i hi
    uncol_zero := fun f hf => by
      have hfe : f ≠ e := fun h => by subst f; rw [Function.update_self] at hf; simp at hf
      rw [Function.update_of_ne hfe] at hf
      have hne : f.1 ≠ e.1 := fun h => hfe (Fin.ext h)
      refine ⟨?_, ?_⟩
      · split_ifs with hpos
        · cases hL : ccL c with
          | nil => rw [hL] at hhead_c; simp only at hhead_c; omega
          | cons h0 tl =>
            have hhd : ccHead.getD c 0 = h0 + 1 := by rw [hhead_c, hL]
            have hne_h0 : f.1 ≠ h0 := fun h => by
              have := (hI.mem_iff c hc f).mp (by rw [hL, h]; exact List.mem_cons_self ..)
              rw [hf] at this; simp at this
            rw [puf_getD_set, hI.prev_len, hhd, Nat.add_sub_cancel]
            simp only [hne_h0, false_and, ↓reduceIte, (hI.uncol_zero f hf).1]
        · exact (hI.uncol_zero f hf).1
      · rw [puf_getD_set, hI.next_len]
        simp only [hne, false_and, ↓reduceIte, (hI.uncol_zero f hf).2]
  }

/-- List split around element `a` in a nodup list: `l = l₁ ++ a :: l₂` and `l.erase a = l₁ ++ l₂`. -/
private theorem nodup_erase_split {l : List ℕ} (hnd : l.Nodup) {a : ℕ} (ha : a ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ l.erase a = l₁ ++ l₂ ∧ a ∉ l₁ ∧ a ∉ l₂ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hnd' := List.nodup_append.mp hnd
  have ha1 : a ∉ l₁ := fun h => hnd'.2.2 a h a (List.mem_cons_self ..) rfl
  have ha2 : a ∉ l₂ := (List.nodup_cons.mp hnd'.2.1).1
  refine ⟨l₁, l₂, rfl, ?_, ha1, ha2⟩
  rw [List.erase_append_right _ ha1, List.erase_cons_head]

theorem ColorClassDLLInv.remove {m Δ : ℕ} {χ : Fin m → Option ℕ}
    {ccHead ccPrev ccNext : List ℕ} {ccL : ℕ → List ℕ}
    (hI : ColorClassDLLInv m Δ χ ccHead ccPrev ccNext ccL)
    {e : Fin m} {c : ℕ} (hc : c ∈ Finset.Icc 1 Δ) (hce : χ e = some c) :
    let pv := ccPrev.getD e.1 0
    let nx := ccNext.getD e.1 0
    let ccHead' := if pv = 0 then ccHead.set c nx else ccHead
    let ccNext₁ := if 0 < pv then ccNext.set (pv - 1) nx else ccNext
    let ccPrev₁ := if 0 < nx then ccPrev.set (nx - 1) pv else ccPrev
    let ccPrev' := ccPrev₁.set e.1 0
    let ccNext' := ccNext₁.set e.1 0
    ColorClassDLLInv m Δ (Function.update χ e none) ccHead' ccPrev' ccNext'
      (Function.update ccL c ((ccL c).erase e.1)) := by
  dsimp only
  have hc_lt : c < Δ + 1 := by have := (Finset.mem_Icc.mp hc).2; omega
  have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have he_mem : e.1 ∈ ccL c := (hI.mem_iff c hc e).mpr hce
  obtain ⟨l₁, l₂, hL, herase, he1, he2⟩ := nodup_erase_split (hI.nodup c hc) he_mem
  have hnd_full : (l₁ ++ e.1 :: l₂).Nodup := hL ▸ hI.nodup c hc
  have hnd_er : (l₁ ++ l₂).Nodup := herase ▸ (hI.nodup c hc).erase e.1
  have hi_e : l₁.length < (ccL c).length := by rw [hL]; simp
  have hget_e : (ccL c)[l₁.length]'hi_e = e.1 := by simp [hL]
  have hpv_eq : ccPrev.getD e.1 0 =
      if h0 : l₁.length = 0 then 0 else l₁[l₁.length - 1]'(by omega) + 1 := by
    have hp := hI.prev_eq c hc l₁.length hi_e
    rw [hget_e] at hp
    rw [hp]
    split_ifs with h0
    · rfl
    · congr 1
      simp only [hL, List.getElem_append_left (show l₁.length - 1 < l₁.length by omega)]
  have hget_L : ∀ j (hj₁ : j < (ccL c).length) (hj₂ : j < (l₁ ++ e.1 :: l₂).length),
      (ccL c)[j]'hj₁ = (l₁ ++ e.1 :: l₂)[j]'hj₂ := fun j _ _ => by simp [hL]
  have hget_E : ∀ j (hj₁ : j < ((ccL c).erase e.1).length) (hj₂ : j < (l₁ ++ l₂).length),
      ((ccL c).erase e.1)[j]'hj₁ = (l₁ ++ l₂)[j]'hj₂ := fun j _ _ => by simp [herase]
  have hl2_cases : l₂ = [] ∨ ∃ b0 bs, l₂ = b0 :: bs := by
    cases l₂ with
    | nil => exact Or.inl rfl
    | cons b bs => exact Or.inr ⟨b, bs, rfl⟩
  have hnx_nil : l₂ = [] → ccNext.getD e.1 0 = 0 := fun hl2 => by
    have hn := hI.next_eq c hc l₁.length hi_e
    rw [hget_e] at hn
    have hnot : ¬ (l₁.length + 1 < (ccL c).length) := by rw [hL, hl2]; simp
    simpa [hnot] using hn
  have hnx_cons : ∀ b bs, l₂ = b :: bs → ccNext.getD e.1 0 = b + 1 := fun b bs hl2 => by
    have hn := hI.next_eq c hc l₁.length hi_e
    rw [hget_e] at hn
    have hlt : l₁.length + 1 < (ccL c).length := by rw [hL, hl2]; simp
    rw [hn]; simp only [hlt, ↓reduceDIte]
    congr 1
    rw [hget_L (l₁.length + 1) hlt (by rw [hl2]; simp)]
    simp only [List.getElem_append_right (by omega : l₁.length ≤ l₁.length + 1),
      show l₁.length + 1 - l₁.length = 1 by omega, hl2, List.getElem_cons_succ, List.getElem_cons_zero]
  have hpv_ne_e : ∀ p, ccPrev.getD e.1 0 = p + 1 → p ≠ e.1 ∧ p < m := by
    intro p hp
    rw [hpv_eq] at hp
    by_cases h0 : l₁.length = 0
    · simp only [h0, ↓reduceDIte] at hp; omega
    · simp only [h0, ↓reduceDIte] at hp
      have hp_mem : p ∈ l₁ := by
        have : p = l₁[l₁.length - 1]'(by omega) := by omega
        rw [this]; exact List.getElem_mem _
      exact ⟨fun heq => he1 (heq ▸ hp_mem), hI.lt_m c hc p (by rw [hL]; exact List.mem_append_left _ hp_mem)⟩
  have hnx_ne_e : ∀ b, ccNext.getD e.1 0 = b + 1 → b ≠ e.1 ∧ b < m := by
    intro b hb
    rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
    · rw [hnx_nil hl2] at hb; omega
    · rw [hnx_cons b0 bs hl2] at hb
      have hb0 : b = b0 := by omega
      subst b
      exact ⟨fun heq => he2 (by rw [hl2, heq]; exact List.mem_cons_self ..),
        hI.lt_m c hc b0 (by rw [hL, hl2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
  have hpv_len : (if 0 < ccNext.getD e.1 0 then ccPrev.set (ccNext.getD e.1 0 - 1) (ccPrev.getD e.1 0) else ccPrev).length = m := by
    split_ifs <;> simp [hI.prev_len]
  have hnx_len : (if 0 < ccPrev.getD e.1 0 then ccNext.set (ccPrev.getD e.1 0 - 1) (ccNext.getD e.1 0) else ccNext).length = m := by
    split_ifs <;> simp [hI.next_len]
  refine {
    head_len := by split_ifs <;> simp [hI.head_len]
    prev_len := by rw [List.length_set, hpv_len]
    next_len := by rw [List.length_set, hnx_len]
    head_zero := by
      split_ifs
      · rw [puf_getD_set, hI.head_len]; simp only [show 0 ≠ c by omega, false_and, ↓reduceIte, hI.head_zero]
      · exact hI.head_zero
    nodup := fun c' hc' => by
      by_cases hcc : c' = c
      · subst c'; rw [Function.update_self]; exact (hI.nodup c hc).erase e.1
      · rw [Function.update_of_ne hcc]; exact hI.nodup c' hc'
    mem_iff := fun c' hc' f => by
      by_cases hcc : c' = c
      · subst c'; rw [Function.update_self]
        by_cases hfe : f = e
        · subst f; rw [Function.update_self, herase, List.mem_append]
          simp [he1, he2]
        · have hne : f.1 ≠ e.1 := fun h => hfe (Fin.ext h)
          rw [Function.update_of_ne hfe, List.mem_erase_of_ne hne]
          exact hI.mem_iff c hc f
      · rw [Function.update_of_ne hcc]
        by_cases hfe : f = e
        · subst f; rw [Function.update_self]
          constructor
          · intro hm; have := (hI.mem_iff c' hc' e).mp hm; rw [hce] at this; exact absurd (Option.some.inj this).symm hcc
          · simp
        · rw [Function.update_of_ne hfe]; exact hI.mem_iff c' hc' f
    lt_m := fun c' hc' f hf => by
      by_cases hcc : c' = c
      · subst c'; rw [Function.update_self] at hf
        exact hI.lt_m c hc f (List.mem_of_mem_erase hf)
      · rw [Function.update_of_ne hcc] at hf; exact hI.lt_m c' hc' f hf
    head_eq := fun c' hc' => by
      by_cases hcc : c' = c
      · subst c'
        rw [Function.update_self, herase]
        have hl1_cases : l₁ = [] ∨ ∃ a as, l₁ = a :: as := by
          cases l₁ with
          | nil => exact Or.inl rfl
          | cons a as => exact Or.inr ⟨a, as, rfl⟩
        rcases hl1_cases with hl1 | ⟨a, as, hl1⟩
        · have hp0 : ccPrev.getD e.1 0 = 0 := by rw [hpv_eq]; simp [hl1]
          simp only [hp0, ↓reduceIte, puf_getD_set, hI.head_len, hc_lt, and_self, hl1, List.nil_append]
          rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
          · rw [hl2]; exact hnx_nil hl2
          · rw [hl2]; exact hnx_cons b0 bs hl2
        · have hppos : ccPrev.getD e.1 0 ≠ 0 := by rw [hpv_eq]; simp [hl1]
          simp only [hppos, ↓reduceIte, hl1, List.cons_append]
          have hh := hI.head_eq c hc
          rwa [hL, hl1, List.cons_append] at hh
      · rw [Function.update_of_ne hcc]
        by_cases hp0 : ccPrev.getD e.1 0 = 0
        · simp only [hp0, ↓reduceIte, puf_getD_set, hI.head_len, hcc, false_and]
          exact hI.head_eq c' hc'
        · simp only [hp0, ↓reduceIte]; exact hI.head_eq c' hc'
    prev_eq := fun c' hc' i hi => by
      rw [puf_getD_set, hpv_len]
      by_cases hcc : c' = c
      · subst c'
        simp only [Function.update_self] at hi ⊢
        have hget_ne_e : ((ccL c).erase e.1)[i]'hi ≠ e.1 := fun h => by
          have hm : ((ccL c).erase e.1)[i]'hi ∈ (ccL c).erase e.1 := List.getElem_mem hi
          rw [h, herase, List.mem_append] at hm; exact hm.elim he1 he2
        simp only [hget_ne_e, false_and, ↓reduceIte]
        have hi' : i < (l₁ ++ l₂).length := by rwa [← herase]
        have hget_er : ((ccL c).erase e.1)[i]'hi = (l₁ ++ l₂)[i]'hi' := hget_E i hi hi'
        by_cases hil : i < l₁.length
        · have hne_nx : ∀ b, ccNext.getD e.1 0 = b + 1 → ((ccL c).erase e.1)[i]'hi ≠ b := fun b hb heq => by
            rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
            · rw [hnx_nil hl2] at hb; omega
            · rw [hnx_cons b0 bs hl2] at hb
              have hb0 : b = b0 := by omega
              have hm1 : b0 ∈ l₁ := by
                have : b0 = l₁[i]'hil := by rw [← hb0, ← heq, hget_er, List.getElem_append_left hil]
                rw [this]; exact List.getElem_mem _
              have hdisj := (List.nodup_append.mp hnd_full).2.2 b0 hm1 b0
                (by rw [hl2]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              exact hdisj rfl
          have hprev_same : (if 0 < ccNext.getD e.1 0 then ccPrev.set (ccNext.getD e.1 0 - 1) (ccPrev.getD e.1 0) else ccPrev).getD
              (((ccL c).erase e.1)[i]'hi) 0 = ccPrev.getD (((ccL c).erase e.1)[i]'hi) 0 := by
            by_cases hpos : 0 < ccNext.getD e.1 0
            · simp only [hpos, ↓reduceIte, puf_getD_set, hI.prev_len]
              have := hne_nx (ccNext.getD e.1 0 - 1) (by omega)
              simp only [this, false_and, ↓reduceIte]
            · simp only [hpos, ↓reduceIte]
          rw [hprev_same]
          have hiL : i < (ccL c).length := by rw [hL]; simp; omega
          have hp := hI.prev_eq c hc i hiL
          have hge1 : (ccL c)[i]'hiL = ((ccL c).erase e.1)[i]'hi := by
            rw [hget_L i hiL (by simp; omega), hget_er, List.getElem_append_left hil, List.getElem_append_left hil]
          rw [← hge1, hp]
          by_cases h0 : i = 0
          · simp only [h0, ↓reduceDIte]
          · simp only [h0, ↓reduceDIte]
            congr 1
            rw [hget_L (i - 1) _ (by simp; omega), hget_E (i - 1) _ (by simp; omega),
              List.getElem_append_left (show i - 1 < l₁.length by omega),
              List.getElem_append_left (show i - 1 < l₁.length by omega)]
        · -- `i ≥ l₁.length`
          by_cases heq_l : i = l₁.length
          · subst i
            rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
            · rw [hl2] at hi'; simp at hi'
            · have hnx_b0 : ccNext.getD e.1 0 = b0 + 1 := hnx_cons b0 bs hl2
              have hpos : 0 < ccNext.getD e.1 0 := by omega
              have hget_b0 : ((ccL c).erase e.1)[l₁.length]'hi = b0 := by
                rw [hget_er, List.getElem_append_right le_rfl]
                simp [hl2]
              have hb0_lt : b0 < m := (hnx_ne_e b0 hnx_b0).2
              simp only [hpos, ↓reduceIte]
              rw [hget_b0, hnx_b0, Nat.add_sub_cancel, puf_getD_set, hI.prev_len]
              simp only [hb0_lt, and_self, ↓reduceIte, hpv_eq]
              by_cases h0 : l₁.length = 0
              · simp only [h0, ↓reduceDIte]
              · simp only [h0, ↓reduceDIte]
                congr 1
                rw [hget_E (l₁.length - 1) _ (by simp; omega),
                  List.getElem_append_left (show l₁.length - 1 < l₁.length by omega)]
          · -- `i > l₁.length`
            have hgt : l₁.length < i := by omega
            rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
            · rw [hl2] at hi'; simp at hi'; omega
            · have hnx_b0 : ccNext.getD e.1 0 = b0 + 1 := hnx_cons b0 bs hl2
              have hne_b0 : ((ccL c).erase e.1)[i]'hi ≠ b0 := fun heq => by
                have h1 : (l₁ ++ l₂)[i]'hi' = (l₁ ++ l₂)[l₁.length]'(by rw [hl2]; simp) := by
                  rw [← hget_er, heq, List.getElem_append_right le_rfl]; simp [hl2]
                have := (List.Nodup.getElem_inj_iff hnd_er).mp h1
                omega
              have hpos : 0 < ccNext.getD e.1 0 := by omega
              simp only [hpos, ↓reduceIte]
              rw [hnx_b0, Nat.add_sub_cancel, puf_getD_set, hI.prev_len]
              simp only [hne_b0, false_and, ↓reduceIte]
              have hiL1 : i + 1 < (ccL c).length := by rw [hL]; simp at hi' ⊢; omega
              have hp := hI.prev_eq c hc (i + 1) hiL1
              have hge1 : (ccL c)[i + 1]'hiL1 = ((ccL c).erase e.1)[i]'hi := by
                rw [hget_L (i + 1) hiL1 (by simp at hi' ⊢; omega), hget_er,
                  List.getElem_append_right (by omega : l₁.length ≤ i + 1),
                  List.getElem_append_right (by omega : l₁.length ≤ i)]
                have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
                simp only [hsub, List.getElem_cons_succ]
              rw [← hge1, hp]
              have hi_ne0 : i ≠ 0 := by omega
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hi_ne0,
                Nat.add_sub_cancel]
              congr 1
              rw [hget_L i _ (by simp at hi' ⊢; omega), hget_E (i - 1) _ (by simp at hi' ⊢; omega),
                List.getElem_append_right (by omega : l₁.length ≤ i),
                List.getElem_append_right (by omega : l₁.length ≤ i - 1)]
              have hsub : i - l₁.length = (i - 1 - l₁.length) + 1 := by omega
              simp only [hsub, List.getElem_cons_succ]
      · simp only [Function.update_of_ne hcc] at hi ⊢
        have hf_lt : (ccL c')[i] < m := hI.lt_m c' hc' _ (List.getElem_mem hi)
        have hf_col := (hI.mem_iff c' hc' ⟨(ccL c')[i], hf_lt⟩).mp (List.getElem_mem hi)
        have hne_e : (ccL c')[i] ≠ e.1 := fun h => by
          have : χ e = some c' := by convert hf_col using 2; exact Fin.ext h.symm
          rw [hce] at this; exact hcc (Option.some.inj this).symm
        simp only [hne_e, false_and, ↓reduceIte]
        by_cases hpos : 0 < ccNext.getD e.1 0
        · simp only [hpos, ↓reduceIte, puf_getD_set, hI.prev_len]
          have hne_nx : (ccL c')[i] ≠ ccNext.getD e.1 0 - 1 := fun h => by
            rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
            · rw [hnx_nil hl2] at hpos; omega
            · have hb0 : ccNext.getD e.1 0 = b0 + 1 := hnx_cons b0 bs hl2
              have hval : (ccL c')[i] = b0 := by omega
              have hb0_col := (hI.mem_iff c hc ⟨(ccL c')[i], hf_lt⟩).mp (by
                dsimp only; rw [hL, hl2, hval]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              exact hcc (Option.some.inj (hf_col.symm.trans hb0_col))
          simp only [hne_nx, false_and, ↓reduceIte, hI.prev_eq c' hc' i hi]
        · simp only [hpos, ↓reduceIte]; exact hI.prev_eq c' hc' i hi
    next_eq := fun c' hc' i hi => by
      rw [puf_getD_set, hnx_len]
      by_cases hcc : c' = c
      · subst c'
        simp only [Function.update_self] at hi ⊢
        have hget_ne_e : ((ccL c).erase e.1)[i]'hi ≠ e.1 := fun h => by
          have hm : ((ccL c).erase e.1)[i]'hi ∈ (ccL c).erase e.1 := List.getElem_mem hi
          rw [h, herase, List.mem_append] at hm; exact hm.elim he1 he2
        simp only [hget_ne_e, false_and, ↓reduceIte]
        have hi' : i < (l₁ ++ l₂).length := by rwa [← herase]
        have hget_er : ((ccL c).erase e.1)[i]'hi = (l₁ ++ l₂)[i]'hi' := hget_E i hi hi'
        by_cases hil : i < l₁.length
        · by_cases hlast : i + 1 = l₁.length
          · -- `i = l₁.length - 1`: predecessor of `e`!
            have hl1_pos : l₁.length ≠ 0 := by omega
            have hpv_i : ccPrev.getD e.1 0 = ((ccL c).erase e.1)[i]'hi + 1 := by
              rw [hpv_eq]; simp only [hl1_pos, ↓reduceDIte]
              congr 1; rw [hget_er, List.getElem_append_left hil]; congr 1; omega
            have hpos : 0 < ccPrev.getD e.1 0 := by omega
            have hi_lt_m : ((ccL c).erase e.1)[i]'hi < m := hI.lt_m c hc _ (List.mem_of_mem_erase (List.getElem_mem hi))
            simp only [hpos, ↓reduceIte]
            rw [hpv_i, Nat.add_sub_cancel, puf_getD_set, hI.next_len]
            simp only [hi_lt_m, and_self, ↓reduceIte]
            rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
            · have hnot : ¬ (i + 1 < ((ccL c).erase e.1).length) := by rw [herase, hl2]; simp; omega
              simp only [hnot, ↓reduceDIte]; exact hnx_nil hl2
            · have hlt : i + 1 < ((ccL c).erase e.1).length := by rw [herase, hl2]; simp; omega
              simp only [hlt, ↓reduceDIte]
              rw [hnx_cons b0 bs hl2]
              congr 1
              rw [hget_E (i + 1) hlt (by rw [hl2]; simp; omega),
                List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
              simp [hlast, hl2]
          · -- `i + 1 < l₁.length`
            have hlt1 : i + 1 < l₁.length := by omega
            have hne_pv : ∀ p, ccPrev.getD e.1 0 = p + 1 → ((ccL c).erase e.1)[i]'hi ≠ p := fun p hp heq => by
              rw [hpv_eq] at hp
              have hl1_pos : l₁.length ≠ 0 := by omega
              simp only [hl1_pos, ↓reduceDIte] at hp
              have h1 : (l₁ ++ l₂)[i]'hi' = (l₁ ++ l₂)[l₁.length - 1]'(by simp; omega) := by
                rw [← hget_er, List.getElem_append_left (by omega : l₁.length - 1 < l₁.length)]; omega
              have := (List.Nodup.getElem_inj_iff hnd_er).mp h1
              omega
            have hnext_same : (if 0 < ccPrev.getD e.1 0 then ccNext.set (ccPrev.getD e.1 0 - 1) (ccNext.getD e.1 0) else ccNext).getD
                (((ccL c).erase e.1)[i]'hi) 0 = ccNext.getD (((ccL c).erase e.1)[i]'hi) 0 := by
              by_cases hpos : 0 < ccPrev.getD e.1 0
              · simp only [hpos, ↓reduceIte, puf_getD_set, hI.next_len]
                have := hne_pv (ccPrev.getD e.1 0 - 1) (by omega)
                simp only [this, false_and, ↓reduceIte]
              · simp only [hpos, ↓reduceIte]
            rw [hnext_same]
            have hiL : i < (ccL c).length := by rw [hL]; simp; omega
            have hn := hI.next_eq c hc i hiL
            have hge1 : (ccL c)[i]'hiL = ((ccL c).erase e.1)[i]'hi := by
              rw [hget_L i hiL (by simp; omega), hget_er, List.getElem_append_left hil, List.getElem_append_left hil]
            rw [← hge1, hn]
            have hlt_orig : i + 1 < (ccL c).length := by rw [hL]; simp; omega
            have hlt_er : i + 1 < ((ccL c).erase e.1).length := by rw [herase]; simp; omega
            simp only [hlt_orig, hlt_er, ↓reduceDIte]
            congr 1
            rw [hget_L (i + 1) hlt_orig (by simp; omega), hget_E (i + 1) hlt_er (by simp; omega),
              List.getElem_append_left hlt1, List.getElem_append_left hlt1]
        · -- `i ≥ l₁.length`
          have hge : l₁.length ≤ i := by omega
          have hne_pv : ∀ p, ccPrev.getD e.1 0 = p + 1 → ((ccL c).erase e.1)[i]'hi ≠ p := fun p hp heq => by
            rw [hpv_eq] at hp
            by_cases h0 : l₁.length = 0
            · simp only [h0, ↓reduceDIte] at hp; omega
            · simp only [h0, ↓reduceDIte] at hp
              have h1 : (l₁ ++ l₂)[i]'hi' = (l₁ ++ l₂)[l₁.length - 1]'(by simp; omega) := by
                rw [← hget_er, List.getElem_append_left (by omega : l₁.length - 1 < l₁.length)]; omega
              have := (List.Nodup.getElem_inj_iff hnd_er).mp h1
              omega
          have hnext_same : (if 0 < ccPrev.getD e.1 0 then ccNext.set (ccPrev.getD e.1 0 - 1) (ccNext.getD e.1 0) else ccNext).getD
              (((ccL c).erase e.1)[i]'hi) 0 = ccNext.getD (((ccL c).erase e.1)[i]'hi) 0 := by
            by_cases hpos : 0 < ccPrev.getD e.1 0
            · simp only [hpos, ↓reduceIte, puf_getD_set, hI.next_len]
              have := hne_pv (ccPrev.getD e.1 0 - 1) (by omega)
              simp only [this, false_and, ↓reduceIte]
            · simp only [hpos, ↓reduceIte]
          rw [hnext_same]
          have hiL1 : i + 1 < (ccL c).length := by rw [hL]; simp at hi' ⊢; omega
          have hn := hI.next_eq c hc (i + 1) hiL1
          have hge1 : (ccL c)[i + 1]'hiL1 = ((ccL c).erase e.1)[i]'hi := by
            rw [hget_L (i + 1) hiL1 (by simp at hi' ⊢; omega), hget_er,
              List.getElem_append_right (by omega : l₁.length ≤ i + 1),
              List.getElem_append_right hge]
            have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ]
          rw [← hge1, hn]
          have hiff : (i + 1 + 1 < (ccL c).length) ↔ (i + 1 < ((ccL c).erase e.1).length) := by
            rw [herase, hL]; simp; omega
          by_cases hlt_er : i + 1 < ((ccL c).erase e.1).length
          · have hlt_orig : i + 1 + 1 < (ccL c).length := hiff.mpr hlt_er
            have hlt_er' : i + 1 < (l₁ ++ l₂).length := by rwa [← herase]
            have hlt_orig' : i + 1 + 1 < (l₁ ++ e.1 :: l₂).length := by rwa [← hL]
            simp only [hlt_orig, hlt_er, ↓reduceDIte]
            congr 1
            rw [hget_L (i + 1 + 1) hlt_orig hlt_orig',
              hget_E (i + 1) hlt_er hlt_er',
              List.getElem_append_right (by omega : l₁.length ≤ i + 1 + 1),
              List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
            have hsub : i + 1 + 1 - l₁.length = (i + 1 - l₁.length) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ]
          · have hnot : ¬ (i + 1 + 1 < (ccL c).length) := fun h => hlt_er (hiff.mp h)
            simp [hlt_er, hnot]
      · simp only [Function.update_of_ne hcc] at hi ⊢
        have hf_lt : (ccL c')[i] < m := hI.lt_m c' hc' _ (List.getElem_mem hi)
        have hf_col := (hI.mem_iff c' hc' ⟨(ccL c')[i], hf_lt⟩).mp (List.getElem_mem hi)
        have hne_e : (ccL c')[i] ≠ e.1 := fun h => by
          have : χ e = some c' := by convert hf_col using 2; exact Fin.ext h.symm
          rw [hce] at this; exact hcc (Option.some.inj this).symm
        simp only [hne_e, false_and, ↓reduceIte]
        by_cases hpos : 0 < ccPrev.getD e.1 0
        · simp only [hpos, ↓reduceIte, puf_getD_set, hI.next_len]
          have hne_pv : (ccL c')[i] ≠ ccPrev.getD e.1 0 - 1 := fun h => by
            rw [hpv_eq] at hpos h
            by_cases h0 : l₁.length = 0
            · simp only [h0, ↓reduceDIte] at hpos; omega
            · simp only [h0, ↓reduceDIte] at h
              have hval : (ccL c')[i] = l₁[l₁.length - 1]'(by omega) := by omega
              have hp_col := (hI.mem_iff c hc ⟨(ccL c')[i], hf_lt⟩).mp (by
                dsimp only; rw [hL, hval]
                exact List.mem_append_left _ (List.getElem_mem _))
              exact hcc (Option.some.inj (hf_col.symm.trans hp_col))
          simp only [hne_pv, false_and, ↓reduceIte, hI.next_eq c' hc' i hi]
        · simp only [hpos, ↓reduceIte]; exact hI.next_eq c' hc' i hi
    uncol_zero := fun f hf => by
      by_cases hfe : f = e
      · subst f
        rw [puf_getD_set, hpv_len, puf_getD_set, hnx_len]
        simp [e.2]
      · rw [Function.update_of_ne hfe] at hf
        have hne : f.1 ≠ e.1 := fun h => hfe (Fin.ext h)
        rw [puf_getD_set, hpv_len, puf_getD_set, hnx_len]
        simp only [hne, false_and, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · by_cases hpos : 0 < ccNext.getD e.1 0
          · simp only [hpos, ↓reduceIte, puf_getD_set, hI.prev_len]
            have hne_nx : f.1 ≠ ccNext.getD e.1 0 - 1 := fun h => by
              rcases hl2_cases with hl2 | ⟨b0, bs, hl2⟩
              · rw [hnx_nil hl2] at hpos; omega
              · have hb0 : ccNext.getD e.1 0 = b0 + 1 := hnx_cons b0 bs hl2
                have hval : f.1 = b0 := by omega
                have := (hI.mem_iff c hc f).mp (by
                  rw [hL, hl2, hval]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                rw [hf] at this; simp at this
            simp only [hne_nx, false_and, ↓reduceIte, (hI.uncol_zero f hf).1]
          · simp only [hpos, ↓reduceIte]; exact (hI.uncol_zero f hf).1
        · by_cases hpos : 0 < ccPrev.getD e.1 0
          · simp only [hpos, ↓reduceIte, puf_getD_set, hI.next_len]
            have hne_pv : f.1 ≠ ccPrev.getD e.1 0 - 1 := fun h => by
              rw [hpv_eq] at hpos h
              by_cases h0 : l₁.length = 0
              · simp only [h0, ↓reduceDIte] at hpos; omega
              · simp only [h0, ↓reduceDIte] at h
                have hval : f.1 = l₁[l₁.length - 1]'(by omega) := by omega
                have := (hI.mem_iff c hc f).mp (by
                  rw [hL, hval]
                  exact List.mem_append_left _ (List.getElem_mem _))
                rw [hf] at this; simp at this
            simp only [hne_pv, false_and, ↓reduceIte, (hI.uncol_zero f hf).2]
          · simp only [hpos, ↓reduceIte]; exact (hI.uncol_zero f hf).2
  }

/-! ### Freezing `vsets` into fixed per-vertex lists (`vsetsFrozen`) -/

/-- Contiguous `idxSetList` blocks for the vertices in `ts`, fixing the internal list `L u` of
each touched vertex `u`. -/
def vsetsBlocksList (pool : ℕ) (cap : ℕ → ℕ) (L : ℕ → List ℕ) : List ℕ → Assn
  | [] => 1
  | u :: us =>
      idxSetList pool (cap u) (L u) *
      vsetsBlocksList (pool + (2 * cap u + 2)) cap L us

theorem vsetsBlocksList_congr {pool : ℕ} {cap : ℕ → ℕ} {L₁ L₂ : ℕ → List ℕ} {ts : List ℕ}
    (hL : ∀ u ∈ ts, L₁ u = L₂ u) :
    vsetsBlocksList pool cap L₁ ts = vsetsBlocksList pool cap L₂ ts := by
  induction ts generalizing pool with
  | nil => rfl
  | cons u us ih =>
    simp only [vsetsBlocksList, hL u (List.mem_cons_self ..)]
    congr 1
    exact ih fun v hv => hL v (List.mem_cons_of_mem u hv)

theorem vsetsBlocksList_split (pool : ℕ) (cap : ℕ → ℕ) (L : ℕ → List ℕ)
    (ts₁ : List ℕ) (u : ℕ) (ts₂ : List ℕ) :
    vsetsBlocksList pool cap L (ts₁ ++ u :: ts₂) =
      vsetsBlocksList pool cap L ts₁ *
      idxSetList (pool + blockSpan cap ts₁) (cap u) (L u) *
      vsetsBlocksList (pool + blockSpan cap ts₁ + (2 * cap u + 2)) cap L ts₂ := by
  induction ts₁ generalizing pool with
  | nil => simp [vsetsBlocksList, blockSpan]
  | cons v vs ih =>
    simp only [List.cons_append, vsetsBlocksList, blockSpan_cons, ih, mul_assoc, Nat.add_assoc]

theorem noDebt_vsetsBlocksList (pool : ℕ) (cap : ℕ → ℕ) (L : ℕ → List ℕ) (ts : List ℕ) :
    Assn.NoDebt (vsetsBlocksList pool cap L ts) := by
  induction ts generalizing pool with
  | nil => exact Assn.noDebt_one
  | cons u us ih => exact (noDebt_idxSetList _ _ _).mul (ih _)

instance Affine.vsetsBlocksList {pool : ℕ} {cap : ℕ → ℕ} {L : ℕ → List ℕ} {ts : List ℕ} :
    Affine (vsetsBlocksList pool cap L ts) :=
  ⟨noDebt_vsetsBlocksList pool cap L ts⟩

theorem WordFact.vsetsBlocksList {w : ℕ} (pool : ℕ) (cap : ℕ → ℕ) (L : ℕ → List ℕ) (ts : List ℕ) :
    WordFact w (vsetsBlocksList pool cap L ts)
      (ts ≠ [] → pool + blockSpan cap ts ≤ 2 ^ w) := by
  induction ts generalizing pool with
  | nil => exact WordFact.of_true (fun h => absurd rfl h)
  | cons u us ih =>
    refine ((WordFact.idxSetList pool (cap u) (L u)).mul
      (ih (pool + (2 * cap u + 2)))).mono ?_
    rintro ⟨⟨-, -, -, -, hend, -⟩, hus⟩ _
    cases us with
    | nil => simp only [blockSpan_cons, blockSpan_nil, add_zero]; wr_omega
    | cons v vs =>
      have := hus (List.cons_ne_nil v vs)
      simp only [blockSpan_cons] at this ⊢
      wr_omega

theorem vsetsBlocks_freeze (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) {ts : List ℕ}
    (hnd : ts.Nodup) :
    vsetsBlocks pool cap S ts ≤
      ⨆ (L : ℕ → List ℕ),
        ⌜∀ u ∈ ts, (L u).Nodup ∧ (L u).toFinset = shiftDown (S u)⌝ *
        vsetsBlocksList pool cap L ts := by
  induction ts generalizing pool with
  | nil =>
    refine le_trans ?_ (Assn.le_iSup_of (fun _ => []) le_rfl)
    simp [vsetsBlocks, vsetsBlocksList]
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    simp only [vsetsBlocks]
    intro g c hgc
    rcases hgc with ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩
    -- Open `idxSet` into `idxSetList`
    rw [idxSet_eq] at h1
    simp only [Assn.iSup_apply] at h1
    rcases h1 with ⟨l, h1⟩
    rw [Assn.pure_mul_apply] at h1
    obtain ⟨hl_fin, h1_list⟩ := h1
    have hl_nd : l.Nodup := by
      rw [idxSetList_eq] at h1_list
      simp only [Assn.iSup_apply] at h1_list
      rcases h1_list with ⟨_, _, h1_inv⟩
      rcases h1_inv with ⟨_, _, _, _, _, _, _, h1_a, _⟩
      rcases h1_a with ⟨_, _, _, _, _, _, _, h1_b, _⟩
      rcases h1_b with ⟨_, _, _, _, _, _, _, h1_c, _⟩
      rcases h1_c with ⟨_, _, _, _, _, _, _, h1_d, _⟩
      exact h1_d.1.nodup
    -- Open tail via induction hypothesis
    have h2' := ih (pool + (2 * cap u + 2)) hnd.2 g₂ c₂ h2
    simp only [Assn.iSup_apply] at h2'
    rcases h2' with ⟨L_tail, h2_L⟩
    rw [Assn.pure_mul_apply] at h2_L
    obtain ⟨hL_tail, h2_blks⟩ := h2_L
    simp only [Assn.iSup_apply]
    refine ⟨Function.update L_tail u l, ?_⟩
    rw [Assn.pure_mul_apply]
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · rw [Function.update_self]; exact ⟨hl_nd, hl_fin⟩
      · have hne : v ≠ u := fun h => hnd.1 (h ▸ hv)
        rw [Function.update_of_ne hne]; exact hL_tail v hv
    · refine ⟨g₁, g₂, c₁, c₂, hd, rfl, rfl, ?_, ?_⟩
      · simp only [Function.update_self]; exact h1_list
      · have hup : ∀ v ∈ us, Function.update L_tail u l v = L_tail v := fun v hv => by
          have hne : v ≠ u := fun h => hnd.1 (h ▸ hv)
          exact Function.update_of_ne hne l L_tail
        rw [vsetsBlocksList_congr hup]
        exact h2_blks

theorem vsetsBlocksList_unfreeze {pool : ℕ} {cap : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : ℕ → List ℕ}
    {ts : List ℕ} (hL : ∀ u ∈ ts, (L u).toFinset = shiftDown (S u)) :
    vsetsBlocksList pool cap L ts ≤ vsetsBlocks pool cap S ts := by
  induction ts generalizing pool with
  | nil => exact le_rfl
  | cons u us ih =>
    simp only [vsetsBlocksList, vsetsBlocks]
    refine Assn.mul_le_mul_of_le ?_ (ih fun v hv => hL v (List.mem_cons_of_mem u hv))
    rw [idxSet_eq]
    refine le_trans ?_ (Assn.le_iSup_of (L u) le_rfl)
    rw [Assn.pure_of_holds (hL u (List.mem_cons_self ..)), one_mul]

/-- Frozen `VertexSets`: identical in memory to `vsets h cfg st`, except each touched vertex
`u ∈ st.T` has its internal `idxSetList` ordering pinned to `L u`. -/
def vsetsFrozen (h : ℕ) (cfg : VSetCfg) (st : VSetState) (L : ℕ → List ℕ) : Assn :=
  ⨆ (ts : List ℕ) (addr : List ℕ) (touched : List ℕ),
    ⌜VSetInv cfg st ts addr touched ∧
      (∀ u ∈ st.T, (L u).Nodup ∧ (L u).toFinset = shiftDown (st.S u))⌝ *
    (h ↦ ts.length) * (h + 1 ↦ blockSpan st.cap ts) *
    (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) * (h + 4 ↦ cfg.poolBase) *
    Assn.list cfg.addrBase addr * Assn.list cfg.touchedBase touched *
    vsetsBlocksList cfg.poolBase st.cap L ts *
    Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts)

theorem vsets_freeze (h : ℕ) (cfg : VSetCfg) (st : VSetState) :
    vsets h cfg st ≤ ⨆ (L : ℕ → List ℕ), vsetsFrozen h cfg st L := by
  rw [vsets_eq]
  intro g c hgc
  simp only [Assn.iSup_apply] at hgc ⊢
  rcases hgc with ⟨ts, addr, touched, h1⟩
  rcases h1 with ⟨g_rest, g_free, c_rest, c_free, hd1, rfl, rfl, h_rest, h_free⟩
  rcases h_rest with ⟨g_hdr, g_blks, c_hdr, c_blks, hd2, rfl, rfl, h_hdr, h_blks⟩
  -- Extract `VSetInv` from `h_hdr`
  have hI : VSetInv cfg st ts addr touched := by
    rcases h_hdr with ⟨g1, _, c1, _, _, _, _, h1, _⟩
    rcases h1 with ⟨g2, _, c2, _, _, _, _, h2, _⟩
    rcases h2 with ⟨g3, _, c3, _, _, _, _, h3, _⟩
    rcases h3 with ⟨g4, _, c4, _, _, _, _, h4, _⟩
    rcases h4 with ⟨g5, _, c5, _, _, _, _, h5, _⟩
    rcases h5 with ⟨g6, _, c6, _, _, _, _, h6, _⟩
    rcases h6 with ⟨g7, _, c7, _, _, _, _, h7, _⟩
    exact h7.1
  have hbf := vsetsBlocks_freeze cfg.poolBase st.cap st.S hI.nodup g_blks c_blks h_blks
  simp only [Assn.iSup_apply] at hbf
  rcases hbf with ⟨L, hL_blks⟩
  rw [Assn.pure_mul_apply] at hL_blks
  obtain ⟨hL_spec, h_blks'⟩ := hL_blks
  have hL_T : ∀ u ∈ st.T, (L u).Nodup ∧ (L u).toFinset = shiftDown (st.S u) := fun u hu =>
    hL_spec u (hI.mem_ts_iff.mpr hu)
  simp only [vsetsFrozen, Assn.iSup_apply]
  refine ⟨L, ts, addr, touched, ?_⟩
  refine ⟨g_hdr.union g_blks, g_free, c_hdr + c_blks, c_free, hd1, rfl, rfl,
    ⟨g_hdr, g_blks, c_hdr, c_blks, hd2, rfl, rfl, ?_, h_blks'⟩, h_free⟩
  -- Inject `hL_T` into the pure proposition inside `h_hdr`
  rcases h_hdr with ⟨g1, g2, c1, c2, d1, rfl, rfl, h1, ht⟩
  rcases h1 with ⟨g3, g4, c3, c4, d2, rfl, rfl, h2, ha⟩
  rcases h2 with ⟨g5, g6, c5, c6, d3, rfl, rfl, h3, hp4⟩
  rcases h3 with ⟨g7, g8, c7, c8, d4, rfl, rfl, h4, hp3⟩
  rcases h4 with ⟨g9, g10, c9, c10, d5, rfl, rfl, h5, hp2⟩
  rcases h5 with ⟨g11, g12, c11, c12, d6, rfl, rfl, h6, hp1⟩
  rcases h6 with ⟨g13, g14, c13, c14, d7, rfl, rfl, h7, hp0⟩
  exact ⟨_, g2, _, c2, d1, rfl, rfl, ⟨_, g4, _, c4, d2, rfl, rfl, ⟨_, g6, _, c6, d3, rfl, rfl,
    ⟨_, g8, _, c8, d4, rfl, rfl, ⟨_, g10, _, c10, d5, rfl, rfl, ⟨_, g12, _, c12, d6, rfl, rfl,
      ⟨g13, g14, c13, c14, d7, rfl, rfl, ⟨⟨hI, hL_T⟩, h7.2⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, ha⟩, ht⟩

theorem vsets_unfreeze (h : ℕ) (cfg : VSetCfg) (st : VSetState) (L : ℕ → List ℕ) :
    vsetsFrozen h cfg st L ≤ vsets h cfg st := by
  rw [vsets_eq]
  intro g c hgc
  simp only [vsetsFrozen, Assn.iSup_apply] at hgc ⊢
  rcases hgc with ⟨ts, addr, touched, h1⟩
  rcases h1 with ⟨g_rest, g_free, c_rest, c_free, hd1, rfl, rfl, h_rest, h_free⟩
  rcases h_rest with ⟨g_hdr, g_blks, c_hdr, c_blks, hd2, rfl, rfl, h_hdr, h_blks⟩
  rcases h_hdr with ⟨g1, g2, c1, c2, d1, rfl, rfl, h1, ht⟩
  rcases h1 with ⟨g3, g4, c3, c4, d2, rfl, rfl, h2, ha⟩
  rcases h2 with ⟨g5, g6, c5, c6, d3, rfl, rfl, h3, hp4⟩
  rcases h3 with ⟨g7, g8, c7, c8, d4, rfl, rfl, h4, hp3⟩
  rcases h4 with ⟨g9, g10, c9, c10, d5, rfl, rfl, h5, hp2⟩
  rcases h5 with ⟨g11, g12, c11, c12, d6, rfl, rfl, h6, hp1⟩
  rcases h6 with ⟨g13, g14, c13, c14, d7, rfl, rfl, h7, hp0⟩
  obtain ⟨⟨hI, hL_T⟩, h7_mem⟩ := h7
  have h_blks' := vsetsBlocksList_unfreeze (S := st.S)
    (fun u hu => (hL_T u (hI.mem_ts_iff.mp hu)).2) g_blks c_blks h_blks
  refine ⟨ts, addr, touched, _, g_free, _, c_free, hd1, rfl, rfl,
    ⟨_, g_blks, _, c_blks, hd2, rfl, rfl,
      ⟨_, g2, _, c2, d1, rfl, rfl, ⟨_, g4, _, c4, d2, rfl, rfl, ⟨_, g6, _, c6, d3, rfl, rfl,
        ⟨_, g8, _, c8, d4, rfl, rfl, ⟨_, g10, _, c10, d5, rfl, rfl, ⟨_, g12, _, c12, d6, rfl, rfl,
          ⟨g13, g14, c13, c14, d7, rfl, rfl, ⟨hI, h7_mem⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, ha⟩, ht⟩,
      h_blks'⟩, h_free⟩

theorem noDebt_vsetsFrozen (h : ℕ) (cfg : VSetCfg) (st : VSetState) (L : ℕ → List ℕ) :
    Assn.NoDebt (vsetsFrozen h cfg st L) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    (((((((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (noDebt_vsetsBlocksList _ _ _ _)).mul (Assn.noDebt_free _ _)

instance Affine.vsetsFrozen {h : ℕ} {cfg : VSetCfg} {st : VSetState} {L : ℕ → List ℕ} :
    Affine (vsetsFrozen h cfg st L) :=
  ⟨noDebt_vsetsFrozen h cfg st L⟩

theorem WordFact.vsetsFrozen {w : ℕ} (h : ℕ) (cfg : VSetCfg) (st : VSetState) (L : ℕ → List ℕ) :
    WordFact w (vsetsFrozen h cfg st L)
      ((∀ u ∈ st.T, (L u).Nodup ∧ (L u).toFinset = shiftDown (st.S u)) ∧
        0 < cfg.poolBase ∧ h + 5 ≤ 2 ^ w ∧ 4 < 2 ^ w) := by
  refine WordFact.iSup fun ts => WordFact.iSup fun addr => WordFact.iSup fun touched => ?_
  refine ((((((((((WordFact.pure _).mul (WordFact.pointsTo h ts.length)).mul
    (WordFact.pointsTo (h + 1) (blockSpan st.cap ts))).mul
    (WordFact.pointsTo (h + 2) cfg.addrBase)).mul
    (WordFact.pointsTo (h + 3) cfg.touchedBase)).mul
    (WordFact.pointsTo (h + 4) cfg.poolBase)).mul
    (WordFact.list cfg.addrBase addr)).mul
    (WordFact.list cfg.touchedBase touched)).mul
    (WordFact.vsetsBlocksList cfg.poolBase st.cap L ts)).mul
    (WordFact.list (cfg.poolBase + blockSpan st.cap ts)
      (List.replicate (cfg.poolCap - blockSpan st.cap ts) 0))).mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, hL⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, hh4, -⟩, -, -⟩, -, -⟩, -⟩, -, -⟩
  exact ⟨hL, hI.poolBase_pos, by wr_omega, by wr_omega⟩

instance AtomWords.vsetsFrozen {w h : ℕ} {cfg : VSetCfg} {st : VSetState} {L : ℕ → List ℕ} :
    AtomWords w (vsetsFrozen h cfg st L)
      ((∀ u ∈ st.T, (L u).Nodup ∧ (L u).toFinset = shiftDown (st.S u)) ∧
        0 < cfg.poolBase ∧ h + 5 ≤ 2 ^ w ∧ 4 < 2 ^ w) :=
  ⟨WordFact.vsetsFrozen h cfg st L⟩

/-! ### Base coloring configuration, `VSetState`, and separation-logic assertions -/

/-- Memory layout parameters of `BipBase`. -/
structure BipBaseCfg where
  n : ℕ
  m : ℕ
  Δ : ℕ
  uBase : ℕ
  vBase : ℕ
  phiBase : ℕ
  incBase : ℕ
  ccBase : ℕ
  ccHeadBase : ℕ
  ccPrevBase : ℕ
  ccNextBase : ℕ
  vsH : ℕ
  vsAddrBase : ℕ
  vsTouchedBase : ℕ
  vsPoolBase : ℕ

/-- The `VSetCfg` owned by `BipBase` for `baseMiss` (`maxT = 2 * m`, `poolCap = 8 * m`). -/
def BipBaseCfg.vsCfg (cfg : BipBaseCfg) : VSetCfg where
  n := cfg.n
  maxT := 2 * cfg.m
  poolCap := 8 * cfg.m
  addrBase := cfg.vsAddrBase
  touchedBase := cfg.vsTouchedBase
  poolBase := cfg.vsPoolBase

/-- Exact scratch-memory size (in words) owned by `BipBase` (excluding read-only `uArr, vArr` of
`2 * m` words): header (`12`) + `basePhi` (`m`) + `baseInc` (`n * Δ`) + `colorCount`
(`3 * Δ + m + 4`) + `ccHead` (`Δ + 1`) + `ccPrev` (`m`) + `ccNext` (`m`) + `vsH` (`5`) +
`vsAddr` (`n`) + `vsTouched` (`2 * m`) + `vsPool` (`8 * m`). -/
def bipBaseSpace (n m Δ : ℕ) : ℕ :=
  n * Δ + n + 4 * Δ + 14 * m + 22

/-- The `VSetState` stored in `baseMiss` for coloring `χ`: every non-isolated vertex `u`
(`G.deg u > 0`) is touched with `cap u = G.deg u` and `S u = G.miss Δ χ u ∩ [1 .. G.deg u]`. -/
def bipBaseVSetState {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ : ℕ)
    (χ : Fin m → Option ℕ) : VSetState where
  T := (Finset.univ.filter fun u : Fin n => 0 < G.deg u).image Fin.val
  cap u := if hu : u < n then G.deg ⟨u, hu⟩ else 0
  S u := if hu : u < n then G.miss Δ χ ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩) else ∅

/-- Color-count function fed into `colorCount` (`M = Δ`): `c ↦ G.colorCount χ (c + 1)`. -/
def bipBaseCCFun {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (χ : Fin m → Option ℕ) (c : ℕ) : ℕ :=
  G.colorCount χ (c + 1)

theorem sum_deg_eq_two_mul_edges {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (huniv : G.edges = Finset.univ) :
    ∑ u : Fin n, G.deg u = 2 * m := by
  classical
  have h1 : ∀ u : Fin n, G.deg u = ∑ e : Fin m, if u ∈ G.ends e then 1 else 0 := by
    intro u
    unfold EdgeGraph.deg EdgeGraph.incident
    rw [huniv, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : Fin m, (∑ u : Fin n, if u ∈ G.ends e then 1 else 0) = 2 := by
    intro e
    have hnd := G.loopless e (by rw [huniv]; exact Finset.mem_univ _)
    revert hnd
    refine Sym2.ind (fun a b hnd => ?_) (G.ends e)
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hfilt : (Finset.univ.filter fun u : Fin n => u ∈ s(a, b)) = {a, b} := by
      ext u; simp [Sym2.mem_iff]
    rw [← Finset.card_filter, hfilt, Finset.card_pair hab]
  simp [h2, mul_comm]

theorem bipBaseVSetState_card_le {n m Δ : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (huniv : G.edges = Finset.univ) (χ : Fin m → Option ℕ) :
    (bipBaseVSetState G Δ χ).T.card ≤ 2 * m := by
  unfold bipBaseVSetState
  calc ((Finset.univ.filter fun u : Fin n => 0 < G.deg u).image Fin.val).card
      ≤ (Finset.univ.filter fun u : Fin n => 0 < G.deg u).card := Finset.card_image_le
    _ = ∑ _u ∈ Finset.univ.filter fun u : Fin n => 0 < G.deg u, 1 := by simp
    _ ≤ ∑ u ∈ Finset.univ.filter fun u : Fin n => 0 < G.deg u, G.deg u :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u : Fin n, G.deg u := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 2 * m := sum_deg_eq_two_mul_edges G huniv

theorem bipBaseVSetState_poolUsed_le {n m Δ : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (huniv : G.edges = Finset.univ) (χ : Fin m → Option ℕ) :
    (bipBaseVSetState G Δ χ).poolUsed ≤ 8 * m := by
  unfold VSetState.poolUsed bipBaseVSetState
  dsimp only
  rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
  have h1 : ∀ u ∈ Finset.univ.filter fun u : Fin n => 0 < G.deg u,
      2 * (if hu : u.1 < n then G.deg ⟨u.1, hu⟩ else 0) + 2 ≤ 4 * G.deg u := by
    intro u hu
    have hpos : 0 < G.deg u := (Finset.mem_filter.mp hu).2
    simp only [u.2, ↓reduceDIte, Fin.eta]
    omega
  calc ∑ u ∈ Finset.univ.filter fun u : Fin n => 0 < G.deg u,
        (2 * (if hu : u.1 < n then G.deg ⟨u.1, hu⟩ else 0) + 2)
      ≤ ∑ u ∈ Finset.univ.filter fun u : Fin n => 0 < G.deg u, (4 * G.deg u) :=
          Finset.sum_le_sum h1
    _ ≤ ∑ u : Fin n, (4 * G.deg u) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 4 * ∑ u : Fin n, G.deg u := (Finset.mul_sum ..).symm
    _ = 8 * m := by rw [sum_deg_eq_two_mul_edges G huniv]; omega

/-- 12-word header for `BipBase` at address `h`. -/
def bipBaseHeader (h : ℕ) (cfg : BipBaseCfg) : Assn :=
  (h ↦ cfg.n) * (h + 1 ↦ cfg.m) * (h + 2 ↦ cfg.Δ) *
  (h + 3 ↦ cfg.uBase) * (h + 4 ↦ cfg.vBase) * (h + 5 ↦ cfg.phiBase) *
  (h + 6 ↦ cfg.incBase) * (h + 7 ↦ cfg.ccBase) * (h + 8 ↦ cfg.ccHeadBase) *
  (h + 9 ↦ cfg.ccPrevBase) * (h + 10 ↦ cfg.ccNextBase) * (h + 11 ↦ cfg.vsH)

theorem free_split_bipBaseHeader (h : ℕ) :
    Assn.free h 12 =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) * (h + 5 ↦ 0) *
      (h + 6 ↦ 0) * (h + 7 ↦ 0) * (h + 8 ↦ 0) * (h + 9 ↦ 0) * (h + 10 ↦ 0) * (h + 11 ↦ 0) := by
  rw [Assn.free]
  simp only [show (12 : ℕ) = 1+1+1+1+1+1+1+1+1+1+1+1 by rfl, List.replicate_succ,
    List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

/-- Pure invariant tying the concrete `BipBase` arrays to `(G, χ)`. -/
structure BipBaseInv (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ)
    (uArr vArr basePhi baseInc ccHead ccPrev ccNext : List ℕ) (ccL : ℕ → List ℕ) : Prop where
  delta_pos : 1 ≤ cfg.Δ
  maxDeg_le : G.maxDeg ≤ cfg.Δ
  graphRep : BipGraphRep G uArr vArr
  isPartial : G.IsPartialColoring cfg.Δ χ
  phi_len : basePhi.length = cfg.m
  phi_eq : ∀ e : Fin cfg.m, basePhi.getD e.1 0 = optColorWord (χ e)
  inc_len : baseInc.length = cfg.n * cfg.Δ
  inc_spec : ∀ (u : Fin cfg.n) (c : ℕ), c ∈ Finset.Icc 1 cfg.Δ →
    EdgeOfColorSpec G χ u c (baseInc.getD (u.1 * cfg.Δ + (c - 1)) 0)
  dll : ColorClassDLLInv cfg.m cfg.Δ χ ccHead ccPrev ccNext ccL

/-- The `BipBase` separation-logic assertion at header `h`, owning the header, read-only endpoint
arrays `uArr, vArr`, `basePhi`, `baseInc`, `colorCount`, color-class DLL, and `baseMiss` (`vsets`). -/
def bipBase (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) : Assn :=
  ⨆ (uArr : List ℕ) (vArr : List ℕ) (basePhi : List ℕ) (baseInc : List ℕ)
    (ccHead : List ℕ) (ccPrev : List ℕ) (ccNext : List ℕ) (ccL : ℕ → List ℕ),
    ⌜BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL⌝ *
    bipBaseHeader h cfg *
    Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
    Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
    colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
    Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
    Assn.list cfg.ccNextBase ccNext *
    vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ)

/-- Frozen `BipBase` assertion: identical to `bipBase`, except `baseMiss` is frozen into
`vsetsFrozen` with fixed 0-based per-vertex lists `missL0` (so `missL u = (missL0 u).map (· + 1)`
is a duplicate-free list of `G.miss cfg.Δ χ u ∩ Finset.Icc 1 (G.deg u)` for every `u` with
`G.deg u > 0`). -/
def bipBaseFrozen (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ) : Assn :=
  ⨆ (uArr : List ℕ) (vArr : List ℕ) (basePhi : List ℕ) (baseInc : List ℕ)
    (ccHead : List ℕ) (ccPrev : List ℕ) (ccNext : List ℕ) (ccL : ℕ → List ℕ),
    ⌜BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL⌝ *
    bipBaseHeader h cfg *
    Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
    Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
    colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
    Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
    Assn.list cfg.ccNextBase ccNext *
    vsetsFrozen cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0

theorem bipBase_freeze (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) :
    bipBase h cfg G χ ≤ ⨆ (missL0 : ℕ → List ℕ), bipBaseFrozen h cfg G χ missL0 := by
  intro g c hgc
  simp only [bipBase, bipBaseFrozen, Assn.iSup_apply] at hgc ⊢
  rcases hgc with ⟨uArr, vArr, basePhi, baseInc, ccHead, ccPrev, ccNext, ccL, h1⟩
  rcases h1 with ⟨g_rest, g_vs, c_rest, c_vs, hd, rfl, rfl, h_rest, h_vs⟩
  have hvf := vsets_freeze cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) g_vs c_vs h_vs
  simp only [Assn.iSup_apply] at hvf
  rcases hvf with ⟨missL0, h_vs'⟩
  exact ⟨missL0, uArr, vArr, basePhi, baseInc, ccHead, ccPrev, ccNext, ccL,
    g_rest, g_vs, c_rest, c_vs, hd, rfl, rfl, h_rest, h_vs'⟩

theorem bipBase_unfreeze (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ) :
    bipBaseFrozen h cfg G χ missL0 ≤ bipBase h cfg G χ := by
  intro g c hgc
  simp only [bipBase, bipBaseFrozen, Assn.iSup_apply] at hgc ⊢
  rcases hgc with ⟨uArr, vArr, basePhi, baseInc, ccHead, ccPrev, ccNext, ccL, h1⟩
  rcases h1 with ⟨g_rest, g_vs, c_rest, c_vs, hd, rfl, rfl, h_rest, h_vs⟩
  exact ⟨uArr, vArr, basePhi, baseInc, ccHead, ccPrev, ccNext, ccL,
    g_rest, g_vs, c_rest, c_vs, hd, rfl, rfl, h_rest,
    vsets_unfreeze cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0 g_vs c_vs h_vs⟩

theorem noDebt_bipBaseHeader (h : ℕ) (cfg : BipBaseCfg) : Assn.NoDebt (bipBaseHeader h cfg) := by
  unfold bipBaseHeader
  exact (((((((((((Assn.noDebt_pointsTo _ _).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)

theorem noDebt_bipBase (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) : Assn.NoDebt (bipBase h cfg G χ) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    ((((((((((Assn.noDebt_pure _).mul (noDebt_bipBaseHeader _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (noDebt_colorCount _ _ _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (noDebt_vsets _ _ _)

instance Affine.bipBase {h : ℕ} {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} : Affine (bipBase h cfg G χ) :=
  ⟨noDebt_bipBase h cfg G χ⟩

theorem noDebt_bipBaseFrozen (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ) :
    Assn.NoDebt (bipBaseFrozen h cfg G χ missL0) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    ((((((((((Assn.noDebt_pure _).mul (noDebt_bipBaseHeader _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (noDebt_colorCount _ _ _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (noDebt_vsetsFrozen _ _ _ _)

instance Affine.bipBaseFrozen {h : ℕ} {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} {missL0 : ℕ → List ℕ} :
    Affine (bipBaseFrozen h cfg G χ missL0) :=
  ⟨noDebt_bipBaseFrozen h cfg G χ missL0⟩

theorem WordFact.bipBaseHeader {w : ℕ} (h : ℕ) (cfg : BipBaseCfg) :
    WordFact w (Vizing.Sec3.bipBaseHeader h cfg)
      (h + 12 ≤ 2 ^ w ∧ 11 < 2 ^ w ∧ cfg.n < 2 ^ w ∧ cfg.m < 2 ^ w ∧ cfg.Δ < 2 ^ w) := by
  unfold Vizing.Sec3.bipBaseHeader
  refine ((((((((((((WordFact.pointsTo h cfg.n).mul (WordFact.pointsTo (h + 1) cfg.m)).mul
    (WordFact.pointsTo (h + 2) cfg.Δ)).mul (WordFact.pointsTo (h + 3) cfg.uBase)).mul
    (WordFact.pointsTo (h + 4) cfg.vBase)).mul (WordFact.pointsTo (h + 5) cfg.phiBase)).mul
    (WordFact.pointsTo (h + 6) cfg.incBase)).mul (WordFact.pointsTo (h + 7) cfg.ccBase)).mul
    (WordFact.pointsTo (h + 8) cfg.ccHeadBase)).mul (WordFact.pointsTo (h + 9) cfg.ccPrevBase)).mul
    (WordFact.pointsTo (h + 10) cfg.ccNextBase)).mul (WordFact.pointsTo (h + 11) cfg.vsH)).mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hn⟩, -, hm⟩, -, hΔ⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, hh11, -⟩
  exact ⟨by wr_omega, by wr_omega, hn, hm, hΔ⟩

theorem WordFact.bipBase {w : ℕ} (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) :
    WordFact w (bipBase h cfg G χ)
      (1 ≤ cfg.Δ ∧ G.maxDeg ≤ cfg.Δ ∧ G.edges = Finset.univ ∧ G.IsPartialColoring cfg.Δ χ ∧
        h + 12 ≤ 2 ^ w ∧ 11 < 2 ^ w ∧ cfg.n < 2 ^ w ∧ cfg.m < 2 ^ w ∧ cfg.Δ < 2 ^ w) := by
  refine WordFact.iSup fun _ => WordFact.iSup fun _ => WordFact.iSup fun _ =>
    WordFact.iSup fun _ => WordFact.iSup fun _ => WordFact.iSup fun _ =>
    WordFact.iSup fun _ => WordFact.iSup fun _ => ?_
  refine ((((((((((WordFact.pure _).mul (WordFact.bipBaseHeader h cfg)).mul
    (WordFact.list _ _)).mul (WordFact.list _ _)).mul
    (WordFact.list _ _)).mul (WordFact.list _ _)).mul
    (WordFact.colorCount _ _ _ _)).mul (WordFact.list _ _)).mul
    (WordFact.list _ _)).mul (WordFact.list _ _)).mul (WordFact.vsets _ _ _) |>.mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, hh12, h11, hn, hm, hΔ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
  exact ⟨hI.delta_pos, hI.maxDeg_le, hI.graphRep.edges_univ, hI.isPartial, hh12, h11, hn, hm, hΔ⟩

instance AtomWords.bipBase {w h : ℕ} {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} :
    AtomWords w (bipBase h cfg G χ)
      (1 ≤ cfg.Δ ∧ G.maxDeg ≤ cfg.Δ ∧ G.edges = Finset.univ ∧ G.IsPartialColoring cfg.Δ χ ∧
        h + 12 ≤ 2 ^ w ∧ 11 < 2 ^ w ∧ cfg.n < 2 ^ w ∧ cfg.m < 2 ^ w ∧ cfg.Δ < 2 ^ w) :=
  ⟨WordFact.bipBase h cfg G χ⟩

theorem WordFact.bipBaseFrozen {w : ℕ} (h : ℕ) (cfg : BipBaseCfg)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ) :
    WordFact w (bipBaseFrozen h cfg G χ missL0)
      (1 ≤ cfg.Δ ∧ G.maxDeg ≤ cfg.Δ ∧ G.edges = Finset.univ ∧ G.IsPartialColoring cfg.Δ χ ∧
        (∀ u : Fin cfg.n, 0 < G.deg u →
          (missL0 u.1).Nodup ∧
          (missL0 u.1).toFinset = shiftDown (G.miss cfg.Δ χ u ∩ Finset.Icc 1 (G.deg u))) ∧
        h + 12 ≤ 2 ^ w ∧ 11 < 2 ^ w ∧ cfg.n < 2 ^ w ∧ cfg.m < 2 ^ w ∧ cfg.Δ < 2 ^ w) := by
  refine WordFact.iSup fun _ => WordFact.iSup fun _ => WordFact.iSup fun _ =>
    WordFact.iSup fun _ => WordFact.iSup fun _ => WordFact.iSup fun _ =>
    WordFact.iSup fun _ => WordFact.iSup fun _ => ?_
  refine ((((((((((WordFact.pure _).mul (WordFact.bipBaseHeader h cfg)).mul
    (WordFact.list _ _)).mul (WordFact.list _ _)).mul
    (WordFact.list _ _)).mul (WordFact.list _ _)).mul
    (WordFact.colorCount _ _ _ _)).mul (WordFact.list _ _)).mul
    (WordFact.list _ _)).mul (WordFact.list _ _)).mul (WordFact.vsetsFrozen _ _ _ _) |>.mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, hh12, h11, hn, hm, hΔ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hL, -⟩
  refine ⟨hI.delta_pos, hI.maxDeg_le, hI.graphRep.edges_univ, hI.isPartial, fun u hu => ?_,
    hh12, h11, hn, hm, hΔ⟩
  have huT : u.1 ∈ (bipBaseVSetState G cfg.Δ χ).T :=
    Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hLu := hL u.1 huT
  simpa only [bipBaseVSetState, u.2, ↓reduceDIte, Fin.eta] using hLu

instance AtomWords.bipBaseFrozen {w h : ℕ} {cfg : BipBaseCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ : Fin cfg.m → Option ℕ} {missL0 : ℕ → List ℕ} :
    AtomWords w (bipBaseFrozen h cfg G χ missL0)
      (1 ≤ cfg.Δ ∧ G.maxDeg ≤ cfg.Δ ∧ G.edges = Finset.univ ∧ G.IsPartialColoring cfg.Δ χ ∧
        (∀ u : Fin cfg.n, 0 < G.deg u →
          (missL0 u.1).Nodup ∧
          (missL0 u.1).toFinset = shiftDown (G.miss cfg.Δ χ u ∩ Finset.Icc 1 (G.deg u))) ∧
        h + 12 ≤ 2 ^ w ∧ 11 < 2 ^ w ∧ cfg.n < 2 ^ w ∧ cfg.m < 2 ^ w ∧ cfg.Δ < 2 ^ w) :=
  ⟨WordFact.bipBaseFrozen h cfg G χ missL0⟩

/-- Splitting `Assn.free` of size `bipBaseSpace cfg.n cfg.m cfg.Δ` into the 11 contiguous regions
owned by `BipBase` when laid out sequentially starting at `h`. -/
def BipBaseCfg.sequential (h n m Δ uBase vBase : ℕ) : BipBaseCfg where
  n := n
  m := m
  Δ := Δ
  uBase := uBase
  vBase := vBase
  phiBase := h + 12
  incBase := h + 12 + m
  ccBase := h + 12 + m + n * Δ
  ccHeadBase := h + 12 + m + n * Δ + (3 * Δ + m + 4)
  ccPrevBase := h + 12 + m + n * Δ + (3 * Δ + m + 4) + (Δ + 1)
  ccNextBase := h + 12 + m + n * Δ + (3 * Δ + m + 4) + (Δ + 1) + m
  vsH := h + 12 + m + n * Δ + (3 * Δ + m + 4) + (Δ + 1) + 2 * m
  vsAddrBase := h + 12 + m + n * Δ + (3 * Δ + m + 4) + (Δ + 1) + 2 * m + 5
  vsTouchedBase := h + 12 + m + n * Δ + (3 * Δ + m + 4) + (Δ + 1) + 2 * m + 5 + n
  vsPoolBase := h + 12 + m + n * Δ + (3 * Δ + m + 4) + (Δ + 1) + 2 * m + 5 + n + 2 * m

theorem free_split_bipBase (h n m Δ uBase vBase : ℕ) :
    let cfg := BipBaseCfg.sequential h n m Δ uBase vBase
    Assn.free h (bipBaseSpace n m Δ) =
      Assn.free h 12 * Assn.free cfg.phiBase m * Assn.free cfg.incBase (n * Δ) *
      Assn.free cfg.ccBase (3 * Δ + m + 4) * Assn.free cfg.ccHeadBase (Δ + 1) *
      Assn.free cfg.ccPrevBase m * Assn.free cfg.ccNextBase m *
      Assn.free cfg.vsH 5 * Assn.free cfg.vsAddrBase n *
      Assn.free cfg.vsTouchedBase (2 * m) * Assn.free cfg.vsPoolBase (8 * m) := by
  dsimp only [BipBaseCfg.sequential, bipBaseSpace]
  have heq : n * Δ + n + 4 * Δ + 14 * m + 22 =
      ((((((((((12 + m) + n * Δ) + (3 * Δ + m + 4)) + (Δ + 1)) + m) + m) + 5) + n) + 2 * m) + 8 * m) := by
    omega
  rw [heq]
  simp only [Assn.free_add', ← Nat.add_assoc]
  have h1 : h + 12 + m + n * Δ + 3 * Δ + m + 4 + Δ + 1 + m + m =
      h + 12 + m + n * Δ + 3 * Δ + m + 4 + Δ + 1 + 2 * m := by omega
  simp only [h1, mul_assoc]

end Sec3

end Vizing
