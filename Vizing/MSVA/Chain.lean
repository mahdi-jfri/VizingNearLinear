module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Vizing.Coloring.Basic

/-!
# Chains, shifting, happy chains, and augmentation

This file formalizes the general chain machinery from Section 2.1 (`prelim.tex`) of
A. Dhawan, *Edge-Coloring Algorithms for Bounded Degree Multigraphs* (arXiv:2307.06579v3) and
Section 3.1 of A. Bernshteyn and A. Dhawan, *Fast algorithms for Vizing's theorem on bounded
degree graphs* (arXiv:2303.05408v5), built on top of `EdgeGraph` and `IsPartialColoring` from
`Vizing.Coloring`:

* Chains `IsChain` of distinct edges where consecutive edges share exactly one endpoint
  (`ShareOneEnd`).
* Start and end edges (`chainStart`, `chainEnd`), edge set (`chainEdges`), vertex set
  (`chainVerts`), initial segments (`chainTake`), reversal (`List.reverse`), and chain sum
  (`chainSum`).
* The `shift` operation (`Shift(φ, C)`), `φ`-shiftable chains (`IsShiftable`), `φ`-happy edges
  (`IsHappyEdge`), `φ`-happy chains (`IsHappyChain`), and augmentation (`aug`).
* Algebra of shifting: inversion under reversal (`shift_reverse_shift`), composition under chain
  sum (`shift_chainSum`), and the coloring / uncolored-edge effect of augmenting a happy chain
  (`IsHappyChain.aug_isPartialColoring`, `IsHappyChain.aug_extendsToEdge`,
  `IsHappyChain.uncolored_aug`).
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Chains and basic operations -/

/-- Two edges share exactly one endpoint in `G` (`|V(e₁) ∩ V(e₂)| = 1`). -/
def ShareOneEnd (G : EdgeGraph V E) (e₁ e₂ : E) : Prop :=
  ∃! v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂

theorem shareOneEnd_symm {G : EdgeGraph V E} {e₁ e₂ : E} (h : ShareOneEnd G e₁ e₂) :
    ShareOneEnd G e₂ e₁ := by
  obtain ⟨v, ⟨h1, h2⟩, huniq⟩ := h
  exact ⟨v, ⟨h2, h1⟩, fun w ⟨hw2, hw1⟩ => huniq w ⟨hw1, hw2⟩⟩

theorem shareOneEnd_iff_exists_and_ends_ne [DecidableEq V] {G : EdgeGraph V E} {e₁ e₂ : E}
    (he₁ : e₁ ∈ G.edges) :
    ShareOneEnd G e₁ e₂ ↔ (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) ∧ G.ends e₁ ≠ G.ends e₂ := by
  constructor
  · rintro ⟨v, ⟨hv1, hv2⟩, huniq⟩
    refine ⟨⟨v, hv1, hv2⟩, ?_⟩
    intro heq
    let w := G.otherEnd hv1
    have hw1 : w ∈ G.ends e₁ := G.otherEnd_mem hv1
    have hw2 : w ∈ G.ends e₂ := heq ▸ hw1
    exact G.otherEnd_ne he₁ hv1 (huniq w ⟨hw1, hw2⟩)
  · rintro ⟨⟨v, hv1, hv2⟩, hne⟩
    refine ⟨v, ⟨hv1, hv2⟩, fun w ⟨hw1, hw2⟩ => ?_⟩
    by_contra hwv
    have he1 : G.ends e₁ = s(v, w) := by
      have hs := (G.otherEnd_spec hv1).symm
      have hw' : w ∈ s(v, G.otherEnd hv1) := hs ▸ hw1
      rw [Sym2.mem_iff] at hw'
      rcases hw' with rfl | hwo
      · exact absurd rfl hwv
      · rwa [hwo]
    have he2 : G.ends e₂ = s(v, w) := by
      have hs := (G.otherEnd_spec hv2).symm
      have hw' : w ∈ s(v, G.otherEnd hv2) := hs ▸ hw2
      rw [Sym2.mem_iff] at hw'
      rcases hw' with rfl | hwo
      · exact absurd rfl hwv
      · rwa [hwo]
    exact hne (he1.trans he2.symm)

/-- A **chain** in `G` (Section 2.1 of [Dhawan24]): a nonempty sequence of distinct edges of `G`
such that consecutive edges share exactly one endpoint (`|V(eᵢ) ∩ V(eᵢ₊₁)| = 1`). -/
structure IsChain (G : EdgeGraph V E) (C : List E) : Prop where
  nonempty : C ≠ []
  nodup : C.Nodup
  edges_mem : ∀ e ∈ C, e ∈ G.edges
  adj : ∀ (i : ℕ) (hi : i + 1 < C.length),
    ShareOneEnd G C[i] C[i + 1]

/-- First edge `Start(C)` of a nonempty chain `C`. -/
def chainStart (C : List E) (h : C ≠ []) : E := C.head h

/-- Last edge `End(C)` of a nonempty chain `C`. -/
def chainEnd (C : List E) (h : C ≠ []) : E := C.getLast h

/-- Edge set `E(C)` of a chain `C`. -/
def chainEdges [DecidableEq E] (C : List E) : Finset E := C.toFinset

/-- Endpoint set of a single `Sym2 V` as a `Finset V`. -/
def sym2Verts [DecidableEq V] (s : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v => {u, v}, fun _ _ => Finset.pair_comm _ _⟩ s

@[simp]
theorem mem_sym2Verts [DecidableEq V] {u : V} {s : Sym2 V} :
    u ∈ sym2Verts s ↔ u ∈ s := by
  induction s using Sym2.ind with
  | _ a b => simp [sym2Verts, Sym2.mem_iff]

/-- Vertex set `V(C)` of a chain `C`: all vertices incident to at least one edge of `C`. -/
def chainVerts [DecidableEq V] (G : EdgeGraph V E) (C : List E) : Finset V :=
  C.foldr (fun e acc => sym2Verts (G.ends e) ∪ acc) ∅

@[simp]
theorem mem_chainVerts [DecidableEq V] {G : EdgeGraph V E} {C : List E} {v : V} :
    v ∈ chainVerts G C ↔ ∃ e ∈ C, v ∈ G.ends e := by
  induction C with
  | nil => simp [chainVerts]
  | cons a t ih =>
    simp only [chainVerts, List.foldr_cons, Finset.mem_union, mem_sym2Verts, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

@[simp]
theorem mem_chainEdges [DecidableEq E] {C : List E} {e : E} :
    e ∈ chainEdges C ↔ e ∈ C :=
  List.mem_toFinset

/-- Initial segment `C | j` of a chain `C` (first `j` edges). -/
def chainTake (C : List E) (j : ℕ) : List E := C.take j

/-- Chain sum `C₁ + C₂`: concatenates `C₁` with `C₂.tail` (used when `End(C₁) = Start(C₂)`). -/
def chainSum (C₁ C₂ : List E) : List E := C₁ ++ C₂.tail

@[simp]
theorem chainStart_eq_getElem_zero {C : List E} (h : C ≠ []) :
    chainStart C h = C[0]'(List.length_pos_iff.mpr h) :=
  List.head_eq_getElem_zero h

@[simp]
theorem chainEnd_eq_getElem_last {C : List E} (h : C ≠ []) :
    chainEnd C h = C[C.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos) :=
  List.getLast_eq_getElem h

theorem chainStart_mem {C : List E} (h : C ≠ []) : chainStart C h ∈ C :=
  List.head_mem h

theorem chainEnd_mem {C : List E} (h : C ≠ []) : chainEnd C h ∈ C :=
  List.getLast_mem h

theorem chainSum_ne_nil {C₁ C₂ : List E} (h₁ : C₁ ≠ []) : chainSum C₁ C₂ ≠ [] := by
  simp [chainSum, h₁]

@[simp]
theorem chainSum_singleton_right {C₁ : List E} {e : E} : chainSum C₁ [e] = C₁ := by
  simp [chainSum]

theorem chainSum_singleton_left {C₂ : List E} (h₂ : C₂ ≠ []) :
    chainSum [C₂.head h₂] C₂ = C₂ := by
  cases C₂ with
  | nil => exact absurd rfl h₂
  | cons a t => simp [chainSum]

theorem chainStart_chainSum {C₁ C₂ : List E} (h₁ : C₁ ≠ []) :
    chainStart (chainSum C₁ C₂) (chainSum_ne_nil h₁) = chainStart C₁ h₁ := by
  cases C₁ with
  | nil => exact absurd rfl h₁
  | cons a t => rfl

theorem chainEnd_chainSum {C₁ C₂ : List E} (h₁ : C₁ ≠ []) (h₂ : C₂ ≠ [])
    (hlink : chainEnd C₁ h₁ = chainStart C₂ h₂) :
    chainEnd (chainSum C₁ C₂) (chainSum_ne_nil h₁) = chainEnd C₂ h₂ := by
  cases C₂ with
  | nil => exact absurd rfl h₂
  | cons a t =>
    cases t with
    | nil =>
      simpa [chainSum, chainEnd, chainStart] using hlink
    | cons b t' =>
      simp [chainSum, chainEnd]

theorem chainSum_assoc {C₁ C₂ C₃ : List E} (h₂ : C₂ ≠ []) :
    chainSum (chainSum C₁ C₂) C₃ = chainSum C₁ (chainSum C₂ C₃) := by
  cases C₂ with
  | nil => exact absurd rfl h₂
  | cons a t => simp [chainSum, List.append_assoc]

theorem chainVerts_chainSum [DecidableEq V] {G : EdgeGraph V E} {C₁ C₂ : List E}
    (h₁ : C₁ ≠ []) (h₂ : C₂ ≠ []) (hlink : chainEnd C₁ h₁ = chainStart C₂ h₂) :
    chainVerts G (chainSum C₁ C₂) = chainVerts G C₁ ∪ chainVerts G C₂ := by
  ext v
  simp only [mem_chainVerts, Finset.mem_union, chainSum, List.mem_append]
  constructor
  · rintro ⟨e, he | he, hve⟩
    · exact Or.inl ⟨e, he, hve⟩
    · exact Or.inr ⟨e, List.mem_of_mem_tail he, hve⟩
  · rintro (⟨e, he, hve⟩ | ⟨e, he, hve⟩)
    · exact ⟨e, Or.inl he, hve⟩
    · cases C₂ with
      | nil => exact absurd rfl h₂
      | cons a t =>
        simp only [List.mem_cons] at he
        rcases he with heq | het
        · have hce : e = chainEnd C₁ h₁ := heq.trans (by simpa [chainStart] using hlink.symm)
          exact ⟨e, Or.inl (hce ▸ chainEnd_mem h₁), hve⟩
        · exact ⟨e, Or.inr het, hve⟩

theorem IsChain.singleton {G : EdgeGraph V E} {e : E} (he : e ∈ G.edges) :
    IsChain G [e] where
  nonempty := by simp
  nodup := List.nodup_singleton e
  edges_mem e' he' := by simp at he'; exact he' ▸ he
  adj i hi := by simp at hi

theorem IsChain.take {G : EdgeGraph V E} {C : List E} (hC : IsChain G C) {j : ℕ}
    (hj : 1 ≤ j) : IsChain G (C.take j) where
  nonempty := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at this
    have hpos : 0 < C.length := List.length_pos_iff.mpr hC.nonempty
    omega
  nodup := hC.nodup.sublist (List.take_sublist j C)
  edges_mem e he := hC.edges_mem e (List.mem_of_mem_take he)
  adj i hi := by
    simp only [List.length_take] at hi
    have hiC : i + 1 < C.length := by omega
    simp only [List.getElem_take]
    exact hC.adj i hiC

theorem IsChain.reverse {G : EdgeGraph V E} {C : List E} (hC : IsChain G C) :
    IsChain G C.reverse where
  nonempty := by simp [hC.nonempty]
  nodup := List.nodup_reverse.mpr hC.nodup
  edges_mem e he := hC.edges_mem e (List.mem_reverse.mp he)
  adj i hi := by
    have hlen : C.reverse.length = C.length := List.length_reverse
    rw [hlen] at hi
    rw [List.getElem_reverse (by rw [hlen]; omega), List.getElem_reverse (by rw [hlen]; omega)]
    have hidx : C.length - 1 - i = (C.length - 1 - (i + 1)) + 1 := by omega
    simp only [hidx]
    exact shareOneEnd_symm (hC.adj (C.length - 1 - (i + 1)) (by omega))

theorem IsChain.sum {G : EdgeGraph V E} {C₁ C₂ : List E}
    (h₁ : IsChain G C₁) (h₂ : IsChain G C₂)
    (hlink : chainEnd C₁ h₁.nonempty = chainStart C₂ h₂.nonempty)
    (hdisj : ∀ e ∈ C₁, e ∈ C₂ → e = chainEnd C₁ h₁.nonempty) :
    IsChain G (chainSum C₁ C₂) where
  nonempty := chainSum_ne_nil h₁.nonempty
  nodup := by
    rw [chainSum, List.nodup_append]
    refine ⟨h₁.nodup, h₂.nodup.sublist (List.tail_sublist C₂), ?_⟩
    intro e he1 e' he2 heq
    subst heq
    have heC2 : e ∈ C₂ := List.mem_of_mem_tail he2
    have hEqEnd : e = chainEnd C₁ h₁.nonempty := hdisj e he1 heC2
    cases C₂ with
    | nil => exact absurd rfl h₂.nonempty
    | cons a t =>
      have ha : a = e := by simpa [chainStart] using hlink.symm.trans hEqEnd.symm
      rw [← ha] at he2
      exact (List.nodup_cons.mp h₂.nodup).1 he2
  edges_mem e he := by
    rw [chainSum, List.mem_append] at he
    rcases he with he1 | he2
    · exact h₁.edges_mem e he1
    · exact h₂.edges_mem e (List.mem_of_mem_tail he2)
  adj i hi := by
    have hpos1 : 0 < C₁.length := List.length_pos_iff.mpr h₁.nonempty
    have hpos2 : 0 < C₂.length := List.length_pos_iff.mpr h₂.nonempty
    simp only [chainSum, List.length_append, List.length_tail] at hi
    by_cases hlt : i + 1 < C₁.length
    · simp only [chainSum, List.getElem_append_left (by omega : i < C₁.length),
        List.getElem_append_left hlt]
      exact h₁.adj i hlt
    · by_cases heq : i + 1 = C₁.length
      · have hi1 : i = C₁.length - 1 := by omega
        have hlt2 : 1 < C₂.length := by omega
        have hleft : (chainSum C₁ C₂)[i]'(by simp [chainSum]; omega) = C₂[0] := by
          simp only [chainSum, List.getElem_append_left (by omega : i < C₁.length)]
          calc C₁[i] = C₁[C₁.length - 1] := by congr 1
            _ = chainEnd C₁ h₁.nonempty := (chainEnd_eq_getElem_last h₁.nonempty).symm
            _ = chainStart C₂ h₂.nonempty := hlink
            _ = C₂[0] := chainStart_eq_getElem_zero h₂.nonempty
        have hright : (chainSum C₁ C₂)[i + 1]'(by simp [chainSum]; omega) = C₂[1] := by
          simp only [chainSum, List.getElem_append_right (by omega : C₁.length ≤ i + 1)]
          have h0 : i + 1 - C₁.length = 0 := by omega
          simp only [h0, List.getElem_tail]
        rw [hleft, hright]
        exact h₂.adj 0 hlt2
      · have hge : C₁.length ≤ i := by omega
        have hleft : (chainSum C₁ C₂)[i]'(by simp [chainSum]; omega) =
            C₂[i - C₁.length + 1]'(by omega) := by
          simp only [chainSum, List.getElem_append_right hge, List.getElem_tail]
        have hright : (chainSum C₁ C₂)[i + 1]'(by simp [chainSum]; omega) =
            C₂[i - C₁.length + 2]'(by omega) := by
          simp only [chainSum, List.getElem_append_right (by omega : C₁.length ≤ i + 1),
            List.getElem_tail]
          congr 1; omega
        rw [hleft, hright]
        exact h₂.adj (i - C₁.length + 1) (by omega)

/-! ### The `Shift` operation -/

/-- **Shifting a coloring along a chain** `Shift(φ, C)` (Section 2.1 of [Dhawan24]):
for a duplicate-free chain `C = (e₀, …, eₖ₋₁)`, assigns `φ(eᵢ₊₁)` to `eᵢ` for `0 ≤ i < k - 1`,
uncolors `eₖ₋₁`, and leaves all edges outside `C` unchanged. -/
def shift [DecidableEq E] (φ : E → Option ℕ) : List E → (E → Option ℕ)
  | [] => φ
  | [e] => Function.update φ e none
  | e₀ :: e₁ :: rest => Function.update (shift φ (e₁ :: rest)) e₀ (φ e₁)

@[simp]
theorem shift_nil [DecidableEq E] (φ : E → Option ℕ) : shift φ [] = φ := rfl

theorem shift_singleton [DecidableEq E] (φ : E → Option ℕ) (e : E) :
    shift φ [e] = Function.update φ e none := rfl

theorem shift_singleton_of_none [DecidableEq E] {φ : E → Option ℕ} {e : E} (h : φ e = none) :
    shift φ [e] = φ := by
  ext e'
  by_cases h' : e' = e
  · subst h'; simp [shift, h]
  · simp [shift, h']

theorem shift_of_not_mem [DecidableEq E] {φ : E → Option ℕ} {C : List E} {e : E} (h : e ∉ C) :
    shift φ C e = φ e := by
  induction C with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil =>
      have hne : e ≠ a := fun heq => h (by simp [heq])
      simp [shift, hne]
    | cons b rest =>
      have hne : e ≠ a := fun heq => h (by simp [heq])
      have hnot : e ∉ b :: rest := fun hm => h (List.mem_cons_of_mem a hm)
      rw [shift, Function.update_of_ne hne, ih hnot]

private theorem getElem_succ_mem_tail {l : List E} {i : ℕ} (hi : i + 1 < l.length) :
    l[i + 1] ∈ l.tail := by
  cases l with
  | nil => simp at hi
  | cons a t =>
    simp only [List.getElem_cons_succ, List.tail_cons]
    exact List.getElem_mem (by simp only [List.length_cons] at hi; omega)

theorem shift_getElem_of_lt [DecidableEq E] {φ : E → Option ℕ} {C : List E}
    (hnodup : C.Nodup) {i : ℕ} (hi : i + 1 < C.length) :
    shift φ C C[i] = φ C[i + 1] := by
  induction C generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b rest =>
      have ⟨ha_not, ht_nodup⟩ := List.nodup_cons.mp hnodup
      cases i with
      | zero => simp [shift]
      | succ j =>
        have hjlt : j + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hi ⊢; omega
        have hmem : (b :: rest)[j]'(by omega) ∈ b :: rest := List.getElem_mem _
        have hne : (b :: rest)[j]'(by omega) ≠ a := fun h => ha_not (h ▸ hmem)
        simp only [List.getElem_cons_succ, shift, Function.update_of_ne hne]
        exact ih ht_nodup hjlt

theorem shift_getLast [DecidableEq E] {φ : E → Option ℕ} {C : List E}
    (hnodup : C.Nodup) (hne : C ≠ []) :
    shift φ C (C.getLast hne) = none := by
  induction C with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp [shift]
    | cons b rest =>
      have ⟨ha_not, ht_nodup⟩ := List.nodup_cons.mp hnodup
      have hmem : (b :: rest).getLast (by simp) ∈ b :: rest := List.getLast_mem _
      have hne_a : (b :: rest).getLast (by simp) ≠ a := fun h => ha_not (h ▸ hmem)
      simp only [List.getLast_cons (List.cons_ne_nil b rest), shift, Function.update_of_ne hne_a]
      exact ih ht_nodup (List.cons_ne_nil b rest)

theorem shift_chainEnd [DecidableEq E] {φ : E → Option ℕ} {C : List E}
    (hnodup : C.Nodup) (hne : C ≠ []) :
    shift φ C (chainEnd C hne) = none :=
  shift_getLast hnodup hne

/-- Shifting along `C` and then along its reverse `C*` restores `φ` (Section 2.1 of [Dhawan24]). -/
theorem shift_reverse_shift [DecidableEq E] {φ : E → Option ℕ} {C : List E}
    (hnodup : C.Nodup) (hne : C ≠ []) (hstart : φ (chainStart C hne) = none) :
    shift (shift φ C) C.reverse = φ := by
  funext e
  by_cases he : e ∈ C
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hrev_nodup : C.reverse.Nodup := List.nodup_reverse.mpr hnodup
    have hrev_ne : C.reverse ≠ [] := by simp [hne]
    have hlen : C.reverse.length = C.length := List.length_reverse
    have hrev_eq : C[i] = C.reverse[C.length - 1 - i]'(by rw [hlen]; omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    by_cases hi0 : i = 0
    · subst hi0
      have hgl : C[0] = C.reverse.getLast hrev_ne := by
        rw [List.getLast_eq_getElem, hrev_eq]; congr 1; omega
      rw [hgl, shift_getLast hrev_nodup hrev_ne, ← hgl]
      simpa [chainStart_eq_getElem_zero] using hstart.symm
    · rw [hrev_eq, shift_getElem_of_lt hrev_nodup (by rw [hlen]; omega)]
      have hidx : C.reverse[C.length - 1 - i + 1]'(by rw [hlen]; omega) = C[i - 1]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [hidx, shift_getElem_of_lt hnodup (by omega)]
      have hi1 : i - 1 + 1 = i := by omega
      simp only [hi1, ← hrev_eq]
  · have hnot_rev : e ∉ C.reverse := by simpa using he
    rw [shift_of_not_mem hnot_rev, shift_of_not_mem he]

/-- Shifting along `C₁` and then `C₂` (with `End(C₁) = Start(C₂)` and no other shared edge) equals
shifting along `C₁ + C₂`. -/
theorem shift_chainSum [DecidableEq E] {φ : E → Option ℕ} {C₁ C₂ : List E}
    (h₁ : C₁.Nodup) (h₂ : C₂.Nodup) (hne₁ : C₁ ≠ []) (hne₂ : C₂ ≠ [])
    (hlink : chainEnd C₁ hne₁ = chainStart C₂ hne₂)
    (hdisj : ∀ e ∈ C₁, e ∈ C₂ → e = chainEnd C₁ hne₁) :
    shift (shift φ C₁) C₂ = shift φ (chainSum C₁ C₂) := by
  have hsum_nodup : (chainSum C₁ C₂).Nodup := by
    rw [chainSum, List.nodup_append]
    refine ⟨h₁, h₂.sublist (List.tail_sublist C₂), ?_⟩
    intro e he1 e' he2 heq
    subst heq
    have hEqEnd : e = chainEnd C₁ hne₁ := hdisj e he1 (List.mem_of_mem_tail he2)
    cases C₂ with
    | nil => exact absurd rfl hne₂
    | cons a t =>
      have ha : a = e := by simpa [chainStart] using hlink.symm.trans hEqEnd.symm
      rw [← ha] at he2
      exact (List.nodup_cons.mp h₂).1 he2
  have hsum_ne : chainSum C₁ C₂ ≠ [] := chainSum_ne_nil hne₁
  have htail_not_mem : ∀ e ∈ C₂.tail, e ∉ C₁ := by
    intro e het he1
    have hEqEnd : e = chainEnd C₁ hne₁ := hdisj e he1 (List.mem_of_mem_tail het)
    cases C₂ with
    | nil => exact absurd rfl hne₂
    | cons a t =>
      have ha : a = e := by simpa [chainStart] using hlink.symm.trans hEqEnd.symm
      rw [← ha] at het
      exact (List.nodup_cons.mp h₂).1 het
  funext e
  by_cases he1 : e ∈ C₁
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he1
    by_cases hlt : i + 1 < C₁.length
    · have hne_end : C₁[i] ≠ chainEnd C₁ hne₁ := by
        rw [chainEnd_eq_getElem_last hne₁]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp h₁
        have hfin := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨C₁.length - 1, by omega⟩) heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hnot2 : C₁[i] ∉ C₂ := fun hm => hne_end (hdisj _ (List.getElem_mem hi) hm)
      rw [shift_of_not_mem hnot2, shift_getElem_of_lt h₁ hlt]
      have hleft : C₁[i] = (chainSum C₁ C₂)[i]'(by simp [chainSum]; omega) := by
        simp [chainSum, List.getElem_append_left hi]
      rw [hleft, shift_getElem_of_lt hsum_nodup (by simp [chainSum]; omega)]
      simp [chainSum, List.getElem_append_left hlt]
    · have hi_last : i = C₁.length - 1 := by omega
      have hEqEnd : C₁[i] = chainEnd C₁ hne₁ := by
        rw [chainEnd_eq_getElem_last hne₁]; congr 1
      have hEqStart : C₁[i] = C₂[0]'(List.length_pos_iff.mpr hne₂) := by
        rw [hEqEnd, hlink, chainStart_eq_getElem_zero]
      by_cases h2len : C₂.length = 1
      · have hC2_sing : C₂ = [C₁[i]] := by
          cases C₂ with
          | nil => simp at h2len
          | cons a t =>
            cases t with
            | nil =>
              simp only [List.getElem_cons_zero] at hEqStart
              rw [hEqStart]
            | cons _ _ => simp at h2len
        rw [hC2_sing, chainSum_singleton_right, shift_singleton, Function.update_self,
          hEqEnd, shift_chainEnd h₁ hne₁]
      · have h2gt : 1 < C₂.length := by
          have := List.length_pos_iff.mpr hne₂; omega
        rw [hEqStart, shift_getElem_of_lt h₂ h2gt]
        have h1mem : C₂[1] ∈ C₂.tail := getElem_succ_mem_tail h2gt
        rw [shift_of_not_mem (htail_not_mem _ h1mem)]
        have hleft : C₂[0]'(List.length_pos_iff.mpr hne₂) =
            (chainSum C₁ C₂)[C₁.length - 1]'(by simp [chainSum]; omega) := by
          rw [← hEqStart]
          simp [chainSum, List.getElem_append_left (by omega : C₁.length - 1 < C₁.length), hi_last]
        rw [hleft, shift_getElem_of_lt hsum_nodup (by simp [chainSum]; omega)]
        have hidx : C₁.length - 1 + 1 = C₁.length := by omega
        simp only [chainSum, hidx, List.getElem_append_right (le_refl C₁.length), Nat.sub_self,
          List.getElem_tail]
  · by_cases he2 : e ∈ C₂.tail
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he2
      have hj2 : j + 1 < C₂.length := by simp only [List.length_tail] at hj; omega
      have hEqC2 : C₂.tail[j] = C₂[j + 1] := List.getElem_tail hj
      have hEqSum : C₂.tail[j] = (chainSum C₁ C₂)[C₁.length + j]'(by simp [chainSum]; omega) := by
        simp [chainSum, List.getElem_append_right (Nat.le_add_right C₁.length j)]
      by_cases hlast : j + 2 < C₂.length
      · rw [hEqC2, shift_getElem_of_lt h₂ hlast]
        have hmem_next : C₂[j + 2] ∈ C₂.tail := getElem_succ_mem_tail hlast
        rw [shift_of_not_mem (htail_not_mem _ hmem_next)]
        rw [← hEqC2, hEqSum, shift_getElem_of_lt hsum_nodup (by simp [chainSum]; omega)]
        have hge : C₁.length ≤ C₁.length + j + 1 := by omega
        have hsub : C₁.length + j + 1 - C₁.length = j + 1 := by omega
        simp only [chainSum, List.getElem_append_right hge, List.getElem_tail, hsub]
      · have hj_last : j + 1 = C₂.length - 1 := by omega
        have hgl2 : C₂.tail[j] = C₂.getLast hne₂ := by
          rw [List.getLast_eq_getElem, hEqC2]; congr 1
        have hglSum : C₂.tail[j] = (chainSum C₁ C₂).getLast hsum_ne := by
          rw [List.getLast_eq_getElem, hEqSum]; congr 1
          simp only [chainSum, List.length_append, List.length_tail]; omega
        rw [hgl2, shift_getLast h₂ hne₂, ← hgl2, hglSum, shift_getLast hsum_nodup hsum_ne]
    · have hnot2 : e ∉ C₂ := by
        cases C₂ with
        | nil => simp
        | cons a t =>
          simp only [List.mem_cons, not_or]
          refine ⟨?_, he2⟩
          intro hea
          exact he1 (hea ▸ (show a = chainEnd C₁ hne₁ from by simpa [chainStart] using hlink.symm) ▸
            chainEnd_mem hne₁)
      have hnotSum : e ∉ chainSum C₁ C₂ := by
        simp [chainSum, he1, he2]
      rw [shift_of_not_mem hnot2, shift_of_not_mem he1, shift_of_not_mem hnotSum]

theorem shift_eq_of_eq_on_tail [DecidableEq E] {φ₁ φ₂ : E → Option ℕ} {C : List E}
    (heq : ∀ e ∈ C.tail, φ₁ e = φ₂ e) {e : E} (he : e ∈ C) :
    shift φ₁ C e = shift φ₂ C e := by
  induction C with
  | nil => simp at he
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at he
      subst he; simp [shift]
    | cons b rest =>
      by_cases hea : e = a
      · subst hea
        simp only [shift, Function.update_self]
        exact heq b (List.mem_cons_self ..)
      · have hmem : e ∈ b :: rest := (List.mem_cons.mp he).resolve_left hea
        simp only [shift, Function.update_of_ne hea]
        exact ih (fun e' he' => heq e' (List.mem_cons_of_mem b he')) hmem

theorem mem_uncolored_shift [DecidableEq E] {G : EdgeGraph V E} {φ : E → Option ℕ} {C : List E}
    (hC : IsChain G C) (hstart : φ (chainStart C hC.nonempty) = none)
    (hcol : ∀ e ∈ C.tail, φ e ≠ none) {e : E} :
    e ∈ G.uncolored (shift φ C) ↔
      e = chainEnd C hC.nonempty ∨ (e ∈ G.uncolored φ ∧ e ≠ chainStart C hC.nonempty) := by
  simp only [EdgeGraph.mem_uncolored]
  by_cases heC : e ∈ C
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heC
    have hmemG : C[i] ∈ G.edges := hC.edges_mem _ (List.getElem_mem hi)
    by_cases hlt : i + 1 < C.length
    · rw [shift_getElem_of_lt hC.nodup hlt]
      have hnext_tail : C[i + 1] ∈ C.tail := getElem_succ_mem_tail hlt
      have hne_none : φ C[i + 1] ≠ none := hcol _ hnext_tail
      have hne_end : C[i] ≠ chainEnd C hC.nonempty := by
        rw [chainEnd_eq_getElem_last hC.nonempty]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hC.nodup
        have hfin := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨C.length - 1, by omega⟩) heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hne_col : C[i] ≠ chainStart C hC.nonempty → φ C[i] ≠ none := by
        intro hne0
        have hi_pos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          exact hne0 (chainStart_eq_getElem_zero hC.nonempty).symm
        have htail : C[i] ∈ C.tail := by
          cases C with
          | nil => simp at hi
          | cons a t =>
            have hget : (a :: t)[i] = t[i - 1]'(by simp at hi; omega) := by
              cases i with
              | zero => omega
              | succ m => rfl
            rw [hget]
            exact List.getElem_mem _
        exact hcol _ htail
      constructor
      · intro ⟨_, h0⟩; exact absurd h0 hne_none
      · rintro (heq | ⟨⟨_, h0⟩, hne0⟩)
        · exact absurd heq hne_end
        · exact absurd h0 (hne_col hne0)
    · have hi_last : i = C.length - 1 := by omega
      have hEqEnd : C[i] = chainEnd C hC.nonempty := by
        rw [chainEnd_eq_getElem_last hC.nonempty]; congr 1
      rw [hEqEnd, shift_chainEnd hC.nodup hC.nonempty]
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hEqEnd ▸ hmemG, rfl⟩⟩
  · rw [shift_of_not_mem heC]
    have hne_end : e ≠ chainEnd C hC.nonempty := fun h => heC (h ▸ chainEnd_mem hC.nonempty)
    have hne_start : e ≠ chainStart C hC.nonempty := fun h => heC (h ▸ chainStart_mem hC.nonempty)
    exact ⟨fun h => Or.inr ⟨h, hne_start⟩, fun h => h.elim (fun h1 => absurd h1 hne_end) And.left⟩

/-- Every vertex outside `V(C)` keeps its exact missing-color palette after `Shift(φ, C)`. -/
theorem miss_shift_of_not_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {C : List E} {v : V} (hv : v ∉ chainVerts G C) :
    G.miss κ (shift φ C) v = G.miss κ φ v := by
  ext c
  simp only [EdgeGraph.mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun hve => ?_
  have heC : e ∉ C := fun hm => hv (mem_chainVerts.mpr ⟨e, hm, hve⟩)
  rw [shift_of_not_mem heC]

/-! ### Shiftable chains, happy edges, happy chains, and augmentation -/

/-- A chain `C` is **`φ`-shiftable** (Section 2.1 of [Dhawan24]) if `φ(Start(C)) = ⊥` and
`Shift(φ, C)` is a proper partial `κ`-edge coloring. -/
def IsShiftable [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (C : List E) :
    Prop :=
  ∃ hC : IsChain G C, φ (chainStart C hC.nonempty) = none ∧ G.IsPartialColoring κ (shift φ C)

theorem IsShiftable.isChain [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    {C : List E} (h : IsShiftable G κ φ C) : IsChain G C := h.1

theorem IsShiftable.start_none [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    {C : List E} (h : IsShiftable G κ φ C) : φ (chainStart C h.1.nonempty) = none := h.2.1

theorem IsShiftable.shift_proper [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    {C : List E} (h : IsShiftable G κ φ C) : G.IsPartialColoring κ (shift φ C) := h.2.2

theorem IsShiftable.singleton [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ) {e : E} (he : e ∈ G.edges) (hnone : φ e = none) :
    IsShiftable G κ φ [e] :=
  ⟨IsChain.singleton he, hnone, by rwa [shift_singleton_of_none hnone]⟩

/-- If `C` is `φ`-shiftable (with `φ` proper), then `C*` is `Shift(φ, C)`-shiftable. -/
theorem IsShiftable.reverse [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ) {C : List E} (h : IsShiftable G κ φ C) :
    IsShiftable G κ (shift φ C) C.reverse := by
  refine ⟨h.1.reverse, ?_, ?_⟩
  · have hhead : chainStart C.reverse h.1.reverse.nonempty = chainEnd C h.1.nonempty := by
      simp [chainStart, chainEnd, List.head_reverse]
    rw [hhead, shift_chainEnd h.1.nodup h.1.nonempty]
  · rw [shift_reverse_shift h.1.nodup h.1.nonempty h.2.1]
    exact hφ

/-- If `C₁` is `φ`-shiftable and `C₂` is `Shift(φ, C₁)`-shiftable (meeting only at
`End(C₁) = Start(C₂)`), then `C₁ + C₂` is `φ`-shiftable. -/
theorem IsShiftable.sum [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    {C₁ C₂ : List E} (h₁ : IsShiftable G κ φ C₁) (h₂ : IsShiftable G κ (shift φ C₁) C₂)
    (hlink : chainEnd C₁ h₁.1.nonempty = chainStart C₂ h₂.1.nonempty)
    (hdisj : ∀ e ∈ C₁, e ∈ C₂ → e = chainEnd C₁ h₁.1.nonempty) :
    IsShiftable G κ φ (chainSum C₁ C₂) := by
  refine ⟨h₁.1.sum h₂.1 hlink hdisj, ?_, ?_⟩
  · rw [chainStart_chainSum h₁.1.nonempty]
    exact h₁.2.1
  · rw [← shift_chainSum h₁.1.nodup h₂.1.nodup h₁.1.nonempty h₂.1.nonempty hlink hdisj]
    exact h₂.2.2

/-- An uncolored edge `e ∈ E_G(x, y)` is **`φ`-happy** (Section 2.1 of [Dhawan24]) if
`M(φ, x) ∩ M(φ, y) ≠ ∅`. -/
def IsHappyEdge [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (e : E) : Prop :=
  e ∈ G.edges ∧ φ e = none ∧
    ∃ u v, G.ends e = s(u, v) ∧ (G.miss κ φ u ∩ G.miss κ φ v).Nonempty

/-- **Definition 2.1 of [Dhawan24] / Definition 3.1 of [BernshteynD23] (Happy chains)**:
a chain `C` is **`φ`-happy** if it is `φ`-shiftable and `End(C)` is `Shift(φ, C)`-happy. -/
def IsHappyChain [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (C : List E) : Prop :=
  ∃ h : IsShiftable G κ φ C, IsHappyEdge G κ (shift φ C) (chainEnd C h.1.nonempty)

/-- **Augmenting `φ` along a chain `C`** with color `c` on `End(C)` (`Aug(φ, C)` in Section 2.1 of
[Dhawan24]). -/
def aug [DecidableEq E] (φ : E → Option ℕ) (C : List E) (h : C ≠ []) (c : ℕ) : E → Option ℕ :=
  Function.update (shift φ C) (chainEnd C h) (some c)

/-- The set of shared missing colors on the endpoints of an edge `e`. -/
def sharedMiss [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (e : E) :
    Finset ℕ :=
  (Finset.Icc 1 κ).filter fun c => ∀ w ∈ sym2Verts (G.ends e), c ∈ G.miss κ φ w

theorem mem_sharedMiss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {e : E}
    {c : ℕ} : c ∈ sharedMiss G κ φ e ↔
      (1 ≤ c ∧ c ≤ κ) ∧ ∀ w ∈ G.ends e, c ∈ G.miss κ φ w := by
  simp [sharedMiss, Finset.mem_Icc]

theorem sharedMiss_nonempty_of_happyEdge [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} (he : IsHappyEdge G κ φ e) :
    (sharedMiss G κ φ e).Nonempty := by
  obtain ⟨u, v, huv, c, hc⟩ := he.2.2
  rw [Finset.mem_inter] at hc
  refine ⟨c, mem_sharedMiss.mpr ⟨(EdgeGraph.mem_miss.mp hc.1).1, fun w hw => ?_⟩⟩
  rw [huv, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl <;> [exact hc.1; exact hc.2]

/-- Canonical valid color on `End(C)` for a `φ`-happy chain `C`: the minimum color in
`M(Shift(φ, C), u) ∩ M(Shift(φ, C), v)`. -/
def happyColor [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (C : List E) (hC : IsHappyChain G κ φ C) : ℕ :=
  (sharedMiss G κ (shift φ C) (chainEnd C hC.1.1.nonempty)).min'
    (sharedMiss_nonempty_of_happyEdge hC.2)

theorem happyColor_mem_miss [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {C : List E} (hC : IsHappyChain G κ φ C) {w : V}
    (hw : w ∈ G.ends (chainEnd C hC.1.1.nonempty)) :
    happyColor G κ φ C hC ∈ G.miss κ (shift φ C) w :=
  (mem_sharedMiss.mp (Finset.min'_mem _ _)).2 w hw

/-- Shifting a `φ`-happy chain `C` and coloring `End(C)` with a shared missing color `c`
yields a proper partial `κ`-edge coloring. -/
theorem IsHappyChain.aug_isPartialColoring [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {C : List E} (hC : IsHappyChain G κ φ C)
    {c : ℕ} (hc : ∀ w ∈ G.ends (chainEnd C hC.1.1.nonempty), c ∈ G.miss κ (shift φ C) w) :
    G.IsPartialColoring κ (aug φ C hC.1.1.nonempty c) := by
  obtain ⟨u, v, huv, _⟩ := hC.2.2.2
  exact hC.1.shift_proper.update_some hC.2.1 huv
    (hc u (by rw [huv]; exact Sym2.mem_mk_left u v))
    (hc v (by rw [huv]; exact Sym2.mem_mk_right u v))

/-- `aug φ C c` leaves every edge outside `C` unchanged. -/
theorem aug_of_not_mem [DecidableEq E] {φ : E → Option ℕ} {C : List E} (h : C ≠ []) (c : ℕ)
    {e : E} (he : e ∉ C) : aug φ C h c e = φ e := by
  have hne : e ≠ chainEnd C h := fun h' => he (h' ▸ chainEnd_mem h)
  rw [aug, Function.update_of_ne hne, shift_of_not_mem he]

/-- If every edge in `C.tail` was already colored under `φ`, then `aug φ C c` extends `φ` to
`Start(C)` and removes `Start(C)` from `G.uncolored φ`. -/
theorem IsHappyChain.uncolored_aug [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {C : List E} (hC : IsHappyChain G κ φ C)
    (hcol : ∀ e ∈ C.tail, φ e ≠ none) (c : ℕ) :
    G.uncolored (aug φ C hC.1.1.nonempty c) =
      (G.uncolored φ).erase (chainStart C hC.1.1.nonempty) := by
  ext e
  simp only [EdgeGraph.mem_uncolored, Finset.mem_erase]
  by_cases he : e = chainEnd C hC.1.1.nonempty
  · subst he
    simp only [aug, Function.update_self, reduceCtorEq, and_false, false_iff]
    rintro ⟨hne_start, _, hnone⟩
    have htail : chainEnd C hC.1.1.nonempty ∈ C.tail := by
      cases C with
      | nil => exact absurd rfl hC.1.1.nonempty
      | cons a t =>
        cases t with
        | nil => exact absurd rfl hne_start
        | cons b rest =>
          simp only [chainEnd, List.getLast_cons (List.cons_ne_nil b rest), List.tail_cons]
          exact List.getLast_mem (List.cons_ne_nil b rest)
    exact hcol _ htail hnone
  · rw [aug, Function.update_of_ne he]
    have hmem := mem_uncolored_shift hC.1.1 hC.1.2.1 hcol (e := e)
    simp only [EdgeGraph.mem_uncolored, he, false_or] at hmem
    rw [hmem, and_comm]

theorem IsHappyChain.aug_extendsToEdge [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {C : List E} (hC : IsHappyChain G κ φ C)
    (hcol : ∀ e ∈ C.tail, φ e ≠ none) {c : ℕ}
    (hc : ∀ w ∈ G.ends (chainEnd C hC.1.1.nonempty), c ∈ G.miss κ (shift φ C) w) :
    G.ExtendsToEdge κ φ (aug φ C hC.1.1.nonempty c) (chainStart C hC.1.1.nonempty) := by
  have hunc := hC.uncolored_aug hcol c
  refine ⟨hC.aug_isPartialColoring hc, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_singleton] at he
    subst he
    intro hnone
    have hmem : chainStart C hC.1.1.nonempty ∈ G.uncolored (aug φ C hC.1.1.nonempty c) :=
      EdgeGraph.mem_uncolored.mpr ⟨hC.1.1.edges_mem _ (chainStart_mem _), hnone⟩
    rw [hunc] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro e he hne hnone
    have hmem : e ∈ G.uncolored (aug φ C hC.1.1.nonempty c) :=
      EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩
    rw [hunc] at hmem
    exact hne (EdgeGraph.mem_uncolored.mp (Finset.mem_erase.mp hmem).2).2

end Vizing.MSVA
