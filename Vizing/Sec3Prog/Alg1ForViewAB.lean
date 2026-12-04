module

public import Vizing.Sec3Prog.BipColorViewOps
public import Vizing.Sec3Prog.Alg1ForHelpers
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
import Mathlib.Tactic.Linarith

/-!
# Extracting `{α, β}` edges and `Φ` from a `BipView` (`Alg1ForViewAB`)

Provides the view-side preparation primitives for running Algorithm 1's `for` loop on a `bipView`
(each parallel copy of Lemma 3.2 running its own `for` loop on its own `PathUF` scratch):

* `alg1ForViewExtractAB (vh, baseAB, kBaseA, kBaseAB, α, β, eIds, bitBase)`:
  Given the frozen base `{α, β}` edge list `baseAB[0 .. kBaseAB - 1]` (first `kBaseA` edges of
  color `α`, rest of color `β`, copied once from `bipBase` before freezing) and a view `vh` holding
  `χ_view`, writes all `{α, β}` edges of `χ_view` (without duplicates) into `eIds[0 .. kAB - 1]`
  with their color bits (`0` for `α`, `1` for `β`) in `bitBase[0 .. kAB - 1]`, and returns
  `kAB = G.colorCount χ_view α + G.colorCount χ_view β`, in `O(kBaseAB + numSets + 1)` steps.
* `alg1ForCopyPhi (phiBase, kPhi, eIds, kAB)`:
  Appends `phiBase[0 .. kPhi - 1]` into `eIds[kAB .. kAB + kPhi - 1]` in `O(kPhi + 1)` steps.
* `alg1ForFillEndsFrozen_meets`:
  Proves `alg1ForFillEnds` (`Vizing/Sec3Prog/Alg1ForHelpers.lean`) directly against `bipBaseFrozen`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Pure helper lemmas -/

/-- A duplicate-free list of naturals `< m` not containing `e < m` has length strictly `< m`. -/
private theorem nodup_lt_length_lt {m : ℕ} {L : List ℕ} {e : ℕ}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < m) (he : e < m) (hnot : e ∉ L) :
    L.length < m := by
  have hnd' : (e :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hsub : (e :: L).toFinset ⊆ Finset.range m := by
    intro x hx
    rw [List.mem_toFinset, List.mem_cons] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | hx
    · exact he
    · exact hlt x hx
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd', List.length_cons, Finset.card_range] at hcard
  omega

/-- Pure predicate characterizing the read-only base `{α, β}`-class array `baseABL`. -/
structure BaseABSpec {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (χ_base : Fin m → Option ℕ)
    (α β kBaseA : ℕ) (baseABL : List ℕ) : Prop where
  kBaseA_le : kBaseA ≤ baseABL.length
  nodup : baseABL.Nodup
  alpha_mem : ∀ i < kBaseA, ∃ he : baseABL.getD i 0 < m, χ_base ⟨baseABL.getD i 0, he⟩ = some α
  beta_mem : ∀ i, kBaseA ≤ i → i < baseABL.length →
    ∃ he : baseABL.getD i 0 < m, χ_base ⟨baseABL.getD i 0, he⟩ = some β
  alpha_surj : ∀ e : Fin m, χ_base e = some α → ∃ i < kBaseA, baseABL.getD i 0 = e.1
  beta_surj : ∀ e : Fin m, χ_base e = some β →
    ∃ i, kBaseA ≤ i ∧ i < baseABL.length ∧ baseABL.getD i 0 = e.1

theorem BaseABSpec.mem_lt {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {χ_base : Fin m → Option ℕ}
    {α β kBaseA : ℕ} {baseABL : List ℕ} (h : BaseABSpec G χ_base α β kBaseA baseABL)
    {i : ℕ} (hi : i < baseABL.length) : baseABL.getD i 0 < m := by
  by_cases hlt : i < kBaseA
  · exact (h.alpha_mem i hlt).1
  · exact (h.beta_mem i (by omega) hi).1

/-! ### 1. `alg1ForViewExtractAB`: extract all `{α, β}` edges of `χ_view` -/

/-- Extract all `{α, β}`-colored edges of `χ_view` into `eIds[0 .. kAB - 1]` and their color bits
(`0` for `α`, `1` for `β`) into `bitBase[0 .. kAB - 1]`, returning `kAB`. -/
wram_def alg1ForViewExtractAB (vh, baseAB, kBaseA, kBaseAB, α, β, eIds, bitBase) {
  nMod := mem[vh + 4]
  ovPhiBase := mem[vh + 8]
  modEdgesBase := mem[vh + 9]
  kAB := 0
  for i in 0 .. kBaseAB {
    e := mem[baseAB + i]
    ov := mem[ovPhiBase + e]
    if ov == 0 {
      mem[eIds + kAB] := e
      if i < kBaseA {
        mem[bitBase + kAB] := 0
      } else {
        mem[bitBase + kAB] := 1
      }
      kAB := kAB + 1
    }
  }
  for j in 0 .. nMod {
    e := mem[modEdgesBase + j]
    ov := mem[ovPhiBase + e]
    c := ov - 1
    if c == α {
      mem[eIds + kAB] := e
      mem[bitBase + kAB] := 0
      kAB := kAB + 1
    } else {
      if c == β {
        mem[eIds + kAB] := e
        mem[bitBase + kAB] := 1
        kAB := kAB + 1
      }
    }
  }
  return kAB
}

/-- Input data for `alg1ForViewExtractAB`. -/
structure Alg1ViewExtractData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  baseABL : List ℕ

/-- Specification of `alg1ForViewExtractAB`. -/
def alg1ForViewExtractABSpec : Spec Alg1ViewExtractData where
  pre D args := ⨆ (vh : ℕ) (baseAB : ℕ) (eIds : ℕ) (bitBase : ℕ),
    ⌜args = [vh, baseAB, D.kBaseA, D.baseABL.length, D.α, D.β, eIds, bitBase] ∧
      D.G.edges = Finset.univ ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      BaseABSpec D.G D.χ_base D.α D.β D.kBaseA D.baseABL⌝ *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    Assn.list baseAB D.baseABL *
    Assn.free eIds (D.cfg.m + 1) *
    Assn.free bitBase D.cfg.m
  post D args kAB := ⨆ (vh : ℕ) (baseAB : ℕ) (eIds : ℕ) (bitBase : ℕ)
      (eAB : List ℕ) (abBits : List ℕ),
    ⌜args = [vh, baseAB, D.kBaseA, D.baseABL.length, D.α, D.β, eIds, bitBase] ∧
      kAB = D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β ∧
      kAB ≤ D.cfg.m ∧ eAB.length = kAB ∧ abBits.length = kAB ∧
      eAB.Nodup ∧ (∀ e ∈ eAB, e < D.cfg.m) ∧
      (∀ i < kAB, abBits.getD i 0 < 2 ∧
        ∃ he : eAB.getD i 0 < D.cfg.m,
          D.χ_view ⟨eAB.getD i 0, he⟩ = some (colorOfBit D.α D.β (abBits.getD i 0))) ∧
      (∀ e : Fin D.cfg.m, D.χ_view e = some D.α ∨ D.χ_view e = some D.β →
        ∃ i < kAB, eAB.getD i 0 = e.1)⌝ *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    Assn.list baseAB D.baseABL *
    Assn.list eIds eAB * Assn.free (eIds + kAB) (D.cfg.m + 1 - kAB) *
    Assn.list bitBase abBits * Assn.free (bitBase + kAB) (D.cfg.m - kAB)

/-- Pure helper: list-set at index `L.length` inside `L ++ List.replicate (N - L.length) 0`. -/
private theorem set_append_replicate {L : List ℕ} {N x : ℕ} (hlt : L.length < N) :
    (L ++ List.replicate (N - L.length) 0).set L.length x =
      (L ++ [x]) ++ List.replicate (N - (L.length + 1)) 0 := by
  refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
  have htN : t < N := by simp only [List.length_set, List.length_append, List.length_replicate] at ht; omega
  by_cases hte : t = L.length
  · subst hte
    rw [List.getElem_set_self, List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp
  · rw [List.getElem_set_ne (Ne.symm hte)]
    by_cases hlt' : t < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by omega)]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp

/-- Pure helper: cardinality of a duplicate-free list representing the disjoint `{α, β}` color
classes of `χ_view` equals `colorCount α + colorCount β`. -/
private theorem ab_list_length_eq_colorCount {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} {α β : ℕ} {eAB abBits : List ℕ}
    (huniv : G.edges = Finset.univ) (hαβ : α ≠ β)
    (hnd : eAB.Nodup)
    (hspec : ∀ i < eAB.length, abBits.getD i 0 < 2 ∧
      ∃ he : eAB.getD i 0 < m, χ ⟨eAB.getD i 0, he⟩ = some (colorOfBit α β (abBits.getD i 0)))
    (hsurj : ∀ e : Fin m, χ e = some α ∨ χ e = some β → ∃ i < eAB.length, eAB.getD i 0 = e.1) :
    eAB.length = G.colorCount χ α + G.colorCount χ β := by
  have hlt : ∀ x ∈ eAB, x < m := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have h1 := (hspec i hi).2
    rw [List.getD_eq_getElem _ _ hi] at h1
    exact h1.1
  let S : Finset (Fin m) := eAB.attach.toFinset.image fun x => ⟨x.1, hlt x.1 x.2⟩
  have hS_card : S.card = eAB.length := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
      List.toFinset_card_of_nodup (List.nodup_attach.mpr hnd), List.length_attach]
  have hS_eq : S = G.colorClass χ α ∪ G.colorClass χ β := by
    ext e
    simp only [S, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and, Subtype.exists,
      Finset.mem_union, mem_colorClass, huniv, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨hb, he, hcol⟩ := hspec i hi
      have he_eq : e = ⟨eAB.getD i 0, he⟩ := by
        apply Fin.ext
        change e.1 = eAB.getD i 0
        have h1 : e.1 = eAB[i]'hi := (congrArg Fin.val heq).symm
        rw [h1, List.getD_eq_getElem _ _ hi]
      rw [he_eq, hcol]
      have : abBits.getD i 0 = 0 ∨ abBits.getD i 0 = 1 := by omega
      rcases this with h0 | h1
      · left; rw [h0]; simp [colorOfBit]
      · right; rw [h1]; simp [colorOfBit]
    · intro hcol
      obtain ⟨i, hi, hget⟩ := hsurj e hcol
      refine ⟨e.1, ?_, Fin.eta e _⟩
      rw [← hget, List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
  have hdisj : Disjoint (G.colorClass χ α) (G.colorClass χ β) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_colorClass] at h1 h2
    exact hαβ (Option.some.inj (h1.2.symm.trans h2.2))
  unfold EdgeGraph.colorCount
  rw [← Finset.card_union_of_disjoint hdisj, ← hS_eq, hS_card]

/-- Opaque frame of the untouched cells of `bipView` during `alg1ForViewExtractAB`. -/
private def viewExtractRest (vh : ℕ) (vcfg : BipViewCfg) (A : BipViewArrays) : Assn :=
  (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
  (vh + 5 ↦ A.numModInc) * (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
  (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
  (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
  (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
  (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
  Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
  Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
  Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
  Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert

/-- Pure helper: `getD` of an append at an index `< L₁.length`. -/
private theorem getD_append_left' {L₁ L₂ : List ℕ} {i : ℕ} (hi : i < L₁.length) :
    (L₁ ++ L₂).getD i 0 = L₁.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
    ← List.getD_eq_getElem _ _ hi]

private theorem nodup_snoc' {L : List ℕ} {x : ℕ} (hnd : L.Nodup) (hnot : x ∉ L) :
    (L ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnd, List.nodup_singleton x, fun a ha b hb hab => ?_⟩
  simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnot ha

/-- Pure model of Pass 1 of `alg1ForViewExtractAB`: `(e, bit)` pairs collected from `baseABL.take i`
whose `ovPhi[e] = 0`. -/
private def extractPass1 (kBaseA : ℕ) (baseABL ovPhi : List ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 =>
    let e := baseABL.getD i 0
    if ovPhi.getD e 0 = 0 then
      extractPass1 kBaseA baseABL ovPhi i ++ [(e, if i < kBaseA then 0 else 1)]
    else
      extractPass1 kBaseA baseABL ovPhi i

/-- Pure model of Pass 2 of `alg1ForViewExtractAB`: `(e, bit)` pairs collected from `modEdges.take j`
whose decoded view color `ovPhi[e] - 1` is `α` or `β`, appended after `init`. -/
private def extractPass2 (α β : ℕ) (modEdges ovPhi : List ℕ) (init : List (ℕ × ℕ)) :
    ℕ → List (ℕ × ℕ)
  | 0 => init
  | j + 1 =>
    let e := modEdges.getD j 0
    let c := ovPhi.getD e 0 - 1
    if c = α then extractPass2 α β modEdges ovPhi init j ++ [(e, 0)]
    else if c = β then extractPass2 α β modEdges ovPhi init j ++ [(e, 1)]
    else extractPass2 α β modEdges ovPhi init j

private theorem extractPass1_props {n m Δ : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin n) (Fin m)} {χ_base χ_view : Fin m → Option ℕ}
    {missL0 : ℕ → List ℕ} {numSets α β kBaseA : ℕ} {baseABL : List ℕ} {A : BipViewArrays}
    (hA : BipViewInv (vcfg.withDims n m Δ) G χ_base χ_view missL0 numSets A)
    (hBase : BaseABSpec G χ_base α β kBaseA baseABL) :
    ∀ i ≤ baseABL.length,
      let ps := extractPass1 kBaseA baseABL A.ovPhi i
      let es := ps.map Prod.fst
      let bs := ps.map Prod.snd
      es.length ≤ m ∧ es.Nodup ∧
      (∀ x ∈ es, x < m ∧ A.ovPhi.getD x 0 = 0) ∧
      (∀ t < es.length, bs.getD t 0 < 2 ∧
        ∃ he : es.getD t 0 < m,
          χ_view ⟨es.getD t 0, he⟩ = some (colorOfBit α β (bs.getD t 0))) ∧
      (∀ q < i, A.ovPhi.getD (baseABL.getD q 0) 0 = 0 →
        ∃ t < es.length, es.getD t 0 = baseABL.getD q 0) ∧
      (∀ x ∈ es, ∃ q < i, baseABL.getD q 0 = x) := by
  intro i hi
  induction i with
  | zero =>
    simp [extractPass1]
  | succ i ih =>
    obtain ⟨hlen, hnd, hmem, hcol, hcov, hsrc⟩ := ih (by omega)
    set ps := extractPass1 kBaseA baseABL A.ovPhi i
    set e := baseABL.getD i 0
    have he_lt : e < m := hBase.mem_lt (by omega)
    dsimp only
    rw [extractPass1]
    have hps_eq : extractPass1 kBaseA baseABL A.ovPhi i = ps := rfl
    have he_eq : baseABL.getD i 0 = e := rfl
    rw [hps_eq, he_eq]
    by_cases hov : A.ovPhi.getD e 0 = 0
    · rw [ite_eq_left hov]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have hnot : e ∉ ps.map Prod.fst := by
        intro hm
        obtain ⟨q, hq, hqe⟩ := hsrc e hm
        have h1 : baseABL[q]'(by omega) = baseABL[i]'(by omega) := by
          rw [← List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem _ _ (by omega), hqe]
        have := (List.Nodup.getElem_inj_iff hBase.nodup).mp h1
        omega
      have hlt_m : (ps.map Prod.fst).length < m :=
        nodup_lt_length_lt hnd (fun x hx => (hmem x hx).1) he_lt hnot
      have hchi_eq : χ_view ⟨e, he_lt⟩ = χ_base ⟨e, he_lt⟩ := (hA.ovPhi_eq ⟨e, he_lt⟩).1 hov
      refine ⟨by simp at hlt_m ⊢; omega, nodup_snoc' hnd hnot, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hmem x hx1
        · simp only [List.mem_singleton] at hx2; subst hx2; exact ⟨he_lt, hov⟩
      · intro t ht
        simp only [List.length_append, List.length_singleton] at ht
        by_cases ht1 : t < (ps.map Prod.fst).length
        · have htB : t < (ps.map Prod.snd).length := by simp at ht1 ⊢; exact ht1
          simp only [getD_append_left' htB, getD_append_left' ht1]
          exact hcol t ht1
        · have hte : t = (ps.map Prod.fst).length := by omega
          subst hte
          have hb_get : (ps.map Prod.snd ++ [if i < kBaseA then 0 else 1]).getD (ps.map Prod.fst).length 0 =
              if i < kBaseA then 0 else 1 := by
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
            simp
          have he_get : (ps.map Prod.fst ++ [e]).getD (ps.map Prod.fst).length 0 = e := by
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
            simp
          simp only [hb_get, he_get]
          by_cases hik : i < kBaseA
          · simp only [hik, ↓reduceIte]
            have hαm := hBase.alpha_mem i hik
            refine ⟨by omega, he_lt, ?_⟩
            rw [hchi_eq]
            simpa [colorOfBit, e] using hαm.2
          · simp only [hik, ↓reduceIte]
            have hβm := hBase.beta_mem i (by omega) (by omega)
            refine ⟨by omega, he_lt, ?_⟩
            rw [hchi_eq]
            simpa [colorOfBit, e] using hβm.2
      · intro q hq hovq
        by_cases hqi : q < i
        · obtain ⟨t, ht, hte⟩ := hcov q hqi hovq
          refine ⟨t, by simp at ht ⊢; omega, ?_⟩
          rw [getD_append_left' ht]
          exact hte
        · have hq_eq : q = i := by omega
          subst hq_eq
          refine ⟨(ps.map Prod.fst).length, by simp, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
          simp [e]
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨q, hq, hqe⟩ := hsrc x hx1; exact ⟨q, by omega, hqe⟩
        · simp only [List.mem_singleton] at hx2; subst hx2; exact ⟨i, by omega, rfl⟩
    · rw [ite_eq_right hov]
      refine ⟨hlen, hnd, hmem, hcol, ?_, fun x hx => by obtain ⟨q, hq, hqe⟩ := hsrc x hx; exact ⟨q, by omega, hqe⟩⟩
      intro q hq hovq
      by_cases hqi : q < i
      · exact hcov q hqi hovq
      · have hq_eq : q = i := by omega
        subst hq_eq; exact absurd hovq hov

private theorem extractPass2_props {n m Δ : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin n) (Fin m)} {χ_base χ_view : Fin m → Option ℕ}
    {missL0 : ℕ → List ℕ} {numSets α β : ℕ} {A : BipViewArrays} {init : List (ℕ × ℕ)}
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ)
    (hA : BipViewInv (vcfg.withDims n m Δ) G χ_base χ_view missL0 numSets A)
    (hinit_nd : (init.map Prod.fst).Nodup)
    (hinit_mem : ∀ x ∈ init.map Prod.fst, x < m ∧ A.ovPhi.getD x 0 = 0)
    (hinit_col : ∀ t < (init.map Prod.fst).length, (init.map Prod.snd).getD t 0 < 2 ∧
      ∃ he : (init.map Prod.fst).getD t 0 < m,
        χ_view ⟨(init.map Prod.fst).getD t 0, he⟩ = some (colorOfBit α β ((init.map Prod.snd).getD t 0))) :
    ∀ j ≤ A.numModEdges,
      let ps := extractPass2 α β A.modEdges A.ovPhi init j
      let es := ps.map Prod.fst
      let bs := ps.map Prod.snd
      es.length ≤ m ∧ es.Nodup ∧ (∀ x ∈ es, x < m) ∧
      (∀ t < es.length, bs.getD t 0 < 2 ∧
        ∃ he : es.getD t 0 < m,
          χ_view ⟨es.getD t 0, he⟩ = some (colorOfBit α β (bs.getD t 0))) ∧
      (∀ x ∈ init.map Prod.fst, ∃ t < es.length, es.getD t 0 = x) ∧
      (∀ q < j, ∀ he : A.modEdges.getD q 0 < m,
        χ_view ⟨A.modEdges.getD q 0, he⟩ = some α ∨
        χ_view ⟨A.modEdges.getD q 0, he⟩ = some β →
        ∃ t < es.length, es.getD t 0 = A.modEdges.getD q 0) ∧
      (∀ x ∈ es, A.ovPhi.getD x 0 = 0 ∨ ∃ q < j, A.modEdges.getD q 0 = x) := by
  intro j hj
  have hmeL : A.modEdges.length = vcfg.cap := hA.modEdges_len
  have hnumLe : A.numModEdges ≤ vcfg.cap := le_trans hA.numModEdges_le hA.numSets_le
  have hα_pos : 1 ≤ α := (Finset.mem_Icc.mp hα).1
  have hβ_pos : 1 ≤ β := (Finset.mem_Icc.mp hβ).1
  induction j with
  | zero =>
    refine ⟨?_, hinit_nd, fun x hx => (hinit_mem x hx).1, hinit_col, ?_, fun q hq => by omega,
      fun x hx => Or.inl (hinit_mem x hx).2⟩
    · have hsub : (init.map Prod.fst).toFinset ⊆ Finset.range m := fun x hx =>
        Finset.mem_range.mpr (hinit_mem x (List.mem_toFinset.mp hx)).1
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup hinit_nd, Finset.card_range] at hc
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
  | succ j ih =>
    obtain ⟨hlen, hnd, hmem, hcol, hkeep, hcov, hsrc⟩ := ih (by omega)
    set ps := extractPass2 α β A.modEdges A.ovPhi init j
    set e := A.modEdges.getD j 0
    have hact := hA.modEdges_active j (by omega)
    have he_lt : e < m := hact.1
    have hov_pos : 0 < A.ovPhi.getD e 0 := hact.2
    have hchi_word : A.ovPhi.getD e 0 - 1 = optColorWord (χ_view ⟨e, he_lt⟩) :=
      (hA.ovPhi_eq ⟨e, he_lt⟩).2 hov_pos
    have hnot : e ∉ ps.map Prod.fst := by
      intro hm
      rcases hsrc e hm with h0 | ⟨q, hq, hqe⟩
      · omega
      · have htk : (A.modEdges.take A.numModEdges)[q]'(by simp [List.length_take, hmeL]; omega) =
            (A.modEdges.take A.numModEdges)[j]'(by simp [List.length_take, hmeL]; omega) := by
          simp only [List.getElem_take]
          rw [← List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem _ _ (by omega), hqe]
        have := (List.Nodup.getElem_inj_iff hA.modEdges_nodup).mp htk
        omega
    have hlt_m : (ps.map Prod.fst).length < m := nodup_lt_length_lt hnd hmem he_lt hnot
    dsimp only
    rw [extractPass2]
    have hps_eq : extractPass2 α β A.modEdges A.ovPhi init j = ps := rfl
    have he_eq : A.modEdges.getD j 0 = e := rfl
    rw [hps_eq, he_eq]
    by_cases hcα : A.ovPhi.getD e 0 - 1 = α
    · rw [ite_eq_left hcα]
      simp only [List.map_append, List.map_cons, List.map_nil]
      have hcol_α : χ_view ⟨e, he_lt⟩ = some α := by
        cases hv : χ_view ⟨e, he_lt⟩ with
        | none => rw [hv, optColorWord_none] at hchi_word; omega
        | some cv => rw [hv, optColorWord_some] at hchi_word; congr 1; omega
      refine ⟨by simp at hlt_m ⊢; omega, nodup_snoc' hnd hnot, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hmem x hx1
        · simp only [List.mem_singleton] at hx2; subst hx2; exact he_lt
      · intro t ht
        simp only [List.length_append, List.length_singleton] at ht
        by_cases ht1 : t < (ps.map Prod.fst).length
        · have htB : t < (ps.map Prod.snd).length := by simp at ht1 ⊢; exact ht1
          simp only [getD_append_left' htB, getD_append_left' ht1]
          exact hcol t ht1
        · have hte : t = (ps.map Prod.fst).length := by omega
          subst hte
          have hb_get : (ps.map Prod.snd ++ [0]).getD (ps.map Prod.fst).length 0 = 0 := by
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]; simp
          have he_get : (ps.map Prod.fst ++ [e]).getD (ps.map Prod.fst).length 0 = e := by
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]; simp
          simp only [hb_get, he_get]
          exact ⟨by omega, he_lt, by simpa [colorOfBit] using hcol_α⟩
      · intro x hx
        obtain ⟨t, ht, hte⟩ := hkeep x hx
        refine ⟨t, by simp [List.length_map] at ht ⊢; omega, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [List.length_map] at ht ⊢; omega),
          List.getElem_append_left ht, ← List.getD_eq_getElem _ _ ht]
        exact hte
      · intro q hq heq hcolq
        by_cases hqj : q < j
        · obtain ⟨t, ht, hte⟩ := hcov q hqj heq hcolq
          refine ⟨t, by simp [List.length_map] at ht ⊢; omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [List.length_map] at ht ⊢; omega),
            List.getElem_append_left ht, ← List.getD_eq_getElem _ _ ht]
          exact hte
        · have hq_eq : q = j := by omega
          subst hq_eq
          refine ⟨(ps.map Prod.fst).length, by simp, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]; simp [e]
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases hsrc x hx1 with h0 | ⟨q, hq, hqe⟩
          · exact Or.inl h0
          · exact Or.inr ⟨q, by omega, hqe⟩
        · simp only [List.mem_singleton] at hx2; subst hx2; exact Or.inr ⟨j, by omega, rfl⟩
    · rw [ite_eq_right hcα]
      by_cases hcβ : A.ovPhi.getD e 0 - 1 = β
      · rw [ite_eq_left hcβ]
        simp only [List.map_append, List.map_cons, List.map_nil]
        have hcol_β : χ_view ⟨e, he_lt⟩ = some β := by
          cases hv : χ_view ⟨e, he_lt⟩ with
          | none => rw [hv, optColorWord_none] at hchi_word; omega
          | some cv => rw [hv, optColorWord_some] at hchi_word; congr 1; omega
        refine ⟨by simp at hlt_m ⊢; omega, nodup_snoc' hnd hnot, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hmem x hx1
          · simp only [List.mem_singleton] at hx2; subst hx2; exact he_lt
        · intro t ht
          simp only [List.length_append, List.length_singleton] at ht
          by_cases ht1 : t < (ps.map Prod.fst).length
          · have htB : t < (ps.map Prod.snd).length := by simp at ht1 ⊢; exact ht1
            simp only [getD_append_left' htB, getD_append_left' ht1]
            exact hcol t ht1
          · have hte : t = (ps.map Prod.fst).length := by omega
            subst hte
            have hb_get : (ps.map Prod.snd ++ [1]).getD (ps.map Prod.fst).length 0 = 1 := by
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]; simp
            have he_get : (ps.map Prod.fst ++ [e]).getD (ps.map Prod.fst).length 0 = e := by
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]; simp
            simp only [hb_get, he_get]
            exact ⟨by omega, he_lt, by simpa [colorOfBit] using hcol_β⟩
        · intro x hx
          obtain ⟨t, ht, hte⟩ := hkeep x hx
          refine ⟨t, by simp [List.length_map] at ht ⊢; omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [List.length_map] at ht ⊢; omega),
            List.getElem_append_left ht, ← List.getD_eq_getElem _ _ ht]
          exact hte
        · intro q hq heq hcolq
          by_cases hqj : q < j
          · obtain ⟨t, ht, hte⟩ := hcov q hqj heq hcolq
            refine ⟨t, by simp [List.length_map] at ht ⊢; omega, ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp [List.length_map] at ht ⊢; omega),
              List.getElem_append_left ht, ← List.getD_eq_getElem _ _ ht]
            exact hte
          · have hq_eq : q = j := by omega
            subst hq_eq
            refine ⟨(ps.map Prod.fst).length, by simp, ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]; simp [e]
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · rcases hsrc x hx1 with h0 | ⟨q, hq, hqe⟩
            · exact Or.inl h0
            · exact Or.inr ⟨q, by omega, hqe⟩
          · simp only [List.mem_singleton] at hx2; subst hx2; exact Or.inr ⟨j, by omega, rfl⟩
      · rw [ite_eq_right hcβ]
        refine ⟨hlen, hnd, hmem, hcol, hkeep, ?_, ?_⟩
        · intro q hq heq hcolq
          by_cases hqj : q < j
          · exact hcov q hqj heq hcolq
          · have hq_eq : q = j := by omega
            subst hq_eq
            rcases hcolq with h1 | h2
            · rw [h1, optColorWord_some] at hchi_word; exact absurd hchi_word hcα
            · rw [h2, optColorWord_some] at hchi_word; exact absurd hchi_word hcβ
        · intro x hx
          rcases hsrc x hx with h0 | ⟨q, hq, hqe⟩
          · exact Or.inl h0
          · exact Or.inr ⟨q, by omega, hqe⟩

theorem alg1ForViewExtractAB_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ForViewExtractAB) :
    Meets w p f (alg1ForViewExtractABSpec.withCost fun D _ =>
      65 * (D.baseABL.length + D.numSets) + 100) := by
  sep_enter D with huniv hα hβ hαβ hBase
  set vcfg := D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ
  sep_words
  sep_apply (bipView_eq vh vcfg D.G D.χ_base D.χ_view D.missL0 D.numSets).le
  have hA := ‹BipViewInv vcfg D.G D.χ_base D.χ_view D.missL0 D.numSets _›
  have hbundle :
      (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
      (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
      (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
      (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
      (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
      (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
      (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
      (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
      Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
      Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
      Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
      Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
      Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert =
      viewExtractRest vh vcfg A * (vh + 4 ↦ A.numModEdges) * (vh + 8 ↦ vcfg.ovPhiBase) *
        (vh + 9 ↦ vcfg.modEdgesBase) *
        Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges := by
    unfold viewExtractRest; ac_rfl
  have hbundle_back :
      viewExtractRest vh vcfg A * (vh + 4 ↦ A.numModEdges) * (vh + 8 ↦ vcfg.ovPhiBase) *
        (vh + 9 ↦ vcfg.modEdgesBase) *
        Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges ≤
      $ (-(bipViewPot vcfg D.G D.χ_view D.missL0 A : ℤ)) *
        bipView vh vcfg D.G D.χ_base D.χ_view D.missL0 D.numSets * Assn.gc := by
    rw [← hbundle]
    exact bipView_intro_nocred (vh := vh) hA
  sep_apply hbundle.le
  sep_step; sep_step; sep_step; sep_step
  have hovL : A.ovPhi.length = D.cfg.m := hA.ovPhi_len
  have hmeL : A.modEdges.length = vcfg.cap := hA.modEdges_len
  have hnMod_le : A.numModEdges ≤ D.numSets := hA.numModEdges_le
  have hnumSets_le : D.numSets ≤ vcfg.cap := hA.numSets_le
  have hp1_all := extractPass1_props (vcfg := D.vcfg) hA hBase
  let P1 : ℕ → List (ℕ × ℕ) := extractPass1 D.kBaseA D.baseABL A.ovPhi
  have hinitE : Assn.free eIds (D.cfg.m + 1) =
      Assn.list eIds ((P1 0).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P1 0).length) 0) := by
    simp [P1, extractPass1, Assn.free]
  have hinitB : Assn.free bitBase D.cfg.m =
      Assn.list bitBase ((P1 0).map Prod.snd ++ List.replicate (D.cfg.m - (P1 0).length) 0) := by
    simp [P1, extractPass1, Assn.free]
  sep_apply hinitE.le
  sep_apply hinitB.le
  -- Pass 1: scan `baseAB[0 .. kBaseAB - 1]`.
  sep_for (fun i (s : ℕ × ℕ) =>
    (⟨[vh, baseAB, D.kBaseA, D.baseABL.length, D.α, D.β, eIds, bitBase,
      A.numModEdges, vcfg.ovPhiBase, vcfg.modEdgesBase, (P1 i).length, i, s.1, s.2, 0, 0],
     i ≤ D.baseABL.length,
     50 * (D.baseABL.length - i) + 65 * D.numSets + 50 +
       bipViewPot vcfg D.G D.χ_view D.missL0 A,
     [viewExtractRest vh vcfg A, (vh + 4 ↦ A.numModEdges), (vh + 8 ↦ vcfg.ovPhiBase),
      (vh + 9 ↦ vcfg.modEdgesBase),
      Assn.list vcfg.ovPhiBase A.ovPhi, Assn.list vcfg.modEdgesBase A.modEdges,
      Assn.list baseAB D.baseABL,
      Assn.list eIds ((P1 i).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P1 i).length) 0),
      Assn.list bitBase ((P1 i).map Prod.snd ++ List.replicate (D.cfg.m - (P1 i).length) 0)]⟩ : SInv))
    with ⟨e_cur, ov_cur⟩
  · have he_lt : D.baseABL[i]'hhi < D.cfg.m := by
      have := hBase.mem_lt hhi; rwa [List.getD_eq_getElem _ _ hhi] at this
    have hp1_i := hp1_all i (by omega)
    have hp1_s := hp1_all (i + 1) (by omega)
    have he_getD : D.baseABL.getD i 0 = D.baseABL[i]'hhi := List.getD_eq_getElem _ _ hhi
    have hov_getD : A.ovPhi.getD (D.baseABL[i]'hhi) 0 = A.ovPhi[D.baseABL[i]'hhi]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    sep_step; sep_step; sep_step
    · -- `ov == 0`
      have hov0 : A.ovPhi.getD (D.baseABL.getD i 0) 0 = 0 := by
        rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond
      have hP1_step : P1 (i + 1) = P1 i ++ [(D.baseABL[i]'hhi, if i < D.kBaseA then 0 else 1)] := by
        dsimp only [P1]; rw [extractPass1]; rw [ite_eq_left hov0, he_getD]
      have hlen_lt : (P1 i).length < D.cfg.m := by
        have h1 : (P1 (i + 1)).length ≤ D.cfg.m := by simpa [P1] using hp1_s.1
        rw [hP1_step, List.length_append, List.length_singleton] at h1; omega
      have hsetE : ((P1 i).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P1 i).length) 0).set
          (P1 i).length (D.baseABL[i]'hhi) =
          (P1 (i + 1)).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P1 (i + 1)).length) 0 := by
        rw [hP1_step, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
        simpa [List.length_map] using set_append_replicate (L := (P1 i).map Prod.fst)
          (N := D.cfg.m + 1) (x := D.baseABL[i]'hhi) (by simp; omega)
      sep_step; sep_step
      · have hsetB0 : ((P1 i).map Prod.snd ++ List.replicate (D.cfg.m - (P1 i).length) 0).set
            (P1 i).length 0 =
            (P1 (i + 1)).map Prod.snd ++ List.replicate (D.cfg.m - (P1 (i + 1)).length) 0 := by
          rw [hP1_step, ite_eq_left hcond_1, List.map_append, List.map_cons, List.map_nil,
            List.length_append, List.length_singleton]
          simpa [List.length_map] using set_append_replicate (L := (P1 i).map Prod.snd)
            (N := D.cfg.m) (x := 0) (by simp; omega)
        sep_run
      · have hsetB1 : ((P1 i).map Prod.snd ++ List.replicate (D.cfg.m - (P1 i).length) 0).set
            (P1 i).length 1 =
            (P1 (i + 1)).map Prod.snd ++ List.replicate (D.cfg.m - (P1 (i + 1)).length) 0 := by
          rw [hP1_step, ite_eq_right (by omega : ¬ i < D.kBaseA), List.map_append, List.map_cons,
            List.map_nil, List.length_append, List.length_singleton]
          simpa [List.length_map] using set_append_replicate (L := (P1 i).map Prod.snd)
            (N := D.cfg.m) (x := 1) (by simp; omega)
        sep_run
    · -- `ov ≠ 0`
      have hov_nz : A.ovPhi.getD (D.baseABL.getD i 0) 0 ≠ 0 := by
        rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond
      have hP1_step : P1 (i + 1) = P1 i := by
        dsimp only [P1]; rw [extractPass1]; rw [ite_eq_right hov_nz]
      sep_run
  · -- Pass 2: scan `modEdges[0 .. A.numModEdges - 1]`.
    have hp1_end := hp1_all D.baseABL.length le_rfl
    let init := P1 D.baseABL.length
    have hp2_all := extractPass2_props (vcfg := D.vcfg) hα hβ hA hp1_end.2.1 hp1_end.2.2.1 hp1_end.2.2.2.1
    let P2 : ℕ → List (ℕ × ℕ) := extractPass2 D.α D.β A.modEdges A.ovPhi init
    have hP2_0 : P2 0 = init := rfl
    sep_for (fun j (s : ℕ × ℕ × ℕ) =>
      (⟨[vh, baseAB, D.kBaseA, D.baseABL.length, D.α, D.β, eIds, bitBase,
        A.numModEdges, vcfg.ovPhiBase, vcfg.modEdgesBase, (P2 j).length, D.baseABL.length,
        s.1, s.2.1, j, s.2.2],
       j ≤ A.numModEdges,
       50 * (A.numModEdges - j) + 25 +
         bipViewPot vcfg D.G D.χ_view D.missL0 A,
       [viewExtractRest vh vcfg A, (vh + 4 ↦ A.numModEdges), (vh + 8 ↦ vcfg.ovPhiBase),
        (vh + 9 ↦ vcfg.modEdgesBase),
        Assn.list vcfg.ovPhiBase A.ovPhi, Assn.list vcfg.modEdgesBase A.modEdges,
        Assn.list baseAB D.baseABL,
        Assn.list eIds ((P2 j).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P2 j).length) 0),
        Assn.list bitBase ((P2 j).map Prod.snd ++ List.replicate (D.cfg.m - (P2 j).length) 0)]⟩ : SInv))
      with ⟨e_cur2, ov_cur2, c_cur2⟩
    · have hact_j := hA.modEdges_active j hhi
      have he_getD : A.modEdges.getD j 0 = A.modEdges[j]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      have he_lt : A.modEdges[j]'(by wr_omega) < D.cfg.m := by rw [← he_getD]; exact hact_j.1
      have hov_getD : A.ovPhi.getD (A.modEdges[j]'(by wr_omega)) 0 =
          A.ovPhi[A.modEdges[j]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hov_pos : 0 < A.ovPhi[A.modEdges[j]'(by wr_omega)]'(by wr_omega) := by
        rw [← hov_getD, ← he_getD]; exact hact_j.2
      have hp2_s := hp2_all (j + 1) (by omega)
      sep_step; sep_step; sep_step; sep_step
      · -- `c == α`
        have hcα : A.ovPhi.getD (A.modEdges.getD j 0) 0 - 1 = D.α := by
          rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond
        have hP2_step : P2 (j + 1) = P2 j ++ [(A.modEdges[j]'(by wr_omega), 0)] := by
          dsimp only [P2]; rw [extractPass2]; rw [ite_eq_left hcα, he_getD]
        have hlen_lt : (P2 j).length < D.cfg.m := by
          have h1 : (P2 (j + 1)).length ≤ D.cfg.m := by simpa [P2] using hp2_s.1
          rw [hP2_step, List.length_append, List.length_singleton] at h1; omega
        have hsetE : ((P2 j).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P2 j).length) 0).set
            (P2 j).length (A.modEdges[j]'(by wr_omega)) =
            (P2 (j + 1)).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P2 (j + 1)).length) 0 := by
          rw [hP2_step, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
          simpa [List.length_map] using set_append_replicate (L := (P2 j).map Prod.fst)
            (N := D.cfg.m + 1) (x := A.modEdges[j]'(by wr_omega)) (by simp; omega)
        have hsetB0 : ((P2 j).map Prod.snd ++ List.replicate (D.cfg.m - (P2 j).length) 0).set
            (P2 j).length 0 =
            (P2 (j + 1)).map Prod.snd ++ List.replicate (D.cfg.m - (P2 (j + 1)).length) 0 := by
          rw [hP2_step, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
          simpa [List.length_map] using set_append_replicate (L := (P2 j).map Prod.snd)
            (N := D.cfg.m) (x := 0) (by simp; omega)
        sep_run
      · sep_step
        · -- `c == β`
          have hcα : A.ovPhi.getD (A.modEdges.getD j 0) 0 - 1 ≠ D.α := by
            rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond
          have hcβ : A.ovPhi.getD (A.modEdges.getD j 0) 0 - 1 = D.β := by
            rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond_1
          have hP2_step : P2 (j + 1) = P2 j ++ [(A.modEdges[j]'(by wr_omega), 1)] := by
            dsimp only [P2]; rw [extractPass2]
            rw [ite_eq_right hcα, ite_eq_left hcβ, he_getD]
          have hlen_lt : (P2 j).length < D.cfg.m := by
            have h1 : (P2 (j + 1)).length ≤ D.cfg.m := by simpa [P2] using hp2_s.1
            rw [hP2_step, List.length_append, List.length_singleton] at h1; omega
          have hsetE : ((P2 j).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P2 j).length) 0).set
              (P2 j).length (A.modEdges[j]'(by wr_omega)) =
              (P2 (j + 1)).map Prod.fst ++ List.replicate (D.cfg.m + 1 - (P2 (j + 1)).length) 0 := by
            rw [hP2_step, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
            simpa [List.length_map] using set_append_replicate (L := (P2 j).map Prod.fst)
              (N := D.cfg.m + 1) (x := A.modEdges[j]'(by wr_omega)) (by simp; omega)
          have hsetB1 : ((P2 j).map Prod.snd ++ List.replicate (D.cfg.m - (P2 j).length) 0).set
              (P2 j).length 1 =
              (P2 (j + 1)).map Prod.snd ++ List.replicate (D.cfg.m - (P2 (j + 1)).length) 0 := by
            rw [hP2_step, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
            simpa [List.length_map] using set_append_replicate (L := (P2 j).map Prod.snd)
              (N := D.cfg.m) (x := 1) (by simp; omega)
          sep_run
        · -- neither `α` nor `β`
          have hcα : A.ovPhi.getD (A.modEdges.getD j 0) 0 - 1 ≠ D.α := by
            rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond
          have hcβ : A.ovPhi.getD (A.modEdges.getD j 0) 0 - 1 ≠ D.β := by
            rw [he_getD, hov_getD]; subst he; rw [← hov]; exact hcond_1
          have hP2_step : P2 (j + 1) = P2 j := by
            dsimp only [P2]; rw [extractPass2]
            rw [ite_eq_right hcα, ite_eq_right hcβ]
          sep_run
    · -- Post-Pass 2: conclude!
      obtain ⟨hlen2, hnd2, hmem2, hcol2, hkeep2, hcov2, _⟩ := hp2_all A.numModEdges le_rfl
      set e2 := (P2 A.numModEdges).map Prod.fst
      set b2 := (P2 A.numModEdges).map Prod.snd
      have hsurj : ∀ e : Fin D.cfg.m, D.χ_view e = some D.α ∨ D.χ_view e = some D.β →
          ∃ t < e2.length, e2.getD t 0 = e.1 := by
        intro e hcol
        by_cases hov0 : A.ovPhi.getD e.1 0 = 0
        · have hbase_col : D.χ_base e = some D.α ∨ D.χ_base e = some D.β := by
            rwa [← (hA.ovPhi_eq e).1 hov0]
          have hmem_p1 : e.1 ∈ init.map Prod.fst := by
            rcases hbase_col with h1 | h2
            · obtain ⟨q, hq, hqe⟩ := hBase.alpha_surj e h1
              obtain ⟨t, ht, hte⟩ := hp1_end.2.2.2.2.1 q (lt_of_lt_of_le hq hBase.kBaseA_le) (by rwa [hqe])
              rw [← hqe, ← hte, List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
            · obtain ⟨q, _, hqb, hqe⟩ := hBase.beta_surj e h2
              obtain ⟨t, ht, hte⟩ := hp1_end.2.2.2.2.1 q hqb (by rwa [hqe])
              rw [← hqe, ← hte, List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
          exact hkeep2 e.1 hmem_p1
        · have hmem_tk := hA.modEdges_complete e.1 e.2 (by omega)
          obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hmem_tk
          have hq_lt : q < A.numModEdges := by simp only [List.length_take, hmeL] at hq; omega
          have hget_q : A.modEdges.getD q 0 = e.1 := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]
            simpa only [List.getElem_take] using hqe
          rw [← hget_q]
          refine hcov2 q hq_lt (by rw [hget_q]; exact e.2) ?_
          have hfin : (⟨A.modEdges.getD q 0, by rw [hget_q]; exact e.2⟩ : Fin D.cfg.m) = e :=
            Fin.ext hget_q
          rwa [hfin]
      have hkAB_eq : e2.length = D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β :=
        ab_list_length_eq_colorCount huniv hαβ hnd2 hcol2 hsurj
      have hlen_e2 : e2.length = (P2 A.numModEdges).length := List.length_map _
      have hlen_b2 : b2.length = (P2 A.numModEdges).length := List.length_map _
      have hsplitE : Assn.list eIds (e2 ++ List.replicate (D.cfg.m + 1 - (P2 A.numModEdges).length) 0) =
          Assn.list eIds e2 * Assn.free (eIds + (P2 A.numModEdges).length) (D.cfg.m + 1 - (P2 A.numModEdges).length) := by
        rw [Assn.list_append, hlen_e2]; rfl
      have hsplitB : Assn.list bitBase (b2 ++ List.replicate (D.cfg.m - (P2 A.numModEdges).length) 0) =
          Assn.list bitBase b2 * Assn.free (bitBase + (P2 A.numModEdges).length) (D.cfg.m - (P2 A.numModEdges).length) := by
        rw [Assn.list_append, hlen_b2]; rfl
      sep_apply hsplitE.le
      sep_apply hsplitB.le
      sep_apply hbundle_back
      sep_run
      · rw [← hlen_e2]; exact hcol2
      · rw [← hlen_e2]; exact hsurj

/-! ### 2. `alg1ForCopyPhi`: append `phiBase[0..kPhi-1]` into `eIds[kAB..kAB+kPhi-1]` -/

/-- Copy `phiBase[0 .. kPhi - 1]` into `eIds[kAB .. kAB + kPhi - 1]`. -/
wram_def alg1ForCopyPhi (phiBase, kPhi, eIds, kAB) {
  for i in 0 .. kPhi {
    e := mem[phiBase + i]
    mem[eIds + (kAB + i)] := e
  }
  return 0
}

/-- Specification of `alg1ForCopyPhi`. -/
def alg1ForCopyPhiSpec : Spec (List ℕ × ℕ) where
  pre := fun (phiL, kAB) args => ⨆ (phiBase : ℕ) (eIds : ℕ),
    ⌜args = [phiBase, phiL.length, eIds, kAB]⌝ *
    Assn.list phiBase phiL *
    Assn.free (eIds + kAB) phiL.length
  post := fun (phiL, kAB) args v => ⨆ (phiBase : ℕ) (eIds : ℕ),
    ⌜args = [phiBase, phiL.length, eIds, kAB] ∧ v = 0⌝ *
    Assn.list phiBase phiL *
    Assn.list (eIds + kAB) phiL

theorem alg1ForCopyPhi_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ForCopyPhi) :
    Meets w p f (alg1ForCopyPhiSpec.withCost fun x _ => 30 * x.1.length + 25) := by
  sep_enter ⟨phiL, kAB⟩
  sep_words
  have hinit : Assn.free (eIds + kAB) phiL.length =
      Assn.list (eIds + kAB) (phiL.take 0 ++ List.replicate (phiL.length - 0) 0) := by
    simp [Assn.free]
  sep_apply hinit.le
  sep_for (fun i (e_cur : ℕ) =>
    (⟨[phiBase, phiL.length, eIds, kAB, i, e_cur], i ≤ phiL.length,
     20 * (phiL.length - i) + 10,
     [Assn.list phiBase phiL,
      Assn.list (eIds + kAB) (phiL.take i ++ List.replicate (phiL.length - i) 0)]⟩ : SInv))
    with e_cur
  · have haddr : eIds + (kAB + i) = (eIds + kAB) + i := by omega
    have hset : (phiL.take i ++ List.replicate (phiL.length - i) 0).set i (phiL[i]'hhi) =
        phiL.take (i + 1) ++ List.replicate (phiL.length - (i + 1)) 0 := by
      refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
      have htL : t < phiL.length := by simp at ht; omega
      by_cases hti : t = i
      · subst hti
        rw [List.getElem_set_self, List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_set_ne (Ne.symm hti)]
        by_cases hlt : t < i
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp
    sep_run
  · have hfin : phiL.take phiL.length ++ List.replicate (phiL.length - phiL.length) 0 = phiL := by
      simp
    rw [hfin]
    sep_run

/-! ### 3. `alg1ForFillEnds` on `bipBaseFrozen` -/

/-- Specification of `alg1ForFillEnds` on `bipBaseFrozen`. -/
def alg1ForFillEndsFrozenSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × List ℕ) where
  pre := fun ⟨cfg, G, χ, missL0, eList⟩ args => ⨆ (bh : ℕ) (eIds : ℕ) (euBase : ℕ) (evBase : ℕ),
    ⌜args = [bh, eIds, eList.length, euBase, evBase] ∧
      (∀ e ∈ eList, e < cfg.m)⌝ *
    bipBaseFrozen bh cfg G χ missL0 *
    Assn.list eIds eList *
    Assn.free euBase eList.length *
    Assn.free evBase eList.length
  post := fun ⟨cfg, G, χ, missL0, eList⟩ args v =>
    ⨆ (bh : ℕ) (eIds : ℕ) (euBase : ℕ) (evBase : ℕ) (eu : List ℕ) (ev : List ℕ),
      ⌜args = [bh, eIds, eList.length, euBase, evBase] ∧ v = 0 ∧
        eu.length = eList.length ∧ ev.length = eList.length ∧
        (∀ i < eList.length, ∃ hu : eu.getD i 0 < cfg.n, ∃ hv : ev.getD i 0 < cfg.n,
          ∃ he : eList.getD i 0 < cfg.m,
            G.ends ⟨eList.getD i 0, he⟩ = s(⟨eu.getD i 0, hu⟩, ⟨ev.getD i 0, hv⟩))⌝ *
      bipBaseFrozen bh cfg G χ missL0 *
      Assn.list eIds eList *
      Assn.list euBase eu *
      Assn.list evBase ev

/-- Opaque frame of the untouched cells of `bipBaseFrozen` during `alg1ForFillEnds`. -/
private def baseFillRest (bh : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ)
    (basePhi baseInc ccHead ccPrev ccNext : List ℕ) : Assn :=
  (bh ↦ cfg.n) * (bh + 1 ↦ cfg.m) * (bh + 2 ↦ cfg.Δ) *
  (bh + 5 ↦ cfg.phiBase) * (bh + 6 ↦ cfg.incBase) * (bh + 7 ↦ cfg.ccBase) *
  (bh + 8 ↦ cfg.ccHeadBase) * (bh + 9 ↦ cfg.ccPrevBase) * (bh + 10 ↦ cfg.ccNextBase) *
  (bh + 11 ↦ cfg.vsH) *
  Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
  colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
  Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
  Assn.list cfg.ccNextBase ccNext *
  vsetsFrozen cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0

theorem alg1ForFillEndsFrozen_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ForFillEnds) :
    Meets w p f (alg1ForFillEndsFrozenSpec.withCost fun x _ => 45 * x.2.2.2.2.length + 40) := by
  sep_enter ⟨cfg, G, χ, missL0, eList⟩ with heLt
  sep_words
  sep_apply (bipBaseFrozen_eq bh cfg G χ missL0).le
  have hB := ‹BipBaseInv cfg G χ _ _ _ _ _ _ _ _›
  have hbundle :
      (bh ↦ cfg.n) * (bh + 1 ↦ cfg.m) * (bh + 2 ↦ cfg.Δ) *
      (bh + 3 ↦ cfg.uBase) * (bh + 4 ↦ cfg.vBase) *
      (bh + 5 ↦ cfg.phiBase) * (bh + 6 ↦ cfg.incBase) * (bh + 7 ↦ cfg.ccBase) *
      (bh + 8 ↦ cfg.ccHeadBase) * (bh + 9 ↦ cfg.ccPrevBase) * (bh + 10 ↦ cfg.ccNextBase) *
      (bh + 11 ↦ cfg.vsH) *
      Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
      Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
      colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
      Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
      Assn.list cfg.ccNextBase ccNext *
      vsetsFrozen cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0 =
      baseFillRest bh cfg G χ missL0 basePhi baseInc ccHead ccPrev ccNext *
        (bh + 3 ↦ cfg.uBase) * (bh + 4 ↦ cfg.vBase) *
        Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr := by
    unfold baseFillRest; ac_rfl
  have hbundle_back :
      baseFillRest bh cfg G χ missL0 basePhi baseInc ccHead ccPrev ccNext *
        (bh + 3 ↦ cfg.uBase) * (bh + 4 ↦ cfg.vBase) *
        Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr ≤
      bipBaseFrozen bh cfg G χ missL0 * Assn.gc := by
    rw [← hbundle]
    exact bipBaseFrozen_intro (h := bh) (missL0 := missL0) hB
  sep_apply hbundle.le
  sep_step; sep_step
  have huL : uArr.length = cfg.m := hB.graphRep.uArr_len
  have hvL : vArr.length = cfg.m := hB.graphRep.vArr_len
  let euT : List ℕ := eList.map fun e => uArr.getD e 0
  let evT : List ℕ := eList.map fun e => vArr.getD e 0
  have heuT_len : euT.length = eList.length := List.length_map _
  have hevT_len : evT.length = eList.length := List.length_map _
  have hinitU : Assn.free euBase eList.length =
      Assn.list euBase (euT.take 0 ++ List.replicate (eList.length - 0) 0) := by simp [Assn.free]
  have hinitV : Assn.free evBase eList.length =
      Assn.list evBase (evT.take 0 ++ List.replicate (eList.length - 0) 0) := by simp [Assn.free]
  sep_apply hinitU.le
  sep_apply hinitV.le
  sep_for (fun i (e_cur : ℕ) =>
    (⟨[bh, eIds, eList.length, euBase, evBase, cfg.uBase, cfg.vBase, i, e_cur],
     i ≤ eList.length,
     35 * (eList.length - i) + 15,
     [baseFillRest bh cfg G χ missL0 basePhi baseInc ccHead ccPrev ccNext,
      (bh + 3 ↦ cfg.uBase), (bh + 4 ↦ cfg.vBase),
      Assn.list cfg.uBase uArr, Assn.list cfg.vBase vArr,
      Assn.list eIds eList,
      Assn.list euBase (euT.take i ++ List.replicate (eList.length - i) 0),
      Assn.list evBase (evT.take i ++ List.replicate (eList.length - i) 0)]⟩ : SInv))
    with e_cur
  · have he_lt : eList[i]'hhi < cfg.m := heLt _ (List.getElem_mem hhi)
    have hsetU : (euT.take i ++ List.replicate (eList.length - i) 0).set i (uArr[eList[i]'hhi]'(by omega)) =
        euT.take (i + 1) ++ List.replicate (eList.length - (i + 1)) 0 := by
      refine List.ext_getElem (by simp [heuT_len]; omega) fun t ht _ => ?_
      have htL : t < eList.length := by simp [heuT_len] at ht; omega
      by_cases hti : t = i
      · subst hti
        rw [List.getElem_set_self, List.getElem_append_left (by simp [heuT_len]; omega),
          List.getElem_take]
        simp only [euT, List.getElem_map]
        rw [List.getD_eq_getElem _ _ (by omega)]
      · rw [List.getElem_set_ne (Ne.symm hti)]
        by_cases hlt : t < i
        · rw [List.getElem_append_left (by simp [heuT_len]; omega),
            List.getElem_append_left (by simp [heuT_len]; omega),
            List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp [heuT_len]; omega),
            List.getElem_append_right (by simp [heuT_len]; omega)]
          simp
    have hsetV : (evT.take i ++ List.replicate (eList.length - i) 0).set i (vArr[eList[i]'hhi]'(by omega)) =
        evT.take (i + 1) ++ List.replicate (eList.length - (i + 1)) 0 := by
      refine List.ext_getElem (by simp [hevT_len]; omega) fun t ht _ => ?_
      have htL : t < eList.length := by simp [hevT_len] at ht; omega
      by_cases hti : t = i
      · subst hti
        rw [List.getElem_set_self, List.getElem_append_left (by simp [hevT_len]; omega),
          List.getElem_take]
        simp only [evT, List.getElem_map]
        rw [List.getD_eq_getElem _ _ (by omega)]
      · rw [List.getElem_set_ne (Ne.symm hti)]
        by_cases hlt : t < i
        · rw [List.getElem_append_left (by simp [hevT_len]; omega),
            List.getElem_append_left (by simp [hevT_len]; omega),
            List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp [hevT_len]; omega),
            List.getElem_append_right (by simp [hevT_len]; omega)]
          simp
    sep_run
  · have hfinU : euT.take eList.length ++ List.replicate (eList.length - eList.length) 0 = euT := by
      simp [heuT_len]
    have hfinV : evT.take eList.length ++ List.replicate (eList.length - eList.length) 0 = evT := by
      simp [hevT_len]
    rw [hfinU, hfinV]
    sep_apply hbundle_back
    sep_run
    intro i hi
    have he_lt : eList.getD i 0 < cfg.m := by
      rw [List.getD_eq_getElem _ _ hi]; exact heLt _ (List.getElem_mem hi)
    have h1 := hB.graphRep.ends_eq ⟨eList.getD i 0, he_lt⟩
    have hu_eq : euT.getD i 0 = uArr.getD (eList.getD i 0) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]; simp [euT]
    have hv_eq : evT.getD i 0 = vArr.getD (eList.getD i 0) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]; simp [evT]
    rw [hu_eq, hv_eq]
    exact ⟨h1.1, h1.2.1, he_lt, h1.2.2⟩

end Sec3

end Vizing
