module

public import Vizing.ColorUFans.SeqInterface
public import Vizing.ColorUFans.PrimeBadPhi

/-!
# Transporting Section 8's `[Fintype V]` theorems to `EdgeGraph ℕ ℕ`

The Section 9 data structures (`Vizing/DS9/`) represent graphs as `G : EdgeGraph ℕ ℕ` with all edge
endpoints in `{0, …, n - 1}`, while `Vizing.EdgeGraph.lemma_8_5`, `lemma_8_5_multi`, and
`colorUFansSeq_step_specK` require `[Fintype V]`. This file constructs the canonical restriction
`natGraphToFin G n hn hends : EdgeGraph (Fin n) ℕ` and proves exact preservation of missing colors,
maximal alternating paths, `PrimeInvK`, and `primeStepSucceedsK`, yielding:

* `lemma_8_5_multi_nat`: Lemma 8.5 for any `G : EdgeGraph ℕ ℕ` with endpoints `< n`,
  `∀ v < n, G.deg v ≤ Δ`, and `κ ≤ 2 * Δ`.
* `lemma_8_5_nat`: Lemma 8.5 for `κ = Δ + 1` on any `G : EdgeGraph ℕ ℕ` with endpoints `< n`.
-/

@[expose] public section

namespace Vizing.Sec8Prog

open Vizing.EdgeGraph

/-! ### Restriction of `EdgeGraph ℕ ℕ` to `Fin n` -/

/-- Map a natural vertex into `Fin n`, defaulting out-of-range values to `0`. -/
def toFinVert (n : ℕ) (hn : 0 < n) (v : ℕ) : Fin n :=
  if h : v < n then ⟨v, h⟩ else ⟨0, hn⟩

@[simp] theorem toFinVert_val {n : ℕ} {hn : 0 < n} {v : ℕ} (hv : v < n) :
    (toFinVert n hn v).val = v := by
  simp [toFinVert, hv]

/-- Restrict `G : EdgeGraph ℕ ℕ` (whose edges all have endpoints `< n`) to vertex type `Fin n`. -/
def natGraphToFin (G : EdgeGraph ℕ ℕ) (n : ℕ) (hn : 0 < n)
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n) : EdgeGraph (Fin n) ℕ where
  edges := G.edges
  ends e := (G.ends e).map (toFinVert n hn)
  loopless e he := by
    obtain ⟨u, v, huv⟩ : ∃ u v, G.ends e = s(u, v) := by
      cases h : G.ends e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    have hne : u ≠ v := G.ne_of_ends_eq he huv
    have hu : u < n := hends e he u (huv ▸ Sym2.mem_mk_left u v)
    have hv : v < n := hends e he v (huv ▸ Sym2.mem_mk_right u v)
    rw [huv]; change ¬ (s(toFinVert n hn u, toFinVert n hn v)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    intro heq
    exact hne (by have := congrArg Fin.val heq; simpa [hu, hv] using this)

/-- Embed a `UFan (Fin n) ℕ` into `UFan ℕ ℕ` via `Fin.val`. -/
def unliftFan {n : ℕ} (f : UFan (Fin n) ℕ) : UFan ℕ ℕ :=
  ⟨f.center.val, f.leaf₁.val, f.leaf₂.val, f.edge₁, f.edge₂, f.alpha, f.beta⟩

/-- Restrict a `UFan ℕ ℕ` into `UFan (Fin n) ℕ` via `toFinVert`. -/
def liftFan (n : ℕ) (hn : 0 < n) (f : UFan ℕ ℕ) : UFan (Fin n) ℕ :=
  ⟨toFinVert n hn f.center, toFinVert n hn f.leaf₁, toFinVert n hn f.leaf₂,
   f.edge₁, f.edge₂, f.alpha, f.beta⟩

theorem unliftFan_liftFan {n : ℕ} {hn : 0 < n} {f : UFan ℕ ℕ}
    (hu : f.center < n) (hv : f.leaf₁ < n) (hw : f.leaf₂ < n) :
    unliftFan (liftFan n hn f) = f := by
  cases f; simp [unliftFan, liftFan, hu, hv, hw]

theorem unliftFan_injective {n : ℕ} : Function.Injective (unliftFan (n := n)) := by
  intro f₁ f₂ h
  cases f₁; cases f₂
  simp only [unliftFan, UFan.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h4; subst h5; subst h6; subst h7
  congr <;> exact Fin.ext ‹_›

theorem mem_ends_natGraphToFin_iff {G : EdgeGraph ℕ ℕ} {n : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {e : ℕ} (he : e ∈ G.edges) (v : Fin n) :
    v ∈ (natGraphToFin G n hn hends).ends e ↔ v.val ∈ G.ends e := by
  simp only [natGraphToFin, Sym2.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxlt : x < n := hends e he x hx
    simpa [hxlt] using hx
  · intro hv
    exact ⟨v.val, hv, Fin.ext (toFinVert_val v.isLt)⟩

theorem ends_natGraphToFin_eq_iff {G : EdgeGraph ℕ ℕ} {n : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {e : ℕ} (he : e ∈ G.edges) (u v : Fin n) :
    (natGraphToFin G n hn hends).ends e = s(u, v) ↔ G.ends e = s(u.val, v.val) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) := by
    cases h : G.ends e using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  have ha : a < n := hends e he a (hab ▸ Sym2.mem_mk_left a b)
  have hb : b < n := hends e he b (hab ▸ Sym2.mem_mk_right a b)
  change Sym2.map (toFinVert n hn) (G.ends e) = s(u, v) ↔ G.ends e = s(u.val, v.val)
  rw [hab]
  change s(toFinVert n hn a, toFinVert n hn b) = s(u, v) ↔ s(a, b) = s(u.val, v.val)
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Fin.ext_iff,
    toFinVert_val ha, toFinVert_val hb]

theorem deg_natGraphToFin {G : EdgeGraph ℕ ℕ} {n : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} (v : Fin n) :
    (natGraphToFin G n hn hends).deg v = G.deg v.val := by
  unfold EdgeGraph.deg EdgeGraph.incident
  congr 1; ext e
  simp only [Finset.mem_filter]
  refine and_congr_right fun he => mem_ends_natGraphToFin_iff he v

theorem maxDeg_natGraphToFin_le {G : EdgeGraph ℕ ℕ} {n Δ : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} (hdeg : ∀ v < n, G.deg v ≤ Δ) :
    (natGraphToFin G n hn hends).maxDeg ≤ Δ := by
  unfold EdgeGraph.maxDeg
  rw [Finset.sup_le_iff]
  intro v _
  rw [deg_natGraphToFin]
  exact hdeg v.val v.isLt

theorem isPartialColoring_natGraphToFin {G : EdgeGraph ℕ ℕ} {n κ : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {χ : ℕ → Option ℕ} :
    (natGraphToFin G n hn hends).IsPartialColoring κ χ ↔ G.IsPartialColoring κ χ := by
  constructor
  · intro h
    refine ⟨h.1, fun e₁ he₁ e₂ he₂ hne ⟨x, hx₁, hx₂⟩ c hc₁ hc₂ => ?_⟩
    have hxlt : x < n := hends e₁ he₁ x hx₁
    exact h.2 e₁ he₁ e₂ he₂ hne ⟨⟨x, hxlt⟩, (mem_ends_natGraphToFin_iff he₁ _).mpr hx₁,
      (mem_ends_natGraphToFin_iff he₂ _).mpr hx₂⟩ c hc₁ hc₂
  · intro h
    refine ⟨h.1, fun e₁ he₁ e₂ he₂ hne ⟨x, hx₁, hx₂⟩ c hc₁ hc₂ => ?_⟩
    exact h.2 e₁ he₁ e₂ he₂ hne ⟨x.val, (mem_ends_natGraphToFin_iff he₁ x).mp hx₁,
      (mem_ends_natGraphToFin_iff he₂ x).mp hx₂⟩ c hc₁ hc₂

theorem miss_natGraphToFin {G : EdgeGraph ℕ ℕ} {n κ : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {χ : ℕ → Option ℕ} (v : Fin n) :
    (natGraphToFin G n hn hends).miss κ χ v = G.miss κ χ v.val := by
  ext c
  simp only [EdgeGraph.mem_miss]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h e he hv; exact h e he ((mem_ends_natGraphToFin_iff he v).mpr hv)
  · intro h e he hv; exact h e he ((mem_ends_natGraphToFin_iff he v).mp hv)

theorem colorCount_natGraphToFin {G : EdgeGraph ℕ ℕ} {n : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} (χ : ℕ → Option ℕ) (c : ℕ) :
    (natGraphToFin G n hn hends).colorCount χ c = G.colorCount χ c := rfl

theorem isMaxAltPathFrom_natGraphToFin {G : EdgeGraph ℕ ℕ} {n κ a b : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {χ : ℕ → Option ℕ}
    {x y : Fin n} {P : List ℕ} :
    (natGraphToFin G n hn hends).IsMaxAltPathFrom κ χ a b x y P ↔
      G.IsMaxAltPathFrom κ χ a b x.val y.val P := by
  have hpath : (natGraphToFin G n hn hends).IsPathFrom x y P ↔ G.IsPathFrom x.val y.val P := by
    constructor
    · rintro ⟨vs, hw, hh, hl, hnd⟩
      refine ⟨vs.map Fin.val, ⟨by simp [hw.1], fun i hi => ?_⟩, ?_, ?_, hnd.map Fin.val_injective⟩
      · have hs := hw.2 i hi
        refine ⟨hs.1, ?_⟩
        simp only [List.getElem_map]
        exact (ends_natGraphToFin_eq_iff hs.1 _ _).mp hs.2
      · cases vs <;> simp at hh ⊢; exact congrArg Fin.val hh
      · cases vs with
        | nil => simp at hl
        | cons _ _ =>
          rw [List.getLast?_map, hl]; rfl
    · rintro ⟨vs, hw, hh, hl, hnd⟩
      have hvs_lt : ∀ i (hi : i < vs.length), vs[i] < n := by
        intro i hi
        by_cases hP0 : P.length = 0
        · have h1 : vs.length = 1 := by rw [hw.1, hP0]
          have hi0 : i = 0 := by omega
          subst hi0
          have hv0 : vs[0]'hi = x.val := by cases vs with | nil => simp at hi | cons v _ => simpa using hh
          rw [hv0]; exact x.isLt
        · by_cases hiP : i < P.length
          · have hs := hw.2 i hiP
            exact hends P[i] hs.1 vs[i] (hs.2 ▸ Sym2.mem_mk_left _ _)
          · have hs := hw.2 (P.length - 1) (by omega)
            have heq : P.length - 1 + 1 = i := by rw [hw.1] at hi; omega
            have hmem : vs[i]'hi ∈ G.ends P[P.length - 1] := by
              rw [hs.2]; simp only [heq]; exact Sym2.mem_mk_right _ _
            exact hends P[P.length - 1] hs.1 vs[i] hmem
      let vsF : List (Fin n) := vs.map (toFinVert n hn)
      refine ⟨vsF, ⟨by simp [vsF, hw.1], fun i hi => ?_⟩, ?_, ?_, ?_⟩
      · have hs := hw.2 i hi
        refine ⟨hs.1, ?_⟩
        simp only [vsF, List.getElem_map]
        have hi1 : i < vs.length := by rw [hw.1]; omega
        have hi2 : i + 1 < vs.length := by rw [hw.1]; omega
        rw [ends_natGraphToFin_eq_iff hs.1, toFinVert_val (hvs_lt i hi1), toFinVert_val (hvs_lt (i + 1) hi2)]
        exact hs.2
      · cases vs with
        | nil => simp at hh
        | cons v t =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh; simp [vsF, Fin.ext_iff]
      · cases hvs : vs with
        | nil => rw [hvs] at hl; simp at hl
        | cons _ _ =>
          simp only [vsF, List.getLast?_map, hl, Option.map_some, Option.some.injEq,
            Fin.ext_iff, toFinVert_val y.isLt]
      · rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        have hi' : i < vs.length := by simpa [vsF] using hi
        have hj' : j < vs.length := by simpa [vsF] using hj
        simp only [vsF, List.getElem_map] at heq
        have hv := congrArg Fin.val heq
        rw [toFinVert_val (hvs_lt i hi'), toFinVert_val (hvs_lt j hj')] at hv
        have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hv
        have hij : i = j := congrArg Fin.val hfin
        exact Fin.ext hij
  simp only [EdgeGraph.IsMaxAltPathFrom, EdgeGraph.IsAltPathFrom, hpath, miss_natGraphToFin]

theorem maxAltPath_natGraphToFin {G : EdgeGraph ℕ ℕ} {n κ a b : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (ha : a ∈ Finset.Icc 1 κ) (hb : b ∈ Finset.Icc 1 κ)
    (x : Fin n) (hmiss : a ∈ G.miss κ χ x.val ∨ b ∈ G.miss κ χ x.val) :
    (natGraphToFin G n hn hends).maxAltPath κ χ a b x = G.maxAltPath κ χ a b x.val ∧
    ((natGraphToFin G n hn hends).maxAltPathEnd κ χ a b x).val = G.maxAltPathEnd κ χ a b x.val := by
  have hχF : (natGraphToFin G n hn hends).IsPartialColoring κ χ :=
    isPartialColoring_natGraphToFin.mpr hχ
  have hmF : a ∈ (natGraphToFin G n hn hends).miss κ χ x ∨
      b ∈ (natGraphToFin G n hn hends).miss κ χ x := by simpa [miss_natGraphToFin] using hmiss
  have hspecF := (natGraphToFin G n hn hends).maxAltPath_spec hχF ha hb hmF
  have hspecN : G.IsMaxAltPathFrom κ χ a b x.val
      ((natGraphToFin G n hn hends).maxAltPathEnd κ χ a b x).val
      ((natGraphToFin G n hn hends).maxAltPath κ χ a b x) :=
    isMaxAltPathFrom_natGraphToFin.mp hspecF
  have h := G.maxAltPath_eq_of_isMaxAltPathFrom hχ hspecN
  exact ⟨h.1.symm, h.2.symm⟩

theorem isUFan_liftFan_iff {G : EdgeGraph ℕ ℕ} {n κ : ℕ} {hn : 0 < n}
    {hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n} {χ : ℕ → Option ℕ} {f : UFan ℕ ℕ}
    (hu : f.center < n) (hv : f.leaf₁ < n) (hw : f.leaf₂ < n) :
    (natGraphToFin G n hn hends).IsUFan κ χ (liftFan n hn f) ↔ G.IsUFan κ χ f := by
  simp only [EdgeGraph.IsUFan, liftFan, Fin.ext_iff, ne_eq, toFinVert_val hu, toFinVert_val hv,
    toFinVert_val hw, miss_natGraphToFin]
  constructor
  · rintro ⟨h1, h2, h3, h4, he1, hend1, hχ1, he2, hend2, hχ2, hm1, hm2, hm3⟩
    have h1' := (ends_natGraphToFin_eq_iff he1 _ _).mp hend1
    have h2' := (ends_natGraphToFin_eq_iff he2 _ _).mp hend2
    simp only [toFinVert_val hu, toFinVert_val hv, toFinVert_val hw] at h1' h2'
    exact ⟨h1, h2, h3, h4, he1, h1', hχ1, he2, h2', hχ2, hm1, hm2, hm3⟩
  · rintro ⟨h1, h2, h3, h4, he1, hend1, hχ1, he2, hend2, hχ2, hm1, hm2, hm3⟩
    refine ⟨h1, h2, h3, h4, he1, ?_, hχ1, he2, ?_, hχ2, hm1, hm2, hm3⟩
    · rw [ends_natGraphToFin_eq_iff he1]; simpa [hu, hv] using hend1
    · rw [ends_natGraphToFin_eq_iff he2]; simpa [hu, hw] using hend2

theorem isUFan_verts_lt {G : EdgeGraph ℕ ℕ} {n κ : ℕ} {χ : ℕ → Option ℕ} {f : UFan ℕ ℕ}
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n) (hf : G.IsUFan κ χ f) :
    f.center < n ∧ f.leaf₁ < n ∧ f.leaf₂ < n :=
  ⟨hends f.edge₁ hf.2.2.2.2.1 f.center (hf.2.2.2.2.2.1 ▸ Sym2.mem_mk_left _ _),
   hends f.edge₁ hf.2.2.2.2.1 f.leaf₁ (hf.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _),
   hends f.edge₂ hf.2.2.2.2.2.2.2.1 f.leaf₂ (hf.2.2.2.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)⟩

/-- Shared transport of Lemma 8.5 from `natGraphToFin` to `EdgeGraph ℕ ℕ`. -/
private theorem lemma_8_5_nat_of_fin {G : EdgeGraph ℕ ℕ} {n κ lam0 α β : ℕ}
    (hn : 0 < n) (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    {st : PrimeState ℕ ℕ} (hinv : G.PrimeInvK κ α β st)
    (hfin : ∀ (stF : PrimeState (Fin n) ℕ),
      (natGraphToFin G n hn hends).PrimeInvK κ α β stF →
      stF.ufans = st.ufans.image (liftFan n hn) →
      stF.primed = st.primed.image (liftFan n hn) →
      stF.coloring = st.coloring →
      stF.ufans.card ≤ 4 * (stF.ufans.filter fun f =>
        ((natGraphToFin G n hn hends).primeUFansStepK κ lam0 α β stF f).2.1 = true).card) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true).card := by
  obtain ⟨hα, hβ, hαβ, hχ, hU, hΦ, hsmall⟩ := hinv
  let GF := natGraphToFin G n hn hends
  let UF : Finset (UFan (Fin n) ℕ) := st.ufans.image (liftFan n hn)
  let ΦF : Finset (UFan (Fin n) ℕ) := st.primed.image (liftFan n hn)
  let stF : PrimeState (Fin n) ℕ := ⟨st.coloring, UF, ΦF⟩
  have hlift_inj : ∀ f₁ ∈ st.ufans, ∀ f₂ ∈ st.ufans, liftFan n hn f₁ = liftFan n hn f₂ → f₁ = f₂ := by
    intro f₁ h1 f₂ h2 heq
    have hv1 := isUFan_verts_lt hends (hU.isUFan h1)
    have hv2 := isUFan_verts_lt hends (hU.isUFan h2)
    have := congrArg unliftFan heq
    rwa [unliftFan_liftFan hv1.1 hv1.2.1 hv1.2.2, unliftFan_liftFan hv2.1 hv2.2.1 hv2.2.2] at this
  have hU_card : UF.card = st.ufans.card := Finset.card_image_of_injOn fun f₁ h1 f₂ h2 => hlift_inj f₁ h1 f₂ h2
  have hUF_sep : GF.IsSeparableUFans κ st.coloring UF := by
    refine IsSeparableUFans.of_fields ?_ ?_ ?_
    · intro fF hfF
      obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hfF
      have hv := isUFan_verts_lt hends (hU.isUFan hfU)
      exact (isUFan_liftFan_iff hv.1 hv.2.1 hv.2.2).mpr (hU.isUFan hfU)
    · intro f₁ h₁ f₂ h₂ hne
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h₂
      exact hU.disjoint_edges hg₁ hg₂ (fun heq => hne (by rw [heq]))
    · intro x f₁ h₁ f₂ h₂ c hc₁ hc₂
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h₂
      have hv1 := isUFan_verts_lt hends (hU.isUFan hg₁)
      have hv2 := isUFan_verts_lt hends (hU.isUFan hg₂)
      have hcol : ∀ g, g.center < n → g.leaf₁ < n → g.leaf₂ < n →
          (liftFan n hn g).colorAt x = some c → g.colorAt x.val = some c := by
        intro g hu hv hw hc
        unfold UFan.colorAt at hc ⊢
        simp only [liftFan, Fin.ext_iff, toFinVert_val hu, toFinVert_val hv, toFinVert_val hw] at hc
        exact hc
      rw [hU.eq_of_colorAt hg₁ hg₂ (hcol g₁ hv1.1 hv1.2.1 hv1.2.2 hc₁) (hcol g₂ hv2.1 hv2.2.1 hv2.2.2 hc₂)]
  have hΦF_spec : IsPrimedDisjoint α β UF ΦF := by
    refine ⟨Finset.image_subset_image hΦ.1, ?_, ?_⟩
    · intro fF hfF
      obtain ⟨f, hfΦ, rfl⟩ := Finset.mem_image.mp hfF
      exact hΦ.2.1 f hfΦ
    · intro f₁ h₁ f₂ h₂ hne
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h₂
      have hv1 := isUFan_verts_lt hends (hU.isUFan (hΦ.1 hg₁))
      have hv2 := isUFan_verts_lt hends (hU.isUFan (hΦ.1 hg₂))
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hm1 : x.val ∈ g₁.vertices := by
        simp only [UFan.vertices, liftFan, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          toFinVert_val hv1.1, toFinVert_val hv1.2.1, toFinVert_val hv1.2.2] at hx₁ ⊢; exact hx₁
      have hm2 : x.val ∈ g₂.vertices := by
        simp only [UFan.vertices, liftFan, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          toFinVert_val hv2.1, toFinVert_val hv2.2.1, toFinVert_val hv2.2.2] at hx₂ ⊢; exact hx₂
      exact Finset.disjoint_left.mp (hΦ.2.2 g₁ hg₁ g₂ hg₂ fun heq => hne (by rw [heq])) hm1 hm2
  have hinvF : GF.PrimeInvK κ α β stF :=
    ⟨hα, hβ, hαβ, isPartialColoring_natGraphToFin.mpr hχ, hUF_sep, hΦF_spec, hsmall⟩
  have hboundF := hfin stF hinvF rfl rfl rfl
  -- Show `primeStepSucceedsK` agrees on `liftFan n hn f` and `f`.
  have hsucc_iff : ∀ f ∈ st.ufans,
      (GF.primeUFansStepK κ lam0 α β stF (liftFan n hn f)).2.1 = true ↔
        (G.primeUFansStepK κ lam0 α β st f).2.1 = true := by
    intro f hfU
    rw [GF.primeUFansStepK_snd_eq_true_iff, G.primeUFansStepK_snd_eq_true_iff]
    unfold EdgeGraph.primeStepSucceedsK
    have hf := hU.isUFan hfU
    have hv := isUFan_verts_lt hends hf
    have hslot : ∀ i : Fin 3,
        GF.primeSlotPath κ st.coloring α β (liftFan n hn f) i = G.primeSlotPath κ st.coloring α β f i ∧
        (GF.primeSlotEnd κ st.coloring α β (liftFan n hn f) i).val = G.primeSlotEnd κ st.coloring α β f i := by
      intro i
      have hαβ_cases := primeColorPair_cases α β f.alpha f.beta
      have htc_Icc : primeTargetColor α β f i ∈ Finset.Icc 1 κ := by
        rcases primeTargetColor_mem α β f i with h | h <;> rw [h] <;> assumption
      have hsc_miss : ufanSlotColor f i ∈ G.miss κ st.coloring (ufanVertex f i) :=
        ufanSlotColor_mem_miss hf i
      have hsc_Icc : ufanSlotColor f i ∈ Finset.Icc 1 κ :=
        Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hsc_miss).1
      have hvert_val : (ufanVertex (liftFan n hn f) i).val = ufanVertex f i := by
        fin_cases i <;> simp [ufanVertex, liftFan, hv.1, hv.2.1, hv.2.2]
      have htc_eq : primeTargetColor α β (liftFan n hn f) i = primeTargetColor α β f i := by
        fin_cases i <;> rfl
      have hsc_eq : ufanSlotColor (liftFan n hn f) i = ufanSlotColor f i := by
        fin_cases i <;> rfl
      unfold EdgeGraph.primeSlotPath EdgeGraph.primeSlotEnd
      rw [htc_eq, hsc_eq]
      have hmap := maxAltPath_natGraphToFin (n := n) (hn := hn) (hends := hends)
        hχ htc_Icc hsc_Icc (ufanVertex (liftFan n hn f) i) (Or.inr (hvert_val.symm ▸ hsc_miss))
      simpa only [hvert_val] using hmap
    have hcost_eq : GF.primeUFanCost κ st.coloring α β (liftFan n hn f) =
        G.primeUFanCost κ st.coloring α β f := by
      unfold EdgeGraph.primeUFanCost
      rw [(hslot ⟨0, by omega⟩).1, (hslot ⟨1, by omega⟩).1, (hslot ⟨2, by omega⟩).1]
    have hdisj_iff : Disjoint (GF.primeTouchedVertices κ st.coloring α β (liftFan n hn f)) (ufanVertices ΦF) ↔
        Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed) := by
      simp only [Finset.disjoint_left, EdgeGraph.mem_ufanVertices]
      constructor
      · intro h x hx ⟨g, hgΦ, hxg⟩
        have hvg := isUFan_verts_lt hends (hU.isUFan (hΦ.1 hgΦ))
        have hxlt : x < n := by
          simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxg
          rcases hxg with rfl | rfl | rfl <;> [exact hvg.1; exact hvg.2.1; exact hvg.2.2]
        refine h (a := ⟨x, hxlt⟩) ?_ ⟨liftFan n hn g, Finset.mem_image_of_mem _ hgΦ, ?_⟩
        · simp only [EdgeGraph.primeTouchedVertices, Finset.mem_insert, Finset.mem_singleton,
            Fin.ext_iff, (hslot ⟨0, by omega⟩).2, (hslot ⟨1, by omega⟩).2, (hslot ⟨2, by omega⟩).2] at hx ⊢
          simpa only [liftFan, toFinVert_val hv.1, toFinVert_val hv.2.1, toFinVert_val hv.2.2] using hx
        · simp only [UFan.vertices, liftFan, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            toFinVert_val hvg.1, toFinVert_val hvg.2.1, toFinVert_val hvg.2.2] at hxg ⊢
          exact hxg
      · intro h x hx ⟨gF, hgF, hxgF⟩
        obtain ⟨g, hgΦ, rfl⟩ := Finset.mem_image.mp hgF
        have hvg := isUFan_verts_lt hends (hU.isUFan (hΦ.1 hgΦ))
        refine h (a := x.val) ?_ ⟨g, hgΦ, ?_⟩
        · simp only [EdgeGraph.primeTouchedVertices, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · left; simp [liftFan, hv.1]
          · right; left; simp [liftFan, hv.2.1]
          · right; right; left; simp [liftFan, hv.2.2]
          · right; right; right; left; exact (hslot ⟨0, by omega⟩).2
          · right; right; right; right; left; exact (hslot ⟨1, by omega⟩).2
          · right; right; right; right; right; exact (hslot ⟨2, by omega⟩).2
        · simp only [UFan.vertices, liftFan, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            toFinVert_val hvg.1, toFinVert_val hvg.2.1, toFinVert_val hvg.2.2] at hxgF ⊢
          exact hxgF
    change (GF.primeUFanCost κ st.coloring α β (liftFan n hn f) ≤ GF.primeCostCap lam0 ∧
        Disjoint (GF.primeTouchedVertices κ st.coloring α β (liftFan n hn f)) (ufanVertices ΦF)) ↔ _
    rw [hcost_eq, hdisj_iff]; rfl
  have hgood_card :
      (UF.filter fun f => (GF.primeUFansStepK κ lam0 α β stF f).2.1 = true).card =
      (st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true).card := by
    refine Finset.card_bij (fun fF _ => unliftFan fF) ?_ ?_ ?_
    · intro fF hfF
      rw [Finset.mem_filter] at hfF ⊢
      obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hfF.1
      have hv := isUFan_verts_lt hends (hU.isUFan hfU)
      rw [unliftFan_liftFan hv.1 hv.2.1 hv.2.2]
      exact ⟨hfU, (hsucc_iff f hfU).mp hfF.2⟩
    · intro _ _ _ _ h; exact unliftFan_injective h
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hv := isUFan_verts_lt hends (hU.isUFan hf.1)
      exact ⟨liftFan n hn f, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hf.1, (hsucc_iff f hf.1).mpr hf.2⟩,
        unliftFan_liftFan hv.1 hv.2.1 hv.2.2⟩
  rw [hU_card, hgood_card] at hboundF
  exact hboundF

/-- **Lemma 8.5 (`EdgeGraph ℕ ℕ`, general palette `[κ]`, `κ ≤ 2 * Δ`)**:
For any `G : EdgeGraph ℕ ℕ` with endpoints `< n`, `∀ v < n, G.deg v ≤ Δ`, and `κ ≤ 2 * Δ`,
at least a quarter of the u-fans in `U` succeed in `primeUFansStepK`. -/
theorem lemma_8_5_multi_nat {G : EdgeGraph ℕ ℕ} {n Δ κ lam0 α β : ℕ}
    (hn : 0 < n) (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    (hlam : 1 ≤ lam0) (hdeg : ∀ v < n, G.deg v ≤ Δ) (hκ2Δ : κ ≤ 2 * Δ)
    {st : PrimeState ℕ ℕ} (hinv : G.PrimeInvK κ α β st)
    (hUbig : lam0 ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam0) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true).card := by
  refine lemma_8_5_nat_of_fin hn hends hinv fun stF hinvF hUF hΦF _ => ?_
  have hU_card : stF.ufans.card = st.ufans.card := by
    rw [hUF]
    refine Finset.card_image_of_injOn fun f₁ h1 f₂ h2 heq => ?_
    have hv1 := isUFan_verts_lt hends (hinv.2.2.2.2.1.isUFan h1)
    have hv2 := isUFan_verts_lt hends (hinv.2.2.2.2.1.isUFan h2)
    have := congrArg unliftFan heq
    rwa [unliftFan_liftFan hv1.1 hv1.2.1 hv1.2.2, unliftFan_liftFan hv2.1 hv2.2.1 hv2.2.2] at this
  have hΦ_card : stF.primed.card ≤ st.primed.card := by
    rw [hΦF]; exact Finset.card_image_le
  exact EdgeGraph.lemma_8_5_multi hlam (maxDeg_natGraphToFin_le hdeg) hκ2Δ hinvF
    (by omega) (le_trans (Nat.mul_le_mul_left _ hΦ_card) hΦsmall)

/-- **Lemma 8.5 (`EdgeGraph ℕ ℕ`, general palette `[κ]`, `κ ≤ 2 * Δ` or `st.primed = ∅`)**:
When `st.primed = ∅`, `badPhi = ∅` holds for every palette size `κ`, so Lemma 8.5 holds without
requiring `κ ≤ 2 * Δ`. -/
theorem lemma_8_5_multi_or_empty_nat {G : EdgeGraph ℕ ℕ} {n Δ κ lam0 α β : ℕ}
    (hn : 0 < n) (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    (hlam : 1 ≤ lam0) (hdeg : ∀ v < n, G.deg v ≤ Δ)
    {st : PrimeState ℕ ℕ} (hκ2Δ : κ ≤ 2 * Δ ∨ st.primed = ∅) (hinv : G.PrimeInvK κ α β st)
    (hUbig : lam0 ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam0) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStepK κ lam0 α β st f).2.1 = true).card := by
  rcases hκ2Δ with hκ | hempty
  · exact lemma_8_5_multi_nat hn hends hlam hdeg hκ hinv hUbig hΦsmall
  · refine lemma_8_5_nat_of_fin hn hends hinv fun stF hinvF hUF hΦF _ => ?_
    have hU_card : stF.ufans.card = st.ufans.card := by
      rw [hUF]
      refine Finset.card_image_of_injOn fun f₁ h1 f₂ h2 heq => ?_
      have hv1 := isUFan_verts_lt hends (hinv.2.2.2.2.1.isUFan h1)
      have hv2 := isUFan_verts_lt hends (hinv.2.2.2.2.1.isUFan h2)
      have := congrArg unliftFan heq
      rwa [unliftFan_liftFan hv1.1 hv1.2.1 hv1.2.2, unliftFan_liftFan hv2.1 hv2.2.1 hv2.2.2] at this
    have hΦ_empty : stF.primed = ∅ := by rw [hΦF, hempty]; simp
    have hbad0 : (stF.ufans.filter fun f =>
        ¬ Disjoint ((natGraphToFin G n hn hends).primeTouchedVertices κ stF.coloring α β f)
          (ufanVertices stF.primed)).card ≤ 12 * Δ * stF.primed.card := by
      simp [hΦ_empty, ufanVertices]
    exact EdgeGraph.lemma_8_5_of_bad_phi hlam hinvF (by omega)
      (by simp [hΦ_empty]) hbad0

/-- **Lemma 8.5 (`EdgeGraph ℕ ℕ`, simple-graph palette `κ = Δ + 1`)**:
No degree bound needed; at least a quarter of the u-fans in `U` succeed in `primeUFansStep`. -/
theorem lemma_8_5_nat {G : EdgeGraph ℕ ℕ} {n Δ lam0 α β : ℕ}
    (hn : 0 < n) (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    (hΔ : 1 ≤ Δ) (hlam : 1 ≤ lam0)
    {st : PrimeState ℕ ℕ} (hinv : G.PrimeInv Δ α β st)
    (hUbig : lam0 ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam0) :
    st.ufans.card ≤
      4 * (st.ufans.filter fun f => (G.primeUFansStep Δ lam0 α β st f).2.1 = true).card := by
  refine lemma_8_5_nat_of_fin hn hends hinv fun stF hinvF hUF hΦF _ => ?_
  have hU_card : stF.ufans.card = st.ufans.card := by
    rw [hUF]
    refine Finset.card_image_of_injOn fun f₁ h1 f₂ h2 heq => ?_
    have hv1 := isUFan_verts_lt hends (hinv.2.2.2.2.1.isUFan h1)
    have hv2 := isUFan_verts_lt hends (hinv.2.2.2.2.1.isUFan h2)
    have := congrArg unliftFan heq
    rwa [unliftFan_liftFan hv1.1 hv1.2.1 hv1.2.2, unliftFan_liftFan hv2.1 hv2.2.1 hv2.2.2] at this
  have hΦ_card : stF.primed.card ≤ st.primed.card := by
    rw [hΦF]; exact Finset.card_image_le
  exact EdgeGraph.lemma_8_5 hΔ hlam hinvF (by omega) (le_trans (Nat.mul_le_mul_left _ hΦ_card) hΦsmall)

end Vizing.Sec8Prog
