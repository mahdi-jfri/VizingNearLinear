module

public import Vizing.ColorUFans.PrimeStep
public import Vizing.ColorUFans.ActivateStep
public import Vizing.DS9.UCompDef
public import Vizing.DS.IdxSetDef
public import Vizing.Prob.CostRV

/-!
# Section 8 program-to-model bridges (`removedColorAtEnd`, cleaning lemmas, and `phiDS`)

This file provides the pure mathematical bridges between the Section 8 Lean models
(`Vizing/ColorUFans/`) and their WordRAM implementations on `(ColoringDS, UCompDS)`
(`Vizing/DS9/`):

* `removedColorAtEnd a b len`: parity formula `if len % 2 = 1 then b else a` for the unique color
  removed from `miss_χ(y)` at the far endpoint `y` of a non-empty maximal `{a, b}`-alternating path
  starting at `x` with `b ∈ miss_χ(x)`.
* `primeUFansStepK_uclean_eq`: exact characterization of `Uclean` in `primeUFansStepK` via the
  ≤ 6 `(vertex, color)` `Find-Component_U` queries (3 conflict queries at `{u, v, w}` and 3
  far-endpoint queries at `{yu, yv, yw}`).
* `activateUFansStepK_clean_eq`: exact characterization of `U'` and `Φ'` in `activateUFansStepK`
  via the single `Find-Component_U(y, removedColorAtEnd f.alpha f.beta |Pchosen|)` query (handling
  both `|Pchosen| = 0` and `|Pchosen| > 0` uniformly) plus the `inPhi[z]` check.
* `PhiInv` and `phiDS`: separation-logic assertion owning `idxSet phiH m phiIds * Assn.list inPhi inPhiL`
  for the primed u-fan set `Φ ⊆ U`, with insertion, removal, empty/free conversion, and
  frame-preservation lemmas when `idMap` changes outside `Φ`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.Sec8Prog

open Vizing.DS9 Vizing.EdgeGraph

/-! ### Parity formula for the color removed at the far endpoint of an alternating path -/

/-- The unique color removed from `miss_χ(y)` at the far endpoint `y` of a maximal
`{a, b}`-alternating path of length `len` starting at `x` where `b ∈ miss_χ(x)`:
when `len` is odd the last edge has color `a` so `b` was missing and becomes used; when `len` is
even (`> 0`) the last edge has color `b` so `a` was missing and becomes used. -/
def removedColorAtEnd (a b len : ℕ) : ℕ :=
  if len % 2 = 1 then b else a

theorem removedColorAtEnd_mem_pair (a b len : ℕ) :
    removedColorAtEnd a b len = a ∨ removedColorAtEnd a b len = b := by
  unfold removedColorAtEnd; split_ifs <;> simp

/-- For any non-empty maximal `{a, b}`-alternating path `P` from `x` to `y` with `b ∈ miss_χ(x)`:
1. `removedColorAtEnd a b P.length ∈ miss_χ(y)`,
2. `removedColorAtEnd a b P.length ∉ miss_{flipPath χ a b P}(y)`, and
3. it is the *unique* color in `miss_χ(y) \ miss_{flipPath χ a b P}(y)`. -/
theorem removedColorAtEnd_spec {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ a b : ℕ} {χ : E → Option ℕ} {x y : V} {P : List E}
    (hχ : G.IsPartialColoring κ χ) (ha : a ∈ Finset.Icc 1 κ) (hb : b ∈ Finset.Icc 1 κ)
    (_hab : a ≠ b) (hP : G.IsMaxAltPathFrom κ χ a b x y P) (hbx : b ∈ G.miss κ χ x)
    (hne : P ≠ []) :
    removedColorAtEnd a b P.length ∈ G.miss κ χ y ∧
    removedColorAtEnd a b P.length ∉ G.miss κ (flipPath χ a b P) y ∧
    ∀ c, c ∈ G.miss κ χ y → c ∉ G.miss κ (flipPath χ a b P) y →
      c = removedColorAtEnd a b P.length := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hbx hne
  obtain ⟨vs, hw, hh, hl, _⟩ := hP.1.1
  have hvl := hw.1
  have hvs_ne : vs ≠ [] := fun h => by simp [h] at hvl
  have hyL : vs[P.length]'(by omega) = y := by
    have hgl := List.getLast?_eq_some_getLast hvs_ne
    rw [hl] at hgl
    have htmp := Option.some.inj hgl.symm
    rw [List.getLast_eq_getElem] at htmp
    convert htmp using 2; omega
  have heL := hw.2 (P.length - 1) (by omega)
  have hidx : P.length - 1 + 1 = P.length := by omega
  have hy_eL : y ∈ G.ends P[P.length - 1] := by
    rw [heL.2]; simp only [hidx, hyL]; exact Sym2.mem_mk_right _ _
  have hclast := halt (P.length - 1) (by omega)
  have hmem_P : P[P.length - 1]'(by omega) ∈ P := List.getElem_mem (by omega)
  have h1 : removedColorAtEnd a b P.length ∈ G.miss κ χ y := by
    unfold removedColorAtEnd
    rcases (hP.2.2 hne).2 with hay | hby
    · by_cases hp : P.length % 2 = 1
      · exfalso
        have hp' : (P.length - 1) % 2 = 0 := by omega
        simp only [hp', ↓reduceIte] at hclast
        exact (EdgeGraph.mem_miss.mp hay).2 _ heL.1 hy_eL hclast
      · simp only [hp, ↓reduceIte]; exact hay
    · by_cases hp : P.length % 2 = 1
      · simp only [hp, ↓reduceIte]; exact hby
      · exfalso
        have hp' : (P.length - 1) % 2 = 1 := by omega
        simp only [hp', one_ne_zero, ↓reduceIte] at hclast
        exact (EdgeGraph.mem_miss.mp hby).2 _ heL.1 hy_eL hclast
  have h2 : removedColorAtEnd a b P.length ∉ G.miss κ (flipPath χ a b P) y := by
    intro hmiss'
    have hflip_last : flipPath χ a b P P[P.length - 1] =
        some (removedColorAtEnd a b P.length) := by
      rw [flipPath_of_mem χ a b hmem_P, hclast]
      unfold removedColorAtEnd
      by_cases hp : P.length % 2 = 1
      · have hp' : (P.length - 1) % 2 = 0 := by omega
        simp only [hp, hp', ↓reduceIte, swapColor_some_left]
      · have hp' : (P.length - 1) % 2 = 1 := by omega
        simp only [hp, hp', one_ne_zero, ↓reduceIte, swapColor_some_right]
    exact (EdgeGraph.mem_miss.mp hmiss').2 _ heL.1 hy_eL hflip_last
  refine ⟨h1, h2, fun c hc hnc => ?_⟩
  exact hP.eq_of_removed_miss_flipPath hχ ha hb hc hnc h1 h2

/-- At the start vertex `x` of a non-empty maximal `{a, b}`-alternating path `P` with
`b ∈ miss_χ(x)`, the only color removed from `miss_χ(x)` by flipping `P` is `b`. -/
theorem removedColorAtStart_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ a b : ℕ} {χ : E → Option ℕ} {x y : V} {P : List E}
    (hχ : G.IsPartialColoring κ χ) (ha : a ∈ Finset.Icc 1 κ) (hb : b ∈ Finset.Icc 1 κ)
    (hP : G.IsMaxAltPathFrom κ χ a b x y P) (hbx : b ∈ G.miss κ χ x) (hne : P ≠ [])
    {c : ℕ} (hc : c ∈ G.miss κ χ x) (hnc : c ∉ G.miss κ (flipPath χ a b P) x) :
    c = b := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hbx hne
  obtain ⟨vs, hw, hh, _, _⟩ := hP.1.1
  have hx0 : vs[0]'(by rw [hw.1]; omega) = x := by
    cases vs with
    | nil => simp at hh
    | cons v t => simpa using hh
  have he0 := hw.2 0 hpos
  have hx_e0 : x ∈ G.ends P[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
  have hc0 : χ P[0] = some a := by simpa using halt 0 hpos
  have hnot_b : b ∉ G.miss κ (flipPath χ a b P) x := by
    intro hm
    have hf0 : flipPath χ a b P P[0] = some b := by
      rw [flipPath_of_mem χ a b (List.getElem_mem hpos), hc0, swapColor_some_left]
    exact (EdgeGraph.mem_miss.mp hm).2 _ he0.1 hx_e0 hf0
  exact hP.eq_of_removed_miss_flipPath hχ ha hb hc hnc hbx hnot_b

/-! ### Exact cleaning predicate for `primeUFansStepK` -/

/-- Exact predicate characterizing the u-fans `g ∈ st.ufans \ {f}` deleted during the success
branch of `primeUFansStepK`: matches one of the 3 conflict queries `(u, α')`, `(v, β')`, `(w, β')`
or one of the ≤ 3 far-endpoint queries `(yu, c_u)`, `(yv, c_v)`, `(yw, c_w)` (for non-empty paths,
skipping `Pw` when `yv = w`). -/
def primeDeletedPred {V E : Type*} [DecidableEq V] (f : UFan V E)
    (α' β' : ℕ) (yu yv yw : V) (lenU lenV lenW : ℕ) (g : UFan V E) : Prop :=
  g = f ∨
  g.colorAt f.center = some α' ∨
  g.colorAt f.leaf₁ = some β' ∨
  g.colorAt f.leaf₂ = some β' ∨
  (0 < lenU ∧ g.colorAt yu = some (removedColorAtEnd α' f.alpha lenU)) ∨
  (0 < lenV ∧ g.colorAt yv = some (removedColorAtEnd β' f.beta lenV)) ∨
  (yv ≠ f.leaf₂ ∧ 0 < lenW ∧ g.colorAt yw = some (removedColorAtEnd β' f.beta lenW))

/-- In the success branch of `primeUFansStepK`, a u-fan `g ∈ st.ufans` survives in `Uclean`
if and only if `¬ primeDeletedPred f α' β' yu yv yw |Pu| |Pv| |Pw| g`.
Consequently, deleting `f` and the results of the ≤ 6 `Find-Component_U` queries from `U`
produces the exact set `Uclean` of the Lean model. -/
theorem primeUFansStepK_uclean_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ} {st : PrimeState V E}
    (hinv : G.PrimeInvK κ α β st) {f : UFan V E} (hfU : f ∈ st.ufans)
    {g : UFan V E} (hgU : g ∈ st.ufans) :
    let χ := st.coloring
    let ab := primeColorPair α β f.alpha f.beta
    let α' := ab.1
    let β' := ab.2
    let Pu := G.primeSlotPath κ χ α β f ⟨0, by omega⟩
    let Pv := G.primeSlotPath κ χ α β f ⟨1, by omega⟩
    let Pw := G.primeSlotPath κ χ α β f ⟨2, by omega⟩
    let yu := G.primeSlotEnd κ χ α β f ⟨0, by omega⟩
    let yv := G.primeSlotEnd κ χ α β f ⟨1, by omega⟩
    let yw := G.primeSlotEnd κ χ α β f ⟨2, by omega⟩
    let χ₁ := flipPath χ α' f.alpha Pu
    let χ₂ := flipPath χ₁ β' f.beta Pv
    let χ' := if yv = f.leaf₂ then χ₂ else flipPath χ₂ β' f.beta Pw
    (g ≠ f ∧ G.IsUFan κ χ' g ∧
      g.colorAt f.center ≠ some α' ∧
      g.colorAt f.leaf₁ ≠ some β' ∧
      g.colorAt f.leaf₂ ≠ some β') ↔
    ¬ primeDeletedPred f α' β' yu yv yw Pu.length Pv.length Pw.length g := by
  obtain ⟨hα, hβ, hαβ, hχ, hU, _, _⟩ := hinv
  intro χ ab α' β' Pu Pv Pw yu yv yw χ₁ χ₂ χ'
  have hf := hU.isUFan hfU
  have hg := hU.isUFan hgU
  have hα'_β'_cases := primeColorPair_cases α β f.alpha f.beta
  have hdisj_cols := primeColorPair_disjoint hαβ hf.2.2.2.1
  have hα'β' : α' ≠ β' := hdisj_cols.2.2.1
  have hγβ' : f.alpha ≠ β' := hdisj_cols.1
  have hδα' : f.beta ≠ α' := hdisj_cols.2.1
  have hα'_Icc : α' ∈ Finset.Icc 1 κ := by
    dsimp only [α', ab]; rcases hα'_β'_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hβ'_Icc : β' ∈ Finset.Icc 1 κ := by
    dsimp only [β', ab]; rcases hα'_β'_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
  have hγ_Icc : f.alpha ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hδ_Icc : f.beta ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hPu : G.IsMaxAltPathFrom κ χ α' f.alpha f.center yu Pu :=
    G.maxAltPath_spec hχ hα'_Icc hγ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.1)
  have hPv : G.IsMaxAltPathFrom κ χ β' f.beta f.leaf₁ yv Pv :=
    G.maxAltPath_spec hχ hβ'_Icc hδ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1)
  have hPw : G.IsMaxAltPathFrom κ χ β' f.beta f.leaf₂ yw Pw :=
    G.maxAltPath_spec hχ hβ'_Icc hδ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.2)
  have hχ₁ : G.IsPartialColoring κ χ₁ := hPu.flipPath_isPartialColoring hχ hα'_Icc hγ_Icc
  have hPv₁ : G.IsMaxAltPathFrom κ χ₁ β' f.beta f.leaf₁ yv Pv :=
    hPv.flipPath_of_disjoint_colors hα'β'.symm hγβ'.symm hδα' hf.2.2.2.1.symm Pu
  have hPw₁ : G.IsMaxAltPathFrom κ χ₁ β' f.beta f.leaf₂ yw Pw :=
    hPw.flipPath_of_disjoint_colors hα'β'.symm hγβ'.symm hδα' hf.2.2.2.1.symm Pu
  have hχ₂ : G.IsPartialColoring κ χ₂ := hPv₁.flipPath_isPartialColoring hχ₁ hβ'_Icc hδ_Icc
  have hδ_v₁ : f.beta ∈ G.miss κ χ₁ f.leaf₁ :=
    (EdgeGraph.mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₁).mpr
      hf.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_w₁ : f.beta ∈ G.miss κ χ₁ f.leaf₂ :=
    (EdgeGraph.mem_miss_flipPath_of_ne_colors hδα' hf.2.2.2.1.symm Pu f.leaf₂).mpr
      hf.2.2.2.2.2.2.2.2.2.2.2.2
  have hPw₂ : yv ≠ f.leaf₂ → G.IsMaxAltPathFrom κ χ₂ β' f.beta f.leaf₂ yw Pw :=
    fun hne => hPv₁.flipPath_of_disjoint_path hχ₁ hPw₁ hf.2.2.1.symm hne.symm
  -- Helper: `g.IsUFan κ χ'` fails iff some `(x, c)` with `g.colorAt x = some c` leaves `miss`.
  have hdam_iff : ¬ G.IsUFan κ χ' g ↔ ∃ x c, g.colorAt x = some c ∧ c ∉ G.miss κ χ' x := by
    change G.IsDamaged κ χ' (.fan g) ↔ _
    rw [EdgeGraph.isDamaged_iff_of_valid (g := .fan g) hg]
    constructor
    · rintro (⟨e, heg, hne⟩ | h)
      · exfalso
        have he0 : χ e = none := by
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
          rcases heg with rfl | rfl
          · exact hg.2.2.2.2.2.2.1
          · exact hg.2.2.2.2.2.2.2.2.2.1
        have he' : χ' e = none := by
          dsimp only [χ']; split_ifs <;> simp [χ₂, χ₁, flipPath_eq_none_iff, he0]
        exact hne he'
      · exact h
    · exact Or.inr
  -- Helper: `{α', γ}` miss is unchanged between `χ₁` and `χ'`.
  have hmiss_ag : ∀ x c, (c = α' ∨ c = f.alpha) → (c ∈ G.miss κ χ' x ↔ c ∈ G.miss κ χ₁ x) := by
    intro x c hc
    have h1 : c ≠ β' := by rcases hc with rfl | rfl; exact hα'β'; exact hγβ'
    have h2 : c ≠ f.beta := by rcases hc with rfl | rfl; exact hδα'.symm; exact hf.2.2.2.1
    dsimp only [χ']
    split_ifs
    · exact EdgeGraph.mem_miss_flipPath_of_ne_colors h1 h2 Pv x
    · exact (EdgeGraph.mem_miss_flipPath_of_ne_colors h1 h2 Pw x).trans
        (EdgeGraph.mem_miss_flipPath_of_ne_colors h1 h2 Pv x)
  constructor
  · -- Forward: surviving `Uclean` means `¬ primeDeletedPred`.
    rintro ⟨hgf, hg', hcu, hcv, hcw⟩ hdel
    rcases hdel with rfl | h1 | h2 | h3 | ⟨hposU, hgu⟩ | ⟨hposV, hgv⟩ | ⟨hyw, hposW, hgw⟩
    · exact hgf rfl
    · exact hcu h1
    · exact hcv h2
    · exact hcw h3
    · have hneU : Pu ≠ [] := List.ne_nil_of_length_pos hposU
      have hα'γ : α' ≠ f.alpha := hPu.ne_colors_of_ne_nil hneU
      have hrem := removedColorAtEnd_spec hχ hα'_Icc hγ_Icc hα'γ hPu hf.2.2.2.2.2.2.2.2.2.2.1 hneU
      have hm' : removedColorAtEnd α' f.alpha Pu.length ∈ G.miss κ χ' yu :=
        EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg' hgu
      rw [hmiss_ag yu _ (removedColorAtEnd_mem_pair α' f.alpha Pu.length)] at hm'
      exact hrem.2.1 hm'
    · have hneV : Pv ≠ [] := List.ne_nil_of_length_pos hposV
      have hβ'δ : β' ≠ f.beta := hPv₁.ne_colors_of_ne_nil hneV
      have hrem := removedColorAtEnd_spec hχ₁ hβ'_Icc hδ_Icc hβ'δ hPv₁ hδ_v₁ hneV
      have hm' : removedColorAtEnd β' f.beta Pv.length ∈ G.miss κ χ' yv :=
        EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg' hgv
      have hm2 : removedColorAtEnd β' f.beta Pv.length ∈ G.miss κ χ₂ yv := by
        dsimp only [χ'] at hm'
        split_ifs at hm' with hvw
        · exact hm'
        · have hdisj := hPv₁.disjoint_of_ne_endpoints hχ₁ hPw₁ hf.2.2.1.symm (Ne.symm hvw)
          rwa [(hPw₂ hvw).miss_flipPath_of_ne hvw hdisj.2.2.2.symm] at hm'
      exact hrem.2.1 hm2
    · have hneW : Pw ≠ [] := List.ne_nil_of_length_pos hposW
      have hPw2 := hPw₂ hyw
      have hβ'δ : β' ≠ f.beta := hPw2.ne_colors_of_ne_nil hneW
      have hδ_w₂ : f.beta ∈ G.miss κ χ₂ f.leaf₂ := by
        rw [hPv₁.miss_flipPath_of_ne hf.2.2.1.symm (Ne.symm hyw)]; exact hδ_w₁
      have hrem := removedColorAtEnd_spec hχ₂ hβ'_Icc hδ_Icc hβ'δ hPw2 hδ_w₂ hneW
      have hm' : removedColorAtEnd β' f.beta Pw.length ∈ G.miss κ χ' yw :=
        EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg' hgw
      dsimp only [χ'] at hm'
      rw [ite_eq_right_iff.mpr fun h => absurd h hyw] at hm'
      exact hrem.2.1 hm'
  · -- Backward: `¬ primeDeletedPred` implies surviving `Uclean`.
    intro hnot
    simp only [primeDeletedPred, not_or, not_and] at hnot
    obtain ⟨hgf, hcu, hcv, hcw, hqu, hqv, hqw⟩ := hnot
    refine ⟨hgf, ?_, hcu, hcv, hcw⟩
    by_contra hng'
    obtain ⟨x, c, hgx, hnc'⟩ := hdam_iff.mp hng'
    have hcx : c ∈ G.miss κ χ x := EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg hgx
    -- Trace which flip removed `c` from `miss` at `x`:
    by_cases h1 : c ∉ G.miss κ χ₁ x
    · have hneU : Pu ≠ [] := fun hnil => h1 (by simpa [χ₁, hnil] using hcx)
      have hα'γ : α' ≠ f.alpha := hPu.ne_colors_of_ne_nil hneU
      obtain ⟨_, hx, _⟩ := hPu.mem_sdiff_miss_flipPath hχ hα'_Icc hγ_Icc hcx h1
      rcases hx with rfl | rfl
      · have hceq := removedColorAtStart_eq hχ hα'_Icc hγ_Icc hPu hf.2.2.2.2.2.2.2.2.2.2.1 hneU hcx h1
        exact hgf (hU.eq_of_colorAt hgU hfU hgx (hceq ▸ EdgeGraph.IsUFan.colorAt_center f))
      · have hceq := (removedColorAtEnd_spec hχ hα'_Icc hγ_Icc hα'γ hPu hf.2.2.2.2.2.2.2.2.2.2.1 hneU).2.2
          c hcx h1
        exact hqu (List.length_pos_iff.mpr hneU) (hceq ▸ hgx)
    · push Not at h1
      by_cases h2 : c ∉ G.miss κ χ₂ x
      · have hneV : Pv ≠ [] := fun hnil => h2 (by simpa [χ₂, hnil] using h1)
        have hβ'δ : β' ≠ f.beta := hPv₁.ne_colors_of_ne_nil hneV
        obtain ⟨_, hx, _⟩ := hPv₁.mem_sdiff_miss_flipPath hχ₁ hβ'_Icc hδ_Icc h1 h2
        rcases hx with rfl | rfl
        · have hceq := removedColorAtStart_eq hχ₁ hβ'_Icc hδ_Icc hPv₁ hδ_v₁ hneV h1 h2
          exact hgf (hU.eq_of_colorAt hgU hfU hgx (hceq ▸ hf.colorAt_leaf₁))
        · have hceq := (removedColorAtEnd_spec hχ₁ hβ'_Icc hδ_Icc hβ'δ hPv₁ hδ_v₁ hneV).2.2 c h1 h2
          exact hqv (List.length_pos_iff.mpr hneV) (hceq ▸ hgx)
      · push Not at h2
        dsimp only [χ'] at hnc'
        by_cases hyw : yv = f.leaf₂
        · rw [ite_eq_left_iff.mpr fun h => absurd hyw h] at hnc'; exact hnc' h2
        · rw [ite_eq_right_iff.mpr fun h => absurd h hyw] at hnc'
          have hPw2 := hPw₂ hyw
          have hneW : Pw ≠ [] := fun hnil => hnc' (by simpa [hnil] using h2)
          have hβ'δ : β' ≠ f.beta := hPw2.ne_colors_of_ne_nil hneW
          have hδ_w₂ : f.beta ∈ G.miss κ χ₂ f.leaf₂ := by
            rw [hPv₁.miss_flipPath_of_ne hf.2.2.1.symm (Ne.symm hyw)]; exact hδ_w₁
          obtain ⟨_, hx, _⟩ := hPw2.mem_sdiff_miss_flipPath hχ₂ hβ'_Icc hδ_Icc h2 hnc'
          rcases hx with rfl | rfl
          · have hceq := removedColorAtStart_eq hχ₂ hβ'_Icc hδ_Icc hPw2 hδ_w₂ hneW h2 hnc'
            exact hgf (hU.eq_of_colorAt hgU hfU hgx (hceq ▸ hf.colorAt_leaf₂))
          · have hceq := (removedColorAtEnd_spec hχ₂ hβ'_Icc hδ_Icc hβ'δ hPw2 hδ_w₂ hneW).2.2 c h2 hnc'
            exact hqw hyw (List.length_pos_iff.mpr hneW) (hceq ▸ hgx)

/-- None of the u-fans deleted by `primeDeletedPred` belong to `st.primed` when
`Disjoint (primeTouchedVertices ...) (ufanVertices st.primed)`. -/
theorem primeDeletedPred_not_mem_primed {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ} {st : PrimeState V E}
    {f : UFan V E}
    (hdisj : Disjoint (G.primeTouchedVertices κ st.coloring α β f) (ufanVertices st.primed))
    {g : UFan V E} (hgΦ : g ∈ st.primed) :
    let ab := primeColorPair α β f.alpha f.beta
    let Pu := G.primeSlotPath κ st.coloring α β f ⟨0, by omega⟩
    let Pv := G.primeSlotPath κ st.coloring α β f ⟨1, by omega⟩
    let Pw := G.primeSlotPath κ st.coloring α β f ⟨2, by omega⟩
    let yu := G.primeSlotEnd κ st.coloring α β f ⟨0, by omega⟩
    let yv := G.primeSlotEnd κ st.coloring α β f ⟨1, by omega⟩
    let yw := G.primeSlotEnd κ st.coloring α β f ⟨2, by omega⟩
    ¬ primeDeletedPred f ab.1 ab.2 yu yv yw Pu.length Pv.length Pw.length g := by
  intro ab Pu Pv Pw yu yv yw hdel
  have hnot_in : ∀ x ∈ G.primeTouchedVertices κ st.coloring α β f, x ∉ g.vertices := fun x hx hgx =>
    Finset.disjoint_left.mp hdisj hx (EdgeGraph.mem_ufanVertices.mpr ⟨g, hgΦ, hgx⟩)
  rcases hdel with rfl | h1 | h2 | h3 | ⟨_, hgu⟩ | ⟨_, hgv⟩ | ⟨_, _, hgw⟩
  · exact hnot_in g.center (by simp [EdgeGraph.primeTouchedVertices]) (by simp [UFan.vertices])
  · exact hnot_in f.center (by simp [EdgeGraph.primeTouchedVertices])
      (EdgeGraph.IsUFan.mem_vertices_of_colorAt h1)
  · exact hnot_in f.leaf₁ (by simp [EdgeGraph.primeTouchedVertices])
      (EdgeGraph.IsUFan.mem_vertices_of_colorAt h2)
  · exact hnot_in f.leaf₂ (by simp [EdgeGraph.primeTouchedVertices])
      (EdgeGraph.IsUFan.mem_vertices_of_colorAt h3)
  · exact hnot_in yu (by simp [EdgeGraph.primeTouchedVertices, yu])
      (EdgeGraph.IsUFan.mem_vertices_of_colorAt hgu)
  · exact hnot_in yv (by simp [EdgeGraph.primeTouchedVertices, yv])
      (EdgeGraph.IsUFan.mem_vertices_of_colorAt hgv)
  · exact hnot_in yw (by simp [EdgeGraph.primeTouchedVertices, yw])
      (EdgeGraph.IsUFan.mem_vertices_of_colorAt hgw)

/-! ### Exact cleaning predicate for `activateUFansStepK` -/

/-- In `activateUFansStepK`, a u-fan `g ∈ st.ufans` survives in `U'` if and only if
`g ≠ f ∧ g.colorAt y ≠ some (removedColorAtEnd f.alpha f.beta Pchosen.length)` — uniformly
covering both `Pchosen = []` (where `y = chosen` and `removedColorAtEnd = f.alpha`) and
`Pchosen ≠ []` (where `removedColorAtEnd` is the unique color removed from `miss` at `y`). -/
theorem activateUFansStepK_clean_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    {f : UFan V E} (hfU : f ∈ st.ufans)
    {g : UFan V E} (hgU : g ∈ st.ufans) :
    let χ := st.coloring
    let z := G.maxAltPathEnd κ χ f.alpha f.beta f.center
    let useLeaf1 := z ≠ f.leaf₁
    let chosen := if useLeaf1 then f.leaf₁ else f.leaf₂
    let eChosen := if useLeaf1 then f.edge₁ else f.edge₂
    let Pchosen := G.maxAltPath κ χ f.alpha f.beta chosen
    let y := G.maxAltPathEnd κ χ f.alpha f.beta chosen
    let χ' := Function.update (flipPath χ f.alpha f.beta Pchosen) eChosen (some f.alpha)
    (g ≠ f ∧ G.IsUFan κ χ' g) ↔
      g ≠ f ∧ g.colorAt y ≠ some (removedColorAtEnd f.alpha f.beta Pchosen.length) := by
  intro χ z useLeaf1 chosen eChosen Pchosen y χ'
  have hf := hU.isUFan hfU
  have hg := hU.isUFan hgU
  have hα_Icc : f.alpha ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hchosen_props : chosen ≠ f.center ∧ chosen ≠ z ∧
      eChosen ∈ f.edges ∧ eChosen ∈ G.edges ∧ G.ends eChosen = s(f.center, chosen) ∧
      χ eChosen = none ∧ f.beta ∈ G.miss κ χ chosen ∧ f.colorAt chosen = some f.beta := by
    dsimp only [chosen, eChosen, useLeaf1]
    by_cases h1 : z ≠ f.leaf₁
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1 h]
      exact ⟨hf.1.symm, h1.symm, by simp [UFan.edges],
        hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.colorAt_leaf₁⟩
    · have hz1 : z = f.leaf₁ := not_not.mp h1
      rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h1]
      exact ⟨hf.2.1.symm, by rw [hz1]; exact hf.2.2.1.symm, by simp [UFan.edges],
        hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.2.2.2.2.2.2, hf.colorAt_leaf₂⟩
  obtain ⟨hch_ne_u, hch_ne_z, hech_f, hech_G, hech_ends, hech_none, hβ_ch, hcol_ch⟩ := hchosen_props
  have hPu : G.IsMaxAltPathFrom κ χ f.alpha f.beta f.center z (G.maxAltPath κ χ f.alpha f.beta f.center) :=
    G.maxAltPath_spec hχ hα_Icc hβ_Icc (Or.inl hf.2.2.2.2.2.2.2.2.2.2.1)
  have hPc : G.IsMaxAltPathFrom κ χ f.alpha f.beta chosen y Pchosen :=
    G.maxAltPath_spec hχ hα_Icc hβ_Icc (Or.inr hβ_ch)
  have hdisj_uc := hPu.disjoint_of_ne_endpoints hχ hPc hch_ne_u hch_ne_z
  have hy_ne_u : y ≠ f.center := hdisj_uc.2.2.1
  set χ₁ := flipPath χ f.alpha f.beta Pchosen
  refine and_congr_right fun hgf => ?_
  have hdam_iff' : ¬ G.IsUFan κ χ' g ↔ ∃ x c, g.colorAt x = some c ∧ c ∉ G.miss κ χ' x := by
    change G.IsDamaged κ χ' (.fan g) ↔ _
    rw [EdgeGraph.isDamaged_iff_of_valid (g := .fan g) hg]
    constructor
    · rintro (⟨e, heg, hne⟩ | h)
      · exfalso
        have hene : e ≠ eChosen := fun heq =>
          Finset.disjoint_left.mp (hU.disjoint_edges hgU hfU hgf) heg (heq ▸ hech_f)
        have he0 : χ e = none := by
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
          rcases heg with rfl | rfl
          · exact hg.2.2.2.2.2.2.1
          · exact hg.2.2.2.2.2.2.2.2.2.1
        exact hne (by simp [χ', Function.update_of_ne hene, flipPath_eq_none_iff, he0])
      · exact h
    · exact Or.inr
  by_cases hPnil : Pchosen = []
  · have hy_eq : y = chosen := (hPnil ▸ hPc.1.1).eq_of_nil.symm
    have hrem_eq : removedColorAtEnd f.alpha f.beta Pchosen.length = f.alpha := by
      simp [hPnil, removedColorAtEnd]
    have hχ₁_eq : χ₁ = χ := by simp [χ₁, hPnil]
    rw [hy_eq, hrem_eq]
    constructor
    · intro hg' hcol
      have hm' : f.alpha ∈ G.miss κ χ' chosen :=
        EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg' hcol
      exact (EdgeGraph.mem_miss.mp hm').2 eChosen hech_G (hech_ends ▸ Sym2.mem_mk_right _ _)
        (Function.update_self eChosen (some f.alpha) χ₁)
    · intro hne_col
      by_contra hng'
      obtain ⟨x, c, hgx, hnc'⟩ := hdam_iff'.mp hng'
      have hcx : c ∈ G.miss κ χ x := EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg hgx
      have hx_in : x ∈ G.ends eChosen := by
        by_contra hnot
        have hm := EdgeGraph.miss_update_of_not_mem (G := G) (κ := κ) (χ := χ₁) hnot (some f.alpha)
        exact hnc' (by rw [show χ' = Function.update χ₁ eChosen (some f.alpha) from rfl, hm, hχ₁_eq]; exact hcx)
      have hc_eq : c = f.alpha := by
        by_contra hne_c
        refine hnc' (EdgeGraph.mem_miss.mpr ⟨(EdgeGraph.mem_miss.mp hcx).1, fun e he hxe => ?_⟩)
        dsimp only [χ']
        by_cases hee : e = eChosen
        · subst hee; simp [Ne.symm hne_c]
        · rw [Function.update_of_ne hee, hPnil, flipPath_nil]; exact (EdgeGraph.mem_miss.mp hcx).2 e he hxe
      rw [hech_ends, Sym2.mem_iff] at hx_in
      rcases hx_in with rfl | rfl
      · exact hgf (hU.eq_of_colorAt hgU hfU hgx (hc_eq ▸ EdgeGraph.IsUFan.colorAt_center f))
      · exact hne_col (hc_eq ▸ hgx)
  · have hrem := removedColorAtEnd_spec hχ hα_Icc hβ_Icc hf.2.2.2.1 hPc hβ_ch hPnil
    have hy_ne_ch : y ≠ chosen := (hPc.1.1.ne_of_ne_nil hPnil).symm
    have hy_not_ends : y ∉ G.ends eChosen := by
      rw [hech_ends, Sym2.mem_iff]; exact fun h => h.elim hy_ne_u hy_ne_ch
    have hα_not_ch : f.alpha ∉ G.miss κ χ chosen := by
      intro hα_ch
      obtain ⟨halt, _⟩ := hPc.first_altColors_of_miss hα_ch hPnil
      have hpos : 0 < Pchosen.length := List.length_pos_iff.mpr hPnil
      obtain ⟨vs, hw, hh, _, _⟩ := hPc.1.1
      have hx0 : vs[0]'(by rw [hw.1]; omega) = chosen := by
        cases vs with | nil => simp at hh | cons a t => simpa using hh
      have he0 := hw.2 0 hpos
      have hx_e0 : chosen ∈ G.ends Pchosen[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
      exact (EdgeGraph.mem_miss.mp hβ_ch).2 _ he0.1 hx_e0 (by simpa using halt 0 hpos)
    constructor
    · intro hg' hcol
      have hm' : removedColorAtEnd f.alpha f.beta Pchosen.length ∈ G.miss κ χ' y :=
        EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg' hcol
      rw [show χ' = Function.update χ₁ eChosen (some f.alpha) from rfl,
          EdgeGraph.miss_update_of_not_mem hy_not_ends] at hm'
      exact hrem.2.1 hm'
    · intro hne_col
      by_contra hng'
      obtain ⟨x, c, hgx, hnc'⟩ := hdam_iff'.mp hng'
      have hcx : c ∈ G.miss κ χ x := EdgeGraph.IsUComponent.colorAt_mem_miss (g := .fan g) hg hgx
      by_cases hm1 : c ∉ G.miss κ χ₁ x
      · obtain ⟨_, hx, _⟩ := hPc.mem_sdiff_miss_flipPath hχ hα_Icc hβ_Icc hcx hm1
        rcases hx with rfl | rfl
        · have hceq := removedColorAtStart_eq hχ hα_Icc hβ_Icc hPc hβ_ch hPnil hcx hm1
          exact hgf (hU.eq_of_colorAt hgU hfU hgx (hceq ▸ hcol_ch))
        · exact hne_col (hrem.2.2 c hcx hm1 ▸ hgx)
      · push Not at hm1
        have hx_in : x ∈ G.ends eChosen := by
          by_contra hnot
          have hm := EdgeGraph.miss_update_of_not_mem (G := G) (κ := κ) (χ := χ₁) hnot (some f.alpha)
          exact hnc' (by rw [show χ' = Function.update χ₁ eChosen (some f.alpha) from rfl, hm]; exact hm1)
        have hc_eq : c = f.alpha := by
          by_contra hne_c
          refine hnc' (EdgeGraph.mem_miss.mpr ⟨(EdgeGraph.mem_miss.mp hcx).1, fun e he hxe => ?_⟩)
          dsimp only [χ']
          by_cases hee : e = eChosen
          · subst hee; simp [Ne.symm hne_c]
          · rw [Function.update_of_ne hee]; exact (EdgeGraph.mem_miss.mp hm1).2 e he hxe
        rw [hech_ends, Sym2.mem_iff] at hx_in
        rcases hx_in with rfl | rfl
        · exact hgf (hU.eq_of_colorAt hgU hfU hgx (hc_eq ▸ EdgeGraph.IsUFan.colorAt_center f))
        · exact hα_not_ch (hc_eq ▸ hcx)

/-! ### Primed u-fan tracking assertion `phiDS` -/

/-- Pure invariant relating the `idxSet` `phiIds` and the `n`-word vertex-owner array `inPhiL`
to the set `Φ ⊆ U` of vertex-disjoint u-fans under live ID map `idMap`. -/
structure PhiInv (m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ))
    (Φ : Finset (UFan ℕ ℕ)) (phiIds : Finset ℕ) (inPhiL : List ℕ) : Prop where
  ids_sub : phiIds ⊆ Finset.range m
  id_mem : ∀ id ∈ phiIds, ∃ f ∈ Φ, idMap id = some (.fan f)
  fan_mem : ∀ f ∈ Φ, ∃ id ∈ phiIds, idMap id = some (.fan f)
  id_inj : ∀ id₁ ∈ phiIds, ∀ id₂ ∈ phiIds, ∀ f,
    idMap id₁ = some (.fan f) → idMap id₂ = some (.fan f) → id₁ = id₂
  disj : ∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices
  inPhi_len : inPhiL.length = n
  inPhi_zero : ∀ x < n, inPhiL.getD x 0 = 0 ↔ x ∉ ufanVertices Φ
  inPhi_pos : ∀ x < n, ∀ id,
    inPhiL.getD x 0 = id + 1 ↔ id ∈ phiIds ∧ ∃ f ∈ Φ, idMap id = some (.fan f) ∧ x ∈ f.vertices

theorem PhiInv.card_eq {m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {Φ : Finset (UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : PhiInv m n idMap Φ phiIds inPhiL) : phiIds.card = Φ.card := by
  classical
  refine Finset.card_bij (fun id hid => (hI.id_mem id hid).choose) ?_ ?_ ?_
  · intro id hid; exact (hI.id_mem id hid).choose_spec.1
  · intro id₁ hid₁ id₂ hid₂ heq
    have h1 := (hI.id_mem id₁ hid₁).choose_spec.2
    have h2 := (hI.id_mem id₂ hid₂).choose_spec.2
    rw [← heq] at h2
    exact hI.id_inj id₁ hid₁ id₂ hid₂ _ h1 h2
  · intro f hf
    obtain ⟨id, hid, hmap⟩ := hI.fan_mem f hf
    refine ⟨id, hid, ?_⟩
    have h1 := (hI.id_mem id hid).choose_spec.2
    exact EdgeGraph.ufan_injective (Option.some.inj (h1.symm.trans hmap))

theorem PhiInv.empty (m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ)) :
    PhiInv m n idMap ∅ ∅ (List.replicate n 0) where
  ids_sub := Finset.empty_subset _
  id_mem _ h := absurd h (Finset.notMem_empty _)
  fan_mem _ h := absurd h (Finset.notMem_empty _)
  id_inj _ h := absurd h (Finset.notMem_empty _)
  disj _ h := absurd h (Finset.notMem_empty _)
  inPhi_len := List.length_replicate
  inPhi_zero x hx := by
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    simp [ufanVertices]
  inPhi_pos x hx id := by
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    simp

theorem PhiInv.inPhi_eq_zero_of_empty {m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {phiIds : Finset ℕ} {inPhiL : List ℕ} (hI : PhiInv m n idMap ∅ phiIds inPhiL) :
    phiIds = ∅ ∧ inPhiL = List.replicate n 0 := by
  have hids : phiIds = ∅ := by
    ext id; simp only [Finset.notMem_empty, iff_false]
    intro hid; obtain ⟨f, hf, _⟩ := hI.id_mem id hid; exact Finset.notMem_empty f hf
  refine ⟨hids, List.ext_getElem (by simp [hI.inPhi_len]) fun i hi _ => ?_⟩
  have hin : i < n := by rw [hI.inPhi_len] at hi; exact hi
  have h0 := (hI.inPhi_zero i hin).mpr (by simp [ufanVertices])
  rw [List.getD_eq_getElem _ _ hi] at h0
  simpa using h0

/-- Transport `PhiInv` across any `idMap'` that agrees with `idMap` on `phiIds`. -/
theorem PhiInv.of_idMap_agree {m n : ℕ} {idMap idMap' : ℕ → Option (UComponent ℕ ℕ)}
    {Φ : Finset (UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : PhiInv m n idMap Φ phiIds inPhiL)
    (hagree : ∀ id ∈ phiIds, idMap' id = idMap id) :
    PhiInv m n idMap' Φ phiIds inPhiL where
  ids_sub := hI.ids_sub
  id_mem id hid := by rw [hagree id hid]; exact hI.id_mem id hid
  fan_mem f hf := by
    obtain ⟨id, hid, hm⟩ := hI.fan_mem f hf
    exact ⟨id, hid, by rw [hagree id hid]; exact hm⟩
  id_inj id₁ h₁ id₂ h₂ f hm₁ hm₂ := by
    rw [hagree id₁ h₁] at hm₁; rw [hagree id₂ h₂] at hm₂
    exact hI.id_inj id₁ h₁ id₂ h₂ f hm₁ hm₂
  disj := hI.disj
  inPhi_len := hI.inPhi_len
  inPhi_zero := hI.inPhi_zero
  inPhi_pos x hx id := by
    rw [hI.inPhi_pos x hx id]
    exact and_congr_right fun hid => by simp only [hagree id hid]

/-- Inserting a fresh vertex-disjoint u-fan `f` with live ID `id < m` into `PhiInv`. -/
theorem PhiInv.insert_fan {m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {Φ : Finset (UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : PhiInv m n idMap Φ phiIds inPhiL) {id : ℕ} {f : UFan ℕ ℕ}
    (hid_lt : id < m) (hmap : idMap id = some (.fan f))
    (hu : f.center < n) (hv : f.leaf₁ < n) (hw : f.leaf₂ < n)
    (hdisj : ∀ g ∈ Φ, Disjoint f.vertices g.vertices) :
    PhiInv m n idMap (insert f Φ) (insert id phiIds)
      (((inPhiL.set f.center (id + 1)).set f.leaf₁ (id + 1)).set f.leaf₂ (id + 1)) := by
  have hf_not : f ∉ Φ := fun hfΦ => by
    have := hdisj f hfΦ
    exact Finset.disjoint_left.mp this (by simp [UFan.vertices] : f.center ∈ f.vertices)
      (by simp [UFan.vertices])
  have hid_not : id ∉ phiIds := fun hid => by
    obtain ⟨g, hgΦ, hgmap⟩ := hI.id_mem id hid
    rw [hmap] at hgmap; cases hgmap; exact hf_not hgΦ
  have hlen := hI.inPhi_len
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_range.mpr hid_lt
    · exact hI.ids_sub hx'
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨f, Finset.mem_insert_self _ _, hmap⟩
    · obtain ⟨g, hgΦ, hgm⟩ := hI.id_mem x hx'
      exact ⟨g, Finset.mem_insert_of_mem hgΦ, hgm⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact ⟨id, Finset.mem_insert_self _ _, hmap⟩
    · obtain ⟨j, hj, hjm⟩ := hI.fan_mem g hg'
      exact ⟨j, Finset.mem_insert_of_mem hj, hjm⟩
  · intro i₁ h₁ i₂ h₂ g hm₁ hm₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
    rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · rw [hmap] at hm₁; cases hm₁
      obtain ⟨g', hg'Φ, hgm'⟩ := hI.id_mem i₂ h₂'
      rw [hm₂] at hgm'; cases hgm'; exact absurd hg'Φ hf_not
    · rw [hmap] at hm₂; cases hm₂
      obtain ⟨g', hg'Φ, hgm'⟩ := hI.id_mem i₁ h₁'
      rw [hm₁] at hgm'; cases hgm'; exact absurd hg'Φ hf_not
    · exact hI.id_inj i₁ h₁' i₂ h₂' g hm₁ hm₂
  · intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
    rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
    · exact absurd rfl hne
    · exact hdisj g₂ hg₂'
    · exact (hdisj g₁ hg₁').symm
    · exact hI.disj g₁ hg₁' g₂ hg₂' hne
  · intro x hx
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxw : x = f.leaf₂
    · subst hxw; simp [ufanVertices, UFan.vertices]
    · by_cases hxv : x = f.leaf₁
      · subst hxv; simp [hxw, ufanVertices, UFan.vertices]
      · by_cases hxu : x = f.center
        · subst hxu; simp [hxw, hxv, ufanVertices, UFan.vertices]
        · simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_zero x hx, ufanVertices,
            Finset.biUnion_insert, Finset.mem_union, not_or]
          have hxf : x ∉ f.vertices := by simp [UFan.vertices, hxu, hxv, hxw]
          simp [hxf]
  · intro x hx j
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxf : x ∈ f.vertices
    · have hcase : x = f.leaf₂ ∨ x = f.leaf₁ ∨ x = f.center := by
        simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxf; tauto
      have hval : (if x = f.leaf₂ then id + 1 else if x = f.leaf₁ then id + 1
          else if x = f.center then id + 1 else inPhiL.getD x 0) = id + 1 := by
        rcases hcase with rfl | rfl | rfl <;> simp
      rw [hval]
      constructor
      · intro heq
        have hjid : j = id := by omega
        subst hjid
        exact ⟨Finset.mem_insert_self _ _, f, Finset.mem_insert_self _ _, hmap, hxf⟩
      · rintro ⟨hj, g, hg, hgm, hxg⟩
        rcases Finset.mem_insert.mp hg with rfl | hgΦ
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · rfl
          · obtain ⟨g', hg'Φ, hgm'⟩ := hI.id_mem j hj'
            rw [hgm] at hgm'; cases hgm'; exact absurd hg'Φ hf_not
        · exact absurd hxg (Finset.disjoint_left.mp (hdisj g hgΦ) hxf)
    · have hxu : x ≠ f.center := fun h => hxf (by simp [UFan.vertices, h])
      have hxv : x ≠ f.leaf₁ := fun h => hxf (by simp [UFan.vertices, h])
      have hxw : x ≠ f.leaf₂ := fun h => hxf (by simp [UFan.vertices, h])
      simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_pos x hx j]
      constructor
      · rintro ⟨hj, g, hg, hgm, hxg⟩
        exact ⟨Finset.mem_insert_of_mem hj, g, Finset.mem_insert_of_mem hg, hgm, hxg⟩
      · rintro ⟨hj, g, hg, hgm, hxg⟩
        rcases Finset.mem_insert.mp hg with rfl | hgΦ
        · exact absurd hxg hxf
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · rw [hmap] at hgm; cases hgm; exact absurd hgΦ hf_not
          · exact ⟨hj', g, hgΦ, hgm, hxg⟩

/-- Removing a u-fan `f ∈ Φ` with ID `id ∈ phiIds` from `PhiInv`. -/
theorem PhiInv.erase_fan {m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {Φ : Finset (UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : PhiInv m n idMap Φ phiIds inPhiL) {id : ℕ} {f : UFan ℕ ℕ}
    (hid : id ∈ phiIds) (hfΦ : f ∈ Φ) (hmap : idMap id = some (.fan f))
    (hu : f.center < n) (hv : f.leaf₁ < n) (hw : f.leaf₂ < n) :
    PhiInv m n idMap (Φ.erase f) (phiIds.erase id)
      (((inPhiL.set f.center 0).set f.leaf₁ 0).set f.leaf₂ 0) := by
  have hlen := hI.inPhi_len
  refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hI.ids_sub, ?_, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨g, hgΦ, hgm⟩ := hI.id_mem x hx'
    refine ⟨g, Finset.mem_erase.mpr ⟨fun hgf => hne (hI.id_inj x hx' id hid f (hgf ▸ hgm) hmap), hgΦ⟩, hgm⟩
  · intro g hg
    obtain ⟨hne, hgΦ⟩ := Finset.mem_erase.mp hg
    obtain ⟨j, hj, hjm⟩ := hI.fan_mem g hgΦ
    refine ⟨j, Finset.mem_erase.mpr ⟨fun hji => hne (by rw [hji, hmap] at hjm; cases hjm; rfl), hj⟩, hjm⟩
  · intro i₁ h₁ i₂ h₂ g hm₁ hm₂
    exact hI.id_inj i₁ (Finset.mem_of_mem_erase h₁) i₂ (Finset.mem_of_mem_erase h₂) g hm₁ hm₂
  · intro g₁ h₁ g₂ h₂ hne
    exact hI.disj g₁ (Finset.mem_of_mem_erase h₁) g₂ (Finset.mem_of_mem_erase h₂) hne
  · intro x hx
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxf : x ∈ f.vertices
    · have hcase : x = f.leaf₂ ∨ x = f.leaf₁ ∨ x = f.center := by
        simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxf; tauto
      have hval : (if x = f.leaf₂ then 0 else if x = f.leaf₁ then 0
          else if x = f.center then 0 else inPhiL.getD x 0) = 0 := by
        rcases hcase with rfl | rfl | rfl <;> simp
      rw [hval]
      simp only [true_iff, EdgeGraph.mem_ufanVertices, not_exists, not_and]
      intro g hg hgx
      obtain ⟨hne, hgΦ⟩ := Finset.mem_erase.mp hg
      exact Finset.disjoint_left.mp (hI.disj f hfΦ g hgΦ hne.symm) hxf hgx
    · have hxu : x ≠ f.center := fun h => hxf (by simp [UFan.vertices, h])
      have hxv : x ≠ f.leaf₁ := fun h => hxf (by simp [UFan.vertices, h])
      have hxw : x ≠ f.leaf₂ := fun h => hxf (by simp [UFan.vertices, h])
      simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_zero x hx, EdgeGraph.mem_ufanVertices,
        Finset.mem_erase]
      constructor
      · intro hnot ⟨g, ⟨_, hgΦ⟩, hgx⟩; exact hnot ⟨g, hgΦ, hgx⟩
      · intro hnot ⟨g, hgΦ, hgx⟩
        by_cases hgf : g = f
        · subst hgf; exact hxf hgx
        · exact hnot ⟨g, ⟨hgf, hgΦ⟩, hgx⟩
  · intro x hx j
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxf : x ∈ f.vertices
    · have hcase : x = f.leaf₂ ∨ x = f.leaf₁ ∨ x = f.center := by
        simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxf; tauto
      have hval : (if x = f.leaf₂ then 0 else if x = f.leaf₁ then 0
          else if x = f.center then 0 else inPhiL.getD x 0) = 0 := by
        rcases hcase with rfl | rfl | rfl <;> simp
      rw [hval]
      simp only [Nat.zero_ne_add_one, false_iff, not_and, not_exists]
      intro _ g hg _ hgx
      obtain ⟨hne, hgΦ⟩ := Finset.mem_erase.mp hg
      exact Finset.disjoint_left.mp (hI.disj f hfΦ g hgΦ hne.symm) hxf hgx
    · have hxu : x ≠ f.center := fun h => hxf (by simp [UFan.vertices, h])
      have hxv : x ≠ f.leaf₁ := fun h => hxf (by simp [UFan.vertices, h])
      have hxw : x ≠ f.leaf₂ := fun h => hxf (by simp [UFan.vertices, h])
      simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_pos x hx j, Finset.mem_erase]
      constructor
      · rintro ⟨hj, g, hgΦ, hgm, hxg⟩
        have hgf : g ≠ f := fun h => hxf (h ▸ hxg)
        have hji : j ≠ id := fun h => hgf (by rw [h, hmap] at hgm; cases hgm; rfl)
        exact ⟨⟨hji, hj⟩, g, ⟨hgf, hgΦ⟩, hgm, hxg⟩
      · rintro ⟨⟨_, hj⟩, g, ⟨_, hgΦ⟩, hgm, hxg⟩
        exact ⟨hj, g, hgΦ, hgm, hxg⟩

/-- Separation-logic assertion for the primed u-fan tracking structures (`phiSet` + `inPhi`). -/
def phiDS (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ))
    (Φ : Finset (UFan ℕ ℕ)) : Assn :=
  ⨆ (phiIds : Finset ℕ) (inPhiL : List ℕ),
    ⌜PhiInv m n idMap Φ phiIds inPhiL ∧ m < 2 ^ w⌝ *
    idxSet phiH m phiIds * Assn.list inPhi inPhiL

theorem phiDS_eq (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ))
    (Φ : Finset (UFan ℕ ℕ)) :
    phiDS w phiH inPhi m n idMap Φ =
      ⨆ (phiIds : Finset ℕ) (inPhiL : List ℕ),
        ⌜PhiInv m n idMap Φ phiIds inPhiL ∧ m < 2 ^ w⌝ *
        idxSet phiH m phiIds * Assn.list inPhi inPhiL := rfl

theorem phiDS_intro {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {Φ : Finset (UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : PhiInv m n idMap Φ phiIds inPhiL) (hm : m < 2 ^ w) :
    idxSet phiH m phiIds * Assn.list inPhi inPhiL ≤
      phiDS w phiH inPhi m n idMap Φ * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of phiIds (Assn.le_iSup_of inPhiL le_rfl))
  rw [Assn.pure_of_holds ⟨hI, hm⟩, one_mul]

theorem noDebt_phiDS (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ))
    (Φ : Finset (UFan ℕ ℕ)) : Assn.NoDebt (phiDS w phiH inPhi m n idMap Φ) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    ((Assn.noDebt_pure _).mul (noDebt_idxSet _ _ _)).mul (Assn.noDebt_list _ _)

instance Affine.phiDS {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {Φ : Finset (UFan ℕ ℕ)} : Affine (phiDS w phiH inPhi m n idMap Φ) :=
  ⟨noDebt_phiDS w phiH inPhi m n idMap Φ⟩

theorem zeroCredit_phiDS (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ))
    (Φ : Finset (UFan ℕ ℕ)) : Assn.ZeroCredit (phiDS w phiH inPhi m n idMap Φ) := by
  intro h c H
  obtain ⟨phiIds, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨inPhiL, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  obtain ⟨h1, h2, c1, c2, _, _, rfl, H3, H4⟩ := H2
  obtain ⟨_, H5⟩ := Assn.pure_mul_apply.mp H3
  have hc2 : c2 = 0 := by
    have := Assn.list_credits H4; exact this
  have hc1 : c1 = 0 := by
    obtain ⟨l, Hl⟩ := (Assn.iSup_apply _ _ _).mp H5
    obtain ⟨_, Hl2⟩ := Assn.pure_mul_apply.mp Hl
    obtain ⟨elems, Hle⟩ := (Assn.iSup_apply _ _ _).mp Hl2
    obtain ⟨pos, Hlp⟩ := (Assn.iSup_apply _ _ _).mp Hle
    obtain ⟨_, _, ca, cb, _, _, rfl, Hpa, Hpb⟩ := Hlp
    have hpb : cb = 0 := Assn.list_credits Hpb
    obtain ⟨_, _, cc, cd, _, _, rfl, Hpc, Hpd⟩ := Hpa
    have hpd : cd = 0 := Assn.list_credits Hpd
    obtain ⟨_, _, ce, cf, _, _, rfl, Hpe, Hpf⟩ := Hpc
    have hpf : cf = 0 := Hpf.2
    obtain ⟨_, Hpg⟩ := Assn.pure_mul_apply.mp Hpe
    have hpg : ce = 0 := Hpg.2
    omega
  omega

/-- Transport `phiDS` across any `idMap'` that agrees with `idMap` on all IDs mapped to `Φ`. -/
theorem phiDS_of_idMap_agree {w phiH inPhi m n : ℕ}
    {idMap idMap' : ℕ → Option (UComponent ℕ ℕ)} {Φ : Finset (UFan ℕ ℕ)}
    (hagree : ∀ id f, f ∈ Φ → idMap id = some (.fan f) → idMap' id = some (.fan f)) :
    phiDS w phiH inPhi m n idMap Φ ≤ phiDS w phiH inPhi m n idMap' Φ := by
  intro h c H
  obtain ⟨phiIds, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨inPhiL, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  obtain ⟨h1, h2, c1, c2, hdisj, hhun, hcsum, H3, H4⟩ := H2
  obtain ⟨⟨hI, hm⟩, H5⟩ := Assn.pure_mul_apply.mp H3
  have hI' : PhiInv m n idMap' Φ phiIds inPhiL := hI.of_idMap_agree fun id hid => by
    obtain ⟨f, hfΦ, hfm⟩ := hI.id_mem id hid
    rw [hfm]; exact hagree id f hfΦ hfm
  refine (Assn.iSup_apply _ _ _).mpr ⟨phiIds, (Assn.iSup_apply _ _ _).mpr ⟨inPhiL,
    h1, h2, c1, c2, hdisj, hhun, hcsum, Assn.pure_mul_apply.mpr ⟨⟨hI', hm⟩, H5⟩, H4⟩⟩

/-- Empty `phiDS` from an empty `idxSet` and zeroed `inPhi` (`Assn.free inPhi n`). -/
theorem phiDS_empty_of_free {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    (hm : m < 2 ^ w) :
    idxSet phiH m ∅ * Assn.free inPhi n ≤ phiDS w phiH inPhi m n idMap ∅ := by
  refine le_trans ?_ (Assn.le_iSup_of ∅ (Assn.le_iSup_of (List.replicate n 0) le_rfl))
  rw [Assn.pure_of_holds ⟨PhiInv.empty m n idMap, hm⟩, one_mul]; rfl

/-- Empty `phiDS` unpacks directly to `idxSet phiH m ∅ * Assn.free inPhi n` (zero scan needed!). -/
theorem phiDS_empty_to_free (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ)) :
    phiDS w phiH inPhi m n idMap ∅ ≤ idxSet phiH m ∅ * Assn.free inPhi n := by
  intro h c H
  obtain ⟨phiIds, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨inPhiL, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  obtain ⟨h1, h2, c1, c2, hdisj, hhun, hcsum, H3, H4⟩ := H2
  obtain ⟨⟨hI, _⟩, H5⟩ := Assn.pure_mul_apply.mp H3
  obtain ⟨rfl, rfl⟩ := hI.inPhi_eq_zero_of_empty
  exact ⟨h1, h2, c1, c2, hdisj, hhun, hcsum, H5, H4⟩

/-! ### Preservation of dictionary keys with tag `≥ 2` -/

/-- All dictionary keys with tag `≥ 2` (`keyPar` for parallel edges and tag `3` bookkeeping) are
preserved between dictionary states `ds` and `ds'`. -/
def DictPreservesTagGe2 (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, 2 ≤ k.1 % 4 → ds' k = ds k

theorem DictPreservesTagGe2.refl (ds : DictState) : DictPreservesTagGe2 ds ds :=
  fun _ _ => rfl

theorem DictPreservesTagGe2.trans {ds₁ ds₂ ds₃ : DictState}
    (h1 : DictPreservesTagGe2 ds₁ ds₂) (h2 : DictPreservesTagGe2 ds₂ ds₃) :
    DictPreservesTagGe2 ds₁ ds₃ :=
  fun k hk => (h2 k hk).trans (h1 k hk)

theorem DictPreservesTagGe2.of_nonPhi {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') :
    DictPreservesTagGe2 ds ds' :=
  fun k hk => h k (by omega)

theorem DictPreservesTagGe2.of_nonPsi {ds ds' : DictState} (h : DictPreservesNonPsi ds ds') :
    DictPreservesTagGe2 ds ds' :=
  fun k hk => (h k (by omega)).symm

end Vizing.Sec8Prog
