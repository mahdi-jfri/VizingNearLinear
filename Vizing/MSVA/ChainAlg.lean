module

public import Vizing.MSVA.FanSpec

/-!
# Chain subprocedures (`FirstChain` and `NextChain`) and Lemmas 5.2–5.3

This file formalizes Algorithms 5.1 (`FirstChain`) and 5.2 (`NextChain`) and Lemmas 5.2 and 5.3
from Section 5 (`arxiv.tex:2113-2161, 2512-2580`) of A. Bernshteyn and A. Dhawan, *Fast algorithms
for Vizing's theorem on bounded degree graphs* (arXiv:2303.05408v5), generalized to loopless
multigraphs using `firstVizingFan` and `nextVizingFan` (Algorithms A.1 and A.2 of [Dhawan24]):

* `firstChain` (**Algorithm 5.1**, multigraph form) and `lemma_5_2` (**Lemma 5.2**).
* `nextChain` (**Algorithm 5.2**, multigraph form) and `lemma_5_3` (**Lemma 5.3**, with the
  confirmed extra hypothesis `β ∉ M(φ, x)` ensuring `{γ, δ} ∩ {α, β} = ∅`).
* Helper lemmas `vizing_tail_avoids_pivot`, `vizing_chainSum_shiftable`, and
  `vizing_chainSum_happy` characterizing when `F + P` is shiftable and happy.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Chain output structure and fan path lookup -/

/-- Output `(F, P, α, β, steps)` of `FirstChain` and `NextChain`. -/
structure ChainOut (E : Type*) where
  fan : List E
  path : List E
  alpha : ℕ
  beta : ℕ
  steps : ℕ

/-- Maximal `{α, β}`-path chain `P(End(F); Shift(φ, F), αβ)` together with its end vertex
`vEnd(P)`, packaged totally on any list `F`. -/
noncomputable def fanMaxPath [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (α β : ℕ) (x : V) (F : List E) : List E × V :=
  if hne : F ≠ [] then
    let eLast := chainEnd F hne
    if hx : x ∈ G.ends eLast then
      let ψ := shift φ F
      let y := G.otherEnd hx
      (maxPathChain G κ ψ α β eLast hx, G.maxAltPathEnd κ ψ α β y)
    else ([], x)
  else ([], x)

theorem fanMaxPath_of_isFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {α β : ℕ} {x : V} {F : List E} (hF : IsFan G x F) :
    fanMaxPath G κ φ α β x F =
      (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
          (hF.2 _ (chainEnd_mem hF.1.nonempty)),
       G.maxAltPathEnd κ (shift φ F) α β (fanVEnd G x F hF)) := by
  have hne : F ≠ [] := hF.1.nonempty
  have hx : x ∈ G.ends (chainEnd F hne) := hF.2 _ (chainEnd_mem hne)
  unfold fanMaxPath
  rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hx)]
  rfl

/-! ### Algorithms 5.1 (`FirstChain`) and 5.2 (`NextChain`) in multigraph form -/

/-- **Algorithm 5.1 of [BernshteynD23] (`FirstChain`)**, multigraph form calling
`firstVizingFan` (Algorithm A.1 of [Dhawan24]). -/
noncomputable def firstChain [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) (ℓ : ℕ) : ChainOut E :=
  let out := firstVizingFan G κ φ e hx
  let F := out.fan
  let β := out.color
  let j := out.idx
  if β ∈ G.miss κ φ x then
    ⟨F, [F.getLastD e], β, β, out.steps + 1⟩
  else
    let α := if h : (G.miss κ φ x).Nonempty then (G.miss κ φ x).min' h else 0
    let F' := F.take j
    let res := fanMaxPath G κ φ α β x F
    let res' := fanMaxPath G κ φ α β x F'
    let P := res.1
    let P' := res'.1
    if P.length > 2 * ℓ ∨ res.2 ≠ x then
      ⟨F, P.take (2 * ℓ), α, β, out.steps + (P.take (2 * ℓ)).length + 1⟩
    else
      ⟨F', P'.take (2 * ℓ), α, β,
        out.steps + (P.take (2 * ℓ)).length + (P'.take (2 * ℓ)).length + 1⟩

/-- **Algorithm 5.2 of [BernshteynD23] (`NextChain`)**, multigraph form calling
`nextVizingFan` (Algorithm A.2 of [Dhawan24]). -/
noncomputable def nextChain [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) (ℓ α β : ℕ) : ChainOut E :=
  let out := nextVizingFan G κ φ e hx β
  let F := out.fan
  let δ := out.color
  let j := out.idx
  if δ ∈ G.miss κ φ x then
    ⟨F, [F.getLastD e], δ, δ, out.steps + 1⟩
  else if δ = β then
    let res := fanMaxPath G κ φ α β x F
    let P := res.1
    ⟨F, P.take (2 * ℓ), α, β, out.steps + (P.take (2 * ℓ)).length + 1⟩
  else
    let γ := if h : ((G.miss κ φ x).erase α).Nonempty then ((G.miss κ φ x).erase α).min' h else 0
    let F' := F.take j
    let res := fanMaxPath G κ φ γ δ x F
    let res' := fanMaxPath G κ φ γ δ x F'
    let P := res.1
    let P' := res'.1
    if P.length > 2 * ℓ ∨ res.2 ≠ x then
      ⟨F, P.take (2 * ℓ), γ, δ, out.steps + (P.take (2 * ℓ)).length + 1⟩
    else
      ⟨F', P'.take (2 * ℓ), γ, δ,
        out.steps + (P.take (2 * ℓ)).length + (P'.take (2 * ℓ)).length + 1⟩

/-! ### Helper lemmas for combining a fan `F` and truncated path `P` -/

/-- If `P = fullP | m` where `fullP = P(End(F); Shift(φ, F), αβ)` and either `m < fullP.length`
or `vEnd(fullP) ≠ x`, then no edge of `P.tail` is incident to `x` (and hence no edge of `P.tail`
belongs to `F`). -/
theorem vizing_tail_avoids_pivot [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {α β : ℕ} {x : V} {F : List E}
    (hF : IsFan G x F) (hsh : IsShiftable G κ φ F)
    (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ (shift φ F) (fanVEnd G x F hF))
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : m ≤ (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).length)
    (hgood : m < (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).length ∨
      G.maxAltPathEnd κ (shift φ F) α β (fanVEnd G x F hF) ≠ x) :
    ∀ e' ∈ ((maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).take m).tail,
      x ∉ G.ends e' ∧ e' ∉ F := by
  let ψ := shift φ F
  let y := fanVEnd G x F hF
  let Q := G.maxAltPath κ ψ α β y
  let z := G.maxAltPathEnd κ ψ α β y
  let fullP := maxPathChain G κ ψ α β (chainEnd F hF.1.nonempty)
    (hF.2 _ (chainEnd_mem hF.1.nonempty))
  have hPlen : fullP.length = Q.length + 1 := rfl
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβy).1
  have hαx_ψ : α ∈ G.miss κ ψ x := by rwa [miss_shift_fan_pivot hF hsh]
  have hmax : G.IsMaxAltPathFrom κ ψ α β y z Q :=
    G.maxAltPath_spec hsh.shift_proper hαIcc hβIcc (Or.inr hβy)
  obtain ⟨vs, hw, hh, hl, _⟩ := hmax.1.1
  have hvl := hw.1
  have htail_eq : (fullP.take m).tail = Q.take (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rfl
  intro e' he'
  rw [htail_eq] at he'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
  have hi_lt : i < m - 1 := by simp only [List.length_take] at hi; omega
  have hm_le' : m ≤ Q.length + 1 := hm_le
  have hiQ : i < Q.length := by omega
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have halt : EdgeGraph.AltColors ψ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hget : (Q.take (m - 1))[i] = Q[i] := List.getElem_take
  rw [hget]
  -- Show `x ≠ vs[k]` for every `k < Q.length`, and also `x ≠ vs[Q.length]` when `z ≠ x`.
  have hx_ne_internal : ∀ (k : ℕ) (hk : k < Q.length), x ≠ vs[k]'(by omega) := by
    intro k hk hxk
    by_cases hk0 : k = 0
    · subst hk0
      exact (fanVEnd_ne_pivot hF).symm (hxk.trans (walkVertices_head hw hh))
    · have he_prev := hw.2 (k - 1) (by omega)
      have he_curr := hw.2 k hk
      have hx_prev : x ∈ G.ends Q[k - 1] := by
        rw [he_prev.2]
        have : k - 1 + 1 = k := by omega
        simp only [this, ← hxk]; exact Sym2.mem_mk_right _ _
      have hx_curr : x ∈ G.ends Q[k] := by rw [he_curr.2, ← hxk]; exact Sym2.mem_mk_left _ _
      have hc_prev := halt (k - 1) (by omega)
      have hc_curr := halt k hk
      by_cases hp : k % 2 = 0
      · simp only [hp, ↓reduceIte] at hc_curr
        exact (EdgeGraph.mem_miss.mp hαx_ψ).2 _ he_curr.1 hx_curr hc_curr
      · have hp' : (k - 1) % 2 = 0 := by omega
        simp only [hp', ↓reduceIte] at hc_prev
        exact (EdgeGraph.mem_miss.mp hαx_ψ).2 _ he_prev.1 hx_prev hc_prev
  have hnot_x : x ∉ G.ends Q[i] := by
    rw [(hw.2 i hiQ).2, Sym2.mem_iff]; push Not
    refine ⟨hx_ne_internal i hiQ, ?_⟩
    by_cases hlt1 : i + 1 < Q.length
    · exact hx_ne_internal (i + 1) hlt1
    · have hi_last : i + 1 = Q.length := by omega
      rcases hgood with hm_lt | hzx
      · have hm_lt' : m < Q.length + 1 := hm_lt; omega
      · intro hxk
        have hz_eq : vs[Q.length]'(by omega) = z := walkVertices_last hw hl
        exact hzx (hz_eq.symm.trans (by simp only [← hi_last]; exact hxk.symm))
  exact ⟨hnot_x, fun hm => hnot_x (hF.2 _ hm)⟩

/-- Combining `F` and `P = fullP | m` under the hypotheses of `vizing_tail_avoids_pivot` gives a
`φ`-shiftable chain `F + P` whose tail edges are all colored under `φ`. -/
theorem vizing_chainSum_shiftable [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {α β : ℕ} {x : V} {F : List E}
    (hF : IsFan G x F) (hsh : IsShiftable G κ φ F)
    (hFcol : ∀ e' ∈ F.tail, φ e' ≠ none)
    (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ (shift φ F) (fanVEnd G x F hF))
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : m ≤ (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).length)
    (hgood : m < (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
        (hF.2 _ (chainEnd_mem hF.1.nonempty))).length ∨
      G.maxAltPathEnd κ (shift φ F) α β (fanVEnd G x F hF) ≠ x) :
    let P := (maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
      (hF.2 _ (chainEnd_mem hF.1.nonempty))).take m
    IsShiftable G κ φ (chainSum F P) ∧
    (∀ e' ∈ (chainSum F P).tail, φ e' ≠ none) ∧
    (∀ e' ∈ F, e' ∈ P → e' = chainEnd F hF.1.nonempty) := by
  intro P
  let ψ := shift φ F
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβy).1
  have hαx_ψ : α ∈ G.miss κ ψ x := by rwa [miss_shift_fan_pivot hF hsh]
  have hPsh : IsShiftable G κ ψ P :=
    isShiftable_maxPathChain_take hsh.shift_proper hαIcc hβIcc
      (hF.1.edges_mem _ (chainEnd_mem _)) (shift_chainEnd hF.1.nodup _)
      (hF.2 _ (chainEnd_mem _)) hαx_ψ hβy hm1 hm_le
  have hlink : chainEnd F hF.1.nonempty = chainStart P hPsh.1.nonempty := by
    have h0 : P[0]'(List.length_pos_iff.mpr hPsh.1.nonempty) = chainEnd F hF.1.nonempty := by
      simp [P, maxPathChain]
    rw [chainStart_eq_getElem_zero, h0]
  have havoid := vizing_tail_avoids_pivot hF hsh hαx hβy hm1 hm_le hgood
  have hPeq : P = chainEnd F hF.1.nonempty :: (G.maxAltPath κ ψ α β (fanVEnd G x F hF)).take (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rfl
  have hdisj : ∀ e' ∈ F, e' ∈ P → e' = chainEnd F hF.1.nonempty := by
    intro e' heF heP
    rw [hPeq, List.mem_cons] at heP
    rcases heP with rfl | het
    · rfl
    · exact absurd heF (havoid e' (by change e' ∈ P.tail; rw [hPeq]; exact het)).2
  have hsum_sh : IsShiftable G κ φ (chainSum F P) := hsh.sum hPsh hlink hdisj
  have hcol : ∀ e' ∈ (chainSum F P).tail, φ e' ≠ none := by
    intro e' he'
    have htail_sum : (chainSum F P).tail = F.tail ++ P.tail := by
      cases F with
      | nil => exact absurd rfl hF.1.nonempty
      | cons a t => simp [chainSum]
    rw [htail_sum, List.mem_append] at he'
    rcases he' with h1 | h2
    · exact hFcol e' h1
    · have hnotF : e' ∉ F := (havoid e' h2).2
      have hQ := (G.maxAltPath_spec hsh.shift_proper hαIcc hβIcc (Or.inr hβy)).1.2
      have heQ : e' ∈ G.maxAltPath κ ψ α β (fanVEnd G x F hF) := by
        cases m with
        | zero => omega
        | succ k =>
          have : P.tail = (G.maxAltPath κ ψ α β (fanVEnd G x F hF)).take k := rfl
          rw [this] at h2
          exact List.mem_of_mem_take h2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heQ
      rw [← shift_of_not_mem (φ := φ) hnotF]
      rcases hQ with hA | hB
      · rcases altColors_getElem_eq_or hA hi with hc | hc <;> rw [hc] <;> exact Option.some_ne_none _
      · rcases altColors_getElem_eq_or hB hi with hc | hc <;> rw [hc] <;> exact Option.some_ne_none _
  exact ⟨hsum_sh, hcol, hdisj⟩

/-- If `F` is `(φ, αβ)`-successful and `P = fullP`, then `F + P` is `φ`-happy. -/
theorem vizing_chainSum_happy [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {α β : ℕ} {x : V} {F : List E}
    (hF : IsFan G x F) (hsh : IsShiftable G κ φ F)
    (hFcol : ∀ e' ∈ F.tail, φ e' ≠ none)
    (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ (shift φ F) (fanVEnd G x F hF))
    (hsucc : IsSuccessfulFan G κ φ α β x F) :
    let P := maxPathChain G κ (shift φ F) α β (chainEnd F hF.1.nonempty)
      (hF.2 _ (chainEnd_mem hF.1.nonempty))
    IsHappyChain G κ φ (chainSum F P) := by
  intro P
  let ψ := shift φ F
  let y := fanVEnd G x F hF
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβy).1
  have hαx_ψ : α ∈ G.miss κ ψ x := by rwa [miss_shift_fan_pivot hF hsh]
  have hne_end : G.maxAltPathEnd κ ψ α β y ≠ x := by
    intro heq
    have hrel : BicolorRelated G ψ α β y x :=
      ⟨G.maxAltPath κ ψ α β y, heq ▸ (G.maxAltPath_spec hsh.shift_proper hαIcc hβIcc (Or.inr hβy)).1⟩
    exact hsucc.2 hrel.symm
  have hm1 : 1 ≤ P.length := by simp [P, maxPathChain]
  have hcomb := vizing_chainSum_shiftable hF hsh hFcol hαx hβy hm1 (le_refl P.length) (Or.inr hne_end)
  rw [List.take_length] at hcomb
  have hsucc_edge : IsSuccessfulEdge G κ ψ α β (chainEnd F hF.1.nonempty) := by
    refine ⟨⟨hF.1.edges_mem _ (chainEnd_mem _), shift_chainEnd hF.1.nodup _, hαIcc, hβIcc, ?_⟩, ?_⟩
    · intro u hu
      have hends : G.ends (chainEnd F hF.1.nonempty) = s(x, y) := (G.otherEnd_spec _).symm
      rw [hends, Sym2.mem_iff] at hu
      by_cases hab : α = β
      · subst hab
        have hle1 : bicolorDeg G ψ α α u ≤ 1 := Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
          rw [mem_bicolorIncident] at h1 h2
          exact hsh.shift_proper.eq_of_mem_ends_color h1.1 h2.1 h1.2.1 h2.2.1
            (h1.2.2.elim id id) (h2.2.2.elim id id)
        omega
      · rw [bicolorDeg_lt_two_iff hsh.shift_proper hαIcc hβIcc hab]
        rcases hu with rfl | rfl
        · exact Or.inl hαx_ψ
        · exact Or.inr hβy
    · intro u v huv
      have hends : G.ends (chainEnd F hF.1.nonempty) = s(x, y) := (G.otherEnd_spec _).symm
      rw [hends, Sym2.eq_iff] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsucc.2
      · exact fun h => hsucc.2 h.symm
  have hPhappy : IsHappyChain G κ ψ P :=
    fact_4_5_ber22 hsh.shift_proper hαIcc hβIcc (hF.1.edges_mem _ (chainEnd_mem _))
      (shift_chainEnd hF.1.nodup _) (hF.2 _ (chainEnd_mem _)) hαx_ψ hβy hsucc_edge
  have hlink : chainEnd F hF.1.nonempty = chainStart P hPhappy.1.1.nonempty := by
    simp [P, maxPathChain, chainStart]
  refine ⟨hcomb.1, ?_⟩
  rw [chainEnd_chainSum hF.1.nonempty hPhappy.1.1.nonempty hlink,
    ← shift_chainSum hF.1.nodup hPhappy.1.1.nodup hF.1.nonempty hPhappy.1.1.nonempty hlink hcomb.2.2]
  exact hPhappy.2

/-! ### Lemma 5.2 (`FirstChain`) -/

/-- **Lemma 5.2 of [BernshteynD23]** (`arxiv.tex:2512-2533`, multigraph form):
for `ℓ ≥ 1`, `firstChain G κ φ e hx ℓ` returns `(F, P, α, β, steps)` such that:
* `F` is a `φ`-shiftable fan with `Start(F) = e`, `Pivot(F) = x`, all edges of `F.tail` colored;
* `P ≠ []`, `Start(P) = End(F)`, `P.length ≤ 2 * ℓ`, `steps ≤ G.deg x + 4 * ℓ + 1`;
* `F + P` is `φ`-shiftable with all edges of `(F + P).tail` colored;
* either (1) `F` is `φ`-happy and `P = [End(F)]`,
  or (2) `F + P` is a Vizing chain with `α ∈ M(φ, x)`, `α ≠ β`, `P.length = 2 * ℓ`, and
         `length(fullP) > 2 * ℓ ∨ vEnd(fullP) ≠ x`,
  or (3) `F + P` is a Vizing chain with `F` `(φ, αβ)`-successful, `α ∈ M(φ, x)`, `α ≠ β`, and
         `P = fullP` (hence `F + P` is `φ`-happy);
* in particular, whenever `P.length < 2 * ℓ`, `F + P` is `φ`-happy! -/
theorem lemma_5_2 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let out := firstChain G κ φ e hx ℓ
    ∃ hF : IsFan G x out.fan,
      chainStart out.fan hF.1.nonempty = e ∧
      IsShiftable G κ φ out.fan ∧
      (∀ e' ∈ out.fan.tail, φ e' ≠ none) ∧
      ∃ hPne : out.path ≠ [],
      chainStart out.path hPne = chainEnd out.fan hF.1.nonempty ∧
      out.path.length ≤ 2 * ℓ ∧
      out.steps ≤ G.deg x + 4 * ℓ + 1 ∧
      IsShiftable G κ φ (chainSum out.fan out.path) ∧
      (∀ e' ∈ (chainSum out.fan out.path).tail, φ e' ≠ none) ∧
      (out.path.length < 2 * ℓ → IsHappyChain G κ φ (chainSum out.fan out.path)) ∧
      ((IsHappyChain G κ φ out.fan ∧ out.path = [chainEnd out.fan hF.1.nonempty]) ∨
       (out.alpha ∈ G.miss κ φ x ∧ out.beta ∉ G.miss κ φ x ∧
        IsVizingChain G κ φ out.alpha out.beta x out.fan out.path ∧
        (out.path.length = 2 * ℓ ∨
         (IsSuccessfulFan G κ φ out.alpha out.beta x out.fan ∧
          out.path = maxPathChain G κ (shift φ out.fan) out.alpha out.beta
            (chainEnd out.fan hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty)))))) := by
  obtain ⟨hF, hj1, hstart, hsh, hFcol, hjle, hsteps, hβ_end, hcases⟩ :=
    lemma_A_1 hφ hκ hμ he hnone hx
  set fout := firstVizingFan G κ φ e hx
  have hmiss_ne : (G.miss κ φ x).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := G.card_miss_add_deg hφ x
    have h2 := hκ x
    have h3 : 1 ≤ (G.uncoloredIncident φ x).card :=
      Finset.card_pos.mpr ⟨e, EdgeGraph.mem_uncoloredIncident.mpr ⟨he, hx, hnone⟩⟩
    omega
  have getLastD_eq : ∀ (l : List E) (h : l ≠ []), l.getLastD e = chainEnd l h := fun l h => by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; rfl
  rcases hcases with ⟨_, hβx, hhappy⟩ | ⟨hjlt, hβx, hsucc_all⟩
  · have hout : firstChain G κ φ e hx ℓ =
        ⟨fout.fan, [chainEnd fout.fan hF.1.nonempty], fout.color, fout.color, fout.steps + 1⟩ := by
      unfold firstChain
      dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hβx h, getLastD_eq fout.fan hF.1.nonempty]
    change ∃ hF : IsFan G x (firstChain G κ φ e hx ℓ).fan, _
    rw [hout]
    dsimp only
    refine ⟨hF, hstart, hsh, hFcol, by simp, by simp [chainStart], by simp; omega,
      by omega, ?_, ?_, ?_, Or.inl ⟨hhappy, rfl⟩⟩
    · simpa [chainSum] using hsh
    · simpa [chainSum] using hFcol
    · intro _; simpa [chainSum] using hhappy
  · let α := (G.miss κ φ x).min' hmiss_ne
    have hαx : α ∈ G.miss κ φ x := Finset.min'_mem _ hmiss_ne
    obtain ⟨hhopF, hhopF', hβF, hβF', hor⟩ := hsucc_all α hαx
    let F' := fout.fan.take fout.idx
    have hF' : IsFan G x F' := hF.take hj1
    have hF'start : chainStart F' hF'.1.nonempty = e := by
      have h0 : F'[0]'(List.length_pos_iff.mpr hF'.1.nonempty) =
          fout.fan[0]'(List.length_pos_iff.mpr hF.1.nonempty) := List.getElem_take
      rw [chainStart_eq_getElem_zero, h0, ← chainStart_eq_getElem_zero hF.1.nonempty, hstart]
    have hF'col : ∀ e' ∈ F'.tail, φ e' ≠ none := fun e' he' => by
      have hsub : F'.tail.Sublist fout.fan.tail := (List.take_sublist _ _).tail
      exact hFcol e' (hsub.subset he')
    have hres := fanMaxPath_of_isFan (κ := κ) (φ := φ) (α := α) (β := fout.color) hF
    have hres' := fanMaxPath_of_isFan (κ := κ) (φ := φ) (α := α) (β := fout.color) hF'
    let fullP := maxPathChain G κ (shift φ fout.fan) α fout.color
      (chainEnd fout.fan hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))
    let fullP' := maxPathChain G κ (shift φ F') α fout.color
      (chainEnd F' hF'.1.nonempty) (hF'.2 _ (chainEnd_mem hF'.1.nonempty))
    let vEndP := G.maxAltPathEnd κ (shift φ fout.fan) α fout.color (fanVEnd G x fout.fan hF)
    let vEndP' := G.maxAltPathEnd κ (shift φ F') α fout.color (fanVEnd G x F' hF')
    have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1
    have hβIcc : fout.color ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβ_end).1
    by_cases hcond : fullP.length > 2 * ℓ ∨ vEndP ≠ x
    · have hout : firstChain G κ φ e hx ℓ =
          ⟨fout.fan, fullP.take (2 * ℓ), α, fout.color,
            fout.steps + (fullP.take (2 * ℓ)).length + 1⟩ := by
        unfold firstChain
        dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h hβx, dite_eq_left_of_eq_true (eq_true hmiss_ne)]
        change (if (fanMaxPath G κ φ α fout.color x fout.fan).1.length > 2 * ℓ ∨
            (fanMaxPath G κ φ α fout.color x fout.fan).2 ≠ x then _ else _) = _
        rw [hres, hres']
        exact ite_eq_left_iff.mpr fun h => absurd hcond h
      change ∃ hF : IsFan G x (firstChain G κ φ e hx ℓ).fan, _
      rw [hout]
      dsimp only
      have hm1 : 1 ≤ min (2 * ℓ) fullP.length := by
        have : 1 ≤ fullP.length := by simp [fullP, maxPathChain]
        omega
      have hm_le : min (2 * ℓ) fullP.length ≤ fullP.length := Nat.min_le_right _ _
      have htake_eq : fullP.take (2 * ℓ) = fullP.take (min (2 * ℓ) fullP.length) := by
        by_cases h : 2 * ℓ ≤ fullP.length
        · simp [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h), List.take_length]
      have hgood : min (2 * ℓ) fullP.length < fullP.length ∨ vEndP ≠ x := by
        rcases hcond with hgt | hne
        · left; omega
        · exact Or.inr hne
      have hcomb := vizing_chainSum_shiftable hF hsh hFcol hαx hβF hm1 hm_le hgood
      rw [← htake_eq] at hcomb
      have hPne : fullP.take (2 * ℓ) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        have : 1 ≤ fullP.length := by simp [fullP, maxPathChain]
        omega
      have hPstart : chainStart (fullP.take (2 * ℓ)) hPne = chainEnd fout.fan hF.1.nonempty := by
        rw [chainStart_eq_getElem_zero]; simp [fullP, maxPathChain]
      have hViz : IsVizingChain G κ φ α fout.color x fout.fan (fullP.take (2 * ℓ)) :=
        ⟨hF, hhopF, by rwa [miss_shift_fan_pivot hF hsh], hβF,
          min (2 * ℓ) fullP.length, hm1, hm_le, htake_eq⟩
      have hlt_imp : (fullP.take (2 * ℓ)).length < 2 * ℓ →
          IsSuccessfulFan G κ φ α fout.color x fout.fan ∧ fullP.take (2 * ℓ) = fullP := by
        intro hlt
        have hlen_lt : fullP.length < 2 * ℓ := by simp only [List.length_take] at hlt; omega
        have hne_x : vEndP ≠ x := hcond.resolve_left (by omega)
        have hsuccF : IsSuccessfulFan G κ φ α fout.color x fout.fan := by
          refine ⟨hhopF, fun hrel => hne_x ?_⟩
          have hαx_ψ : α ∈ G.miss κ (shift φ fout.fan) x := by rwa [miss_shift_fan_pivot hF hsh]
          exact ((bicolorRelated_iff_eq_maxAltPathEnd hsh.shift_proper hαIcc hβIcc
            (fanVEnd_ne_pivot hF) (Or.inr hβF) (Or.inl hαx_ψ)).mp hrel.symm).symm
        exact ⟨hsuccF, List.take_of_length_le (le_of_lt hlen_lt)⟩
      refine ⟨hF, hstart, hsh, hFcol, hPne, hPstart, List.length_take_le _ _, ?_,
        hcomb.1, hcomb.2.1, ?_, Or.inr ⟨hαx, hβx, hViz, ?_⟩⟩
      · have := List.length_take_le (2 * ℓ) fullP; omega
      · intro hlt
        obtain ⟨hsuccF, hPeq⟩ := hlt_imp hlt
        rw [hPeq]
        exact vizing_chainSum_happy hF hsh hFcol hαx hβF hsuccF
      · by_cases hlt : (fullP.take (2 * ℓ)).length < 2 * ℓ
        · exact Or.inr (hlt_imp hlt)
        · left; have := List.length_take_le (2 * ℓ) fullP; omega
    · have hout : firstChain G κ φ e hx ℓ =
          ⟨F', fullP'.take (2 * ℓ), α, fout.color,
            fout.steps + (fullP.take (2 * ℓ)).length + (fullP'.take (2 * ℓ)).length + 1⟩ := by
        unfold firstChain
        dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h hβx, dite_eq_left_of_eq_true (eq_true hmiss_ne)]
        change (if (fanMaxPath G κ φ α fout.color x fout.fan).1.length > 2 * ℓ ∨
            (fanMaxPath G κ φ α fout.color x fout.fan).2 ≠ x then _ else _) = _
        rw [hres, hres']
        exact ite_eq_right_iff.mpr fun h => absurd h hcond
      change ∃ hF : IsFan G x (firstChain G κ φ e hx ℓ).fan, _
      rw [hout]
      dsimp only
      push Not at hcond
      -- `vEndP = x`, so `F` is disappointed, hence `F'` is `(φ, αβ)`-successful!
      have hdisF : ¬ IsSuccessfulFan G κ φ α fout.color x fout.fan := by
        intro hsuccF
        have hαx_ψ : α ∈ G.miss κ (shift φ fout.fan) x := by rwa [miss_shift_fan_pivot hF hsh]
        have hrel : BicolorRelated G (shift φ fout.fan) α fout.color (fanVEnd G x fout.fan hF) x :=
          ⟨G.maxAltPath κ (shift φ fout.fan) α fout.color (fanVEnd G x fout.fan hF),
            Eq.mp (congrArg (G.IsAltPathFrom (shift φ fout.fan) α fout.color
              (fanVEnd G x fout.fan hF) · _) hcond.2)
              (G.maxAltPath_spec hsh.shift_proper hαIcc hβIcc (Or.inr hβF)).1⟩
        exact hsuccF.2 hrel.symm
      have hsuccF' : IsSuccessfulFan G κ φ α fout.color x F' := hor.resolve_left hdisF
      have hsh' : IsShiftable G κ φ F' := hhopF'.2.1
      have hne_x' : vEndP' ≠ x := by
        intro heq
        have hrel : BicolorRelated G (shift φ F') α fout.color (fanVEnd G x F' hF') x :=
          ⟨G.maxAltPath κ (shift φ F') α fout.color (fanVEnd G x F' hF'),
            Eq.mp (congrArg (G.IsAltPathFrom (shift φ F') α fout.color
              (fanVEnd G x F' hF') · _) heq)
              (G.maxAltPath_spec hsh'.shift_proper hαIcc hβIcc (Or.inr hβF')).1⟩
        exact hsuccF'.2 hrel.symm
      have hm1' : 1 ≤ min (2 * ℓ) fullP'.length := by
        have : 1 ≤ fullP'.length := by simp [fullP', maxPathChain]
        omega
      have hm_le' : min (2 * ℓ) fullP'.length ≤ fullP'.length := Nat.min_le_right _ _
      have htake_eq' : fullP'.take (2 * ℓ) = fullP'.take (min (2 * ℓ) fullP'.length) := by
        by_cases h : 2 * ℓ ≤ fullP'.length
        · simp [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h), List.take_length]
      have hcomb' := vizing_chainSum_shiftable hF' hsh' hF'col hαx hβF' hm1' hm_le' (Or.inr hne_x')
      rw [← htake_eq'] at hcomb'
      have hPne' : fullP'.take (2 * ℓ) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        have : 1 ≤ fullP'.length := by simp [fullP', maxPathChain]
        omega
      have hPstart' : chainStart (fullP'.take (2 * ℓ)) hPne' = chainEnd F' hF'.1.nonempty := by
        rw [chainStart_eq_getElem_zero]; simp [fullP', maxPathChain]
      have hViz' : IsVizingChain G κ φ α fout.color x F' (fullP'.take (2 * ℓ)) :=
        ⟨hF', hhopF', by rwa [miss_shift_fan_pivot hF' hsh'], hβF',
          min (2 * ℓ) fullP'.length, hm1', hm_le', htake_eq'⟩
      refine ⟨hF', hF'start, hsh', hF'col, hPne', hPstart', List.length_take_le _ _, ?_,
        hcomb'.1, hcomb'.2.1, ?_, Or.inr ⟨hαx, hβx, hViz', ?_⟩⟩
      · have h1 := List.length_take_le (2 * ℓ) fullP
        have h2 := List.length_take_le (2 * ℓ) fullP'
        omega
      · intro hlt
        have hlen_lt : fullP'.length < 2 * ℓ := by simp only [List.length_take] at hlt; omega
        rw [List.take_of_length_le (le_of_lt hlen_lt)]
        exact vizing_chainSum_happy hF' hsh' hF'col hαx hβF' hsuccF'
      · by_cases hlt : (fullP'.take (2 * ℓ)).length < 2 * ℓ
        · right
          have hlen_lt : fullP'.length < 2 * ℓ := by simp only [List.length_take] at hlt; omega
          exact ⟨hsuccF', List.take_of_length_le (le_of_lt hlen_lt)⟩
        · left; have := List.length_take_le (2 * ℓ) fullP'; omega

/-! ### Lemma 5.3 (`NextChain`) -/

/-- **Lemma 5.3 of [BernshteynD23]** (`arxiv.tex:2536-2580`, multigraph form):
given a proper partial `κ`-edge coloring `φ`, uncolored edge `e`, pivot `x ∈ G.ends e`,
`y = otherEnd(e, x)`, `ℓ ≥ 1`, and colors `α ∈ M(φ, x)`, `β ∈ M(φ, y)` with **`β ∉ M(φ, x)`**,
`nextChain G κ φ e hx ℓ α β` returns `(F̃, P̃, γ, δ, steps)` such that:
* `F̃` is a `φ`-shiftable fan with `Start(F̃) = e`, `Pivot(F̃) = x`, all edges of `F̃.tail` colored,
  and **no edge of `F̃` is colored `α` or `β` under `φ`**;
* `P̃ ≠ []`, `Start(P̃) = End(F̃)`, `P̃.length ≤ 2 * ℓ`, `steps ≤ G.deg x + 4 * ℓ + 1`;
* if `vEnd(F̃) = y` (`vStart(F̃)`), then we are not in the `{γ, δ} = {α, β}` branch (key
  multigraph property for Lemma 5.7);
* and one of the four cases of Lemma 5.3 holds:
  1. `F̃` is `φ`-happy and `P̃ = [End(F̃)]`;
  2. `γ = α ∧ δ = β`, `F̃ + P̃` is a Vizing chain with `P̃ = fullP.take (2 * ℓ)` (and
     `vEnd(F̃) ≠ y`);
  3. `{γ, δ} ∩ {α, β} = ∅`, `γ ∈ M(φ, x)`, `δ ∉ M(φ, x)`, `F̃ + P̃` is a Vizing chain with
     `P̃.length = 2 * ℓ` and `F̃ + P̃` is `φ`-shiftable;
  4. `{γ, δ} ∩ {α, β} = ∅`, `γ ∈ M(φ, x)`, `δ ∉ M(φ, x)`, `F̃ + P̃` is a Vizing chain with
     `F̃` `(φ, γδ)`-successful and `P̃ = fullP` (hence `F̃ + P̃` is `φ`-happy).

Departure from [BernshteynD23] and [Dhawan24]: [BernshteynD23, Lemma 5.3] (`arxiv.tex:2536-2543`)
and [Dhawan24, Appendix A] omit the precondition `β ∉ M(φ, x)`. Without it, `NextFan` can return
`δ ∉ M(φ, x) ∪ {β}` and line 7 of `NextChain` picks `γ = min(M(φ, x) \ {α})`, which can equal
`β`, violating `{γ, δ} ∩ {α, β} = ∅`. Adding `β ∉ M(φ, x)` (proved for the caller in Lemma 5.4)
repairs the lemma. See `corrections/cited.md`, "[BernshteynD23], Lemma 5.3 and Algorithm 5.2". -/
theorem lemma_5_3 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e)
    {ℓ α β : ℕ} (hℓ : 1 ≤ ℓ)
    (hαx : α ∈ G.miss κ φ x) (hβx : β ∉ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx)) :
    let out := nextChain G κ φ e hx ℓ α β
    ∃ hF : IsFan G x out.fan,
      chainStart out.fan hF.1.nonempty = e ∧
      IsShiftable G κ φ out.fan ∧
      (∀ e' ∈ out.fan.tail, φ e' ≠ none) ∧
      (∀ e' ∈ out.fan, φ e' ≠ some α ∧ φ e' ≠ some β) ∧
      ∃ hPne : out.path ≠ [],
      chainStart out.path hPne = chainEnd out.fan hF.1.nonempty ∧
      out.path.length ≤ 2 * ℓ ∧
      out.steps ≤ G.deg x + 4 * ℓ + 1 ∧
      ((IsHappyChain G κ φ out.fan ∧ out.path = [chainEnd out.fan hF.1.nonempty]) ∨
       (out.alpha = α ∧ out.beta = β ∧ fanVEnd G x out.fan hF ≠ G.otherEnd hx ∧
        IsVizingChain G κ φ α β x out.fan out.path ∧
        out.path = (maxPathChain G κ (shift φ out.fan) α β
          (chainEnd out.fan hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))).take (2 * ℓ)) ∨
       (out.alpha ∈ G.miss κ φ x ∧ out.beta ∉ G.miss κ φ x ∧
        out.alpha ≠ α ∧ out.alpha ≠ β ∧ out.beta ≠ α ∧ out.beta ≠ β ∧
        IsVizingChain G κ φ out.alpha out.beta x out.fan out.path ∧
        IsShiftable G κ φ (chainSum out.fan out.path) ∧
        (∀ e' ∈ (chainSum out.fan out.path).tail, φ e' ≠ none) ∧
        (out.path.length = 2 * ℓ ∨
         (IsSuccessfulFan G κ φ out.alpha out.beta x out.fan ∧
          out.path = maxPathChain G κ (shift φ out.fan) out.alpha out.beta
            (chainEnd out.fan hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty)) ∧
          IsHappyChain G κ φ (chainSum out.fan out.path))))) := by
  obtain ⟨hF, hj1, hstart, hsh, hFcol, hno_αβ, hjle, hsteps, hδ_end, hend_ne_β, hcases⟩ :=
    lemma_A_2 hφ hκ hμ he hnone hx hαx hβy
  set fout := nextVizingFan G κ φ e hx β
  have hmiss_erase_ne : ((G.miss κ φ x).erase α).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := G.card_miss_add_deg hφ x
    have h2 := hκ x
    have h3 : 1 ≤ (G.uncoloredIncident φ x).card :=
      Finset.card_pos.mpr ⟨e, EdgeGraph.mem_uncoloredIncident.mpr ⟨he, hx, hnone⟩⟩
    have h4 : 1 ≤ μ := by
      have hm1 : 1 ≤ G.mult x (G.otherEnd hx) :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, (G.otherEnd_spec hx).symm⟩⟩
      exact le_trans hm1 (hμ x (G.otherEnd hx))
    have her := Finset.card_erase_add_one hαx
    omega
  have getLastD_eq : ∀ (l : List E) (h : l ≠ []), l.getLastD e = chainEnd l h := fun l h => by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; rfl
  rcases hcases with ⟨_, hδx, hhappy⟩ | ⟨_, hδβ, hδx, hhop, hβF⟩ | ⟨hjlt, hδneβ, hδx, hsucc_all⟩
  · have hout : nextChain G κ φ e hx ℓ α β =
        ⟨fout.fan, [chainEnd fout.fan hF.1.nonempty], fout.color, fout.color, fout.steps + 1⟩ := by
      unfold nextChain
      dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hδx h, getLastD_eq fout.fan hF.1.nonempty]
    change ∃ hF : IsFan G x (nextChain G κ φ e hx ℓ α β).fan, _
    rw [hout]
    dsimp only
    exact ⟨hF, hstart, hsh, hFcol, hno_αβ, by simp, by simp [chainStart], by simp; omega,
      by omega, Or.inl ⟨hhappy, rfl⟩⟩
  · have hres := fanMaxPath_of_isFan (κ := κ) (φ := φ) (α := α) (β := β) hF
    let fullP := maxPathChain G κ (shift φ fout.fan) α β
      (chainEnd fout.fan hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))
    have hout : nextChain G κ φ e hx ℓ α β =
        ⟨fout.fan, fullP.take (2 * ℓ), α, β, fout.steps + (fullP.take (2 * ℓ)).length + 1⟩ := by
      unfold nextChain
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h hδx, ite_eq_left_iff.mpr fun h => absurd hδβ h]
      rw [hres]
    change ∃ hF : IsFan G x (nextChain G κ φ e hx ℓ α β).fan, _
    rw [hout]
    dsimp only
    have hm1 : 1 ≤ min (2 * ℓ) fullP.length := by
      have : 1 ≤ fullP.length := by simp [fullP, maxPathChain]
      omega
    have hm_le : min (2 * ℓ) fullP.length ≤ fullP.length := Nat.min_le_right _ _
    have htake_eq : fullP.take (2 * ℓ) = fullP.take (min (2 * ℓ) fullP.length) := by
      by_cases h : 2 * ℓ ≤ fullP.length
      · simp [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h), List.take_length]
    have hPne : fullP.take (2 * ℓ) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this
      have : 1 ≤ fullP.length := by simp [fullP, maxPathChain]
      omega
    have hPstart : chainStart (fullP.take (2 * ℓ)) hPne = chainEnd fout.fan hF.1.nonempty := by
      rw [chainStart_eq_getElem_zero]; simp [fullP, maxPathChain]
    have hViz : IsVizingChain G κ φ α β x fout.fan (fullP.take (2 * ℓ)) :=
      ⟨hF, hhop, by rwa [miss_shift_fan_pivot hF hsh], hβF,
        min (2 * ℓ) fullP.length, hm1, hm_le, htake_eq⟩
    have hne_y : fanVEnd G x fout.fan hF ≠ G.otherEnd hx := fun heq => hend_ne_β heq hδβ
    refine ⟨hF, hstart, hsh, hFcol, hno_αβ, hPne, hPstart, List.length_take_le _ _, ?_,
      Or.inr (Or.inl ⟨rfl, rfl, hne_y, hViz, rfl⟩)⟩
    have := List.length_take_le (2 * ℓ) fullP; omega
  · let γ := ((G.miss κ φ x).erase α).min' hmiss_erase_ne
    have hγ_mem : γ ∈ (G.miss κ φ x).erase α := Finset.min'_mem _ hmiss_erase_ne
    have hγneα : γ ≠ α := (Finset.mem_erase.mp hγ_mem).1
    have hγx : γ ∈ G.miss κ φ x := (Finset.mem_erase.mp hγ_mem).2
    have hγneβ : γ ≠ β := fun h => hβx (h ▸ hγx)
    have hδneα : fout.color ≠ α := fun h => hδx (h ▸ hαx)
    obtain ⟨hhopF, hhopF', hδF, hδF', hor⟩ := hsucc_all γ hγ_mem
    let F' := fout.fan.take fout.idx
    have hF' : IsFan G x F' := hF.take hj1
    have hF'start : chainStart F' hF'.1.nonempty = e := by
      have h0 : F'[0]'(List.length_pos_iff.mpr hF'.1.nonempty) =
          fout.fan[0]'(List.length_pos_iff.mpr hF.1.nonempty) := List.getElem_take
      rw [chainStart_eq_getElem_zero, h0, ← chainStart_eq_getElem_zero hF.1.nonempty, hstart]
    have hF'col : ∀ e' ∈ F'.tail, φ e' ≠ none := fun e' he' =>
      hFcol e' ((List.take_sublist _ _).tail.subset he')
    have hno_αβ' : ∀ e' ∈ F', φ e' ≠ some α ∧ φ e' ≠ some β := fun e' he' =>
      hno_αβ e' (List.mem_of_mem_take he')
    have hres := fanMaxPath_of_isFan (κ := κ) (φ := φ) (α := γ) (β := fout.color) hF
    have hres' := fanMaxPath_of_isFan (κ := κ) (φ := φ) (α := γ) (β := fout.color) hF'
    let fullP := maxPathChain G κ (shift φ fout.fan) γ fout.color
      (chainEnd fout.fan hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))
    let fullP' := maxPathChain G κ (shift φ F') γ fout.color
      (chainEnd F' hF'.1.nonempty) (hF'.2 _ (chainEnd_mem hF'.1.nonempty))
    let vEndP := G.maxAltPathEnd κ (shift φ fout.fan) γ fout.color (fanVEnd G x fout.fan hF)
    let vEndP' := G.maxAltPathEnd κ (shift φ F') γ fout.color (fanVEnd G x F' hF')
    have hγIcc : γ ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hγx).1
    have hδIcc : fout.color ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hδ_end).1
    by_cases hcond : fullP.length > 2 * ℓ ∨ vEndP ≠ x
    · have hout : nextChain G κ φ e hx ℓ α β =
          ⟨fout.fan, fullP.take (2 * ℓ), γ, fout.color,
            fout.steps + (fullP.take (2 * ℓ)).length + 1⟩ := by
        unfold nextChain
        dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h hδx,
          ite_eq_right_iff.mpr fun h => absurd h hδneβ,
          dite_eq_left_of_eq_true (eq_true hmiss_erase_ne)]
        change (if (fanMaxPath G κ φ γ fout.color x fout.fan).1.length > 2 * ℓ ∨
            (fanMaxPath G κ φ γ fout.color x fout.fan).2 ≠ x then _ else _) = _
        rw [hres, hres']
        exact ite_eq_left_iff.mpr fun h => absurd hcond h
      change ∃ hF : IsFan G x (nextChain G κ φ e hx ℓ α β).fan, _
      rw [hout]
      dsimp only
      have hm1 : 1 ≤ min (2 * ℓ) fullP.length := by
        have : 1 ≤ fullP.length := by simp [fullP, maxPathChain]
        omega
      have hm_le : min (2 * ℓ) fullP.length ≤ fullP.length := Nat.min_le_right _ _
      have htake_eq : fullP.take (2 * ℓ) = fullP.take (min (2 * ℓ) fullP.length) := by
        by_cases h : 2 * ℓ ≤ fullP.length
        · simp [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h), List.take_length]
      have hgood : min (2 * ℓ) fullP.length < fullP.length ∨ vEndP ≠ x := by
        rcases hcond with hgt | hne
        · left; omega
        · exact Or.inr hne
      have hcomb := vizing_chainSum_shiftable hF hsh hFcol hγx hδF hm1 hm_le hgood
      rw [← htake_eq] at hcomb
      have hPne : fullP.take (2 * ℓ) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        have : 1 ≤ fullP.length := by simp [fullP, maxPathChain]
        omega
      have hPstart : chainStart (fullP.take (2 * ℓ)) hPne = chainEnd fout.fan hF.1.nonempty := by
        rw [chainStart_eq_getElem_zero]; simp [fullP, maxPathChain]
      have hViz : IsVizingChain G κ φ γ fout.color x fout.fan (fullP.take (2 * ℓ)) :=
        ⟨hF, hhopF, by rwa [miss_shift_fan_pivot hF hsh], hδF,
          min (2 * ℓ) fullP.length, hm1, hm_le, htake_eq⟩
      refine ⟨hF, hstart, hsh, hFcol, hno_αβ, hPne, hPstart, List.length_take_le _ _, ?_,
        Or.inr (Or.inr ⟨hγx, hδx, hγneα, hγneβ, hδneα, hδneβ, hViz, hcomb.1, hcomb.2.1, ?_⟩)⟩
      · have := List.length_take_le (2 * ℓ) fullP; omega
      · by_cases hlt : (fullP.take (2 * ℓ)).length < 2 * ℓ
        · right
          have hlen_lt : fullP.length < 2 * ℓ := by simp only [List.length_take] at hlt; omega
          have hne_x : vEndP ≠ x := hcond.resolve_left (by omega)
          have hsuccF : IsSuccessfulFan G κ φ γ fout.color x fout.fan := by
            refine ⟨hhopF, fun hrel => hne_x ?_⟩
            have hγx_ψ : γ ∈ G.miss κ (shift φ fout.fan) x := by rwa [miss_shift_fan_pivot hF hsh]
            exact ((bicolorRelated_iff_eq_maxAltPathEnd hsh.shift_proper hγIcc hδIcc
              (fanVEnd_ne_pivot hF) (Or.inr hδF) (Or.inl hγx_ψ)).mp hrel.symm).symm
          have hPeq : fullP.take (2 * ℓ) = fullP := List.take_of_length_le (le_of_lt hlen_lt)
          exact ⟨hsuccF, hPeq, hPeq.symm ▸ vizing_chainSum_happy hF hsh hFcol hγx hδF hsuccF⟩
        · left; have := List.length_take_le (2 * ℓ) fullP; omega
    · have hout : nextChain G κ φ e hx ℓ α β =
          ⟨F', fullP'.take (2 * ℓ), γ, fout.color,
            fout.steps + (fullP.take (2 * ℓ)).length + (fullP'.take (2 * ℓ)).length + 1⟩ := by
        unfold nextChain
        dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h hδx,
          ite_eq_right_iff.mpr fun h => absurd h hδneβ,
          dite_eq_left_of_eq_true (eq_true hmiss_erase_ne)]
        change (if (fanMaxPath G κ φ γ fout.color x fout.fan).1.length > 2 * ℓ ∨
            (fanMaxPath G κ φ γ fout.color x fout.fan).2 ≠ x then _ else _) = _
        rw [hres, hres']
        exact ite_eq_right_iff.mpr fun h => absurd h hcond
      change ∃ hF : IsFan G x (nextChain G κ φ e hx ℓ α β).fan, _
      rw [hout]
      dsimp only
      push Not at hcond
      have hdisF : ¬ IsSuccessfulFan G κ φ γ fout.color x fout.fan := by
        intro hsuccF
        have hrel : BicolorRelated G (shift φ fout.fan) γ fout.color (fanVEnd G x fout.fan hF) x :=
          ⟨G.maxAltPath κ (shift φ fout.fan) γ fout.color (fanVEnd G x fout.fan hF),
            Eq.mp (congrArg (G.IsAltPathFrom (shift φ fout.fan) γ fout.color
              (fanVEnd G x fout.fan hF) · _) hcond.2)
              (G.maxAltPath_spec hsh.shift_proper hγIcc hδIcc (Or.inr hδF)).1⟩
        exact hsuccF.2 hrel.symm
      have hsuccF' : IsSuccessfulFan G κ φ γ fout.color x F' := hor.resolve_left hdisF
      have hsh' : IsShiftable G κ φ F' := hhopF'.2.1
      have hne_x' : vEndP' ≠ x := by
        intro heq
        have hrel : BicolorRelated G (shift φ F') γ fout.color (fanVEnd G x F' hF') x :=
          ⟨G.maxAltPath κ (shift φ F') γ fout.color (fanVEnd G x F' hF'),
            Eq.mp (congrArg (G.IsAltPathFrom (shift φ F') γ fout.color
              (fanVEnd G x F' hF') · _) heq)
              (G.maxAltPath_spec hsh'.shift_proper hγIcc hδIcc (Or.inr hδF')).1⟩
        exact hsuccF'.2 hrel.symm
      have hm1' : 1 ≤ min (2 * ℓ) fullP'.length := by
        have : 1 ≤ fullP'.length := by simp [fullP', maxPathChain]
        omega
      have hm_le' : min (2 * ℓ) fullP'.length ≤ fullP'.length := Nat.min_le_right _ _
      have htake_eq' : fullP'.take (2 * ℓ) = fullP'.take (min (2 * ℓ) fullP'.length) := by
        by_cases h : 2 * ℓ ≤ fullP'.length
        · simp [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h), List.take_length]
      have hcomb' := vizing_chainSum_shiftable hF' hsh' hF'col hγx hδF' hm1' hm_le' (Or.inr hne_x')
      rw [← htake_eq'] at hcomb'
      have hPne' : fullP'.take (2 * ℓ) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        have : 1 ≤ fullP'.length := by simp [fullP', maxPathChain]
        omega
      have hPstart' : chainStart (fullP'.take (2 * ℓ)) hPne' = chainEnd F' hF'.1.nonempty := by
        rw [chainStart_eq_getElem_zero]; simp [fullP', maxPathChain]
      have hViz' : IsVizingChain G κ φ γ fout.color x F' (fullP'.take (2 * ℓ)) :=
        ⟨hF', hhopF', by rwa [miss_shift_fan_pivot hF' hsh'], hδF',
          min (2 * ℓ) fullP'.length, hm1', hm_le', htake_eq'⟩
      refine ⟨hF', hF'start, hsh', hF'col, hno_αβ', hPne', hPstart', List.length_take_le _ _, ?_,
        Or.inr (Or.inr ⟨hγx, hδx, hγneα, hγneβ, hδneα, hδneβ, hViz', hcomb'.1, hcomb'.2.1, ?_⟩)⟩
      · have h1 := List.length_take_le (2 * ℓ) fullP
        have h2 := List.length_take_le (2 * ℓ) fullP'
        omega
      · by_cases hlt : (fullP'.take (2 * ℓ)).length < 2 * ℓ
        · right
          have hlen_lt : fullP'.length < 2 * ℓ := by simp only [List.length_take] at hlt; omega
          have hPeq : fullP'.take (2 * ℓ) = fullP' := List.take_of_length_le (le_of_lt hlen_lt)
          exact ⟨hsuccF', hPeq, hPeq.symm ▸ vizing_chainSum_happy hF' hsh' hF'col hγx hδF' hsuccF'⟩
        · left; have := List.length_take_le (2 * ℓ) fullP'; omega

end Vizing.MSVA
