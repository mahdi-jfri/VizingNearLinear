module

public import Vizing.Multi.MultiVizingFan

/-!
# Vizing chains in multigraphs (`Vizing(F)`) (Appendix A.1)

This file formalizes the paragraph "Vizing Chains in Multigraphs" (`vizing-for-multi.tex`,
lines 49–50) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), supplying the full multigraph proof
(which the paper omits as "by a similar argument to the case of simple graphs"):

* `multiVizingColor`, `multiVizingRepeatIndex`: deterministic choice of the witness color `c`
  (`c ∈ C_k ∩ miss_χ(u)` if `F` is trivial, or `c ∈ C_k ∩ (C_1 ∪ … ∪ C_{k-1})` otherwise) and the
  unique leaf index `j < k - 1` with `c ∈ C_j`.
* `multiVizingPath`, `multiVizingPathEnd`: the alternating path `P` (empty if `F` is trivial,
  otherwise the maximal `{α, c}`-alternating path starting at `u`).
* `multiVizing`: Lean model of `Vizing(F)` for multigraphs, counting model steps.
* `multiVizing_spec` and **`multiVizing_extends`** (multigraph analogue of Lemma 4.2): extends `χ`
  to `e_1` in `O(Δ + |P|)` steps (`≤ 3 · Δ + |P| + 1` when `μ ≤ Δ`), together with exact newly
  colored edge and palette-removal characterizations used by Lemma A.6.

### Differences from the simple-graph proof (Lemma 4.2)

1. **First edge of `P`**: in a simple-graph Vizing fan, `P[0]` is necessarily the fan edge
   `(u, v_{j+1})`. In a multigraph Vizing fan, `c ∈ C_j` is only one of `μ` missing colors at
   `v_j`, so the unique `c`-colored edge incident to `u` (`P[0]`) need not belong to `F` at all
   (it may be a parallel edge or go to a vertex outside `F`), and if it does belong to `F` as
   `e_r`, then `p(r) = j` (hence `r > j`) but `e_r` need not lie on the parent chain of `v_k`.
2. **Tree rotation instead of prefix rotation**: both cases rotate along the parent chain of `p`
   rather than a contiguous prefix `1, …, j` or `1, …, k`.
3. **Other colors in `C_j`**: when `P` ends at `v_j` (Case 2), the parent chain of `v_k` may visit
   `v_j` via a child edge `e_r` whose color is `d ∈ C_j \ {c}` (not `P[0]`) as well as via `P[0]`;
   such an edge is outside `P` and satisfies `d ∉ {α, c}`, so `d` remains in `miss_{χ₁}(v_j)`.
-/

@[expose] public section

namespace Vizing

namespace MultiVizingFan

variable {V E : Type*}

/-- The union `C_1 ∪ … ∪ C_{k-1}` of the color sets of the first `k - 1` leaves of `F`. -/
def initColorsUnion (F : MultiVizingFan V E) : Finset ℕ :=
  F.leaves.dropLast.foldr (fun l s => l.colors ∪ s) ∅

theorem mem_initColorsUnion {F : MultiVizingFan V E} {c : ℕ} :
    c ∈ F.initColorsUnion ↔
      ∃ (i : ℕ) (hi : i + 1 < F.leaves.length), c ∈ (F.leaves[i]'(by omega)).colors := by
  have hfold : ∀ (ls : List (MultiFanLeaf V E)),
      c ∈ ls.foldr (fun l s => l.colors ∪ s) ∅ ↔ ∃ l ∈ ls, c ∈ l.colors := by
    intro ls
    induction ls with
    | nil => simp
    | cons a t ih => simp [ih]
  rw [initColorsUnion, hfold]
  constructor
  · rintro ⟨l, hl, hcl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i + 1 < F.leaves.length := by simp only [List.length_dropLast] at hi; omega
    refine ⟨i, hi', ?_⟩
    simpa [List.getElem_dropLast] using hcl
  · rintro ⟨i, hi, hci⟩
    have hi_dl : i < F.leaves.dropLast.length := by simp; omega
    refine ⟨F.leaves.dropLast[i]'hi_dl, List.getElem_mem hi_dl, ?_⟩
    simpa [List.getElem_dropLast] using hci

end MultiVizingFan

namespace EdgeGraph

variable {V E : Type*}

/-- The chosen color `c` for `Vizing(F)` on a multigraph Vizing fan `F`:
if `F` is trivial, the minimum color in `C_k ∩ miss_χ(u)`;
otherwise, the minimum color in `C_k ∩ (C_1 ∪ … ∪ C_{k-1})`. -/
def multiVizingColor [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : ℕ :=
  if h : (F.lastColors ∩ G.miss κ χ F.center).Nonempty then
    (F.lastColors ∩ G.miss κ χ F.center).min' h
  else if h' : (F.lastColors ∩ F.initColorsUnion).Nonempty then
    (F.lastColors ∩ F.initColorsUnion).min' h'
  else 0

/-- The unique index `j < F.leaves.length - 1` such that `multiVizingColor ∈ C_j`. -/
def multiVizingRepeatIndex [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : ℕ :=
  let c := G.multiVizingColor κ χ F
  F.leaves.dropLast.findIdx fun l => decide (c ∈ l.colors)

/-- The alternating path `P` considered by `Vizing(F)` for a multigraph Vizing fan `F`:
empty if `F` is trivial, otherwise the maximal `{α, c}`-alternating path starting at `u`. -/
noncomputable def multiVizingPath [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : List E :=
  if F.IsTrivial G κ χ then []
  else G.maxAltPath κ χ F.prime (G.multiVizingColor κ χ F) F.center

/-- The far endpoint of `multiVizingPath` (`F.center` when `F` is trivial). -/
noncomputable def multiVizingPathEnd [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : V :=
  if F.IsTrivial G κ χ then F.center
  else G.maxAltPathEnd κ χ F.prime (G.multiVizingColor κ χ F) F.center

/-- **`Vizing(F)` for multigraphs** (Appendix A.1, "Vizing Chains in Multigraphs").
Given a multigraph Vizing fan `F = (u, α), (v₁, e₁, C₁), …, (v_k, e_k, C_k)`, returns
`(χ', steps)` where `χ'` extends `χ` to `e₁` by flipping `P` (if non-trivial) and rotating along
the appropriate parent chain in `F`, and `steps` counts the model steps (`O(Δ + |P|)`). -/
noncomputable def multiVizing [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : (E → Option ℕ) × ℕ :=
  let c := G.multiVizingColor κ χ F
  if F.IsTrivial G κ χ then
    let k1 := F.leaves.length - 1
    if hk1 : k1 < F.leaves.length then
      let χrot := rotateMultiFan χ F k1
      (Function.update χrot (F.leaves[k1]'hk1).edge (some c),
        F.lastColors.card + (F.parentChain k1).length + 1)
    else (χ, 1)
  else
    let P := G.multiVizingPath κ χ F
    let y := G.multiVizingPathEnd κ χ F
    let χ₁ := flipPath χ F.prime c P
    let j := G.multiVizingRepeatIndex κ χ F
    let scanCost := F.leaves.length * F.lastColors.card
    if hj : j < F.leaves.length then
      if y ≠ (F.leaves[j]'hj).vertex then
        let χrot := rotateMultiFan χ₁ F j
        (Function.update χrot (F.leaves[j]'hj).edge (some c),
          P.length + scanCost + (F.parentChain j).length + 1)
      else
        let k1 := F.leaves.length - 1
        if hk1 : k1 < F.leaves.length then
          let χrot := rotateMultiFan χ₁ F k1
          (Function.update χrot (F.leaves[k1]'hk1).edge (some c),
            P.length + scanCost + (F.parentChain k1).length + 1)
        else (χ₁, P.length + 1)
    else (χ₁, P.length + 1)

/-! ### Properties of `multiVizingColor`, `multiVizingRepeatIndex`, and `multiVizingPath` -/

theorem multiVizingColor_trivial_spec [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (htriv : F.IsTrivial G κ χ) :
    G.multiVizingColor κ χ F ∈ F.lastColors ∧
    G.multiVizingColor κ χ F ∈ G.miss κ χ F.center := by
  dsimp only [MultiVizingFan.IsTrivial] at htriv
  have hmem : G.multiVizingColor κ χ F ∈ F.lastColors ∩ G.miss κ χ F.center := by
    simp only [multiVizingColor, htriv, ↓reduceDIte]
    exact Finset.min'_mem _ htriv
  exact Finset.mem_inter.mp hmem

theorem multiVizingColor_nontrivial_spec [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingColor κ χ F ∈ F.lastColors ∧
    G.multiVizingColor κ χ F ∈ F.initColorsUnion := by
  obtain ⟨c₀, hc₀_last, j, hj, hc₀_j, _⟩ := hF.exists_unique_repeat hnt
  dsimp only [MultiVizingFan.IsTrivial] at hnt
  have hne : (F.lastColors ∩ F.initColorsUnion).Nonempty :=
    ⟨c₀, Finset.mem_inter.mpr ⟨hc₀_last, MultiVizingFan.mem_initColorsUnion.mpr ⟨j, hj, hc₀_j⟩⟩⟩
  have hmem : G.multiVizingColor κ χ F ∈ F.lastColors ∩ F.initColorsUnion := by
    simp only [multiVizingColor, hnt, ↓reduceDIte, hne]
    exact Finset.min'_mem _ hne
  exact Finset.mem_inter.mp hmem

theorem multiVizingRepeatIndex_spec [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    ∃ hlt : G.multiVizingRepeatIndex κ χ F + 1 < F.leaves.length,
      G.multiVizingColor κ χ F ∈ (F.leaves[G.multiVizingRepeatIndex κ χ F]'(by omega)).colors := by
  obtain ⟨_, hc_init⟩ := multiVizingColor_nontrivial_spec hF hnt
  obtain ⟨j₀, hj₀, hcj₀⟩ := MultiVizingFan.mem_initColorsUnion.mp hc_init
  have hex : ∃ l ∈ F.leaves.dropLast, decide (G.multiVizingColor κ χ F ∈ l.colors) = true := by
    have hj_dl : j₀ < F.leaves.dropLast.length := by simp; omega
    refine ⟨F.leaves.dropLast[j₀]'hj_dl, List.getElem_mem hj_dl, ?_⟩
    simpa [List.getElem_dropLast] using hcj₀
  have hlt_dl : G.multiVizingRepeatIndex κ χ F < F.leaves.dropLast.length :=
    List.findIdx_lt_length.mpr hex
  have hlt : G.multiVizingRepeatIndex κ χ F + 1 < F.leaves.length := by
    simp only [List.length_dropLast] at hlt_dl; omega
  have hpred : G.multiVizingColor κ χ F ∈ (F.leaves[G.multiVizingRepeatIndex κ χ F]'(by omega)).colors := by
    have h := List.findIdx_getElem (p := fun l : MultiFanLeaf V E => decide (G.multiVizingColor κ χ F ∈ l.colors))
      (xs := F.leaves.dropLast) (w := hlt_dl)
    have hget : F.leaves.dropLast[G.multiVizingRepeatIndex κ χ F]'hlt_dl =
        F.leaves[G.multiVizingRepeatIndex κ χ F]'(by omega) := List.getElem_dropLast hlt_dl
    simp only [decide_eq_true_eq] at h
    exact hget ▸ h
  exact ⟨hlt, hpred⟩

theorem multiVizingPath_spec [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ) :
    let c := G.multiVizingColor κ χ F
    let P := G.multiVizingPath κ χ F
    let y := G.multiVizingPathEnd κ χ F
    G.IsMaxAltPathFrom κ χ F.prime c F.center y P ∧
    P ≠ [] ∧
    c ∉ G.miss κ χ F.center ∧
    c ∈ Finset.Icc 1 κ ∧
    F.prime ∈ Finset.Icc 1 κ := by
  obtain ⟨hj1, hcj⟩ := multiVizingRepeatIndex_spec hF hnt
  set c := G.multiVizingColor κ χ F
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hF.prime_miss).1
  have hc_miss_vj : c ∈ G.miss κ χ (F.leaves[G.multiVizingRepeatIndex κ χ F]'(by omega)).vertex :=
    hF.leaf_colors_miss _ (List.getElem_mem (by omega)) hcj
  have hc_Icc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hc_miss_vj).1
  have hc_not_u : c ∉ G.miss κ χ F.center :=
    Finset.disjoint_left.mp (hF.init_disjoint_miss _ hj1) hcj
  have hP_spec : G.IsMaxAltPathFrom κ χ F.prime c F.center
      (G.multiVizingPathEnd κ χ F) (G.multiVizingPath κ χ F) := by
    simp only [multiVizingPath, multiVizingPathEnd, hnt, ↓reduceIte]
    exact maxAltPath_spec hχ hα_Icc hc_Icc (Or.inl hF.prime_miss)
  have hP_ne : G.multiVizingPath κ χ F ≠ [] := by
    intro hnil
    exact hc_not_u (hP_spec.2.1 hnil).2
  exact ⟨hP_spec, hP_ne, hc_not_u, hc_Icc, hα_Icc⟩

/-! ### Helper: how fan edges interact with the alternating path `P` -/

/-- If an edge `e_r` (`0 < r < k`) of `F` lies on `P`, then `χ(e_r) = some c` and `p(r) = j`
(hence `j < r`). Conversely, if `e_r ∉ P`, then `χ(e_r) = some d` with `d ∉ {α, c}`. -/
private theorem fan_edge_path_dichotomy [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {c : ℕ} {j : ℕ} (hj1 : j + 1 < F.leaves.length)
    (hcj : c ∈ (F.leaves[j]'(by omega)).colors) {P : List E} {y : V}
    (hP_spec : G.IsMaxAltPathFrom κ χ F.prime c F.center y P) (hP_ne : P ≠ []) :
    ((F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ∉ P) ∧
    (∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].edge ∈ P →
      χ F.leaves[r].edge = some c ∧ F.leaves[r].parent = j) ∧
    (∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].edge ∉ P →
      χ F.leaves[r].edge ≠ some F.prime ∧ χ F.leaves[r].edge ≠ some c) := by
  have hP0_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
  obtain ⟨halt, _⟩ := hP_spec.first_altColors_of_miss hF.prime_miss hP_ne
  obtain ⟨vs, hw, hhead, _, _⟩ := hP_spec.1.1
  have hvl := hw.1
  have hv0 : vs[0]'(by omega) = F.center := by
    cases vs with
    | nil => simp at hvl
    | cons a t => simpa using hhead
  have he0 := hw.2 0 hP0_pos
  have hu0 : F.center ∈ G.ends (P[0]'hP0_pos) := by
    rw [he0.2, hv0]; exact Sym2.mem_mk_left _ _
  have hc0 : χ (P[0]'hP0_pos) = some c := by simpa using halt 0 hP0_pos
  refine ⟨?_, ?_, ?_⟩
  · -- `e_0 ∉ P` since `χ(e_0) = none`
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have h0 := hF.first_uncolored
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, h0] at hcP; simp at hcP
    · have hcP := hb i hi; rw [heq, h0] at hcP; simp at hcP
  · -- `e_r ∈ P` (`0 < r`) implies `χ(e_r) = some c` and `p(r) = j`
    intro r hr hpos hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hmr := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr)
    have hur : F.center ∈ G.ends F.leaves[r].edge := by rw [hmr.2]; exact Sym2.mem_mk_left _ _
    have hne_α : χ F.leaves[r].edge ≠ some F.prime :=
      (mem_miss.mp hF.prime_miss).2 _ hmr.1 hur
    have hcr : χ F.leaves[r].edge = some c := by
      rcases hP_spec.1.2 with ha | hb
      · have hcP := ha i hi; rw [heq] at hcP
        split_ifs at hcP
        · exact absurd hcP hne_α
        · exact hcP
      · have hcP := hb i hi; rw [heq] at hcP
        split_ifs at hcP
        · exact hcP
        · exact absurd hcP hne_α
    exact ⟨hcr, hF.parent_unique hr hpos hj1 hcr hcj⟩
  · -- `e_r ∉ P` (`0 < r`) implies `χ(e_r) ≠ some α` and `χ(e_r) ≠ some c`
    intro r hr _ hnot
    have hmr := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr)
    have hur : F.center ∈ G.ends F.leaves[r].edge := by rw [hmr.2]; exact Sym2.mem_mk_left _ _
    refine ⟨(mem_miss.mp hF.prime_miss).2 _ hmr.1 hur, fun hcr => ?_⟩
    have heq := hχ.eq_of_mem_ends_color hmr.1 he0.1 hur hu0 hcr hc0
    exact hnot (heq ▸ List.getElem_mem hP0_pos)

/-- Flipping an `{α, c}`-path never removes any color `d ∉ {α, c}` from `miss(w)`. -/
private theorem mem_miss_flipPath_of_ne_colors [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {α c : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hc : c ∈ Finset.Icc 1 κ) {u y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α c u y P) {w : V} {d : ℕ}
    (hd : d ∈ G.miss κ χ w) (hdα : d ≠ α) (hdc : d ≠ c) :
    d ∈ G.miss κ (flipPath χ α c P) w := by
  by_contra hnot
  obtain ⟨_, _, h_ab⟩ := hP.mem_sdiff_miss_flipPath hχ hα hc hd hnot
  rcases h_ab with rfl | rfl
  · exact hdα rfl
  · exact hdc rfl

/-! ### Trivial, Case 1, and Case 2 specifications -/

private theorem multiVizing_trivial_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) (htriv : F.IsTrivial G κ χ) :
    let c := G.multiVizingColor κ χ F
    let k1 := F.leaves.length - 1
    let hk1 : k1 < F.leaves.length := by have := List.length_pos_iff.mpr hF.nonempty; omega
    let χ' := Function.update (rotateMultiFan χ F k1) (F.leaves[k1]'hk1).edge (some c)
    G.ExtendsToEdge κ χ χ' (F.firstEdge hF.nonempty) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∉ G.miss κ χ' z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (z = F.center ∧ d = c)) := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hvc := hF.parentChain_isValidRotationChain hk1
  obtain ⟨hc_last, hc_u⟩ := multiVizingColor_trivial_spec htriv
  set c := G.multiVizingColor κ χ F
  have helen := F.parentChainEdges_length hp hk1
  have hvlen := F.parentChainVertices_length hp hk1
  have hspec_ch := F.parentChain_spec hp hk1
  have hch_last : (F.parentChain (F.leaves.length - 1))[(F.parentChain (F.leaves.length - 1)).length - 1]'(by
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil (F.leaves.length - 1)); omega) =
      F.leaves.length - 1 := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil _)]
    exact F.parentChain_getLast _
  have helast_eq : (F.parentChainEdges (F.leaves.length - 1)).getLast hvc.nonempty =
      (F.leaves[F.leaves.length - 1]'hk1).edge := by
    rw [List.getLast_eq_getElem hvc.nonempty,
      F.parentChainEdges_getElem hp hk1 (by have := List.length_pos_iff.mpr hvc.nonempty; omega)]
    have hidx : (F.parentChain (F.leaves.length - 1))[(F.parentChainEdges (F.leaves.length - 1)).length - 1]'(by
        have := List.length_pos_iff.mpr hvc.nonempty; omega) = F.leaves.length - 1 := by
      simpa [helen] using hch_last
    simp only [hidx]
  have hwlast_eq : (F.parentChainVertices (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
      have := List.length_pos_iff.mpr hvc.nonempty; omega) =
      (F.leaves[F.leaves.length - 1]'hk1).vertex := by
    rw [F.parentChainVertices_getElem hp hk1 (by have := List.length_pos_iff.mpr hvc.nonempty; omega)]
    have hidx : (F.parentChain (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
        have := List.length_pos_iff.mpr hvc.nonempty; omega) = F.leaves.length - 1 := by
      simpa [hvlen] using hch_last
    simp only [hidx]
  have hfirst_eq : (F.parentChainEdges (F.leaves.length - 1))[0]'(List.length_pos_iff.mpr hvc.nonempty) =
      F.firstEdge hF.nonempty := by
    rw [F.parentChainEdges_getElem hp hk1 (List.length_pos_iff.mpr hvc.nonempty),
      F.firstEdge_eq_getElem hF.nonempty]
    have h0 : (F.parentChain (F.leaves.length - 1))[0]'(by
        rw [← helen]; exact List.length_pos_iff.mpr hvc.nonempty) = 0 := by
      rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil _)]; exact hspec_ch.1
    simp only [h0]
  have hc_w : c ∈ G.miss κ χ
      ((F.parentChainVertices (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
        have := List.length_pos_iff.mpr hvc.nonempty; omega)) := by
    rw [hwlast_eq]
    rw [F.lastColors_eq_getElem hF.nonempty] at hc_last
    exact hF.leaf_colors_miss _ (List.getElem_mem hk1) hc_last
  obtain ⟨hext, hnew, hrem⟩ := hvc.update_rotateChain_spec hχ hc_u hc_w
  rw [helast_eq, hfirst_eq] at hext hnew
  rw [helast_eq] at hrem
  refine ⟨hext, hnew, fun z d hd hd' => ?_⟩
  rcases hrem z d hd hd' with ⟨rfl, rfl⟩ | ⟨hz, rfl⟩ | ⟨t, ht, hzw, hde⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rw [hwlast_eq] at hz
    rw [F.lastColors_eq_getElem hF.nonempty] at hc_last
    exact Or.inl ⟨F.leaves[F.leaves.length - 1]'hk1, List.getElem_mem hk1, hz, hc_last⟩
  · have ht' : t + 1 < (F.parentChain (F.leaves.length - 1)).length := by rwa [helen] at ht
    obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
    rw [F.parentChainVertices_getElem hp hk1 (by omega)] at hzw
    rw [F.parentChainEdges_getElem hp hk1 ht] at hde
    obtain ⟨_, c₀, hc₀_mem, hc₀_eq⟩ := hF.parent_spec ((F.parentChain (F.leaves.length - 1))[t + 1]'ht') hr1 hpos1
    rw [hde] at hc₀_eq
    have hdeq : d = c₀ := Option.some.inj hc₀_eq
    subst hdeq
    have hr0 : (F.parentChain (F.leaves.length - 1))[t]'(by omega) < F.leaves.length :=
      lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hk1
    refine Or.inl ⟨F.leaves[(F.parentChain (F.leaves.length - 1))[t]'(by omega)]'hr0,
      List.getElem_mem hr0, hzw, ?_⟩
    simpa [hpar] using hc₀_mem

/-- Non-trivial Case 1 (`y ≠ v_j`): flip `P`, rotate along the parent chain of `v_j` in `χ₁`, and
color `e_j ← c`. -/
private theorem multiVizing_case1_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F)
    {c : ℕ} {j : ℕ} (hj1 : j + 1 < F.leaves.length) (hcj : c ∈ (F.leaves[j]'(by omega)).colors)
    (hc_not_u : c ∉ G.miss κ χ F.center) (hc_Icc : c ∈ Finset.Icc 1 κ)
    (hα_Icc : F.prime ∈ Finset.Icc 1 κ) {P : List E} {y : V}
    (hP_spec : G.IsMaxAltPathFrom κ χ F.prime c F.center y P) (hP_ne : P ≠ [])
    (hy : y ≠ (F.leaves[j]'(by omega)).vertex) :
    let χ₁ := flipPath χ F.prime c P
    let χ' := Function.update (rotateMultiFan χ₁ F j) (F.leaves[j]'(by omega)).edge (some c)
    G.ExtendsToEdge κ χ χ' (F.firstEdge hF.nonempty) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∉ G.miss κ χ' z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (z = F.center ∧ d = F.prime) ∨
      (z = y ∧ d ∉ G.miss κ χ₁ y)) := by
  have hj : j < F.leaves.length := by omega
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  let χ₁ := flipPath χ F.prime c P
  have hχ₁_col : G.IsPartialColoring κ χ₁ := hP_spec.flipPath_isPartialColoring hχ hα_Icc hc_Icc
  have hc_u1 : c ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hc_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  obtain ⟨he0_not_P, hedge_in_P, hedge_not_P⟩ :=
    fan_edge_path_dichotomy hχ hF hj1 hcj hP_spec hP_ne
  have hvc0 := hF.parentChain_isValidRotationChain hj
  have helen := F.parentChainEdges_length hp hj
  have hvlen := F.parentChainVertices_length hp hj
  have hspec_ch := F.parentChain_spec hp hj
  -- Every chain edge of `parentChain j` is outside `P`.
  have hch_not_P : ∀ (t : ℕ) (ht : t + 1 < (F.parentChainEdges j).length),
      (F.parentChainEdges j)[t + 1]'ht ∉ P := by
    intro t ht hmem
    have ht' : t + 1 < (F.parentChain j).length := by rwa [helen] at ht
    obtain ⟨hr1, hpos1, _⟩ := hspec_ch.2.2.2 t ht'
    rw [F.parentChainEdges_getElem hp hj ht] at hmem
    have hpar_eq := (hedge_in_P _ hr1 hpos1 hmem).2
    have hplt := hF.parent_lt hr1 hpos1
    have hle_j : (F.parentChain j)[t + 1]'ht' ≤ j := hspec_ch.2.1 _ (List.getElem_mem ht')
    omega
  have hvc1 : G.IsValidRotationChain κ χ₁ F.center (F.parentChainVertices j) (F.parentChainEdges j) := by
    refine ⟨hvc0.nonempty, hvc0.length_eq, hvc0.center_not_mem, hvc0.ws_nodup, hvc0.edges_mem, ?_, ?_⟩
    · have h0_eq : (F.parentChainEdges j)[0]'(List.length_pos_iff.mpr hvc0.nonempty) =
          (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge := by
        rw [F.parentChainEdges_getElem hp hj (List.length_pos_iff.mpr hvc0.nonempty)]
        have h0 : (F.parentChain j)[0]'(by rw [← helen]; exact List.length_pos_iff.mpr hvc0.nonempty) = 0 := by
          rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil j)]; exact hspec_ch.1
        simp only [h0]
      rw [h0_eq]
      exact (flipPath_eq_none_iff ..).mpr hF.first_uncolored
    · intro t ht
      have hnotP := hch_not_P t ht
      have ht' : t + 1 < (F.parentChain j).length := by rwa [helen] at ht
      obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
      rw [F.parentChainEdges_getElem hp hj ht] at hnotP ⊢
      rw [F.parentChainVertices_getElem hp hj (by omega)]
      obtain ⟨_, d, hd_mem, hd_eq⟩ := hF.parent_spec ((F.parentChain j)[t + 1]'ht') hr1 hpos1
      obtain ⟨hne_α, hne_c⟩ := hedge_not_P _ hr1 hpos1 hnotP
      have hd_ne_α : d ≠ F.prime := fun h => hne_α (by rw [hd_eq, h])
      have hd_ne_c : d ≠ c := fun h => hne_c (by rw [hd_eq, h])
      have hr0 : (F.parentChain j)[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hj
      have hd_miss0 : d ∈ G.miss κ χ (F.leaves[(F.parentChain j)[t]'(by omega)]'hr0).vertex := by
        apply hF.leaf_colors_miss _ (List.getElem_mem hr0)
        simpa [hpar] using hd_mem
      refine ⟨d, by dsimp only [χ₁]; rw [flipPath_of_not_mem _ _ _ hnotP]; exact hd_eq, ?_⟩
      exact mem_miss_flipPath_of_ne_colors hχ hα_Icc hc_Icc hP_spec hd_miss0 hd_ne_α hd_ne_c
  have hch_last : (F.parentChain j)[(F.parentChain j).length - 1]'(by
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega) = j := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil j)]
    exact F.parentChain_getLast j
  have helast_eq : (F.parentChainEdges j).getLast hvc1.nonempty = (F.leaves[j]'hj).edge := by
    rw [List.getLast_eq_getElem hvc1.nonempty,
      F.parentChainEdges_getElem hp hj (by have := List.length_pos_iff.mpr hvc1.nonempty; omega)]
    have hidx : (F.parentChain j)[(F.parentChainEdges j).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega) = j := by
      simpa [helen] using hch_last
    simp only [hidx]
  have hwlast_eq : (F.parentChainVertices j)[(F.parentChainVertices j).length - 1]'(by
      have := List.length_pos_iff.mpr hvc1.nonempty; omega) = (F.leaves[j]'hj).vertex := by
    rw [F.parentChainVertices_getElem hp hj (by have := List.length_pos_iff.mpr hvc1.nonempty; omega)]
    have hidx : (F.parentChain j)[(F.parentChainVertices j).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega) = j := by
      simpa [hvlen] using hch_last
    simp only [hidx]
  have hfirst_eq : (F.parentChainEdges j)[0]'(List.length_pos_iff.mpr hvc1.nonempty) =
      F.firstEdge hF.nonempty := by
    rw [F.parentChainEdges_getElem hp hj (List.length_pos_iff.mpr hvc1.nonempty),
      F.firstEdge_eq_getElem hF.nonempty]
    have h0 : (F.parentChain j)[0]'(by rw [← helen]; exact List.length_pos_iff.mpr hvc1.nonempty) = 0 := by
      rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil j)]; exact hspec_ch.1
    simp only [h0]
  have hc_vj1 : c ∈ G.miss κ χ₁
      ((F.parentChainVertices j)[(F.parentChainVertices j).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega)) := by
    rw [hwlast_eq]
    have hvj_ne_u : (F.leaves[j]'hj).vertex ≠ F.center := fun h =>
      hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    rw [hP_spec.miss_flipPath_of_ne hvj_ne_u hy.symm]
    exact hF.leaf_colors_miss _ (List.getElem_mem hj) hcj
  obtain ⟨hext1, hnew1, hrem1⟩ := hvc1.update_rotateChain_spec hχ₁_col hc_u1 hc_vj1
  rw [helast_eq, hfirst_eq] at hext1 hnew1
  rw [helast_eq] at hrem1
  refine ⟨⟨hext1.1, hext1.2.1, fun e he hne => hext1.2.2 e he (by
      rw [ne_eq, flipPath_eq_none_iff]; exact hne)⟩,
    fun e hnone hsome => hnew1 e ((flipPath_eq_none_iff ..).mpr hnone) hsome,
    fun z d hd hd' => ?_⟩
  by_cases hd1 : d ∈ G.miss κ χ₁ z
  · rcases hrem1 z d hd1 hd' with ⟨rfl, rfl⟩ | ⟨hz, rfl⟩ | ⟨t, ht, hzw, hde⟩
    · exact absurd hd hc_not_u
    · rw [hwlast_eq] at hz
      exact Or.inl ⟨F.leaves[j]'hj, List.getElem_mem hj, hz, hcj⟩
    · have hnotP := hch_not_P t ht
      have ht' : t + 1 < (F.parentChain j).length := by rwa [helen] at ht
      obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
      rw [F.parentChainVertices_getElem hp hj (by omega)] at hzw
      dsimp only [χ₁] at hde
      rw [flipPath_of_not_mem _ _ _ hnotP, F.parentChainEdges_getElem hp hj ht] at hde
      obtain ⟨_, d₀, hd₀_mem, hd₀_eq⟩ := hF.parent_spec ((F.parentChain j)[t + 1]'ht') hr1 hpos1
      rw [hde] at hd₀_eq
      have hdeq : d = d₀ := Option.some.inj hd₀_eq
      subst hdeq
      have hr0 : (F.parentChain j)[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hj
      refine Or.inl ⟨F.leaves[(F.parentChain j)[t]'(by omega)]'hr0,
        List.getElem_mem hr0, hzw, ?_⟩
      simpa [hpar] using hd₀_mem
  · obtain ⟨_, hz, hd_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hc_Icc hd hd1
    rcases hz with rfl | rfl
    · rcases hd_ab with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd hd hc_not_u
    · exact Or.inr (Or.inr ⟨rfl, hd1⟩)

/-- Non-trivial Case 2 (`y = v_j`): flip `P`, rotate along the parent chain of `v_k` in `χ₁`, and
color `e_k ← c`. -/
private theorem multiVizing_case2_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F)
    {c : ℕ} {j : ℕ} (hj1 : j + 1 < F.leaves.length) (hcj : c ∈ (F.leaves[j]'(by omega)).colors)
    (hc_last : c ∈ F.lastColors) (hc_not_u : c ∉ G.miss κ χ F.center)
    (hc_Icc : c ∈ Finset.Icc 1 κ) (hα_Icc : F.prime ∈ Finset.Icc 1 κ) {P : List E} {y : V}
    (hP_spec : G.IsMaxAltPathFrom κ χ F.prime c F.center y P) (hP_ne : P ≠ [])
    (hy : y = (F.leaves[j]'(by omega)).vertex) :
    let χ₁ := flipPath χ F.prime c P
    let k1 := F.leaves.length - 1
    let hk1 : k1 < F.leaves.length := by omega
    let χ' := Function.update (rotateMultiFan χ₁ F k1) (F.leaves[k1]'hk1).edge (some c)
    G.ExtendsToEdge κ χ χ' (F.firstEdge hF.nonempty) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∉ G.miss κ χ' z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (z = F.center ∧ d = F.prime) ∨
      (z = y ∧ d ∉ G.miss κ χ₁ y)) := by
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hj : j < F.leaves.length := by omega
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  let χ₁ := flipPath χ F.prime c P
  have hχ₁_col : G.IsPartialColoring κ χ₁ := hP_spec.flipPath_isPartialColoring hχ hα_Icc hc_Icc
  have hc_u1 : c ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hc_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  have hc_y : c ∈ G.miss κ χ y := by
    rw [hy]; exact hF.leaf_colors_miss _ (List.getElem_mem hj) hcj
  have hα_y1 : F.prime ∈ G.miss κ χ₁ y := by
    dsimp only [χ₁]
    rw [← flipPath_reverse]
    exact hP_spec.reverse.miss_flipPath_start_mem_left hχ hα_Icc hc_y
  have hα_not_y : F.prime ∉ G.miss κ χ y :=
    (hP_spec.reverse.symm.first_altColors_of_miss hc_y (by simp [hP_ne])).2
  obtain ⟨_, hedge_in_P, hedge_not_P⟩ :=
    fan_edge_path_dichotomy hχ hF hj1 hcj hP_spec hP_ne
  have hvc0 := hF.parentChain_isValidRotationChain hk1
  have helen := F.parentChainEdges_length hp hk1
  have hvlen := F.parentChainVertices_length hp hk1
  have hspec_ch := F.parentChain_spec hp hk1
  have hvc1 : G.IsValidRotationChain κ χ₁ F.center
      (F.parentChainVertices (F.leaves.length - 1)) (F.parentChainEdges (F.leaves.length - 1)) := by
    refine ⟨hvc0.nonempty, hvc0.length_eq, hvc0.center_not_mem, hvc0.ws_nodup, hvc0.edges_mem, ?_, ?_⟩
    · have h0_eq : (F.parentChainEdges (F.leaves.length - 1))[0]'(List.length_pos_iff.mpr hvc0.nonempty) =
          (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge := by
        rw [F.parentChainEdges_getElem hp hk1 (List.length_pos_iff.mpr hvc0.nonempty)]
        have h0 : (F.parentChain (F.leaves.length - 1))[0]'(by
            rw [← helen]; exact List.length_pos_iff.mpr hvc0.nonempty) = 0 := by
          rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil _)]; exact hspec_ch.1
        simp only [h0]
      rw [h0_eq]
      exact (flipPath_eq_none_iff ..).mpr hF.first_uncolored
    · intro t ht
      have ht' : t + 1 < (F.parentChain (F.leaves.length - 1)).length := by rwa [helen] at ht
      obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
      rw [F.parentChainEdges_getElem hp hk1 ht, F.parentChainVertices_getElem hp hk1 (by omega)]
      set r := (F.parentChain (F.leaves.length - 1))[t + 1]'ht'
      have hr0 : (F.parentChain (F.leaves.length - 1))[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hk1
      by_cases hmemP : (F.leaves[r]'hr1).edge ∈ P
      · obtain ⟨hcr, hpar_j⟩ := hedge_in_P r hr1 hpos1 hmemP
        have hidx_j : (F.parentChain (F.leaves.length - 1))[t]'(by omega) = j := by
          rw [← hpar, hpar_j]
        refine ⟨F.prime, ?_, ?_⟩
        · dsimp only [χ₁]
          rw [flipPath_of_mem _ _ _ hmemP, hcr, swapColor_some_right]
        · simp only [hidx_j]; rw [← hy]; exact hα_y1
      · obtain ⟨_, d, hd_mem, hd_eq⟩ := hF.parent_spec r hr1 hpos1
        obtain ⟨hne_α, hne_c⟩ := hedge_not_P r hr1 hpos1 hmemP
        have hd_ne_α : d ≠ F.prime := fun h => hne_α (by rw [hd_eq, h])
        have hd_ne_c : d ≠ c := fun h => hne_c (by rw [hd_eq, h])
        have hd_miss0 : d ∈ G.miss κ χ (F.leaves[(F.parentChain (F.leaves.length - 1))[t]'(by omega)]'hr0).vertex := by
          apply hF.leaf_colors_miss _ (List.getElem_mem hr0)
          simpa [r, hpar] using hd_mem
        refine ⟨d, by dsimp only [χ₁]; rw [flipPath_of_not_mem _ _ _ hmemP]; exact hd_eq, ?_⟩
        exact mem_miss_flipPath_of_ne_colors hχ hα_Icc hc_Icc hP_spec hd_miss0 hd_ne_α hd_ne_c
  have hch_last : (F.parentChain (F.leaves.length - 1))[(F.parentChain (F.leaves.length - 1)).length - 1]'(by
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil (F.leaves.length - 1)); omega) =
      F.leaves.length - 1 := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil _)]
    exact F.parentChain_getLast _
  have helast_eq : (F.parentChainEdges (F.leaves.length - 1)).getLast hvc1.nonempty =
      (F.leaves[F.leaves.length - 1]'hk1).edge := by
    rw [List.getLast_eq_getElem hvc1.nonempty,
      F.parentChainEdges_getElem hp hk1 (by have := List.length_pos_iff.mpr hvc1.nonempty; omega)]
    have hidx : (F.parentChain (F.leaves.length - 1))[(F.parentChainEdges (F.leaves.length - 1)).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega) = F.leaves.length - 1 := by
      simpa [helen] using hch_last
    simp only [hidx]
  have hwlast_eq : (F.parentChainVertices (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
      have := List.length_pos_iff.mpr hvc1.nonempty; omega) =
      (F.leaves[F.leaves.length - 1]'hk1).vertex := by
    rw [F.parentChainVertices_getElem hp hk1 (by have := List.length_pos_iff.mpr hvc1.nonempty; omega)]
    have hidx : (F.parentChain (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega) = F.leaves.length - 1 := by
      simpa [hvlen] using hch_last
    simp only [hidx]
  have hfirst_eq : (F.parentChainEdges (F.leaves.length - 1))[0]'(List.length_pos_iff.mpr hvc1.nonempty) =
      F.firstEdge hF.nonempty := by
    rw [F.parentChainEdges_getElem hp hk1 (List.length_pos_iff.mpr hvc1.nonempty),
      F.firstEdge_eq_getElem hF.nonempty]
    have h0 : (F.parentChain (F.leaves.length - 1))[0]'(by
        rw [← helen]; exact List.length_pos_iff.mpr hvc1.nonempty) = 0 := by
      rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil _)]; exact hspec_ch.1
    simp only [h0]
  have hc_vk1 : c ∈ G.miss κ χ₁
      ((F.parentChainVertices (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
        have := List.length_pos_iff.mpr hvc1.nonempty; omega)) := by
    rw [hwlast_eq]
    have hvk_ne_u : (F.leaves[F.leaves.length - 1]'hk1).vertex ≠ F.center := fun h =>
      hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hk1, rfl⟩)
    have hvk_ne_y : (F.leaves[F.leaves.length - 1]'hk1).vertex ≠ y := by
      rw [hy]
      intro h
      have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
      have hfin := hinj
        (a₁ := ⟨F.leaves.length - 1, by simpa [MultiVizingFan.leafVertices] using hk1⟩)
        (a₂ := ⟨j, by simpa [MultiVizingFan.leafVertices] using hj⟩)
        (by simpa [MultiVizingFan.leafVertices] using h)
      have hval : F.leaves.length - 1 = j := by simpa using congrArg Fin.val hfin
      omega
    rw [hP_spec.miss_flipPath_of_ne hvk_ne_u hvk_ne_y]
    rw [F.lastColors_eq_getElem hF.nonempty] at hc_last
    exact hF.leaf_colors_miss _ (List.getElem_mem hk1) hc_last
  obtain ⟨hext1, hnew1, hrem1⟩ := hvc1.update_rotateChain_spec hχ₁_col hc_u1 hc_vk1
  rw [helast_eq, hfirst_eq] at hext1 hnew1
  rw [helast_eq] at hrem1
  refine ⟨⟨hext1.1, hext1.2.1, fun e he hne => hext1.2.2 e he (by
      rw [ne_eq, flipPath_eq_none_iff]; exact hne)⟩,
    fun e hnone hsome => hnew1 e ((flipPath_eq_none_iff ..).mpr hnone) hsome,
    fun z d hd hd' => ?_⟩
  by_cases hd1 : d ∈ G.miss κ χ₁ z
  · rcases hrem1 z d hd1 hd' with ⟨rfl, rfl⟩ | ⟨hz, rfl⟩ | ⟨t, ht, hzw, hde⟩
    · exact absurd hd hc_not_u
    · rw [hwlast_eq] at hz
      rw [F.lastColors_eq_getElem hF.nonempty] at hc_last
      exact Or.inl ⟨F.leaves[F.leaves.length - 1]'hk1, List.getElem_mem hk1, hz, hc_last⟩
    · have ht' : t + 1 < (F.parentChain (F.leaves.length - 1)).length := by rwa [helen] at ht
      obtain ⟨hr1, hpos1, hpar⟩ := hspec_ch.2.2.2 t ht'
      rw [F.parentChainVertices_getElem hp hk1 (by omega)] at hzw
      rw [F.parentChainEdges_getElem hp hk1 ht] at hde
      set r := (F.parentChain (F.leaves.length - 1))[t + 1]'ht'
      have hr0 : (F.parentChain (F.leaves.length - 1))[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hk1
      by_cases hmemP : (F.leaves[r]'hr1).edge ∈ P
      · obtain ⟨hcr, hpar_j⟩ := hedge_in_P r hr1 hpos1 hmemP
        dsimp only [χ₁] at hde
        rw [flipPath_of_mem _ _ _ hmemP, hcr, swapColor_some_right] at hde
        have hdeq : d = F.prime := (Option.some.inj hde).symm
        subst hdeq
        have hidx_j : (F.parentChain (F.leaves.length - 1))[t]'(by omega) = j := by
          rw [← hpar, hpar_j]
        simp only [hidx_j] at hzw
        rw [← hy] at hzw
        rw [hzw] at hd
        exact absurd hd hα_not_y
      · dsimp only [χ₁] at hde
        rw [flipPath_of_not_mem _ _ _ hmemP] at hde
        obtain ⟨_, d₀, hd₀_mem, hd₀_eq⟩ := hF.parent_spec r hr1 hpos1
        rw [hde] at hd₀_eq
        have hdeq : d = d₀ := Option.some.inj hd₀_eq
        subst hdeq
        refine Or.inl ⟨F.leaves[(F.parentChain (F.leaves.length - 1))[t]'(by omega)]'hr0,
          List.getElem_mem hr0, hzw, ?_⟩
        simpa [r, hpar] using hd₀_mem
  · obtain ⟨_, hz, hd_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hc_Icc hd hd1
    rcases hz with rfl | rfl
    · rcases hd_ab with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd hd hc_not_u
    · exact Or.inr (Or.inr ⟨rfl, hd1⟩)

/-! ### Full specification and multigraph analogue of Lemma 4.2 -/

/-- Full specification of `multiVizing` (`Vizing(F)` for multigraphs, Appendix A.1): extends `χ`
to `e₁` in `≤ 2 * G.deg F.center + μ + |P| + 1` steps, colors no other previously uncolored edge,
and characterizes every color removed from any vertex's palette (used in Lemma A.6). -/
theorem multiVizing_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) :
    let res := G.multiVizing κ χ F
    let c := G.multiVizingColor κ χ F
    let P := G.multiVizingPath κ χ F
    let y := G.multiVizingPathEnd κ χ F
    G.ExtendsToEdge κ χ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ 2 * G.deg F.center + μ + P.length + 1 ∧
    (∀ e, χ e = none → res.1 e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
      (F.IsTrivial G κ χ ∧ z = F.center ∧ d = c) ∨
      (¬ F.IsTrivial G κ χ ∧ z = F.center ∧ d = F.prime) ∨
      (¬ F.IsTrivial G κ χ ∧ z = y ∧ d ∉ G.miss κ (flipPath χ F.prime c P) y)) := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hlen_le := hF.length_le_deg
  have hlast_card : F.lastColors.card = μ := by
    rw [F.lastColors_eq_getElem hF.nonempty]
    exact hF.leaf_colors_card _ (List.getElem_mem hk1)
  have hscan_le : F.leaves.length * F.lastColors.card ≤ G.deg F.center - 1 + μ := by
    rw [hlast_card]
    have hmul := hF.length_sub_one_mul_le_deg_sub_one hχ
    have hsplit : F.leaves.length * μ = (F.leaves.length - 1) * μ + μ := by
      have : F.leaves.length = (F.leaves.length - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
    omega
  by_cases htriv : F.IsTrivial G κ χ
  · have hunf : G.multiVizing κ χ F =
        (Function.update (rotateMultiFan χ F (F.leaves.length - 1))
          (F.leaves[F.leaves.length - 1]'hk1).edge (some (G.multiVizingColor κ χ F)),
          F.lastColors.card + (F.parentChain (F.leaves.length - 1)).length + 1) := by
      simp only [multiVizing, htriv, ↓reduceIte, hk1, ↓reduceDIte]
    dsimp only
    rw [hunf]
    obtain ⟨hext, hnew, hrem⟩ := multiVizing_trivial_spec hχ hF htriv
    have hch_len : (F.parentChain (F.leaves.length - 1)).length ≤ F.leaves.length := by
      have := F.parentChain_length_le hp hk1; omega
    refine ⟨hext, by omega, hnew, fun z d hd hd' => ?_⟩
    rcases hrem z d hd hd' with hleaf | ⟨rfl, rfl⟩
    · exact Or.inl hleaf
    · exact Or.inr (Or.inl ⟨htriv, rfl, rfl⟩)
  · obtain ⟨hj1, hcj⟩ := multiVizingRepeatIndex_spec hF htriv
    have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, hc_not_u, hc_Icc, hα_Icc⟩ := multiVizingPath_spec hχ hF htriv
    obtain ⟨hc_last, _⟩ := multiVizingColor_nontrivial_spec hF htriv
    by_cases hy : G.multiVizingPathEnd κ χ F ≠ (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).vertex
    · have hunf : G.multiVizing κ χ F =
          (Function.update
            (rotateMultiFan (flipPath χ F.prime (G.multiVizingColor κ χ F) (G.multiVizingPath κ χ F))
              F (G.multiVizingRepeatIndex κ χ F))
            (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).edge (some (G.multiVizingColor κ χ F)),
            (G.multiVizingPath κ χ F).length + F.leaves.length * F.lastColors.card +
              (F.parentChain (G.multiVizingRepeatIndex κ χ F)).length + 1) := by
        simp only [multiVizing, htriv, ↓reduceIte, hj, ↓reduceDIte]
        exact ite_eq_left_iff.mpr fun h => absurd hy h
      dsimp only
      rw [hunf]
      obtain ⟨hext, hnew, hrem⟩ :=
        multiVizing_case1_spec hχ hF hj1 hcj hc_not_u hc_Icc hα_Icc hP_spec hP_ne hy
      have hch_len : (F.parentChain (G.multiVizingRepeatIndex κ χ F)).length ≤ F.leaves.length := by
        have := F.parentChain_length_le hp hj; omega
      refine ⟨hext, by omega, hnew, fun z d hd hd' => ?_⟩
      rcases hrem z d hd hd' with hleaf | ⟨rfl, rfl⟩ | ⟨rfl, hnot⟩
      · exact Or.inl hleaf
      · exact Or.inr (Or.inr (Or.inl ⟨htriv, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨htriv, rfl, hnot⟩))
    · push Not at hy
      have hunf : G.multiVizing κ χ F =
          (Function.update
            (rotateMultiFan (flipPath χ F.prime (G.multiVizingColor κ χ F) (G.multiVizingPath κ χ F))
              F (F.leaves.length - 1))
            (F.leaves[F.leaves.length - 1]'hk1).edge (some (G.multiVizingColor κ χ F)),
            (G.multiVizingPath κ χ F).length + F.leaves.length * F.lastColors.card +
              (F.parentChain (F.leaves.length - 1)).length + 1) := by
        have hny : ¬ (G.multiVizingPathEnd κ χ F ≠
            (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).vertex) := not_not.mpr hy
        simp only [multiVizing, htriv, ↓reduceIte, hj, ↓reduceDIte]
        rw [ite_eq_right_iff.mpr fun h => absurd h hny]
        simp only [hk1, ↓reduceDIte]
      dsimp only
      rw [hunf]
      obtain ⟨hext, hnew, hrem⟩ :=
        multiVizing_case2_spec hχ hF hj1 hcj hc_last hc_not_u hc_Icc hα_Icc hP_spec hP_ne hy
      have hch_len : (F.parentChain (F.leaves.length - 1)).length ≤ F.leaves.length := by
        have := F.parentChain_length_le hp hk1; omega
      refine ⟨hext, by omega, hnew, fun z d hd hd' => ?_⟩
      rcases hrem z d hd hd' with hleaf | ⟨rfl, rfl⟩ | ⟨rfl, hnot⟩
      · exact Or.inl hleaf
      · exact Or.inr (Or.inr (Or.inl ⟨htriv, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨htriv, rfl, hnot⟩))

/-- **Vizing Chains in Multigraphs (Appendix A.1, multigraph analogue of Lemma 4.2)**:
Given a multigraph `G` with maximum degree `Δ` and maximum multiplicity `μ = G.maxMult`, a partial
`κ`-edge coloring `χ`, and a multigraph Vizing fan `F`, `multiVizing` extends `χ` to `e₁` in
`O(Δ + |P|)` time (specifically `≤ 3 * Δ + |P| + 1` steps, where `P = multiVizingPath`). -/
theorem multiVizing_extends [Fintype V] [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ G.maxMult χ F) :
    let res := G.multiVizing κ χ F
    let P := G.multiVizingPath κ χ F
    G.ExtendsToEdge κ χ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ 3 * G.maxDeg + P.length + 1 := by
  have hspec := multiVizing_spec hχ hF
  have hdeg := G.deg_le_maxDeg F.center
  have hmult := G.maxMult_le_maxDeg
  exact ⟨hspec.1, by have := hspec.2.1; omega⟩

end EdgeGraph

end Vizing
