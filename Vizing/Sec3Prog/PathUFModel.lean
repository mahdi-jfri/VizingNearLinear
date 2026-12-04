module

public import Vizing.Sec3Prog.PathUFMerge
public import Vizing.Bipartite.Algorithm1
public import Vizing.Bipartite.ForAndTotal

/-!
# Graph-level semantics of `PathUF` and exact correspondence with `forLoopStep`

Connects the low-level `PathUFState` (`Vizing/Sec3Prog/PathUFDef.lean`, `PathUFOps.lean`,
`PathUFMerge.lean`) to a partial `Δ`-edge coloring `χ : Fin m → Option ℕ` of a graph
`G : EdgeGraph (Fin n) (Fin m)` and colors `α, β ∈ [Δ]` (`α ≠ β`):

* `PathUFGraphInv`: relates a `PathUFState` on `V` active vertices (`actVert : List ℕ`) and `K`
  tracked edges (`edgeId, edgeLU, edgeLV, edgeBase`) to the `{α, β}`-components and colors of `χ`.
* `PathUFGraphInv.isMiss_iff`: `pufIsMiss` decides `colorOfBit α β cBit ∈ G.miss Δ χ (globOf x)`.
* `PathUFGraphInv.otherEnd_eq`: `pufOtherEnd` equals `G.maxAltPathEnd Δ χ α β (globOf x)`.
* `PathUFGraphInv.flip`: `pathUFFlipState` preserves `PathUFGraphInv` for
  `flipPath χ α β (G.maxAltPath Δ χ α β (globOf x))`.
* `PathUFGraphInv.addEdge`: `IsPathUFMerge` + updating `edgeBase[i₀]` preserves `PathUFGraphInv`
  for `Function.update χ e₀ (some (colorOfBit α β cBit))`, handling both path merging and
  even-cycle closing during initialization.
* `PathUFGraphInv.init_empty`: `pathUFInitState` satisfies `PathUFGraphInv` when no edge has color
  `α` or `β`.
* `forLoopStep_eq_of_orient`: `forLoopStep` (`Vizing/Bipartite/Algorithm1.lean`) depends only on
  the popularity of `e` and matches the 3-case dispatch for any valid orientation `(u, v)`.
-/

@[expose] public section

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Encoding colors `{α, β}` as bits `{0, 1}` -/

/-- Map color bit `0 ↦ α`, `1 ↦ β`. -/
def colorOfBit (α β b : ℕ) : ℕ := if b = 0 then α else β

/-- Map color `α ↦ 0`, otherwise `1`. -/
def bitOfColor (α c : ℕ) : ℕ := if c = α then 0 else 1

@[simp] theorem colorOfBit_zero (α β : ℕ) : colorOfBit α β 0 = α := rfl

@[simp] theorem colorOfBit_one (α β : ℕ) : colorOfBit α β 1 = β := rfl

theorem colorOfBit_flipBit (α β : ℕ) {b : ℕ} (hb : b < 2) :
    colorOfBit α β (flipBit b) = if b = 0 then β else α := by
  unfold colorOfBit flipBit
  by_cases h : b = 0
  · simp [h]
  · have hb1 : b = 1 := by omega
    simp [hb1]

theorem swapColor_colorOfBit (α β : ℕ) (hne : α ≠ β) {b : ℕ} (hb : b < 2) :
    swapColor α β (some (colorOfBit α β b)) = some (colorOfBit α β (flipBit b)) := by
  unfold colorOfBit flipBit swapColor
  by_cases h : b = 0
  · subst h; simp
  · have hb1 : b = 1 := by omega
    subst hb1; simp [hne.symm]

theorem colorOfBit_mem_Icc {Δ α β b : ℕ} (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) :
    colorOfBit α β b ∈ Finset.Icc 1 Δ := by
  unfold colorOfBit; split_ifs <;> assumption

theorem colorOfBit_ne_flipBit {α β b : ℕ} (hne : α ≠ β) (hb : b < 2) :
    colorOfBit α β b ≠ colorOfBit α β (flipBit b) := by
  rw [colorOfBit_flipBit α β hb]; unfold colorOfBit
  by_cases h : b = 0 <;> simp [h, hne, hne.symm]

/-! ### Graph-level invariant for `PathUF` -/

/-- Fixed local vertex and edge index tables mapping active vertices `0 .. V - 1` into `Fin n`
and tracked edges `0 .. K - 1` into `Fin m`. -/
structure PathUFMap (n m : ℕ) where
  V : ℕ
  K : ℕ
  actVert : List ℕ
  edgeId : List ℕ
  edgeLU : List ℕ
  edgeLV : List ℕ
  actVert_len : actVert.length = V
  actVert_nodup : actVert.Nodup
  actVert_lt : ∀ x ∈ actVert, x < n
  edgeId_len : edgeId.length = K
  edgeId_nodup : edgeId.Nodup
  edgeId_lt : ∀ e ∈ edgeId, e < m
  edgeLU_len : edgeLU.length = K
  edgeLV_len : edgeLV.length = K
  edgeLU_lt : ∀ i < K, edgeLU.getD i 0 < V
  edgeLV_lt : ∀ i < K, edgeLV.getD i 0 < V

namespace PathUFMap

variable {n m : ℕ} (M : PathUFMap n m)

/-- Global vertex in `Fin n` for local index `x < M.V`. -/
def globV (x : ℕ) (hx : x < M.V) : Fin n :=
  ⟨M.actVert[x]'(by rw [M.actVert_len]; exact hx),
   M.actVert_lt _ (List.getElem_mem _)⟩

/-- Global edge in `Fin m` for tracked slot `i < M.K`. -/
def globE (i : ℕ) (hi : i < M.K) : Fin m :=
  ⟨M.edgeId[i]'(by rw [M.edgeId_len]; exact hi),
   M.edgeId_lt _ (List.getElem_mem _)⟩

theorem globV_inj {x y : ℕ} (hx : x < M.V) (hy : y < M.V) (h : M.globV x hx = M.globV y hy) :
    x = y := by
  have hval : M.actVert[x]'(by rw [M.actVert_len]; exact hx) =
      M.actVert[y]'(by rw [M.actVert_len]; exact hy) := congrArg Fin.val h
  exact (List.Nodup.getElem_inj_iff M.actVert_nodup).mp hval

theorem globE_inj {i j : ℕ} (hi : i < M.K) (hj : j < M.K) (h : M.globE i hi = M.globE j hj) :
    i = j := by
  have hval : M.edgeId[i]'(by rw [M.edgeId_len]; exact hi) =
      M.edgeId[j]'(by rw [M.edgeId_len]; exact hj) := congrArg Fin.val h
  exact (List.Nodup.getElem_inj_iff M.edgeId_nodup).mp hval

/-- Local-to-global endpoint consistency with `G : EdgeGraph (Fin n) (Fin m)`. -/
def MatchesGraph (G : EdgeGraph (Fin n) (Fin m)) : Prop :=
  ∀ i (hi : i < M.K),
    M.globE i hi ∈ G.edges ∧
    G.ends (M.globE i hi) =
      s(M.globV (M.edgeLU.getD i 0) (M.edgeLU_lt i hi),
        M.globV (M.edgeLV.getD i 0) (M.edgeLV_lt i hi))

end PathUFMap

/-- Component `r` (a root of `st`) is a **path component** of `(G, χ, α, β)`: there exists a
maximal `{α, β}`-alternating path `P` between `end1[r]` and `end2[r]` whose vertex list `vs`
consists of exactly the vertices `{globV x | st.S x = r}`, with missing colors recorded by
`st.ms r` when `size > 1`. -/
def IsPathComp {n m : ℕ} (M : PathUFMap n m) (G : EdgeGraph (Fin n) (Fin m))
    (Δ α β : ℕ) (χ : Fin m → Option ℕ) (st : PathUFState) (r : ℕ) (_hr : r < M.V) : Prop :=
  let e1 := (st.ep r).1
  let e2 := (st.ep r).2
  let m1 := (st.ms r).1
  let m2 := (st.ms r).2
  ∃ (he1 : e1 < M.V) (he2 : e2 < M.V) (P : List (Fin m)) (vs : List (Fin n)),
    G.IsMaxAltPathFrom Δ χ α β (M.globV e1 he1) (M.globV e2 he2) P ∧
    G.WalkVertices P vs ∧
    vs.head? = some (M.globV e1 he1) ∧
    vs.getLast? = some (M.globV e2 he2) ∧
    vs.Nodup ∧
    (∀ x (hx : x < M.V), M.globV x hx ∈ vs ↔ st.S x = r) ∧
    (pufClassSize M.V st.S r = 1 → e1 = r ∧ e2 = r ∧ P = []) ∧
    (1 < pufClassSize M.V st.S r →
      e1 ≠ e2 ∧ P ≠ [] ∧
      colorOfBit α β m1 ∈ G.miss Δ χ (M.globV e1 he1) ∧
      colorOfBit α β (flipBit m1) ∉ G.miss Δ χ (M.globV e1 he1) ∧
      colorOfBit α β m2 ∈ G.miss Δ χ (M.globV e2 he2) ∧
      colorOfBit α β (flipBit m2) ∉ G.miss Δ χ (M.globV e2 he2))

/-- Component `r` is a **cycle component**: no vertex in `r` is missing `α` or `β`. -/
def IsCycleComp {n m : ℕ} (M : PathUFMap n m) (G : EdgeGraph (Fin n) (Fin m))
    (Δ α β : ℕ) (χ : Fin m → Option ℕ) (st : PathUFState) (r : ℕ) : Prop :=
  ∀ x (hx : x < M.V), st.S x = r →
    α ∉ G.miss Δ χ (M.globV x hx) ∧ β ∉ G.miss Δ χ (M.globV x hx)

/-- Full graph-level invariant connecting `PathUFState` and `edgeBase` to a partial coloring `χ`. -/
structure PathUFGraphInv {n m : ℕ} (M : PathUFMap n m) (G : EdgeGraph (Fin n) (Fin m))
    (Δ α β : ℕ) (χ : Fin m → Option ℕ) (st : PathUFState) (edgeBase : List ℕ) : Prop where
  matchesGraph : M.MatchesGraph G
  isPartial : G.IsPartialColoring Δ χ
  hα : α ∈ Finset.Icc 1 Δ
  hβ : β ∈ Finset.Icc 1 Δ
  hαβ : α ≠ β
  rep_lt : ∀ x < M.V, st.S x < M.V
  rep_rep : ∀ x < M.V, st.S (st.S x) = st.S x
  par_lt : ∀ x < M.V, st.par x < 2
  ep_lt : ∀ r < M.V, st.S r = r → (st.ep r).1 < M.V ∧ (st.ep r).2 < M.V
  ms_lt : ∀ r < M.V, st.S r = r → (st.ms r).1 < 2 ∧ (st.ms r).2 < 2
  edgeBase_len : edgeBase.length = M.K
  edgeBase_lt : ∀ i < M.K, edgeBase.getD i 0 < 3
  ab_tracked : ∀ e ∈ G.edges, χ e = some α ∨ χ e = some β →
    ∃ i, ∃ hi : i < M.K, M.globE i hi = e
  edge_decode_zero : ∀ i (hi : i < M.K), edgeBase.getD i 0 = 0 →
    χ (M.globE i hi) ≠ some α ∧ χ (M.globE i hi) ≠ some β
  edge_decode_pos : ∀ i (hi : i < M.K), edgeBase.getD i 0 ≠ 0 →
    st.S (M.edgeLU.getD i 0) = st.S (M.edgeLV.getD i 0) ∧
    χ (M.globE i hi) =
      some (colorOfBit α β (xorBit (edgeBase.getD i 0 - 1) (st.par (M.edgeLU.getD i 0))))
  comps : ∀ r (hr : r < M.V), st.S r = r →
    IsCycleComp M G Δ α β χ st r ∨ IsPathComp M G Δ α β χ st r hr

/-! ### Helper lemmas for path vertices and endpoints -/

theorem puf_walkVertices_head_last {V E : Type*} {G : EdgeGraph V E} {P : List E} {vs : List V}
    {x y : V} (hw : G.WalkVertices P vs) (hhead : vs.head? = some x) (hlast : vs.getLast? = some y) :
    vs[0]'(by rw [hw.1]; omega) = x ∧ vs[P.length]'(by rw [hw.1]; omega) = y := by
  have hvl := hw.1
  have hvs_ne : vs ≠ [] := by intro h; simp [h] at hhead
  constructor
  · cases vs with
    | nil => contradiction
    | cons a t => simpa using hhead
  · have hgl := List.getLast?_eq_some_getLast hvs_ne
    rw [hlast] at hgl
    have h1 := Option.some.inj hgl.symm
    rw [List.getLast_eq_getElem] at h1
    simpa [hvl] using h1

theorem puf_altColors_internal_incident {V E : Type*} {G : EdgeGraph V E} {χ : E → Option ℕ}
    {c₁ c₂ : ℕ} {P : List E} {vs : List V}
    (hw : G.WalkVertices P vs) (halt : AltColors χ c₁ c₂ P)
    {j : ℕ} (hj_pos : 0 < j) (hj_lt : j < P.length) :
    (∃ e ∈ P, e ∈ G.edges ∧ vs[j]'(by rw [hw.1]; omega) ∈ G.ends e ∧ χ e = some c₁) ∧
    (∃ e ∈ P, e ∈ G.edges ∧ vs[j]'(by rw [hw.1]; omega) ∈ G.ends e ∧ χ e = some c₂) := by
  have hp1 := hw.2 (j - 1) (by omega)
  have hp2 := hw.2 j hj_lt
  have hidx : j - 1 + 1 = j := by omega
  have hmem1 : vs[j]'(by rw [hw.1]; omega) ∈ G.ends P[j - 1] := by
    rw [hp1.2]; simp only [hidx]; exact Sym2.mem_mk_right _ _
  have hmem2 : vs[j]'(by rw [hw.1]; omega) ∈ G.ends P[j] := by
    rw [hp2.2]; exact Sym2.mem_mk_left _ _
  have hc1 := halt (j - 1) (by omega)
  have hc2 := halt j hj_lt
  by_cases hj_even : j % 2 = 0
  · have hj1_odd : (j - 1) % 2 ≠ 0 := by omega
    simp only [hj1_odd, ↓reduceIte] at hc1
    simp only [hj_even, ↓reduceIte] at hc2
    exact ⟨⟨P[j], List.getElem_mem hj_lt, hp2.1, hmem2, hc2⟩,
           ⟨P[j - 1], List.getElem_mem (by omega), hp1.1, hmem1, hc1⟩⟩
  · have hj1_even : (j - 1) % 2 = 0 := by omega
    simp only [hj1_even, ↓reduceIte] at hc1
    simp only [hj_even, ↓reduceIte] at hc2
    exact ⟨⟨P[j - 1], List.getElem_mem (by omega), hp1.1, hmem1, hc1⟩,
           ⟨P[j], List.getElem_mem hj_lt, hp2.1, hmem2, hc2⟩⟩

theorem mem_walkVertices_endpoints_of_miss {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} {χ : Fin m → Option ℕ} {x y v : Fin n} {P : List (Fin m)} {vs : List (Fin n)}
    (hP : G.IsMaxAltPathFrom Δ χ α β x y P) (hw : G.WalkVertices P vs)
    (hhead : vs.head? = some x) (hlast : vs.getLast? = some y)
    (hv : v ∈ vs) (hmiss : α ∈ G.miss Δ χ v ∨ β ∈ G.miss Δ χ v) :
    v = x ∨ v = y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hvl := hw.1
  have hhl := puf_walkVertices_head_last hw hhead hlast
  by_cases hj0 : j = 0
  · subst hj0; exact Or.inl hhl.1
  · by_cases hjlast : j = P.length
    · subst hjlast; exact Or.inr hhl.2
    · exfalso
      have hboth : (∃ f ∈ P, f ∈ G.edges ∧ vs[j] ∈ G.ends f ∧ χ f = some α) ∧
                   (∃ f ∈ P, f ∈ G.edges ∧ vs[j] ∈ G.ends f ∧ χ f = some β) := by
        rcases hP.1.2 with halt | halt
        · exact puf_altColors_internal_incident hw halt (by omega) (by omega)
        · exact (puf_altColors_internal_incident hw halt (by omega) (by omega)).symm
      rcases hmiss with hαm | hβm
      · obtain ⟨f, -, hfE, hvf, hfc⟩ := hboth.1
        exact (mem_miss.mp hαm).2 f hfE hvf hfc
      · obtain ⟨f, -, hfE, hvf, hfc⟩ := hboth.2
        exact (mem_miss.mp hβm).2 f hfE hvf hfc

theorem PathUFGraphInv.pathComp_of_miss {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    {x : ℕ} (hx : x < M.V)
    (hmiss : α ∈ G.miss Δ χ (M.globV x hx) ∨ β ∈ G.miss Δ χ (M.globV x hx)) :
    IsPathComp M G Δ α β χ st (st.S x) (hG.rep_lt x hx) := by
  have hr := hG.rep_lt x hx
  have hSr := hG.rep_rep x hx
  rcases hG.comps (st.S x) hr hSr with hcyc | hpath
  · exfalso
    have hnot := hcyc x hx rfl
    rcases hmiss with h | h <;> [exact hnot.1 h; exact hnot.2 h]
  · exact hpath

theorem classSize_eq_one_or_gt_one {V : ℕ} {S : ℕ → ℕ} {r : ℕ}
    (hr : r < V) (hSr : S r = r) :
    pufClassSize V S r = 1 ∨ 1 < pufClassSize V S r := by
  have hpos : 1 ≤ pufClassSize V S r :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hSr⟩⟩
  omega

/-! ### Query theorems: `isMiss_iff` and `otherEnd_eq` -/

/-- For any vertex `x` missing at least one of `{α, β}`, `pufIsMiss V st x cBit` holds if and only
if `colorOfBit α β cBit ∈ G.miss Δ χ (globV x)`. -/
theorem PathUFGraphInv.isMiss_iff {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    {x cBit : ℕ} (hx : x < M.V) (hcBit : cBit < 2)
    (hmiss : α ∈ G.miss Δ χ (M.globV x hx) ∨ β ∈ G.miss Δ χ (M.globV x hx)) :
    pufIsMiss M.V st x cBit ↔ colorOfBit α β cBit ∈ G.miss Δ χ (M.globV x hx) := by
  have hr := hG.rep_lt x hx
  have hSr := hG.rep_rep x hx
  obtain ⟨he1, he2, P, vs, hP, hw, hhead, hlast, hnd, hmem, hsz1, hszgt⟩ :=
    hG.pathComp_of_miss hx hmiss
  rcases classSize_eq_one_or_gt_one hr hSr with h1 | hgt
  · obtain ⟨hre1, hre2, hnil⟩ := hsz1 h1
    have hxr : x = st.S x := by
      have hcard : ((Finset.range M.V).filter fun z => st.S z = st.S x).card = 1 := h1
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
      have hx_in : x ∈ (Finset.range M.V).filter fun z => st.S z = st.S x :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, rfl⟩
      have hr_in : st.S x ∈ (Finset.range M.V).filter fun z => st.S z = st.S x :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hSr⟩
      rw [hw_eq, Finset.mem_singleton] at hx_in hr_in
      omega
    have hboth := hP.2.1 hnil
    have hgx : M.globV x hx = M.globV (st.ep (st.S x)).1 he1 := by
      congr 1; omega
    constructor
    · intro _
      rw [hgx]; unfold colorOfBit; split_ifs; exacts [hboth.1, hboth.2]
    · intro _; unfold pufIsMiss; exact Or.inl h1
  · obtain ⟨hne, hPne, hm1_in, hm1_not, hm2_in, hm2_not⟩ := hszgt hgt
    have hx_vs : M.globV x hx ∈ vs := (hmem x hx).mpr rfl
    have hx_ep := mem_walkVertices_endpoints_of_miss hP hw hhead hlast hx_vs hmiss
    have hms := hG.ms_lt (st.S x) hr hSr
    rcases hx_ep with hxe1 | hxe2
    · have hxeq : x = (st.ep (st.S x)).1 := M.globV_inj hx he1 hxe1
      have hgx : M.globV x hx = M.globV (st.ep (st.S x)).1 he1 := hxe1
      unfold pufIsMiss; dsimp only
      simp only [show pufClassSize M.V st.S (st.S x) ≠ 1 by omega, hxeq.symm, ne_eq,
        not_true_eq_false, false_and, false_or, true_and, or_false]
      rw [hgx]
      constructor
      · intro heq; rw [← heq]; exact hm1_in
      · intro hcm
        by_contra hne_c
        have hfl : cBit = flipBit (st.ms (st.S x)).1 := by
          unfold flipBit; have := hms.1; omega
        rw [hfl] at hcm; exact hm1_not hcm
    · have hxeq : x = (st.ep (st.S x)).2 := M.globV_inj hx he2 hxe2
      have hne1 : (st.ep (st.S x)).1 ≠ x := by omega
      have hgx : M.globV x hx = M.globV (st.ep (st.S x)).2 he2 := hxe2
      unfold pufIsMiss; dsimp only
      simp only [show pufClassSize M.V st.S (st.S x) ≠ 1 by omega, hne1, hxeq.symm,
        ne_eq, not_false_eq_true, false_or, false_and, true_and]
      rw [hgx]
      constructor
      · intro heq; rw [← heq]; exact hm2_in
      · intro hcm
        by_contra hne_c
        have hfl : cBit = flipBit (st.ms (st.S x)).2 := by
          unfold flipBit; have := hms.2; omega
        rw [hfl] at hcm; exact hm2_not hcm

/-- `pufOtherEnd M.V st x` is `< M.V` whenever `x < M.V`. -/
theorem PathUFGraphInv.otherEnd_lt {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase) {x : ℕ} (hx : x < M.V) :
    pufOtherEnd M.V st x < M.V := by
  have hr := hG.rep_lt x hx
  have hep := hG.ep_lt (st.S x) hr (hG.rep_rep x hx)
  unfold pufOtherEnd; dsimp only; split_ifs
  · exact hx
  · exact hep.2
  · exact hep.1

/-- For any vertex `x` missing at least one of `{α, β}`, `globV (pufOtherEnd M.V st x)` equals the
other endpoint `G.maxAltPathEnd Δ χ α β (globV x)` of the maximal `{α, β}`-alternating path from
`globV x`. -/
theorem PathUFGraphInv.otherEnd_eq {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    {x : ℕ} (hx : x < M.V)
    (hmiss : α ∈ G.miss Δ χ (M.globV x hx) ∨ β ∈ G.miss Δ χ (M.globV x hx)) :
    M.globV (pufOtherEnd M.V st x) (hG.otherEnd_lt hx) =
      G.maxAltPathEnd Δ χ α β (M.globV x hx) := by
  have hr := hG.rep_lt x hx
  have hSr := hG.rep_rep x hx
  obtain ⟨he1, he2, P, vs, hP, hw, hhead, hlast, hnd, hmem, hsz1, hszgt⟩ :=
    hG.pathComp_of_miss hx hmiss
  have hspec := G.maxAltPath_spec hG.isPartial hG.hα hG.hβ hmiss
  rcases classSize_eq_one_or_gt_one hr hSr with h1 | hgt
  · obtain ⟨hre1, hre2, hnil⟩ := hsz1 h1
    have hxr : x = st.S x := by
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have hx_in : x ∈ (Finset.range M.V).filter fun z => st.S z = st.S x :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, rfl⟩
      have hr_in : st.S x ∈ (Finset.range M.V).filter fun z => st.S z = st.S x :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hSr⟩
      rw [hw_eq, Finset.mem_singleton] at hx_in hr_in; omega
    have hgx1 : M.globV x hx = M.globV (st.ep (st.S x)).1 he1 := by congr 1; omega
    have hgx2 : M.globV x hx = M.globV (st.ep (st.S x)).2 he2 := by congr 1; omega
    have hP' : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) (M.globV x hx) P := by
      have h12 : M.globV (st.ep (st.S x)).1 he1 = M.globV (st.ep (st.S x)).2 he2 :=
        hgx1.symm.trans hgx2
      rw [← h12] at hP; rwa [hgx1]
    have huniq := (IsMaxAltPathFrom.unique hG.isPartial hspec hP').2
    rw [huniq]
    congr 1; unfold pufOtherEnd; dsimp only; simp [h1]
  · obtain ⟨hne, hPne, -, -, -, -⟩ := hszgt hgt
    have hx_vs : M.globV x hx ∈ vs := (hmem x hx).mpr rfl
    rcases mem_walkVertices_endpoints_of_miss hP hw hhead hlast hx_vs hmiss with hxe1 | hxe2
    · have hxeq : x = (st.ep (st.S x)).1 := M.globV_inj hx he1 hxe1
      have hP' : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) (M.globV (st.ep (st.S x)).2 he2) P := by
        rwa [hxe1]
      have huniq := (IsMaxAltPathFrom.unique hG.isPartial hspec hP').2
      rw [huniq]
      congr 1; unfold pufOtherEnd; dsimp only
      simp only [show pufClassSize M.V st.S (st.S x) ≠ 1 by omega, hxeq.symm, ↓reduceIte]
    · have hxeq : x = (st.ep (st.S x)).2 := M.globV_inj hx he2 hxe2
      have hne1 : (st.ep (st.S x)).1 ≠ x := by omega
      have hP' : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) (M.globV (st.ep (st.S x)).1 he1)
          P.reverse := by
        rw [hxe2]; exact hP.reverse
      have huniq := (IsMaxAltPathFrom.unique hG.isPartial hspec hP').2
      rw [huniq]
      congr 1; unfold pufOtherEnd; dsimp only
      simp only [show pufClassSize M.V st.S (st.S x) ≠ 1 by omega, hne1, ↓reduceIte]

/-! ### Flip theorem: `PathUFGraphInv.flip` -/

/-- Flipping component `st.S x` in `PathUF` preserves `PathUFGraphInv` with the exact flipped
coloring `flipPath χ α β (G.maxAltPath Δ χ α β (globV x))`. -/
theorem PathUFGraphInv.flip {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    {x : ℕ} (hx : x < M.V)
    (hmiss : α ∈ G.miss Δ χ (M.globV x hx) ∨ β ∈ G.miss Δ χ (M.globV x hx)) :
    PathUFGraphInv M G Δ α β
      (flipPath χ α β (G.maxAltPath Δ χ α β (M.globV x hx)))
      (pathUFFlipState M.V st (st.S x)) edgeBase := by
  set r := st.S x
  set P₀ := G.maxAltPath Δ χ α β (M.globV x hx)
  set z₀ := G.maxAltPathEnd Δ χ α β (M.globV x hx)
  set χ' := flipPath χ α β P₀
  have hr : r < M.V := hG.rep_lt x hx
  have hSr : st.S r = r := hG.rep_rep x hx
  have hP₀ : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) z₀ P₀ :=
    G.maxAltPath_spec hG.isPartial hG.hα hG.hβ hmiss
  have hpart' : G.IsPartialColoring Δ χ' :=
    hP₀.flipPath_isPartialColoring hG.isPartial hG.hα hG.hβ
  obtain ⟨he1, he2, P, vs, hP, hw, hhead, hlast, hnd, hmem, hsz1, hszgt⟩ :=
    hG.pathComp_of_miss hx hmiss
  -- Relate `P₀` and `P`: either `P₀ = P` or `P₀ = P.reverse`, so `e ∈ P₀ ↔ e ∈ P` and
  -- `{globV x, z₀} = {globV e1, globV e2}`!
  have hP₀_mem_iff : ∀ e : Fin m, e ∈ P₀ ↔ e ∈ P := by
    rcases classSize_eq_one_or_gt_one hr hSr with h1 | hgt
    · obtain ⟨hre1, hre2, hnil⟩ := hsz1 h1
      have hxr : x = r := by
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
        have hx_in : x ∈ (Finset.range M.V).filter fun z => st.S z = r :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, rfl⟩
        have hr_in : r ∈ (Finset.range M.V).filter fun z => st.S z = r :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hSr⟩
        rw [hw_eq, Finset.mem_singleton] at hx_in hr_in; omega
      have hP' : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) (M.globV (st.ep r).2 he2) P := by
        have hgx1 : M.globV x hx = M.globV (st.ep r).1 he1 := by
          congr 1; exact hxr.trans hre1.symm
        rwa [hgx1]
      have heq := (IsMaxAltPathFrom.unique hG.isPartial hP₀ hP').1
      intro e; rw [heq]
    · have hx_vs : M.globV x hx ∈ vs := (hmem x hx).mpr rfl
      rcases mem_walkVertices_endpoints_of_miss hP hw hhead hlast hx_vs hmiss with hxe1 | hxe2
      · have hP' : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) (M.globV (st.ep r).2 he2) P := by
          rwa [hxe1]
        have heq := (IsMaxAltPathFrom.unique hG.isPartial hP₀ hP').1
        intro e; rw [heq]
      · have hP' : G.IsMaxAltPathFrom Δ χ α β (M.globV x hx) (M.globV (st.ep r).1 he1)
            P.reverse := by rw [hxe2]; exact hP.reverse
        have heq := (IsMaxAltPathFrom.unique hG.isPartial hP₀ hP').1
        intro e; rw [heq, List.mem_reverse]
  have hχ'_eq : χ' = flipPath χ α β P := by
    funext e; unfold χ' flipPath; simp only [hP₀_mem_iff]
  have hP_flip : G.IsMaxAltPathFrom Δ χ' α β (M.globV (st.ep r).1 he1) (M.globV (st.ep r).2 he2) P := by
    rw [hχ'_eq]; exact hP.flipPath_isMaxAltPathFrom hG.isPartial hG.hα hG.hβ
  -- Key characterization of `e ∈ P` for tracked `{α, β}`-edges:
  have hedge_mem_P : ∀ i (hi : i < M.K), edgeBase.getD i 0 ≠ 0 →
      (M.globE i hi ∈ P ↔ st.S (M.edgeLU.getD i 0) = r) := by
    intro i hi hpos
    obtain ⟨heE, heEnds⟩ := hG.matchesGraph i hi
    obtain ⟨hS_eq, hcol⟩ := hG.edge_decode_pos i hi hpos
    have hu_lt := M.edgeLU_lt i hi
    have hu_mem : M.globV (M.edgeLU.getD i 0) hu_lt ∈ G.ends (M.globE i hi) := by
      rw [heEnds]; exact Sym2.mem_mk_left _ _
    have hcab : colorOfBit α β (xorBit (edgeBase.getD i 0 - 1) (st.par (M.edgeLU.getD i 0))) = α ∨
        colorOfBit α β (xorBit (edgeBase.getD i 0 - 1) (st.par (M.edgeLU.getD i 0))) = β := by
      unfold colorOfBit; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [hP.mem_iff_mem_walkVertices hG.isPartial hw hhead hlast heE hu_mem hcol hcab, hmem _ hu_lt]
  refine {
    matchesGraph := hG.matchesGraph
    isPartial := hpart'
    hα := hG.hα
    hβ := hG.hβ
    hαβ := hG.hαβ
    rep_lt := hG.rep_lt
    rep_rep := hG.rep_rep
    par_lt := fun y hy => by
      dsimp only [pathUFFlipState]; split_ifs; exacts [flipBit_lt, hG.par_lt y hy]
    ep_lt := hG.ep_lt
    ms_lt := fun y hy hSy => by
      dsimp only [pathUFFlipState]; split_ifs
      · exact ⟨flipBit_lt, flipBit_lt⟩
      · exact hG.ms_lt y hy hSy
    edgeBase_len := hG.edgeBase_len
    edgeBase_lt := hG.edgeBase_lt
    ab_tracked := fun e heE hcab => by
      apply hG.ab_tracked e heE
      rw [hχ'_eq] at hcab
      by_cases heP : e ∈ P
      · rw [flipPath_of_mem _ _ _ heP] at hcab
        cases hce : χ e with
        | none => rw [hce, swapColor_none] at hcab; simp at hcab
        | some k =>
          rw [hce] at hcab
          unfold swapColor at hcab
          by_cases hkα : k = α
          · exact Or.inl (hkα ▸ rfl)
          · by_cases hkβ : k = β
            · exact Or.inr (hkβ ▸ rfl)
            · simp only [hkα, hkβ, ↓reduceIte, Option.some.injEq] at hcab
              rcases hcab with h | h <;> exact False.elim h
      · rwa [flipPath_of_not_mem _ _ _ heP] at hcab
    edge_decode_zero := fun i hi h0 => by
      obtain ⟨h1, h2⟩ := hG.edge_decode_zero i hi h0
      rw [hχ'_eq]
      by_cases heP : M.globE i hi ∈ P
      · rw [flipPath_of_mem _ _ _ heP]
        cases hce : χ (M.globE i hi) with
        | none => rw [swapColor_none]; simp
        | some k =>
          have hkα : k ≠ α := fun h => h1 (hce.trans (congrArg some h))
          have hkβ : k ≠ β := fun h => h2 (hce.trans (congrArg some h))
          rw [swapColor_some_of_ne hkα hkβ]
          exact ⟨fun h => hkα (Option.some.inj h), fun h => hkβ (Option.some.inj h)⟩
      · rw [flipPath_of_not_mem _ _ _ heP]; exact ⟨h1, h2⟩
    edge_decode_pos := fun i hi hpos => by
      obtain ⟨hS_eq, hcol⟩ := hG.edge_decode_pos i hi hpos
      refine ⟨hS_eq, ?_⟩
      dsimp only [pathUFFlipState]
      rw [hχ'_eq]
      have hmemP := hedge_mem_P i hi hpos
      have hblt : edgeBase.getD i 0 - 1 < 2 := by have := hG.edgeBase_lt i hi; omega
      have hplt : st.par (M.edgeLU.getD i 0) < 2 := hG.par_lt _ (M.edgeLU_lt i hi)
      by_cases hSr_u : st.S (M.edgeLU.getD i 0) = r
      · simp only [hSr_u, ↓reduceIte]
        rw [flipPath_of_mem _ _ _ (hmemP.mpr hSr_u), hcol,
          swapColor_colorOfBit α β hG.hαβ (xorBit_lt _ _)]
        congr 2
        unfold xorBit flipBit; omega
      · simp only [hSr_u, ↓reduceIte]
        rw [flipPath_of_not_mem _ _ _ (fun hm => hSr_u (hmemP.mp hm)), hcol]
    comps := fun r' hr' hSr' => by
      by_cases hr'eq : r' = r
      · subst hr'eq
        right
        dsimp only [IsPathComp, pathUFFlipState]
        refine ⟨he1, he2, P, vs, hP_flip, hw, hhead, hlast, hnd, hmem, hsz1, fun hgt => ?_⟩
        obtain ⟨hne, hPne, hm1_in, hm1_not, hm2_in, hm2_not⟩ := hszgt hgt
        simp only [hgt, and_self, ↓reduceIte]
        have hms := hG.ms_lt r hr hSr
        change colorOfBit α β (st.ms r).1 ∈ G.miss Δ χ (M.globV (st.ep r).1 he1) at hm1_in
        change colorOfBit α β (st.ms r).2 ∈ G.miss Δ χ (M.globV (st.ep r).2 he2) at hm2_in
        have hP_r : G.IsMaxAltPathFrom Δ χ α β (M.globV (st.ep r).1 he1)
            (M.globV (st.ep r).2 he2) P := hP
        refine ⟨hne, hPne, ?_, ?_, ?_, ?_⟩
        · rw [hχ'_eq]
          by_cases hm1 : (st.ms r).1 = 0
          · simp only [hm1, colorOfBit_zero] at hm1_in
            simp only [hm1, flipBit, show 1 - 0 = 1 by rfl, colorOfBit_one]
            exact hP_r.miss_flipPath_start_mem_right hG.isPartial hG.hβ hm1_in
          · have hm1' : (st.ms r).1 = 1 := by have := hms.1; omega
            simp only [hm1', colorOfBit_one] at hm1_in
            simp only [hm1', flipBit, show 1 - 1 = 0 by rfl, colorOfBit_zero]
            exact hP_r.miss_flipPath_start_mem_left hG.isPartial hG.hα hm1_in
        · rw [hχ'_eq, flipBit_invol hms.1]
          by_cases hm1 : (st.ms r).1 = 0
          · simp only [hm1, colorOfBit_zero] at hm1_in ⊢
            have hmis := hP_r.miss_flipPath_start_of_miss_left hG.isPartial hG.hβ hPne hm1_in
            rw [hmis]; simp [hG.hαβ]
          · have hm1' : (st.ms r).1 = 1 := by have := hms.1; omega
            simp only [hm1', colorOfBit_one] at hm1_in ⊢
            have hmis := hP_r.miss_flipPath_start_of_miss_right hG.isPartial hG.hα hPne hm1_in
            rw [hmis]; simp [hG.hαβ.symm]
        · rw [hχ'_eq]
          by_cases hm2 : (st.ms r).2 = 0
          · simp only [hm2, colorOfBit_zero] at hm2_in
            simp only [hm2, flipBit, show 1 - 0 = 1 by rfl, colorOfBit_one]
            have hmis := hP_r.miss_flipPath_end_of_miss_left hG.isPartial hG.hβ hPne hm2_in
            rw [hmis]; exact Finset.mem_insert_self _ _
          · have hm2' : (st.ms r).2 = 1 := by have := hms.2; omega
            simp only [hm2', colorOfBit_one] at hm2_in
            simp only [hm2', flipBit, show 1 - 1 = 0 by rfl, colorOfBit_zero]
            have hmis := hP_r.miss_flipPath_end_of_miss_right hG.isPartial hG.hα hPne hm2_in
            rw [hmis]; exact Finset.mem_insert_self _ _
        · rw [hχ'_eq, flipBit_invol hms.2]
          by_cases hm2 : (st.ms r).2 = 0
          · simp only [hm2, colorOfBit_zero] at hm2_in ⊢
            have hmis := hP_r.miss_flipPath_end_of_miss_left hG.isPartial hG.hβ hPne hm2_in
            rw [hmis]; simp [hG.hαβ]
          · have hm2' : (st.ms r).2 = 1 := by have := hms.2; omega
            simp only [hm2', colorOfBit_one] at hm2_in ⊢
            have hmis := hP_r.miss_flipPath_end_of_miss_right hG.isPartial hG.hα hPne hm2_in
            rw [hmis]; simp [hG.hαβ.symm]
      · -- `r' ≠ r`: no vertex of `r'` equals `e1` or `e2`, so `miss` and all path edges are unchanged!
        have hnot_ep : ∀ y (hy : y < M.V), st.S y = r' →
            M.globV y hy ≠ M.globV (st.ep r).1 he1 ∧ M.globV y hy ≠ M.globV (st.ep r).2 he2 := by
          intro y hy hSy
          have hnot_vs : M.globV y hy ∉ vs := fun hm => hr'eq (hSy.symm.trans ((hmem y hy).mp hm))
          have hhl := puf_walkVertices_head_last hw hhead hlast
          have he1_vs : M.globV (st.ep r).1 he1 ∈ vs := by
            rw [← hhl.1]; exact List.getElem_mem (by rw [hw.1]; omega)
          have he2_vs : M.globV (st.ep r).2 he2 ∈ vs := by
            rw [← hhl.2]; exact List.getElem_mem (by rw [hw.1]; omega)
          exact ⟨fun h => hnot_vs (h ▸ he1_vs), fun h => hnot_vs (h ▸ he2_vs)⟩
        have hmiss_eq : ∀ y (hy : y < M.V), st.S y = r' →
            G.miss Δ χ' (M.globV y hy) = G.miss Δ χ (M.globV y hy) := by
          intro y hy hSy
          obtain ⟨hn1, hn2⟩ := hnot_ep y hy hSy
          rw [hχ'_eq]; exact hP.miss_flipPath_of_ne hn1 hn2
        rcases hG.comps r' hr' hSr' with hcyc | hpath
        · left
          intro y hy hSy
          rw [hmiss_eq y hy hSy]; exact hcyc y hy hSy
        · right
          obtain ⟨he1', he2', P', vs', hP', hw', hhead', hlast', hnd', hmem', hsz1', hszgt'⟩ := hpath
          dsimp only [IsPathComp, pathUFFlipState]
          simp only [hr'eq, false_and, ↓reduceIte]
          have hdisj_P : ∀ e ∈ P', e ∉ P := by
            intro e heP' heP
            have heq_rev := hP.eq_or_reverse_of_mem hG.isPartial hP' heP heP'
            have he1'_r' : st.S (st.ep r').1 = r' := (hmem' _ he1').mp (by
              rw [← (puf_walkVertices_head_last hw' hhead' hlast').1]
              exact List.getElem_mem (by rw [hw'.1]; omega))
            obtain ⟨hn1, hn2⟩ := hnot_ep _ he1' he1'_r'
            rcases heq_rev with ⟨heq, -⟩ | ⟨heq, -⟩
            · exact hn1 heq
            · exact hn2 heq
          have he1'_r' : st.S (st.ep r').1 = r' := (hmem' _ he1').mp (by
            rw [← (puf_walkVertices_head_last hw' hhead' hlast').1]
            exact List.getElem_mem (by rw [hw'.1]; omega))
          have he2'_r' : st.S (st.ep r').2 = r' := (hmem' _ he2').mp (by
            rw [← (puf_walkVertices_head_last hw' hhead' hlast').2]
            exact List.getElem_mem (by rw [hw'.1]; omega))
          have hP'_still : G.IsMaxAltPathFrom Δ χ' α β (M.globV (st.ep r').1 he1')
              (M.globV (st.ep r').2 he2') P' := by
            refine ⟨⟨hP'.1.1, ?_⟩, ?_, ?_⟩
            · rcases hP'.1.2 with halt | halt
              · left; intro i hi
                rw [hχ'_eq, flipPath_of_not_mem _ _ _ (hdisj_P _ (List.getElem_mem hi))]
                exact halt i hi
              · right; intro i hi
                rw [hχ'_eq, flipPath_of_not_mem _ _ _ (hdisj_P _ (List.getElem_mem hi))]
                exact halt i hi
            · intro hnil; rw [hmiss_eq _ he1' he1'_r']; exact hP'.2.1 hnil
            · intro hne'; rw [hmiss_eq _ he1' he1'_r', hmiss_eq _ he2' he2'_r']; exact hP'.2.2 hne'
          refine ⟨he1', he2', P', vs', hP'_still, hw', hhead', hlast', hnd', hmem', hsz1', fun hgt' => ?_⟩
          rw [hmiss_eq _ he1' he1'_r', hmiss_eq _ he2' he2'_r']
          exact hszgt' hgt'
  }


/-- When no edge of `G` has color `α` or `β` under `χ`, `pathUFInitState` with all-zero `edgeBase`
satisfies `PathUFGraphInv`. -/
theorem PathUFGraphInv.init_empty {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    (hM : M.MatchesGraph G) (hχ : G.IsPartialColoring Δ χ)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) (hαβ : α ≠ β)
    (hnoAB : ∀ e ∈ G.edges, χ e ≠ some α ∧ χ e ≠ some β) :
    PathUFGraphInv M G Δ α β χ pathUFInitState (List.replicate M.K 0) where
  matchesGraph := hM
  isPartial := hχ
  hα := hα
  hβ := hβ
  hαβ := hαβ
  rep_lt x hx := hx
  rep_rep _ _ := rfl
  par_lt _ _ := by dsimp only [pathUFInitState]; omega
  ep_lt r hr _ := ⟨hr, hr⟩
  ms_lt _ _ _ := by dsimp only [pathUFInitState]; exact ⟨by omega, by omega⟩
  edgeBase_len := List.length_replicate
  edgeBase_lt i hi := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]; omega
  ab_tracked e he hcab := by
    exfalso; obtain ⟨h1, h2⟩ := hnoAB e he
    rcases hcab with h | h <;> [exact h1 h; exact h2 h]
  edge_decode_zero i hi _ := hnoAB (M.globE i hi) (hM i hi).1
  edge_decode_pos i hi hpos := by
    exfalso; apply hpos
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  comps r hr _ := by
    right
    have hmiss_both : α ∈ G.miss Δ χ (M.globV r hr) ∧ β ∈ G.miss Δ χ (M.globV r hr) := by
      refine ⟨mem_miss.mpr ⟨Finset.mem_Icc.mp hα, fun e he _ hc => (hnoAB e he).1 hc⟩,
              mem_miss.mpr ⟨Finset.mem_Icc.mp hβ, fun e he _ hc => (hnoAB e he).2 hc⟩⟩
    have hc1 : pufClassSize M.V id r = 1 := by
      unfold pufClassSize; rw [Finset.card_eq_one]
      exact ⟨r, by ext z; simp only [Finset.mem_filter, Finset.mem_range, id_eq,
        Finset.mem_singleton]; omega⟩
    dsimp only [IsPathComp, pathUFInitState]
    refine ⟨hr, hr, [], [M.globV r hr],
      ⟨⟨IsPathFrom.nil _, Or.inl (AltColors.nil _ _ _)⟩, fun _ => hmiss_both, fun h => absurd rfl h⟩,
      WalkVertices.nil _, rfl, rfl, List.nodup_singleton _, fun x hx => ?_,
      fun _ => ⟨rfl, rfl, rfl⟩, fun hgt => absurd hc1 (by omega)⟩
    simp only [List.mem_singleton, id_eq]
    exact ⟨fun h => M.globV_inj hx hr h, fun h => by subst h; rfl⟩

/-! ### Determinism of `forLoopStep` with respect to orientation -/

/-- `forLoopStep` (`Vizing/Bipartite/Algorithm1.lean`) is independent of the choice of orientation
`(u, v)` witnessing `Popular G Δ st.χ α β e`: for any `(u, v)` with `G.ends e = s(u, v)`,
`α ∈ G.miss Δ st.χ u`, and `β ∈ G.miss Δ st.χ v`, `forLoopStep` matches the explicit 3-branch
transition with `(u, v)`. -/
theorem forLoopStep_eq_of_orient {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} {st : ForLoopState E} {e : E} {u v : V}
    (hends : G.ends e = s(u, v))
    (hαu : α ∈ G.miss Δ st.χ u) (hβv : β ∈ G.miss Δ st.χ v) :
    forLoopStep G Δ α β st e =
      let Φ₁ := st.Φ'.erase e
      if α ∈ G.miss Δ st.χ u ∧ α ∈ G.miss Δ st.χ v then
        { χ := Function.update st.χ e (some α)
          Φ' := Φ₁
          colored := insert e st.colored
          steps := st.steps + 1 }
      else if β ∈ G.miss Δ st.χ u ∧ β ∈ G.miss Δ st.χ v then
        { χ := Function.update st.χ e (some β)
          Φ' := Φ₁
          colored := insert e st.colored
          steps := st.steps + 1 }
      else
        let Pu := G.maxAltPath Δ st.χ α β u
        let z := G.maxAltPathEnd Δ st.χ α β u
        { χ := Function.update (flipPath st.χ α β Pu) e (some β)
          Φ' := Φ₁.filter fun e' => z ∉ G.ends e'
          colored := insert e st.colored
          steps := st.steps + 1 } := by
  classical
  have hpop : Popular G Δ st.χ α β e := ⟨u, v, hends, hαu, hβv⟩
  unfold forLoopStep
  dsimp only
  simp only [hpop, ↓reduceDIte]
  have hspec := hpop.choose_spec.choose_spec
  generalize hpop.choose_spec.choose = v' at hspec ⊢
  generalize hpop.choose = u' at hspec ⊢
  have hpair : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) :=
    Sym2.eq_iff.mp (hspec.1.symm.trans hends)
  rcases hpair with ⟨rfl, rfl⟩ | ⟨hu', hv'⟩
  · rfl
  · rw [hu', hv'] at hspec ⊢
    have hα1 : α ∈ G.miss Δ st.χ v ∧ α ∈ G.miss Δ st.χ u := ⟨hspec.2.1, hαu⟩
    have hα2 : α ∈ G.miss Δ st.χ u ∧ α ∈ G.miss Δ st.χ v := ⟨hαu, hspec.2.1⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hα1 h),
        ite_eq_left_iff.mpr (fun h => absurd hα2 h)]

end Sec3

end Vizing
