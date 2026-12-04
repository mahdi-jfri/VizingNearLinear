module

public import Vizing.Sec3Prog.BipColorViewOps
import Mathlib.Tactic.Ring

/-!
# Alternating-path traversal and two-pass flip on `bipView`

Implements the two alternating-path primitives needed by Algorithm 1's `while` loop
(`Vizing/Bipartite/Algorithm1.lean`, Lines 98–105) on top of `bipBaseFrozen` and `bipView`
(`Vizing/Sec3Prog/BipColorViewOps.lean`):

* `bipViewTraversePath`: traces `P = G.maxAltPath Δ χ_view c1 c2 x0` edge-by-edge into `pathBuf`,
  capped at `remCap` edges. Returns `len = min P.length remCap` and writes `(endV, trunc)` into a
  2-cell buffer `out2` (`trunc = 0` iff `P.length ≤ remCap`, in which case `endV = maxAltPathEnd`).
  Runs in `O(min P.length remCap + 1)` deterministic steps.
* `bipViewFlipBuf`: given `P = G.maxAltPath Δ χ_view c1 c2 x0` in `pathBuf[0..len-1]`, executes a
  two-pass flip (Pass 1 uncolors all `len` edges; Pass 2 colors them with swapped colors), keeping
  `IsPartialColoring` at every `bipViewSetColor` call and establishing `flipPath χ_view c1 c2 P` in
  `O(len + 1)` amortized steps.
* `alg1PathMod`: non-recursive module bundling both procedures with `alg1PathMod_noRand` and
  `alg1PathMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Pure graph lemmas for alternating paths -/

/-- When `c1 ∈ G.miss Δ χ x0` and `c2 ∈ [1..Δ]`, the edges of `P = G.maxAltPath Δ χ c1 c2 x0`
alternate starting with `c2` (`P[i]` has color `c2` for even `i`, `c1` for odd `i`). -/
theorem maxAltPath_altColors_start_right {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (hpart : G.IsPartialColoring Δ χ)
    {c1 c2 : ℕ} (hc1 : c1 ∈ Finset.Icc 1 Δ) (hc2 : c2 ∈ Finset.Icc 1 Δ)
    {x0 : Fin n} (hmiss : c1 ∈ G.miss Δ χ x0) :
    AltColors χ c2 c1 (G.maxAltPath Δ χ c1 c2 x0) := by
  have hP := G.maxAltPath_spec hpart hc1 hc2 (Or.inl hmiss)
  cases hp : G.maxAltPath Δ χ c1 c2 x0 with
  | nil => exact AltColors.nil χ c2 c1
  | cons e es =>
    have hfirst := hP.first_altColors_of_miss hmiss
    rw [hp] at hfirst
    exact (hfirst (by simp)).1

/-- At the end vertex `y = G.maxAltPathEnd Δ χ c1 c2 x0`, the next expected alternating color
`if P.length % 2 = 0 then c2 else c1` is missing at `y`. -/
theorem maxAltPathEnd_miss_next_color {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (hpart : G.IsPartialColoring Δ χ)
    {c1 c2 : ℕ} (hc1 : c1 ∈ Finset.Icc 1 Δ) (hc2 : c2 ∈ Finset.Icc 1 Δ)
    {x0 : Fin n} (hmiss : c1 ∈ G.miss Δ χ x0) :
    (if (G.maxAltPath Δ χ c1 c2 x0).length % 2 = 0 then c2 else c1) ∈
      G.miss Δ χ (G.maxAltPathEnd Δ χ c1 c2 x0) := by
  have hP := G.maxAltPath_spec hpart hc1 hc2 (Or.inl hmiss)
  set P := G.maxAltPath Δ χ c1 c2 x0
  set y := G.maxAltPathEnd Δ χ c1 c2 x0
  cases hp : P with
  | nil =>
    have hxy : x0 = y := (hp ▸ hP.1.1).eq_of_nil
    have hboth := hP.2.1 hp
    simpa [← hxy] using hboth.2
  | cons e es =>
    have hne : P ≠ [] := by rw [hp]; simp
    have hne_col : c1 ≠ c2 := hP.ne_colors_of_ne_nil hne
    have halt : AltColors χ c2 c1 P := by
      have := maxAltPath_altColors_start_right hpart hc1 hc2 hmiss
      simpa only [P] using this
    obtain ⟨vs, hwalk, _, hlast, _⟩ := hP.1.1
    have hlen_pos : 0 < P.length := by rw [hp]; simp
    have hlast_idx : P.length - 1 < P.length := by omega
    have hstep := hwalk.step (P.length - 1) hlast_idx
    have hy_eq : vs[P.length]'(by rw [hwalk.length_eq]; omega) = y := by
      have hgl : vs.getLast? = vs[vs.length - 1]? := List.getLast?_eq_getElem?
      rw [hwalk.length_eq, Nat.add_sub_cancel, List.getElem?_eq_getElem (by rw [hwalk.length_eq]; omega)] at hgl
      rw [hlast] at hgl
      exact (Option.some.inj hgl).symm
    have hvs_sub : vs[P.length - 1 + 1]'(by rw [hwalk.length_eq]; omega) =
        vs[P.length]'(by rw [hwalk.length_eq]; omega) := by
      congr 1; omega
    have hy_mem : y ∈ G.ends (P[P.length - 1]'hlast_idx) := by
      rw [hstep.2, hvs_sub, hy_eq]
      exact Sym2.mem_mk_right _ _
    have hcol_last := halt (P.length - 1) hlast_idx
    have hor := (hP.2.2 hne).2
    by_cases heven : P.length % 2 = 0
    · rw [← hp, ite_eq_left heven]
      have hodd : (P.length - 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte] at hcol_last
      have hnot_c1 : c1 ∉ G.miss Δ χ y := fun hm =>
        (mem_miss.mp hm).2 _ hstep.1 hy_mem hcol_last
      rcases hor with h1 | h2
      · exact absurd h1 hnot_c1
      · exact h2
    · rw [← hp, ite_eq_right heven]
      have hev1 : (P.length - 1) % 2 = 0 := by omega
      simp only [hev1, ↓reduceIte] at hcol_last
      have hnot_c2 : c2 ∉ G.miss Δ χ y := fun hm =>
        (mem_miss.mp hm).2 _ hstep.1 hy_mem hcol_last
      rcases hor with h1 | h2
      · exact h1
      · exact absurd h2 hnot_c2

/-- The edge IDs of a list of edges `P : List (Fin m)` as `List ℕ`. -/
def edgeNatList {m : ℕ} (P : List (Fin m)) : List ℕ :=
  P.map Fin.val

@[simp, sep_len] theorem length_edgeNatList {m : ℕ} (P : List (Fin m)) :
    (edgeNatList P).length = P.length := by
  simp [edgeNatList]

/-- Partial coloring during Pass 1 of `bipViewFlipBuf`: first `k` edges of `P` uncolored. -/
def uncolorPathPrefix {m : ℕ} (χ : Fin m → Option ℕ) (P : List (Fin m)) (k : ℕ) (e : Fin m) :
    Option ℕ :=
  if e ∈ P.take k then none else χ e

/-- Partial coloring during Pass 2 of `bipViewFlipBuf`: first `k` edges of `P` swapped, remaining
edges of `P` uncolored. -/
def recolorPathPrefix {m : ℕ} (χ : Fin m → Option ℕ) (c1 c2 : ℕ) (P : List (Fin m)) (k : ℕ)
    (e : Fin m) : Option ℕ :=
  if e ∈ P.take k then swapColor c1 c2 (χ e)
  else if e ∈ P then none
  else χ e

theorem uncolorPathPrefix_zero {m : ℕ} (χ : Fin m → Option ℕ) (P : List (Fin m)) :
    uncolorPathPrefix χ P 0 = χ := by
  funext e; simp [uncolorPathPrefix]

theorem uncolorPathPrefix_succ {m : ℕ} (χ : Fin m → Option ℕ) {P : List (Fin m)} {k : ℕ}
    (hk : k < P.length) :
    Function.update (uncolorPathPrefix χ P k) (P[k]'hk) none = uncolorPathPrefix χ P (k + 1) := by
  funext e
  by_cases hke : e = P[k]'hk
  · subst hke
    rw [Function.update_self]
    unfold uncolorPathPrefix
    rw [List.take_succ_eq_append_getElem hk]
    simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
  · rw [Function.update_of_ne hke]
    unfold uncolorPathPrefix
    rw [List.take_succ_eq_append_getElem hk]
    simp only [List.mem_append, List.mem_singleton, hke, or_false]

theorem recolorPathPrefix_zero {m : ℕ} (χ : Fin m → Option ℕ) (c1 c2 : ℕ) (P : List (Fin m)) :
    recolorPathPrefix χ c1 c2 P 0 = uncolorPathPrefix χ P P.length := by
  funext e; simp [recolorPathPrefix, uncolorPathPrefix]

theorem recolorPathPrefix_full {m : ℕ} (χ : Fin m → Option ℕ) (c1 c2 : ℕ) (P : List (Fin m)) :
    recolorPathPrefix χ c1 c2 P P.length = flipPath χ c1 c2 P := by
  funext e
  unfold recolorPathPrefix flipPath
  simp only [List.take_length]
  by_cases he : e ∈ P <;> simp [he]

theorem recolorPathPrefix_succ {m : ℕ} {χ : Fin m → Option ℕ} {c1 c2 : ℕ} {P : List (Fin m)}
    (halt : AltColors χ c2 c1 P) {k : ℕ} (hk : k < P.length) :
    Function.update (recolorPathPrefix χ c1 c2 P k) (P[k]'hk)
        (some (if k % 2 = 0 then c1 else c2)) =
      recolorPathPrefix χ c1 c2 P (k + 1) := by
  funext e
  by_cases hke : e = P[k]'hk
  · subst hke
    rw [Function.update_self]
    unfold recolorPathPrefix
    rw [List.take_succ_eq_append_getElem hk]
    simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
    have hcol := halt k hk
    rw [hcol]
    split_ifs
    · exact (swapColor_some_right c1 c2).symm
    · exact (swapColor_some_left c1 c2).symm
  · rw [Function.update_of_ne hke]
    unfold recolorPathPrefix
    rw [List.take_succ_eq_append_getElem hk]
    simp only [List.mem_append, List.mem_singleton, hke, or_false]

theorem recolorPathPrefix_at_none {m : ℕ} {χ : Fin m → Option ℕ} {c1 c2 : ℕ} {P : List (Fin m)}
    (hnd : P.Nodup) {k : ℕ} (hk : k < P.length) :
    recolorPathPrefix χ c1 c2 P k (P[k]'hk) = none := by
  have hnot : P[k]'hk ∉ P.take k := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    rw [List.length_take] at hj
    have hj_lt : j < k := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    rw [List.getElem_take] at heq
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  unfold recolorPathPrefix
  simp [hnot, List.getElem_mem hk]

/-- Any color assigned by `recolorPathPrefix χ c1 c2 P k` coincides with `flipPath χ c1 c2 P`,
so every color valid for `P[k]` in `flipPath χ c1 c2 P` is missing at both endpoints of `P[k]`
under `Function.update (recolorPathPrefix χ c1 c2 P k) P[k] none`. -/
theorem recolorPathPrefix_miss_endpoints {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} {c1 c2 : ℕ} {P : List (Fin m)}
    (hpart_flip : G.IsPartialColoring Δ (flipPath χ c1 c2 P))
    (hc1 : c1 ∈ Finset.Icc 1 Δ) (hc2 : c2 ∈ Finset.Icc 1 Δ)
    (hsub : ∀ e ∈ P, e ∈ G.edges) (halt : AltColors χ c2 c1 P)
    {k : ℕ} (hk : k < P.length) (w : Fin n) (hw : w ∈ G.ends (P[k]'hk)) :
    (if k % 2 = 0 then c1 else c2) ∈
      G.miss Δ (Function.update (recolorPathPrefix χ c1 c2 P k) (P[k]'hk) none) w := by
  have hnew_Icc : (if k % 2 = 0 then c1 else c2) ∈ Finset.Icc 1 Δ := by split_ifs <;> assumption
  have hflip_k : flipPath χ c1 c2 P (P[k]'hk) = some (if k % 2 = 0 then c1 else c2) := by
    rw [flipPath_of_mem χ c1 c2 (List.getElem_mem hk), halt k hk]
    split_ifs
    · exact swapColor_some_right c1 c2
    · exact swapColor_some_left c1 c2
  rw [mem_miss]
  refine ⟨Finset.mem_Icc.mp hnew_Icc, fun f hfE hfw hfc => ?_⟩
  by_cases hfk : f = P[k]'hk
  · subst hfk; rw [Function.update_self] at hfc; simp at hfc
  · rw [Function.update_of_ne hfk] at hfc
    have hflip_f : flipPath χ c1 c2 P f = some (if k % 2 = 0 then c1 else c2) := by
      unfold recolorPathPrefix at hfc
      by_cases h1 : f ∈ P.take k
      · rw [ite_eq_left h1] at hfc
        rw [flipPath_of_mem χ c1 c2 (List.mem_of_mem_take h1)]
        exact hfc
      · rw [ite_eq_right h1] at hfc
        by_cases h2 : f ∈ P
        · rw [ite_eq_left h2] at hfc; simp at hfc
        · rw [ite_eq_right h2] at hfc
          rw [flipPath_of_not_mem χ c1 c2 h2]
          exact hfc
    exact hpart_flip.2 f hfE (P[k]'hk) (hsub _ (List.getElem_mem hk)) hfk ⟨w, hfw, hw⟩ _ hflip_f hflip_k

private theorem bipView_extract_isPartial (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)) (χ_base χ_view : Fin vcfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    bipView vh vcfg G χ_base χ_view missL0 numSets ≤
      ⌜G.IsPartialColoring vcfg.Δ χ_view⌝ * bipView vh vcfg G χ_base χ_view missL0 numSets := by
  intro h c hx
  have hx' := hx
  unfold bipView at hx'
  rw [Assn.iSup_apply] at hx'
  obtain ⟨A, hA⟩ := hx'
  simp only [mul_assoc] at hA
  obtain ⟨h1, h2, c1, c2, _, rfl, rfl, hp, _⟩ := hA
  exact ⟨Heap.empty, h1.union h2, 0, c1 + c2,
    Heap.disjoint_empty_left _, (Heap.empty_union _).symm, (zero_add _).symm,
    ⟨hp.1.isPartial_view, rfl, rfl⟩, hx⟩

/-! ### Capped alternating-path traversal (`bipViewTraversePath`) -/

/-- Trace the maximal `{c1, c2}`-alternating path starting at `x0` on `(bh, vh)` into `pathBuf`,
stopping after at most `remCap` edges. Returns `len = min |P| remCap` and writes `(endV, trunc)`
into `out2` (`trunc = 0` iff `|P| ≤ remCap`, with `endV = maxAltPathEnd`). Keeps `tmp2` zeroed. -/
wram_def bipViewTraversePath (fViewEOC fGetEnds : ℕ)
    (bh, vh, x0, c1, c2, remCap, pathBuf, out2, tmp2) {
  cur := x0
  curCol := c2
  otherCol := c1
  len := 0
  trunc := 0
  go := 1
  if c1 == c2 {
    go := 0
  }
  while go == 1 {
    ePlus := fViewEOC(bh, vh, cur, curCol)
    if ePlus == 0 {
      go := 0
    } else {
      if len == remCap {
        trunc := 1
        go := 0
      } else {
        e := ePlus - 1
        mem[pathBuf + len] := e
        len := len + 1
        r := fGetEnds(bh, e, tmp2)
        eu := mem[tmp2]
        ev := mem[tmp2 + 1]
        mem[tmp2] := 0
        mem[tmp2 + 1] := 0
        if eu == cur {
          cur := ev
        } else {
          cur := eu
        }
        sw := curCol
        curCol := otherCol
        otherCol := sw
      }
    }
  }
  mem[out2] := cur
  mem[out2 + 1] := trunc
  return len
}

/-- Bundled input for `bipViewTraversePath`. -/
structure BipViewTraverseData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  x0 : ℕ
  c1 : ℕ
  c2 : ℕ
  remCap : ℕ
  bufCap : ℕ
  o0 : ℕ
  o1 : ℕ

/-- Specification of `bipViewTraversePath`: traces `P = G.maxAltPath cfg.Δ χ_view c1 c2 x0` into
`pathBuf` up to `remCap ≤ bufCap` edges, returning `len = min P.length remCap` and writing
`(endV, trunc)` to `out2`, in `O(min P.length remCap + 1)` deterministic steps. -/
def bipViewTraversePathSpec : Spec BipViewTraverseData where
  pre := fun D args =>
    ⨆ (bh : ℕ) (vh : ℕ) (pathBuf : ℕ) (out2 : ℕ) (tmp2 : ℕ),
      ⌜args = [bh, vh, D.x0, D.c1, D.c2, D.remCap, pathBuf, out2, tmp2] ∧
        D.remCap ≤ D.bufCap ∧
        D.c1 ∈ Finset.Icc 1 D.cfg.Δ ∧ D.c2 ∈ Finset.Icc 1 D.cfg.Δ ∧
        ∃ hx : D.x0 < D.cfg.n, D.c1 ∈ D.G.miss D.cfg.Δ D.χ_view ⟨D.x0, hx⟩⌝ *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
      Assn.free pathBuf D.bufCap *
      (out2 ↦ D.o0) * (out2 + 1 ↦ D.o1) *
      Assn.free tmp2 2
  post := fun D args len =>
    ⨆ (bh : ℕ) (vh : ℕ) (pathBuf : ℕ) (out2 : ℕ) (tmp2 : ℕ) (endV : ℕ) (trunc : ℕ),
      ⌜args = [bh, vh, D.x0, D.c1, D.c2, D.remCap, pathBuf, out2, tmp2] ∧
        ∀ hx : D.x0 < D.cfg.n,
          let P := D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩
          len = min P.length D.remCap ∧
          trunc = (if P.length ≤ D.remCap then 0 else 1) ∧
          (trunc = 0 → endV = (D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩).1)⌝ *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
      (⨆ buf : List ℕ,
        ⌜∀ hx : D.x0 < D.cfg.n,
          buf = edgeNatList ((D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩).take len) ++
            List.replicate (D.bufCap - len) 0⌝ *
        Assn.list pathBuf buf) *
      (out2 ↦ endV) * (out2 + 1 ↦ trunc) *
      Assn.free tmp2 2

/-- Path-length cost bound `min P.length remCap` for `bipViewTraversePath`. -/
noncomputable def traverseLen (D : BipViewTraverseData) : ℕ :=
  if hx : D.x0 < D.cfg.n then
    min (D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩).length D.remCap
  else 0

theorem bipViewTraversePath_meets {w : ℕ} {p : Program} {f fViewEOC fGetEnds : ℕ}
    {FEOC FEnds : ℕ}
    (hp : p.procs[f]? = some (bipViewTraversePath fViewEOC fGetEnds))
    (hEOC : Meets w p fViewEOC (bipViewEdgeOfColorSpec.withCost fun _ _ => FEOC))
    (hEnds : Meets w p fGetEnds (bipBaseGetEndsPairSpec.withCost fun _ _ => FEnds)) :
    Meets w p f (bipViewTraversePathSpec.withCost fun D _ =>
      (traverseLen D + 1) * (FEOC + FEnds + 130) + 90) := by
  sep_enter D with hcap hc1 hc2 hxmiss
  obtain ⟨hx0, hmiss⟩ := hxmiss
  sep_apply bipView_extract_isPartial vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets
  have hpart : D.G.IsPartialColoring D.cfg.Δ D.χ_view := by assumption
  sep_words
  set x0F : Fin D.cfg.n := ⟨D.x0, hx0⟩
  set P := D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 x0F
  set yF := D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.c1 D.c2 x0F
  have huniv : D.G.edges = Finset.univ := hwords_2
  have hP := D.G.maxAltPath_spec hpart hc1 hc2 (Or.inl hmiss)
  have halt := maxAltPath_altColors_start_right hpart hc1 hc2 hmiss
  have hmiss_end := maxAltPathEnd_miss_next_color hpart hc1 hc2 hmiss
  obtain ⟨vs, hwalk, hhead, hlast, _⟩ := hP.1.1
  have hwl : vs.length = P.length + 1 := hwalk.length_eq
  have hvs0 : vs[0]'(by omega) = x0F := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hvs_end : vs[P.length]'(by omega) = yF := by
    have hgl : vs.getLast? = vs[vs.length - 1]? := List.getLast?_eq_getElem?
    rw [hwl, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)] at hgl
    rw [hlast] at hgl
    exact (Option.some.inj hgl).symm
  have htrav : traverseLen D = min P.length D.remCap := by
    unfold traverseLen; rw [dite_eq_left hx0]
  set L := min P.length D.remCap
  have hc1_bounds := Finset.mem_Icc.mp hc1
  have hc2_bounds := Finset.mem_Icc.mp hc2
  have htmp2 : Assn.free tmp2 2 = (tmp2 ↦ 0) * (tmp2 + 1 ↦ 0) := by
    rw [Assn.free]; simp [Assn.list_cons, Assn.list_nil]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Handle `if c1 == c2 { go := 0 }`
  sep_step
  · -- `c1 = c2`: `P = []`, `yF = x0F`, `go` becomes `0`
    have hPnil : P = [] := by
      by_contra hne
      exact hP.ne_colors_of_ne_nil hne hcond
    have hy_eq : yF = x0F := by
      have hpath : D.G.IsPathFrom x0F yF P := hP.1.1
      rw [hPnil] at hpath
      exact hpath.eq_of_nil.symm
    have hL0 : L = 0 := by simp [L, hPnil]
    sep_step
    -- `while go == 1` with `go = 0` terminates immediately
    sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[bh, vh, D.x0, D.c1, D.c2, D.remCap, pathBuf, out2, tmp2,
        D.x0, D.c2, D.c1, 0, 0, 0, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2],
       True, 30,
       [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
        bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets,
        Assn.free pathBuf D.bufCap, (out2 ↦ D.o0), (out2 + 1 ↦ D.o1), Assn.free tmp2 2]⟩)
      (fun _ => 0) from (0, 0, 0, 0, 0, 0) with ⟨r1, r2, r3, r4, r5, r6⟩
    · have hbuf0 : Assn.free pathBuf D.bufCap = Assn.list pathBuf (List.replicate D.bufCap 0) := rfl
      sep_apply hbuf0.le
      sep_run
      · intro hx'
        have hP' : D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx'⟩ = [] := hPnil
        have hy' : D.G.maxAltPathEnd D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx'⟩ = x0F := hy_eq
        simp [hP', hy', x0F]
      · intro hx'
        have hP' : D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx'⟩ = [] := hPnil
        simp [hP', edgeNatList]
  · -- `c1 ≠ c2`: run the main traversal loop!
    sep_step -- skip `.nop` of `if` without `else`
    have hbuf0 : Assn.free pathBuf D.bufCap =
        Assn.list pathBuf (edgeNatList (P.take 0) ++ List.replicate (D.bufCap - 0) 0) := by
      simp [edgeNatList, Assn.free]
    sep_apply hbuf0.le
    -- Loop invariant indexed by `(go, len, trunc, r1..r6)`:
    -- `go ∈ {0, 1}`; when `go = 1`, `len ≤ L` and `trunc = 0`, `cur = vs[len]`,
    -- `curCol = if len % 2 = 0 then c2 else c1`, `otherCol = if len % 2 = 0 then c1 else c2`;
    -- when `go = 0`, `len = L`, `trunc = if P.length ≤ remCap then 0 else 1`,
    -- and if `trunc = 0` then `cur = yF.1`.
    sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[bh, vh, D.x0, D.c1, D.c2, D.remCap, pathBuf, out2, tmp2,
        s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
        s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2],
       s.2.2.2.1 ≤ L ∧
         (s.2.2.2.2.2.1 = 1 →
           s.2.2.2.2.1 = 0 ∧
           (∀ hlen : s.2.2.2.1 ≤ P.length,
             s.1 = (vs[s.2.2.2.1]'(by omega)).1) ∧
           s.2.1 = (if s.2.2.2.1 % 2 = 0 then D.c2 else D.c1) ∧
           s.2.2.1 = (if s.2.2.2.1 % 2 = 0 then D.c1 else D.c2)) ∧
         (s.2.2.2.2.2.1 ≠ 1 →
           s.2.2.2.1 = L ∧
           s.2.2.2.2.1 = (if P.length ≤ D.remCap then 0 else 1) ∧
           (s.2.2.2.2.1 = 0 → s.1 = yF.1)),
       (if s.2.2.2.2.2.1 = 1 then (L - s.2.2.2.1 + 1) * (FEOC + FEnds + 120) else 0) + 30,
       [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
        bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets,
        Assn.list pathBuf (edgeNatList (P.take s.2.2.2.1) ++ List.replicate (D.bufCap - s.2.2.2.1) 0),
        (out2 ↦ D.o0), (out2 + 1 ↦ D.o1), Assn.free tmp2 2]⟩)
      (fun s => (L - s.2.2.2.1) * 2 + (if s.2.2.2.2.2.1 = 1 then 1 else 0))
      from (D.x0, D.c2, D.c1, 0, 0, 1, 0, 0, 0, 0, 0, 0)
      with ⟨cur, curCol, otherCol, len, trunc, go, ePlus_c, e_c, r_c, eu_c, ev_c, sw_c⟩
    · -- Loop body: `go = 1`
      obtain ⟨rfl, hcur_eq, hcc, hoc⟩ := hinv_1 hcond_1
      have hlen_le_P : len ≤ P.length := le_trans hinv (Nat.min_le_left _ _)
      have hcur_val : cur = (vs[len]'(by omega)).1 := hcur_eq hlen_le_P
      have hcur_lt : cur < D.cfg.n := hcur_val ▸ (vs[len]'(by omega)).2
      have hcc_Icc : curCol ∈ Finset.Icc 1 D.cfg.Δ := by rw [hcc]; split_ifs <;> assumption
      have hcc_bounds := Finset.mem_Icc.mp hcc_Icc
      sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets⟩ :
        Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
          (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ) with heoc_raw
      have heoc_spec : EdgeOfColorSpec D.G D.χ_view (vs[len]'(by omega)) curCol ePlus := by
        have h1 := heoc_raw hcur_lt
        have hfin : (⟨cur, hcur_lt⟩ : Fin D.cfg.n) = vs[len]'(by omega) :=
          Fin.ext hcur_val
        rwa [hfin] at h1
      sep_step
      · -- `ePlus == 0`: no `curCol`-edge at `vs[len]`, so `len = P.length`!
        have hlen_eq_P : len = P.length := by
          by_contra hne
          have hlt : len < P.length := by omega
          have hst := hwalk.step len hlt
          have hcol := halt len hlt
          have hcol' : D.χ_view (P[len]'hlt) = some curCol := by rw [hcc]; exact hcol
          have hmem : vs[len]'(by omega) ∈ D.G.ends (P[len]'hlt) := by
            rw [hst.2]; exact Sym2.mem_mk_left _ _
          exact heoc_spec.1 hcond_2 (P[len]'hlt) hmem hcol'
        have hP_le_rem : P.length ≤ D.remCap := by
          have : len ≤ D.remCap := le_trans hinv (Nat.min_le_right _ _)
          omega
        have hlen_eq_L : len = L := by omega
        have hcur_y : cur = yF.1 := by
          rw [hcur_val]; congr 1; simp only [← hvs_end, hlen_eq_P]
        have hcr1 : (1 : ℤ) ≤ ↑(L - len) + 1 := by omega
        have hFE : (0 : ℤ) ≤ ↑FEOC := Nat.cast_nonneg _
        have hFN : (0 : ℤ) ≤ ↑FEnds := Nat.cast_nonneg _
        sep_run
        · simp only [hcond_1, ↓reduceIte]; push_cast; nlinarith only [hcr1, hFE, hFN]
        · exact fun _ => ⟨hlen_eq_L, (ite_eq_left hP_le_rem).symm, fun _ => hcur_y⟩
        · simp [hcond_1]
      · -- `ePlus > 0`: there IS a `curCol`-edge at `vs[len]`, so `len < P.length`!
        have hlen_lt_P : len < P.length := by
          by_contra hge
          have heqP : len = P.length := by omega
          have hcur_is_y : vs[len]'(by omega) = yF := by
            simp only [← hvs_end, heqP]
          have hmiss_cc : curCol ∈ D.G.miss D.cfg.Δ D.χ_view yF := by
            rw [hcc, heqP]; exact hmiss_end
          have h0 : ePlus = 0 := (heoc_spec.eq_zero_iff_miss huniv hcc_Icc).mpr (hcur_is_y ▸ hmiss_cc)
          omega
        have hst := hwalk.step len hlen_lt_P
        have hcol' : D.χ_view (P[len]'hlen_lt_P) = some curCol := by rw [hcc]; exact halt len hlen_lt_P
        have hspecP : EdgeOfColorSpec D.G D.χ_view (vs[len]'(by omega)) curCol
            ((P[len]'hlen_lt_P).1 + 1) := by
          refine ⟨fun h => by omega, fun e he => ?_⟩
          have he_eq : e = (P[len]'hlen_lt_P).1 := by omega
          refine ⟨he_eq ▸ (P[len]'hlen_lt_P).2, ?_, ?_⟩
          · have hfin : (⟨e, he_eq ▸ (P[len]'hlen_lt_P).2⟩ : Fin D.cfg.m) = P[len]'hlen_lt_P :=
              Fin.ext he_eq
            rw [hfin, hst.2]; exact Sym2.mem_mk_left _ _
          · have hfin : (⟨e, he_eq ▸ (P[len]'hlen_lt_P).2⟩ : Fin D.cfg.m) = P[len]'hlen_lt_P :=
              Fin.ext he_eq
            rwa [hfin]
        have hePlus_eq : ePlus = (P[len]'hlen_lt_P).1 + 1 :=
          heoc_spec.unique huniv hpart hspecP
        sep_step
        · -- `len == remCap`: truncated!
          have hnot_le : ¬ P.length ≤ D.remCap := by omega
          have hlen_eq_L : len = L := by omega
          have hcr2 : (1 : ℤ) ≤ ↑(L - len) + 1 := by omega
          have hFE : (0 : ℤ) ≤ ↑FEOC := Nat.cast_nonneg _
          have hFN : (0 : ℤ) ≤ ↑FEnds := Nat.cast_nonneg _
          sep_run
          · simp only [hcond_1, ↓reduceIte]; push_cast; nlinarith only [hcr2, hFE, hFN]
          · exact fun _ => ⟨hlen_eq_L, (ite_eq_right hnot_le).symm, fun h1 => by omega⟩
          · simp [hcond_1]
        · -- `len < remCap`: record `P[len]`, advance to `vs[len + 1]`, swap colors!
          have hlen_lt_L : len < L := by omega
          have hlen_lt_buf : len < (edgeNatList (P.take len) ++ List.replicate (D.bufCap - len) 0).length := by
            simp [List.length_take]; omega
          have he_lt_m : (P[len]'hlen_lt_P).1 < D.cfg.m := (P[len]'hlen_lt_P).2
          have hlen1_w : len + 1 < 2 ^ w := by wr_omega
          have hbuf_set :
              (edgeNatList (P.take len) ++ List.replicate (D.bufCap - len) 0).set len (P[len]'hlen_lt_P).1 =
              edgeNatList (P.take (len + 1)) ++ List.replicate (D.bufCap - (len + 1)) 0 := by
            rw [List.take_succ_eq_append_getElem hlen_lt_P]
            unfold edgeNatList
            rw [List.map_append, List.map_singleton, List.append_assoc]
            have hlen_take : (List.map Fin.val (P.take len)).length = len := by
              rw [List.length_map, List.length_take]; omega
            simp only [List.set_append, hlen_take, lt_irrefl, ↓reduceIte, Nat.sub_self]
            have hrep : D.bufCap - len = (D.bufCap - (len + 1)) + 1 := by omega
            rw [hrep, List.replicate_succ, List.set_cons_zero, List.cons_append, List.nil_append]
          sep_apply htmp2
          sep_step; sep_step; sep_step
          sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, 0, 0⟩ :
            Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
              (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ × ℕ) with hu_lt hv_lt hends_raw
          sep_step; sep_step; sep_step; sep_step
          have hends_eq : D.G.ends (P[len]'hlen_lt_P) = s(⟨u, hu_lt⟩, ⟨w0, hv_lt⟩) := by
            have h1 := hends_raw (by omega) hu_lt hv_lt
            have hfin : (⟨ePlus - 1, by omega⟩ : Fin D.cfg.m) = P[len]'hlen_lt_P :=
              Fin.ext (by dsimp only; omega)
            rwa [hfin] at h1
          have hpair_eq : s(⟨u, hu_lt⟩, ⟨w0, hv_lt⟩) =
              s(vs[len]'(by omega), vs[len + 1]'(by omega)) :=
            hends_eq.symm.trans hst.2
          have hstep_ne : vs[len]'(by omega) ≠ vs[len + 1]'(by omega) :=
            D.G.ne_of_ends_eq hst.1 hst.2
          have hsub_eq : ePlus - 1 = (P[len]'hlen_lt_P).1 := by omega
          sep_step
          · -- `eu == cur`: next vertex is `ev = vs[len + 1]`
            have hnext_val : w0 = (vs[len + 1]'(by omega)).1 := by
              rw [Sym2.eq_iff] at hpair_eq
              rcases hpair_eq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact congrArg Fin.val h2
              · exfalso
                have hu_eq : (⟨u, hu_lt⟩ : Fin D.cfg.n) = vs[len]'(by omega) :=
                  Fin.ext (hcond_4.trans hcur_val)
                exact hstep_ne (hu_eq.symm.trans h1)
            sep_run
            · rw [← htmp2]
              sep_entail
            · refine fun _ => ⟨rfl, fun _ => hnext_val, ?_, ?_⟩
              · rw [hoc]; by_cases hmod : len % 2 = 0 <;> simp [hmod, show (len + 1) % 2 = 0 ↔ len % 2 ≠ 0 by omega]
              · rw [hcc]; by_cases hmod : len % 2 = 0 <;> simp [hmod, show (len + 1) % 2 = 0 ↔ len % 2 ≠ 0 by omega]
          · -- `eu ≠ cur`: next vertex is `eu = vs[len + 1]`
            have hnext_val : u = (vs[len + 1]'(by omega)).1 := by
              rw [Sym2.eq_iff] at hpair_eq
              rcases hpair_eq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exfalso
                exact hcond_4 ((congrArg Fin.val h1).trans hcur_val.symm)
              · exact congrArg Fin.val h1
            sep_run
            · rw [← htmp2]
              sep_entail
            · refine fun _ => ⟨rfl, fun _ => hnext_val, ?_, ?_⟩
              · rw [hoc]; by_cases hmod : len % 2 = 0 <;> simp [hmod, show (len + 1) % 2 = 0 ↔ len % 2 ≠ 0 by omega]
              · rw [hcc]; by_cases hmod : len % 2 = 0 <;> simp [hmod, show (len + 1) % 2 = 0 ↔ len % 2 ≠ 0 by omega]
    · -- Loop exit: `go ≠ 1`
      obtain ⟨hlen_L, htrunc_eq, hend_eq⟩ := hinv_2 hcond_1
      sep_run
      · intro hx'; exact ⟨hlen_L, htrunc_eq, hend_eq⟩
      · intro hx'; rfl
    · -- Loop entry credits
      simp only [↓reduceIte]
      have hL_eq : L = traverseLen D := htrav.symm
      have hsub0 : L - 0 + 1 = traverseLen D + 1 := by omega
      rw [hsub0]
      have hmul : ((traverseLen D : ℤ) + 1) * (↑FEOC + ↑FEnds + 120) + 10 * (↑(traverseLen D) + 1) =
          (↑(traverseLen D) + 1) * (↑FEOC + ↑FEnds + 130) := by ring
      have hnn : (0 : ℤ) ≤ ↑(traverseLen D) := Nat.cast_nonneg _
      push_cast
      linarith only [hmul, hnn]
    · -- Loop entry invariant
      refine fun _ => ⟨rfl, fun _ => ?_, by simp, by simp⟩
      simp [hvs0, x0F]

theorem bipViewTraversePath_meetsO {w : ℕ} {p : Program} {f fViewEOC fGetEnds : ℕ}
    (hp : p.procs[f]? = some (bipViewTraversePath fViewEOC fGetEnds))
    (hEOC : MeetsO w p fViewEOC bipViewEdgeOfColorSpec fun _ _ => 1)
    (hEnds : MeetsO w p fGetEnds bipBaseGetEndsPairSpec fun _ _ => 1) :
    MeetsO w p f bipViewTraversePathSpec fun D _ => traverseLen D + 1 := by
  obtain ⟨K1, hK1⟩ := hEOC
  obtain ⟨K2, hK2⟩ := hEnds
  exact MeetsO.of_meets (bipViewTraversePath_meets (FEOC := K1 * 1) (FEnds := K2 * 1) hp hK1 hK2)
    ⟨K1 + K2 + 220, fun D => by dsimp only; wr_nlinarith⟩

/-! ### Two-pass alternating-path flip on `bipView` (`bipViewFlipBuf`) -/

/-- Flip a pre-traversed maximal `{c1, c2}`-alternating path stored in `pathBuf[0..len-1]` on
`(bh, vh)` in two passes (Pass 1 uncolors all `len` edges; Pass 2 recolors them alternately with
`c1, c2, c1, …`), keeping `IsPartialColoring` at every call to `bipViewSetColor`. -/
wram_def bipViewFlipBuf (fViewSet : ℕ) (bh, vh, pathBuf, len, c1, c2, tmp2) {
  for i in 0 .. len {
    e := mem[pathBuf + i]
    r := fViewSet(bh, vh, e, 0, tmp2)
  }
  for i in 0 .. len {
    e := mem[pathBuf + i]
    if i % 2 == 0 {
      r := fViewSet(bh, vh, e, c1, tmp2)
    } else {
      r := fViewSet(bh, vh, e, c2, tmp2)
    }
  }
  return 0
}

/-- Bundled input for `bipViewFlipBuf`. -/
structure BipViewFlipData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  x0 : ℕ
  c1 : ℕ
  c2 : ℕ
  bufTail : List ℕ

/-- Length of the path `G.maxAltPath` flipped by `bipViewFlipBuf`. -/
noncomputable def flipPathLen (D : BipViewFlipData) : ℕ :=
  if hx : D.x0 < D.cfg.n then
    (D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩).length
  else 0

/-- Specification of `bipViewFlipBuf`: given `P = G.maxAltPath cfg.Δ χ_view c1 c2 x0` in the
prefix of `pathBuf` and `numSets + 4 * P.length ≤ vcfg.cap`, flips `P` on `bipView` in
`O(P.length + 1)` amortized steps, producing `flipPath χ_view c1 c2 P` with
`numSets' ≤ numSets + 4 * P.length`. -/
def bipViewFlipBufSpec : Spec BipViewFlipData where
  pre := fun D args =>
    ⨆ (bh : ℕ) (vh : ℕ) (pathBuf : ℕ) (tmp2 : ℕ),
      ⌜args = [bh, vh, pathBuf, flipPathLen D, D.c1, D.c2, tmp2] ∧
        D.numSets + 4 * flipPathLen D ≤ D.vcfg.cap ∧
        D.c1 ∈ Finset.Icc 1 D.cfg.Δ ∧ D.c2 ∈ Finset.Icc 1 D.cfg.Δ ∧
        ∃ hx : D.x0 < D.cfg.n, D.c1 ∈ D.G.miss D.cfg.Δ D.χ_view ⟨D.x0, hx⟩⌝ *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
      (⨆ buf : List ℕ,
        ⌜∀ hx : D.x0 < D.cfg.n,
          buf = edgeNatList (D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩) ++ D.bufTail⌝ *
        Assn.list pathBuf buf) *
      Assn.free tmp2 2
  post := fun D args v =>
    ⨆ (bh : ℕ) (vh : ℕ) (pathBuf : ℕ) (tmp2 : ℕ) (χ_view' : Fin D.cfg.m → Option ℕ) (numSets' : ℕ),
      ⌜args = [bh, vh, pathBuf, flipPathLen D, D.c1, D.c2, tmp2] ∧ v = 0 ∧
        numSets' ≤ D.numSets + 4 * flipPathLen D ∧
        ∀ hx : D.x0 < D.cfg.n,
          χ_view' = flipPath D.χ_view D.c1 D.c2 (D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩)⌝ *
      bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_view' D.missL0 numSets' *
      (⨆ buf : List ℕ,
        ⌜∀ hx : D.x0 < D.cfg.n,
          buf = edgeNatList (D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 ⟨D.x0, hx⟩) ++ D.bufTail⌝ *
        Assn.list pathBuf buf) *
      Assn.free tmp2 2

private theorem bipView_le_of_eq {vh : ℕ} {cfg : BipBaseCfg} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base χ1 χ2 : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {ns : ℕ} (h : χ1 = χ2) :
    bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ1 missL0 ns ≤
      bipView vh (vcfg.withDims cfg.n cfg.m cfg.Δ) G χ_base χ2 missL0 ns := by
  cases h; exact le_rfl

theorem bipViewFlipBuf_meets {w : ℕ} {p : Program} {f fViewSet : ℕ} {FSet : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (bipViewFlipBuf fViewSet))
    (hSet : Meets w p fViewSet (bipViewSetColorSpec.withCost fun _ _ => FSet)) :
    Meets w p f (bipViewFlipBufSpec.withCost fun D _ =>
      (2 * FSet + 125) * flipPathLen D + 45) := by
  sep_enter D with hcap hc1 hc2 hxmiss hbuf
  obtain ⟨hx0, hmiss⟩ := hxmiss
  sep_apply bipView_extract_isPartial vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets
  have hpart : D.G.IsPartialColoring D.cfg.Δ D.χ_view := by assumption
  sep_words
  set x0F : Fin D.cfg.n := ⟨D.x0, hx0⟩
  set P := D.G.maxAltPath D.cfg.Δ D.χ_view D.c1 D.c2 x0F
  have hlen_eq : flipPathLen D = P.length := by unfold flipPathLen; rw [dite_eq_left hx0]
  have hbuf_eq : buf = edgeNatList P ++ D.bufTail := hbuf hx0
  have hP := D.G.maxAltPath_spec hpart hc1 hc2 (Or.inl hmiss)
  have halt := maxAltPath_altColors_start_right hpart hc1 hc2 hmiss
  have hsub : ∀ e ∈ P, e ∈ D.G.edges := fun e he => hP.1.1.edges_mem he
  have hpart_flip : D.G.IsPartialColoring D.cfg.Δ (flipPath D.χ_view D.c1 D.c2 P) :=
    hP.flipPath_isPartialColoring hpart hc1 hc2
  have hc1_le : D.c1 ≤ D.cfg.Δ := (Finset.mem_Icc.mp hc1).2
  have hc2_le : D.c2 ≤ D.cfg.Δ := (Finset.mem_Icc.mp hc2).2
  have hbuf_get : ∀ i (hi : i < P.length),
      buf[i]'(by rw [hbuf_eq, List.length_append, length_edgeNatList]; omega) = (P[i]'hi).1 := by
    intro i hi
    have hi_e : i < (edgeNatList P).length := by simp [hi]
    have h1 : buf[i]'(by rw [hbuf_eq, List.length_append, length_edgeNatList]; omega) =
        (edgeNatList P ++ D.bufTail)[i]'(by rw [List.length_append]; omega) := by
      congr 1
    rw [h1, List.getElem_append_left hi_e]
    simp [edgeNatList]
  -- Pass 1: uncolor all `P.length` edges of `P`
  sep_apply bipView_le_of_eq (uncolorPathPrefix_zero D.χ_view P).symm
  sep_for (fun i (s : ℕ × ℕ × ℕ) =>
    ⟨[bh, vh, pathBuf, flipPathLen D, D.c1, D.c2, tmp2, i, s.2.1, s.2.2],
     i ≤ P.length ∧ s.1 ≤ D.numSets + 2 * i,
     (P.length - i) * (FSet + 45) + P.length * (FSet + 65) + 25,
     [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
        (uncolorPathPrefix D.χ_view P i) D.missL0 s.1,
      Assn.list pathBuf buf, Assn.free tmp2 2]⟩)
    with ⟨ns1, e1, r1⟩
  · have hi_P : i < P.length := by omega
    have hi_buf : i < buf.length := by rw [hbuf_eq, List.length_append, length_edgeNatList]; omega
    have hns_cap : ns1 + 2 ≤ D.vcfg.cap := by omega
    have hpre1 : ∃ he : (P[i]'hi_P).1 < D.cfg.m,
        0 < 0 → ∀ w ∈ D.G.ends ⟨(P[i]'hi_P).1, he⟩,
          0 ∈ D.G.miss D.cfg.Δ (Function.update (uncolorPathPrefix D.χ_view P i) ⟨(P[i]'hi_P).1, he⟩ none) w :=
      ⟨(P[i]'hi_P).2, fun h0 => by omega⟩
    sep_step
    rw [hbuf_get i hi_P]
    sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, uncolorPathPrefix D.χ_view P i, D.missL0, ns1⟩ :
      Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
        (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ)
    have h1 := ‹∀ he : (P[i]'hi_P).1 < D.cfg.m, _› (P[i]'hi_P).2
    simp only [↓reduceIte] at h1
    exact h1.trans (uncolorPathPrefix_succ D.χ_view hi_P)
  · -- Pass 2: recolor all `P.length` edges of `P` with swapped colors
    have hbridge : uncolorPathPrefix D.χ_view P (flipPathLen D) =
        recolorPathPrefix D.χ_view D.c1 D.c2 P 0 := by
      rw [hlen_eq, recolorPathPrefix_zero]
    sep_apply bipView_le_of_eq hbridge
    sep_for (fun i (s : ℕ × ℕ × ℕ) =>
      ⟨[bh, vh, pathBuf, flipPathLen D, D.c1, D.c2, tmp2, i, s.2.1, s.2.2],
       i ≤ P.length ∧ s.1 ≤ ns1 + 2 * i,
       (P.length - i) * (FSet + 50) + 12,
       [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
        bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
          (recolorPathPrefix D.χ_view D.c1 D.c2 P i) D.missL0 s.1,
        Assn.list pathBuf buf, Assn.free tmp2 2]⟩)
      with ⟨ns2, e2, r2⟩
    · have hi_P : i < P.length := by omega
      have hi_buf : i < buf.length := by rw [hbuf_eq, List.length_append, length_edgeNatList]; omega
      have hns_cap : ns2 + 2 ≤ D.vcfg.cap := by omega
      have hmiss_ep := recolorPathPrefix_miss_endpoints hpart_flip hc1 hc2 hsub halt hi_P
      sep_step
      rw [hbuf_get i hi_P]
      sep_step
      · -- `i % 2 = 0`: color with `c1`
        have hc1_pos : D.c1 ≠ 0 := by have := (Finset.mem_Icc.mp hc1).1; omega
        have hpre2 : ∃ he : (P[i]'hi_P).1 < D.cfg.m,
            0 < D.c1 → ∀ w ∈ D.G.ends ⟨(P[i]'hi_P).1, he⟩,
              D.c1 ∈ D.G.miss D.cfg.Δ (Function.update (recolorPathPrefix D.χ_view D.c1 D.c2 P i) ⟨(P[i]'hi_P).1, he⟩ none) w := by
          refine ⟨(P[i]'hi_P).2, fun _ w hwend => ?_⟩
          have hm := hmiss_ep w hwend
          simpa [hcond] using hm
        sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, recolorPathPrefix D.χ_view D.c1 D.c2 P i, D.missL0, ns2⟩ :
          Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
            (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ)
        have h1 := ‹∀ he : (P[i]'hi_P).1 < D.cfg.m, _› (P[i]'hi_P).2
        simp only [hc1_pos, ↓reduceIte] at h1
        have hrc := recolorPathPrefix_succ halt hi_P
        simp only [hcond, ↓reduceIte] at hrc
        exact h1.trans hrc
      · -- `i % 2 ≠ 0`: color with `c2`
        have hc2_pos : D.c2 ≠ 0 := by have := (Finset.mem_Icc.mp hc2).1; omega
        have hpre2 : ∃ he : (P[i]'hi_P).1 < D.cfg.m,
            0 < D.c2 → ∀ w ∈ D.G.ends ⟨(P[i]'hi_P).1, he⟩,
              D.c2 ∈ D.G.miss D.cfg.Δ (Function.update (recolorPathPrefix D.χ_view D.c1 D.c2 P i) ⟨(P[i]'hi_P).1, he⟩ none) w := by
          refine ⟨(P[i]'hi_P).2, fun _ w hwend => ?_⟩
          have hm := hmiss_ep w hwend
          simpa [hcond] using hm
        sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, recolorPathPrefix D.χ_view D.c1 D.c2 P i, D.missL0, ns2⟩ :
          Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
            (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ)
        have h1 := ‹∀ he : (P[i]'hi_P).1 < D.cfg.m, _› (P[i]'hi_P).2
        simp only [hc2_pos, ↓reduceIte] at h1
        have hrc := recolorPathPrefix_succ halt hi_P
        simp only [hcond, ↓reduceIte] at hrc
        exact h1.trans hrc
    · -- After Pass 2: `recolorPathPrefix ... P.length = flipPath ...`
      have hfull : recolorPathPrefix D.χ_view D.c1 D.c2 P (flipPathLen D) =
          flipPath D.χ_view D.c1 D.c2 P := by
        rw [hlen_eq, recolorPathPrefix_full]
      sep_apply bipView_le_of_eq hfull
      sep_run
      · rw [hlen_eq]; simp
      · intro _; rfl
    · rw [hlen_eq]; simp only [Nat.sub_zero]
      have hmul : (P.length : ℤ) * (↑FSet + 65) = ↑P.length * (↑FSet + 50) + 15 * ↑P.length := by ring
      have hnn : (0 : ℤ) ≤ ↑P.length := Nat.cast_nonneg _
      push_cast
      linarith only [hmul, hnn]
  · rw [hlen_eq]
    simp only [Nat.sub_zero]
    have hmul : (2 * (FSet : ℤ) + 125) * ↑P.length =
        ↑P.length * (↑FSet + 45) + ↑P.length * (↑FSet + 65) + 15 * ↑P.length := by ring
    have hnn : (0 : ℤ) ≤ ↑P.length := Nat.cast_nonneg _
    push_cast
    linarith only [hmul, hnn]

theorem bipViewFlipBuf_meetsO {w : ℕ} {p : Program} {f fViewSet : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (bipViewFlipBuf fViewSet))
    (hSet : MeetsO w p fViewSet bipViewSetColorSpec fun _ _ => 1) :
    MeetsO w p f bipViewFlipBufSpec fun D _ => flipPathLen D + 1 := by
  obtain ⟨K, hK⟩ := hSet
  exact MeetsO.of_meets (bipViewFlipBuf_meets (FSet := K * 1) hw hp hK)
    ⟨2 * K + 170, fun D => by dsimp only; wr_nlinarith⟩

/-! ### Module bundle (`alg1PathMod`) -/

/-- Non-recursive module bundling `bipViewTraversePath` and `bipViewFlipBuf`. -/
def alg1PathMod : Module String :=
  ⟨[("bipViewTraversePath", fun idx =>
      bipViewTraversePath (idx "bipViewEdgeOfColor") (idx "bipBaseGetEnds")),
    ("bipViewFlipBuf", fun idx => bipViewFlipBuf (idx "bipViewSetColor"))]⟩

theorem alg1PathMod_noRand : alg1PathMod.NoRand := by
  unfold alg1PathMod; wram_no_rand

theorem alg1PathMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 2 < 2 ^ w)
    (hpP : alg1PathMod.Placed p idx)
    (hVEOC : MeetsO w p (idx "bipViewEdgeOfColor") bipViewEdgeOfColorSpec fun _ _ => 1)
    (hBEnds : MeetsO w p (idx "bipBaseGetEnds") bipBaseGetEndsPairSpec fun _ _ => 1)
    (hVSet : MeetsO w p (idx "bipViewSetColor") bipViewSetColorSpec fun _ _ => 1) :
    MeetsO w p (idx "bipViewTraversePath") bipViewTraversePathSpec (fun D _ => traverseLen D + 1) ∧
    MeetsO w p (idx "bipViewFlipBuf") bipViewFlipBufSpec (fun D _ => flipPathLen D + 1) := by
  have hTrav := bipViewTraversePath_meetsO
    (hpP.get (n := "bipViewTraversePath")
      (b := fun idx => bipViewTraversePath (idx "bipViewEdgeOfColor") (idx "bipBaseGetEnds"))
      (by simp [alg1PathMod])) hVEOC hBEnds
  have hFlip := bipViewFlipBuf_meetsO hw
    (hpP.get (n := "bipViewFlipBuf") (b := fun idx => bipViewFlipBuf (idx "bipViewSetColor"))
      (by simp [alg1PathMod])) hVSet
  exact ⟨hTrav, hFlip⟩

end Sec3

end Vizing
