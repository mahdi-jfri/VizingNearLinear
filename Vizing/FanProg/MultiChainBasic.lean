module

public import Vizing.FanProg.UBasic
public import Vizing.Multi.MultiUAvoid

/-!
# Pure helper lemmas for multigraph fan rotation and `multiVizing` (Appendix A.1)

Provides pure graph and chain-rotation lemmas supporting `RotateChain.lean`, `MultiVizingProg.lean`,
and `MultiVizingUProg.lean`:

* `MultiFanBufs`: relates a `MultiVizingFan ℕ ℕ` to its flat memory buffers `vsL, esL, psL, csL`.
* `rotateChainSuffix` and step lemmas (`rotateChainSuffix_length`, `rotateChainSuffix_zero_none`,
  `rotateChainSuffix_zero_some`, `rotateChainSuffix_step_update`, `rotateChainSuffix_step_miss`):
  proves that reverse-order parent-chain updates maintain `IsPartialColoring` at every step for
  both pure `rotateChain` (`c = none`) and `Function.update (rotateChain χ es) e_last (some col)`.
* `multiVizing_trivial_validChain`, `multiVizing_case1_validChain`, `multiVizing_case2_validChain`:
  exposes the valid rotation chain and final-color missingness in all three branches of
  `EdgeGraph.multiVizing`.
* `multiVizingDamagedQuery_eq_parity`, `multiVizingPathEnd_lt_n`: parity characterization of
  `EdgeGraph.multiVizingDamagedQuery` for Lemma A.6 part 2.
-/

@[expose] public section

namespace Vizing.FanProg

open Vizing.DS9

/-! ### Flat buffer layout for a `MultiVizingFan ℕ ℕ` -/

/-- Memory-buffer representation of a multigraph Vizing fan `F` with `mu` colors per leaf:
`vsL[i] = v_i`, `esL[i] = e_i`, `psL[i] = p_i`, and `csL[i * mu .. i * mu + mu - 1]` stores the
`mu` colors of `F.leaves[i].colors`. -/
structure MultiFanBufs (F : MultiVizingFan ℕ ℕ) (mu : ℕ)
    (vsL esL psL csL : List ℕ) : Prop where
  vs_len : F.leaves.length ≤ vsL.length
  es_len : F.leaves.length ≤ esL.length
  ps_len : F.leaves.length ≤ psL.length
  cs_len : F.leaves.length * mu ≤ csL.length
  vs_eq : ∀ (i : ℕ) (hi : i < F.leaves.length), vsL.getD i 0 = F.leaves[i].vertex
  es_eq : ∀ (i : ℕ) (hi : i < F.leaves.length), esL.getD i 0 = F.leaves[i].edge
  ps_eq : ∀ (i : ℕ) (hi : i < F.leaves.length), psL.getD i 0 = F.leaves[i].parent
  cs_eq : ∀ (i : ℕ) (hi : i < F.leaves.length),
    ((csL.drop (i * mu)).take mu).toFinset = F.leaves[i].colors

theorem MultiFanBufs.cs_getD_mem {F : MultiVizingFan ℕ ℕ} {mu : ℕ} {vsL esL psL csL : List ℕ}
    (hb : MultiFanBufs F mu vsL esL psL csL) {i t : ℕ}
    (hi : i < F.leaves.length) (ht : t < mu) :
    csL.getD (i * mu + t) 0 ∈ F.leaves[i].colors := by
  have hlt : i * mu + t < csL.length := by
    have h1 : (i + 1) * mu ≤ F.leaves.length * mu := Nat.mul_le_mul_right mu (by omega)
    have h2 : (i + 1) * mu = i * mu + mu := by rw [Nat.add_mul, Nat.one_mul]
    have := hb.cs_len; omega
  rw [← hb.cs_eq i hi, List.mem_toFinset]
  have hlen : ((csL.drop (i * mu)).take mu).length = mu := by
    simp only [List.length_take, List.length_drop]
    have h1 : (i + 1) * mu ≤ F.leaves.length * mu := Nat.mul_le_mul_right mu (by omega)
    have h2 : (i + 1) * mu = i * mu + mu := by rw [Nat.add_mul, Nat.one_mul]
    have := hb.cs_len; omega
  have hget : ((csL.drop (i * mu)).take mu)[t]'(by omega) = csL.getD (i * mu + t) 0 := by
    rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem csL 0 hlt]
  rw [← hget]
  exact List.getElem_mem (by omega)

theorem MultiFanBufs.mem_colors_exists_getD {F : MultiVizingFan ℕ ℕ} {mu : ℕ}
    {vsL esL psL csL : List ℕ} (hb : MultiFanBufs F mu vsL esL psL csL)
    {i c : ℕ} (hi : i < F.leaves.length) (hc : c ∈ F.leaves[i].colors) :
    ∃ t < mu, csL.getD (i * mu + t) 0 = c := by
  rw [← hb.cs_eq i hi, List.mem_toFinset] at hc
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hc
  have ht_mu : t < mu := by
    have := List.length_take (i := mu) (l := csL.drop (i * mu))
    omega
  have hlt : i * mu + t < csL.length := by
    have h1 : (i + 1) * mu ≤ F.leaves.length * mu := Nat.mul_le_mul_right mu (by omega)
    have h2 : (i + 1) * mu = i * mu + mu := by rw [Nat.add_mul, Nat.one_mul]
    have := hb.cs_len; omega
  refine ⟨t, ht_mu, ?_⟩
  rw [List.getD_eq_getElem csL 0 hlt]
  simpa [List.getElem_take, List.getElem_drop] using hget

/-! ### Reverse-order rotation suffix along a valid rotation chain -/

/-- Partial coloring obtained after applying the reverse-order chain updates at indices
`pos, pos + 1, …, es.length - 1` along `es`, setting `es[t] ← χ es[t + 1]` for `pos ≤ t < |es| - 1`
and `es[|es| - 1] ← c` (when `pos < |es|`). -/
def rotateChainSuffix (χ : ℕ → Option ℕ) (es : List ℕ) (c : Option ℕ) (pos : ℕ) (e : ℕ) :
    Option ℕ :=
  match es.idxOf? e with
  | some t =>
    if t < pos then χ e
    else if ht : t + 1 < es.length then χ (es[t + 1]'ht)
    else c
  | none => χ e

theorem rotateChainSuffix_length (χ : ℕ → Option ℕ) (es : List ℕ) (c : Option ℕ) :
    rotateChainSuffix χ es c es.length = χ := by
  funext e
  unfold rotateChainSuffix
  cases hidx : es.idxOf? e with
  | none => rfl
  | some t =>
    have ht : t < es.length := (List.idxOf?_eq_some_iff.mp hidx).1
    simp [ht]

theorem rotateChainSuffix_zero_none (χ : ℕ → Option ℕ) (es : List ℕ) :
    rotateChainSuffix χ es none 0 = EdgeGraph.rotateChain χ es := by
  funext e
  unfold rotateChainSuffix EdgeGraph.rotateChain
  cases hidx : es.idxOf? e with
  | none => rfl
  | some t => simp

theorem rotateChainSuffix_zero_some (χ : ℕ → Option ℕ) {es : List ℕ}
    (hnd : es.Nodup) (hne : es ≠ []) (col : ℕ) :
    rotateChainSuffix χ es (some col) 0 =
      Function.update (EdgeGraph.rotateChain χ es) (es.getLast hne) (some col) := by
  have hpos : 0 < es.length := List.length_pos_iff.mpr hne
  funext e
  unfold rotateChainSuffix EdgeGraph.rotateChain
  cases hidx : es.idxOf? e with
  | none =>
    have hnot : e ∉ es := List.idxOf?_eq_none_iff.mp hidx
    have hne_last : e ≠ es.getLast hne := fun h => hnot (h ▸ List.getLast_mem hne)
    rw [Function.update_of_ne hne_last, hidx]
  | some t =>
    have ht_lt : t < es.length := (List.idxOf?_eq_some_iff.mp hidx).1
    have he_eq : e = es[t]'ht_lt := (List.idxOf?_eq_some_iff.mp hidx).2.1.symm
    by_cases hlt : t + 1 < es.length
    · have hne_last : e ≠ es.getLast hne := by
        rw [he_eq, List.getLast_eq_getElem hne]
        intro h
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin := hinj (a₁ := ⟨t, ht_lt⟩) (a₂ := ⟨es.length - 1, by omega⟩) h
        have : t = es.length - 1 := by simpa using congrArg Fin.val hfin
        omega
      rw [Function.update_of_ne hne_last, hidx]
      simp [hlt]
    · have ht_eq : t = es.length - 1 := by omega
      have he_last : e = es.getLast hne := by
        rw [he_eq, List.getLast_eq_getElem hne]; congr 1
      rw [he_last, Function.update_self]
      simp [hlt]

private theorem idxOf?_getElem_of_nodup_m {l : List ℕ} (hnd : l.Nodup) {t : ℕ} (ht : t < l.length) :
    l.idxOf? l[t] = some t := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨ht, rfl, fun j hj heq => ?_⟩
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, ht⟩) heq
  have : j = t := by simpa using congrArg Fin.val hfin
  omega

theorem rotateChainSuffix_getElem_lt (χ : ℕ → Option ℕ) {es : List ℕ} (hnd : es.Nodup)
    (c : Option ℕ) {pos t : ℕ} (ht : t < es.length) (h : t < pos) :
    rotateChainSuffix χ es c pos es[t] = χ es[t] := by
  simp [rotateChainSuffix, idxOf?_getElem_of_nodup_m hnd ht, h]

theorem rotateChainSuffix_step_update (χ : ℕ → Option ℕ) {es : List ℕ} (hnd : es.Nodup)
    (c : Option ℕ) {t : ℕ} (ht : t < es.length) :
    Function.update (rotateChainSuffix χ es c (t + 1)) es[t]
        (if h : t + 1 < es.length then χ (es[t + 1]'h) else c) =
      rotateChainSuffix χ es c t := by
  funext e
  by_cases he : e = es[t]
  · subst he
    rw [Function.update_self]
    simp [rotateChainSuffix, idxOf?_getElem_of_nodup_m hnd ht]
  · rw [Function.update_of_ne he]
    unfold rotateChainSuffix
    cases hidx : es.idxOf? e with
    | none => rfl
    | some s =>
      have hs_lt : s < es.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hes_eq : e = es[s]'hs_lt := (List.idxOf?_eq_some_iff.mp hidx).2.1.symm
      have hne_st : s ≠ t := fun h => he (by rw [hes_eq]; congr 1)
      have hiff : s < t + 1 ↔ s < t := by omega
      simp only [hiff]

/-- Key missingness lemma for reverse-order rotation along any valid rotation chain:
before updating `es[t]` in `rotateChainSuffix χ es c (t + 1)` to color `col` (either `c = some col`
when `t = es.length - 1`, or `χ es[t + 1] = some col` when `t + 1 < es.length`), `col` is missing
at both endpoints of `es[t]`. -/
theorem rotateChainSuffix_step_miss {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {u : ℕ} {ws es : List ℕ}
    (hc : G.IsValidRotationChain κ χ u ws es)
    {c : Option ℕ}
    (hc_ok : ∀ col, c = some col →
      col ∈ G.miss κ χ u ∧
      col ∈ G.miss κ χ (ws[ws.length - 1]'(by
        have := List.length_pos_iff.mpr hc.nonempty; have := hc.length_eq; omega)))
    {t col : ℕ} (ht : t < es.length)
    (hnext : (if h : t + 1 < es.length then χ (es[t + 1]'h) else c) = some col) :
    ∀ x ∈ G.ends es[t], col ∈ G.miss κ (rotateChainSuffix χ es c (t + 1)) x := by
  have hnd := hc.es_nodup
  have hlen := hc.length_eq
  have hpos : 0 < es.length := List.length_pos_iff.mpr hc.nonempty
  by_cases hlt : t + 1 < es.length
  · -- Interior step: `col` is the color of `es[t + 1]` under `χ`.
    simp only [hlt, ↓reduceDIte] at hnext
    obtain ⟨c0, hc0, hc0_miss⟩ := hc.step_miss t hlt
    rw [hnext] at hc0
    have hceq : col = c0 := Option.some.inj hc0
    subst hceq
    have hcol_bounds := (EdgeGraph.mem_miss.mp hc0_miss).1
    have hmt := hc.edges_mem t ht
    have hmt1 := hc.edges_mem (t + 1) hlt
    have hu_t1 : u ∈ G.ends es[t + 1] := by rw [hmt1.2]; exact Sym2.mem_mk_left _ _
    intro x hx
    rw [hmt.2, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · -- At center `u`: only `es[t + 1]` had color `col` under `χ`, and `es[t + 1]` was already shifted.
      refine EdgeGraph.mem_miss.mpr ⟨hcol_bounds, fun e' he' hu' hce' => ?_⟩
      unfold rotateChainSuffix at hce'
      cases hidx : es.idxOf? e' with
      | none =>
        simp only [hidx] at hce'
        have heq := hχ.eq_of_mem_ends_color he' hmt1.1 hu' hu_t1 hce' hnext
        have hnot : e' ∉ es := List.idxOf?_eq_none_iff.mp hidx
        exact hnot (heq ▸ List.getElem_mem hlt)
      | some s =>
        have hs_lt : s < es.length := (List.idxOf?_eq_some_iff.mp hidx).1
        have he'_eq : e' = es[s]'hs_lt := (List.idxOf?_eq_some_iff.mp hidx).2.1.symm
        simp only [hidx] at hce'
        split_ifs at hce' with hs1 hs2
        · have heq := hχ.eq_of_mem_ends_color he' hmt1.1 hu' hu_t1 hce' hnext
          rw [he'_eq] at heq
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have hfin := hinj (a₁ := ⟨s, hs_lt⟩) (a₂ := ⟨t + 1, hlt⟩) heq
          have : s = t + 1 := by simpa using congrArg Fin.val hfin
          omega
        · have hms1 := hc.edges_mem (s + 1) hs2
          have hu_s1 : x ∈ G.ends es[s + 1] := by rw [hms1.2]; exact Sym2.mem_mk_left _ _
          have heq := hχ.eq_of_mem_ends_color hms1.1 hmt1.1 hu_s1 hu_t1 hce' hnext
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have hfin := hinj (a₁ := ⟨s + 1, hs2⟩) (a₂ := ⟨t + 1, hlt⟩) heq
          have : s + 1 = t + 1 := by simpa using congrArg Fin.val hfin
          omega
        · exact (EdgeGraph.mem_miss.mp (hc_ok col hce').1).2 _ hmt1.1 hu_t1 hnext
    · -- At leaf `ws[t]`: no edge `es[s]` with `s ≥ t + 1` is incident to `ws[t]`.
      refine EdgeGraph.mem_miss.mpr ⟨hcol_bounds, fun e' he' hw' hce' => ?_⟩
      unfold rotateChainSuffix at hce'
      cases hidx : es.idxOf? e' with
      | none =>
        simp only [hidx] at hce'
        exact (EdgeGraph.mem_miss.mp hc0_miss).2 e' he' hw' hce'
      | some s =>
        have hs_lt : s < es.length := (List.idxOf?_eq_some_iff.mp hidx).1
        have he'_eq : e' = es[s]'hs_lt := (List.idxOf?_eq_some_iff.mp hidx).2.1.symm
        simp only [hidx] at hce'
        by_cases hs1 : s < t + 1
        · simp only [hs1, ↓reduceIte] at hce'
          exact (EdgeGraph.mem_miss.mp hc0_miss).2 e' he' hw' hce'
        · have hms := hc.edges_mem s hs_lt
          rw [he'_eq, hms.2, Sym2.mem_iff] at hw'
          rcases hw' with hwu | hww
          · exact hc.center_not_mem (hwu ▸ List.getElem_mem (by omega))
          · have hinj := List.nodup_iff_injective_getElem.mp hc.ws_nodup
            have hfin := hinj (a₁ := ⟨t, by omega⟩) (a₂ := ⟨s, by omega⟩) hww
            have : t = s := by simpa using congrArg Fin.val hfin
            omega
  · -- Last step (`t = es.length - 1`): `rotateChainSuffix ... (t + 1) = χ`.
    have ht_eq : t + 1 = es.length := by omega
    rw [ht_eq, rotateChainSuffix_length]
    simp only [hlt, ↓reduceDIte] at hnext
    obtain ⟨hcu, hcw⟩ := hc_ok col hnext
    have hmt := hc.edges_mem t ht
    intro x hx
    rw [hmt.2, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hcu
    · have hidx_eq : t = ws.length - 1 := by omega
      simpa [hidx_eq] using hcw

/-! ### Valid rotation chains for all three branches of `EdgeGraph.multiVizing` -/

theorem multiVizing_trivial_validChain {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F) (htriv : F.IsTrivial G κ χ) :
    let c := G.multiVizingColor κ χ F
    let k1 := F.leaves.length - 1
    let hk1 : k1 < F.leaves.length := by have := List.length_pos_iff.mpr hF.nonempty; omega
    G.IsValidRotationChain κ χ F.center (F.parentChainVertices k1) (F.parentChainEdges k1) ∧
    c ∈ G.miss κ χ F.center ∧
    c ∈ G.miss κ χ ((F.parentChainVertices k1)[(F.parentChainVertices k1).length - 1]'(by
      have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
        fun r hr hpos => hF.parent_lt hr hpos
      rw [F.parentChainVertices_length hp hk1]
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil k1); omega)) ∧
    (G.multiVizing κ χ F).1 =
      Function.update (EdgeGraph.rotateMultiFan χ F k1) (F.leaves[k1]'hk1).edge (some c) := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hvc := hF.parentChain_isValidRotationChain hk1
  obtain ⟨hc_last, hc_u⟩ := EdgeGraph.multiVizingColor_trivial_spec htriv
  have hvlen := F.parentChainVertices_length hp hk1
  have hch_pos : 0 < (F.parentChain (F.leaves.length - 1)).length :=
    List.length_pos_iff.mpr (F.parentChain_ne_nil (F.leaves.length - 1))
  have hch_last : (F.parentChain (F.leaves.length - 1))[(F.parentChain (F.leaves.length - 1)).length - 1]'(by omega) =
      F.leaves.length - 1 := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil _)]
    exact F.parentChain_getLast _
  have hwlast : (F.parentChainVertices (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
      rw [hvlen]; omega) =
      (F.leaves[F.leaves.length - 1]'hk1).vertex := by
    rw [F.parentChainVertices_getElem hp hk1 (by rw [hvlen]; omega)]
    have hidx : (F.parentChain (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
        rw [hvlen]; omega) =
        F.leaves.length - 1 := by simpa [hvlen] using hch_last
    simp only [hidx]
  refine ⟨hvc, hc_u, ?_, ?_⟩
  · rw [hwlast]
    rw [F.lastColors_eq_getElem hF.nonempty] at hc_last
    exact hF.leaf_colors_miss _ (List.getElem_mem hk1) hc_last
  · simp only [EdgeGraph.multiVizing, htriv, ↓reduceIte, hk1, ↓reduceDIte]

/-- Shared dichotomy: if fan edge `F.leaves[r].edge` (`0 < r`) lies on `P = multiVizingPath`, then
its color is `c` and its parent is `j`; otherwise its color is neither `F.prime` nor `c`. -/
private theorem fan_edge_path_dichotomy' {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    let c := G.multiVizingColor κ χ F
    let j := G.multiVizingRepeatIndex κ χ F
    let P := G.multiVizingPath κ χ F
    (∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].edge ∈ P →
      χ F.leaves[r].edge = some c ∧ F.leaves[r].parent = j) ∧
    (∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].edge ∉ P →
      χ F.leaves[r].edge ≠ some F.prime ∧ χ F.leaves[r].edge ≠ some c) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.multiVizingRepeatIndex_spec hF hnt
  obtain ⟨hP_spec, hP_ne, _, _, _⟩ := EdgeGraph.multiVizingPath_spec hχ hF hnt
  have hP0_pos : 0 < (G.multiVizingPath κ χ F).length := List.length_pos_iff.mpr hP_ne
  obtain ⟨halt, _⟩ := hP_spec.first_altColors_of_miss hF.prime_miss hP_ne
  obtain ⟨vs, hw, hhead, _, _⟩ := hP_spec.1.1
  have hvl := hw.1
  have hv0 : vs[0]'(by omega) = F.center := by
    cases vs with | nil => simp at hvl | cons a t => simpa using hhead
  have he0 := hw.2 0 hP0_pos
  have hu0 : F.center ∈ G.ends ((G.multiVizingPath κ χ F)[0]'hP0_pos) := by
    rw [he0.2, hv0]; exact Sym2.mem_mk_left _ _
  have hc0 : χ ((G.multiVizingPath κ χ F)[0]'hP0_pos) = some (G.multiVizingColor κ χ F) := by
    simpa using halt 0 hP0_pos
  refine ⟨?_, ?_⟩
  · intro r hr hpos hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hmr := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr)
    have hur : F.center ∈ G.ends F.leaves[r].edge := by rw [hmr.2]; exact Sym2.mem_mk_left _ _
    have hne_α : χ F.leaves[r].edge ≠ some F.prime := (EdgeGraph.mem_miss.mp hF.prime_miss).2 _ hmr.1 hur
    have hcr : χ F.leaves[r].edge = some (G.multiVizingColor κ χ F) := by
      rcases hP_spec.1.2 with ha | hb
      · have hcP := ha i hi; rw [heq] at hcP; split_ifs at hcP
        · exact absurd hcP hne_α
        · exact hcP
      · have hcP := hb i hi; rw [heq] at hcP; split_ifs at hcP
        · exact hcP
        · exact absurd hcP hne_α
    exact ⟨hcr, hF.parent_unique hr hpos hj1 hcr hcj⟩
  · intro r hr _ hnot
    have hmr := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr)
    have hur : F.center ∈ G.ends F.leaves[r].edge := by rw [hmr.2]; exact Sym2.mem_mk_left _ _
    refine ⟨(EdgeGraph.mem_miss.mp hF.prime_miss).2 _ hmr.1 hur, fun hcr => ?_⟩
    have heq := hχ.eq_of_mem_ends_color hmr.1 he0.1 hur hu0 hcr hc0
    exact hnot (heq ▸ List.getElem_mem hP0_pos)

private theorem mem_miss_flipPath_ne' {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {α c : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hc : c ∈ Finset.Icc 1 κ)
    {u y : ℕ} {P : List ℕ} (hP : G.IsMaxAltPathFrom κ χ α c u y P) {w d : ℕ}
    (hd : d ∈ G.miss κ χ w) (hdα : d ≠ α) (hdc : d ≠ c) :
    d ∈ G.miss κ (flipPath χ α c P) w := by
  by_contra hnot
  obtain ⟨_, _, h_ab⟩ := hP.mem_sdiff_miss_flipPath hχ hα hc hd hnot
  rcases h_ab with rfl | rfl
  · exact hdα rfl
  · exact hdc rfl

/-- Non-trivial Case 1 (`y ≠ v_j`) valid rotation chain and exact `multiVizing` characterization. -/
theorem multiVizing_case1_validChain {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ)
    (hy : G.multiVizingPathEnd κ χ F ≠ (F.leaves[G.multiVizingRepeatIndex κ χ F]'(by
      have := (EdgeGraph.multiVizingRepeatIndex_spec hF hnt).1; omega)).vertex) :
    let c := G.multiVizingColor κ χ F
    let j := G.multiVizingRepeatIndex κ χ F
    let P := G.multiVizingPath κ χ F
    let χ₁ := flipPath χ F.prime c P
    let hj : j < F.leaves.length := by have := (EdgeGraph.multiVizingRepeatIndex_spec hF hnt).1; omega
    G.IsValidRotationChain κ χ₁ F.center (F.parentChainVertices j) (F.parentChainEdges j) ∧
    c ∈ G.miss κ χ₁ F.center ∧
    c ∈ G.miss κ χ₁ ((F.parentChainVertices j)[(F.parentChainVertices j).length - 1]'(by
      have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
        fun r hr hpos => hF.parent_lt hr hpos
      rw [F.parentChainVertices_length hp hj]
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega)) ∧
    (G.multiVizing κ χ F).1 =
      Function.update (EdgeGraph.rotateMultiFan χ₁ F j) (F.leaves[j]'hj).edge (some c) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.multiVizingRepeatIndex_spec hF hnt
  have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
  obtain ⟨hP_spec, hP_ne, _, hc_Icc, hα_Icc⟩ := EdgeGraph.multiVizingPath_spec hχ hF hnt
  obtain ⟨hedge_in_P, hedge_not_P⟩ := fan_edge_path_dichotomy' hχ hF hnt
  set c := G.multiVizingColor κ χ F
  set j := G.multiVizingRepeatIndex κ χ F
  set P := G.multiVizingPath κ χ F
  set χ₁ := flipPath χ F.prime c P
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hc_u1 : c ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hc_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  have hvc0 := hF.parentChain_isValidRotationChain hj
  have helen := F.parentChainEdges_length hp hj
  have hvlen := F.parentChainVertices_length hp hj
  have hspec_ch := F.parentChain_spec hp hj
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
      have hr0 : (F.parentChain j)[t]'(by omega) < F.leaves.length :=
        lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hj
      have hd_miss0 : d ∈ G.miss κ χ (F.leaves[(F.parentChain j)[t]'(by omega)]'hr0).vertex := by
        apply hF.leaf_colors_miss _ (List.getElem_mem hr0); simpa [hpar] using hd_mem
      refine ⟨d, by dsimp only [χ₁]; rw [flipPath_of_not_mem _ _ _ hnotP]; exact hd_eq, ?_⟩
      exact mem_miss_flipPath_ne' hχ hα_Icc hc_Icc hP_spec hd_miss0
        (fun h => hne_α (by rw [hd_eq, h])) (fun h => hne_c (by rw [hd_eq, h]))
  have hch_last : (F.parentChain j)[(F.parentChain j).length - 1]'(by
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega) = j := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil j)]; exact F.parentChain_getLast j
  have hwlast : (F.parentChainVertices j)[(F.parentChainVertices j).length - 1]'(by
      rw [hvlen]; have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega) =
      (F.leaves[j]'hj).vertex := by
    rw [F.parentChainVertices_getElem hp hj (by rw [hvlen]; have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega)]
    have hidx : (F.parentChain j)[(F.parentChainVertices j).length - 1]'(by
        rw [hvlen]; have := List.length_pos_iff.mpr (F.parentChain_ne_nil j); omega) = j := by
      simpa [hvlen] using hch_last
    simp only [hidx]
  refine ⟨hvc1, hc_u1, ?_, ?_⟩
  · rw [hwlast]
    have hvj_ne_u : (F.leaves[j]'hj).vertex ≠ F.center := fun h =>
      hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    rw [hP_spec.miss_flipPath_of_ne hvj_ne_u hy.symm]
    exact hF.leaf_colors_miss _ (List.getElem_mem hj) hcj
  · have hj' : G.multiVizingRepeatIndex κ χ F < F.leaves.length := hj
    simp only [EdgeGraph.multiVizing, hnt, ↓reduceIte, hj', ↓reduceDIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]

/-- Non-trivial Case 2 (`y = v_j`) valid rotation chain and exact `multiVizing` characterization. -/
theorem multiVizing_case2_validChain {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ)
    (hy : G.multiVizingPathEnd κ χ F = (F.leaves[G.multiVizingRepeatIndex κ χ F]'(by
      have := (EdgeGraph.multiVizingRepeatIndex_spec hF hnt).1; omega)).vertex) :
    let c := G.multiVizingColor κ χ F
    let P := G.multiVizingPath κ χ F
    let χ₁ := flipPath χ F.prime c P
    let k1 := F.leaves.length - 1
    let hk1 : k1 < F.leaves.length := by have := List.length_pos_iff.mpr hF.nonempty; omega
    G.IsValidRotationChain κ χ₁ F.center (F.parentChainVertices k1) (F.parentChainEdges k1) ∧
    c ∈ G.miss κ χ₁ F.center ∧
    c ∈ G.miss κ χ₁ ((F.parentChainVertices k1)[(F.parentChainVertices k1).length - 1]'(by
      have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
        fun r hr hpos => hF.parent_lt hr hpos
      rw [F.parentChainVertices_length hp hk1]
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil k1); omega)) ∧
    (G.multiVizing κ χ F).1 =
      Function.update (EdgeGraph.rotateMultiFan χ₁ F k1) (F.leaves[k1]'hk1).edge (some c) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.multiVizingRepeatIndex_spec hF hnt
  have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  obtain ⟨hc_last, _⟩ := EdgeGraph.multiVizingColor_nontrivial_spec hF hnt
  obtain ⟨hP_spec, hP_ne, _, hc_Icc, hα_Icc⟩ := EdgeGraph.multiVizingPath_spec hχ hF hnt
  obtain ⟨hedge_in_P, hedge_not_P⟩ := fan_edge_path_dichotomy' hχ hF hnt
  set c := G.multiVizingColor κ χ F
  set j := G.multiVizingRepeatIndex κ χ F
  set P := G.multiVizingPath κ χ F
  set χ₁ := flipPath χ F.prime c P
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hc_u1 : c ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hc_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  have hc_y : c ∈ G.miss κ χ (G.multiVizingPathEnd κ χ F) := by
    rw [hy]; exact hF.leaf_colors_miss _ (List.getElem_mem hj) hcj
  have hα_y1 : F.prime ∈ G.miss κ χ₁ (G.multiVizingPathEnd κ χ F) := by
    dsimp only [χ₁]; rw [← flipPath_reverse]
    exact hP_spec.reverse.miss_flipPath_start_mem_left hχ hα_Icc hc_y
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
        · dsimp only [χ₁]; rw [flipPath_of_mem _ _ _ hmemP, hcr, swapColor_some_right]
        · simp only [hidx_j]; rw [← hy]; exact hα_y1
      · obtain ⟨_, d, hd_mem, hd_eq⟩ := hF.parent_spec r hr1 hpos1
        obtain ⟨hne_α, hne_c⟩ := hedge_not_P r hr1 hpos1 hmemP
        have hd_miss0 : d ∈ G.miss κ χ (F.leaves[(F.parentChain (F.leaves.length - 1))[t]'(by omega)]'hr0).vertex := by
          apply hF.leaf_colors_miss _ (List.getElem_mem hr0); simpa [r, hpar] using hd_mem
        refine ⟨d, by dsimp only [χ₁]; rw [flipPath_of_not_mem _ _ _ hmemP]; exact hd_eq, ?_⟩
        exact mem_miss_flipPath_ne' hχ hα_Icc hc_Icc hP_spec hd_miss0
          (fun h => hne_α (by rw [hd_eq, h])) (fun h => hne_c (by rw [hd_eq, h]))
  have hch_pos : 0 < (F.parentChain (F.leaves.length - 1)).length :=
    List.length_pos_iff.mpr (F.parentChain_ne_nil (F.leaves.length - 1))
  have hch_last : (F.parentChain (F.leaves.length - 1))[(F.parentChain (F.leaves.length - 1)).length - 1]'(by omega) =
      F.leaves.length - 1 := by
    rw [← List.getLast_eq_getElem (F.parentChain_ne_nil _)]; exact F.parentChain_getLast _
  have hwlast : (F.parentChainVertices (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
      rw [hvlen]; omega) =
      (F.leaves[F.leaves.length - 1]'hk1).vertex := by
    rw [F.parentChainVertices_getElem hp hk1 (by rw [hvlen]; omega)]
    have hidx : (F.parentChain (F.leaves.length - 1))[(F.parentChainVertices (F.leaves.length - 1)).length - 1]'(by
        rw [hvlen]; omega) =
        F.leaves.length - 1 := by simpa [hvlen] using hch_last
    simp only [hidx]
  refine ⟨hvc1, hc_u1, ?_, ?_⟩
  · rw [hwlast]
    have hvk_ne_u : (F.leaves[F.leaves.length - 1]'hk1).vertex ≠ F.center := fun h =>
      hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hk1, rfl⟩)
    have hvk_ne_y : (F.leaves[F.leaves.length - 1]'hk1).vertex ≠ G.multiVizingPathEnd κ χ F := by
      rw [hy]; intro h
      have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
      have hfin := hinj
        (a₁ := ⟨F.leaves.length - 1, by simpa [MultiVizingFan.leafVertices] using hk1⟩)
        (a₂ := ⟨j, by simpa [MultiVizingFan.leafVertices] using hj⟩)
        (by simpa [MultiVizingFan.leafVertices] using h)
      have : F.leaves.length - 1 = j := by simpa using congrArg Fin.val hfin
      omega
    rw [hP_spec.miss_flipPath_of_ne hvk_ne_u hvk_ne_y]
    rw [F.lastColors_eq_getElem hF.nonempty] at hc_last
    exact hF.leaf_colors_miss _ (List.getElem_mem hk1) hc_last
  · have hj' : G.multiVizingRepeatIndex κ χ F < F.leaves.length := hj
    simp only [EdgeGraph.multiVizing, hnt, ↓reduceIte, hj', ↓reduceDIte, hy, ne_eq, not_true_eq_false,
      hk1]; rfl

/-! ### Parity characterization of `multiVizingDamagedQuery` (Lemma A.6, part 2) -/

/-- For a non-trivial multigraph Vizing fan `F`, `G.multiVizingDamagedQuery κ χ F` is determined
by `y = G.multiVizingPathEnd κ χ F` and the parity of `|G.multiVizingPath κ χ F|`. -/
theorem multiVizingDamagedQuery_eq_parity {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingDamagedQuery κ χ F =
      (G.multiVizingPathEnd κ χ F,
        if (G.multiVizingPath κ χ F).length % 2 = 1 then F.prime else G.multiVizingColor κ χ F) := by
  obtain ⟨hP_spec, hP_ne, hc_not_u, _, _⟩ := EdgeGraph.multiVizingPath_spec hχ hF hnt
  set c := G.multiVizingColor κ χ F
  have hpos : 0 < (G.multiVizingPath κ χ F).length := List.length_pos_iff.mpr hP_ne
  have hα_ne_c : F.prime ≠ c := fun h => hc_not_u (h ▸ hF.prime_miss)
  obtain ⟨vs, hwalk, hhead, hlast, _⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = F.center := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  have halt : EdgeGraph.AltColors χ c F.prime (G.multiVizingPath κ χ F) := by
    rcases hP_spec.1.2 with ha | hb
    · exfalso
      have h0 := ha 0 hpos
      simp only [Nat.zero_mod, ↓reduceIte] at h0
      have hs := hwalk.step 0 hpos
      have hu_mem : F.center ∈ G.ends (G.multiVizingPath κ χ F)[0] := by
        rw [hs.2, hvs0]; exact Sym2.mem_mk_left _ _
      exact (EdgeGraph.mem_miss.mp hF.prime_miss).2 _ hs.1 hu_mem h0
    · exact hb
  have hend_miss := altPath_end_missing hP_spec hP_ne hα_ne_c (Or.inr ⟨rfl, rfl⟩)
    hwalk hlast halt
  simp only [EdgeGraph.multiVizingDamagedQuery, hnt, ↓reduceIte]
  congr 1
  by_cases hodd : (G.multiVizingPath κ χ F).length % 2 = 1
  · have hne0 : (G.multiVizingPath κ χ F).length % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hend_miss
    simp only [hodd, hend_miss, ↓reduceIte]
  · have hα_not_miss : F.prime ∉ G.miss κ χ (G.multiVizingPathEnd κ χ F) := by
      have hy_eq : vs[(G.multiVizingPath κ χ F).length]'(by rw [hwalk.length_eq]; omega) =
          G.multiVizingPathEnd κ χ F := walkVertices_last hwalk hlast
      have hstep := hwalk.step ((G.multiVizingPath κ χ F).length - 1) (by omega)
      have hy_inc : G.multiVizingPathEnd κ χ F ∈
          G.ends (G.multiVizingPath κ χ F)[(G.multiVizingPath κ χ F).length - 1] := by
        have h2 := hstep.2
        have hidx : (G.multiVizingPath κ χ F).length - 1 + 1 = (G.multiVizingPath κ χ F).length := by omega
        simp only [hidx, hy_eq] at h2
        exact h2 ▸ Sym2.mem_mk_right _ _
      have hclast := halt ((G.multiVizingPath κ χ F).length - 1) (by omega)
      have hp' : ((G.multiVizingPath κ χ F).length - 1) % 2 = 1 := by omega
      simp only [hp', one_ne_zero, ↓reduceIte] at hclast
      exact fun hm => (EdgeGraph.mem_miss.mp hm).2 _ hstep.1 hy_inc hclast
    simp only [hodd, hα_not_miss, ↓reduceIte]; rfl

/-- For a non-trivial multigraph Vizing fan `F`, `G.multiVizingPathEnd κ χ F < n`. -/
theorem multiVizingPathEnd_lt_n {G : EdgeGraph ℕ ℕ} {κ μ n : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n)
    {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingPathEnd κ χ F < n := by
  obtain ⟨hP_spec, hP_ne, _, _, _⟩ := EdgeGraph.multiVizingPath_spec hχ hF hnt
  have hpos : 0 < (G.multiVizingPath κ χ F).length := List.length_pos_iff.mpr hP_ne
  obtain ⟨vs, hwalk, _, hlast, _⟩ := hP_spec.1.1
  have hy_eq : vs[(G.multiVizingPath κ χ F).length]'(by rw [hwalk.length_eq]; omega) =
      G.multiVizingPathEnd κ χ F := walkVertices_last hwalk hlast
  have hstep := hwalk.step ((G.multiVizingPath κ χ F).length - 1) (by omega)
  have hy_inc : G.multiVizingPathEnd κ χ F ∈
      G.ends (G.multiVizingPath κ χ F)[(G.multiVizingPath κ χ F).length - 1] := by
    have h2 := hstep.2
    have hidx : (G.multiVizingPath κ χ F).length - 1 + 1 = (G.multiVizingPath κ χ F).length := by omega
    simp only [hidx, hy_eq] at h2
    exact h2 ▸ Sym2.mem_mk_right _ _
  exact hends _ hstep.1 _ hy_inc

/-- Path length bound `|G.multiVizingPath κ χ F| ≤ min m n`. -/
theorem multiVizingPath_length_le_min {G : EdgeGraph ℕ ℕ} {κ μ m n : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (hE : G.edges = Finset.range m)
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n)
    {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F) :
    (G.multiVizingPath κ χ F).length ≤ min m n := by
  by_cases htriv : F.IsTrivial G κ χ
  · simp [EdgeGraph.multiVizingPath, htriv]
  · obtain ⟨hP_spec, _, _, _, _⟩ := EdgeGraph.multiVizingPath_spec hχ hF htriv
    refine le_min ?_ (isPathFrom_length_le_n hends hP_spec.1.1)
    have hnd := hP_spec.1.1.nodup
    obtain ⟨vs, hw, _, _, _⟩ := hP_spec.1.1
    have hsub : (G.multiVizingPath κ χ F).toFinset ⊆ G.edges := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
      exact (hw.step i hi).1
    calc (G.multiVizingPath κ χ F).length
        = (G.multiVizingPath κ χ F).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ G.edges.card := Finset.card_le_card hsub
      _ = m := by rw [hE, Finset.card_range]

end Vizing.FanProg
