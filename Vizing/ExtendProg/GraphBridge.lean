module

public import Vizing.DS9.UCompDef
public import Vizing.Prob.CostRV
public import Vizing.Sec10Prog.ExtendToSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subgraph bridge, `ZeroCredit` for `DS9`, and bucket arithmetic for `Extend-To`

Provides the pure mathematical lemmas connecting `ExtendToInput` (`Vizing/Sec10Prog/ExtendToSpec.lean`)
to `Vizing/DS9/` (`EdgeGraph ℕ ℕ` on `Finset.range m'`) and supporting the `OTriTail.union_loop`
proof of Lemma 10.2 (`logn.tex:64-91`):

1. **Subgraph & coloring bijection** (`localSubGraph`, `localCol`, `locUList`, `locVList`,
   `locColList`, `writeBackCol`): exact correspondence between `x.graph : EdgeGraph (Fin x.n)
   (Fin x.es.length)` and `localSubGraph x hsub : EdgeGraph ℕ ℕ` on `Finset.range x.sub.length`,
   preserving simplicity, vertex degrees, partial colorings, uncolored edge counts, and
   `AgreeOutsideSub`.
2. **`ZeroCredit` for `DS9` assertions** (`zeroCredit_idxSet`, `zeroCredit_dllBuckets`,
   `zeroCredit_colorCount`, `zeroCredit_vsets`, `zeroCredit_coloringDS`, `zeroCredit_uCompDS`).
3. **Geometric-bucket arithmetic for `OTriTail.union_loop`**:
   - `exists_bucket_of_gt`: locates any `lam > lam0` with `lam ≤ lam0 * γ^B` in an exact bucket
     `(lam0 * γ^(b-1), lam0 * γ^b]` with `1 ≤ b ≤ B`.
   - `step_bucket_drop`: one iteration's decay `lam' ≤ lam - ⌈lam / D_dec⌉` strictly decreases
     the bucket index (`j < b`).
   - `sum_bucket_lam_le`: `∑_{b=1}^{b₀} lam0 * γ^b ≤ 2 * D_dec * lamInit` (the geometric series
     for the `Δ · λ` term of `Construct-U-Fans`).
   - `sum_bucket_exp_le`: `∑_{b=1}^{b₀} ENNReal.ofReal (exp (-δ' * (lam0 * γ^(b-1) / 1800)))
     ≤ ENNReal.ofReal (exp (-δ * lam0 / 200))` via `extendTo_union_geom_sum_le`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Finset Real
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-! ### 1. Local `EdgeGraph ℕ ℕ` for an `ExtendToInput` -/

/-- Local edge graph on `ℕ` with edges `0 .. x.sub.length - 1` corresponding to `x.sub`. -/
def localSubGraph (x : ExtendToInput) (hsub : ∀ e ∈ x.sub, e < x.es.length) : EdgeGraph ℕ ℕ where
  edges := Finset.range x.sub.length
  ends i :=
    if h : i < x.sub.length then
      let ge := x.sub[i]'h
      let p := x.es[ge]'(hsub ge (List.getElem_mem h))
      s(p.1.val, p.2.val)
    else s(0, 1)
  loopless i hi := by
    have hlt : i < x.sub.length := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, Sym2.mk_isDiag_iff]
    have hge := hsub (x.sub[i]'hlt) (List.getElem_mem hlt)
    have hne := x.hloop _ (List.getElem_mem hge)
    intro heq
    exact hne (Fin.ext heq)

/-- Local partial coloring `ℕ → Option ℕ` extracted from global color list `col`. -/
def localCol (x : ExtendToInput) (hsub : ∀ e ∈ x.sub, e < x.es.length) (col : List ℕ) (i : ℕ) :
    Option ℕ :=
  if h : i < x.sub.length then
    colOfList x.es.length col ⟨x.sub[i]'h, hsub _ (List.getElem_mem h)⟩
  else none

/-- Local first-endpoint list extracted from `x.es` along `x.sub`. -/
def locUList (x : ExtendToInput) : List ℕ :=
  x.sub.map fun ge => (edgeCells (toNatEdges x.es)).getD (2 * ge) 0

/-- Local second-endpoint list extracted from `x.es` along `x.sub`. -/
def locVList (x : ExtendToInput) : List ℕ :=
  x.sub.map fun ge => (edgeCells (toNatEdges x.es)).getD (2 * ge + 1) 0

/-- Local color list extracted from `x.col` along `x.sub`. -/
def locColList (x : ExtendToInput) : List ℕ :=
  x.sub.map fun ge => x.col.getD ge 0

@[simp, sep_len] theorem locUList_length (x : ExtendToInput) :
    (locUList x).length = x.sub.length := List.length_map _

@[simp, sep_len] theorem locVList_length (x : ExtendToInput) :
    (locVList x).length = x.sub.length := List.length_map _

@[simp, sep_len] theorem locColList_length (x : ExtendToInput) :
    (locColList x).length = x.sub.length := List.length_map _

theorem edgeCells_toNatEdges_getD {n : ℕ} (es : List (Fin n × Fin n)) :
    ∀ {ge : ℕ} (hge : ge < es.length),
      (edgeCells (toNatEdges es)).getD (2 * ge) 0 = (es[ge]'hge).1.val ∧
      (edgeCells (toNatEdges es)).getD (2 * ge + 1) 0 = (es[ge]'hge).2.val := by
  induction es with
  | nil => intro ge hge; simp at hge
  | cons hd tl ih =>
    intro ge hge
    cases ge with
    | zero =>
      simp [toNatEdges, edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hge
      have hrew : edgeCells (toNatEdges (hd :: tl)) =
          hd.1.val :: hd.2.val :: edgeCells (toNatEdges tl) := rfl
      rw [hrew]
      have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
      have h21 : 2 * k + 2 + 1 = (2 * k + 1) + 2 := by omega
      rw [h2, h21]
      simpa [List.getD_cons_succ] using ih hk

theorem locUList_getD {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {i : ℕ} (hi : i < x.sub.length) :
    (locUList x).getD i 0 = (x.es[x.sub[i]'hi]'(hsub _ (List.getElem_mem hi))).1.val := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp only [locUList, List.getElem_map]
  exact (edgeCells_toNatEdges_getD x.es (hsub _ (List.getElem_mem hi))).1

theorem locVList_getD {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {i : ℕ} (hi : i < x.sub.length) :
    (locVList x).getD i 0 = (x.es[x.sub[i]'hi]'(hsub _ (List.getElem_mem hi))).2.val := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp only [locVList, List.getElem_map]
  exact (edgeCells_toNatEdges_getD x.es (hsub _ (List.getElem_mem hi))).2

theorem locColList_getD {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {i : ℕ} (hi : i < x.sub.length) :
    (locColList x).getD i 0 = (localCol x hsub x.col i).getD 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp only [locColList, List.getElem_map, localCol, hi, ↓reduceDIte, colOfList]
  split_ifs with h0
  · simpa using h0
  · rfl

theorem localSubGraph_ends {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {i : ℕ} (hi : i < x.sub.length) :
    (localSubGraph x hsub).ends i =
      s((x.es[x.sub[i]'hi]'(hsub _ (List.getElem_mem hi))).1.val,
        (x.es[x.sub[i]'hi]'(hsub _ (List.getElem_mem hi))).2.val) := by
  simp [localSubGraph, hi]

theorem localSubGraph_edges_card (x : ExtendToInput) (hsub : ∀ e ∈ x.sub, e < x.es.length) :
    (localSubGraph x hsub).edges.card = x.sub.length := by
  simp [localSubGraph]

theorem localSubGraph_isSimple {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hsimp : x.graph.IsSimple) : (localSubGraph x hsub).IsSimple := by
  intro i₁ hi₁ i₂ hi₂ hends
  have h1 : i₁ < x.sub.length := Finset.mem_range.mp hi₁
  have h2 : i₂ < x.sub.length := Finset.mem_range.mp hi₂
  rw [localSubGraph_ends h1, localSubGraph_ends h2] at hends
  let e₁ : Fin x.es.length := ⟨x.sub[i₁]'h1, hsub _ (List.getElem_mem h1)⟩
  let e₂ : Fin x.es.length := ⟨x.sub[i₂]'h2, hsub _ (List.getElem_mem h2)⟩
  have he₁ : e₁ ∈ x.graph.edges :=
    (mem_subFinset_iff x.es x.sub e₁).mpr (List.getElem_mem h1)
  have he₂ : e₂ ∈ x.graph.edges :=
    (mem_subFinset_iff x.es x.sub e₂).mpr (List.getElem_mem h2)
  have hendsH : x.graph.ends e₁ = x.graph.ends e₂ := by
    simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, e₁, e₂]
    rw [Sym2.eq_iff] at hends ⊢
    rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
  have heq : e₁ = e₂ := hsimp e₁ he₁ e₂ he₂ hendsH
  have hval : x.sub[i₁]'h1 = x.sub[i₂]'h2 := congrArg Fin.val heq
  exact (List.Nodup.getElem_inj_iff hnd).mp hval

theorem localSubGraph_deg_eq {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) (v : Fin x.n) :
    (localSubGraph x hsub).deg v.val = x.graph.deg v := by
  unfold EdgeGraph.deg
  refine Finset.card_bij
    (fun i hi => ⟨x.sub[i]'(Finset.mem_range.mp (EdgeGraph.mem_incident.mp hi).1),
      hsub _ (List.getElem_mem (Finset.mem_range.mp (EdgeGraph.mem_incident.mp hi).1))⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiE, hiv⟩ := EdgeGraph.mem_incident.mp hi
    have hlt : i < x.sub.length := Finset.mem_range.mp hiE
    rw [localSubGraph_ends hlt, Sym2.mem_iff] at hiv
    refine EdgeGraph.mem_incident.mpr ⟨(mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem hlt), ?_⟩
    simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff]
    rcases hiv with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < x.sub.length := Finset.mem_range.mp (EdgeGraph.mem_incident.mp hi₁).1
    have h2 : i₂ < x.sub.length := Finset.mem_range.mp (EdgeGraph.mem_incident.mp hi₂).1
    have hval : x.sub[i₁]'h1 = x.sub[i₂]'h2 := congrArg Fin.val heq
    exact (List.Nodup.getElem_inj_iff hnd).mp hval
  · intro e he
    obtain ⟨heE, hev⟩ := EdgeGraph.mem_incident.mp he
    have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp heE
    obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem hmem
    refine ⟨i, EdgeGraph.mem_incident.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, Fin.ext hisub⟩
    rw [localSubGraph_ends hi, Sym2.mem_iff]
    simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hev
    simp only [hisub]
    rcases hev with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)

theorem localSubGraph_deg_le_maxDeg {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) {v : ℕ} (hv : v < x.n) :
    (localSubGraph x hsub).deg v ≤ x.graph.maxDeg := by
  have h1 := localSubGraph_deg_eq hnd hsub ⟨v, hv⟩
  exact h1 ▸ x.graph.deg_le_maxDeg ⟨v, hv⟩

theorem localSubGraph_mult_le_maxMult {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) (u v : ℕ) :
    (localSubGraph x hsub).mult u v ≤ x.graph.maxMult := by
  unfold EdgeGraph.mult
  set S := (localSubGraph x hsub).edges.filter fun i => (localSubGraph x hsub).ends i = s(u, v)
  by_cases hne : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨hi₀E, hi₀ends⟩ := Finset.mem_filter.mp hi₀
    have hi₀lt : i₀ < x.sub.length := Finset.mem_range.mp hi₀E
    rw [localSubGraph_ends hi₀lt] at hi₀ends
    let e₀ : Fin x.es.length := ⟨x.sub[i₀]'hi₀lt, hsub _ (List.getElem_mem hi₀lt)⟩
    have he₀E : e₀ ∈ x.graph.edges :=
      (mem_subFinset_iff x.es x.sub e₀).mpr (List.getElem_mem hi₀lt)
    have hcard_le : S.card ≤ (x.graph.edges.filter fun e => x.graph.ends e = x.graph.ends e₀).card := by
      refine Finset.card_le_card_of_injOn
        (fun i => if hi : i < x.sub.length then ⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ else e₀)
        ?_ ?_
      · intro i hi
        obtain ⟨hiE, hiends⟩ := Finset.mem_filter.mp hi
        have hilt : i < x.sub.length := Finset.mem_range.mp hiE
        simp only [hilt, ↓reduceDIte, Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨(mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem hilt), ?_⟩
        rw [localSubGraph_ends hilt] at hiends
        have hEq : s((x.es[x.sub[i]'hilt]'(hsub _ (List.getElem_mem hilt))).1.val,
            (x.es[x.sub[i]'hilt]'(hsub _ (List.getElem_mem hilt))).2.val) =
          s((x.es[x.sub[i₀]'hi₀lt]'(hsub _ (List.getElem_mem hi₀lt))).1.val,
            (x.es[x.sub[i₀]'hi₀lt]'(hsub _ (List.getElem_mem hi₀lt))).2.val) :=
          hiends.trans hi₀ends.symm
        simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, e₀]
        rw [Sym2.eq_iff] at hEq ⊢
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
        · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ < x.sub.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 : i₂ < x.sub.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        simp only [h1, h2, ↓reduceDIte] at heq
        have hval : x.sub[i₁]'h1 = x.sub[i₂]'h2 := congrArg Fin.val heq
        exact (List.Nodup.getElem_inj_iff hnd).mp hval
    exact le_trans hcard_le
      (Finset.le_sup (f := fun e => (x.graph.edges.filter fun e' => x.graph.ends e' = x.graph.ends e).card) he₀E)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

theorem localSubGraph_isPartialColoring {x : ExtendToInput} {κ : ℕ}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hcol : x.graph.IsPartialColoring κ (colOfList x.es.length x.col)) :
    (localSubGraph x hsub).IsPartialColoring κ (localCol x hsub x.col) := by
  refine ⟨?_, ?_⟩
  · intro i hi c hc
    have hlt : i < x.sub.length := Finset.mem_range.mp hi
    simp only [localCol, hlt, ↓reduceDIte] at hc
    exact hcol.1 ⟨x.sub[i]'hlt, hsub _ (List.getElem_mem hlt)⟩
      ((mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem hlt)) c hc
  · intro i₁ hi₁ i₂ hi₂ hne hsh c hc₁ hc₂
    have h1 : i₁ < x.sub.length := Finset.mem_range.mp hi₁
    have h2 : i₂ < x.sub.length := Finset.mem_range.mp hi₂
    simp only [localCol, h1, h2, ↓reduceDIte] at hc₁ hc₂
    let e₁ : Fin x.es.length := ⟨x.sub[i₁]'h1, hsub _ (List.getElem_mem h1)⟩
    let e₂ : Fin x.es.length := ⟨x.sub[i₂]'h2, hsub _ (List.getElem_mem h2)⟩
    have hene : e₁ ≠ e₂ := fun heq =>
      hne ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val heq))
    obtain ⟨v, hv₁, hv₂⟩ := hsh
    rw [localSubGraph_ends h1, Sym2.mem_iff] at hv₁
    rw [localSubGraph_ends h2, Sym2.mem_iff] at hv₂
    have hv_lt : v < x.n := by
      rcases hv₁ with rfl | rfl <;> exact Fin.isLt _
    have hshH : ∃ u : Fin x.n, u ∈ x.graph.ends e₁ ∧ u ∈ x.graph.ends e₂ := by
      refine ⟨⟨v, hv_lt⟩, ?_, ?_⟩
      · simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff, e₁]
        rcases hv₁ with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff, e₂]
        rcases hv₂ with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
    exact hcol.2 e₁ ((mem_subFinset_iff x.es x.sub e₁).mpr (List.getElem_mem h1))
      e₂ ((mem_subFinset_iff x.es x.sub e₂).mpr (List.getElem_mem h2)) hene hshH c hc₁ hc₂

theorem localSubGraph_uncolored_card {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) :
    ((localSubGraph x hsub).uncolored (localCol x hsub x.col)).card =
      (x.graph.uncolored (colOfList x.es.length x.col)).card := by
  refine Finset.card_bij
    (fun i hi => ⟨x.sub[i]'(Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi).1),
      hsub _ (List.getElem_mem (Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi).1))⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiE, hnone⟩ := EdgeGraph.mem_uncolored.mp hi
    have hlt : i < x.sub.length := Finset.mem_range.mp hiE
    simp only [localCol, hlt, ↓reduceDIte] at hnone
    exact EdgeGraph.mem_uncolored.mpr
      ⟨(mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem hlt), hnone⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < x.sub.length := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi₁).1
    have h2 : i₂ < x.sub.length := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi₂).1
    exact (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val heq)
  · intro e he
    obtain ⟨heE, hnone⟩ := EdgeGraph.mem_uncolored.mp he
    have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp heE
    obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem hmem
    refine ⟨i, EdgeGraph.mem_uncolored.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, Fin.ext hisub⟩
    simp only [localCol, hi, ↓reduceDIte]
    have heq : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e := Fin.ext hisub
    rwa [heq]

/-! ### 2. Writing a local coloring `χ'` back to the global array `col` -/

/-- Write the first `k` entries `(χ' i).getD 0` back into `col` at indices `sub[0 .. k-1]`. -/
def writeBackPrefix (sub : List ℕ) (χ' : ℕ → Option ℕ) (col : List ℕ) : ℕ → List ℕ
  | 0 => col
  | k + 1 => (writeBackPrefix sub χ' col k).set (sub.getD k 0) ((χ' k).getD 0)

@[simp, sep_len] theorem writeBackPrefix_length (sub : List ℕ) (χ' : ℕ → Option ℕ)
    (col : List ℕ) (k : ℕ) :
    (writeBackPrefix sub χ' col k).length = col.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [writeBackPrefix, ih]

theorem writeBackPrefix_getD_of_not_mem (sub : List ℕ) (χ' : ℕ → Option ℕ) (col : List ℕ) :
    ∀ k j, j < col.length → (∀ i < k, sub.getD i 0 ≠ j) →
      (writeBackPrefix sub χ' col k).getD j 0 = col.getD j 0
  | 0, _, _, _ => rfl
  | k + 1, j, hj, hnot => by
    simp only [writeBackPrefix]
    have hlen : (writeBackPrefix sub χ' col k).length = col.length := writeBackPrefix_length ..
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hj]),
      List.getElem_set_of_ne (hnot k (Nat.lt_succ_self k)),
      ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hj)]
    exact writeBackPrefix_getD_of_not_mem sub χ' col k j hj fun i hi => hnot i (Nat.lt_succ_of_lt hi)

theorem writeBackPrefix_getD_of_lt {sub : List ℕ} {χ' : ℕ → Option ℕ} {col : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < col.length) :
    ∀ k, k ≤ sub.length → ∀ i, i < k →
      (writeBackPrefix sub χ' col k).getD (sub.getD i 0) 0 = (χ' i).getD 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    have hlen : (writeBackPrefix sub χ' col k).length = col.length := writeBackPrefix_length ..
    have hk_lt : k < sub.length := by omega
    have hi_lt : i < sub.length := by omega
    have hge_k : sub.getD k 0 = sub[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    have hge_i : sub.getD i 0 = sub[i]'hi_lt := List.getD_eq_getElem _ _ hi_lt
    have hlt_col_k : sub[k]'hk_lt < col.length := hsub _ (List.getElem_mem hk_lt)
    have hlt_col_i : sub[i]'hi_lt < col.length := hsub _ (List.getElem_mem hi_lt)
    simp only [writeBackPrefix, hge_k, hge_i]
    by_cases hik : i = k
    · subst hik
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hlt_col_i]), List.getElem_set_self]
    · have hne : sub[k]'hk_lt ≠ sub[i]'hi_lt := fun h =>
        hik ((List.Nodup.getElem_inj_iff hnd).mp h).symm
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hlt_col_i]),
        List.getElem_set_of_ne hne,
        ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt_col_i), ← hge_i]
      exact writeBackPrefix_getD_of_lt hnd hsub k (by omega) i (by omega)

theorem writeBackPrefix_agreeOutsideSub {sub : List ℕ} {χ' : ℕ → Option ℕ} {col : List ℕ} :
    AgreeOutsideSub sub col (writeBackPrefix sub χ' col sub.length) := by
  refine ⟨(writeBackPrefix_length sub χ' col sub.length).symm, fun j hj hnot => ?_⟩
  symm
  refine writeBackPrefix_getD_of_not_mem sub χ' col sub.length j hj fun i hi heq => ?_
  rw [List.getD_eq_getElem _ _ hi] at heq
  exact hnot (heq ▸ List.getElem_mem hi)

theorem writeBackPrefix_colOfList_eq {x : ExtendToInput} {κ : ℕ} {χ' : ℕ → Option ℕ}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) (hcol : x.col.length = x.es.length)
    (hχ' : (localSubGraph x hsub).IsPartialColoring κ χ')
    {i : ℕ} (hi : i < x.sub.length) :
    colOfList x.es.length (writeBackPrefix x.sub χ' x.col x.sub.length)
      ⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ = χ' i := by
  have hsub' : ∀ e ∈ x.sub, e < x.col.length := fun e he => hcol.symm ▸ hsub e he
  have hget := writeBackPrefix_getD_of_lt (χ' := χ') hnd hsub' x.sub.length le_rfl i hi
  rw [List.getD_eq_getElem _ _ hi] at hget
  unfold colOfList
  dsimp only
  rw [hget]
  cases hci : χ' i with
  | none => simp
  | some c =>
    have hcpos : 1 ≤ c := (hχ'.1 i (Finset.mem_range.mpr hi) c hci).1
    simp [show c ≠ 0 by omega]

theorem writeBackPrefix_post_props {x : ExtendToInput} {κ : ℕ} {χ' : ℕ → Option ℕ}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) (hcol : x.col.length = x.es.length)
    (hχ' : (localSubGraph x hsub).IsPartialColoring κ χ') :
    let col' := writeBackPrefix x.sub χ' x.col x.sub.length
    AgreeOutsideSub x.sub x.col col' ∧
    x.graph.IsPartialColoring κ (colOfList x.es.length col') ∧
    (x.graph.uncolored (colOfList x.es.length col')).card =
      ((localSubGraph x hsub).uncolored χ').card := by
  set col' := writeBackPrefix x.sub χ' x.col x.sub.length
  have hag : AgreeOutsideSub x.sub x.col col' := writeBackPrefix_agreeOutsideSub
  have heq_at : ∀ (i : ℕ) (hi : i < x.sub.length),
      colOfList x.es.length col' ⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ = χ' i :=
    fun i hi => writeBackPrefix_colOfList_eq hnd hsub hcol hχ' hi
  have hproper : x.graph.IsPartialColoring κ (colOfList x.es.length col') := by
    refine ⟨?_, ?_⟩
    · intro e he c hc
      have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp he
      obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem hmem
      have he_eq : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e := Fin.ext hisub
      rw [← he_eq, heq_at i hi] at hc
      exact hχ'.1 i (Finset.mem_range.mpr hi) c hc
    · intro e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂
      obtain ⟨i₁, hi₁, hsub₁⟩ := List.getElem_of_mem ((mem_subFinset_iff x.es x.sub e₁).mp he₁)
      obtain ⟨i₂, hi₂, hsub₂⟩ := List.getElem_of_mem ((mem_subFinset_iff x.es x.sub e₂).mp he₂)
      have he₁_eq : (⟨x.sub[i₁]'hi₁, hsub _ (List.getElem_mem hi₁)⟩ : Fin x.es.length) = e₁ := Fin.ext hsub₁
      have he₂_eq : (⟨x.sub[i₂]'hi₂, hsub _ (List.getElem_mem hi₂)⟩ : Fin x.es.length) = e₂ := Fin.ext hsub₂
      rw [← he₁_eq, heq_at i₁ hi₁] at hc₁
      rw [← he₂_eq, heq_at i₂ hi₂] at hc₂
      have hine : i₁ ≠ i₂ := fun h => by
        subst h; exact hne (he₁_eq.symm.trans he₂_eq)
      obtain ⟨v, hv₁, hv₂⟩ := hsh
      have hshG : ∃ u : ℕ, u ∈ (localSubGraph x hsub).ends i₁ ∧ u ∈ (localSubGraph x hsub).ends i₂ := by
        refine ⟨v.val, ?_, ?_⟩
        · rw [localSubGraph_ends hi₁, Sym2.mem_iff]
          simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv₁
          simp only [hsub₁]
          rcases hv₁ with h | h
          · exact Or.inl (congrArg Fin.val h)
          · exact Or.inr (congrArg Fin.val h)
        · rw [localSubGraph_ends hi₂, Sym2.mem_iff]
          simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv₂
          simp only [hsub₂]
          rcases hv₂ with h | h
          · exact Or.inl (congrArg Fin.val h)
          · exact Or.inr (congrArg Fin.val h)
      exact hχ'.2 i₁ (Finset.mem_range.mpr hi₁) i₂ (Finset.mem_range.mpr hi₂) hine hshG c hc₁ hc₂
  have hcard : (x.graph.uncolored (colOfList x.es.length col')).card =
      ((localSubGraph x hsub).uncolored χ').card := by
    symm
    refine Finset.card_bij
      (fun i hi => ⟨x.sub[i]'(Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi).1),
        hsub _ (List.getElem_mem (Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi).1))⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiE, hnone⟩ := EdgeGraph.mem_uncolored.mp hi
      have hlt : i < x.sub.length := Finset.mem_range.mp hiE
      refine EdgeGraph.mem_uncolored.mpr ⟨(mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem hlt), ?_⟩
      rw [heq_at i hlt]; exact hnone
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < x.sub.length := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi₁).1
      have h2 : i₂ < x.sub.length := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp hi₂).1
      exact (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val heq)
    · intro e he
      obtain ⟨heE, hnone⟩ := EdgeGraph.mem_uncolored.mp he
      obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem ((mem_subFinset_iff x.es x.sub e).mp heE)
      have he_eq : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e := Fin.ext hisub
      refine ⟨i, EdgeGraph.mem_uncolored.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, he_eq⟩
      rw [← heq_at i hi, he_eq]; exact hnone
  exact ⟨hag, hproper, hcard⟩

/-! ### 3. `ZeroCredit` for `DS9` and `DS` assertions -/

theorem zeroCredit_idxSetList (a N : ℕ) (l : List ℕ) : Assn.ZeroCredit (idxSetList a N l) := by
  unfold idxSetList
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
          (Assn.zeroCredit_pointsTo _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)

theorem zeroCredit_idxSet (a N : ℕ) (S : Finset ℕ) : Assn.ZeroCredit (idxSet a N S) := by
  unfold idxSet
  exact Assn.zeroCredit_iSup fun l =>
    Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_idxSetList a N l)

theorem zeroCredit_dllBuckets (aHead aPrev aNext K N : ℕ) (bucket : ℕ → Option ℕ) :
    Assn.ZeroCredit (dllBuckets aHead aPrev aNext K N bucket) := by
  unfold dllBuckets
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

theorem zeroCredit_colorCount (a M maxC : ℕ) (cnt : ℕ → ℕ) :
    Assn.ZeroCredit (colorCount a M maxC cnt) := by
  unfold colorCount
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
                (Assn.zeroCredit_pointsTo _ _))
              (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

theorem zeroCredit_vsetsBlocks (base : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    ∀ ts : List ℕ, Assn.ZeroCredit (vsetsBlocks base cap S ts)
  | [] => Assn.zeroCredit_one
  | u :: us => by
    unfold vsetsBlocks
    exact Assn.zeroCredit_mul (zeroCredit_idxSet _ _ _) (zeroCredit_vsetsBlocks _ cap S us)

theorem zeroCredit_vsets (h : ℕ) (cfg : VSetCfg) (st : VSetState) :
    Assn.ZeroCredit (vsets h cfg st) := by
  unfold vsets
  exact Assn.zeroCredit_iSup fun ts => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul
                    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
                    (Assn.zeroCredit_pointsTo _ _))
                  (Assn.zeroCredit_pointsTo _ _))
                (Assn.zeroCredit_pointsTo _ _))
              (Assn.zeroCredit_pointsTo _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (zeroCredit_vsetsBlocks _ _ _ ts))
      (Assn.zeroCredit_free _ _)

theorem zeroCredit_coloringDS (w cH : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) :
    Assn.ZeroCredit (coloringDS w cH cfg G χ ds) := by
  unfold coloringDS
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul
                    (Assn.zeroCredit_mul
                      (Assn.zeroCredit_mul
                        (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                        (Assn.zeroCredit_list _ _))
                      (Assn.zeroCredit_list _ _))
                    (Assn.zeroCredit_list _ _))
                  (Assn.zeroCredit_list _ _))
                (Assn.zeroCredit_list _ _))
              (zeroCredit_dllBuckets _ _ _ _ _ _))
            (zeroCredit_colorCount _ _ _ _))
          (zeroCredit_vsets _ _ _)

theorem zeroCredit_uCompDS (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg)
    (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) :
    Assn.ZeroCredit (uCompDS w uH cCfg uCfg G χ U idMap ds) := by
  unfold uCompDS
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                  (Assn.zeroCredit_list _ _))
                (Assn.zeroCredit_list _ _))
              (Assn.zeroCredit_list _ _))
            (zeroCredit_idxSet _ _ _))
          (zeroCredit_dllBuckets _ _ _ _ _ _))
        (zeroCredit_vsets _ _ _)

/-! ### 4. Geometric-bucket arithmetic for `OTriTail.union_loop` (Lemma 10.2) -/

/-- Every real `y` in `(lam0, lam0 * γ^B]` belongs to a unique 1-based bucket `1 ≤ b ≤ B`
satisfying `lam0 * γ^(b - 1) < y ≤ lam0 * γ^b`. -/
theorem exists_bucket_of_gt {lam0 γ y : ℝ} :
    ∀ B : ℕ, lam0 < y → y ≤ lam0 * γ ^ B →
      ∃ b, 1 ≤ b ∧ b ≤ B ∧ lam0 * γ ^ (b - 1) < y ∧ y ≤ lam0 * γ ^ b := by
  intro B
  induction B with
  | zero =>
    intro hlt hle
    simp at hle
    linarith
  | succ k ih =>
    intro hlt hle
    by_cases hmid : y ≤ lam0 * γ ^ k
    · obtain ⟨b, hb1, hbk, hlo, hhi⟩ := ih hlt hmid
      exact ⟨b, hb1, by omega, hlo, hhi⟩
    · push Not at hmid
      exact ⟨k + 1, by omega, le_rfl, by simpa using hmid, hle⟩

/-- Real-number form of `lam' ≤ lam - ceilDiv lam D_dec`. -/
theorem decay_real_of_sub_ceilDiv' {D_dec lam lam' : ℕ} (hD : 2 ≤ D_dec)
    (h : lam' ≤ lam - ceilDiv lam D_dec) :
    (lam' : ℝ) ≤ extendDecay D_dec * (lam : ℝ) := by
  have hD_pos : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  have hceil : (lam : ℝ) / (D_dec : ℝ) ≤ (ceilDiv lam D_dec : ℝ) :=
    div_le_ceilDiv_real (by omega)
  have hsub : ceilDiv lam D_dec ≤ lam := (ceilDiv_le_iff (by omega : 1 ≤ D_dec)).mpr (by
    have : 1 * lam ≤ D_dec * lam := Nat.mul_le_mul_right lam (by omega)
    simpa using this)
  have hle : (lam' : ℝ) ≤ (lam : ℝ) - (ceilDiv lam D_dec : ℝ) := by
    have hcast : ((lam - ceilDiv lam D_dec : ℕ) : ℝ) = (lam : ℝ) - (ceilDiv lam D_dec : ℝ) :=
      Nat.cast_sub hsub
    rw [← hcast]
    exact_mod_cast h
  have hdec_eq : extendDecay D_dec * (lam : ℝ) = (lam : ℝ) - (lam : ℝ) / (D_dec : ℝ) := by
    unfold extendDecay
    rw [Nat.cast_sub (by omega : 1 ≤ D_dec), Nat.cast_one]
    field_simp [hD_pos.ne']
  linarith

/-- One iteration's decay `lam' ≤ lam - ⌈lam / D_dec⌉` from bucket `b ≥ 1` moves into a strictly
smaller bucket `j < b` (either `j = 0` with `lam' ≤ lam0`, or `1 ≤ j < b` with
`lam0 * γ^(j - 1) < lam' ≤ lam0 * γ^j`). -/
theorem step_bucket_drop {D_dec lam0 lam lam' b : ℕ} (hD : 2 ≤ D_dec) (hb : 1 ≤ b)
    (hhi : (lam : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b)
    (hdec : lam' ≤ lam - ceilDiv lam D_dec) :
    ∃ j < b,
      (j = 0 → lam' ≤ lam0) ∧
      (1 ≤ j → lam0 < lam' ∧
        (lam0 : ℝ) * extendGamma D_dec ^ (j - 1) < (lam' : ℝ) ∧
        (lam' : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ j) := by
  have hlam'_le : (lam' : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) := by
    have h1 := decay_real_of_sub_ceilDiv' hD hdec
    have h2 : extendDecay D_dec * (lam : ℝ) ≤
        extendDecay D_dec * ((lam0 : ℝ) * extendGamma D_dec ^ b) :=
      mul_le_mul_of_nonneg_left hhi (extendDecay_pos hD).le
    have hpow : extendDecay D_dec * ((lam0 : ℝ) * extendGamma D_dec ^ b) =
        (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) := by
      have hb_eq : b = (b - 1) + 1 := by omega
      conv_lhs => rw [hb_eq, pow_succ]
      calc extendDecay D_dec * ((lam0 : ℝ) * (extendGamma D_dec ^ (b - 1) * extendGamma D_dec))
          = (extendDecay D_dec * extendGamma D_dec) * ((lam0 : ℝ) * extendGamma D_dec ^ (b - 1)) := by ring
        _ = 1 * ((lam0 : ℝ) * extendGamma D_dec ^ (b - 1)) := by rw [extendDecay_mul_gamma hD]
        _ = (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) := one_mul _
    linarith
  by_cases hdone : lam' ≤ lam0
  · exact ⟨0, by omega, fun _ => hdone, fun h => absurd h (by omega)⟩
  · have hgt : (lam0 : ℝ) < (lam' : ℝ) := by exact_mod_cast (by omega : lam0 < lam')
    obtain ⟨j, hj1, hjb, hlo', hhi'⟩ := exists_bucket_of_gt (b - 1) hgt hlam'_le
    exact ⟨j, by omega, fun h => absurd h (by omega), fun _ => ⟨by omega, hlo', hhi'⟩⟩

/-- For `2 ≤ D_dec`, `extendGamma D_dec ≤ 2`. -/
theorem extendGamma_le_two {D_dec : ℕ} (hD : 2 ≤ D_dec) : extendGamma D_dec ≤ 2 := by
  unfold extendGamma
  have h1 : (0 : ℝ) < ((D_dec - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_dec - 1)
  rw [div_le_iff₀ h1]
  have hsub : ((D_dec - 1 : ℕ) : ℝ) = (D_dec : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D_dec), Nat.cast_one]
  rw [hsub]
  have hD2 : (2 : ℝ) ≤ (D_dec : ℝ) := by exact_mod_cast hD
  linarith

/-- Geometric-series bound across buckets `1 .. b₀`: when `lam0 * γ^(b₀ - 1) < lamInit`,
`∑_{b=1}^{b₀} lam0 * γ^b ≤ 2 * D_dec * lamInit`. -/
theorem sum_bucket_lam_le {D_dec lam0 lamInit b₀ : ℕ} (hD : 2 ≤ D_dec) (hb₀ : 1 ≤ b₀)
    (hlo : (lam0 : ℝ) * extendGamma D_dec ^ (b₀ - 1) < (lamInit : ℝ)) :
    ∑ b ∈ Finset.Icc 1 b₀, (lam0 : ℝ) * extendGamma D_dec ^ b ≤
      2 * (D_dec : ℝ) * (lamInit : ℝ) := by
  have hgam_pos : 0 < extendGamma D_dec := lt_trans zero_lt_one (extendGamma_gt_one hD)
  have hgam_le2 : extendGamma D_dec ≤ 2 := extendGamma_le_two hD
  have hterm : ∀ b ∈ Finset.Icc 1 b₀,
      (lam0 : ℝ) * extendGamma D_dec ^ b ≤
        2 * (lamInit : ℝ) * extendDecay D_dec ^ (b₀ - b) := by
    intro b hb
    obtain ⟨hb1, hble⟩ := Finset.mem_Icc.mp hb
    have hpow_eq : extendGamma D_dec ^ b =
        extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec * extendDecay D_dec ^ (b₀ - b) := by
      have hsum : b + (b₀ - b) = (b₀ - 1) + 1 := by omega
      have hmul : extendGamma D_dec ^ (b₀ - b) * extendDecay D_dec ^ (b₀ - b) = 1 := by
        rw [← mul_pow, mul_comm, extendDecay_mul_gamma hD, one_pow]
      have hsplit : extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec =
          extendGamma D_dec ^ b * extendGamma D_dec ^ (b₀ - b) := by
        rw [← pow_succ, ← pow_add, hsum]
      calc extendGamma D_dec ^ b
          = extendGamma D_dec ^ b * 1 := (mul_one _).symm
        _ = extendGamma D_dec ^ b *
              (extendGamma D_dec ^ (b₀ - b) * extendDecay D_dec ^ (b₀ - b)) := by rw [hmul]
        _ = (extendGamma D_dec ^ b * extendGamma D_dec ^ (b₀ - b)) *
              extendDecay D_dec ^ (b₀ - b) := by ring
        _ = extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec *
              extendDecay D_dec ^ (b₀ - b) := by rw [← hsplit]
    rw [hpow_eq]
    have hdec_nn : 0 ≤ extendDecay D_dec ^ (b₀ - b) := pow_nonneg (extendDecay_pos hD).le _
    have h1 : (lam0 : ℝ) * (extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec) ≤
        2 * (lamInit : ℝ) := by
      have h1a : (lam0 : ℝ) * extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec ≤
          (lamInit : ℝ) * extendGamma D_dec :=
        mul_le_mul_of_nonneg_right hlo.le hgam_pos.le
      have h1b : (lamInit : ℝ) * extendGamma D_dec ≤ (lamInit : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hgam_le2 (Nat.cast_nonneg _)
      linarith
    calc (lam0 : ℝ) * (extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec *
            extendDecay D_dec ^ (b₀ - b))
        = (lam0 : ℝ) * (extendGamma D_dec ^ (b₀ - 1) * extendGamma D_dec) *
            extendDecay D_dec ^ (b₀ - b) := by ring
      _ ≤ (2 * (lamInit : ℝ)) * extendDecay D_dec ^ (b₀ - b) :=
          mul_le_mul_of_nonneg_right h1 hdec_nn
  have hsum_le : ∑ b ∈ Finset.Icc 1 b₀, (lam0 : ℝ) * extendGamma D_dec ^ b ≤
      ∑ b ∈ Finset.Icc 1 b₀, 2 * (lamInit : ℝ) * extendDecay D_dec ^ (b₀ - b) :=
    Finset.sum_le_sum hterm
  have hbij : ∑ b ∈ Finset.Icc 1 b₀, extendDecay D_dec ^ (b₀ - b) =
      ∑ k ∈ Finset.range b₀, extendDecay D_dec ^ k := by
    refine Finset.sum_bij (fun b _ => b₀ - b) ?_ ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_Icc] at hb₁ hb₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨b₀ - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hgeom := geom_sum_extendDecay_le hD b₀
  calc ∑ b ∈ Finset.Icc 1 b₀, (lam0 : ℝ) * extendGamma D_dec ^ b
      ≤ ∑ b ∈ Finset.Icc 1 b₀, 2 * (lamInit : ℝ) * extendDecay D_dec ^ (b₀ - b) := hsum_le
    _ = 2 * (lamInit : ℝ) * ∑ b ∈ Finset.Icc 1 b₀, extendDecay D_dec ^ (b₀ - b) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * (lamInit : ℝ) * ∑ k ∈ Finset.range b₀, extendDecay D_dec ^ k := by rw [hbij]
    _ ≤ 2 * (lamInit : ℝ) * (D_dec : ℝ) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * (D_dec : ℝ) * (lamInit : ℝ) := by ring

/-- `ENNReal` union-bound geometric series across buckets `1 .. b₀` via `extendTo_union_geom_sum_le`. -/
theorem sum_bucket_exp_le {D_dec lam0 : ℕ} (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0)
    {δ : ℝ} (hδ : 0 < δ) (b₀ : ℕ) :
    let c := extendToScaleConst D_dec
    let δ' : ℝ := ((c - 1 : ℕ) : ℝ) + (c : ℝ) * δ
    ∑ b ∈ Finset.Icc 1 b₀,
        ENNReal.ofReal (Real.exp (-δ' * ((lam0 : ℝ) * extendGamma D_dec ^ (b - 1) / 1800))) ≤
      ENNReal.ofReal (Real.exp (-δ * ((lam0 : ℝ) / 200))) := by
  intro c δ'
  have hsum_eq :
      ∑ b ∈ Finset.Icc 1 b₀,
          ENNReal.ofReal (Real.exp (-δ' * ((lam0 : ℝ) * extendGamma D_dec ^ (b - 1) / 1800))) =
        ENNReal.ofReal (∑ i ∈ Finset.range b₀,
          Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / 1800))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
    · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro b _; congr 2; ring
  rw [hsum_eq]
  have hreal := extendTo_union_geom_sum_le hD h0 hδ b₀
  have hrew : -δ * ((lam0 : ℝ) / 200) = -(δ * (lam0 : ℝ) / 200) := by ring
  rw [hrew]
  exact ENNReal.ofReal_le_ofReal hreal

end Vizing.ExtendProg
