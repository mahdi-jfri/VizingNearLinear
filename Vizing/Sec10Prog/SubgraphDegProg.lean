module

public import Vizing.Sec10Prog.SubgraphColor
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Std.Adjacency

/-!
# Computing subgraph maximum degree in `O(m' + 1)` time (`subMaxDegProg`)

Provides `subMaxDegProg (edges, sub, m', deg)`: computes `multiMaxDegree (subgraphEdges es sub)`
using a reusable zeroed vertex-indexed array `deg[0..n-1]` in `O(m' + 1)` deterministic time with
no scan of `V`, restoring `deg` to all zeros on exit, proved under `MeetsPriv` (uniformly over
every private dictionary region `isPriv`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Prefix degree-array model -/

/-- Prefix degree array `deg[v] = multiDegree (subgraphEdges es (sub.take i)) v` for `v < n`. -/
def subDegList {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i : ℕ) : List ℕ :=
  List.ofFn fun v : Fin n => multiDegree (subgraphEdges es (sub.take i)) v

@[simp, sep_len]
theorem length_subDegList {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i : ℕ) :
    (subDegList es sub i).length = n := by
  simp [subDegList]

theorem subDegList_zero {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) :
    subDegList es sub 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp [subDegList, multiDegree_nil]

theorem subDegList_getElem {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i j : ℕ)
    (hj : j < n) :
    (subDegList es sub i)[j]'(by simp [hj]) =
      multiDegree (subgraphEdges es (sub.take i)) ⟨j, hj⟩ := by
  simp [subDegList]

theorem subDegList_step {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) {i : ℕ} (hi : i < sub.length) :
    let e := es[sub[i]]'(hsub _ (List.getElem_mem hi))
    let u := e.1.val
    let v := e.2.val
    let d := subDegList es sub i
    let du := d[u]'(by simp [d, u, e.1.isLt]) + 1
    let d1 := d.set u du
    let dv := d1[v]'(by simp [d1, d, v, e.2.isLt]) + 1
    d1.set v dv = subDegList es sub (i + 1) ∧
    max (max (multiMaxDegree (subgraphEdges es (sub.take i))) du) dv =
      multiMaxDegree (subgraphEdges es (sub.take (i + 1))) := by
  intro e u v d du d1 dv
  have he_lt : sub[i] < es.length := hsub _ (List.getElem_mem hi)
  have hne : e.1 ≠ e.2 := hl e (List.getElem_mem he_lt)
  have hne_val : u ≠ v := fun h => hne (Fin.ext h)
  have htake : sub.take (i + 1) = sub.take i ++ [sub[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have hsg : subgraphEdges es (sub.take (i + 1)) = subgraphEdges es (sub.take i) ++ [e] := by
    rw [htake, subgraphEdges_append, subgraphEdges_cons_of_lt he_lt, subgraphEdges_nil]
  have hdeg_step : ∀ x : Fin n,
      multiDegree (subgraphEdges es (sub.take (i + 1))) x =
        multiDegree (subgraphEdges es (sub.take i)) x +
          (if e.1 = x ∨ e.2 = x then 1 else 0) := fun x => by
    rw [hsg, multiDegree_append, multiDegree_cons, multiDegree_nil]
    omega
  have hdu_eq : du = multiDegree (subgraphEdges es (sub.take i)) e.1 + 1 := by
    simp [du, d, u, subDegList]
  have hdv_eq : dv = multiDegree (subgraphEdges es (sub.take i)) e.2 + 1 := by
    have : d1[v]'(by simp [d1, d, v, e.2.isLt]) = d[v]'(by simp [d, v, e.2.isLt]) :=
      List.getElem_set_ne hne_val _
    simp [dv, this, d, v, subDegList]
  constructor
  · refine List.ext_getElem (by simp [d1, d]) fun j hj _ => ?_
    have hj_n : j < n := by simpa [d1, d] using hj
    rw [subDegList_getElem es sub (i + 1) j hj_n, hdeg_step ⟨j, hj_n⟩]
    by_cases hv : v = j
    · simp only [List.getElem_set, hv, ↓reduceIte, hdv_eq]
      have h2 : e.2 = ⟨j, hj_n⟩ := Fin.ext hv
      simp only [h2, or_true, ↓reduceIte]
    · rw [List.getElem_set_ne hv]
      by_cases hu : u = j
      · dsimp only [d1]
        simp only [List.getElem_set, hu, ↓reduceIte, hdu_eq]
        have h1 : e.1 = ⟨j, hj_n⟩ := Fin.ext hu
        simp only [h1, true_or, ↓reduceIte]
      · dsimp only [d1]
        rw [List.getElem_set_ne hu, subDegList_getElem es sub i j hj_n]
        have h1 : ¬ (e.1 = ⟨j, hj_n⟩) := fun h => hu (congrArg Fin.val h)
        have h2 : ¬ (e.2 = ⟨j, hj_n⟩) := fun h => hv (congrArg Fin.val h)
        simp [h1, h2]
  · apply Nat.le_antisymm
    · rw [max_le_iff, max_le_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [multiMaxDegree_le_iff]
        intro x
        have hx := multiDegree_le_multiMaxDegree (subgraphEdges es (sub.take (i + 1))) x
        rw [hdeg_step x] at hx
        omega
      · have hx := multiDegree_le_multiMaxDegree (subgraphEdges es (sub.take (i + 1))) e.1
        rw [hdeg_step e.1] at hx
        simp only [true_or, ↓reduceIte] at hx
        omega
      · have hx := multiDegree_le_multiMaxDegree (subgraphEdges es (sub.take (i + 1))) e.2
        rw [hdeg_step e.2] at hx
        simp only [or_true, ↓reduceIte] at hx
        omega
    · rw [multiMaxDegree_le_iff]
      intro x
      rw [hdeg_step x]
      by_cases hx1 : e.1 = x
      · subst hx1; simp only [true_or, ↓reduceIte]; omega
      · by_cases hx2 : e.2 = x
        · subst hx2; simp only [or_true, ↓reduceIte]; omega
        · simp only [hx1, hx2, or_self, ↓reduceIte, Nat.add_zero]
          have := multiDegree_le_multiMaxDegree (subgraphEdges es (sub.take i)) x
          omega

/-- Clear the degree entries touched by `sub.take i`. -/
def clearDegPrefix {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (deg₀ : List ℕ) : ℕ → List ℕ
  | 0 => deg₀
  | i + 1 =>
    let d := clearDegPrefix es sub deg₀ i
    match sub[i]? with
    | some idx =>
      match es[idx]? with
      | some e => (d.set e.1.val 0).set e.2.val 0
      | none => d
    | none => d

@[simp, sep_len]
theorem length_clearDegPrefix {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (deg₀ : List ℕ) (i : ℕ) : (clearDegPrefix es sub deg₀ i).length = deg₀.length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [clearDegPrefix]
    cases sub[i]? with
    | none => exact ih
    | some idx =>
      dsimp only
      cases es[idx]? with
      | none => exact ih
      | some e => simp [ih]

private theorem clearDegPrefix_getElem_zero {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (deg₀ : List ℕ) (hlen : deg₀.length = n) :
    ∀ (i : ℕ) (hi : i ≤ sub.length) (v : Fin n),
      (deg₀[v.val]'(by omega) = 0 ∨
        ∃ k, ∃ hk : k < i,
          let e := es[sub[k]'(by omega)]'(hsub _ (List.getElem_mem (by omega)));
          e.1 = v ∨ e.2 = v) →
      (clearDegPrefix es sub deg₀ i)[v.val]'(by simp [hlen]) = 0 := by
  intro i
  induction i with
  | zero =>
    intro _ v hv
    rcases hv with h0 | ⟨k, hk, _⟩
    · exact h0
    · omega
  | succ i ih =>
    intro hi v hv
    have hi_lt : i < sub.length := by omega
    have he_lt : sub[i] < es.length := hsub _ (List.getElem_mem hi_lt)
    set e := es[sub[i]]'he_lt
    have hstep : clearDegPrefix es sub deg₀ (i + 1) =
        ((clearDegPrefix es sub deg₀ i).set e.1.val 0).set e.2.val 0 := by
      simp [clearDegPrefix, hi_lt, he_lt, e]
    simp only [hstep]
    by_cases hv2 : e.2.val = v.val
    · simp [hv2]
    · rw [List.getElem_set_ne hv2]
      by_cases hv1 : e.1.val = v.val
      · simp [hv1]
      · rw [List.getElem_set_ne hv1]
        apply ih (by omega) v
        rcases hv with h0 | ⟨k, hk, hmem⟩
        · exact Or.inl h0
        · by_cases hki : k = i
          · subst hki
            rcases hmem with h1 | h2
            · exact absurd (congrArg Fin.val h1) hv1
            · exact absurd (congrArg Fin.val h2) hv2
          · exact Or.inr ⟨k, by omega, hmem⟩

theorem clearDegPrefix_end_eq_replicate {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) :
    clearDegPrefix es sub (subDegList es sub sub.length) sub.length = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hj_n : j < n := by simpa using hj
  rw [List.getElem_replicate]
  apply clearDegPrefix_getElem_zero hsub (subDegList es sub sub.length) (by simp)
    sub.length le_rfl ⟨j, hj_n⟩
  by_cases h0 : multiDegree (subgraphEdges es sub) ⟨j, hj_n⟩ = 0
  · left
    rw [subDegList_getElem, List.take_length]
    exact h0
  · right
    have hpos : 0 < (subgraphEdges es sub).countP (fun e => decide (e.1 = ⟨j, hj_n⟩ ∨ e.2 = ⟨j, hj_n⟩)) :=
      Nat.pos_of_ne_zero h0
    rw [List.countP_pos_iff] at hpos
    obtain ⟨e, he_mem, he_pred⟩ := hpos
    rw [List.mem_iff_getElem] at he_mem
    obtain ⟨k, hk, rfl⟩ := he_mem
    have hk_sub : k < sub.length := by rwa [subgraphEdges_length hsub] at hk
    refine ⟨k, hk_sub, ?_⟩
    rw [subgraphEdges_getElem hsub hk_sub] at he_pred
    simpa [decide_eq_true_eq] using he_pred

/-! ### WordRAM procedure `subMaxDegProg` -/

/-- Compute `multiMaxDegree (subgraphEdges es sub)` in `O(m' + 1)` time using a zeroed vertex
array `deg[0..n-1]`, restoring `deg` to all zeros without scanning `0..n-1`. -/
wram_def subMaxDegProg (edges, sub, m', deg) {
  mx := 0
  for i in 0 .. m' {
    e := mem[sub + i]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    du := mem[deg + u] + 1
    mem[deg + u] := du
    if mx < du {
      mx := du
    } else {
      skip
    }
    dv := mem[deg + v] + 1
    mem[deg + v] := dv
    if mx < dv {
      mx := dv
    } else {
      skip
    }
  }
  for i in 0 .. m' {
    e := mem[sub + i]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    mem[deg + u] := 0
    mem[deg + v] := 0
  }
  return mx
}

/-- Specification of `subMaxDegProg`: returns `multiMaxDegree (subgraphEdges es sub)` and
restores `deg[0..n-1]` to all zeros. -/
def subMaxDegSpec (w : ℕ) : Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ) where
  pre := fun ⟨n, es, sub⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (degP : ℕ),
      ⌜args = [eP, sP, sub.length, degP] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list degP (List.replicate n 0)
  post := fun ⟨n, es, sub⟩ args r =>
    ⨆ (eP : ℕ) (sP : ℕ) (degP : ℕ),
      ⌜args = [eP, sP, sub.length, degP] ∧
        r = multiMaxDegree (subgraphEdges es sub)⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list degP (List.replicate n 0)

/-- Explicit linear cost bound for `subMaxDegProg`. -/
def subMaxDegCost (m' : ℕ) : ℕ := 180 * m' + 40

theorem subMaxDegProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some subMaxDegProg) :
    MeetsPriv w p f ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length) := by
  intro isPriv
  sep_enter ⟨n, es, sub⟩ with hl hsub hw1
  have hcost : subMaxDegCost sub.length = 180 * sub.length + 40 := rfl
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  sep_apply (congrArg (Assn.list degP) (subDegList_zero es sub)).symm
  sep_step
  -- Loop 1: accumulate degrees and track maximum
  have hmx0 : multiMaxDegree (subgraphEdges es (sub.take 0)) = 0 :=
    (multiMaxDegree_eq_zero_iff _).mpr rfl
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[eP, sP, sub.length, degP, multiMaxDegree (subgraphEdges es (sub.take i)),
        i, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2], (),
       i ≤ sub.length,
       110 * (sub.length - i) + 60 * sub.length + 20,
       [Assn.list eP (edgeCells (toNatEdges es)),
        Assn.list sP sub,
        Assn.list degP (subDegList es sub i)]⟩) with ⟨te, tu, tv, tdu, tdv⟩
  · have hi : i < sub.length := hhi
    have he_lt : sub[i] < es.length := hsub _ (List.getElem_mem hi)
    have hstep := subDegList_step hl hsub hi
    have hu_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i]]'(by wr_omega) = (es[sub[i]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i] + 1]'(by wr_omega) = (es[sub[i]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[i]]).1.val < n := (es[sub[i]]).1.isLt
    have hv_lt : (es[sub[i]]).2.val < n := (es[sub[i]]).2.isLt
    have hdu_le : (subDegList es sub i)[(es[sub[i]]).1.val]'(by simp [hu_lt]) + 1 ≤ sub.length := by
      rw [subDegList_getElem es sub i _ hu_lt, Fin.eta]
      have hle : multiDegree (subgraphEdges es (sub.take i)) (es[sub[i]]).1 ≤ (sub.take i).length := by
        rw [← subgraphEdges_length (fun x hx => hsub x (List.mem_of_mem_take hx))]
        exact List.countP_le_length
      have htl : (sub.take i).length = i := List.length_take_of_le (by wr_omega)
      rw [htl] at hle
      wr_omega
    have hdv_le : ((subDegList es sub i).set (es[sub[i]]).1.val
          ((subDegList es sub i)[(es[sub[i]]).1.val]'(by simp [hu_lt]) + 1))[(es[sub[i]]).2.val]'(by simp [hv_lt]) + 1 ≤
          sub.length := by
      have hne : (es[sub[i]]).1.val ≠ (es[sub[i]]).2.val := fun h =>
        hl _ (List.getElem_mem he_lt) (Fin.ext h)
      rw [List.getElem_set_ne hne, subDegList_getElem es sub i _ hv_lt, Fin.eta]
      have hle : multiDegree (subgraphEdges es (sub.take i)) (es[sub[i]]).2 ≤ (sub.take i).length := by
        rw [← subgraphEdges_length (fun x hx => hsub x (List.mem_of_mem_take hx))]
        exact List.countP_le_length
      have htl : (sub.take i).length = i := List.length_take_of_le (by wr_omega)
      rw [htl] at hle
      wr_omega
    sep_words
    sep_step; sep_step; sep_step
    have hu_val : u = (es[sub[i]]).1.val := by rw [hu, ← hu_eq]
    have hv_val : v = (es[sub[i]]).2.val := by rw [hv, ← hv_eq]
    subst hu_val; subst hv_val
    sep_step; sep_step
    subst hdu
    sep_run
    all_goals
      (try subst hdv)
      exact hstep.1
  · -- Loop 2: clear touched entries of `deg` back to 0
    have hmx_eq : multiMaxDegree (subgraphEdges es (sub.take sub.length)) =
        multiMaxDegree (subgraphEdges es sub) := by
      rw [List.take_length]
    sep_for (fun i (t : ℕ × ℕ × ℕ) =>
        ⟨[eP, sP, sub.length, degP, multiMaxDegree (subgraphEdges es (sub.take sub.length)),
          i, t.1, t.2.1, t.2.2, tdu, tdv], (),
         i ≤ sub.length,
         50 * (sub.length - i) + 5,
         [Assn.list eP (edgeCells (toNatEdges es)),
          Assn.list sP sub,
          Assn.list degP (clearDegPrefix es sub (subDegList es sub sub.length) i)]⟩) with ⟨ce, cu, cv⟩
    · have hi : i < sub.length := hhi
      have he_lt : sub[i] < es.length := hsub _ (List.getElem_mem hi)
      have hu_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i]]'(by wr_omega) = (es[sub[i]]).1.val := by
        rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
      have hv_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i] + 1]'(by wr_omega) = (es[sub[i]]).2.val := by
        rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
      have hu_lt : (es[sub[i]]).1.val < n := (es[sub[i]]).1.isLt
      have hv_lt : (es[sub[i]]).2.val < n := (es[sub[i]]).2.isLt
      have hclr_step : ((clearDegPrefix es sub (subDegList es sub sub.length) i).set
            (es[sub[i]]).1.val 0).set (es[sub[i]]).2.val 0 =
          clearDegPrefix es sub (subDegList es sub sub.length) (i + 1) := by
        simp [clearDegPrefix, hi, he_lt]
      sep_step; sep_step; sep_step
      have hu_val : u = (es[sub[i]]).1.val := by rw [hu, ← hu_eq]
      have hv_val : v = (es[sub[i]]).2.val := by rw [hv, ← hv_eq]
      subst hu_val; subst hv_val
      sep_run
    · sep_apply (congrArg (Assn.list degP) (clearDegPrefix_end_eq_replicate hsub))
      sep_run

theorem subMaxDegProg_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some subMaxDegProg) :
    MeetsPrivO w p f (subMaxDegSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (subMaxDegProg_meetsPriv hp)
    ⟨180, fun _ => by simp only [subMaxDegCost]; wr_omega⟩

end Vizing
