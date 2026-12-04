module

public import Vizing.Sec10Prog.SubgraphColor
import Vizing.Final.EulerHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure models for `Euler-Color` base case and combine / uncolor / relabel

This file provides the pure list-level functional models and correctness proofs for:

* **Base case (`Δ(H) ≤ 2`):** greedy coloring `baseCaseRun` using at most 3 colors `{1, 2, 3}`
  (and color `1` alone when `Δ(H) = 1`), storing at most one previously used color per vertex in
  a zero-initialized array `used`, followed by `baseCaseClearRun` restoring `used` to zeros.
  Works uniformly for both simple graphs (`Δ + 1` colors) and loopless multigraphs (`Δ + μ`
  colors).
* **Combine, uncolor, and relabel:**
  - `shiftSub2Run`: shifts positive colors on `sub₂` by `κ₁`, matching `combineColorings`.
  - `countClassesRun`: counts sizes of color classes `1 .. K` on `sub`.
  - `findMinClassRun` and `markDropsRun`: repeatedly selects `s` unmarked color classes of
    minimum size, proving the averaging bound `K * ∑_{c ∈ D} cnt[c] ≤ s * m'`.
  - `relabelRun`: maps dropped classes to `0` and kept classes bijectively to `1 .. K - s`.
  - `applyRemapRun`: applies `remap` to `col[e]` for `e ∈ sub` and counts uncolored edges,
    yielding a proper partial `(K - s)`-edge coloring of `H` with `AgreeOutsideSub sub col col'`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Vizing

/-! ### Base case (`Δ(H) ≤ 2`) greedy coloring model -/

/-- Pick the smallest color in `{1, 2, 3}` different from `cu` and `cv`. -/
def pickBaseColor (cu cv : ℕ) : ℕ :=
  if cu ≠ 1 ∧ cv ≠ 1 then 1
  else if cu ≠ 2 ∧ cv ≠ 2 then 2
  else 3

theorem pickBaseColor_pos (cu cv : ℕ) : 1 ≤ pickBaseColor cu cv := by
  unfold pickBaseColor; split_ifs <;> omega

theorem pickBaseColor_le_three (cu cv : ℕ) : pickBaseColor cu cv ≤ 3 := by
  unfold pickBaseColor; split_ifs <;> omega

theorem pickBaseColor_ne_left (cu cv : ℕ) : pickBaseColor cu cv ≠ cu := by
  unfold pickBaseColor; split_ifs <;> omega

theorem pickBaseColor_ne_right (cu cv : ℕ) : pickBaseColor cu cv ≠ cv := by
  unfold pickBaseColor; split_ifs <;> omega

theorem pickBaseColor_zero_zero : pickBaseColor 0 0 = 1 := by
  unfold pickBaseColor; simp

/-- One step of the base-case greedy coloring pass on global edge index `e`. -/
def baseCaseStep {n : ℕ} (es : List (Fin n × Fin n)) (st : List ℕ × List ℕ) (e : ℕ) :
    List ℕ × List ℕ :=
  match es[e]? with
  | some (u, v) =>
      let c := pickBaseColor (st.2.getD u.val 0) (st.2.getD v.val 0)
      (st.1.set e c, (st.2.set u.val c).set v.val c)
  | none => st

/-- Pass 1 of the base-case coloring: color every edge in `sub` greedily using `used`. -/
def baseCaseRun {n : ℕ} (es : List (Fin n × Fin n)) (col used : List ℕ) (sub : List ℕ) :
    List ℕ × List ℕ :=
  sub.foldl (baseCaseStep es) (col, used)

/-- One step of clearing `used` on the endpoints of global edge index `e`. -/
def baseCaseClearStep {n : ℕ} (es : List (Fin n × Fin n)) (used : List ℕ) (e : ℕ) : List ℕ :=
  match es[e]? with
  | some (u, v) => (used.set u.val 0).set v.val 0
  | none => used

/-- Pass 2 of the base-case coloring: clear `used[u] := 0`, `used[v] := 0` for `e ∈ sub`. -/
def baseCaseClearRun {n : ℕ} (es : List (Fin n × Fin n)) (used : List ℕ) (sub : List ℕ) :
    List ℕ :=
  sub.foldl (baseCaseClearStep es) used

theorem baseCaseRun_take_succ {n : ℕ} (es : List (Fin n × Fin n)) (col used sub : List ℕ)
    {i : ℕ} (hi : i < sub.length) :
    baseCaseRun es col used (sub.take (i + 1)) =
      baseCaseStep es (baseCaseRun es col used (sub.take i)) sub[i] := by
  unfold baseCaseRun
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem baseCaseClearRun_take_succ {n : ℕ} (es : List (Fin n × Fin n)) (used sub : List ℕ)
    {i : ℕ} (hi : i < sub.length) :
    baseCaseClearRun es used (sub.take (i + 1)) =
      baseCaseClearStep es (baseCaseClearRun es used (sub.take i)) sub[i] := by
  unfold baseCaseClearRun
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem baseCaseRun_lengths {n : ℕ} (es : List (Fin n × Fin n)) (col used sub : List ℕ) :
    (baseCaseRun es col used sub).1.length = col.length ∧
    (baseCaseRun es col used sub).2.length = used.length := by
  unfold baseCaseRun
  induction sub generalizing col used with
  | nil => exact ⟨rfl, rfl⟩
  | cons e rest ih =>
      simp only [List.foldl_cons]
      have hstep : (baseCaseStep es (col, used) e).1.length = col.length ∧
          (baseCaseStep es (col, used) e).2.length = used.length := by
        unfold baseCaseStep
        cases es[e]? with
        | none => exact ⟨rfl, rfl⟩
        | some p => simp
      rcases ih (baseCaseStep es (col, used) e).1 (baseCaseStep es (col, used) e).2 with ⟨h1, h2⟩
      exact ⟨h1.trans hstep.1, h2.trans hstep.2⟩

theorem baseCaseClearRun_length {n : ℕ} (es : List (Fin n × Fin n)) (used sub : List ℕ) :
    (baseCaseClearRun es used sub).length = used.length := by
  unfold baseCaseClearRun
  induction sub generalizing used with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.foldl_cons]
      have hstep : (baseCaseClearStep es used e).length = used.length := by
        unfold baseCaseClearStep
        cases es[e]? with
        | none => rfl
        | some p => simp
      exact (ih _).trans hstep

theorem baseCaseRun_agreeOutside {n : ℕ} (es : List (Fin n × Fin n)) (col used sub : List ℕ) :
    AgreeOutsideSub sub col (baseCaseRun es col used sub).1 := by
  refine ⟨(baseCaseRun_lengths es col used sub).1.symm, ?_⟩
  unfold baseCaseRun
  induction sub generalizing col used with
  | nil => intro j _ _; rfl
  | cons e rest ih =>
      simp only [List.foldl_cons]
      intro j hj hnot
      have hj_ne : j ≠ e := fun h => hnot (by simp [h])
      have hj_rest : j ∉ rest := fun h => hnot (by simp [h])
      have hstep_len : (baseCaseStep es (col, used) e).1.length = col.length := by
        unfold baseCaseStep; cases es[e]? <;> simp
      rw [← ih (baseCaseStep es (col, used) e).1 (baseCaseStep es (col, used) e).2 j (by omega) hj_rest]
      unfold baseCaseStep
      cases es[e]? with
      | none => rfl
      | some p =>
          dsimp only
          rw [List.getD_eq_getElem col 0 hj, List.getD_eq_getElem (col.set e _) 0 (by simp [hj]),
            List.getElem_set_ne hj_ne.symm]

private theorem baseCaseRun_used_nonzero_mem {n : ℕ} (es : List (Fin n × Fin n))
    (col used sub : List ℕ) (hu_len : used.length = n)
    (hinit : ∀ v : Fin n, used.getD v.val 0 ≠ 0 → ∃ e ∈ sub, e < es.length ∧
      ((es[e]?).map Prod.fst = some v ∨ (es[e]?).map Prod.snd = some v)) :
    ∀ v : Fin n, (baseCaseRun es col used sub).2.getD v.val 0 ≠ 0 →
      ∃ e ∈ sub, ∃ he : e < es.length, (es[e]).1 = v ∨ (es[e]).2 = v := by
  -- Prove stronger version tracking an accumulator set `seen`.
  have hgen : ∀ (l : List ℕ) (c u : List ℕ), u.length = n →
      ∀ v : Fin n, (l.foldl (baseCaseStep es) (c, u)).2.getD v.val 0 ≠ 0 →
        u.getD v.val 0 ≠ 0 ∨ ∃ e ∈ l, ∃ he : e < es.length, (es[e]).1 = v ∨ (es[e]).2 = v := by
    intro l
    induction l with
    | nil => intro c u _ v hv; exact Or.inl hv
    | cons e rest ih =>
        intro c u hulen v hv
        simp only [List.foldl_cons] at hv
        have hstep_len : (baseCaseStep es (c, u) e).2.length = n := by
          unfold baseCaseStep; cases es[e]? <;> simp [hulen]
        rcases ih _ _ hstep_len v hv with hst | ⟨e', he', he'lt, hinc⟩
        · unfold baseCaseStep at hst
          cases hopt : es[e]? with
          | none => rw [hopt] at hst; exact Or.inl hst
          | some p =>
              rw [hopt] at hst
              dsimp only at hst
              have he_lt : e < es.length := by
                by_contra hge
                rw [List.getElem?_eq_none (by omega)] at hopt
                cases hopt
              have hp_eq : es[e] = p := Option.some.inj ((List.getElem?_eq_getElem he_lt).symm.trans hopt)
              by_cases hv2 : p.2 = v
              · exact Or.inr ⟨e, List.mem_cons_self, he_lt, Or.inr (by rw [hp_eq, hv2])⟩
              · by_cases hv1 : p.1 = v
                · exact Or.inr ⟨e, List.mem_cons_self, he_lt, Or.inl (by rw [hp_eq, hv1])⟩
                · left
                  have hne2 : p.2.val ≠ v.val := fun h => hv2 (Fin.ext h)
                  have hne1 : p.1.val ≠ v.val := fun h => hv1 (Fin.ext h)
                  rwa [List.getD_eq_getElem _ _ (by simp [hulen]),
                    List.getElem_set_ne hne2, List.getElem_set_ne hne1,
                    ← List.getD_eq_getElem _ _ (by simp [hulen])] at hst
        · exact Or.inr ⟨e', List.mem_cons_of_mem e he', he'lt, hinc⟩
  intro v hv
  rcases hgen sub col used hu_len v hv with h0 | h1
  · rcases hinit v h0 with ⟨e, he, helt, hinc⟩
    rw [List.getElem?_eq_getElem helt] at hinc
    simp only [Option.map_some, Option.some.injEq] at hinc
    exact ⟨e, he, helt, hinc⟩
  · exact h1

private theorem baseCaseClearRun_zero_of_mem {n : ℕ} (es : List (Fin n × Fin n))
    (used sub : List ℕ) (hulen : used.length = n) (v : Fin n) :
    (baseCaseClearRun es used sub).getD v.val 0 = 0 ↔
      used.getD v.val 0 = 0 ∨ ∃ e ∈ sub, ∃ he : e < es.length, (es[e]).1 = v ∨ (es[e]).2 = v := by
  unfold baseCaseClearRun
  induction sub generalizing used with
  | nil => simp
  | cons e rest ih =>
      simp only [List.foldl_cons]
      have hstep_len : (baseCaseClearStep es used e).length = n := by
        unfold baseCaseClearStep; cases es[e]? <;> simp [hulen]
      rw [ih _ hstep_len]
      have hstep_z : (baseCaseClearStep es used e).getD v.val 0 = 0 ↔
          used.getD v.val 0 = 0 ∨ ∃ he : e < es.length, (es[e]).1 = v ∨ (es[e]).2 = v := by
        unfold baseCaseClearStep
        cases hopt : es[e]? with
        | none =>
            have hge : ¬ e < es.length := fun h => by
              rw [List.getElem?_eq_getElem h] at hopt; cases hopt
            simp [hge]
        | some p =>
            have he_lt : e < es.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hopt; cases hopt
            have hp_eq : es[e] = p := Option.some.inj ((List.getElem?_eq_getElem he_lt).symm.trans hopt)
            rw [List.getD_eq_getElem _ _ (by simp [hulen])]
            by_cases hv2 : p.2.val = v.val
            · simp [he_lt, hp_eq, Fin.ext hv2]
            · by_cases hv1 : p.1.val = v.val
              · simp [hv2, he_lt, hp_eq, Fin.ext hv1]
              · rw [List.getElem_set_ne hv2, List.getElem_set_ne hv1,
                  ← List.getD_eq_getElem _ _ (by omega)]
                constructor
                · intro h; exact Or.inl h
                · rintro (h | ⟨_, h1 | h2⟩)
                  · exact h
                  · exact absurd (by rw [← hp_eq, h1]) hv1
                  · exact absurd (by rw [← hp_eq, h2]) hv2
      rw [hstep_z]
      constructor
      · rintro ((h0 | ⟨he, hinc⟩) | ⟨e', he', he'lt, hinc⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨e, List.mem_cons_self, he, hinc⟩
        · exact Or.inr ⟨e', List.mem_cons_of_mem e he', he'lt, hinc⟩
      · rintro (h0 | ⟨e', he', he'lt, hinc⟩)
        · exact Or.inl (Or.inl h0)
        · rcases List.mem_cons.mp he' with rfl | hmem
          · exact Or.inl (Or.inr ⟨he'lt, hinc⟩)
          · exact Or.inr ⟨e', hmem, he'lt, hinc⟩

theorem baseCaseClearRun_eq_replicate_zero {n : ℕ} (es : List (Fin n × Fin n))
    (col sub : List ℕ) :
    baseCaseClearRun es (baseCaseRun es col (List.replicate n 0) sub).2 sub =
      List.replicate n 0 := by
  have hlen1 : (baseCaseRun es col (List.replicate n 0) sub).2.length = n := by
    rw [(baseCaseRun_lengths es col (List.replicate n 0) sub).2, List.length_replicate]
  have hlen2 : (baseCaseClearRun es (baseCaseRun es col (List.replicate n 0) sub).2 sub).length = n := by
    rw [baseCaseClearRun_length, hlen1]
  apply List.ext_getElem (by rw [hlen2, List.length_replicate])
  intro i hi _
  rw [List.getElem_replicate, ← List.getD_eq_getElem _ 0 hi]
  rw [baseCaseClearRun_zero_of_mem es _ sub hlen1 ⟨i, by omega⟩]
  by_cases h0 : (baseCaseRun es col (List.replicate n 0) sub).2.getD i 0 = 0
  · exact Or.inl h0
  · refine Or.inr (baseCaseRun_used_nonzero_mem es col (List.replicate n 0) sub
      (List.length_replicate) (fun v hv => by simp at hv) ⟨i, by omega⟩ h0)

/-- Correctness of `baseCaseRun` on any loopless subgraph `H = subEdgeGraph es hloop sub` with
`H.maxDeg ≤ 2`: every edge `e ∈ sub` receives a color in `{1, ..., H.maxDeg + 1}` (color `1`
when `H.maxDeg = 1`), and adjacent edges receive distinct colors. -/
theorem baseCaseRun_coloring {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) {sub col : List ℕ}
    (hsub : ∀ e ∈ sub, e < es.length) (hnodup : sub.Nodup) (hcol : col.length = es.length)
    (hdeg : (subEdgeGraph es hloop sub).maxDeg ≤ 2) :
    let H := subEdgeGraph es hloop sub
    let col' := (baseCaseRun es col (List.replicate n 0) sub).1
    let χ := colOfList es.length col'
    (∀ e ∈ sub, 1 ≤ col'.getD e 0 ∧ col'.getD e 0 ≤ H.maxDeg + 1) ∧
    H.IsFullColoring (H.maxDeg + 1) χ ∧
    (H.uncolored χ).card = 0 := by
  intro H col' χ
  -- Helper: track the prefix invariant for `t ≤ sub.length`.
  -- At prefix `sub.take t`:
  -- 1. Every `e ∈ sub.take t` has `1 ≤ c_t[e] ≤ H.maxDeg + 1`.
  -- 2. For any distinct `e₁, e₂ ∈ sub.take t` sharing an endpoint, `c_t[e₁] ≠ c_t[e₂]`.
  -- 3. For any vertex `v`, if some `e ∈ sub.take t` is incident to `v`, then `u_t[v]` equals
  --    `c_t[e]` for the LAST such `e` in `sub.take t`; otherwise `u_t[v] = 0`.
  have hinv : ∀ t (ht : t ≤ sub.length),
      let st := baseCaseRun es col (List.replicate n 0) (sub.take t)
      st.1.length = es.length ∧ st.2.length = n ∧
      (∀ i (hi : i < t),
        1 ≤ st.1.getD (sub[i]'(by omega)) 0 ∧ st.1.getD (sub[i]'(by omega)) 0 ≤ H.maxDeg + 1) ∧
      (∀ i j (hi : i < t) (hj : j < t), i ≠ j →
        ((es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = (es[sub[j]'(by omega)]'(hsub _ (List.getElem_mem _))).1 ∨
         (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = (es[sub[j]'(by omega)]'(hsub _ (List.getElem_mem _))).2 ∨
         (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = (es[sub[j]'(by omega)]'(hsub _ (List.getElem_mem _))).1 ∨
         (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = (es[sub[j]'(by omega)]'(hsub _ (List.getElem_mem _))).2) →
        st.1.getD (sub[i]'(by omega)) 0 ≠ st.1.getD (sub[j]'(by omega)) 0) ∧
      (∀ v : Fin n,
        (∀ i (hi : i < t),
          (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 ≠ v ∧
          (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 ≠ v) →
        st.2.getD v.val 0 = 0) ∧
      (∀ i (hi : i < t) (v : Fin n),
        ((es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = v ∨
         (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = v) →
        (∀ k (hk : i < k) (hkt : k < t),
          (es[sub[k]'(by omega)]'(hsub _ (List.getElem_mem _))).1 ≠ v ∧
          (es[sub[k]'(by omega)]'(hsub _ (List.getElem_mem _))).2 ≠ v) →
        st.2.getD v.val 0 = st.1.getD (sub[i]'(by omega)) 0) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨by simpa [baseCaseRun] using hcol, by simp [baseCaseRun], ?_, ?_, ?_, ?_⟩
        · intro i hi; omega
        · intro i j hi; omega
        · intro v _; simp [baseCaseRun]
        · intro i hi; omega
    | succ t ih =>
        intro htle
        rcases ih (by omega) with ⟨hl1, hl2, hcol_rng, hprop, hused0, hused_last⟩
        set st := baseCaseRun es col (List.replicate n 0) (sub.take t)
        have ht_lt : t < sub.length := by omega
        set e := sub[t]
        have he_lt : e < es.length := hsub e (List.getElem_mem ht_lt)
        set u := (es[e]).1
        set v := (es[e]).2
        have huv : u ≠ v := hloop (es[e]) (List.getElem_mem he_lt)
        set c := pickBaseColor (st.2.getD u.val 0) (st.2.getD v.val 0)
        have hstep : baseCaseRun es col (List.replicate n 0) (sub.take (t + 1)) =
            (st.1.set e c, (st.2.set u.val c).set v.val c) := by
          rw [baseCaseRun_take_succ es col (List.replicate n 0) sub ht_lt]
          unfold baseCaseStep
          rw [List.getElem?_eq_getElem he_lt]
        -- Any index `i < t` has `sub[i] ≠ e` by `sub.Nodup`.
        have hne_prev : ∀ i (hi : i < t), sub[i]'(by omega) ≠ e := fun i hi heq => by
          have := (List.Nodup.getElem_inj_iff hnodup).1 heq
          omega
        -- Helper: for any vertex `w`, at most 1 edge in `sub.take t` can be incident to `w` if `e`
        -- is also incident to `w` (because `H.deg w ≤ H.maxDeg ≤ 2`).
        have hatmost_one : ∀ (w : Fin n), (u = w ∨ v = w) →
            ∀ i j (hi : i < t) (hj : j < t),
              ((es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = w ∨
               (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = w) →
              ((es[sub[j]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = w ∨
               (es[sub[j]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = w) → i = j := by
          intro w hw i j hi hj hwi hwj
          by_contra hij
          -- Three distinct edges `sub[i], sub[j], sub[t]` in `H.incident w` give `H.deg w ≥ 3`.
          let fi : Fin es.length := ⟨sub[i]'(by omega), hsub _ (List.getElem_mem _)⟩
          let fj : Fin es.length := ⟨sub[j]'(by omega), hsub _ (List.getElem_mem _)⟩
          let ft : Fin es.length := ⟨e, he_lt⟩
          have hfi_inc : fi ∈ H.incident w := by
            rw [EdgeGraph.mem_incident]
            refine ⟨(mem_subFinset_iff es sub fi).2 (List.getElem_mem _), ?_⟩
            simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, fi, Sym2.mem_iff, eq_comm] using hwi
          have hfj_inc : fj ∈ H.incident w := by
            rw [EdgeGraph.mem_incident]
            refine ⟨(mem_subFinset_iff es sub fj).2 (List.getElem_mem _), ?_⟩
            simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, fj, Sym2.mem_iff, eq_comm] using hwj
          have hft_inc : ft ∈ H.incident w := by
            rw [EdgeGraph.mem_incident]
            refine ⟨(mem_subFinset_iff es sub ft).2 (List.getElem_mem ht_lt), ?_⟩
            simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, ft, u, v, Sym2.mem_iff, eq_comm] using hw
          have hne_ij : fi ≠ fj := fun h => by
            have hv : sub[i]'(by omega) = sub[j]'(by omega) := congrArg Fin.val h
            exact hij ((List.Nodup.getElem_inj_iff hnodup).1 hv)
          have hne_it : fi ≠ ft := fun h => hne_prev i hi (congrArg Fin.val h)
          have hne_jt : fj ≠ ft := fun h => hne_prev j hj (congrArg Fin.val h)
          have hsub3 : ({fi, fj, ft} : Finset (Fin es.length)) ⊆ H.incident w := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({fi, fj, ft} : Finset (Fin es.length)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne_jt]
            · simp [hne_ij, hne_it]
          have hdeg_ge : 3 ≤ H.deg w := by
            unfold EdgeGraph.deg
            calc 3 = ({fi, fj, ft} : Finset (Fin es.length)).card := hcard3.symm
              _ ≤ (H.incident w).card := Finset.card_le_card hsub3
          have hdeg_le : H.deg w ≤ H.maxDeg := EdgeGraph.deg_le_maxDeg H w
          have hdeg_b : H.maxDeg ≤ 2 := hdeg
          omega
        -- Similarly, `H.deg u ≥ 1`, so `H.maxDeg ≥ 1`, and if `H.maxDeg = 1`, no previous edge
        -- touches `u` or `v`, so `c = 1`.
        have hdeg_u_pos : 1 ≤ H.deg u := by
          let ft : Fin es.length := ⟨e, he_lt⟩
          have hft_inc : ft ∈ H.incident u := by
            rw [EdgeGraph.mem_incident]
            refine ⟨(mem_subFinset_iff es sub ft).2 (List.getElem_mem ht_lt), ?_⟩
            simp [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, ft, u]
          exact Finset.card_pos.2 ⟨ft, hft_inc⟩
        have hΔ_pos : 1 ≤ H.maxDeg := le_trans hdeg_u_pos (EdgeGraph.deg_le_maxDeg H u)
        have hc_le_Δ1 : c ≤ H.maxDeg + 1 := by
          by_cases hΔ2 : H.maxDeg = 2
          · have := pickBaseColor_le_three (st.2.getD u.val 0) (st.2.getD v.val 0); omega
          · have hdeg_b : H.maxDeg ≤ 2 := hdeg
            have hΔ1 : H.maxDeg = 1 := by omega
            have hno_u : ∀ i (hi : i < t),
                let ei := sub[i]'(by omega)
                let hei : ei < es.length := hsub _ (List.getElem_mem _)
                (es[ei]).1 ≠ u ∧ (es[ei]).2 ≠ u := by
              intro i hi
              by_contra h
              have hinc : (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = u ∨
                  (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = u := by
                by_cases h1 : (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = u
                · exact Or.inl h1
                · right; by_contra h2; exact h ⟨h1, h2⟩
              let fi : Fin es.length := ⟨sub[i]'(by omega), hsub _ (List.getElem_mem _)⟩
              let ft : Fin es.length := ⟨e, he_lt⟩
              have hfi_inc : fi ∈ H.incident u := by
                rw [EdgeGraph.mem_incident]
                refine ⟨(mem_subFinset_iff es sub fi).2 (List.getElem_mem _), ?_⟩
                simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, fi, Sym2.mem_iff, eq_comm] using hinc
              have hft_inc : ft ∈ H.incident u := by
                rw [EdgeGraph.mem_incident]
                refine ⟨(mem_subFinset_iff es sub ft).2 (List.getElem_mem ht_lt), ?_⟩
                simp [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, ft, u]
              have hne : fi ≠ ft := fun heq => hne_prev i hi (congrArg Fin.val heq)
              have h2 : 2 ≤ H.deg u := by
                unfold EdgeGraph.deg
                calc 2 = ({fi, ft} : Finset (Fin es.length)).card := by
                      rw [Finset.card_pair hne]
                  _ ≤ (H.incident u).card := Finset.card_le_card (by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption)
              have := EdgeGraph.deg_le_maxDeg H u
              omega
            have hno_v : ∀ i (hi : i < t),
                let ei := sub[i]'(by omega)
                let hei : ei < es.length := hsub _ (List.getElem_mem _)
                (es[ei]).1 ≠ v ∧ (es[ei]).2 ≠ v := by
              intro i hi
              by_contra h
              have hinc : (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = v ∨
                  (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).2 = v := by
                by_cases h1 : (es[sub[i]'(by omega)]'(hsub _ (List.getElem_mem _))).1 = v
                · exact Or.inl h1
                · right; by_contra h2; exact h ⟨h1, h2⟩
              let fi : Fin es.length := ⟨sub[i]'(by omega), hsub _ (List.getElem_mem _)⟩
              let ft : Fin es.length := ⟨e, he_lt⟩
              have hfi_inc : fi ∈ H.incident v := by
                rw [EdgeGraph.mem_incident]
                refine ⟨(mem_subFinset_iff es sub fi).2 (List.getElem_mem _), ?_⟩
                simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, fi, Sym2.mem_iff, eq_comm] using hinc
              have hft_inc : ft ∈ H.incident v := by
                rw [EdgeGraph.mem_incident]
                refine ⟨(mem_subFinset_iff es sub ft).2 (List.getElem_mem ht_lt), ?_⟩
                simp [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, ft, v]
              have hne : fi ≠ ft := fun heq => hne_prev i hi (congrArg Fin.val heq)
              have h2 : 2 ≤ H.deg v := by
                unfold EdgeGraph.deg
                calc 2 = ({fi, ft} : Finset (Fin es.length)).card := by
                      rw [Finset.card_pair hne]
                  _ ≤ (H.incident v).card := Finset.card_le_card (by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption)
              have := EdgeGraph.deg_le_maxDeg H v
              omega
            have hu0 : st.2.getD u.val 0 = 0 := hused0 u hno_u
            have hv0 : st.2.getD v.val 0 = 0 := hused0 v hno_v
            have hc1 : c = 1 := by simp only [c, hu0, hv0, pickBaseColor_zero_zero]
            omega
        -- Helper to read `(st.1.set e c).getD j 0`.
        have hset_self : (st.1.set e c).getD e 0 = c := by
          rw [List.getD_eq_getElem _ _ (by simp [hl1, he_lt]), List.getElem_set_self]
        have hset_prev : ∀ i (hi : i < t),
            (st.1.set e c).getD (sub[i]'(by omega)) 0 = st.1.getD (sub[i]'(by omega)) 0 := by
          intro i hi
          have he_i : sub[i]'(by omega) < es.length := hsub _ (List.getElem_mem _)
          rw [List.getD_eq_getElem _ _ (by simp [hl1, he_i]),
            List.getElem_set_ne (hne_prev i hi).symm,
            ← List.getD_eq_getElem _ _ (by omega)]
        -- Now prove all 6 parts of the invariant at `t + 1`.
        dsimp only
        rw [hstep]
        dsimp only
        refine ⟨by simp [hl1], by simp [hl2], ?_, ?_, ?_, ?_⟩
        · -- Color range
          intro i hi
          by_cases hit : i = t
          · subst i
            rw [hset_self]
            exact ⟨pickBaseColor_pos _ _, hc_le_Δ1⟩
          · rw [hset_prev i (by omega)]
            exact hcol_rng i (by omega)
        · -- Properness
          intro i j hi hj hij hshare
          by_cases hit : i = t
          · subst i
            have hj_lt : j < t := by omega
            rw [hset_self, hset_prev j hj_lt]
            rcases hshare with h1 | h2 | h3 | h4
            · have hlast : st.2.getD u.val 0 = st.1.getD (sub[j]'(by omega)) 0 :=
                hused_last j hj_lt u (Or.inl h1.symm) (fun k hk hkt => by
                  constructor <;> intro heq
                  · exact absurd (hatmost_one u (Or.inl rfl) j k hj_lt hkt (Or.inl h1.symm) (Or.inl heq)) (by omega)
                  · exact absurd (hatmost_one u (Or.inl rfl) j k hj_lt hkt (Or.inl h1.symm) (Or.inr heq)) (by omega))
              rw [← hlast]; exact pickBaseColor_ne_left _ _
            · have hlast : st.2.getD u.val 0 = st.1.getD (sub[j]'(by omega)) 0 :=
                hused_last j hj_lt u (Or.inr h2.symm) (fun k hk hkt => by
                  constructor <;> intro heq
                  · exact absurd (hatmost_one u (Or.inl rfl) j k hj_lt hkt (Or.inr h2.symm) (Or.inl heq)) (by omega)
                  · exact absurd (hatmost_one u (Or.inl rfl) j k hj_lt hkt (Or.inr h2.symm) (Or.inr heq)) (by omega))
              rw [← hlast]; exact pickBaseColor_ne_left _ _
            · have hlast : st.2.getD v.val 0 = st.1.getD (sub[j]'(by omega)) 0 :=
                hused_last j hj_lt v (Or.inl h3.symm) (fun k hk hkt => by
                  constructor <;> intro heq
                  · exact absurd (hatmost_one v (Or.inr rfl) j k hj_lt hkt (Or.inl h3.symm) (Or.inl heq)) (by omega)
                  · exact absurd (hatmost_one v (Or.inr rfl) j k hj_lt hkt (Or.inl h3.symm) (Or.inr heq)) (by omega))
              rw [← hlast]; exact pickBaseColor_ne_right _ _
            · have hlast : st.2.getD v.val 0 = st.1.getD (sub[j]'(by omega)) 0 :=
                hused_last j hj_lt v (Or.inr h4.symm) (fun k hk hkt => by
                  constructor <;> intro heq
                  · exact absurd (hatmost_one v (Or.inr rfl) j k hj_lt hkt (Or.inr h4.symm) (Or.inl heq)) (by omega)
                  · exact absurd (hatmost_one v (Or.inr rfl) j k hj_lt hkt (Or.inr h4.symm) (Or.inr heq)) (by omega))
              rw [← hlast]; exact pickBaseColor_ne_right _ _
          · by_cases hjt : j = t
            · subst j
              have hi_lt : i < t := by omega
              rw [hset_self, hset_prev i hi_lt]
              symm
              rcases hshare with h1 | h2 | h3 | h4
              · have hlast : st.2.getD u.val 0 = st.1.getD (sub[i]'(by omega)) 0 :=
                  hused_last i hi_lt u (Or.inl h1) (fun k hk hkt => by
                    constructor <;> intro heq
                    · exact absurd (hatmost_one u (Or.inl rfl) i k hi_lt hkt (Or.inl h1) (Or.inl heq)) (by omega)
                    · exact absurd (hatmost_one u (Or.inl rfl) i k hi_lt hkt (Or.inl h1) (Or.inr heq)) (by omega))
                rw [← hlast]; exact pickBaseColor_ne_left _ _
              · have hlast : st.2.getD v.val 0 = st.1.getD (sub[i]'(by omega)) 0 :=
                  hused_last i hi_lt v (Or.inl h2) (fun k hk hkt => by
                    constructor <;> intro heq
                    · exact absurd (hatmost_one v (Or.inr rfl) i k hi_lt hkt (Or.inl h2) (Or.inl heq)) (by omega)
                    · exact absurd (hatmost_one v (Or.inr rfl) i k hi_lt hkt (Or.inl h2) (Or.inr heq)) (by omega))
                rw [← hlast]; exact pickBaseColor_ne_right _ _
              · have hlast : st.2.getD u.val 0 = st.1.getD (sub[i]'(by omega)) 0 :=
                  hused_last i hi_lt u (Or.inr h3) (fun k hk hkt => by
                    constructor <;> intro heq
                    · exact absurd (hatmost_one u (Or.inl rfl) i k hi_lt hkt (Or.inr h3) (Or.inl heq)) (by omega)
                    · exact absurd (hatmost_one u (Or.inl rfl) i k hi_lt hkt (Or.inr h3) (Or.inr heq)) (by omega))
                rw [← hlast]; exact pickBaseColor_ne_left _ _
              · have hlast : st.2.getD v.val 0 = st.1.getD (sub[i]'(by omega)) 0 :=
                  hused_last i hi_lt v (Or.inr h4) (fun k hk hkt => by
                    constructor <;> intro heq
                    · exact absurd (hatmost_one v (Or.inr rfl) i k hi_lt hkt (Or.inr h4) (Or.inl heq)) (by omega)
                    · exact absurd (hatmost_one v (Or.inr rfl) i k hi_lt hkt (Or.inr h4) (Or.inr heq)) (by omega))
                rw [← hlast]; exact pickBaseColor_ne_right _ _
            · rw [hset_prev i (by omega), hset_prev j (by omega)]
              exact hprop i j (by omega) (by omega) hij hshare
        · -- `used[w] = 0` if untouched
          intro w hno
          have hwt := hno t (by omega)
          have hwu : u.val ≠ w.val := fun h => hwt.1 (Fin.ext h)
          have hwv : v.val ≠ w.val := fun h => hwt.2 (Fin.ext h)
          rw [List.getD_eq_getElem _ _ (by simp [hl2]),
            List.getElem_set_ne hwv, List.getElem_set_ne hwu,
            ← List.getD_eq_getElem _ _ (by omega)]
          exact hused0 w (fun i hi => hno i (by omega))
        · -- `used[w]` tracks last incident edge
          intro i hi w hinc hlast
          by_cases hit : i = t
          · subst i
            rw [hset_self, List.getD_eq_getElem _ _ (by simp [hl2])]
            rcases hinc with hu_w | hv_w
            · rw [← hu_w, List.getElem_set_ne (fun h => huv (Fin.ext h.symm)), List.getElem_set_self]
            · rw [← hv_w, List.getElem_set_self]
          · have hi_lt : i < t := by omega
            have hwt := hlast t hi_lt (by omega)
            have hwu : u.val ≠ w.val := fun h => hwt.1 (Fin.ext h)
            have hwv : v.val ≠ w.val := fun h => hwt.2 (Fin.ext h)
            rw [hset_prev i hi_lt, List.getD_eq_getElem _ _ (by simp [hl2]),
              List.getElem_set_ne hwv, List.getElem_set_ne hwu,
              ← List.getD_eq_getElem _ _ (by omega)]
            exact hused_last i hi_lt w hinc (fun k hk hkt => hlast k hk (by omega))
  -- Apply `hinv` at `t = sub.length`.
  have hend := hinv sub.length le_rfl
  rw [List.take_length] at hend
  rcases hend with ⟨_, _, hcol_rng, hprop, _, _⟩
  have hmem_rng : ∀ e ∈ sub, 1 ≤ col'.getD e 0 ∧ col'.getD e 0 ≤ H.maxDeg + 1 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact hcol_rng i hi
  have hpartial : H.IsPartialColoring (H.maxDeg + 1) χ := by
    refine ⟨?_, ?_⟩
    · intro e he c hc
      have he_mem : e.val ∈ sub := (mem_subFinset_iff es sub e).1 he
      have hc_eq : col'.getD e.val 0 = c := ((colOfList_eq_some_iff).1 hc).1
      have hrng := hmem_rng e.val he_mem
      omega
    · intro e₁ he₁ e₂ he₂ hne ⟨v, hv₁_m, hv₂_m⟩ c hc₁ hc₂
      have he₁_sub : e₁.val ∈ sub := (mem_subFinset_iff es sub e₁).1 he₁
      have he₂_sub : e₂.val ∈ sub := (mem_subFinset_iff es sub e₂).1 he₂
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem he₁_sub
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he₂_sub
      have hij : i ≠ j := fun h => hne (Fin.ext (by
        have hsub_eq : sub[i] = sub[j] := by subst h; rfl
        rw [← hi_eq, ← hj_eq, hsub_eq]))
      have hv₁ : (es[sub[i]]'(hsub _ (List.getElem_mem hi))).1 = v ∨
          (es[sub[i]]'(hsub _ (List.getElem_mem hi))).2 = v := by
        have h1 : v = (es[e₁.val]'e₁.isLt).1 ∨ v = (es[e₁.val]'e₁.isLt).2 := by
          simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, Sym2.mem_iff] using hv₁_m
        rcases h1 with h1 | h1 <;> [left; right] <;> simp only [hi_eq, h1]
      have hv₂ : (es[sub[j]]'(hsub _ (List.getElem_mem hj))).1 = v ∨
          (es[sub[j]]'(hsub _ (List.getElem_mem hj))).2 = v := by
        have h2 : v = (es[e₂.val]'e₂.isLt).1 ∨ v = (es[e₂.val]'e₂.isLt).2 := by
          simpa [H, subEdgeGraph, EdgeGraph.ofEdgeList, EdgeGraph.restrict, Sym2.mem_iff] using hv₂_m
        rcases h2 with h2 | h2 <;> [left; right] <;> simp only [hj_eq, h2]
      have hshare : (es[sub[i]]'(hsub _ (List.getElem_mem hi))).1 = (es[sub[j]]'(hsub _ (List.getElem_mem hj))).1 ∨
          (es[sub[i]]'(hsub _ (List.getElem_mem hi))).1 = (es[sub[j]]'(hsub _ (List.getElem_mem hj))).2 ∨
          (es[sub[i]]'(hsub _ (List.getElem_mem hi))).2 = (es[sub[j]]'(hsub _ (List.getElem_mem hj))).1 ∨
          (es[sub[i]]'(hsub _ (List.getElem_mem hi))).2 = (es[sub[j]]'(hsub _ (List.getElem_mem hj))).2 := by
        rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (Or.inl (h1.trans h2.symm))
        · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
        · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
      have hdiff := hprop i j hi hj hij hshare
      have h1 := ((colOfList_eq_some_iff).1 hc₁).1
      have h2 := ((colOfList_eq_some_iff).1 hc₂).1
      rw [hi_eq] at hdiff
      rw [hj_eq] at hdiff
      exact hdiff (h1.trans h2.symm)
  have hall_col : ∀ e ∈ H.edges, χ e ≠ none := by
    intro e he hnone
    have he_mem : e.val ∈ sub := (mem_subFinset_iff es sub e).1 he
    have h0 := (colOfList_eq_none_iff).1 hnone
    have hrng := hmem_rng e.val he_mem
    omega
  have hunc0 : (H.uncolored χ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [EdgeGraph.mem_uncolored] at he
    exact hall_col e he.1 he.2
  exact ⟨hmem_rng, ⟨hpartial, hall_col⟩, hunc0⟩

theorem baseCaseRun_coloring_ge {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) {sub col : List ℕ} {κ : ℕ}
    (hsub : ∀ e ∈ sub, e < es.length) (hnodup : sub.Nodup) (hcol : col.length = es.length)
    (hdeg : (subEdgeGraph es hloop sub).maxDeg ≤ 2)
    (hκ : sub ≠ [] → (subEdgeGraph es hloop sub).maxDeg + 1 ≤ κ) :
    let H := subEdgeGraph es hloop sub
    let col' := (baseCaseRun es col (List.replicate n 0) sub).1
    let χ := colOfList es.length col'
    H.IsFullColoring κ χ ∧ (H.uncolored χ).card = 0 := by
  intro H col' χ
  rcases baseCaseRun_coloring hloop hsub hnodup hcol hdeg with ⟨_, hfull, hunc⟩
  refine ⟨⟨⟨?_, hfull.1.2⟩, hfull.2⟩, hunc⟩
  intro e he c hc
  have hne : sub ≠ [] := by
    intro hemp
    have : e.val ∈ sub := (mem_subFinset_iff es sub e).1 he
    simp [hemp] at this
  have h1 := hfull.1.1 e he c hc
  exact ⟨h1.1, le_trans h1.2 (hκ hne)⟩

/-! ### Combine, uncolor, and relabel models -/

/-- Shift positive colors on `sub₂` by `kappa1`. -/
def shiftSub2Step (kappa1 : ℕ) (col : List ℕ) (e : ℕ) : List ℕ :=
  let c := col.getD e 0
  if c = 0 then col else col.set e (c + kappa1)

def shiftSub2Run (kappa1 : ℕ) (col sub2 : List ℕ) : List ℕ :=
  sub2.foldl (shiftSub2Step kappa1) col

theorem shiftSub2Run_take_succ (kappa1 : ℕ) (col sub2 : List ℕ) {i : ℕ} (hi : i < sub2.length) :
    shiftSub2Run kappa1 col (sub2.take (i + 1)) =
      shiftSub2Step kappa1 (shiftSub2Run kappa1 col (sub2.take i)) sub2[i] := by
  unfold shiftSub2Run
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem shiftSub2Run_length (kappa1 : ℕ) (col sub2 : List ℕ) :
    (shiftSub2Run kappa1 col sub2).length = col.length := by
  unfold shiftSub2Run
  induction sub2 generalizing col with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.foldl_cons]
      have hs : (shiftSub2Step kappa1 col e).length = col.length := by
        unfold shiftSub2Step; dsimp only; split_ifs <;> simp
      exact (ih _).trans hs

theorem shiftSub2Run_agreeOutside (kappa1 : ℕ) (col sub2 : List ℕ) :
    AgreeOutsideSub sub2 col (shiftSub2Run kappa1 col sub2) := by
  refine ⟨(shiftSub2Run_length kappa1 col sub2).symm, ?_⟩
  unfold shiftSub2Run
  induction sub2 generalizing col with
  | nil => intro j _ _; rfl
  | cons e rest ih =>
      simp only [List.foldl_cons]
      intro j hj hnot
      have hj_ne : j ≠ e := fun h => hnot (by simp [h])
      have hj_rest : j ∉ rest := fun h => hnot (by simp [h])
      have hstep_len : (shiftSub2Step kappa1 col e).length = col.length := by
        unfold shiftSub2Step; dsimp only; split_ifs <;> simp
      rw [← ih _ j (by omega) hj_rest]
      unfold shiftSub2Step
      dsimp only
      split_ifs
      · rfl
      · rw [List.getD_eq_getElem col 0 hj, List.getD_eq_getElem (col.set e _) 0 (by simp [hj]),
          List.getElem_set_ne hj_ne.symm]

theorem shiftSub2Run_getD_mem (kappa1 : ℕ) {col sub2 : List ℕ}
    (hnodup : sub2.Nodup) (hsub2 : ∀ e ∈ sub2, e < col.length) {e : ℕ} (he : e ∈ sub2) :
    (shiftSub2Run kappa1 col sub2).getD e 0 =
      if col.getD e 0 = 0 then 0 else col.getD e 0 + kappa1 := by
  unfold shiftSub2Run
  induction sub2 generalizing col with
  | nil => simp at he
  | cons a rest ih =>
      simp only [List.foldl_cons]
      rw [List.nodup_cons] at hnodup
      have ha_lt : a < col.length := hsub2 a List.mem_cons_self
      have hstep_len : (shiftSub2Step kappa1 col a).length = col.length := by
        unfold shiftSub2Step; dsimp only; split_ifs <;> simp
      rcases List.mem_cons.mp he with rfl | hmem
      · have h_out := (shiftSub2Run_agreeOutside kappa1 (shiftSub2Step kappa1 col e) rest).2 e
          (by rw [hstep_len]; exact ha_lt) hnodup.1
        change (shiftSub2Run kappa1 (shiftSub2Step kappa1 col e) rest).getD e 0 = _
        rw [← h_out]
        unfold shiftSub2Step
        dsimp only
        split_ifs with hc0
        · exact hc0
        · rw [List.getD_eq_getElem _ _ (by simp [ha_lt]), List.getElem_set_self]
      · have hne : e ≠ a := fun h => hnodup.1 (h ▸ hmem)
        have he_lt : e < col.length := hsub2 e (List.mem_cons_of_mem a hmem)
        rw [ih hnodup.2 (fun x hx => by rw [hstep_len]; exact hsub2 x (List.mem_cons_of_mem a hx)) hmem]
        have hsame : (shiftSub2Step kappa1 col a).getD e 0 = col.getD e 0 := by
          unfold shiftSub2Step
          dsimp only
          split_ifs
          · rfl
          · rw [List.getD_eq_getElem _ _ (by simp [he_lt]), List.getD_eq_getElem _ _ he_lt,
              List.getElem_set_ne hne.symm]
        rw [hsame]

/-- After shifting `sub₂` by `κ₁`, `colOfList` matches `combineColorings` on `H = subEdgeGraph`. -/
theorem shiftSub2Run_combine {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) {sub sub₁ sub₂ col : List ℕ} {κ₁ κ₂ : ℕ}
    (hsub : ∀ e ∈ sub, e < es.length) (hnodup : sub.Nodup)
    (hperm : List.Perm (sub₁ ++ sub₂) sub) (hcol : col.length = es.length)
    (hcol1 : (subEdgeGraph es hloop sub₁).IsPartialColoring κ₁ (colOfList es.length col))
    (hcol2 : (subEdgeGraph es hloop sub₂).IsPartialColoring κ₂ (colOfList es.length col)) :
    let H := subEdgeGraph es hloop sub
    let H₁ := subEdgeGraph es hloop sub₁
    let H₂ := subEdgeGraph es hloop sub₂
    let colC := shiftSub2Run κ₁ col sub₂
    let χC := colOfList es.length colC
    H.IsPartialColoring (κ₁ + κ₂) χC ∧
    (∀ e ∈ sub, colC.getD e 0 ≤ κ₁ + κ₂) ∧
    (H.uncolored χC).card =
      (H₁.uncolored (colOfList es.length col)).card +
      (H₂.uncolored (colOfList es.length col)).card := by
  intro H H₁ H₂ colC χC
  have hpart := subFinset_partition_of_perm (es := es) hnodup hsub hperm
  have hnodup1 : sub₁.Nodup := hpart.1
  have hnodup2 : sub₂.Nodup := hpart.2.1
  have hdisj : Disjoint (subFinset es sub₁) (subFinset es sub₂) := hpart.2.2.2.2.1
  have hunion : subFinset es sub₁ ∪ subFinset es sub₂ = subFinset es sub := hpart.2.2.2.2.2
  have hdisj_list : ∀ e ∈ sub₁, e ∉ sub₂ := by
    have hnd12 := (List.nodup_append.1 (hperm.nodup_iff.2 hnodup)).2.2
    intro e he1 he2
    exact hnd12 e he1 e he2 rfl
  have hsub2_lt : ∀ e ∈ sub₂, e < col.length := fun e he => by
    rw [hcol]; exact hpart.2.2.2.1 e he
  have h₁ : subFinset es sub₁ ⊆ H.edges := by change _ ⊆ subFinset es sub; rw [← hunion]; exact Finset.subset_union_left
  have h₂ : subFinset es sub₂ ⊆ H.edges := by change _ ⊆ subFinset es sub; rw [← hunion]; exact Finset.subset_union_right
  have hH1_eq : H.restrict (subFinset es sub₁) h₁ = H₁ := subEdgeGraph_restrict_eq h₁
  have hH2_eq : H.restrict (subFinset es sub₂) h₂ = H₂ := subEdgeGraph_restrict_eq h₂
  have hcol1' : (H.restrict (subFinset es sub₁) h₁).IsPartialColoring κ₁ (colOfList es.length col) := by
    rwa [hH1_eq]
  have hcol2' : (H.restrict (subFinset es sub₂) h₂).IsPartialColoring κ₂ (colOfList es.length col) := by
    rwa [hH2_eq]
  have hcomb := combineColorings_spec hdisj hunion h₁ h₂ hcol1' hcol2'
  -- Show `χC` agrees with `combineColorings (subFinset es sub₁) κ₁ χ χ` on `H.edges`.
  have hχ_eq : ∀ e ∈ H.edges, χC e =
      combineColorings (subFinset es sub₁) κ₁ (colOfList es.length col) (colOfList es.length col) e := by
    intro e he
    have he_sub : e.val ∈ sub := (mem_subFinset_iff es sub e).1 he
    unfold combineColorings
    by_cases he1 : e ∈ subFinset es sub₁
    · simp only [he1, ↓reduceIte]
      have he1_m : e.val ∈ sub₁ := (mem_subFinset_iff es sub₁ e).1 he1
      have he2_nm : e.val ∉ sub₂ := hdisj_list e.val he1_m
      have hag : col.getD e.val 0 = colC.getD e.val 0 :=
        (shiftSub2Run_agreeOutside κ₁ col sub₂).2 e.val (by rw [hcol]; exact e.isLt) he2_nm
      simp only [χC, colOfList, ← hag]
    · simp only [he1, ↓reduceIte]
      have he2_m : e.val ∈ sub₂ := by
        have hmem12 : e.val ∈ sub₁ ++ sub₂ := hperm.symm.subset he_sub
        rcases List.mem_append.1 hmem12 with h1m | h2m
        · exact absurd ((mem_subFinset_iff es sub₁ e).2 h1m) he1
        · exact h2m
      have hsh := shiftSub2Run_getD_mem κ₁ hnodup2 hsub2_lt he2_m
      change colOfList es.length (shiftSub2Run κ₁ col sub₂) e =
        (colOfList es.length col e).map (· + κ₁)
      simp only [colOfList, hsh]
      cases hval : col.getD e.val 0 with
      | zero => simp
      | succ c =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Option.map_some]
          have hnz : c + 1 + κ₁ ≠ 0 := by omega
          simp only [hnz, ↓reduceIte]
  have hpartial : H.IsPartialColoring (κ₁ + κ₂) χC :=
    (isPartialColoring_congr_on_edges hχ_eq).2 hcomb.1
  have hunc : (H.uncolored χC).card =
      (H₁.uncolored (colOfList es.length col)).card +
      (H₂.uncolored (colOfList es.length col)).card := by
    rw [uncolored_congr_on_edges hχ_eq, hcomb.2, hH1_eq, hH2_eq]
  have hle : ∀ e ∈ sub, colC.getD e 0 ≤ κ₁ + κ₂ := by
    intro e he
    have he_lt : e < es.length := hsub e he
    let fe : Fin es.length := ⟨e, he_lt⟩
    have hfe : fe ∈ H.edges := (mem_subFinset_iff es sub fe).2 he
    cases hval : colC.getD e 0 with
    | zero => omega
    | succ c =>
        have hsome : χC fe = some (c + 1) := (colOfList_eq_some_iff).2 ⟨hval, by omega⟩
        have hlt := hpartial.1 fe hfe (c + 1) hsome
        omega
  exact ⟨hpartial, hle, hunc⟩

/-- Count color-class sizes on `sub` into `cnt[1..K]`. -/
def countClassesStep (col : List ℕ) (cnt : List ℕ) (e : ℕ) : List ℕ :=
  let c := col.getD e 0
  if c = 0 then cnt else cnt.set c (cnt.getD c 0 + 1)

def countClassesRun (col cnt sub : List ℕ) : List ℕ :=
  sub.foldl (countClassesStep col) cnt

theorem countClassesRun_take_succ (col cnt sub : List ℕ) {i : ℕ} (hi : i < sub.length) :
    countClassesRun col cnt (sub.take (i + 1)) =
      countClassesStep col (countClassesRun col cnt (sub.take i)) sub[i] := by
  unfold countClassesRun
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem countClassesRun_length (col cnt sub : List ℕ) :
    (countClassesRun col cnt sub).length = cnt.length := by
  unfold countClassesRun
  induction sub generalizing cnt with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.foldl_cons]
      have hs : (countClassesStep col cnt e).length = cnt.length := by
        unfold countClassesStep; dsimp only; split_ifs <;> simp
      exact (ih _).trans hs

theorem countClassesRun_getD (col cnt sub : List ℕ) {c : ℕ} (hc_pos : 1 ≤ c) (hc_lt : c < cnt.length) :
    (countClassesRun col cnt sub).getD c 0 =
      cnt.getD c 0 + sub.countP (fun e => decide (col.getD e 0 = c)) := by
  unfold countClassesRun
  induction sub generalizing cnt with
  | nil => simp
  | cons e rest ih =>
      simp only [List.foldl_cons, List.countP_cons]
      have hs_len : (countClassesStep col cnt e).length = cnt.length := by
        unfold countClassesStep; dsimp only; split_ifs <;> simp
      rw [ih _ (by omega)]
      unfold countClassesStep
      dsimp only
      by_cases he0 : col.getD e 0 = 0
      · have h0c : ¬ (0 = c) := by omega
        simp only [he0, h0c, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [he0, ↓reduceIte]
        by_cases hec : col.getD e 0 = c
        · rw [hec]
          simp only [decide_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hc_lt]), List.getElem_set_self]
          omega
        · simp only [decide_eq_false hec, Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hc_lt]), List.getElem_set_ne hec,
            ← List.getD_eq_getElem cnt 0 hc_lt]
          omega

theorem countClassesRun_from_zero_getD (col sub : List ℕ) {K c : ℕ}
    (hc1 : 1 ≤ c) (hcK : c ≤ K) :
    (countClassesRun col (List.replicate (K + 1) 0) sub).getD c 0 =
      sub.countP (fun e => decide (col.getD e 0 = c)) := by
  rw [countClassesRun_getD col _ sub hc1 (by simp; omega)]
  simp

theorem countClassesRun_from_zero_le (col sub : List ℕ) {K c : ℕ}
    (hc1 : 1 ≤ c) (hcK : c ≤ K) :
    (countClassesRun col (List.replicate (K + 1) 0) sub).getD c 0 ≤ sub.length := by
  rw [countClassesRun_from_zero_getD col sub hc1 hcK]
  exact List.countP_le_length

theorem countClassesRun_from_zero_sum_le (col sub : List ℕ) (K : ℕ) :
    ∑ c ∈ Finset.Icc 1 K, (countClassesRun col (List.replicate (K + 1) 0) sub).getD c 0 ≤
      sub.length := by
  have hrew : ∀ c ∈ Finset.Icc 1 K,
      (countClassesRun col (List.replicate (K + 1) 0) sub).getD c 0 =
        sub.countP (fun e => decide (col.getD e 0 = c)) := fun c hc => by
    rw [Finset.mem_Icc] at hc
    exact countClassesRun_from_zero_getD col sub hc.1 hc.2
  rw [Finset.sum_congr rfl hrew]
  clear hrew
  -- Induct on `sub`: each element increments at most one term of the sum.
  induction sub with
  | nil => simp
  | cons e rest ih =>
      simp only [List.countP_cons, List.length_cons]
      have hrew_sum : (∑ c ∈ Finset.Icc 1 K,
          (rest.countP (fun x => decide (col.getD x 0 = c)) +
            if decide (col.getD e 0 = c) = true then 1 else 0)) =
          (∑ c ∈ Finset.Icc 1 K, rest.countP (fun x => decide (col.getD x 0 = c))) +
          (∑ c ∈ Finset.Icc 1 K, if col.getD e 0 = c then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : col.getD e 0 = c
        · have hd : decide (col.getD e 0 = c) = true := decide_eq_true h
          rw [hd]; simp only [h, ↓reduceIte]
        · have hd : decide (col.getD e 0 = c) = false := decide_eq_false h
          rw [hd]; simp only [h, Bool.false_eq_true, ↓reduceIte]
      have h1 : (∑ c ∈ Finset.Icc 1 K, if col.getD e 0 = c then 1 else 0) ≤ 1 := by
        by_cases hmem : col.getD e 0 ∈ Finset.Icc 1 K
        · rw [Finset.sum_ite_eq (Finset.Icc 1 K) (col.getD e 0) (fun _ => 1)]
          simp only [hmem, ↓reduceIte, le_rfl]
        · rw [Finset.sum_eq_zero]
          · omega
          · intro c hc
            have hne : col.getD e 0 ≠ c := fun h => hmem (h ▸ hc)
            simp only [hne, ↓reduceIte]
      rw [hrew_sum]
      omega

/-- One step of finding the unmarked color in `{1, ..., K}` with minimum `cnt[c]`. -/
def findMinClassStep (cnt remap : List ℕ) (st : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let c := i + 1
  if remap.getD c 0 = 0 then
    let sz := cnt.getD c 0
    if sz < st.2 then (c, sz) else st
  else st

/-- Scan `i = 0 .. K - 1` (`c = i + 1`) to find the smallest-count unmarked color. -/
def findMinClassRun (K m' : ℕ) (cnt remap : List ℕ) : ℕ × ℕ :=
  (List.range K).foldl (findMinClassStep cnt remap) (0, m' + 1)

theorem findMinClassRun_succ (k m' : ℕ) (cnt remap : List ℕ) :
    findMinClassRun (k + 1) m' cnt remap =
      findMinClassStep cnt remap (findMinClassRun k m' cnt remap) k := by
  unfold findMinClassRun
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem findMinClassRun_spec {K m' : ℕ} {cnt remap : List ℕ}
    (hcnt_le : ∀ c, 1 ≤ c → c ≤ K → cnt.getD c 0 ≤ m')
    (hex : ∃ c, 1 ≤ c ∧ c ≤ K ∧ remap.getD c 0 = 0) :
    let res := findMinClassRun K m' cnt remap
    1 ≤ res.1 ∧ res.1 ≤ K ∧ remap.getD res.1 0 = 0 ∧ res.2 = cnt.getD res.1 0 ∧
    ∀ c, 1 ≤ c → c ≤ K → remap.getD c 0 = 0 → cnt.getD res.1 0 ≤ cnt.getD c 0 := by
  have hinv : ∀ k ≤ K,
      let res := findMinClassRun k m' cnt remap
      (res.1 = 0 ∧ res.2 = m' + 1 ∧ ∀ c, 1 ≤ c → c ≤ k → remap.getD c 0 ≠ 0) ∨
      (1 ≤ res.1 ∧ res.1 ≤ k ∧ remap.getD res.1 0 = 0 ∧ res.2 = cnt.getD res.1 0 ∧
       ∀ c, 1 ≤ c → c ≤ k → remap.getD c 0 = 0 → res.2 ≤ cnt.getD c 0) := by
    intro k
    induction k with
    | zero =>
        intro _
        left
        refine ⟨rfl, rfl, fun c h1 h2 => by omega⟩
    | succ k ih =>
        intro hkle
        rw [findMinClassRun_succ]
        set prev := findMinClassRun k m' cnt remap
        change (let res := findMinClassStep cnt remap prev k; _)
        unfold findMinClassStep
        dsimp only
        by_cases hrem : remap.getD (k + 1) 0 = 0
        · simp only [hrem, ↓reduceIte]
          rcases ih (by omega) with ⟨h0, hsz, hall⟩ | ⟨h1, h2, h3, h4, hmin⟩
          · have hlt : cnt.getD (k + 1) 0 < prev.2 := by
              rw [hsz]; have := hcnt_le (k + 1) (by omega) hkle; omega
            simp only [hlt, ↓reduceIte]
            right
            refine ⟨by omega, le_rfl, hrem, trivial, fun c hc1 hck hcr => ?_⟩
            by_cases hceq : c = k + 1
            · rw [hceq]
            · exact absurd hcr (hall c hc1 (by omega))
          · by_cases hlt : cnt.getD (k + 1) 0 < prev.2
            · simp only [hlt, ↓reduceIte]
              right
              refine ⟨by omega, le_rfl, hrem, trivial, fun c hc1 hck hcr => ?_⟩
              by_cases hceq : c = k + 1
              · rw [hceq]
              · have := hmin c hc1 (by omega) hcr; omega
            · simp only [hlt, ↓reduceIte]
              right
              refine ⟨h1, by omega, h3, h4, fun c hc1 hck hcr => ?_⟩
              by_cases hceq : c = k + 1
              · rw [hceq]; omega
              · exact hmin c hc1 (by omega) hcr
        · simp only [hrem, ↓reduceIte]
          rcases ih (by omega) with ⟨h0, hsz, hall⟩ | ⟨h1, h2, h3, h4, hmin⟩
          · left
            refine ⟨h0, hsz, fun c hc1 hck => ?_⟩
            by_cases hceq : c = k + 1
            · rw [hceq]; exact hrem
            · exact hall c hc1 (by omega)
          · right
            refine ⟨h1, by omega, h3, h4, fun c hc1 hck hcr => ?_⟩
            by_cases hceq : c = k + 1
            · exact absurd (hceq ▸ hcr) hrem
            · exact hmin c hc1 (by omega) hcr
  rcases hinv K le_rfl with ⟨_, _, hall⟩ | ⟨h1, h2, h3, h4, hmin⟩
  · rcases hex with ⟨c, hc1, hc2, hcr⟩
    exact absurd hcr (hall c hc1 hc2)
  · refine ⟨h1, h2, h3, h4, fun c hc1 hc2 hcr => by rw [← h4]; exact hmin c hc1 hc2 hcr⟩

/-- Repeatedly mark `s` smallest-count color classes in `remap` (`remap[c] := 1`). -/
def markDropsStep (K m' : ℕ) (cnt remap : List ℕ) : List ℕ :=
  remap.set (findMinClassRun K m' cnt remap).1 1

def markDropsRun (K s m' : ℕ) (cnt remap : List ℕ) : List ℕ :=
  (List.range s).foldl (fun r _ => markDropsStep K m' cnt r) remap

theorem markDropsRun_succ (K j m' : ℕ) (cnt remap : List ℕ) :
    markDropsRun K (j + 1) m' cnt remap =
      markDropsStep K m' cnt (markDropsRun K j m' cnt remap) := by
  unfold markDropsRun
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem markDropsRun_spec {K s m' : ℕ} {cnt : List ℕ}
    (hsK : s ≤ K) (hcnt_le : ∀ c, 1 ≤ c → c ≤ K → cnt.getD c 0 ≤ m') :
    let r := markDropsRun K s m' cnt (List.replicate (K + 1) 0)
    let D := (Finset.Icc 1 K).filter (fun c => r.getD c 0 ≠ 0)
    r.length = K + 1 ∧
    (∀ c, r.getD c 0 = 0 ∨ r.getD c 0 = 1) ∧
    D.card = s ∧
    (∀ c₁ ∈ D, ∀ c₂ ∈ Finset.Icc 1 K \ D, cnt.getD c₁ 0 ≤ cnt.getD c₂ 0) ∧
    K * (∑ c ∈ D, cnt.getD c 0) ≤ s * (∑ c ∈ Finset.Icc 1 K, cnt.getD c 0) := by
  -- Induct on `j ≤ s`.
  have hinv : ∀ j ≤ s,
      let r := markDropsRun K j m' cnt (List.replicate (K + 1) 0)
      let D := (Finset.Icc 1 K).filter (fun c => r.getD c 0 ≠ 0)
      r.length = K + 1 ∧
      (∀ c, r.getD c 0 = 0 ∨ r.getD c 0 = 1) ∧
      D.card = j ∧
      (∀ c₁ ∈ D, ∀ c₂ ∈ Finset.Icc 1 K \ D, cnt.getD c₁ 0 ≤ cnt.getD c₂ 0) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨by simp [markDropsRun], fun c => by simp [markDropsRun], ?_, ?_⟩
        · have hempty : ((Finset.Icc 1 K).filter
              (fun c => (markDropsRun K 0 m' cnt (List.replicate (K + 1) 0)).getD c 0 ≠ 0)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro c _; simp [markDropsRun]
          rw [hempty, Finset.card_empty]
        · intro c₁ hc₁
          simp [markDropsRun] at hc₁
    | succ j ih =>
        intro hjle
        rcases ih (by omega) with ⟨hlen, h01, hcard, hord⟩
        set r := markDropsRun K j m' cnt (List.replicate (K + 1) 0)
        set D := (Finset.Icc 1 K).filter (fun c => r.getD c 0 ≠ 0)
        -- Since `D.card = j < s ≤ K = (Icc 1 K).card`, there is an unmarked color in `Icc 1 K`.
        have hIcc_card : (Finset.Icc 1 K).card = K := by simp
        have hdiff_pos : 0 < (Finset.Icc 1 K \ D).card := by
          have hsubD : D ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
          rw [Finset.card_sdiff_of_subset hsubD, hIcc_card, hcard]
          omega
        obtain ⟨c0, hc0_mem⟩ := Finset.card_pos.1 hdiff_pos
        rw [Finset.mem_sdiff, Finset.mem_filter] at hc0_mem
        have hex : ∃ c, 1 ≤ c ∧ c ≤ K ∧ r.getD c 0 = 0 := by
          refine ⟨c0, (Finset.mem_Icc.1 hc0_mem.1).1, (Finset.mem_Icc.1 hc0_mem.1).2, ?_⟩
          by_contra hnz
          exact hc0_mem.2 ⟨hc0_mem.1, hnz⟩
        have hmin := findMinClassRun_spec hcnt_le hex
        set b := (findMinClassRun K m' cnt r).1
        have hb1 : 1 ≤ b := hmin.1
        have hbK : b ≤ K := hmin.2.1
        have hb0 : r.getD b 0 = 0 := hmin.2.2.1
        have hb_min : ∀ c, 1 ≤ c → c ≤ K → r.getD c 0 = 0 → cnt.getD b 0 ≤ cnt.getD c 0 :=
          hmin.2.2.2.2
        have hr'_eq : markDropsRun K (j + 1) m' cnt (List.replicate (K + 1) 0) = r.set b 1 := by
          rw [markDropsRun_succ]; rfl
        have hD'_eq : (Finset.Icc 1 K).filter (fun c => (r.set b 1).getD c 0 ≠ 0) = insert b D := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_insert, D]
          by_cases hcb : c = b
          · subst hcb
            have h1 : (r.set b 1).getD b 0 = 1 := by
              rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_set_self]
            have hmemI : b ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hb1, hbK⟩
            have hnz : (r.set b 1).getD b 0 ≠ 0 := by rw [h1]; omega
            exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hmemI, hnz⟩⟩
          · constructor
            · intro ⟨hcIcc, hnz⟩
              right
              refine ⟨hcIcc, ?_⟩
              have hc_lt : c < r.length := by rw [hlen]; have := Finset.mem_Icc.1 hcIcc; omega
              have hne_get : (r.set b 1).getD c 0 = r.getD c 0 := by
                rw [List.getD_eq_getElem (r.set b 1) 0 (by simp [hc_lt]),
                  List.getElem_set_ne (Ne.symm hcb), ← List.getD_eq_getElem r 0 hc_lt]
              rwa [hne_get] at hnz
            · rintro (rfl | ⟨hcIcc, hnz⟩)
              · exact absurd rfl hcb
              · refine ⟨hcIcc, ?_⟩
                have hc_lt : c < r.length := by rw [hlen]; have := Finset.mem_Icc.1 hcIcc; omega
                have hne_get : (r.set b 1).getD c 0 = r.getD c 0 := by
                  rw [List.getD_eq_getElem (r.set b 1) 0 (by simp [hc_lt]),
                    List.getElem_set_ne (Ne.symm hcb), ← List.getD_eq_getElem r 0 hc_lt]
                rwa [hne_get]
        have hb_not_D : b ∉ D := fun h => (Finset.mem_filter.1 h).2 hb0
        rw [hr'_eq]
        refine ⟨by simp [hlen], ?_, ?_, ?_⟩
        · intro c
          by_cases hlt : c < r.length
          · by_cases hcb : c = b
            · subst hcb; right
              rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self]
            · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_ne (Ne.symm hcb),
                ← List.getD_eq_getElem _ _ hlt]
              exact h01 c
          · left; exact List.getD_eq_default _ _ (by simp; omega)
        · rw [hD'_eq, Finset.card_insert_of_notMem hb_not_D, hcard]
        · rw [hD'_eq]
          intro c₁ hc₁ c₂ hc₂
          rw [Finset.mem_sdiff, Finset.mem_insert] at hc₂
          have hc₂_Icc := Finset.mem_Icc.1 hc₂.1
          have hc₂_notD : c₂ ∉ D := fun h => hc₂.2 (Or.inr h)
          have hc₂_0 : r.getD c₂ 0 = 0 := by
            by_contra hnz
            exact hc₂_notD (Finset.mem_filter.2 ⟨hc₂.1, hnz⟩)
          rcases Finset.mem_insert.1 hc₁ with rfl | hc₁_D
          · exact hb_min c₂ hc₂_Icc.1 hc₂_Icc.2 hc₂_0
          · exact hord c₁ hc₁_D c₂ (Finset.mem_sdiff.2 ⟨hc₂.1, hc₂_notD⟩)
  rcases hinv s le_rfl with ⟨hlen, h01, hcard, hord⟩
  set r := markDropsRun K s m' cnt (List.replicate (K + 1) 0)
  set D := (Finset.Icc 1 K).filter (fun c => r.getD c 0 ≠ 0)
  refine ⟨hlen, h01, hcard, hord, ?_⟩
  -- Prove the averaging inequality `K * ∑_{D} cnt ≤ s * ∑_{Icc 1 K} cnt`.
  have hsubD : D ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
  set U := Finset.Icc 1 K \ D
  have hU_card : U.card = K - s := by
    rw [Finset.card_sdiff_of_subset hsubD, hcard]; simp
  have hsum_split : ∑ c ∈ Finset.Icc 1 K, cnt.getD c 0 =
      (∑ c ∈ D, cnt.getD c 0) + (∑ c ∈ U, cnt.getD c 0) := by
    rw [← Finset.sum_sdiff hsubD, Nat.add_comm]
  -- Cross-sum `∑_{c₁ ∈ D} ∑_{c₂ ∈ U} cnt[c₁] ≤ ∑_{c₁ ∈ D} ∑_{c₂ ∈ U} cnt[c₂]`.
  have hcross : U.card * (∑ c₁ ∈ D, cnt.getD c₁ 0) ≤ D.card * (∑ c₂ ∈ U, cnt.getD c₂ 0) := by
    calc U.card * (∑ c₁ ∈ D, cnt.getD c₁ 0)
        = ∑ c₁ ∈ D, ∑ _c₂ ∈ U, cnt.getD c₁ 0 := by
            simp [Finset.sum_const, Finset.mul_sum]
      _ ≤ ∑ c₁ ∈ D, ∑ c₂ ∈ U, cnt.getD c₂ 0 :=
            Finset.sum_le_sum fun c₁ hc₁ => Finset.sum_le_sum fun c₂ hc₂ => hord c₁ hc₁ c₂ hc₂
      _ = D.card * (∑ c₂ ∈ U, cnt.getD c₂ 0) := by
            simp [Finset.sum_const]
  rw [hU_card, hcard] at hcross
  rw [hsum_split, Nat.mul_add]
  have hK_eq : K = (K - s) + s := by omega
  calc K * (∑ c ∈ D, cnt.getD c 0)
      = (K - s) * (∑ c ∈ D, cnt.getD c 0) + s * (∑ c ∈ D, cnt.getD c 0) := by
          conv_lhs => rw [hK_eq]
          rw [Nat.add_mul]
    _ ≤ s * (∑ c ∈ U, cnt.getD c 0) + s * (∑ c ∈ D, cnt.getD c 0) :=
          Nat.add_le_add_right hcross _
    _ = s * (∑ c ∈ D, cnt.getD c 0) + s * (∑ c ∈ U, cnt.getD c 0) := Nat.add_comm _ _

/-- Relabel `remap` in place: dropped (`flag ≠ 0`) becomes `0`, kept (`flag = 0`) becomes `1 .. K - s`. -/
def relabelStep (st : List ℕ × ℕ) (i : ℕ) : List ℕ × ℕ :=
  let c := i + 1
  if st.1.getD c 0 = 0 then
    (st.1.set c st.2, st.2 + 1)
  else
    (st.1.set c 0, st.2)

def relabelRun (K : ℕ) (remap : List ℕ) : List ℕ × ℕ :=
  (List.range K).foldl relabelStep (remap, 1)

theorem relabelRun_succ (k : ℕ) (remap : List ℕ) :
    relabelRun (k + 1) remap = relabelStep (relabelRun k remap) k := by
  unfold relabelRun
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem relabelRun_spec {K s : ℕ} {r : List ℕ}
    (hr_len : r.length = K + 1)
    (hD_card : ((Finset.Icc 1 K).filter (fun c => r.getD c 0 ≠ 0)).card = s) :
    let res := relabelRun K r
    res.1.length = K + 1 ∧
    res.2 = K - s + 1 ∧
    (∀ c, 1 ≤ c → c ≤ K → r.getD c 0 ≠ 0 → res.1.getD c 0 = 0) ∧
    (∀ c, 1 ≤ c → c ≤ K → r.getD c 0 = 0 → 1 ≤ res.1.getD c 0 ∧ res.1.getD c 0 ≤ K - s) ∧
    (∀ c₁ c₂, 1 ≤ c₁ → c₁ ≤ K → 1 ≤ c₂ → c₂ ≤ K →
      r.getD c₁ 0 = 0 → r.getD c₂ 0 = 0 → res.1.getD c₁ 0 = res.1.getD c₂ 0 → c₁ = c₂) := by
  -- Induct on `k ≤ K`.
  have hinv : ∀ k ≤ K,
      let res := relabelRun k r
      res.1.length = K + 1 ∧
      res.2 = ((Finset.Icc 1 k).filter (fun c => r.getD c 0 = 0)).card + 1 ∧
      (∀ c, k < c → c ≤ K → res.1.getD c 0 = r.getD c 0) ∧
      (∀ c, 1 ≤ c → c ≤ k → r.getD c 0 ≠ 0 → res.1.getD c 0 = 0) ∧
      (∀ c, 1 ≤ c → c ≤ k → r.getD c 0 = 0 → 1 ≤ res.1.getD c 0 ∧ res.1.getD c 0 < res.2) ∧
      (∀ c₁ c₂, 1 ≤ c₁ → c₁ ≤ k → 1 ≤ c₂ → c₂ ≤ k →
        r.getD c₁ 0 = 0 → r.getD c₂ 0 = 0 → res.1.getD c₁ 0 = res.1.getD c₂ 0 → c₁ = c₂) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨hr_len, by simp [relabelRun], fun c _ _ => rfl,
          fun c h1 h2 => by omega, fun c h1 h2 => by omega, fun c₁ _ h1 h2 => by omega⟩
    | succ k ih =>
        intro hkle
        rcases ih (by omega) with ⟨hlen, hnxt, htail, hdrop, hkept, hinj⟩
        rw [relabelRun_succ]
        set prev := relabelRun k r
        have hprev_k1 : prev.1.getD (k + 1) 0 = r.getD (k + 1) 0 := htail (k + 1) (by omega) hkle
        have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hk1_not : k + 1 ∉ Finset.Icc 1 k := by simp
        unfold relabelStep
        dsimp only
        rw [hprev_k1]
        have hset_self : ∀ val, (prev.1.set (k + 1) val).getD (k + 1) 0 = val := fun val => by
          rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_set_self]
        have hset_ne : ∀ val c, c ≤ K → c ≠ k + 1 →
            (prev.1.set (k + 1) val).getD c 0 = prev.1.getD c 0 := fun val c hcK hne => by
          rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
            List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by omega)]
        by_cases hr0 : r.getD (k + 1) 0 = 0
        · simp only [hr0, ↓reduceIte]
          have hcard_succ : ((Finset.Icc 1 (k + 1)).filter (fun c => r.getD c 0 = 0)).card =
              ((Finset.Icc 1 k).filter (fun c => r.getD c 0 = 0)).card + 1 := by
            rw [hIcc_succ, Finset.filter_insert]
            simp only [hr0, ↓reduceIte]
            rw [Finset.card_insert_of_notMem]
            intro hm; exact hk1_not (Finset.mem_filter.1 hm).1
          refine ⟨by simp [hlen], by rw [hcard_succ, hnxt], ?_, ?_, ?_, ?_⟩
          · intro c hck hcK
            rw [hset_ne _ c hcK (by omega)]
            exact htail c (by omega) hcK
          · intro c hc1 hck hnz
            have hne : c ≠ k + 1 := fun h => hnz (h ▸ hr0)
            rw [hset_ne _ c (by omega) hne]
            exact hdrop c hc1 (by omega) hnz
          · intro c hc1 hck hc0
            by_cases hceq : c = k + 1
            · subst hceq
              rw [hset_self]
              have : 1 ≤ prev.2 := by omega
              omega
            · rw [hset_ne _ c (by omega) hceq]
              have hk' := hkept c hc1 (by omega) hc0
              omega
          · intro c₁ c₂ hc₁1 hc₁k hc₂1 hc₂k hr₁ hr₂ heq
            by_cases h1 : c₁ = k + 1 <;> by_cases h2 : c₂ = k + 1
            · rw [h1, h2]
            · subst h1
              rw [hset_self, hset_ne _ c₂ (by omega) h2] at heq
              have := hkept c₂ hc₂1 (by omega) hr₂
              omega
            · subst h2
              rw [hset_ne _ c₁ (by omega) h1, hset_self] at heq
              have := hkept c₁ hc₁1 (by omega) hr₁
              omega
            · rw [hset_ne _ c₁ (by omega) h1, hset_ne _ c₂ (by omega) h2] at heq
              exact hinj c₁ c₂ hc₁1 (by omega) hc₂1 (by omega) hr₁ hr₂ heq
        · simp only [hr0, ↓reduceIte]
          have hcard_succ : ((Finset.Icc 1 (k + 1)).filter (fun c => r.getD c 0 = 0)).card =
              ((Finset.Icc 1 k).filter (fun c => r.getD c 0 = 0)).card := by
            rw [hIcc_succ, Finset.filter_insert]
            simp only [hr0, ↓reduceIte]
          refine ⟨by simp [hlen], by rw [hcard_succ, hnxt], ?_, ?_, ?_, ?_⟩
          · intro c hck hcK
            rw [hset_ne _ c hcK (by omega)]
            exact htail c (by omega) hcK
          · intro c hc1 hck hnz
            by_cases hceq : c = k + 1
            · subst hceq; rw [hset_self]
            · rw [hset_ne _ c (by omega) hceq]
              exact hdrop c hc1 (by omega) hnz
          · intro c hc1 hck hc0
            have hne : c ≠ k + 1 := fun h => hr0 (h ▸ hc0)
            rw [hset_ne _ c (by omega) hne]
            exact hkept c hc1 (by omega) hc0
          · intro c₁ c₂ hc₁1 hc₁k hc₂1 hc₂k hr₁ hr₂ heq
            have h1 : c₁ ≠ k + 1 := fun h => hr0 (h ▸ hr₁)
            have h2 : c₂ ≠ k + 1 := fun h => hr0 (h ▸ hr₂)
            rw [hset_ne _ c₁ (by omega) h1, hset_ne _ c₂ (by omega) h2] at heq
            exact hinj c₁ c₂ hc₁1 (by omega) hc₂1 (by omega) hr₁ hr₂ heq
  rcases hinv K le_rfl with ⟨hlen, hnxt, _, hdrop, hkept, hinj⟩
  have hkept_card : ((Finset.Icc 1 K).filter (fun c => r.getD c 0 = 0)).card = K - s := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 K)
      (p := fun c => r.getD c 0 ≠ 0)
    simp only [not_not, Nat.card_Icc] at hsum
    rw [hD_card] at hsum
    omega
  rw [hkept_card] at hnxt
  refine ⟨hlen, hnxt, hdrop, ?_, hinj⟩
  intro c hc1 hcK hc0
  have h := hkept c hc1 hcK hc0
  omega

/-- Apply `remap` to `col[e]` for `e ∈ sub` and count how many edges in `sub` end up uncolored. -/
def applyRemapStep (remap : List ℕ) (st : List ℕ × ℕ) (e : ℕ) : List ℕ × ℕ :=
  let c := st.1.getD e 0
  if c = 0 then (st.1, st.2 + 1)
  else
    let nc := remap.getD c 0
    (st.1.set e nc, if nc = 0 then st.2 + 1 else st.2)

def applyRemapRun (remap col sub : List ℕ) : List ℕ × ℕ :=
  sub.foldl (applyRemapStep remap) (col, 0)

theorem applyRemapRun_take_succ (remap col sub : List ℕ) {i : ℕ} (hi : i < sub.length) :
    applyRemapRun remap col (sub.take (i + 1)) =
      applyRemapStep remap (applyRemapRun remap col (sub.take i)) sub[i] := by
  unfold applyRemapRun
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem applyRemapRun_length (remap col sub : List ℕ) :
    (applyRemapRun remap col sub).1.length = col.length := by
  unfold applyRemapRun
  have hgen : ∀ (l : List ℕ) (a : List ℕ) (u : ℕ),
      (l.foldl (applyRemapStep remap) (a, u)).1.length = a.length := by
    intro l
    induction l with
    | nil => intro a u; rfl
    | cons e rest ih =>
        intro a u
        simp only [List.foldl_cons]
        have hs : (applyRemapStep remap (a, u) e).1.length = a.length := by
          unfold applyRemapStep; dsimp only; split_ifs <;> simp
        exact (ih _ _).trans hs
  exact hgen sub col 0

theorem applyRemapRun_agreeOutside (remap col sub : List ℕ) :
    AgreeOutsideSub sub col (applyRemapRun remap col sub).1 := by
  refine ⟨(applyRemapRun_length remap col sub).symm, ?_⟩
  unfold applyRemapRun
  have hgen : ∀ (l : List ℕ) (a : List ℕ) (u : ℕ) (j : ℕ), j < a.length → j ∉ l →
      a.getD j 0 = (l.foldl (applyRemapStep remap) (a, u)).1.getD j 0 := by
    intro l
    induction l with
    | nil => intro a u j _ _; rfl
    | cons e rest ih =>
        intro a u j hj hnot
        simp only [List.foldl_cons]
        have hj_ne : j ≠ e := fun h => hnot (by simp [h])
        have hj_rest : j ∉ rest := fun h => hnot (by simp [h])
        have hstep_len : (applyRemapStep remap (a, u) e).1.length = a.length := by
          unfold applyRemapStep; dsimp only; split_ifs <;> simp
        rw [← ih _ _ j (by omega) hj_rest]
        unfold applyRemapStep
        dsimp only
        by_cases hc0 : a.getD e 0 = 0
        · simp only [hc0, ↓reduceIte]
        · simp only [hc0, ↓reduceIte]
          rw [List.getD_eq_getElem a 0 hj, List.getD_eq_getElem (a.set e _) 0 (by simp [hj]),
            List.getElem_set_ne hj_ne.symm]
  exact hgen sub col 0

theorem applyRemapRun_spec (remap : List ℕ) {col sub : List ℕ}
    (hnodup : sub.Nodup) (hsub : ∀ e ∈ sub, e < col.length) :
    let res := applyRemapRun remap col sub
    (∀ e ∈ sub, res.1.getD e 0 = if col.getD e 0 = 0 then 0 else remap.getD (col.getD e 0) 0) ∧
    res.2 = sub.countP (fun e => decide (col.getD e 0 = 0 ∨ remap.getD (col.getD e 0) 0 = 0)) := by
  unfold applyRemapRun
  have hgen : ∀ (l : List ℕ) (a : List ℕ) (u : ℕ), l.Nodup → (∀ e ∈ l, e < a.length) →
      let res := l.foldl (applyRemapStep remap) (a, u)
      (∀ e ∈ l, res.1.getD e 0 = if a.getD e 0 = 0 then 0 else remap.getD (a.getD e 0) 0) ∧
      res.2 = u + l.countP (fun e => decide (a.getD e 0 = 0 ∨ remap.getD (a.getD e 0) 0 = 0)) := by
    intro l
    induction l with
    | nil => intro a u _ _; exact ⟨fun _ h => by simp at h, by simp⟩
    | cons e rest ih =>
        intro a u hnd hlt
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.countP_cons]
        have he_lt : e < a.length := hlt e List.mem_cons_self
        have hstep_len : (applyRemapStep remap (a, u) e).1.length = a.length := by
          unfold applyRemapStep; dsimp only; split_ifs <;> simp
        have hrest_same : ∀ x ∈ rest, (applyRemapStep remap (a, u) e).1.getD x 0 = a.getD x 0 := by
          intro x hx
          have hne : x ≠ e := fun h => hnd.1 (h ▸ hx)
          have hx_lt : x < a.length := hlt x (List.mem_cons_of_mem e hx)
          unfold applyRemapStep; dsimp only
          by_cases hc0 : a.getD e 0 = 0
          · simp only [hc0, ↓reduceIte]
          · simp only [hc0, ↓reduceIte]
            rw [List.getD_eq_getElem (a.set e _) 0 (by simp [hx_lt]), List.getElem_set_ne hne.symm,
              ← List.getD_eq_getElem a 0 hx_lt]
        have hih := ih (applyRemapStep remap (a, u) e).1 (applyRemapStep remap (a, u) e).2
          hnd.2 (fun x hx => by rw [hstep_len]; exact hlt x (List.mem_cons_of_mem e hx))
        dsimp only at hih
        constructor
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx_r
          · have hag : (applyRemapStep remap (a, u) x).1.getD x 0 =
                (rest.foldl (applyRemapStep remap) (applyRemapStep remap (a, u) x)).1.getD x 0 := by
              have hgen_out : ∀ (l' : List ℕ) (a' : List ℕ) (u' : ℕ), x ∉ l' →
                  a'.getD x 0 = (l'.foldl (applyRemapStep remap) (a', u')).1.getD x 0 := by
                intro l'
                induction l' with
                | nil => intro a' u' _; rfl
                | cons y ys ihy =>
                    intro a' u' hnm
                    simp only [List.foldl_cons]
                    rw [← ihy _ _ (fun h => hnm (List.mem_cons_of_mem y h))]
                    have hne : x ≠ y := fun h => hnm (h ▸ List.mem_cons_self)
                    unfold applyRemapStep; dsimp only
                    by_cases hc0 : a'.getD y 0 = 0
                    · simp only [hc0, ↓reduceIte]
                    · simp only [hc0, ↓reduceIte]
                      by_cases hyl : x < a'.length
                      · rw [List.getD_eq_getElem a' 0 hyl, List.getD_eq_getElem (a'.set y _) 0 (by simp [hyl]),
                          List.getElem_set_ne hne.symm]
                      · rw [List.getD_eq_default a' 0 (by omega),
                          List.getD_eq_default (a'.set y _) 0 (by simp; omega)]
              exact hgen_out rest _ _ hnd.1
            rw [← hag]
            unfold applyRemapStep; dsimp only
            by_cases hc0 : a.getD x 0 = 0
            · simp only [hc0, ↓reduceIte]
            · simp only [hc0, ↓reduceIte]
              rw [List.getD_eq_getElem (a.set x _) 0 (by simp [he_lt]), List.getElem_set_self]
          · rw [hih.1 x hx_r, hrest_same x hx_r]
        · rw [hih.2]
          have hcp_eq : rest.countP (fun x =>
                decide ((applyRemapStep remap (a, u) e).1.getD x 0 = 0 ∨
                  remap.getD ((applyRemapStep remap (a, u) e).1.getD x 0) 0 = 0)) =
              rest.countP (fun x => decide (a.getD x 0 = 0 ∨ remap.getD (a.getD x 0) 0 = 0)) :=
            List.countP_congr fun x hx => by rw [hrest_same x hx]
          rw [hcp_eq]
          unfold applyRemapStep; dsimp only
          by_cases hc0 : a.getD e 0 = 0
          · have hdec : decide (a.getD e 0 = 0 ∨ remap.getD (a.getD e 0) 0 = 0) = true :=
              decide_eq_true (Or.inl hc0)
            rw [hdec]; simp only [hc0, ↓reduceIte]; omega
          · by_cases hnc0 : remap.getD (a.getD e 0) 0 = 0
            · have hdec : decide (a.getD e 0 = 0 ∨ remap.getD (a.getD e 0) 0 = 0) = true :=
                decide_eq_true (Or.inr hnc0)
              rw [hdec]; simp only [hc0, hnc0, ↓reduceIte]; omega
            · have hdec : decide (a.getD e 0 = 0 ∨ remap.getD (a.getD e 0) 0 = 0) = false :=
                decide_eq_false (by tauto)
              rw [hdec]; simp only [hc0, hnc0, Bool.false_eq_true, ↓reduceIte]; omega
  simpa using hgen sub col 0 hnodup hsub

/-- Full end-to-end model of `combineUncolorRelabelProg`: shift `sub₂` by `κ₁`, count class sizes,
drop `s` smallest classes, relabel to `1 .. K - s`, and return `(col', uncol)`. -/
def combineUncolorRelabelModel (sub sub2 : List ℕ) (kappa1 K s : ℕ) (col : List ℕ) :
    List ℕ × ℕ :=
  let colC := shiftSub2Run kappa1 col sub2
  let cnt := countClassesRun colC (List.replicate (K + 1) 0) sub
  let marks := markDropsRun K s sub.length cnt (List.replicate (K + 1) 0)
  let remap := (relabelRun K marks).1
  applyRemapRun remap colC sub

/-- End-to-end correctness of `combineUncolorRelabelModel`, matching `combineColorings` and
`uncolorAndRelabel_spec`:
* proper partial `(K - s)`-edge coloring of `H = subEdgeGraph es hloop sub`,
* `AgreeOutsideSub sub col col'`,
* `uncol = (H.uncolored χ').card = u₁ + u₂ + u_drop` with `K * u_drop ≤ s * sub.length`. -/
theorem combineUncolorRelabelModel_spec {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) {sub sub₁ sub₂ col : List ℕ} {κ₁ κ₂ s : ℕ}
    (hsub : ∀ e ∈ sub, e < es.length) (hnodup : sub.Nodup)
    (hperm : List.Perm (sub₁ ++ sub₂) sub) (hcol : col.length = es.length)
    (hsK : s ≤ κ₁ + κ₂)
    (hcol1 : (subEdgeGraph es hloop sub₁).IsPartialColoring κ₁ (colOfList es.length col))
    (hcol2 : (subEdgeGraph es hloop sub₂).IsPartialColoring κ₂ (colOfList es.length col)) :
    let H := subEdgeGraph es hloop sub
    let H₁ := subEdgeGraph es hloop sub₁
    let H₂ := subEdgeGraph es hloop sub₂
    let K := κ₁ + κ₂
    let res := combineUncolorRelabelModel sub sub₂ κ₁ K s col
    let χ' := colOfList es.length res.1
    let u₁ := (H₁.uncolored (colOfList es.length col)).card
    let u₂ := (H₂.uncolored (colOfList es.length col)).card
    res.1.length = es.length ∧
    AgreeOutsideSub sub col res.1 ∧
    H.IsPartialColoring (K - s) χ' ∧
    res.2 = (H.uncolored χ').card ∧
    u₁ + u₂ ≤ res.2 ∧
    K * (res.2 - (u₁ + u₂)) ≤ s * sub.length := by
  intro H H₁ H₂ K res χ' u₁ u₂
  set colC := shiftSub2Run κ₁ col sub₂
  set cnt := countClassesRun colC (List.replicate (K + 1) 0) sub
  set marks := markDropsRun K s sub.length cnt (List.replicate (K + 1) 0)
  set remap := (relabelRun K marks).1
  set D := (Finset.Icc 1 K).filter (fun c => marks.getD c 0 ≠ 0)
  have hsh := shiftSub2Run_combine hloop hsub hnodup hperm hcol hcol1 hcol2
  dsimp only at hsh
  have hcolC_len : colC.length = es.length := by
    rw [shiftSub2Run_length, hcol]
  have hcnt_le : ∀ c, 1 ≤ c → c ≤ K → cnt.getD c 0 ≤ sub.length := fun c hc1 hcK =>
    countClassesRun_from_zero_le colC sub hc1 hcK
  have hcnt_sum : ∑ c ∈ Finset.Icc 1 K, cnt.getD c 0 ≤ sub.length :=
    countClassesRun_from_zero_sum_le colC sub K
  have hmd := markDropsRun_spec hsK hcnt_le
  dsimp only at hmd
  have hrel := relabelRun_spec hmd.1 hmd.2.2.1
  dsimp only at hrel
  have happ := applyRemapRun_spec remap hnodup (fun e he => by rw [hcolC_len]; exact hsub e he)
  dsimp only at happ
  -- `AgreeOutsideSub sub col res.1`
  have hag_shift : AgreeOutsideSub sub col colC :=
    AgreeOutsideSub.mono (fun e he => hperm.subset (List.mem_append_right _ he))
      (shiftSub2Run_agreeOutside κ₁ col sub₂)
  have hag : AgreeOutsideSub sub col res.1 :=
    AgreeOutsideSub.trans hag_shift (applyRemapRun_agreeOutside remap colC sub)
  -- `H.IsPartialColoring (K - s) χ'`
  have hpart : H.IsPartialColoring (K - s) χ' := by
    refine ⟨?_, ?_⟩
    · intro e he c hc
      have he_sub : e.val ∈ sub := (mem_subFinset_iff es sub e).1 he
      have hc_eq := (colOfList_eq_some_iff).1 hc
      have hc_val : res.1.getD e.val 0 = c := hc_eq.1
      have hc_nz : c ≠ 0 := hc_eq.2
      have hres_e : res.1.getD e.val 0 = if colC.getD e.val 0 = 0 then 0 else remap.getD (colC.getD e.val 0) 0 :=
        happ.1 e.val he_sub
      rw [hres_e] at hc_val
      by_cases h0 : colC.getD e.val 0 = 0
      · simp only [h0, ↓reduceIte] at hc_val; omega
      · simp only [h0, ↓reduceIte] at hc_val
        have hc_le := hsh.2.1 e.val he_sub
        have hm0 : marks.getD (colC.getD e.val 0) 0 = 0 := by
          by_contra hnz
          have hzr : remap.getD (colC.getD e.val 0) 0 = 0 :=
            hrel.2.2.1 (colC.getD e.val 0) (by omega) hc_le hnz
          omega
        have hrng : 1 ≤ remap.getD (colC.getD e.val 0) 0 ∧ remap.getD (colC.getD e.val 0) 0 ≤ K - s :=
          hrel.2.2.2.1 (colC.getD e.val 0) (by omega) hc_le hm0
        omega
    · intro e₁ he₁ e₂ he₂ hne hshare c hc₁ hc₂
      have he₁_sub : e₁.val ∈ sub := (mem_subFinset_iff es sub e₁).1 he₁
      have he₂_sub : e₂.val ∈ sub := (mem_subFinset_iff es sub e₂).1 he₂
      have h1 := (colOfList_eq_some_iff).1 hc₁
      have h2 := (colOfList_eq_some_iff).1 hc₂
      have h1v : res.1.getD e₁.val 0 = c := h1.1
      have h2v : res.1.getD e₂.val 0 = c := h2.1
      have hc_nz : c ≠ 0 := h1.2
      have hr1 : res.1.getD e₁.val 0 = if colC.getD e₁.val 0 = 0 then 0 else remap.getD (colC.getD e₁.val 0) 0 :=
        happ.1 e₁.val he₁_sub
      have hr2 : res.1.getD e₂.val 0 = if colC.getD e₂.val 0 = 0 then 0 else remap.getD (colC.getD e₂.val 0) 0 :=
        happ.1 e₂.val he₂_sub
      rw [hr1] at h1v
      rw [hr2] at h2v
      by_cases h01 : colC.getD e₁.val 0 = 0
      · simp only [h01, ↓reduceIte] at h1v; omega
      · by_cases h02 : colC.getD e₂.val 0 = 0
        · simp only [h02, ↓reduceIte] at h2v; omega
        · simp only [h01, ↓reduceIte] at h1v
          simp only [h02, ↓reduceIte] at h2v
          set c₁ := colC.getD e₁.val 0
          set c₂ := colC.getD e₂.val 0
          have hc₁_le : c₁ ≤ K := hsh.2.1 e₁.val he₁_sub
          have hc₂_le : c₂ ≤ K := hsh.2.1 e₂.val he₂_sub
          have hm1 : marks.getD c₁ 0 = 0 := by
            by_contra hnz
            have hzr : remap.getD c₁ 0 = 0 := hrel.2.2.1 c₁ (by omega) hc₁_le hnz
            omega
          have hm2 : marks.getD c₂ 0 = 0 := by
            by_contra hnz
            have hzr : remap.getD c₂ 0 = 0 := hrel.2.2.1 c₂ (by omega) hc₂_le hnz
            omega
          have heq_c : c₁ = c₂ :=
            hrel.2.2.2.2 c₁ c₂ (by omega) hc₁_le (by omega) hc₂_le hm1 hm2 (h1v.trans h2v.symm)
          have hsome1 : colOfList es.length colC e₁ = some c₁ :=
            (colOfList_eq_some_iff).2 ⟨rfl, h01⟩
          have hsome2 : colOfList es.length colC e₂ = some c₁ :=
            (colOfList_eq_some_iff).2 ⟨heq_c.symm, h01⟩
          exact hsh.1.2 e₁ he₁ e₂ he₂ hne hshare c₁ hsome1 hsome2
  -- Relate `res.2` to `(H.uncolored χ').card` and to `u₁ + u₂ + ∑_{c ∈ D} cnt[c]`.
  have hcount_unc : ∀ (arr : List ℕ),
      (H.uncolored (colOfList es.length arr)).card =
        sub.countP (fun e => decide (arr.getD e 0 = 0)) := by
    intro arr
    have hcard_eq : (H.uncolored (colOfList es.length arr)).card =
        (sub.filter (fun e => decide (arr.getD e 0 = 0))).length := by
      -- Bijection `e ↦ e.val` from `H.uncolored` to `(sub.filter ...).toFinset`.
      have hnd_filt : (sub.filter (fun e => decide (arr.getD e 0 = 0))).Nodup := hnodup.filter _
      rw [← List.toFinset_card_of_nodup hnd_filt]
      refine Finset.card_bij (fun (e : Fin es.length) _ => e.val) ?_ ?_ ?_
      · intro e he
        rw [EdgeGraph.mem_uncolored] at he
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨(mem_subFinset_iff es sub e).1 he.1,
          decide_eq_true ((colOfList_eq_none_iff).1 he.2)⟩
      · intro e₁ _ e₂ _ heq; exact Fin.ext heq
      · intro x hx
        rw [List.mem_toFinset, List.mem_filter] at hx
        refine ⟨⟨x, hsub x hx.1⟩, ?_, rfl⟩
        rw [EdgeGraph.mem_uncolored]
        exact ⟨(mem_subFinset_iff es sub ⟨x, hsub x hx.1⟩).2 hx.1,
          (colOfList_eq_none_iff).2 (of_decide_eq_true hx.2)⟩
    rw [hcard_eq, List.countP_eq_length_filter]
  have hres2_eq_unc : res.2 = (H.uncolored χ').card := by
    change (applyRemapRun remap colC sub).2 = (H.uncolored (colOfList es.length (applyRemapRun remap colC sub).1)).card
    rw [hcount_unc (applyRemapRun remap colC sub).1, happ.2]
    refine List.countP_congr fun e he => ?_
    rw [happ.1 e he]
    by_cases h0 : colC.getD e 0 = 0
    · simp only [h0, ↓reduceIte, true_or, decide_true]
    · simp only [h0, ↓reduceIte, false_or]
  -- Split `res.2` into `(H.uncolored colC).card + ∑_{c ∈ D} cnt[c]`.
  have hres2_split : res.2 = u₁ + u₂ + ∑ c ∈ D, cnt.getD c 0 := by
    change (applyRemapRun remap colC sub).2 = u₁ + u₂ + ∑ c ∈ D, cnt.getD c 0
    rw [← hsh.2.2, hcount_unc colC, happ.2]
    have hD_sum : ∑ c ∈ D, cnt.getD c 0 =
        sub.countP (fun e => decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0)) := by
      have hrew : ∀ c ∈ D, cnt.getD c 0 = sub.countP (fun e => decide (colC.getD e 0 = c)) :=
        fun c hc => by
          have hcI := Finset.mem_Icc.1 (Finset.mem_filter.1 hc).1
          exact countClassesRun_from_zero_getD colC sub hcI.1 hcI.2
      rw [Finset.sum_congr rfl hrew]
      -- Induct on `sub`, using that for `e ∈ sub`, `colC[e] ∈ D ↔ colC[e] ≠ 0 ∧ remap[colC[e]] = 0`.
      have hmemD : ∀ e ∈ sub,
          (colC.getD e 0 ∈ D) ↔ (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) := by
        intro e he
        have hle := hsh.2.1 e he
        simp only [D, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnz⟩
          exact ⟨by omega, hrel.2.2.1 _ h1 h2 hnz⟩
        · rintro ⟨h0, hr0⟩
          refine ⟨⟨by omega, hle⟩, ?_⟩
          intro hm0
          have hrng : 1 ≤ remap.getD (colC.getD e 0) 0 ∧ remap.getD (colC.getD e 0) 0 ≤ K - s :=
            hrel.2.2.2.1 _ (by omega) hle hm0
          omega
      have hsum_countP : ∀ (l : List ℕ), (∀ e ∈ l, colC.getD e 0 ∈ D ↔
            (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0)) →
          ∑ c ∈ D, l.countP (fun e => decide (colC.getD e 0 = c)) =
            l.countP (fun e => decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons e rest ih =>
            simp only [List.countP_cons]
            have hstep : (∑ c ∈ D,
                (rest.countP (fun x => decide (colC.getD x 0 = c)) +
                  if decide (colC.getD e 0 = c) = true then 1 else 0)) =
                (∑ c ∈ D, rest.countP (fun x => decide (colC.getD x 0 = c))) +
                (∑ c ∈ D, if colC.getD e 0 = c then 1 else 0) := by
              rw [Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              by_cases h : colC.getD e 0 = c
              · have hd : decide (colC.getD e 0 = c) = true := decide_eq_true h
                rw [hd]; simp only [h, ↓reduceIte]
              · have hd : decide (colC.getD e 0 = c) = false := decide_eq_false h
                rw [hd]; simp only [h, Bool.false_eq_true, ↓reduceIte]
            have hite : (∑ c ∈ D, if colC.getD e 0 = c then 1 else 0) =
                if colC.getD e 0 ∈ D then 1 else 0 := by
              rw [Finset.sum_ite_eq]
            have hiff := hl e List.mem_cons_self
            have hih := ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
            rw [hstep, hite, hih]
            by_cases h : colC.getD e 0 ∈ D
            · have hd : decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) = true :=
                decide_eq_true (hiff.1 h)
              simp only [h, hd, ↓reduceIte]
            · have hnot : ¬ (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) := fun hp => h (hiff.2 hp)
              have hd : decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) = false :=
                decide_eq_false hnot
              simp only [h, hd, Bool.false_eq_true, ↓reduceIte]
      exact hsum_countP sub hmemD
    rw [hD_sum]
    -- Disjoint predicates `P` and `¬P ∧ Q` have countP sum equal to `countP (P ∨ Q)`.
    have hdisj_countP : ∀ (l : List ℕ),
        l.countP (fun e => decide (colC.getD e 0 = 0 ∨ remap.getD (colC.getD e 0) 0 = 0)) =
        l.countP (fun e => decide (colC.getD e 0 = 0)) +
        l.countP (fun e => decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0)) := by
      intro l
      induction l with
      | nil => simp
      | cons e rest ih =>
          simp only [List.countP_cons]
          by_cases h0 : colC.getD e 0 = 0
          · have d1 : decide (colC.getD e 0 = 0 ∨ remap.getD (colC.getD e 0) 0 = 0) = true := decide_eq_true (Or.inl h0)
            have d2 : decide (colC.getD e 0 = 0) = true := decide_eq_true h0
            have d3 : decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) = false := decide_eq_false (by omega)
            rw [d1, d2, d3]; simp only [↓reduceIte, Bool.false_eq_true]; omega
          · by_cases hr0 : remap.getD (colC.getD e 0) 0 = 0
            · have d1 : decide (colC.getD e 0 = 0 ∨ remap.getD (colC.getD e 0) 0 = 0) = true := decide_eq_true (Or.inr hr0)
              have d2 : decide (colC.getD e 0 = 0) = false := decide_eq_false h0
              have d3 : decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) = true := decide_eq_true ⟨h0, hr0⟩
              rw [d1, d2, d3]; simp only [↓reduceIte, Bool.false_eq_true]; omega
            · have d1 : decide (colC.getD e 0 = 0 ∨ remap.getD (colC.getD e 0) 0 = 0) = false := decide_eq_false (by tauto)
              have d2 : decide (colC.getD e 0 = 0) = false := decide_eq_false h0
              have d3 : decide (colC.getD e 0 ≠ 0 ∧ remap.getD (colC.getD e 0) 0 = 0) = false := decide_eq_false (by tauto)
              rw [d1, d2, d3]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    exact hdisj_countP sub
  refine ⟨by change (applyRemapRun remap colC sub).1.length = es.length; rw [applyRemapRun_length, hcolC_len],
    hag, hpart, hres2_eq_unc, by omega, ?_⟩
  have hdiff : res.2 - (u₁ + u₂) = ∑ c ∈ D, cnt.getD c 0 := by omega
  rw [hdiff]
  calc K * (∑ c ∈ D, cnt.getD c 0)
      ≤ s * (∑ c ∈ Finset.Icc 1 K, cnt.getD c 0) := hmd.2.2.2.2
    _ ≤ s * sub.length := Nat.mul_le_mul_left s hcnt_sum

end Vizing
